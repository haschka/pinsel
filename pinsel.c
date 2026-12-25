/* pinsel - paint with an image model behind a WebUI-style API
 *
 * One window: the request on the left, every knob the model takes, written out as rows; the
 * picture on the right, live while it is being made; the session's pictures along the bottom.
 * It talks to a server over HTTP only - qi-serve, stable-diffusion.cpp's sd-server, or any
 * server with the Stable Diffusion WebUI API (/sdapi/v1/txt2img, img2img, progress, interrupt,
 * samplers, schedulers). A server that also answers /qi/v1/capabilities says which options its
 * model has, and pinsel shows exactly those.
 *
 * Xlib, cairo and pango, as nebu, veda and ocr_tool: black, white text, #66ccff, every length a
 * multiple of the font's line height at Xft.dpi. */
#define _GNU_SOURCE
#include <ctype.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <locale.h>
#include <math.h>
#include <poll.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#include <X11/Xatom.h>
#include <X11/Xlib.h>
#include <X11/Xresource.h>
#include <X11/Xutil.h>
#include <X11/cursorfont.h>
#include <X11/keysym.h>
#include <Imlib2.h>
#include <cairo-xlib.h>
#include <cairo.h>
#include <curl/curl.h>
#include <json-c/json.h>
#include <pango/pangocairo.h>

/* ------------------------------------------------------------------ config */

#define DEFAULT_FONT   "DejaVu Sans Mono 8"
#define DEFAULT_SERVER "localhost:7860"
#define ZOOM_STEP      1.25
#define ZOOM_MAX       32.0
#define MAX_REFS       16
#define MAX_HIST       256

typedef struct { double r, g, b, a; } Color;
#define RGB(h) { ((h) >> 16 & 0xff) / 255.0, ((h) >> 8 & 0xff) / 255.0, ((h) & 0xff) / 255.0, 1 }
#define RGBA(h, al) { ((h) >> 16 & 0xff) / 255.0, ((h) >> 8 & 0xff) / 255.0, ((h) & 0xff) / 255.0, al }

/* the palette shared by nebu, pinsel, veda, xfiles and netglobe (INTERFACE.md), taken from
 * ~/.Xresources, the fvwm colorsets and the emacs faces; not every program uses every colour */
static const Color __attribute__((unused))
	c_bg       = RGB(0x000000),
	c_fg       = RGB(0xffffff),
	c_text     = RGB(0xe6e6e6),
	c_dim      = RGB(0x7a7a7a),
	c_grid     = RGB(0x1c1c1c),
	c_hdr_bg   = RGB(0x101010),
	c_hdr_sel  = RGB(0x0f2a38),
	c_accent   = RGB(0x66ccff),
	c_sel_fill = RGBA(0x66ccff, 0.16),
	c_region   = RGB(0x245a75),
	c_warn     = RGB(0xffff66),
	c_error    = RGB(0xff6666),
	c_ok       = RGB(0x66ff66),
	c_magenta  = RGB(0xcc66ff),
	c_cyan     = RGB(0x66ffff);

static const char *server = DEFAULT_SERVER, *font_name = DEFAULT_FONT, *outdir = ".";

/* ------------------------------------------------------------------- utils */

typedef struct { char *d; size_t n, cap; } Buf;

static void *
xmalloc(size_t n)
{
	void *p = malloc(n ? n : 1);
	if(!p) { perror("pinsel"); exit(1); }
	return p;
}

static void *
xrealloc(void *p, size_t n)
{
	if(!(p = realloc(p, n ? n : 1))) { perror("pinsel"); exit(1); }
	return p;
}

static char *
xstrdup(const char *s)
{
	char *d = xmalloc(strlen(s) + 1);
	return strcpy(d, s);
}

static void
buf_add(Buf *b, const char *s, size_t n)
{
	if(b->n + n + 1 > b->cap) {
		b->cap = (b->n + n + 1) * 2;
		b->d = xrealloc(b->d, b->cap);
	}
	memcpy(b->d + b->n, s, n);
	b->n += n;
	b->d[b->n] = 0;
}

static void
buf_set(Buf *b, const char *s)
{
	b->n = 0;
	buf_add(b, s, strlen(s));
}

static const char *
buf_str(const Buf *b)
{
	return b->d ? b->d : "";
}

static double
now(void)
{
	struct timespec t;
	clock_gettime(CLOCK_MONOTONIC, &t);
	return t.tv_sec + t.tv_nsec / 1e9;
}

static const char b64c[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

static char *
b64_encode(const unsigned char *p, size_t n)
{
	char *o = xmalloc(4 * ((n + 2) / 3) + 1), *q = o;
	size_t i;
	for(i = 0; i + 2 < n; i += 3) {
		*q++ = b64c[p[i] >> 2];
		*q++ = b64c[(p[i] & 3) << 4 | p[i + 1] >> 4];
		*q++ = b64c[(p[i + 1] & 15) << 2 | p[i + 2] >> 6];
		*q++ = b64c[p[i + 2] & 63];
	}
	if(i < n) {
		*q++ = b64c[p[i] >> 2];
		if(i + 1 < n) {
			*q++ = b64c[(p[i] & 3) << 4 | p[i + 1] >> 4];
			*q++ = b64c[(p[i + 1] & 15) << 2];
		} else {
			*q++ = b64c[(p[i] & 3) << 4];
			*q++ = '=';
		}
		*q++ = '=';
	}
	*q = 0;
	return o;
}

/* a base64 digit's value, -1 for anything else; the url alphabet too. No table, so no
 * state for the threads to share. */
static int
b64_value(unsigned char c)
{
	if(c >= 'A' && c <= 'Z') return c - 'A';
	if(c >= 'a' && c <= 'z') return c - 'a' + 26;
	if(c >= '0' && c <= '9') return c - '0' + 52;
	if(c == '+' || c == '-') return 62;
	if(c == '/' || c == '_') return 63;
	return -1;
}

/* decodes base64 (a data: URL prefix is skipped); returns the length */
static size_t
b64_decode(const char *s, unsigned char **out)
{
	const char *c = strchr(s, ',');
	size_t n = 0, cap;
	unsigned v = 0;
	int bits = 0;
	if(!strncmp(s, "data:", 5) && c) s = c + 1;
	cap = strlen(s) * 3 / 4 + 3;
	*out = xmalloc(cap);
	for(; *s; s++) {
		int d = b64_value((unsigned char)*s);
		if(d < 0) continue;
		v = v << 6 | (unsigned)d;
		if((bits += 6) >= 8) {
			bits -= 8;
			(*out)[n++] = (unsigned char)(v >> bits);
		}
	}
	return n;
}

/* a regular file of at most 1 GiB, whole; a folder opens but its size is nonsense (ext4 says
 * 2^63 - 1 for a large one), so only regular files are read */
static int
read_file(const char *path, unsigned char **data, size_t *n)
{
	FILE *f = fopen(path, "rb");
	struct stat st;
	if(!f) return -1;
	if(fstat(fileno(f), &st) || !S_ISREG(st.st_mode) || st.st_size <= 0 || st.st_size > (off_t)1 << 30) {
		fclose(f);
		return -1;
	}
	*data = xmalloc((size_t)st.st_size);
	*n = fread(*data, 1, (size_t)st.st_size, f);
	fclose(f);
	if(!*n) {
		free(*data);
		return -1;
	}
	return 0;
}

static char *
tilde(const char *path)
{
	const char *home = getenv("HOME");
	size_t n = home ? strlen(home) : 0;
	if(n && !strncmp(path, home, n) && (path[n] == '/' || !path[n]))
		return g_strdup_printf("~%s", path + n);
	return g_strdup(path);
}

static char *
expand_tilde(const char *path)
{
	const char *home = getenv("HOME");
	if(path[0] == '~' && (path[1] == '/' || !path[1]) && home)
		return g_strdup_printf("%s%s", home, path + 1);
	return g_strdup(path);
}

/* ------------------------------------------------------------------ images */

/* a picture as cairo wants it, with its file bytes kept for sending and saving */
typedef struct {
	cairo_surface_t *s;
	int w, h;
	unsigned char *bytes;
	size_t nbytes;
	char *name;
	cairo_surface_t *th;       /* the thumbnail, scaled once: a camera's picture is slow to scale */
	int thw, thh;
} Pic;

/* the canvas's picture at its zoom, below 1: scaled once a zoom (one, for the picture shown) */
static cairo_surface_t *view, *view_src;
static double view_z;

static void
pic_free(Pic *p)
{
	if(p->s && p->s == view_src) view_src = NULL;
	if(p->s) cairo_surface_destroy(p->s);
	if(p->th) cairo_surface_destroy(p->th);
	free(p->bytes);
	free(p->name);
	memset(p, 0, sizeof *p);
}

/* Imlib2 keeps one context and one cache for the process: the progress thread and the main
 * thread decode under this lock, never at once */
static pthread_mutex_t imlib_lock = PTHREAD_MUTEX_INITIALIZER;

/* decodes with Imlib2, so whatever feh opens: png, jpeg, webp, avif, heif, ... */
static int
pic_from_bytes(Pic *p, const unsigned char *b, size_t n, const char *name)
{
	Imlib_Image im;
	cairo_surface_t *s = NULL;
	int w = 0, h = 0, ok = 0;
	memset(p, 0, sizeof *p);
	if(!n) return -1;
	pthread_mutex_lock(&imlib_lock);
	if((im = imlib_load_image_mem(name ? name : "image", b, n))) {
		const uint32_t *d;
		int alpha;
		imlib_context_set_image(im);
		w = imlib_image_get_width();
		h = imlib_image_get_height();
		alpha = imlib_image_has_alpha();
		d = imlib_image_get_data_for_reading_only();
		/* cairo refuses more than 32767 px a side: an error surface, without pixels */
		if(d && w > 0 && h > 0)
			s = cairo_image_surface_create(CAIRO_FORMAT_ARGB32, w, h);
		if(s && cairo_surface_status(s) == CAIRO_STATUS_SUCCESS) {
			unsigned char *dst;
			int stride;
			cairo_surface_flush(s);
			dst = cairo_image_surface_get_data(s);
			stride = cairo_image_surface_get_stride(s);
			for(int y = 0; y < h; y++) {
				uint32_t *row = (uint32_t *)(dst + (size_t)y * stride);
				for(int x = 0; x < w; x++) {
					uint32_t v = d[(size_t)y * w + x], a = alpha ? v >> 24 : 255;
					row[x] = a << 24 | ((v >> 16 & 255) * a / 255) << 16 | ((v >> 8 & 255) * a / 255) << 8 | (v & 255) * a / 255;
				}
			}
			cairo_surface_mark_dirty(s);
			ok = 1;
		}
		imlib_free_image();
	}
	pthread_mutex_unlock(&imlib_lock);
	if(!ok) {
		if(s) cairo_surface_destroy(s);
		return -1;
	}
	p->s = s;
	p->w = w;
	p->h = h;
	p->bytes = xmalloc(n);
	memcpy(p->bytes, b, n);
	p->nbytes = n;
	p->name = xstrdup(name ? name : "image");
	return 0;
}

static cairo_status_t
png_sink(void *u, const unsigned char *d, unsigned int n)
{
	buf_add(u, (const char *)d, n);
	return CAIRO_STATUS_SUCCESS;
}

/* A picture the user gives is sent as a lossless PNG of what Imlib2 decoded, so a HEIC, AVIF,
 * WebP, TIFF, SVG ... works with any server, which need only read PNG. */
static int
pic_load(Pic *p, const char *path)
{
	unsigned char *b;
	size_t n;
	const char *base;
	Buf png = { 0 };
	if(read_file(path, &b, &n)) return -1;
	base = strrchr(path, '/');
	if(pic_from_bytes(p, b, n, base ? base + 1 : path)) {
		free(b);
		return -1;
	}
	free(b);
	if(cairo_surface_write_to_png_stream(p->s, png_sink, &png) == CAIRO_STATUS_SUCCESS && png.n) {
		free(p->bytes);
		p->bytes = (unsigned char *)png.d;
		p->nbytes = png.n;
	} else
		free(png.d);
	return 0;
}

/* ------------------------------------------------------------------ fields */

/* The request is a list of rows. Each row is one thing the model takes; the server's
 * capabilities hide the ones it does not have. */
enum { F_SECTION, F_TEXT, F_LINE, F_INT, F_FLOAT, F_CHOICE, F_SEED, F_SIZE, F_BOOL, F_REFS, F_IMAGE };

typedef struct {
	int kind;
	const char *key, *label, *help;
	Buf text;                  /* F_TEXT, F_LINE; and the typed form of numbers while editing */
	size_t caret, mark;        /* the region is between them while mark_on */
	int mark_on;
	double v, lo, hi, step;    /* numbers; F_FLOAT with v NAN shows "default" */
	long long seed;            /* F_SEED, -1 random: a double would round seeds above 2^53 */
	int digits, nan_ok;
	char **choices;            /* F_CHOICE */
	int nch, ch;
	int w, h;                  /* F_SIZE */
	Pic pics[MAX_REFS];        /* F_REFS / F_IMAGE */
	int npics, maxpics, cur;
	int hidden, editing;
	double y, hgt;             /* laid out */
} Field;

enum {
	K_S_PROMPT, K_PROMPT, K_NEG,
	K_S_IMAGE, K_SIZE, K_ASPECT, K_PIXELS, K_BATCH,
	K_S_SAMPLING, K_STEPS, K_CFG, K_SEED, K_SAMPLER, K_SCHED, K_ETA, K_SHIFT, K_RNG, K_SRNG,
	K_S_EDIT, K_REFS, K_INIT, K_STRENGTH, K_MASK, K_INVERT,
	K_S_HIRES, K_HIRES, K_HR_UPSCALER, K_HR_SCALE, K_HR_STEPS, K_HR_STRENGTH,
	K_S_MORE, K_SYSTEM, K_SARGS,
	NFIELDS
};

static Field F[NFIELDS];
static int focus = K_PROMPT;

static const char *aspects[] = { "1:1", "4:3", "3:4", "3:2", "2:3", "16:9", "9:16", "21:9", "9:21", "free" };
static const double aspect_v[] = { 1, 4.0 / 3, 3.0 / 4, 1.5, 2.0 / 3, 16.0 / 9, 9.0 / 16, 21.0 / 9, 9.0 / 21, 0 };
static const char *pixels_s[] = { "0.25 MP", "0.5 MP", "1 MP", "1.5 MP", "2 MP", "3 MP", "4 MP" };
static const double pixels_v[] = { 0.25, 0.5, 1, 1.5, 2, 3, 4 };
static int size_multiple = 16, size_max = 4096;

static void
choices_set(Field *f, const char *const *list, int n, const char *keep)
{
	const char *cur = keep ? keep : (f->nch ? f->choices[f->ch] : NULL);
	char **c = xmalloc(sizeof(char *) * (size_t)(n ? n : 1));
	int ch = 0;
	for(int i = 0; i < n; i++) {
		c[i] = xstrdup(list[i]);
		if(cur && !strcmp(cur, list[i])) ch = i;
	}
	for(int i = 0; i < f->nch; i++) free(f->choices[i]);
	free(f->choices);
	f->choices = c;
	f->nch = n;
	f->ch = ch;
}

static void
field(int k, int kind, const char *key, const char *label, const char *help)
{
	F[k].kind = kind;
	F[k].key = key;
	F[k].label = label;
	F[k].help = help;
}

static void
number(int k, double v, double lo, double hi, double step, int digits)
{
	F[k].v = v, F[k].lo = lo, F[k].hi = hi, F[k].step = step, F[k].digits = digits;
}

static void
fields_init(void)
{
	static const char *rngs[] = { "cuda", "cpu", "std_default" };
	static const char *srngs[] = { "same", "cuda", "cpu", "std_default" };
	static const char *samplers[] = { "euler" }, *scheds[] = { "default" };
	field(K_S_PROMPT, F_SECTION, NULL, "prompt", NULL);
	field(K_PROMPT, F_TEXT, "prompt", "prompt", "what to draw; reference pictures are <image1>, <image2>... (C-c 1 types one); C-j a new line");
	field(K_NEG, F_TEXT, "negative_prompt", "negative", "what to steer away from (empty: the model's blank)");
	field(K_S_IMAGE, F_SECTION, NULL, "image", NULL);
	field(K_SIZE, F_SIZE, NULL, "size", "C-b / C-f (or Left / Right) step the size, or type 1280x720");
	F[K_SIZE].w = F[K_SIZE].h = 1024;
	field(K_ASPECT, F_CHOICE, NULL, "aspect", "the size keeps its pixel count and takes this shape");
	choices_set(&F[K_ASPECT], aspects, (int)(sizeof aspects / sizeof *aspects), "1:1");
	field(K_PIXELS, F_CHOICE, NULL, "pixels", "the size keeps its shape and takes this many pixels");
	choices_set(&F[K_PIXELS], pixels_s, (int)(sizeof pixels_s / sizeof *pixels_s), "1 MP");
	field(K_BATCH, F_INT, "batch_size", "batch", "pictures per request, seeds counting up");
	number(K_BATCH, 1, 1, 16, 1, 0);
	field(K_S_SAMPLING, F_SECTION, NULL, "sampling", NULL);
	field(K_STEPS, F_INT, "steps", "steps", "denoising steps");
	number(K_STEPS, 40, 1, 200, 1, 0); /* the maker's pipeline: 40 steps, no guidance */
	field(K_CFG, F_FLOAT, "cfg_scale", "cfg", "guidance: 1 (the model's default) is none; a negative prompt needs more");
	number(K_CFG, 1, 1, 30, 0.5, 1);
	field(K_SEED, F_SEED, "seed", "seed", "r (C-c n) draws a new seed, x (C-c x) random per painting, or type a number");
	F[K_SEED].seed = 42;
	field(K_SAMPLER, F_CHOICE, "sampler_name", "sampler", "the integrator");
	choices_set(&F[K_SAMPLER], samplers, 1, NULL);
	field(K_SCHED, F_CHOICE, "scheduler", "scheduler", "the sigma schedule");
	choices_set(&F[K_SCHED], scheds, 1, NULL);
	field(K_ETA, F_FLOAT, "eta", "eta", "noise of the stochastic samplers; C-d restores the default");
	number(K_ETA, NAN, 0, 2, 0.05, 2);
	F[K_ETA].nan_ok = 1;
	field(K_SHIFT, F_FLOAT, "flow_shift", "flow shift", "timestep shift; C-d restores the model's");
	number(K_SHIFT, NAN, 0.1, 20, 0.1, 1);
	F[K_SHIFT].nan_ok = 1;
	field(K_RNG, F_CHOICE, "rng", "rng", "the noise generator: cuda matches torch on a GPU");
	choices_set(&F[K_RNG], rngs, 3, "cuda");
	field(K_SRNG, F_CHOICE, "sampler_rng", "sampler rng", "the generator of the samplers' own noise");
	choices_set(&F[K_SRNG], srngs, 4, "same");
	field(K_S_EDIT, F_SECTION, NULL, "edit", NULL);
	field(K_REFS, F_REFS, "extra_images", "references", "the model sees them as <image1>, <image2>... name them so in the prompt; C-c r adds, C-d removes");
	F[K_REFS].maxpics = MAX_REFS;
	field(K_INIT, F_IMAGE, "init_images", "init", "start from this picture instead of noise (C-c i or drop; C-d removes)");
	F[K_INIT].maxpics = 1;
	field(K_STRENGTH, F_FLOAT, "denoising_strength", "strength", "how far from the init picture: 0 keeps it, 1 ignores it");
	number(K_STRENGTH, 0.75, 0, 1, 0.05, 2);
	field(K_MASK, F_IMAGE, "mask", "mask", "white is repainted, black kept (C-c m or drop; C-d removes)");
	F[K_MASK].maxpics = 1;
	field(K_INVERT, F_BOOL, "inpainting_mask_invert", "invert mask", "repaint the black instead");
	field(K_S_HIRES, F_SECTION, NULL, "hires", NULL);
	field(K_HIRES, F_BOOL, "enable_hr", "hires fix", "a second pass at a larger size");
	field(K_HR_SCALE, F_FLOAT, "hr_scale", "scale", "the second pass's size");
	number(K_HR_SCALE, 2, 1, 4, 0.25, 2);
	field(K_HR_STEPS, F_INT, "hr_steps", "steps", "steps of the second pass, 0 for the same");
	number(K_HR_STEPS, 0, 0, 200, 1, 0);
	field(K_HR_STRENGTH, F_FLOAT, NULL, "strength", "how much the second pass may change");
	number(K_HR_STRENGTH, 0.7, 0, 1, 0.05, 2);
	{
		static const char *ups[] = { "Latent", "Latent (nearest)", "Latent (nearest-exact)", "Latent (antialiased)",
			"Latent (bicubic)", "Latent (bicubic antialiased)", "Lanczos", "Nearest" };
		field(K_HR_UPSCALER, F_CHOICE, "hr_upscaler", "upscaler", "how the first pass is enlarged: in the latent, or as pixels");
		choices_set(&F[K_HR_UPSCALER], ups, 8, "Latent");
	}
	field(K_S_MORE, F_SECTION, NULL, "more", NULL);
	field(K_SYSTEM, F_LINE, "system_prompt", "system", "the text encoder's system turn (empty: the model's)");
	field(K_SARGS, F_LINE, "sampler_args", "sampler args", "k=v,k=v passed to the sampler and scheduler");
}

/* the name of a row in M-x set-<name> (toggle-<name> for a switch), and the longer text the
 * help pane shows for it */
static const char *const field_cmd[NFIELDS] = {
	[K_PROMPT] = "prompt", [K_NEG] = "negative-prompt", [K_SIZE] = "size", [K_ASPECT] = "aspect",
	[K_PIXELS] = "pixels", [K_BATCH] = "batch", [K_STEPS] = "steps", [K_CFG] = "cfg", [K_SEED] = "seed",
	[K_SAMPLER] = "sampler", [K_SCHED] = "scheduler", [K_ETA] = "eta", [K_SHIFT] = "flow-shift", [K_RNG] = "rng",
	[K_SRNG] = "sampler-rng", [K_REFS] = "references", [K_INIT] = "init-picture", [K_STRENGTH] = "strength",
	[K_MASK] = "mask", [K_INVERT] = "invert-mask", [K_HIRES] = "hires-fix", [K_HR_UPSCALER] = "hires-upscaler",
	[K_HR_SCALE] = "hires-scale", [K_HR_STEPS] = "hires-steps", [K_HR_STRENGTH] = "hires-strength",
	[K_SYSTEM] = "system-prompt", [K_SARGS] = "sampler-args",
};

static const char *const field_doc[NFIELDS] = {
	[K_PROMPT] = "What to draw, in plain sentences; the model reads lettering in quotes (\"Merry Christmas\") "
		"and paints it. With reference pictures, name them as the model sees them: <image1>, <image2>... "
		"in the order of the references row (C-c 1 ... C-c 9 type them). The line under the prompt shows "
		"which ones it names. C-j or S-RET starts a new line, RET goes to the next row.",
	[K_NEG] = "What to steer away from. It is used only with guidance: at cfg 1 (the model's default) "
		"there is no guidance and the negative prompt does nothing - raise cfg to 3-5 for it.",
	[K_SIZE] = "The picture's width and height in pixels. C-f / C-b (Right / Left) step it in its shape, "
		"S-Right / S-Left four times as far; or type 1280x720 and RET. aspect and pixels follow it.",
	[K_ASPECT] = "The shape. Changing it keeps the pixel count; the sizes are the model's own for each shape.",
	[K_PIXELS] = "The pixel count. 1 MP is the model's default; 4 MP gives its native 2K sizes and takes "
		"about five times as long.",
	[K_BATCH] = "How many pictures one painting makes; their seeds count up from the seed row. M-p / M-n "
		"step through them afterwards.",
	[K_STEPS] = "Denoising steps. 40 is the maker's default; fewer is faster and rougher.",
	[K_CFG] = "Classifier-free guidance. 1 is none, as the maker's pipeline runs; above 1 each step runs "
		"twice (twice as long) and the negative prompt takes effect.",
	[K_SEED] = "The starting noise. The same seed and settings give the same picture. r (or C-c n) draws "
		"a new one, x (or C-c x) makes it random for every painting, or type a number.",
	[K_SAMPLER] = "The integrator that walks from noise to the picture. euler is the maker's.",
	[K_SCHED] = "How the noise level falls over the steps. default is the model's own.",
	[K_ETA] = "How much fresh noise the stochastic (ancestral, sde) samplers add each step. C-d: default.",
	[K_SHIFT] = "Shifts the schedule toward high noise. Empty (C-d) uses the model's own, which follows "
		"the picture size.",
	[K_RNG] = "The noise generator. cuda gives the same noise as torch on a GPU for the same seed.",
	[K_SRNG] = "The generator of the samplers' own noise; same uses the rng row's.",
	[K_REFS] = "Pictures the model looks at while it paints: people, objects, styles or scenes to take "
		"from. The model sees them as <image1>, <image2>... in the order of this row; write those names "
		"in the prompt, for example \"the cat from <image1> asleep on the sofa of <image2>\". "
		"C-c r (or C-x C-f here) adds a file, drop files from a file manager, C-c R takes the picture on "
		"the canvas; C-b / C-f select one, C-d removes it. Without an init picture the size takes the "
		"last reference's shape.",
	[K_INIT] = "img2img: the painting starts from this picture instead of from noise; strength says how "
		"far it may go; the size takes its shape. Unlike a reference it is not named in the prompt.",
	[K_STRENGTH] = "With an init picture: 0 keeps it, 1 ignores it, 0.5-0.75 restyles it.",
	[K_MASK] = "With an init picture: only the white part is repainted, the black part is kept "
		"(invert mask swaps them).",
	[K_INVERT] = "Repaint the black part of the mask instead of the white.",
	[K_HIRES] = "Paint at the size, enlarge by scale, then paint again over it with a few steps: more "
		"detail at large sizes.",
	[K_HR_UPSCALER] = "How the first picture is enlarged before the second pass.",
	[K_HR_SCALE] = "How much larger the second pass is.",
	[K_HR_STEPS] = "Steps of the second pass; 0 uses the steps row.",
	[K_HR_STRENGTH] = "How much the second pass may change the enlarged picture.",
	[K_SYSTEM] = "The text encoder's system turn; empty uses the model's.",
	[K_SARGS] = "Extra k=v,k=v settings passed to the sampler and scheduler.",
};

/* which <imageN> a prompt names: <image2>, image 2, picture 2 (any case); bit N-1 of the mask,
 * and the largest N named (or 0) */
typedef void (*span_fn)(void *u, size_t from, size_t to, int n);

static int
named_refs_spans(const char *s, unsigned long long *mask, span_fn fn, void *u)
{
	int top = 0;
	*mask = 0;
	for(const char *p = s; *p; p++) {
		const char *w, *b = p;
		char *e;
		long v;
		if(!g_ascii_strncasecmp(p, "image", 5)) w = p + 5;
		else if(!g_ascii_strncasecmp(p, "picture", 7)) w = p + 7;
		else continue;
		if(p > s && g_ascii_isalpha(p[-1])) continue;
		while(*w == ' ' || *w == '_' || *w == '#') w++;
		if(!g_ascii_isdigit(*w)) continue;
		v = strtol(w, &e, 10);
		if(v < 1 || v > 64) continue;
		if(b > s && b[-1] == '<' && *e == '>') b--, e++;
		*mask |= 1ull << (v - 1);
		if(v > top) top = (int)v;
		if(fn) fn(u, (size_t)(b - s), (size_t)(e - s), (int)v);
		p = e - 1;
	}
	return top;
}

static int
named_refs(const char *s, unsigned long long *mask)
{
	return named_refs_spans(s, mask, NULL, NULL);
}

/* a side length the server takes: the nearest multiple, inside [multiple, max]; NaN gives the
 * least. size_multiple >= 1 and size_max >= size_multiple always (caps_apply sees to it). */
static int
size_snap(double v)
{
	const int m = size_multiple, top = size_max / m * m;
	double r = round(v / m) * m;
	if(!(r >= m)) return m;
	return r > top ? top : (int)r;
}

/* the other way round, after the size was set directly: the aspect preset it has (else
 * free) and the nearest pixel budget */
static void
shape_from_size(void)
{
	const Field *s = &F[K_SIZE];
	const int na = (int)(sizeof aspects / sizeof *aspects), np = (int)(sizeof pixels_v / sizeof *pixels_v);
	if(s->w <= 0 || s->h <= 0) return;
	const double a = (double)s->w / s->h, mp = (double)s->w * s->h / (1024.0 * 1024.0);
	F[K_ASPECT].ch = na - 1;
	for(int i = 0; i < na - 1; i++)
		if(fabs(a / aspect_v[i] - 1) < 0.02) { F[K_ASPECT].ch = i; break; }
	int best = 0;
	for(int i = 1; i < np; i++)
		if(fabs(log(pixels_v[i] / mp)) < fabs(log(pixels_v[best] / mp))) best = i;
	F[K_PIXELS].ch = best;
}

static int
visible(int k)
{
	return !F[k].hidden;
}

/* ----------------------------------------------------------------- network
 *
 * One request at a time, on a thread: the POST blocks there while a second thread asks
 * /sdapi/v1/progress every 0.4 s for the step and the server's preview. The main loop is
 * woken through a pipe and reads the shared state under the lock. */

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static int wake_fd[2] = { -1, -1 };  /* no pipe in -R: nothing to wake */

static void
wake(void)
{
	char c = 1;
	if(wake_fd[1] < 0) return;
	if(write(wake_fd[1], &c, 1) < 0) {}
}

static size_t
curl_sink(char *p, size_t sz, size_t n, void *u)
{
	buf_add(u, p, sz * n);
	return sz * n;
}

/* curl asks this about once a second, more often while bytes move: nonzero aborts */
static int
curl_stop(void *u, curl_off_t dltotal, curl_off_t dlnow, curl_off_t ultotal, curl_off_t ulnow)
{
	int stop;
	(void)dltotal, (void)dlnow, (void)ultotal, (void)ulnow;
	pthread_mutex_lock(&lock);
	stop = *(int *)u;
	pthread_mutex_unlock(&lock);
	return stop;
}

/* GET or (body != NULL) POST; returns the HTTP status, 0 if unreachable or stopped. The
 * transfer ends early once *stop (read under the lock) is set. */
static long
http(const char *path, const char *body, Buf *out, long timeout_s, int *stop)
{
	CURL *c = curl_easy_init();
	struct curl_slist *h = NULL;
	char url[2048];
	long code = 0;
	out->n = 0;
	buf_add(out, "", 0);
	if(!c) return 0;
	snprintf(url, sizeof url, "%s%s%s", strncmp(server, "http", 4) ? "http://" : "", server, path);
	curl_easy_setopt(c, CURLOPT_URL, url);
	if(stop) {
		curl_easy_setopt(c, CURLOPT_XFERINFOFUNCTION, curl_stop);
		curl_easy_setopt(c, CURLOPT_XFERINFODATA, (void *)stop);
		curl_easy_setopt(c, CURLOPT_NOPROGRESS, 0L);
	}
	curl_easy_setopt(c, CURLOPT_WRITEFUNCTION, curl_sink);
	curl_easy_setopt(c, CURLOPT_WRITEDATA, out);
	curl_easy_setopt(c, CURLOPT_NOSIGNAL, 1L);
	curl_easy_setopt(c, CURLOPT_CONNECTTIMEOUT, 5L);
	if(timeout_s) curl_easy_setopt(c, CURLOPT_TIMEOUT, timeout_s);
	if(body) {
		h = curl_slist_append(h, "Content-Type: application/json");
		curl_easy_setopt(c, CURLOPT_HTTPHEADER, h);
		curl_easy_setopt(c, CURLOPT_POSTFIELDS, body);
		curl_easy_setopt(c, CURLOPT_POSTFIELDSIZE, (long)strlen(body));
	}
	if(curl_easy_perform(c) == CURLE_OK)
		curl_easy_getinfo(c, CURLINFO_RESPONSE_CODE, &code);
	curl_slist_free_all(h);
	curl_easy_cleanup(c);
	return code;
}

/* a finished picture with the request that made it */
typedef struct {
	Pic pic;
	char *params;              /* the request's JSON, images stripped */
	long long seed;
	double secs;
	int w, h;
} Result;

static Result hist[MAX_HIST];
static int nhist, shown = -1;  /* shown: the history index on the canvas, -1 none */

enum { S_IDLE, S_BUSY, S_DONE, S_ERROR, S_CANCEL, S_OFFLINE };
static int state = S_OFFLINE;
static char message[512];
static const Color *message_color = &c_dim;
static double message_time;

/* One job at a time. The main thread alone writes running, cancel, body, params, seed and
 * endpoint (before the job thread starts). The rest is shared and under the lock: stop ends
 * the progress thread, abort the POST; preview is handed from the progress thread to the main
 * thread, which keeps its own copy (live) to draw; reply, code and done are published by the
 * job thread after the progress thread has ended. */
static struct {
	int running, cancel, stop, abort;
	int step, steps, step0;
	double t0, t_first;        /* request start, the first step seen (step0) */
	double t_change;           /* when the step counter last moved */
	/* the server's own estimate (qi: /sdapi/v1/progress "qi"), as of t_est */
	int est, est_measured, image, images;
	double est_per, est_left, t_est;
	char phase[24];
	char local[64];            /* pinsel's own phase before the server's: encoding, sending */
	json_object *req;          /* the request without its pictures, until the thread sends it */
	struct { const char *key; int as_string, n; unsigned char *b[MAX_REFS]; size_t nb[MAX_REFS]; } sets[3];
	int nsets;
	double t_cancel;           /* when Esc asked the server to stop */
	Pic preview;
	int preview_new;
	char *body;                /* the request */
	char *params;              /* the request as stored with its pictures, images named */
	long long seed;            /* the seed asked for, -1 random */
	const char *endpoint;
	Buf reply;
	long code;
	int done;
} job;
static Pic live;               /* the preview on the canvas: the main thread's */

static char model_name[256] = "";
static int caps_qi;            /* the server answered /qi/v1/capabilities */

static void
set_message(const Color *c, const char *fmt, ...)
{
	va_list ap;
	va_start(ap, fmt);
	vsnprintf(message, sizeof message, fmt, ap);
	va_end(ap);
	message_color = c;
	message_time = now();
}

/* seconds as "42 s", "6m 05s", "1h 02m" */
static void
duration(char *d, size_t n, double s)
{
	long t = lround(s);
	if(t >= 3600) snprintf(d, n, "%ldh %02ldm", t / 3600, t % 3600 / 60);
	else if(t >= 60) snprintf(d, n, "%ldm %02lds", t / 60, t % 60);
	else snprintf(d, n, "%ld s", t);
}

static void *
progress_thread(void *arg)
{
	Buf r = { 0 };
	(void)arg;
	for(;;) {
		struct timespec ts = { 0, 400 * 1000000L };
		int run;
		nanosleep(&ts, NULL);
		pthread_mutex_lock(&lock);
		run = !job.stop;
		pthread_mutex_unlock(&lock);
		if(!run) break;
		if(http("/sdapi/v1/progress?skip_current_image=false", NULL, &r, 5, &job.stop) != 200) continue;
		json_object *j = json_tokener_parse(r.d), *st, *v, *img;
		if(!j) continue;
		pthread_mutex_lock(&lock);
		if(json_object_object_get_ex(j, "state", &st)) {
			int step = job.step, steps = job.steps;
			if(json_object_object_get_ex(st, "sampling_step", &v)) step = json_object_get_int(v);
			if(json_object_object_get_ex(st, "sampling_steps", &v)) steps = json_object_get_int(v);
			/* the step clock starts at the first step seen; a counter that goes back (the
			 * server moved on to the next picture, or to ours from a request queued before
			 * it) starts it again */
			if(step < job.step || steps != job.steps) job.t_first = 0, job.step0 = 0;
			if(step > 0 && job.t_first == 0) job.t_first = now(), job.step0 = step;
			if(step != job.step) job.t_change = now();
			job.step = step;
			job.steps = steps;
			if(step > 0) job.local[0] = 0;
		}
		/* qi's estimate: measured step times, the decode, the pictures to come */
		json_object *q;
		if(json_object_object_get_ex(j, "qi", &q) && json_object_is_type(q, json_type_object) &&
		   json_object_object_get_ex(q, "eta", &v)) {
			job.est = 1;
			job.est_left = json_object_get_double(v);
			job.t_est = now();
			if(json_object_object_get_ex(q, "step_seconds", &v)) job.est_per = json_object_get_double(v);
			job.est_measured = json_object_object_get_ex(q, "measured", &v) && json_object_get_boolean(v);
			if(json_object_object_get_ex(q, "image", &v)) job.image = json_object_get_int(v);
			if(json_object_object_get_ex(q, "images", &v)) job.images = json_object_get_int(v);
			if(json_object_object_get_ex(q, "phase", &v) && json_object_is_type(v, json_type_string))
				snprintf(job.phase, sizeof job.phase, "%s", json_object_get_string(v));
			if(job.phase[0]) job.local[0] = 0;   /* the server has it */
		}
		pthread_mutex_unlock(&lock);
		if(json_object_object_get_ex(j, "current_image", &img) && json_object_is_type(img, json_type_string) &&
		   json_object_get_string_len(img) > 0) {
			unsigned char *b;
			size_t n = b64_decode(json_object_get_string(img), &b);
			Pic p = { 0 };
			if(!pic_from_bytes(&p, b, n, "preview.png")) {
				pthread_mutex_lock(&lock);
				pic_free(&job.preview);
				job.preview = p;
				job.preview_new = 1;
				pthread_mutex_unlock(&lock);
			}
			free(b);
		}
		json_object_put(j);
		wake();
	}
	free(r.d);
	return NULL;
}

/* the POST; the progress thread is stopped and joined before the reply is published, so once
 * the main thread sees done no other thread touches the job */
static void *
job_thread(void *arg)
{
	pthread_t pt;
	Buf r = { 0 };
	long code;
	int progress;
	(void)arg;
	/* the pictures into the request here, not on the main thread: base64 of a camera's photo
	 * is tens of megabytes; the status bar says so meanwhile */
	{
		size_t total = 0;
		char *body;
		for(int i = 0; i < job.nsets; i++)
			for(int k = 0; k < job.sets[i].n; k++) total += job.sets[i].nb[k];
		if(total) {
			pthread_mutex_lock(&lock);
			snprintf(job.local, sizeof job.local, "encoding pictures (%.1f MB)", total / 1e6);
			pthread_mutex_unlock(&lock);
			wake();
		}
		for(int i = 0; i < job.nsets; i++) {
			json_object *a = job.sets[i].as_string ? NULL : json_object_new_array();
			for(int k = 0; k < job.sets[i].n; k++) {
				char *b = b64_encode(job.sets[i].b[k], job.sets[i].nb[k]);
				if(a) json_object_array_add(a, json_object_new_string(b));
				else json_object_object_add(job.req, job.sets[i].key, json_object_new_string(b));
				free(b);
				free(job.sets[i].b[k]);
				job.sets[i].b[k] = NULL;
			}
			if(a) json_object_object_add(job.req, job.sets[i].key, a);
		}
		/* base64 has many '/': unescaped, the body is smaller and quicker to write */
		body = xstrdup(json_object_to_json_string_ext(job.req, JSON_C_TO_STRING_PLAIN | JSON_C_TO_STRING_NOSLASHESCAPE));
		json_object_put(job.req);
		job.req = NULL;
		pthread_mutex_lock(&lock);
		job.body = body;
		if(total) snprintf(job.local, sizeof job.local, "sending %.1f MB", strlen(body) / 1e6);
		pthread_mutex_unlock(&lock);
		wake();
	}
	progress = !pthread_create(&pt, NULL, progress_thread, NULL);
	code = http(job.endpoint, job.body, &r, 0, &job.abort);
	pthread_mutex_lock(&lock);
	job.stop = 1;
	pthread_mutex_unlock(&lock);
	if(progress) pthread_join(pt, NULL);
	pthread_mutex_lock(&lock);
	job.reply = r;
	job.code = code;
	job.done = 1;
	pthread_mutex_unlock(&lock);
	wake();
	return NULL;
}

/* asks the server to stop painting; it still answers the POST, with what it has */
static void *
interrupt_thread(void *arg)
{
	Buf r = { 0 };
	(void)arg;
	http("/sdapi/v1/interrupt", "{}", &r, 5, NULL);
	free(r.d);
	return NULL;
}

/* the server's knobs: sampler and scheduler names, and (qi) the model's features and limits */
static struct {
	int done, ok, fetching;
	char **samplers, **scheds;
	int nsamplers, nscheds;
	json_object *qi;
} caps;

/* the size from the pixel budget and the aspect */
static void
size_from_shape(void)
{
	Field *s = &F[K_SIZE];
	double a = aspect_v[F[K_ASPECT].ch], px = pixels_v[F[K_PIXELS].ch] * 1024 * 1024;
	json_object *t, *e;
	if(a <= 0) return;
	/* the server's sizes for the model (qi: the maker's table at 1 and 4 MP) */
	if(caps.qi && json_object_object_get_ex(caps.qi, pixels_v[F[K_PIXELS].ch] == 1 ? "aspect_sizes" :
		pixels_v[F[K_PIXELS].ch] == 4 ? "native_sizes" : "-", &t) &&
		json_object_object_get_ex(t, aspects[F[K_ASPECT].ch], &e) && json_object_is_type(e, json_type_array) &&
		json_object_array_length(e) == 2) {
		s->w = size_snap(json_object_get_int(json_object_array_get_idx(e, 0)));
		s->h = size_snap(json_object_get_int(json_object_array_get_idx(e, 1)));
		return;
	}
	s->w = size_snap(sqrt(px * a));
	s->h = size_snap(sqrt(px / a));
}

/* an edit paints at its last reference's shape (the maker's pipeline does, at 1 MP), unless
 * an init picture sets the size; sides rounded to 32 */
static void
size_from_reference(void)
{
	const Field *r = &F[K_REFS];
	Field *s = &F[K_SIZE];
	const int m = size_multiple > 32 ? size_multiple : 32;
	double a, px = pixels_v[F[K_PIXELS].ch] * 1024 * 1024;
	if(!r->npics || F[K_INIT].npics || r->pics[r->npics - 1].w <= 0 || r->pics[r->npics - 1].h <= 0) return;
	a = (double)r->pics[r->npics - 1].w / r->pics[r->npics - 1].h;
	s->w = size_snap(lround(sqrt(px * a) / m) * m);
	s->h = size_snap(lround(sqrt(px / a) / m) * m);
	shape_from_size();
}

/* an init picture: the size takes its shape, at its own pixel count up to the pixels row's,
 * in sides of 32 (the VAE's encoder) */
static void
size_from_init(void)
{
	const Field *r = &F[K_INIT];
	Field *s = &F[K_SIZE];
	const int m = size_multiple > 32 ? size_multiple : 32;
	double a, px;
	if(!r->npics || r->pics[0].w <= 0 || r->pics[0].h <= 0) return;
	px = fmin((double)r->pics[0].w * r->pics[0].h, pixels_v[F[K_PIXELS].ch] * 1024 * 1024);
	a = (double)r->pics[0].w / r->pics[0].h;
	s->w = size_snap(lround(sqrt(px * a) / m) * m);
	s->h = size_snap(lround(sqrt(px / a) / m) * m);
	shape_from_size();
}


static void
strv_free(char **v, int n)
{
	for(int i = 0; i < n; i++) free(v[i]);
	free(v);
}

static char **
names_of(json_object *arr, int *n)
{
	char **out;
	int len = arr && json_object_is_type(arr, json_type_array) ? (int)json_object_array_length(arr) : 0;
	out = xmalloc(sizeof(char *) * (size_t)(len ? len : 1));
	*n = 0;
	for(int i = 0; i < len; i++) {
		json_object *e = json_object_array_get_idx(arr, i), *nm;
		const char *s = NULL;
		if(json_object_is_type(e, json_type_string)) s = json_object_get_string(e);
		else if(json_object_object_get_ex(e, "name", &nm)) s = json_object_get_string(nm);
		if(s && *s) out[(*n)++] = xstrdup(s);
	}
	return out;
}

/* asks everything into locals, then replaces the whole answer at once: a server that stopped
 * answering leaves ok 0 and no lists */
static void servers_remember(const char *s);
static unsigned server_gen;    /* counts connects: an answer of the server before is dropped */

static void *
caps_thread(void *arg)
{
	Buf r = { 0 };
	json_object *j, *v, *qi;
	char **samplers, **scheds;
	int nsamplers, nscheds, ok;
	unsigned gen;
	(void)arg;
again:
	qi = NULL, samplers = scheds = NULL, nsamplers = nscheds = ok = 0;
	pthread_mutex_lock(&lock);
	gen = server_gen;
	pthread_mutex_unlock(&lock);
	if(http("/qi/v1/capabilities", NULL, &r, 10, NULL) == 200 && (qi = json_tokener_parse(r.d))) {
		ok = 1;
		if(json_object_object_get_ex(qi, "samplers", &v)) samplers = names_of(v, &nsamplers);
		if(json_object_object_get_ex(qi, "schedulers", &v)) scheds = names_of(v, &nscheds);
	}
	if(!ok || !nsamplers) {
		if(http("/sdapi/v1/samplers", NULL, &r, 10, NULL) == 200 && (j = json_tokener_parse(r.d))) {
			strv_free(samplers, nsamplers);
			samplers = names_of(j, &nsamplers);
			ok = 1;
			json_object_put(j);
		}
		if(http("/sdapi/v1/schedulers", NULL, &r, 10, NULL) == 200 && (j = json_tokener_parse(r.d))) {
			strv_free(scheds, nscheds);
			scheds = names_of(j, &nscheds);
			json_object_put(j);
		}
	}
	pthread_mutex_lock(&lock);
	if(gen != server_gen) {
		/* connected elsewhere meanwhile: ask the new one */
		pthread_mutex_unlock(&lock);
		if(qi) json_object_put(qi);
		strv_free(samplers, nsamplers);
		strv_free(scheds, nscheds);
		goto again;
	}
	if(caps.qi) json_object_put(caps.qi);
	strv_free(caps.samplers, caps.nsamplers);
	strv_free(caps.scheds, caps.nscheds);
	caps.qi = qi;
	caps.samplers = samplers, caps.nsamplers = nsamplers;
	caps.scheds = scheds, caps.nscheds = nscheds;
	caps.ok = ok;
	caps.done = 1;
	caps.fetching = 0;
	pthread_mutex_unlock(&lock);
	free(r.d);
	wake();
	return NULL;
}

/* one question at a time: F5 while one is out does nothing more */
static void
caps_fetch(void)
{
	pthread_t t;
	int busy;
	pthread_mutex_lock(&lock);
	busy = caps.fetching;
	caps.fetching = 1;
	pthread_mutex_unlock(&lock);
	if(busy) return;
	if(pthread_create(&t, NULL, caps_thread, NULL)) {
		pthread_mutex_lock(&lock);
		caps.fetching = 0;
		pthread_mutex_unlock(&lock);
		return;
	}
	pthread_detach(t);
}

static int
feature(const char *name, int dflt)
{
	json_object *f, *v;
	if(!caps.qi || !json_object_object_get_ex(caps.qi, "features", &f) || !json_object_object_get_ex(f, name, &v))
		return dflt;
	return json_object_get_boolean(v);
}

static double
cap_num(const char *path, double dflt)
{
	json_object *o = caps.qi, *v;
	char key[64];
	const char *p = path, *dot;
	while(o && (dot = strchr(p, '.'))) {
		snprintf(key, sizeof key, "%.*s", (int)(dot - p), p);
		if(!json_object_object_get_ex(o, key, &o)) return dflt;
		p = dot + 1;
	}
	if(!o || !json_object_object_get_ex(o, p, &v)) return dflt;
	return json_object_get_double(v);
}

static const char *
cap_str(const char *path, const char *dflt)
{
	json_object *o = caps.qi, *v;
	char key[64];
	const char *p = path, *dot;
	while(o && (dot = strchr(p, '.'))) {
		snprintf(key, sizeof key, "%.*s", (int)(dot - p), p);
		if(!json_object_object_get_ex(o, key, &o)) return dflt;
		p = dot + 1;
	}
	if(!o || !json_object_object_get_ex(o, p, &v) || !json_object_is_type(v, json_type_string)) return dflt;
	return json_object_get_string(v);
}

static void set_focus(int k);

/* the capabilities arrived: lists, limits, what is shown; the server's defaults only the first
 * time it answers, so F5 keeps what was set since */
static void
caps_apply(void)
{
	static int first = 1;
	pthread_mutex_lock(&lock);
	if(!caps.ok) {
		pthread_mutex_unlock(&lock);
		if(!job.running) state = S_OFFLINE;
		set_message(&c_error, "%s does not answer - F5 asks again, C-c c connects to another", server);
		return;
	}
	if(caps.nsamplers)
		choices_set(&F[K_SAMPLER], (const char *const *)caps.samplers, caps.nsamplers, first ? cap_str("defaults.sampler", NULL) : NULL);
	if(caps.nscheds)
		choices_set(&F[K_SCHED], (const char *const *)caps.scheds, caps.nscheds, first ? cap_str("defaults.scheduler", NULL) : NULL);
	caps_qi = caps.qi != NULL;
	/* the limits, each time (a plain WebUI server gets pinsel's own); a 0, null or string
	 * multiple would divide by zero */
	snprintf(model_name, sizeof model_name, "%s", cap_str("model", ""));
	size_multiple = (int)fmin(1024, fmax(1, cap_num("limits.size_multiple", 16)));
	size_max = (int)fmin(1 << 16, fmax(size_multiple, cap_num("limits.size_max", 4096)));
	F[K_REFS].maxpics = (int)fmin(MAX_REFS, fmax(0, cap_num("limits.max_ref_images", MAX_REFS)));
	F[K_STEPS].hi = fmax(F[K_STEPS].lo, cap_num("limits.steps_max", 200));
	F[K_BATCH].hi = fmax(F[K_BATCH].lo, cap_num("limits.batch_max", 16));
	if(first) {
		F[K_STEPS].v = cap_num("defaults.steps", F[K_STEPS].v);
		F[K_CFG].v = cap_num("defaults.cfg_scale", F[K_CFG].v);
		F[K_SIZE].w = (int)fmin(1 << 16, cap_num("defaults.width", F[K_SIZE].w));
		F[K_SIZE].h = (int)fmin(1 << 16, cap_num("defaults.height", F[K_SIZE].h));
		shape_from_size();
	}
	for(int k = K_BATCH; k <= K_CFG; k++)
		if(F[k].kind == F_INT || F[k].kind == F_FLOAT) F[k].v = fmin(F[k].hi, fmax(F[k].lo, F[k].v));
	F[K_SIZE].w = size_snap(F[K_SIZE].w);
	F[K_SIZE].h = size_snap(F[K_SIZE].h);
	first = 0;
	/* what the model has; a plain WebUI server gets the WebUI fields */
	F[K_REFS].hidden = !feature("ref_images", !caps_qi);
	F[K_INIT].hidden = F[K_STRENGTH].hidden = !feature("img2img", 1);
	F[K_MASK].hidden = F[K_INVERT].hidden = !feature("mask", 1);
	F[K_S_EDIT].hidden = F[K_REFS].hidden && F[K_INIT].hidden && F[K_MASK].hidden;
	F[K_HIRES].hidden = F[K_HR_SCALE].hidden = F[K_HR_STEPS].hidden = F[K_HR_STRENGTH].hidden =
		F[K_HR_UPSCALER].hidden = !feature("hires", 1);
	if(caps.qi) {
		json_object *u;
		if(json_object_object_get_ex(caps.qi, "hr_upscalers", &u)) {
			int nu;
			char **names = names_of(u, &nu);
			if(nu) choices_set(&F[K_HR_UPSCALER], (const char *const *)names, nu, "Latent");
			for(int i = 0; i < nu; i++) free(names[i]);
			free(names);
		}
	}
	F[K_S_HIRES].hidden = F[K_HIRES].hidden;
	F[K_ETA].hidden = !feature("eta", 1);
	F[K_SHIFT].hidden = !feature("flow_shift", 1);
	F[K_RNG].hidden = F[K_SRNG].hidden = !feature("rng", caps_qi);
	F[K_SYSTEM].hidden = !feature("system_prompt", caps_qi);
	F[K_SARGS].hidden = !feature("sampler_args", caps_qi);
	F[K_S_MORE].hidden = F[K_SYSTEM].hidden && F[K_SARGS].hidden;
	pthread_mutex_unlock(&lock);
	/* the focused row may have gone: the next shown one, else the one before */
	if(!visible(focus) || F[focus].kind == F_SECTION) {
		int k = focus;
		while(k < NFIELDS && (!visible(k) || F[k].kind == F_SECTION)) k++;
		if(k == NFIELDS)
			for(k = focus; k > 0 && (!visible(k) || F[k].kind == F_SECTION); k--) {}
		set_focus(k);
	}
	if(state == S_OFFLINE) state = S_IDLE;
	set_message(&c_ok, "%s ready%s%s", server, *model_name ? " - " : "", model_name);
	if(wake_fd[1] >= 0) servers_remember(server);  /* a server that answered is offered by C-c c (not in -R) */
}

/* ------------------------------------------------------------------ request */

static long long
seed_value(void)
{
	return F[K_SEED].seed < 0 ? -1 : F[K_SEED].seed;
}

static void
add_pics(json_object *o, const char *key, const Field *f, int as_string)
{
	if(!f->npics || f->hidden) return;
	if(as_string) {
		char *b = b64_encode(f->pics[0].bytes, f->pics[0].nbytes);
		json_object_object_add(o, key, json_object_new_string(b));
		free(b);
		return;
	}
	json_object *a = json_object_new_array();
	for(int i = 0; i < f->npics; i++) {
		char *b = b64_encode(f->pics[i].bytes, f->pics[i].nbytes);
		json_object_array_add(a, json_object_new_string(b));
		free(b);
	}
	json_object_object_add(o, key, a);
}

/* the request; with images if with_images (the stored copy of a result keeps it without) */
static json_object *
request_json(int with_images)
{
	json_object *o = json_object_new_object();
	const int img2img = F[K_INIT].npics && !F[K_INIT].hidden;
	json_object_object_add(o, "prompt", json_object_new_string(buf_str(&F[K_PROMPT].text)));
	json_object_object_add(o, "negative_prompt", json_object_new_string(buf_str(&F[K_NEG].text)));
	json_object_object_add(o, "width", json_object_new_int(F[K_SIZE].w));
	json_object_object_add(o, "height", json_object_new_int(F[K_SIZE].h));
	json_object_object_add(o, "batch_size", json_object_new_int((int)F[K_BATCH].v));
	json_object_object_add(o, "steps", json_object_new_int((int)F[K_STEPS].v));
	json_object_object_add(o, "cfg_scale", json_object_new_double(F[K_CFG].v));
	json_object_object_add(o, "seed", json_object_new_int64(seed_value()));
	json_object_object_add(o, "sampler_name", json_object_new_string(F[K_SAMPLER].choices[F[K_SAMPLER].ch]));
	if(strcmp(F[K_SCHED].choices[F[K_SCHED].ch], "default"))
		json_object_object_add(o, "scheduler", json_object_new_string(F[K_SCHED].choices[F[K_SCHED].ch]));
	if(!F[K_ETA].hidden && !isnan(F[K_ETA].v)) json_object_object_add(o, "eta", json_object_new_double(F[K_ETA].v));
	if(!F[K_SHIFT].hidden && !isnan(F[K_SHIFT].v)) json_object_object_add(o, "flow_shift", json_object_new_double(F[K_SHIFT].v));
	if(!F[K_RNG].hidden) json_object_object_add(o, "rng", json_object_new_string(F[K_RNG].choices[F[K_RNG].ch]));
	if(!F[K_SRNG].hidden && F[K_SRNG].ch)
		json_object_object_add(o, "sampler_rng", json_object_new_string(F[K_SRNG].choices[F[K_SRNG].ch]));
	if(!F[K_SYSTEM].hidden && F[K_SYSTEM].text.n)
		json_object_object_add(o, "system_prompt", json_object_new_string(buf_str(&F[K_SYSTEM].text)));
	if(!F[K_SARGS].hidden && F[K_SARGS].text.n)
		json_object_object_add(o, "sampler_args", json_object_new_string(buf_str(&F[K_SARGS].text)));
	if(img2img) {
		json_object_object_add(o, "denoising_strength", json_object_new_double(F[K_STRENGTH].v));
		if(F[K_MASK].npics && !F[K_MASK].hidden)
			json_object_object_add(o, "inpainting_mask_invert", json_object_new_int(F[K_INVERT].v != 0));
	} else if(!F[K_HIRES].hidden && F[K_HIRES].v) {
		json_object_object_add(o, "enable_hr", json_object_new_boolean(1));
		json_object_object_add(o, "hr_scale", json_object_new_double(F[K_HR_SCALE].v));
		json_object_object_add(o, "hr_steps", json_object_new_int((int)F[K_HR_STEPS].v));
		json_object_object_add(o, "denoising_strength", json_object_new_double(F[K_HR_STRENGTH].v));
		json_object_object_add(o, "hr_upscaler", json_object_new_string(F[K_HR_UPSCALER].choices[F[K_HR_UPSCALER].ch]));
	}
	if(with_images < 0) {
		/* the pictures are added by the job's thread (start_job copies them) */
	} else if(with_images) {
		add_pics(o, "extra_images", &F[K_REFS], 0);
		if(img2img) {
			add_pics(o, "init_images", &F[K_INIT], 0);
			add_pics(o, "mask", &F[K_MASK], 1);
		}
	} else {
		/* in the stored request, the pictures are named */
		json_object *a = json_object_new_array();
		for(int i = 0; i < F[K_REFS].npics; i++) json_object_array_add(a, json_object_new_string(F[K_REFS].pics[i].name));
		json_object_object_add(o, "extra_images", a);
		if(img2img) json_object_object_add(o, "init_images", json_object_new_string(F[K_INIT].pics[0].name));
	}
	return o;
}

/* what a job leaves behind once its reply is read */
static void
job_clear(void)
{
	free(job.body);
	free(job.params);
	free(job.reply.d);
	for(int i = 0; i < job.nsets; i++)
		for(int k = 0; k < job.sets[i].n; k++) free(job.sets[i].b[k]), job.sets[i].b[k] = NULL;
	job.nsets = 0;
	if(job.req) json_object_put(job.req), job.req = NULL;
	job.body = job.params = NULL;
	memset(&job.reply, 0, sizeof job.reply);
}

static void
start_job(void)
{
	pthread_t t;
	json_object *o;
	if(job.running) return;
	if(state == S_OFFLINE) {
		set_message(&c_error, "no server - F5 asks %s again", server);
		return;
	}
	int snapped = 0;
	job_clear();
	/* an init picture goes through the VAE's encoder, which takes sides of 32 (qi refuses
	 * others); the size row shows what is sent */
	if(F[K_INIT].npics && !F[K_INIT].hidden && (F[K_SIZE].w % 32 || F[K_SIZE].h % 32)) {
		const int m = size_multiple > 32 ? size_multiple : 32;
		const int ow = F[K_SIZE].w, oh = F[K_SIZE].h;
		F[K_SIZE].w = (int)fmax(m, round(ow / (double)m) * m);
		F[K_SIZE].h = (int)fmax(m, round(oh / (double)m) * m);
		shape_from_size();
		set_message(&c_dim, "%d × %d is %d × %d with an init picture (sides of 32)", ow, oh, F[K_SIZE].w, F[K_SIZE].h);
		snapped = 1;
	}
	/* the request without its pictures, and copies of their bytes: the thread encodes them */
	job.req = request_json(-1);
	job.nsets = 0;
	{
		const int img2img = F[K_INIT].npics && !F[K_INIT].hidden;
		const struct { const char *key; int k, as_string, on; } want[3] = {
			{ "extra_images", K_REFS, 0, !F[K_REFS].hidden && F[K_REFS].npics },
			{ "init_images", K_INIT, 0, img2img },
			{ "mask", K_MASK, 1, img2img && F[K_MASK].npics && !F[K_MASK].hidden },
		};
		for(int i = 0; i < 3; i++) {
			const Field *f = &F[want[i].k];
			if(!want[i].on) continue;
			job.sets[job.nsets].key = want[i].key;
			job.sets[job.nsets].as_string = want[i].as_string;
			job.sets[job.nsets].n = want[i].as_string ? 1 : f->npics;
			for(int k = 0; k < job.sets[job.nsets].n; k++) {
				job.sets[job.nsets].b[k] = xmalloc(f->pics[k].nbytes);
				memcpy(job.sets[job.nsets].b[k], f->pics[k].bytes, f->pics[k].nbytes);
				job.sets[job.nsets].nb[k] = f->pics[k].nbytes;
			}
			job.nsets++;
		}
	}
	/* the request as it is now goes with the pictures, whatever is edited while they paint */
	o = request_json(0);
	job.params = xstrdup(json_object_to_json_string_ext(o, JSON_C_TO_STRING_PLAIN));
	json_object_put(o);
	job.seed = seed_value();
	job.endpoint = F[K_INIT].npics && !F[K_INIT].hidden ? "/sdapi/v1/img2img" : "/sdapi/v1/txt2img";
	job.cancel = 0;
	pthread_mutex_lock(&lock);
	job.running = 1;
	job.done = job.stop = job.abort = 0;
	job.code = 0;
	job.step = 0;
	job.steps = (int)F[K_STEPS].v;
	job.t0 = now();
	job.t_first = 0;
	job.step0 = 0;
	job.t_change = 0;
	job.est = job.est_measured = job.image = job.images = 0;
	job.phase[0] = 0;
	job.local[0] = 0;
	pic_free(&job.preview);
	job.preview_new = 0;
	pthread_mutex_unlock(&lock);
	pic_free(&live);
	state = S_BUSY;
	if(!snapped) message[0] = 0;
	if(pthread_create(&t, NULL, job_thread, NULL)) {
		pthread_mutex_lock(&lock);
		job.running = 0;
		pthread_mutex_unlock(&lock);
		job_clear();
		state = S_ERROR;
		set_message(&c_error, "cannot start a thread: %s", strerror(errno));
		return;
	}
	pthread_detach(t);
}

/* Esc: the server is asked to stop (on a thread: the UI never waits for HTTP) and answers with
 * what it has; a second Esc, or 10 s without an answer, stops waiting for it */
static void
cancel_job(void)
{
	pthread_t t;
	if(!job.running) return;
	if(job.cancel) {
		pthread_mutex_lock(&lock);
		job.abort = 1;
		pthread_mutex_unlock(&lock);
		set_message(&c_warn, "stopped waiting for %s", server);
		return;
	}
	job.cancel = 1;
	job.t_cancel = now();
	if(!pthread_create(&t, NULL, interrupt_thread, NULL)) pthread_detach(t);
	set_message(&c_warn, "cancelling - Esc (or C-c C-k) again stops waiting");
}

static void zoom_fit(void);

/* the reply arrived: its pictures go to the history and the canvas */
static void
finish_job(void)
{
	json_object *j = NULL, *imgs, *info, *iv;
	long long seeds[64];
	int nseed = 0, got = 0, stopped = 0;
	double secs = now() - job.t0;
	pthread_mutex_lock(&lock);
	job.running = 0;
	pic_free(&job.preview);
	job.preview_new = 0;
	pthread_mutex_unlock(&lock);
	pic_free(&live);
	if(job.code != 200 || !(j = json_tokener_parse(job.reply.d ? job.reply.d : ""))) {
		state = job.cancel ? S_CANCEL : S_ERROR;
		if(job.cancel) set_message(&c_dim, "cancelled after %.1f s", secs);
		else if(!job.code) set_message(&c_error, "%s did not answer", server);
		else if(job.code == 200) set_message(&c_error, "the reply was not JSON");
		else {
			json_object *e = job.reply.d ? json_tokener_parse(job.reply.d) : NULL, *m, *d;
			const char *msg = NULL;
			if(e && json_object_object_get_ex(e, "error", &m)) {
				if(json_object_is_type(m, json_type_string)) msg = json_object_get_string(m);
				else if(json_object_object_get_ex(m, "message", &d)) msg = json_object_get_string(d);
			}
			if(!msg && e && json_object_object_get_ex(e, "detail", &d)) msg = json_object_get_string(d);
			set_message(&c_error, "%ld: %s", job.code, msg ? msg : "the server refused the request");
			json_object_put(e);
		}
		goto out;
	}
	/* WebUI: info is a JSON string with all_seeds */
	if(json_object_object_get_ex(j, "info", &info) && json_object_is_type(info, json_type_string)) {
		json_object *ij = json_tokener_parse(json_object_get_string(info)), *as;
		if(ij && json_object_object_get_ex(ij, "all_seeds", &as) && json_object_is_type(as, json_type_array))
			for(size_t i = 0; i < json_object_array_length(as) && nseed < 64; i++)
				seeds[nseed++] = json_object_get_int64(json_object_array_get_idx(as, i));
		else if(ij && json_object_object_get_ex(ij, "seed", &iv))
			seeds[nseed++] = json_object_get_int64(iv);
		if(ij && json_object_object_get_ex(ij, "interrupted", &iv) && json_object_get_boolean(iv)) stopped = 1;
		json_object_put(ij);
	}
	if(json_object_object_get_ex(j, "images", &imgs) && json_object_is_type(imgs, json_type_array)) {
		for(size_t i = 0; i < json_object_array_length(imgs); i++) {
			json_object *e = json_object_array_get_idx(imgs, i);
			unsigned char *b;
			size_t n;
			Pic p;
			Result *r;
			int bad;
			if(!json_object_is_type(e, json_type_string)) continue;
			n = b64_decode(json_object_get_string(e), &b);
			bad = pic_from_bytes(&p, b, n, "result.png");
			free(b);
			if(bad) continue;
			/* the oldest goes only for a picture that decoded */
			if(nhist == MAX_HIST) {
				pic_free(&hist[0].pic);
				free(hist[0].params);
				memmove(hist, hist + 1, sizeof(Result) * (MAX_HIST - 1));
				nhist--;
			}
			r = &hist[nhist];
			memset(r, 0, sizeof *r);
			r->pic = p;
			r->params = xstrdup(job.params ? job.params : "{}");
			r->seed = (int)i < nseed ? seeds[i] : job.seed >= 0 && job.seed <= LLONG_MAX - (long long)i ? job.seed + (long long)i : -1;
			r->secs = secs;
			r->w = r->pic.w, r->h = r->pic.h;
			nhist++;
			got++;
		}
	}
	/* stopped: the server answers with the pictures it finished, maybe none */
	if(job.cancel) stopped = 1;
	json_object_put(j);
	if(!got) {
		state = stopped ? S_CANCEL : S_ERROR;
		if(stopped) set_message(&c_dim, "stopped after %.1f s", secs);
		else set_message(&c_error, "the reply had no picture");
		goto out;
	}
	shown = nhist - got;
	state = S_DONE;
	zoom_fit();
	set_message(&c_ok, "%d picture%s in %.1f s%s%s", got, got > 1 ? "s" : "", secs,
		stopped ? " - stopped" : "", got > 1 ? " - M-p M-n step through them" : "");
out:
	job_clear();
}

/* ------------------------------------------------------------------ x state */

static Display *dpy;
static Window win;
static XIM xim;
static XIC xic;
static cairo_surface_t *surface;
static PangoContext *pctx;
static PangoLayout *layout, *wrap, *hlay;   /* single line / wrapped / the help pane */
static PangoFontMap *fontmap;
static int win_w = 1400, win_h = 900;
static int geom_w, geom_h;     /* -g WxH */
static double dpi0, ui_scale = 1;   /* Xft.dpi (or -d), and C-x C-= / C-x C-- */
static double dpi = 96, line_h, char_w, row_h, bar_h, pad, lw;
static double panel_w, label_w, label_w0, thumb_h, strip_h, panel_scroll;
static int help_open, help_to_refs;
static double server_x0, server_x1;   /* the server's name in the top bar: a click connects */
static double help_scroll;
/* dragging a reference's thumbnail onto the prompt types its <imageN> there */
static int drag_ref = -1, drag_x, drag_y;
static Atom a_clip, a_utf8, a_targets, a_incr, a_wm_protocols, a_wm_delete, a_xdnd_aware, a_xdnd_enter, a_xdnd_position,
	a_xdnd_status, a_xdnd_drop, a_xdnd_finished, a_xdnd_selection, a_xdnd_action_copy, a_uri_list,
	a_pinsel_paste;

/* painting the mask (C-c M): see "mask painting" */
static int mask_mode, stroke;  /* stroke: 1 painting, -1 erasing, 0 none */
static cairo_surface_t *mask_a8;
static double brush, stroke_x, stroke_y;
static char pending[64];       /* a prefix key typed: C-x, C-c, C-h */
static int win_focused;            /* the top bar is accent while focused, white when not (fvwm, emacs) */
static int describing;         /* C-h k: the next key is described, not run */
static void mask_check(void);

/* canvas view */
static double zoom = 1, ox, oy;
static int fitted = 1;
static int mx = -1, my = -1, drag_pan, pan_x0, pan_y0;
static double pan_ox0, pan_oy0;

/* the minibuffer: a prompt in the status bar, nebu style, with emacs completion above it */
enum { P_PATH, P_SAVE, P_COMMAND, P_DESCRIBE, P_VALUE, P_IMGREF, P_SERVER, P_SEARCH };
static struct {
	int open, kind;
	const char *label;
	char labelbuf[64];
	Buf text;
	size_t caret, mark;
	int mark_on;
	int target;                /* P_PATH and P_VALUE: the field */
	int sel, top;              /* the chosen candidate (-1 none), the first one shown */
	int moved;                 /* C-n / C-p chose one: RET takes it rather than the text */
} prompt;

typedef struct { char name[PATH_MAX]; char note[256]; char keys[160]; int id; } Cand;
#define MAX_CAND 512
static Cand cand[MAX_CAND];
static int ncand;

static double
help_w(void)
{
	return help_open ? round(fmin(fmax(char_w * 46, win_w * 0.3), win_w * 0.45)) : 0;
}

static double
canvas_x(void)
{
	return panel_w;
}

static double
canvas_w(void)
{
	return win_w - panel_w - help_w();
}

static double
canvas_y(void)
{
	return bar_h;
}

static double
canvas_h(void)
{
	return win_h - 2 * bar_h - (nhist ? strip_h : 0);
}

/* ----------------------------------------------------------------- drawing */

static void
set_color(cairo_t *cr, const Color *c)
{
	cairo_set_source_rgba(cr, c->r, c->g, c->b, c->a);
}

static void
fill_rect(cairo_t *cr, double x, double y, double w, double h, const Color *c)
{
	set_color(cr, c);
	cairo_rectangle(cr, x, y, w, h);
	cairo_fill(cr);
}

static double
text_width(const char *s)
{
	int w, h;
	pango_layout_set_width(layout, -1);
	pango_layout_set_text(layout, s, -1);
	pango_layout_get_pixel_size(layout, &w, &h);
	return w;
}

/* one line in a row of height row_h at y; right aligned if align; clipped with an ellipsis */
static double
draw_text(cairo_t *cr, const char *s, double x, double y, double w, int align, const Color *c)
{
	int tw, th;
	if(!s || !*s || w <= 0) return 0;
	pango_layout_set_text(layout, s, -1);
	pango_layout_set_width(layout, (int)(w * PANGO_SCALE));
	pango_layout_set_ellipsize(layout, PANGO_ELLIPSIZE_END);
	pango_layout_set_alignment(layout, align ? PANGO_ALIGN_RIGHT : PANGO_ALIGN_LEFT);
	pango_layout_get_pixel_size(layout, &tw, &th);
	cairo_save(cr);
	cairo_rectangle(cr, x, y, w, row_h);
	cairo_clip(cr);
	set_color(cr, c);
	cairo_move_to(cr, x, y + (row_h - th) / 2);
	pango_cairo_show_layout(cr, layout);
	cairo_restore(cr);
	return tw;
}

/* a label in a dark box, the way nebu and ocr_tool mark a mode */
static double
chip(cairo_t *cr, const char *s, double x, double y, double h, const Color *fg, const Color *bg)
{
	double w = text_width(s) + 2 * pad;
	fill_rect(cr, x, y, w, h, bg);
	draw_text(cr, s, x + pad, y + (h - row_h) / 2, w, 0, fg);
	return w;
}

static PangoAttribute *
attr_range(PangoAttribute *a, size_t from, size_t to)
{
	a->start_index = (guint)from;
	a->end_index = (guint)to;
	return a;
}

#define PCOL(c) (guint16)((c).r * 65535), (guint16)((c).g * 65535), (guint16)((c).b * 65535)

static void
ref_span(void *u, size_t from, size_t to, int n)
{
	PangoAttrList *l = u;
	const int there = !F[K_REFS].hidden && n <= F[K_REFS].npics;
	pango_attr_list_insert(l, attr_range(pango_attr_foreground_new(PCOL(there ? c_accent : c_error)), from, to));
	pango_attr_list_insert(l, attr_range(pango_attr_underline_new(PANGO_UNDERLINE_SINGLE), from, to));
}

/* the colours of a text row: its <imageN> names (blue: on the references row, red: not), and the
 * region while the mark is set or an isearch has found a match (any text row, one line or several) */
static PangoAttrList *
text_attrs(int k)
{
	PangoAttrList *l = pango_attr_list_new();
	const Field *f = &F[k];
	unsigned long long m;
	if(k == K_PROMPT || k == K_NEG) named_refs_spans(buf_str(&f->text), &m, ref_span, l);
	if(f->mark_on && k == focus && f->mark != f->caret) {
		size_t a = f->mark < f->caret ? f->mark : f->caret, b = f->mark < f->caret ? f->caret : f->mark;
		if(b > f->text.n) b = f->text.n;
		pango_attr_list_insert(l, attr_range(pango_attr_background_new(PCOL(c_region)), a, b));
	}
	return l;
}

/* wrapped text (the prompts): its height, drawn if cr; the caret's position if caret >= 0;
 * k >= 0: that row's colours */
static double
wrapped_k(cairo_t *cr, const char *s, double x, double y, double w, const Color *c, long caret, int show_caret, int k)
{
	int tw, th;
	pango_layout_set_width(wrap, (int)(w * PANGO_SCALE));
	pango_layout_set_text(wrap, *s ? s : " ", -1);
	if(k >= 0 && cr && *s) {
		PangoAttrList *l = text_attrs(k);
		pango_layout_set_attributes(wrap, l);
		pango_attr_list_unref(l);
	} else
		pango_layout_set_attributes(wrap, NULL);
	pango_layout_get_pixel_size(wrap, &tw, &th);
	if(cr) {
		if(*s) {
			set_color(cr, c);
			cairo_move_to(cr, x, y + pad / 2);
			pango_cairo_show_layout(cr, wrap);
		}
		if(show_caret && caret >= 0) {
			PangoRectangle r;
			pango_layout_index_to_pos(wrap, *s ? (int)caret : 0, &r);
			fill_rect(cr, x + r.x / (double)PANGO_SCALE, y + pad / 2 + r.y / (double)PANGO_SCALE, lw,
				r.height / (double)PANGO_SCALE, &c_accent);
		}
	}
	pango_layout_set_attributes(wrap, NULL);
	return th + pad;
}

static double
wrapped(cairo_t *cr, const char *s, double x, double y, double w, const Color *c, long caret, int show_caret)
{
	return wrapped_k(cr, s, x, y, w, c, caret, show_caret, -1);
}

static void
value_text(int k, char *buf, size_t n)
{
	Field *f = &F[k];
	switch(f->kind) {
	case F_INT: snprintf(buf, n, "%.0f", f->v); break;
	case F_FLOAT:
		if(isnan(f->v)) snprintf(buf, n, "default");
		else snprintf(buf, n, "%.*f", f->digits, f->v);
		break;
	case F_CHOICE: snprintf(buf, n, "%s", f->nch ? f->choices[f->ch] : ""); break;
	case F_SEED:
		if(f->seed < 0) snprintf(buf, n, "random");
		else snprintf(buf, n, "%lld", f->seed);
		break;
	case F_SIZE: snprintf(buf, n, "%d × %d", f->w, f->h); break;
	case F_BOOL: snprintf(buf, n, "%s", f->v ? "on" : "off"); break;
	default: buf[0] = 0;
	}
}

/* under the prompt, with reference pictures: which of them it names */
static int
refs_line_wanted(void)
{
	unsigned long long m;
	return !F[K_REFS].hidden && (F[K_REFS].npics || named_refs(buf_str(&F[K_PROMPT].text), &m));
}

static void
draw_refs_line(cairo_t *cr, double x, double y, double w)
{
	const Field *r = &F[K_REFS];
	unsigned long long m;
	const int top = named_refs(buf_str(&F[K_PROMPT].text), &m);
	double at = 0;
	char b[PATH_MAX + 32];
	for(int i = 0; i < r->npics && at < w; i++) {
		const int named = (int)(m >> i & 1);
		snprintf(b, sizeof b, "<image%d>", i + 1);
		at += draw_text(cr, b, x + at, y, w - at, 0, named ? &c_accent : &c_dim);
		snprintf(b, sizeof b, "%s %s   ", named ? "" : " (not named)", r->pics[i].name);
		at += draw_text(cr, b, x + at, y, w - at, 0, &c_dim);
	}
	for(int n = r->npics + 1; n <= top && at < w; n++)
		if(m >> (n - 1) & 1) {
			snprintf(b, sizeof b, "<image%d> is not there   ", n);
			at += draw_text(cr, b, x + at, y, w - at, 0, &c_error);
		}
	if(r->npics && !(m & ((1ull << r->npics) - 1)) && at < w)
		draw_text(cr, "- C-c 1 types a name", x + at, y, w - at, 0, &c_dim);
	else if(!r->npics && at < w)
		draw_text(cr, "- C-c r adds a reference picture", x + at, y, w - at, 0, &c_dim);
}

/* the height a field takes in the panel */
static double
field_height(int k)
{
	Field *f = &F[k];
	double vw = panel_w - label_w - 3 * pad;
	switch(f->kind) {
	case F_SECTION: return row_h + pad;
	case F_TEXT:
	case F_LINE: return fmax(row_h, wrapped(NULL, buf_str(&f->text), 0, 0, vw, NULL, -1, 0)) +
		(k == K_PROMPT && refs_line_wanted() ? row_h : 0);
	case F_REFS: return row_h + f->npics * (thumb_h + pad);
	case F_IMAGE: return f->npics ? thumb_h + pad : row_h;
	default: return row_h;
	}
}

static void
layout_panel(void)
{
	double y = 0;
	for(int k = 0; k < NFIELDS; k++) {
		F[k].hgt = visible(k) ? field_height(k) : 0;
		F[k].y = y;
		y += F[k].hgt;
	}
}

static double
panel_total(void)
{
	return F[NFIELDS - 1].y + F[NFIELDS - 1].hgt;
}

static int drag_bar;           /* the rows' scroll bar is being dragged */
static double last_draw;       /* when the window was last drawn */

static double
panel_view(void)
{
	return win_h - 2 * bar_h - 2 * pad;
}

static void
panel_scroll_to(double v)
{
	panel_scroll = fmax(0, fmin(v, panel_total() - panel_view()));
}

/* the rows' scroll bar: 0 when everything fits; else the thumb's top and length, and the track */
static int
panel_bar(double *ty, double *tl, double *track)
{
	const double view = panel_view(), total = panel_total(), y0 = bar_h + pad;
	double len;
	if(total <= view + 0.5) return 0;
	len = fmax(row_h, view * view / total);
	if(ty) *ty = y0 + (view - len) * panel_scroll / (total - view);
	if(tl) *tl = len;
	if(track) *track = view;
	return 1;
}

/* how close to the panel's right edge a press takes the bar (wider than it is drawn) */
static double
bar_grab(void)
{
	return fmax(pad * 2, char_w * 1.5);
}

static void
bar_drag_to(int y)
{
	double ty, tl, view;
	if(!panel_bar(&ty, &tl, &view)) return;
	panel_scroll_to((y - (bar_h + pad) - tl / 2) / (view - tl) * (panel_total() - panel_view()));
}

/* keep the focused row inside the panel */
static void
scroll_to_focus(void)
{
	double top = bar_h + pad, h = win_h - 2 * bar_h - 2 * pad;
	double y = F[focus].y - panel_scroll;
	if(y < 0) panel_scroll = F[focus].y;
	else if(y + F[focus].hgt > h) panel_scroll = F[focus].y + F[focus].hgt - h;
	if(panel_scroll > panel_total() - h) panel_scroll = panel_total() - h;
	if(panel_scroll < 0) panel_scroll = 0;
	(void)top;
}

static void
draw_thumb(cairo_t *cr, const Pic *cp, double x, double y, double h, double maxw)
{
	Pic *p = (Pic *)cp;        /* only its cached thumbnail changes */
	double s = h / p->h, w = p->w * s;
	int tw, th;
	if(w > maxw) s = maxw / p->w, w = maxw;
	tw = (int)ceil(w), th = (int)ceil(p->h * s);
	if(tw < 1 || th < 1) return;
	if(!p->th || p->thw != tw || p->thh != th) {
		cairo_t *t;
		if(p->th) cairo_surface_destroy(p->th);
		p->th = cairo_image_surface_create(CAIRO_FORMAT_ARGB32, tw, th);
		p->thw = tw, p->thh = th;
		t = cairo_create(p->th);
		cairo_scale(t, s, s);
		cairo_set_source_surface(t, p->s, 0, 0);
		cairo_pattern_set_filter(cairo_get_source(t), CAIRO_FILTER_GOOD);
		cairo_paint(t);
		cairo_destroy(t);
	}
	cairo_save(cr);
	cairo_rectangle(cr, x, y, w, p->h * s);
	cairo_clip(cr);
	cairo_set_source_surface(cr, p->th, round(x), round(y));
	cairo_paint(cr);
	cairo_restore(cr);
	set_color(cr, &c_grid);
	cairo_set_line_width(cr, lw);
	cairo_rectangle(cr, x - lw / 2, y - lw / 2, w + lw, p->h * s + lw);
	cairo_stroke(cr);
}

static void
draw_panel(cairo_t *cr)
{
	const double top = bar_h + pad, x0 = pad, vx = pad + label_w, vw = panel_w - label_w - 3 * pad;
	char buf[256];
	layout_panel();
	cairo_save(cr);
	cairo_rectangle(cr, 0, bar_h, panel_w, win_h - 2 * bar_h);
	cairo_clip(cr);
	for(int k = 0; k < NFIELDS; k++) {
		Field *f = &F[k];
		double y = top + f->y - panel_scroll;
		const int foc = k == focus && !prompt.open;
		if(!visible(k) || y + f->hgt < bar_h || y > win_h - bar_h) continue;
		if(f->kind == F_SECTION) {
			draw_text(cr, f->label, x0, y + pad, panel_w - 2 * pad, 0, &c_dim);
			fill_rect(cr, x0 + text_width(f->label) + pad, y + pad + row_h / 2, fmax(0, panel_w - text_width(f->label) - 3 * pad), lw, &c_grid);
			continue;
		}
		/* rows that do nothing in the current request read dim */
		const int inactive = ((k == K_STRENGTH || k == K_MASK || k == K_INVERT) && !F[K_INIT].npics) ||
			(k >= K_HR_UPSCALER && k <= K_HR_STRENGTH && (!F[K_HIRES].v || F[K_INIT].npics));
		if(foc) {
			fill_rect(cr, 0, y, panel_w - lw, f->hgt, &c_hdr_sel);
			fill_rect(cr, 0, y, 2 * lw, f->hgt, &c_accent);
		}
		draw_text(cr, f->label, x0 + pad, y, label_w - 2 * pad, 0, foc ? &c_accent : &c_dim);
		switch(f->kind) {
		case F_TEXT: {
			double th = row_h;
			if(!f->text.n && !foc) draw_text(cr, k == K_NEG ? "(none)" : "(empty)", vx, y, vw, 0, &c_grid);
			else th = fmax(row_h, wrapped_k(cr, buf_str(&f->text), vx, y, vw, &c_fg, (long)(f->caret < f->text.n ? f->caret : f->text.n), foc, k));
			if(k == K_PROMPT && refs_line_wanted()) draw_refs_line(cr, vx, y + th, vw);
		} break;
		case F_LINE:
			if(!f->text.n && !foc) draw_text(cr, "(model default)", vx, y, vw, 0, &c_grid);
			else wrapped_k(cr, buf_str(&f->text), vx, y, vw, &c_fg, (long)(f->caret < f->text.n ? f->caret : f->text.n), foc, k);
			break;
		case F_REFS:
			if(!f->npics)
				draw_text(cr, foc ? "C-c r (or RET) adds a picture, or drop files here" : "(none)", vx, y, vw, 0, foc ? &c_dim : &c_grid);
			else
				draw_text(cr, (snprintf(buf, sizeof buf, "%d of %d%s", f->npics, f->maxpics,
					foc ? " - RET or a drag names one in the prompt" : " - the prompt names them <imageN>"), buf), vx, y, vw, 0, &c_text);
			for(int i = 0; i < f->npics; i++) {
				double ty = y + row_h + i * (thumb_h + pad);
				draw_thumb(cr, &f->pics[i], vx, ty, thumb_h, thumb_h * 2);
				snprintf(buf, sizeof buf, "<image%d>  %s", i + 1, f->pics[i].name);
				draw_text(cr, buf, vx + thumb_h * 2 + pad, ty, vw - thumb_h * 2 - pad, 0, foc && f->cur == i ? &c_accent : &c_text);
				snprintf(buf, sizeof buf, "%d × %d", f->pics[i].w, f->pics[i].h);
				draw_text(cr, buf, vx + thumb_h * 2 + pad, ty + row_h, vw - thumb_h * 2 - pad, 0, &c_dim);
			}
			break;
		case F_IMAGE:
			if(!f->npics) {
				draw_text(cr, foc ? (k == K_MASK ? "C-c M paints one on the init picture, RET loads a file" : "RET loads a picture, or drop one here") : "(none)",
					vx, y, vw, 0, foc ? &c_dim : &c_grid);
				break;
			}
			draw_thumb(cr, &f->pics[0], vx, y + pad / 2, thumb_h - pad, thumb_h * 2);
			draw_text(cr, f->pics[0].name, vx + thumb_h * 2 + pad, y, vw - thumb_h * 2 - pad, 0, &c_text);
			snprintf(buf, sizeof buf, "%d × %d", f->pics[0].w, f->pics[0].h);
			draw_text(cr, buf, vx + thumb_h * 2 + pad, y + row_h, vw - thumb_h * 2 - pad, 0, &c_dim);
			break;
		default:
			if(f->editing) {
				double w = draw_text(cr, buf_str(&f->text), vx, y, vw, 0, &c_fg);
				fill_rect(cr, vx + w, y + pad / 2, lw, row_h - pad, &c_accent);
			} else {
				value_text(k, buf, sizeof buf);
				const Color *c = &c_fg;
				if((f->kind == F_FLOAT && isnan(f->v)) || (f->kind == F_SEED && f->seed < 0) ||
				   (f->kind == F_BOOL && !f->v) || inactive)
					c = &c_dim;
				if(foc && (f->kind == F_CHOICE || f->kind == F_BOOL || f->kind == F_SIZE)) {
					double w = draw_text(cr, "‹ ", vx, y, vw, 0, &c_dim);
					w += draw_text(cr, buf, vx + w, y, vw - w, 0, c);
					draw_text(cr, " ›", vx + w, y, vw - w, 0, &c_dim);
				} else
					draw_text(cr, buf, vx, y, vw, 0, c);
			}
		}
	}
	cairo_restore(cr);
	fill_rect(cr, panel_w - lw, bar_h, lw, win_h - 2 * bar_h, &c_grid);
	{
		/* where the view is among the rows */
		double ty, tl, view;
		if(panel_bar(&ty, &tl, &view)) {
			const double bw = fmax(3 * lw, round(char_w * 0.6)), bx = panel_w - lw - bw - lw;
			const int hot = drag_bar || (mx >= panel_w - bar_grab() && mx < panel_w && my > bar_h && my < win_h - bar_h);
			fill_rect(cr, bx, bar_h + pad, bw, view, &c_grid);
			fill_rect(cr, bx, ty, bw, tl, hot ? &c_accent : &c_dim);
		}
	}
}

/* the main thread's pictures only: the progress thread's preview reaches it as live */
static const Pic *
canvas_pic(void)
{
	if(job.running && live.s) return &live;
	if(mask_mode && F[K_INIT].npics) return &F[K_INIT].pics[0];
	if(shown >= 0 && shown < nhist) return &hist[shown].pic;
	return NULL;
}

static double
fit_zoom_for(const Pic *p)
{
	double z = fmin((canvas_w() - 4 * pad) / p->w, (canvas_h() - 4 * pad) / p->h);
	return z > 0 ? z : 1;
}

static void
clamp_view(const Pic *p)
{
	double w = p->w * zoom, h = p->h * zoom;
	if(w <= canvas_w()) ox = canvas_x() + (canvas_w() - w) / 2;
	else ox = fmin(canvas_x(), fmax(ox, canvas_x() + canvas_w() - w));
	if(h <= canvas_h()) oy = canvas_y() + (canvas_h() - h) / 2;
	else oy = fmin(canvas_y(), fmax(oy, canvas_y() + canvas_h() - h));
}

static void
zoom_fit(void)
{
	const Pic *p = !mask_mode && shown >= 0 && shown < nhist ? &hist[shown].pic : canvas_pic();
	fitted = 1;
	if(!p) return;
	zoom = fit_zoom_for(p);
	clamp_view(p);
}

static void
zoom_at(double f, double px, double py)
{
	const Pic *p = canvas_pic();
	double nz;
	if(!p) return;
	nz = fmin(ZOOM_MAX, fmax(fit_zoom_for(p) / 4, zoom * f));
	ox = px - (px - ox) * nz / zoom;
	oy = py - (py - oy) * nz / zoom;
	zoom = nz;
	fitted = 0;
	clamp_view(p);
}

static void
draw_canvas(cairo_t *cr)
{
	const Pic *p = canvas_pic();
	const int preview = job.running && p == &live;
	cairo_save(cr);
	cairo_rectangle(cr, canvas_x(), canvas_y(), canvas_w(), canvas_h());
	cairo_clip(cr);
	if(!p) {
		const char *s = state == S_OFFLINE ? "no server - C-c c connects" : job.running ? "waiting for the first step" :
			"C-c C-c paints    F1 help    M-x any command";
		/* centred, and cut short with an ellipsis rather than past the canvas */
		double w = fmin(text_width(s) + 1, canvas_w() - 4 * pad);
		draw_text(cr, s, canvas_x() + (canvas_w() - w) / 2, canvas_y() + canvas_h() / 2 - row_h / 2, w, 0, &c_dim);
		cairo_restore(cr);
		return;
	}
	if(preview) {
		/* the preview is small (one pixel per latent token): show it at the target's size */
		double z = fmin((canvas_w() - 4 * pad) / F[K_SIZE].w, (canvas_h() - 4 * pad) / F[K_SIZE].h);
		double w = F[K_SIZE].w * z, h = F[K_SIZE].h * z;
		double x = canvas_x() + (canvas_w() - w) / 2, y = canvas_y() + (canvas_h() - h) / 2;
		cairo_translate(cr, x, y);
		cairo_scale(cr, w / p->w, h / p->h);
		cairo_set_source_surface(cr, p->s, 0, 0);
		cairo_pattern_set_filter(cairo_get_source(cr), CAIRO_FILTER_BILINEAR);
		cairo_paint(cr);
	} else {
		if(fitted) zoom_fit();
		cairo_translate(cr, round(ox), round(oy));
		if(zoom < 1) {
			/* smaller than its pixels: scaled once for this zoom, then only copied (a camera's
			 * 12 MP scaled every frame would take the frame's whole time) */
			const int vw = (int)ceil(p->w * zoom), vh = (int)ceil(p->h * zoom);
			if(!view || view_src != p->s || view_z != zoom) {
				cairo_t *t;
				if(view) cairo_surface_destroy(view);
				view = cairo_image_surface_create(CAIRO_FORMAT_ARGB32, vw, vh);
				view_src = p->s, view_z = zoom;
				t = cairo_create(view);
				cairo_scale(t, zoom, zoom);
				cairo_set_source_surface(t, p->s, 0, 0);
				cairo_pattern_set_filter(cairo_get_source(t), CAIRO_FILTER_GOOD);
				cairo_paint(t);
				cairo_destroy(t);
			}
			cairo_set_source_surface(cr, view, 0, 0);
			cairo_rectangle(cr, 0, 0, vw, vh);
			cairo_fill(cr);
			cairo_scale(cr, zoom, zoom);
		} else {
			cairo_scale(cr, zoom, zoom);
			cairo_set_source_surface(cr, p->s, 0, 0);
			cairo_pattern_set_filter(cairo_get_source(cr), zoom >= 4 ? CAIRO_FILTER_NEAREST : CAIRO_FILTER_GOOD);
			cairo_rectangle(cr, 0, 0, p->w, p->h);
			cairo_fill(cr);
		}
		if(mask_mode && mask_a8 && p == &F[K_INIT].pics[0]) {
			/* what will be repainted, in red over the init picture; bilinear costs the
			 * screen's pixels, not the mask's */
			cairo_pattern_t *mp = cairo_pattern_create_for_surface(mask_a8);
			cairo_pattern_set_filter(mp, zoom < 1 ? CAIRO_FILTER_BILINEAR : CAIRO_FILTER_NEAREST);
			cairo_set_source_rgba(cr, 1, 0.25, 0.25, 0.55);
			cairo_mask(cr, mp);
			cairo_pattern_destroy(mp);
		}
	}
	cairo_restore(cr);
	if(mask_mode && !preview && mx >= canvas_x() && mx < canvas_x() + canvas_w() && my >= canvas_y() && my < canvas_y() + canvas_h()) {
		set_color(cr, &c_accent);
		cairo_set_line_width(cr, lw);
		cairo_arc(cr, mx, my, fmax(2, brush * zoom / 2), 0, 2 * M_PI);
		cairo_stroke(cr);
	}
}

/* the session's pictures, newest right; the shown one outlined */
static void
draw_strip(cairo_t *cr)
{
	double y = win_h - bar_h - strip_h, x, th = strip_h - 2 * pad;
	if(!nhist) return;
	fill_rect(cr, canvas_x(), y, canvas_w(), strip_h, &c_bg);
	fill_rect(cr, canvas_x(), y, canvas_w(), lw, &c_grid);
	cairo_save(cr);
	cairo_rectangle(cr, canvas_x(), y, canvas_w(), strip_h);
	cairo_clip(cr);
	/* right-aligned, the shown one kept in view */
	x = canvas_x() + canvas_w() - pad;
	for(int i = nhist - 1; i >= 0; i--) {
		const Pic *p = &hist[i].pic;
		double w = th * p->w / p->h;
		x -= w;
		if(x + w < canvas_x()) break;
		draw_thumb(cr, p, x, y + pad, th, w);
		if(i == shown) {
			set_color(cr, &c_accent);
			cairo_set_line_width(cr, 2 * lw);
			cairo_rectangle(cr, x - lw, y + pad - lw, w + 2 * lw, th + 2 * lw);
			cairo_stroke(cr);
		}
		x -= pad;
	}
	cairo_restore(cr);
}

static void
draw_top(cairo_t *cr)
{
	char buf[256];
	double x = 0, y = (bar_h - row_h) / 2, rw = 0;
	const Pic *p = canvas_pic();
	fill_rect(cr, 0, 0, win_w, bar_h, &c_bg);
	x += (win_focused ? chip(cr, "pinsel", 0, 0, bar_h - lw, &c_bg, &c_accent) :
		chip(cr, "pinsel", 0, 0, bar_h - lw, &c_fg, &c_bg)) + pad;
	if(p && !job.running) {
		snprintf(buf, sizeof buf, "%.0f%%", zoom * 100);
		rw = draw_text(cr, buf, win_w / 2.0, y, win_w / 2.0 - pad, 1, &c_accent) + 3 * pad;
		if(mx >= canvas_x() && my >= canvas_y() && my < canvas_y() + canvas_h()) {
			double ix = floor((mx - ox) / zoom), iy = floor((my - oy) / zoom);
			if(ix >= 0 && iy >= 0 && ix < p->w && iy < p->h) {
				snprintf(buf, sizeof buf, "%.0f, %.0f", ix, iy);
				rw += draw_text(cr, buf, win_w / 2.0, y, win_w / 2.0 - rw, 1, &c_dim) + 3 * pad;
			}
		}
	}
	x += draw_text(cr, *model_name ? model_name : "model", x, y, win_w / 2.0 - x, 0, &c_fg) + 3 * pad;
	server_x0 = x;
	x += draw_text(cr, server, x, y, win_w - x - rw, 0, &c_dim);
	server_x1 = x;
	x += 3 * pad;
	if(shown >= 0 && shown < nhist && !job.running) {
		const Result *r = &hist[shown];
		if(r->seed >= 0) snprintf(buf, sizeof buf, "%d / %d   %d × %d   seed %lld", shown + 1, nhist, r->w, r->h, r->seed);
		else snprintf(buf, sizeof buf, "%d / %d   %d × %d", shown + 1, nhist, r->w, r->h);
		draw_text(cr, buf, x, y, win_w - x - rw, 0, &c_dim);
	}
	fill_rect(cr, 0, bar_h - lw, win_w, lw, win_focused ? &c_accent : &c_fg);
}

static const Color *
state_color(int s)
{
	switch(s) {
	case S_BUSY: return &c_warn;
	case S_DONE: return &c_ok;
	case S_ERROR: case S_OFFLINE: return &c_error;
	case S_CANCEL: return &c_dim;
	default: return &c_accent;
	}
}

static void
draw_bottom(cairo_t *cr)
{
	static const char *spin[] = { "◐", "◓", "◑", "◒" };
	double y0 = win_h - bar_h, y = y0 + (bar_h - row_h) / 2, x = pad, rw = 0;
	const Color *col = state_color(state);
	char lab[64], buf[320];
	const char *label;
	fill_rect(cr, 0, y0, win_w, bar_h, &c_bg);
	fill_rect(cr, 0, y0, win_w, lw, &c_grid);
	if(prompt.open) {
		double w = chip(cr, prompt.label, 0, y0 + lw, bar_h - lw, &c_accent, &c_hdr_sel) + pad;
		const char *hint;
		switch(prompt.kind) {
		case P_PATH: case P_SAVE: hint = "TAB completes   C-n C-p choose   ~ is home   C-g quits"; break;
		case P_COMMAND: hint = "TAB completes   C-n C-p choose   RET runs   C-g quits"; break;
		case P_DESCRIBE: hint = "TAB completes   RET describes   C-g quits"; break;
		case P_IMGREF: hint = "C-n C-p choose   RET types it into the prompt   C-g quits"; break;
		case P_SERVER: hint = "host:port or a URL   C-n C-p choose   RET connects   C-g quits"; break;
		case P_SEARCH: hint = "C-s next   C-r previous   RET stays   C-g goes back"; break;
		default: hint = ncand ? "TAB completes   C-n C-p choose   RET sets   C-g quits" : "RET sets   empty: the default   C-g quits";
		}
		double hw = text_width(hint) + 2 * pad;
		double tw = draw_text(cr, buf_str(&prompt.text), w, y, win_w - w - hw, 0, &c_fg);
		pango_layout_set_text(layout, buf_str(&prompt.text), (int)prompt.caret);
		{
			int cw, chh;
			pango_layout_set_width(layout, -1);
			pango_layout_get_pixel_size(layout, &cw, &chh);
			fill_rect(cr, w + fmin(cw, tw), y0 + pad, lw, bar_h - 2 * pad, &c_accent);
		}
		draw_text(cr, hint, win_w - hw, y, hw - pad, 1, &c_dim);
		return;
	}
	switch(state) {
	case S_BUSY: label = job.cancel ? "cancelling" : "painting"; break;
	case S_DONE: label = "done"; break;
	case S_ERROR: label = "error"; break;
	case S_CANCEL: label = "cancelled"; break;
	case S_OFFLINE: label = "offline"; break;
	default: label = "ready";
	}
	if(job.running) snprintf(lab, sizeof lab, "%s %s", label, spin[(int)(now() / 0.15) % 4]);
	else snprintf(lab, sizeof lab, "%s", label);
	x = chip(cr, lab, 0, y0 + lw, bar_h - lw, col, &c_hdr_sel) + 2 * pad;
	if(job.running) {
		const double t = now(), el = t - job.t0;
		char left[32], pic[64] = "", elb[32];
		duration(elb, sizeof elb, el);
		if(job.images > 1) snprintf(pic, sizeof pic, "picture %d/%d · ", job.image + 1, job.images);
		if(job.local[0]) {
			snprintf(buf, sizeof buf, "%s · %s", job.local, elb);
		} else if(job.est && job.phase[0]) {
			/* the server's: counted down between its answers */
			const char *ap = job.est_measured ? "" : "≈ ";
			duration(left, sizeof left, fmax(0, job.est_left - (t - job.t_est)));
			if(!strcmp(job.phase, "sampling") || !strcmp(job.phase, "hires sampling"))
				snprintf(buf, sizeof buf, "%s%sstep %d/%d · %s%.1f s/step · %s%s left · %s", pic,
					job.phase[0] == 'h' ? "hires " : "", job.step, job.steps, ap, job.est_per, ap, left, elb);
			else
				snprintf(buf, sizeof buf, "%s%s · %s%s left · %s", pic, job.phase, ap, left, elb);
		} else if(job.step > job.step0 && job.t_first && job.t_change > job.t_first) {
			/* another server: the rate between the steps seen, not up to now (no sawtooth) */
			const double per = (job.t_change - job.t_first) / (job.step - job.step0);
			duration(left, sizeof left, fmax(0, per * (job.steps - job.step) - fmin(t - job.t_change, per)));
			snprintf(buf, sizeof buf, "step %d/%d · %.1f s/step · %s left · %s", job.step, job.steps, per,
				left, elb);
		} else if(job.step > 0)
			snprintf(buf, sizeof buf, "step %d/%d · %s", job.step, job.steps, elb);
		else
			snprintf(buf, sizeof buf, "%s", elb);
		rw = draw_text(cr, buf, win_w / 2.0, y, win_w / 2.0 - pad, 1, col) + 3 * pad;
		/* a hairline of the steps done, under the status bar's top */
		if(job.steps > 0)
			fill_rect(cr, 0, y0, win_w * job.step / job.steps, lw, &c_warn);
	} else if(shown >= 0 && shown < nhist) {
		snprintf(buf, sizeof buf, "%.1f s", hist[shown].secs);
		rw = draw_text(cr, buf, win_w / 2.0, y, win_w / 2.0 - pad, 1, &c_dim) + 3 * pad;
	}
	if(*pending || describing) {
		char pb[96];
		snprintf(pb, sizeof pb, "%s%s%s", describing ? "describe key: " : "", pending, *pending ? "-" : "");
		draw_text(cr, pb, x, y, win_w - x - rw, 0, &c_accent);
	} else if(*message && now() - message_time < 8)
		draw_text(cr, message, x, y, win_w - x - rw, 0, message_color);
	else if(mask_mode && !job.running) {
		char mb[256];
		snprintf(mb, sizeof mb, "mask: left button paints (red is repainted)   right erases   [ ] brush %.0f px   C-/ undo   C-c M done", brush);
		draw_text(cr, mb, x, y, win_w - x - rw, 0, &c_text);
	}
	else if(F[focus].help && !job.running)
		draw_text(cr, F[focus].help, x, y, win_w - x - rw, 0, &c_dim);
	else if(*message)
		draw_text(cr, message, x, y, win_w - x - rw, 0, &c_dim);
}

static void draw_help(cairo_t *cr);
static void draw_popup(cairo_t *cr);
static void draw_drag(cairo_t *cr);

static void
draw(void)
{
	cairo_t *cr;
	mask_check();
	cr = cairo_create(surface);
	cairo_push_group_with_content(cr, CAIRO_CONTENT_COLOR);
	set_color(cr, &c_bg);
	cairo_paint(cr);
	draw_canvas(cr);
	draw_strip(cr);
	draw_panel(cr);
	draw_top(cr);
	draw_bottom(cr);
	if(help_open) draw_help(cr);
	draw_popup(cr);
	draw_drag(cr);
	cairo_pop_group_to_source(cr);
	cairo_paint(cr);
	cairo_destroy(cr);
	cairo_surface_flush(surface);
	if(dpy) XFlush(dpy);
}

/* ------------------------------------------------------------------- input */

static int
is_text(int k)
{
	return F[k].kind == F_TEXT || F[k].kind == F_LINE;
}

static int
is_number(int k)
{
	return F[k].kind == F_INT || F[k].kind == F_FLOAT || F[k].kind == F_SEED || F[k].kind == F_SIZE;
}

static void
move_focus(int dir)
{
	int k = focus;
	do {
		k += dir;
		if(k < 0 || k >= NFIELDS) return;
	} while(!visible(k) || F[k].kind == F_SECTION);
	set_focus(k);
	F[k].caret = F[k].text.n;
	scroll_to_focus();
}

static size_t
utf8_prev(const char *s, size_t i)
{
	if(!i) return 0;
	do i--; while(i && ((unsigned char)s[i] & 0xc0) == 0x80);
	return i;
}

static size_t
utf8_next(const char *s, size_t n, size_t i)
{
	if(i >= n) return n;
	do i++; while(i < n && ((unsigned char)s[i] & 0xc0) == 0x80);
	return i;
}

static void
text_insert(Buf *b, size_t *caret, const char *s, size_t n)
{
	size_t tail;
	if(*caret > b->n) *caret = b->n;
	tail = b->n - *caret;
	buf_add(b, s, n); /* grow */
	memmove(b->d + *caret + n, b->d + *caret, tail);
	memcpy(b->d + *caret, s, n);
	*caret += n;
}

static void
text_delete(Buf *b, size_t from, size_t to)
{
	if(to > b->n) to = b->n;
	if(to <= from) return;
	memmove(b->d + from, b->d + to, b->n - to + 1);
	b->n -= to - from;
}

/* a typed number replaces the value; it is parsed on leaving or Enter */
static void
commit_number(int k)
{
	Field *f = &F[k];
	const char *t = buf_str(&f->text);
	char *end = NULL;
	if(!f->editing) return;
	f->editing = 0;
	if(f->kind == F_SIZE) {
		/* 1280x720, 1280 720, 1280×720, 1280*720, 1280,720 */
		char *c = g_strdup(t), *p, *q;
		long w, h = 0;
		for(p = c; (q = strstr(p, "×")); p = q + 1) {
			*q = 'x';
			memmove(q + 1, q + 2, strlen(q + 2) + 1);
		}
		w = strtol(c, &p, 10);
		q = p;
		p += strspn(p, " xX*,");
		if(p > q) h = strtol(p, &end, 10);
		if(p > q && end > p && w > 0 && h > 0) {
			f->w = size_snap((double)w);
			f->h = size_snap((double)h);
			shape_from_size();
		}
		g_free(c);
		return;
	}
	if(f->kind == F_SEED) {
		long long v;
		errno = 0;
		v = strtoll(t, &end, 10);
		if(end == t) return;
		if(v < 0) f->seed = -1;
		else if(errno == ERANGE) {
			f->seed = LLONG_MAX;
			set_message(&c_warn, "a seed is at most %lld", LLONG_MAX);
		} else
			f->seed = v;
		return;
	}
	double v = strtod(t, &end);
	if(end == t || isnan(v)) return;
	f->v = fmin(f->hi, fmax(f->lo, v));
	if(f->kind == F_INT) f->v = round(f->v);
}

/* the focused row changes: a number typed into the old one counts */
static void
set_focus(int k)
{
	commit_number(focus);
	focus = k;
}

static void
adjust(int k, int dir, int big)
{
	Field *f = &F[k];
	switch(f->kind) {
	case F_INT:
	case F_FLOAT:
		if(isnan(f->v)) f->v = f->lo + (f->hi - f->lo) * 0.0 + (k == K_SHIFT ? 3 - f->lo : 0) + (k == K_ETA ? 1 : 0);
		else f->v = fmin(f->hi, fmax(f->lo, f->v + dir * f->step * (big ? 10 : 1)));
		if(f->kind == F_FLOAT) f->v = round(f->v / f->step) * f->step;
		break;
	case F_SEED: {
		const long long st = big ? 10 : 1;
		if(f->seed < 0) f->seed = 0;
		if(dir > 0) f->seed = f->seed > LLONG_MAX - st ? LLONG_MAX : f->seed + st;
		else f->seed = f->seed < st ? 0 : f->seed - st;
	} break;
	case F_CHOICE:
		if(!f->nch) break;
		f->ch = (f->ch + dir + f->nch) % f->nch;
		if(k == K_ASPECT || k == K_PIXELS) size_from_shape();
		break;
	case F_BOOL: f->v = !f->v; break;
	case F_SIZE: {
		/* the next size of the same shape, a multiple of 64 px (or of the server's
		 * multiple, if larger) wider or narrower */
		const double a = (double)f->w / f->h;
		const int st = (big ? 4 : 1) * (size_multiple > 64 ? size_multiple : 64);
		f->w = size_snap(f->w + dir * st);
		f->h = size_snap(f->w / a);
		shape_from_size();
	} break;
	case F_REFS:
		if(f->npics) f->cur = (f->cur + dir + f->npics) % f->npics;
		break;
	}
}

static void remap_refs(const int *map, int nmap);

static void
remove_pic(int k)
{
	Field *f = &F[k];
	if(!f->npics) return;
	if(k == K_REFS) {
		/* the later references move up one: so do their names in the prompts */
		int map[MAX_REFS];
		for(int i = 0; i < f->npics; i++) map[i] = i < f->cur ? i + 1 : i == f->cur ? 0 : i;
		remap_refs(map, f->npics);
		set_message(&c_dim, "<image%d> removed, and its name from the prompt%s (C-/ brings the text back)", f->cur + 1,
			f->cur + 1 < f->npics ? "; the later ones moved up" : "");
	}
	pic_free(&f->pics[f->cur]);
	memmove(&f->pics[f->cur], &f->pics[f->cur + 1], sizeof(Pic) * (size_t)(f->npics - f->cur - 1));
	f->npics--;
	if(f->cur >= f->npics && f->cur) f->cur--;
}

/* a picture file to a picture row (references append, init / mask replace) */
static int
add_picture(int k, const char *path)
{
	Field *f = &F[k];
	Pic p = { 0 };
	char *t;
	struct stat st;
	if(pic_load(&p, path)) {
		t = tilde(path);
		if(!stat(path, &st) && S_ISDIR(st.st_mode)) set_message(&c_error, "%s is a folder - Tab completes inside it", t);
		else set_message(&c_error, "cannot read %s as a picture", t);
		g_free(t);
		return -1;
	}
	if(f->kind == F_IMAGE) {
		pic_free(&f->pics[0]);
		f->pics[0] = p;
		f->npics = 1;
	} else if(f->npics < f->maxpics) {
		f->pics[f->npics] = p;
		f->cur = f->npics++;
	} else {
		pic_free(&p);
		set_message(&c_warn, "the model takes %d reference pictures", f->maxpics);
		return -1;
	}
	t = tilde(path);
	if(k == K_REFS && !F[K_INIT].npics) {
		size_from_reference();
		set_message(&c_ok, "<image%d> is %s (%d × %d) - name it so in the prompt (C-c %d); the size follows it: %d × %d",
			f->cur + 1, t, f->pics[f->cur].w, f->pics[f->cur].h, f->cur + 1, F[K_SIZE].w, F[K_SIZE].h);
	} else if(k == K_INIT) {
		size_from_init();
		set_message(&c_ok, "init: %s (%d × %d) - the size follows it: %d × %d", t, f->pics[0].w, f->pics[0].h,
			F[K_SIZE].w, F[K_SIZE].h);
	} else
		set_message(&c_ok, "%s: %s (%d × %d)", f->label, t, f->pics[f->kind == F_IMAGE ? 0 : f->cur].w,
			f->pics[f->kind == F_IMAGE ? 0 : f->cur].h);
	g_free(t);
	return 0;
}

/* the shown picture into a picture row */
static void
use_shown(int k)
{
	Field *f = &F[k];
	Pic p = { 0 };
	if(shown < 0 || shown >= nhist) return;
	if(pic_from_bytes(&p, hist[shown].pic.bytes, hist[shown].pic.nbytes, "result.png")) return;
	free(p.name);
	p.name = g_strdup_printf("picture %d", shown + 1);
	if(f->kind == F_IMAGE) {
		pic_free(&f->pics[0]);
		f->pics[0] = p;
		f->npics = 1;
	} else if(f->npics < f->maxpics) {
		f->pics[f->npics] = p;
		f->cur = f->npics++;
	} else {
		pic_free(&p);
		return;
	}
	if(k == K_REFS) size_from_reference();
	if(k == K_INIT) size_from_init();
	set_message(&c_ok, "picture %d is now the %s", shown + 1, k == K_INIT ? "init picture" : "newest reference");
}

/* the settings of the shown picture back into the rows */
static void
reuse_settings(void)
{
	json_object *j, *v;
	if(shown < 0 || shown >= nhist || !(j = json_tokener_parse(hist[shown].params))) return;
	/* a number being typed would overwrite what comes back */
	for(int k = 0; k < NFIELDS; k++) F[k].editing = 0;
	if(json_object_object_get_ex(j, "prompt", &v) && json_object_is_type(v, json_type_string))
		buf_set(&F[K_PROMPT].text, json_object_get_string(v));
	if(json_object_object_get_ex(j, "negative_prompt", &v) && json_object_is_type(v, json_type_string))
		buf_set(&F[K_NEG].text, json_object_get_string(v));
	F[K_PROMPT].caret = F[K_PROMPT].text.n;
	F[K_NEG].caret = F[K_NEG].text.n;
	if(json_object_object_get_ex(j, "width", &v)) F[K_SIZE].w = size_snap(json_object_get_int(v));
	if(json_object_object_get_ex(j, "height", &v)) F[K_SIZE].h = size_snap(json_object_get_int(v));
	if(json_object_object_get_ex(j, "steps", &v)) F[K_STEPS].v = json_object_get_int(v);
	if(json_object_object_get_ex(j, "cfg_scale", &v)) F[K_CFG].v = json_object_get_double(v);
	if(json_object_object_get_ex(j, "batch_size", &v)) F[K_BATCH].v = json_object_get_int(v);
	for(int k = K_SAMPLER; k <= K_SCHED; k++)
		if(json_object_object_get_ex(j, F[k].key, &v) && json_object_is_type(v, json_type_string))
			for(int i = 0; i < F[k].nch; i++)
				if(!strcmp(F[k].choices[i], json_object_get_string(v))) F[k].ch = i;
	F[K_ETA].v = json_object_object_get_ex(j, "eta", &v) ? json_object_get_double(v) : NAN;
	F[K_SHIFT].v = json_object_object_get_ex(j, "flow_shift", &v) ? json_object_get_double(v) : NAN;
	if(hist[shown].seed >= 0) F[K_SEED].seed = hist[shown].seed;
	shape_from_size();
	json_object_put(j);
	set_message(&c_ok, "settings of picture %d, seed %lld", shown + 1, hist[shown].seed);
}

/* ------------------------------------------------------------------- saving */

static void
save_picture(const char *path)
{
	FILE *f;
	char name[PATH_MAX], *t;
	const Result *r;
	int ok;
	if(shown < 0 || shown >= nhist) {
		set_message(&c_dim, "nothing to save yet");
		return;
	}
	r = &hist[shown];
	if(!path) {
		time_t tt = time(NULL);
		char stamp[32];
		int i;
		strftime(stamp, sizeof stamp, "%Y%m%d-%H%M%S", localtime(&tt));
		for(i = 0; i < 1000; i++) {
			int len;
			if(r->seed >= 0) len = snprintf(name, sizeof name, "%s/pinsel-%s-%lld%s%.0d.png", outdir, stamp, r->seed, i ? "-" : "", i);
			else len = snprintf(name, sizeof name, "%s/pinsel-%s%s%.0d.png", outdir, stamp, i ? "-" : "", i);
			if(len < 0 || (size_t)len >= sizeof name) {
				set_message(&c_error, "the folder's name is too long: %s", outdir);
				return;
			}
			if(access(name, F_OK)) break;
		}
		if(i == 1000) {
			set_message(&c_error, "a thousand pictures of this second already - save again");
			return;
		}
		path = name;
	}
	if(!(f = fopen(path, "wb"))) {
		set_message(&c_error, "cannot write %s: %s", path, strerror(errno));
		return;
	}
	ok = fwrite(r->pic.bytes, 1, r->pic.nbytes, f) == r->pic.nbytes;
	if(fclose(f)) ok = 0;
	if(!ok) {
		set_message(&c_error, "cannot write %s: %s", path, strerror(errno));
		return;
	}
	t = tilde(path);
	set_message(&c_ok, "saved %s", t);
	g_free(t);
}

static void resize(int w, int h);

/* ------------------------------------------------------------ text editing
 *
 * The keys are emacs's. A text command works on the minibuffer while it is open, else on the
 * focused text row; on a value row the motion keys change the value instead. */

static unsigned keyno;         /* counts key presses: what runs together, groups */
static unsigned edit_ver;      /* counts changes of text */

typedef struct { Buf *b; size_t *caret, *mark; int *mark_on, multi, k; } Ed;

static int
ed_get(Ed *e)
{
	if(prompt.open) {
		*e = (Ed){ &prompt.text, &prompt.caret, &prompt.mark, &prompt.mark_on, 0, -1 };
	} else if(is_text(focus)) {
		Field *f = &F[focus];
		*e = (Ed){ &f->text, &f->caret, &f->mark, &f->mark_on, f->kind == F_TEXT, focus };
	} else
		return 0;
	if(!e->b->d) buf_set(e->b, "");
	if(*e->caret > e->b->n) *e->caret = e->b->n;
	if(*e->mark > e->b->n) *e->mark = e->b->n;
	return 1;
}

/* undo: snapshots of a row's text, typing and deleting grouped as emacs does */
typedef struct { int k; char *t; size_t caret; } Snap;
#define UNDO_MAX 200
static Snap undos[UNDO_MAX], redos[UNDO_MAX];
static int nundo, nredo, undo_kind, undo_k = -1, undo_len;
static unsigned undo_key;

static void
snap_push(Snap *st, int *n, int k)
{
	if(*n == UNDO_MAX) {
		free(st[0].t);
		memmove(st, st + 1, sizeof *st * (UNDO_MAX - 1));
		(*n)--;
	}
	st[*n].k = k;
	st[*n].t = xstrdup(buf_str(&F[k].text));
	st[*n].caret = F[k].caret;
	(*n)++;
}

/* before a change of row k; kind 1 typing, 2 deleting (grouped while they go on), 0 alone */
static void
undo_note(int k, int kind)
{
	if(k < 0) return;
	if(!(kind && kind == undo_kind && k == undo_k && undo_key + 1 == keyno && undo_len < 20)) {
		snap_push(undos, &nundo, k);
		undo_len = 0;
		for(int i = 0; i < nredo; i++) free(redos[i].t);
		nredo = 0;
	}
	undo_kind = kind, undo_k = k, undo_key = keyno, undo_len++;
}

static void
snap_restore(Snap *from, int *nfrom, Snap *to, int *nto, const char *what)
{
	Snap s;
	if(!*nfrom) {
		set_message(&c_dim, "no further %s", what);
		return;
	}
	s = from[--*nfrom];
	snap_push(to, nto, s.k);
	buf_set(&F[s.k].text, s.t);
	F[s.k].caret = s.caret > F[s.k].text.n ? F[s.k].text.n : s.caret;
	F[s.k].mark_on = 0;
	free(s.t);
	undo_kind = 0;
	edit_ver++;
	if(focus != s.k) set_focus(s.k), scroll_to_focus();
	set_message(&c_dim, "%s: %s", what, F[s.k].label);
}

static void
ed_insert(Ed *e, const char *s, size_t n, int kind)
{
	const size_t p = *e->caret;
	if(!n) return;
	undo_note(e->k, kind);
	text_insert(e->b, e->caret, s, n);
	if(*e->mark > p) *e->mark += n;
	*e->mark_on = 0;
	edit_ver++;
}

static void
ed_delete(Ed *e, size_t from, size_t to, int kind)
{
	if(to > e->b->n) to = e->b->n;
	if(to <= from) return;
	undo_note(e->k, kind);
	text_delete(e->b, from, to);
	if(*e->caret >= to) *e->caret -= to - from;
	else if(*e->caret > from) *e->caret = from;
	if(*e->mark >= to) *e->mark -= to - from;
	else if(*e->mark > from) *e->mark = from;
	*e->mark_on = 0;
	edit_ver++;
}

/* the kill ring is one entry, and it is the CLIPBOARD: what C-k or C-w took pastes elsewhere;
 * kills in a row add up */
static Buf killb;
static unsigned kill_key;
static int clip_owned;

static void
kill_save(const char *s, size_t n, int prepend)
{
	if(kill_key + 1 != keyno || !killb.d) buf_set(&killb, "");
	if(prepend) {
		char *old = xstrdup(buf_str(&killb));
		buf_set(&killb, "");
		buf_add(&killb, s, n);
		buf_add(&killb, old, strlen(old));
		free(old);
	} else
		buf_add(&killb, s, n);
	kill_key = keyno;
	if(dpy) {
		XSetSelectionOwner(dpy, a_clip, win, CurrentTime);
		clip_owned = XGetSelectionOwner(dpy, a_clip) == win;
	}
}

static void
ed_kill(Ed *e, size_t from, size_t to, int prepend)
{
	if(to > e->b->n) to = e->b->n;
	if(to <= from) return;
	kill_save(e->b->d + from, to - from, prepend);
	ed_delete(e, from, to, 0);
}

static int
word_at(const char *s, size_t i)
{
	return g_unichar_isalnum(g_utf8_get_char(s + i));
}

static size_t
word_fwd(const char *s, size_t n, size_t i)
{
	while(i < n && !word_at(s, i)) i = utf8_next(s, n, i);
	while(i < n && word_at(s, i)) i = utf8_next(s, n, i);
	return i;
}

static size_t
word_back(const char *s, size_t i)
{
	while(i && !word_at(s, utf8_prev(s, i))) i = utf8_prev(s, i);
	while(i && word_at(s, utf8_prev(s, i))) i = utf8_prev(s, i);
	return i;
}

/* up or down a display line of the focused text row; 0 at its edge */
static int
text_line(int dir)
{
	Field *f = &F[focus];
	const char *t = buf_str(&f->text);
	int line, x, idx, tr;
	double vw = panel_w - label_w - 3 * pad;
	pango_layout_set_attributes(wrap, NULL);
	pango_layout_set_width(wrap, (int)(vw * PANGO_SCALE));
	pango_layout_set_text(wrap, *t ? t : " ", -1);
	pango_layout_index_to_line_x(wrap, (int)f->caret, 0, &line, &x);
	if((dir < 0 && line == 0) || (dir > 0 && line >= pango_layout_get_line_count(wrap) - 1)) return 0;
	PangoLayoutLine *pl = pango_layout_get_line_readonly(wrap, line + dir);
	pango_layout_line_x_to_index(pl, x, &idx, &tr);
	while(tr-- > 0) idx = (int)utf8_next(t, f->text.n, (size_t)idx);
	f->caret = (size_t)idx > f->text.n ? f->text.n : (size_t)idx;
	return 1;
}

/* pasted bytes as valid UTF-8 (a NUL or a stray byte becomes U+FFFD), so pango shows them */
static void
paste_text(const char *raw, size_t rn)
{
	char *s = g_utf8_make_valid(raw, (gssize)rn);
	const size_t n = strlen(s);
	Ed e;
	if(ed_get(&e)) {
		if(!e.multi) {
			size_t j = 0;
			for(size_t i = 0; i < n; i++)
				if(s[i] != '\r') s[j++] = s[i] == '\n' ? ' ' : s[i];
			s[j] = 0;
		}
		ed_insert(&e, s, strlen(s), 0);
	}
	g_free(s);
}

static void
request_paste(Atom selection)
{
	XConvertSelection(dpy, selection, a_utf8, a_pinsel_paste, win, CurrentTime);
}

/* another program wants what was killed */
static void
selection_request(XSelectionRequestEvent *r)
{
	XEvent ev = { 0 };
	Atom prop = r->property != None ? r->property : r->target;
	ev.xselection.type = SelectionNotify;
	ev.xselection.requestor = r->requestor;
	ev.xselection.selection = r->selection;
	ev.xselection.target = r->target;
	ev.xselection.time = r->time;
	ev.xselection.property = None;
	if(r->selection == a_clip && clip_owned) {
		if(r->target == a_targets) {
			Atom t[] = { a_targets, a_utf8, XA_STRING };
			XChangeProperty(dpy, r->requestor, prop, XA_ATOM, 32, PropModeReplace, (unsigned char *)t, 3);
			ev.xselection.property = prop;
		} else if(r->target == a_utf8 || r->target == XA_STRING) {
			XChangeProperty(dpy, r->requestor, prop, r->target, 8, PropModeReplace,
				(const unsigned char *)buf_str(&killb), (int)killb.n);
			ev.xselection.property = prop;
		}
	}
	XSendEvent(dpy, r->requestor, False, NoEventMask, &ev);
}

/* ------------------------------------------------------- reference names */

/* the prompts' <imageN> after the references row changed: map[old - 1] is the new number
 * (0: the picture is gone, and so is its name, with a space beside it) */
typedef struct { Buf out; const char *s; size_t at; const int *map; int nmap, changed; } Remap;

static void
remap_span(void *u, size_t from, size_t to, int n)
{
	Remap *r = u;
	char tok[24];
	if(n > r->nmap || r->map[n - 1] == n) return;
	if(!r->map[n - 1]) {
		if(from > r->at && r->s[from - 1] == ' ') from--;
		else if(r->s[to] == ' ') to++;
	}
	buf_add(&r->out, r->s + r->at, from - r->at);
	if(r->map[n - 1]) {
		snprintf(tok, sizeof tok, "<image%d>", r->map[n - 1]);
		buf_add(&r->out, tok, strlen(tok));
	}
	r->at = to;
	r->changed = 1;
}

static void
remap_refs(const int *map, int nmap)
{
	for(int k = K_PROMPT; k <= K_NEG; k++) {
		Remap r = { { 0 }, buf_str(&F[k].text), 0, map, nmap, 0 };
		unsigned long long m;
		buf_set(&r.out, "");
		named_refs_spans(r.s, &m, remap_span, &r);
		if(r.changed) {
			buf_add(&r.out, r.s + r.at, strlen(r.s + r.at));
			undo_note(k, 0);
			buf_set(&F[k].text, buf_str(&r.out));
			if(F[k].caret > F[k].text.n) F[k].caret = F[k].text.n;
			F[k].mark_on = 0;
			edit_ver++;
		}
		free(r.out.d);
	}
}

/* <imageN> typed into a prompt row at a byte position, spaced from the words around it */
static void
insert_image_name(int k, size_t pos, int n)
{
	Field *f = &F[k];
	const char *t;
	char tok[32];
	Ed e;
	if(prompt.open) prompt.open = 0;
	set_focus(k);
	scroll_to_focus();
	if(!ed_get(&e)) return;
	t = buf_str(&f->text);
	if(pos > f->text.n) pos = f->text.n;
	snprintf(tok, sizeof tok, "%s<image%d>%s", pos && !g_ascii_isspace(t[pos - 1]) ? " " : "", n,
		pos == f->text.n || (!g_ascii_isspace(t[pos]) && !strchr(",.;:!?'\")", t[pos])) ? " " : "");
	f->caret = pos;
	ed_insert(&e, tok, strlen(tok), 0);
	if(n > F[K_REFS].npics)
		set_message(&c_warn, "<image%d> is not on the references row yet (it has %d) - C-c r adds one", n, F[K_REFS].npics);
	else
		set_message(&c_ok, "<image%d> is %s", n, F[K_REFS].pics[n - 1].name);
}

/* --------------------------------------------------------------- mask painting
 *
 * The mask is painted on the init picture: what is painted is repainted by the model, the rest
 * kept. It is an A8 surface of the init picture's size, sent as a black and white PNG after
 * every stroke. */

static const unsigned char *mask_from;   /* the mask row's bytes mask_a8 was made into */
#define MASK_UNDO 16
static cairo_surface_t *mask_undo[MASK_UNDO];
static int nmask_undo;

static cairo_surface_t *
a8_copy(cairo_surface_t *s)
{
	cairo_surface_t *d = cairo_image_surface_create(CAIRO_FORMAT_A8, cairo_image_surface_get_width(s),
		cairo_image_surface_get_height(s));
	cairo_t *cr = cairo_create(d);
	cairo_set_operator(cr, CAIRO_OPERATOR_SOURCE);
	cairo_set_source_surface(cr, s, 0, 0);
	cairo_paint(cr);
	cairo_destroy(cr);
	return d;
}

static void
mask_undo_clear(void)
{
	for(int i = 0; i < nmask_undo; i++) cairo_surface_destroy(mask_undo[i]);
	nmask_undo = 0;
}

static void
mask_push(void)
{
	if(nmask_undo == MASK_UNDO) {
		cairo_surface_destroy(mask_undo[0]);
		memmove(mask_undo, mask_undo + 1, sizeof *mask_undo * (MASK_UNDO - 1));
		nmask_undo--;
	}
	mask_undo[nmask_undo++] = a8_copy(mask_a8);
}

/* the painted mask becomes the mask row's picture */
static void
mask_commit(void)
{
	const int w = cairo_image_surface_get_width(mask_a8), h = cairo_image_surface_get_height(mask_a8);
	cairo_surface_t *rgb = cairo_image_surface_create(CAIRO_FORMAT_RGB24, w, h);
	cairo_t *cr = cairo_create(rgb);
	Buf png = { 0 };
	Pic p = { 0 };
	cairo_set_source_rgb(cr, 0, 0, 0);
	cairo_paint(cr);
	cairo_set_source_rgb(cr, 1, 1, 1);
	cairo_mask_surface(cr, mask_a8, 0, 0);
	cairo_destroy(cr);
	cairo_surface_flush(rgb);
	if(cairo_surface_write_to_png_stream(rgb, png_sink, &png) != CAIRO_STATUS_SUCCESS || !png.n) {
		free(png.d);
		cairo_surface_destroy(rgb);
		set_message(&c_error, "cannot encode the mask");
		return;
	}
	p.s = rgb, p.w = w, p.h = h;
	p.bytes = (unsigned char *)png.d, p.nbytes = png.n;
	p.name = xstrdup("painted mask");
	pic_free(&F[K_MASK].pics[0]);
	F[K_MASK].pics[0] = p;
	F[K_MASK].npics = 1;
	mask_from = p.bytes;
}

static int
mask_begin(void)
{
	const Pic *ip;
	if(F[K_MASK].hidden || F[K_INIT].hidden) {
		set_message(&c_warn, "this model takes no mask");
		return 0;
	}
	if(!F[K_INIT].npics) {
		set_message(&c_warn, "a mask is painted on the init picture: C-c i loads one, C-c I takes the picture on the canvas");
		return 0;
	}
	ip = &F[K_INIT].pics[0];
	if(mask_a8 && (cairo_image_surface_get_width(mask_a8) != ip->w || cairo_image_surface_get_height(mask_a8) != ip->h ||
	               !F[K_MASK].npics || F[K_MASK].pics[0].bytes != mask_from)) {
		cairo_surface_destroy(mask_a8);
		mask_a8 = NULL;
		mask_undo_clear();
	}
	if(!mask_a8) {
		mask_a8 = cairo_image_surface_create(CAIRO_FORMAT_A8, ip->w, ip->h);
		if(F[K_MASK].npics) {
			/* a loaded mask, stretched to the init picture: its brightness (transparent is black) */
			const Pic *mp = &F[K_MASK].pics[0];
			cairo_surface_t *t = cairo_image_surface_create(CAIRO_FORMAT_ARGB32, ip->w, ip->h);
			cairo_t *cr = cairo_create(t);
			unsigned char *src, *dst;
			int ss, ds;
			cairo_scale(cr, (double)ip->w / mp->w, (double)ip->h / mp->h);
			cairo_set_source_surface(cr, mp->s, 0, 0);
			cairo_paint(cr);
			cairo_destroy(cr);
			cairo_surface_flush(t);
			cairo_surface_flush(mask_a8);
			src = cairo_image_surface_get_data(t), ss = cairo_image_surface_get_stride(t);
			dst = cairo_image_surface_get_data(mask_a8), ds = cairo_image_surface_get_stride(mask_a8);
			for(int y = 0; y < ip->h; y++)
				for(int x = 0; x < ip->w; x++) {
					uint32_t v = ((uint32_t *)(src + (size_t)y * ss))[x];
					dst[(size_t)y * ds + x] = (unsigned char)(((v >> 16 & 255) * 299 + (v >> 8 & 255) * 587 + (v & 255) * 114) / 1000);
				}
			cairo_surface_mark_dirty(mask_a8);
			cairo_surface_destroy(t);
		}
		mask_commit();
	}
	if(brush <= 0) brush = fmax(4, round(fmin(ip->w, ip->h) * 0.06));
	mask_mode = 1;
	fitted = 1;
	set_message(&c_ok, "painting the mask on the init picture: the red part is repainted - F1 explains");
	return 1;
}

static void
mask_end(void)
{
	if(!mask_mode) return;
	mask_mode = 0;
	stroke = 0;
	fitted = 1;
	set_message(&c_ok, "the mask is set - C-c C-c paints (strength %.2f)", F[K_STRENGTH].v);
}

/* the init picture went away or changed its size */
static void
mask_check(void)
{
	if(mask_mode && (!F[K_INIT].npics || !mask_a8 || cairo_image_surface_get_width(mask_a8) != F[K_INIT].pics[0].w ||
	                 cairo_image_surface_get_height(mask_a8) != F[K_INIT].pics[0].h))
		mask_mode = 0, stroke = 0;
}

static void
mask_line(double x0, double y0, double x1, double y1)
{
	cairo_t *cr = cairo_create(mask_a8);
	cairo_set_operator(cr, stroke > 0 ? CAIRO_OPERATOR_OVER : CAIRO_OPERATOR_CLEAR);
	cairo_set_source_rgba(cr, 0, 0, 0, 1);
	cairo_set_line_width(cr, brush);
	cairo_set_line_cap(cr, CAIRO_LINE_CAP_ROUND);
	cairo_move_to(cr, x0, y0);
	cairo_line_to(cr, x1, y1);
	cairo_stroke(cr);
	cairo_destroy(cr);
}

static void
mask_brush(double f)
{
	brush = fmin(2048, fmax(1, round(brush * f)));
	set_message(&c_dim, "brush %.0f px", brush);
}

/* the whole mask: 0 clear, 1 fill, 2 negate */
static void
mask_all(int how)
{
	cairo_surface_t *old;
	cairo_t *cr;
	if(!mask_mode && !mask_begin()) return;
	mask_push();
	old = how == 2 ? a8_copy(mask_a8) : NULL;
	cr = cairo_create(mask_a8);
	cairo_set_operator(cr, CAIRO_OPERATOR_SOURCE);
	cairo_set_source_rgba(cr, 0, 0, 0, how ? 1 : 0);
	cairo_paint(cr);
	if(old) {
		cairo_set_operator(cr, CAIRO_OPERATOR_DEST_OUT);
		cairo_set_source_surface(cr, old, 0, 0);
		cairo_paint(cr);
		cairo_surface_destroy(old);
	}
	cairo_destroy(cr);
	mask_commit();
}

static void
mask_undo_one(void)
{
	if(!nmask_undo) {
		set_message(&c_dim, "no further undo of the mask");
		return;
	}
	cairo_surface_destroy(mask_a8);
	mask_a8 = mask_undo[--nmask_undo];
	mask_commit();
	set_message(&c_dim, "undo: the mask");
}

/* ------------------------------------------------------------------- commands */

static void prompt_open(int kind, const char *label, int target, const char *initial);
static void quit(void);


/* a picture file into a picture row, through the minibuffer */
static void
open_path(int k)
{
	char *cwd, *t, *init;
	if(F[k].hidden) {
		set_message(&c_warn, "this model takes no %s", k == K_REFS ? "reference pictures" : k == K_INIT ? "init picture" : "mask");
		return;
	}
	cwd = getcwd(NULL, 0), t = tilde(cwd ? cwd : ".");
	init = g_strdup_printf("%s/", t);
	prompt_open(P_PATH, k == K_REFS ? "add reference" : k == K_INIT ? "init picture" : "mask", k, init);
	g_free(init);
	g_free(t);
	free(cwd);
}

/* the servers connected to, newest first, in $XDG_CONFIG_HOME/pinsel/servers */
#define MAX_SERVERS 12

static char *
servers_path(void)
{
	return g_build_filename(g_get_user_config_dir(), "pinsel", "servers", NULL);
}

static int
servers_read(char **out, int max)
{
	char *path = servers_path(), *text = NULL, *save = NULL;
	int n = 0;
	if(g_file_get_contents(path, &text, NULL, NULL))
		for(char *l = strtok_r(text, "\r\n", &save); l && n < max; l = strtok_r(NULL, "\r\n", &save)) {
			g_strstrip(l);
			if(*l) out[n++] = xstrdup(l);
		}
	g_free(text);
	g_free(path);
	return n;
}

static void
servers_remember(const char *s)
{
	char *list[MAX_SERVERS], *path = servers_path(), *dir = g_path_get_dirname(path);
	int n = servers_read(list, MAX_SERVERS);
	GString *g = g_string_new(s);
	g_string_append_c(g, '\n');
	for(int i = 0, kept = 1; i < n; i++) {
		if(strcmp(list[i], s) && kept++ < MAX_SERVERS) g_string_append_printf(g, "%s\n", list[i]);
		free(list[i]);
	}
	if(g_mkdir_with_parents(dir, 0700) || !g_file_set_contents(path, g->str, (gssize)g->len, NULL))
		fprintf(stderr, "pinsel: cannot write %s\n", path);
	g_string_free(g, TRUE);
	g_free(dir);
	g_free(path);
}

/* host:port or a URL; the old name stays allocated, as a thread may still be reading it */
static void
connect_to(const char *name)
{
	char *t = g_strstrip(g_strdup(name));
	size_t n = strlen(t);
	while(n && t[n - 1] == '/') t[--n] = 0;
	if(!*t) {
		g_free(t);
		return;
	}
	if(job.running) {
		set_message(&c_warn, "a painting is running - C-c C-k cancels it first");
		g_free(t);
		return;
	}
	server = t;
	pthread_mutex_lock(&lock);
	server_gen++;
	pthread_mutex_unlock(&lock);
	state = S_OFFLINE;
	model_name[0] = 0;
	if(dpy) {
		char title[512];
		snprintf(title, sizeof title, "pinsel - %s", server);
		XStoreName(dpy, win, title);
	}
	servers_remember(server);
	set_message(&c_dim, "asking %s", server);
	caps_fetch();
}

static void c_connect(int a) { (void)a; prompt_open(P_SERVER, "connect to", -1, ""); }
static void c_paint(int a) { (void)a; commit_number(focus); mask_check(); start_job(); }
static void c_cancel(int a) { (void)a; if(job.running) cancel_job(); else set_message(&c_dim, "nothing is painting"); }
/* C-g: leave the mark, a typed number, a stroke, mask painting, the help - one at a time, as
 * emacs's keyboard-quit leaves one thing */
static void
c_quit_kbd(int a)
{
	(void)a;
	stroke = 0;
	if(F[focus].mark_on || F[focus].editing) F[focus].mark_on = 0, F[focus].editing = 0;
	else if(mask_mode) mask_end();
	else if(help_open) help_open = 0, resize(win_w, win_h);
	if(job.running) set_message(&c_dim, "quit - C-c C-k (or ESC) cancels the painting");
	else set_message(&c_dim, "quit");
}
/* ESC: C-g, except that a painting in progress is cancelled first */
static void
c_escape(int a)
{
	if(job.running) {
		F[focus].mark_on = 0;
		cancel_job();
	} else
		c_quit_kbd(a);
}
static void c_refresh(int a) { (void)a; set_message(&c_dim, "asking %s", server); caps_fetch(); }
static void c_mx(int a) { (void)a; prompt_open(P_COMMAND, "M-x", -1, ""); }
static void c_help(int a) { (void)a; help_open = !help_open; help_scroll = 0; resize(win_w, win_h); }
static void c_describe_key(int a) { (void)a; describing = 1; set_message(&c_accent, "describe key: type a key (or a prefix and a key)"); }
static void c_describe_cmd(int a) { (void)a; prompt_open(P_DESCRIBE, "describe command", -1, ""); }
static void c_ref_guide(int a) { (void)a; if(!help_open) c_help(0); help_to_refs = 1; }
static void c_help_scroll(int a) { if(!a) a = 1; if(!help_open) c_help(0); help_scroll = fmax(0, help_scroll + a * (win_h - 2 * bar_h - 3 * row_h)); }
static void c_save(int a) { (void)a; save_picture(NULL); }
static void
c_save_as(int a)
{
	char *t = tilde(outdir), *init = g_strdup_printf("%s%s", t, *t && t[strlen(t) - 1] == '/' ? "" : "/");
	(void)a;
	prompt_open(P_SAVE, "save as", -1, init);
	g_free(init);
	g_free(t);
}
static void c_quit(int a) { (void)a; quit(); }
static void
c_find(int a)
{
	int k = F[focus].kind == F_REFS || F[focus].kind == F_IMAGE ? focus : K_REFS;
	(void)a;
	if(F[k].hidden && !F[K_INIT].hidden) k = K_INIT;
	open_path(k);
}
static void c_prev_pic(int a) { (void)a; if(shown > 0) shown--, fitted = 1; else set_message(&c_dim, "the first picture"); }
static void c_next_pic(int a) { (void)a; if(shown < nhist - 1) shown++, fitted = 1; else set_message(&c_dim, "the newest picture"); }
static void c_first_pic(int a) { (void)a; if(nhist) shown = 0, fitted = 1; }
static void c_last_pic(int a) { (void)a; if(nhist) shown = nhist - 1, fitted = 1; }
static void c_reuse(int a) { (void)a; if(shown < 0) set_message(&c_dim, "no picture yet"); else reuse_settings(); }
static void c_add_ref(int a) { (void)a; open_path(K_REFS); }
static void c_set_init(int a) { (void)a; open_path(K_INIT); }
static void c_set_mask(int a) { (void)a; open_path(K_MASK); }
static void
c_shown_to(int k)
{
	if(F[k].hidden) set_message(&c_warn, "this model takes no %s", k == K_REFS ? "reference pictures" : "init picture");
	else if(shown < 0 || shown >= nhist) set_message(&c_dim, "no picture on the canvas yet");
	else use_shown(k);
}
static void c_shown_ref(int a) { (void)a; c_shown_to(K_REFS); }
static void c_shown_init(int a) { (void)a; c_shown_to(K_INIT); }
static void
c_clear_pics(int k)
{
	if(!F[k].npics) return;
	if(k == K_REFS) {
		int map[MAX_REFS] = { 0 };
		remap_refs(map, F[k].npics);
	}
	while(F[k].npics) F[k].cur = 0, remove_pic(k);
	set_message(&c_dim, "%s: none", F[k].label);
}
static void c_clear_refs(int a) { (void)a; c_clear_pics(K_REFS); }
static void c_clear_init(int a) { (void)a; c_clear_pics(K_INIT); }
static void c_clear_mask(int a) { (void)a; c_clear_pics(K_MASK); }
static void
c_insert_ref(int a)
{
	if(F[K_REFS].hidden) {
		set_message(&c_warn, "this model takes no reference pictures");
		return;
	}
	if(a > 0) {
		int k = focus == K_NEG ? K_NEG : K_PROMPT;
		insert_image_name(k, focus == k ? F[k].caret : F[k].text.n, a);
	} else if(!F[K_REFS].npics)
		set_message(&c_warn, "no reference pictures yet - C-c r adds one");
	else
		prompt_open(P_IMGREF, "insert reference", -1, "");
}
/* the selected reference one place earlier or later; the prompts' names follow */
static void
c_move_ref(int dir)
{
	Field *f = &F[K_REFS];
	int i = f->cur, j = i + dir, map[MAX_REFS];
	Pic t;
	if(f->npics < 2 || j < 0 || j >= f->npics) return;
	for(int n = 0; n < f->npics; n++) map[n] = n + 1;
	map[i] = j + 1, map[j] = i + 1;
	t = f->pics[i], f->pics[i] = f->pics[j], f->pics[j] = t;
	f->cur = j;
	remap_refs(map, f->npics);
	set_message(&c_ok, "%s is <image%d> now; the prompt follows", f->pics[j].name, j + 1);
}
static void c_ref_earlier(int a) { (void)a; c_move_ref(-1); }
static void c_ref_later(int a) { (void)a; c_move_ref(1); }
static void c_new_seed(int a) { (void)a; F[K_SEED].seed = (long long)(((unsigned)rand() << 8 ^ (unsigned)rand()) & 0x7fffffff); set_message(&c_dim, "seed %lld", F[K_SEED].seed); }
static void c_random_seed(int a) { (void)a; F[K_SEED].seed = F[K_SEED].seed < 0 ? 42 : -1; set_message(&c_dim, F[K_SEED].seed < 0 ? "seed: random per painting" : "seed: 42"); }
static void c_next_row(int a) { (void)a; commit_number(focus); move_focus(1); }
static void c_prev_row(int a) { (void)a; commit_number(focus); move_focus(-1); }
static void
c_first_last_row(int last)
{
	int k = last ? NFIELDS - 1 : 0;
	while(k >= 0 && k < NFIELDS && (!visible(k) || F[k].kind == F_SECTION)) k += last ? -1 : 1;
	if(k < 0 || k >= NFIELDS) return;
	set_focus(k);
	scroll_to_focus();
}
static void
c_text_begin(int a)
{
	Ed e;
	(void)a;
	if(ed_get(&e)) *e.caret = 0;
	else c_first_last_row(0);
}
static void
c_text_end(int a)
{
	Ed e;
	(void)a;
	if(ed_get(&e)) *e.caret = e.b->n;
	else c_first_last_row(1);
}
static void
c_scroll_panel(int dir)
{
	const double h = win_h - 2 * bar_h - 2 * pad;
	panel_scroll = fmax(0, fmin(panel_total() - h, panel_scroll + dir * (h - 2 * row_h)));
	if(panel_scroll < 0) panel_scroll = 0;
}
static void c_scroll_down(int a) { (void)a; c_scroll_panel(1); }
static void c_scroll_up(int a) { (void)a; c_scroll_panel(-1); }
static void c_go_prompt(int a) { (void)a; set_focus(K_PROMPT); F[K_PROMPT].caret = F[K_PROMPT].text.n; scroll_to_focus(); }
static void
c_zoom(int how)
{
	double cx = canvas_x() + canvas_w() / 2, cy = canvas_y() + canvas_h() / 2;
	if(how == 0) zoom_fit();
	else if(how == 1) zoom_at(ZOOM_STEP, cx, cy);
	else if(how == -1) zoom_at(1 / ZOOM_STEP, cx, cy);
	else if(canvas_pic()) zoom_at(1 / zoom, cx, cy);
}
static void c_zoom_in(int a) { (void)a; c_zoom(1); }
static void c_zoom_out(int a) { (void)a; c_zoom(-1); }
static void c_zoom_fit(int a) { (void)a; c_zoom(0); scroll_to_focus(); }
static void c_zoom_one(int a) { (void)a; c_zoom(2); }

/* motion: in text the caret moves, on a value row the value changes */
static void
c_char(int dir)
{
	Ed e;
	if(ed_get(&e)) {
		*e.caret = dir > 0 ? utf8_next(e.b->d, e.b->n, *e.caret) : utf8_prev(e.b->d, *e.caret);
		return;
	}
	commit_number(focus);
	adjust(focus, dir, 0);
}
static void c_fwd_char(int a) { (void)a; c_char(1); }
static void c_back_char(int a) { (void)a; c_char(-1); }
static void
c_word(int dir)
{
	Ed e;
	if(ed_get(&e)) {
		*e.caret = dir > 0 ? word_fwd(e.b->d, e.b->n, *e.caret) : word_back(e.b->d, *e.caret);
		return;
	}
	commit_number(focus);
	adjust(focus, dir, 1);
}
static void c_fwd_word(int a) { (void)a; c_word(1); }
static void c_back_word(int a) { (void)a; c_word(-1); }
static void c_more(int a) { Ed e; if(ed_get(&e)) c_char(a); else { commit_number(focus); adjust(focus, a, 1); } }
static void c_inc_more(int a) { (void)a; c_more(1); }
static void c_dec_more(int a) { (void)a; c_more(-1); }
static void
c_line(int dir)
{
	if(!prompt.open && is_text(focus) && text_line(dir)) return;
	commit_number(focus);
	move_focus(dir);
}
static void c_next_line(int a) { (void)a; c_line(1); }
static void c_prev_line(int a) { (void)a; c_line(-1); }
static void
c_bol(int a)
{
	Ed e;
	(void)a;
	if(!ed_get(&e)) return;
	while(*e.caret && e.b->d[*e.caret - 1] != '\n') (*e.caret)--;
}
static void
c_eol(int a)
{
	Ed e;
	(void)a;
	if(!ed_get(&e)) return;
	while(*e.caret < e.b->n && e.b->d[*e.caret] != '\n') (*e.caret)++;
}
/* DEL and C-d with an active region delete the region, as emacs's delete-active-region */
static int
ed_delete_region(Ed *e)
{
	size_t a = *e->mark < *e->caret ? *e->mark : *e->caret, b = *e->mark < *e->caret ? *e->caret : *e->mark;
	if(!*e->mark_on || a == b) return 0;
	ed_delete(e, a, b, 2);
	return 1;
}

static void
c_del_char(int a)
{
	Ed e;
	Field *f = &F[focus];
	(void)a;
	if(ed_get(&e)) {
		if(!ed_delete_region(&e)) ed_delete(&e, *e.caret, utf8_next(e.b->d, e.b->n, *e.caret), 2);
		return;
	}
	if(f->kind == F_REFS || f->kind == F_IMAGE) remove_pic(focus);
	else if(f->nan_ok) f->v = NAN, f->editing = 0;
	else if(f->kind == F_SEED) f->seed = -1, f->editing = 0;
}
static void
c_del_back(int a)
{
	Ed e;
	Field *f = &F[focus];
	(void)a;
	if(ed_get(&e)) {
		if(!ed_delete_region(&e)) ed_delete(&e, utf8_prev(e.b->d, *e.caret), *e.caret, 2);
		return;
	}
	if(f->editing && f->text.n) f->text.n = utf8_prev(f->text.d, f->text.n), f->text.d[f->text.n] = 0;
}
static void c_kill_word(int a) { Ed e; (void)a; if(ed_get(&e)) ed_kill(&e, *e.caret, word_fwd(e.b->d, e.b->n, *e.caret), 0); }
static void c_bkill_word(int a) { Ed e; (void)a; if(ed_get(&e)) ed_kill(&e, word_back(e.b->d, *e.caret), *e.caret, 1); }
static void
c_kill_line(int a)
{
	Ed e;
	size_t to;
	(void)a;
	if(!ed_get(&e)) return;
	to = *e.caret;
	while(to < e.b->n && e.b->d[to] != '\n') to++;
	if(to == *e.caret && to < e.b->n) to++;  /* at a line's end: the newline */
	ed_kill(&e, *e.caret, to, 0);
}
static int
region(Ed *e, size_t *a, size_t *b)
{
	if(!*e->mark_on) {
		set_message(&c_dim, "the mark is not set - C-SPC sets it, C-x h marks the whole row");
		return 0;
	}
	*a = *e->mark < *e->caret ? *e->mark : *e->caret;
	*b = *e->mark < *e->caret ? *e->caret : *e->mark;
	return 1;
}
static void c_kill_region(int a) { Ed e; size_t x, y; (void)a; if(ed_get(&e) && region(&e, &x, &y)) ed_kill(&e, x, y, 0); }
static void
c_copy_region(int a)
{
	Ed e;
	size_t x, y;
	(void)a;
	if(!ed_get(&e) || !region(&e, &x, &y)) return;
	kill_save(e.b->d + x, y - x, 0);
	*e.mark_on = 0;
	set_message(&c_dim, "copied %zu bytes", y - x);
}
static void
c_yank(int a)
{
	(void)a;
	if(clip_owned && killb.n) paste_text(killb.d, killb.n);
	else request_paste(a_clip);
}
static void c_set_mark(int a) { Ed e; (void)a; if(ed_get(&e)) *e.mark = *e.caret, *e.mark_on = 1, set_message(&c_dim, "mark set"); }
static void c_mark_all(int a) { Ed e; (void)a; if(ed_get(&e)) *e.mark = 0, *e.caret = e.b->n, *e.mark_on = 1; }
static void c_undo(int a) { (void)a; if(mask_mode) mask_undo_one(); else snap_restore(undos, &nundo, redos, &nredo, "undo"); }
static void c_redo(int a) { (void)a; snap_restore(redos, &nredo, undos, &nundo, "redo"); }
static void
c_newline(int a)
{
	Ed e;
	(void)a;
	if(ed_get(&e) && e.multi) ed_insert(&e, "\n", 1, 0);
	else set_message(&c_dim, "one line only here");
}
static void
c_transpose(int a)
{
	Ed e;
	size_t p, q, r;
	(void)a;
	if(!ed_get(&e) || !*e.caret) return;
	if(*e.caret == e.b->n) *e.caret = utf8_prev(e.b->d, *e.caret);
	p = utf8_prev(e.b->d, *e.caret), q = *e.caret, r = utf8_next(e.b->d, e.b->n, q);
	if(!q || r == q) return;
	{
		char *t = g_strndup(e.b->d + p, q - p);
		undo_note(e.k, 0);
		memmove(e.b->d + p, e.b->d + q, r - q);
		memcpy(e.b->d + p + (r - q), t, q - p);
		g_free(t);
		*e.caret = r;
		edit_ver++;
	}
}
static void
c_case_word(int how)
{
	Ed e;
	size_t a, b;
	char *w, *n;
	if(!ed_get(&e)) return;
	a = *e.caret, b = word_fwd(e.b->d, e.b->n, a);
	while(a < b && !word_at(e.b->d, a)) a = utf8_next(e.b->d, e.b->n, a);
	if(a >= b) return;
	w = g_strndup(e.b->d + a, b - a);
	if(how == 0) n = g_utf8_strup(w, -1);
	else if(how == 1) n = g_utf8_strdown(w, -1);
	else {
		char *rest = g_utf8_strdown(g_utf8_next_char(w), -1), *first = g_utf8_strup(w, g_utf8_next_char(w) - w);
		n = g_strconcat(first, rest, NULL);
		g_free(rest);
		g_free(first);
	}
	*e.caret = a;
	ed_delete(&e, a, b, 0);
	undo_kind = 0;
	{
		Ed e2;
		ed_get(&e2);
		ed_insert(&e2, n, strlen(n), 0);
	}
	g_free(w);
	g_free(n);
}
static void c_upcase(int a) { (void)a; c_case_word(0); }
static void c_downcase(int a) { (void)a; c_case_word(1); }
static void c_capitalize(int a) { (void)a; c_case_word(2); }
static void
c_clear_row(int a)
{
	Ed e;
	(void)a;
	if(ed_get(&e)) ed_delete(&e, 0, e.b->n, 0);
	else c_del_char(0);
}
static void apply_scale(void);
static void c_scale_up(int a) { (void)a; ui_scale = fmin(4, ui_scale * 1.15); apply_scale(); }
static void c_scale_down(int a) { (void)a; ui_scale = fmax(0.5, ui_scale / 1.15); apply_scale(); }
static void c_scale_reset(int a) { (void)a; ui_scale = 1; apply_scale(); }
static void c_mask_mode(int a) { (void)a; if(mask_mode) mask_end(); else mask_begin(); }
static void c_mask_clear(int a) { (void)a; mask_all(0); }
static void c_mask_fill(int a) { (void)a; mask_all(1); }
static void c_mask_negate(int a) { (void)a; mask_all(2); }
static void c_brush_up(int a) { (void)a; mask_brush(1.25); }
static void c_brush_down(int a) { (void)a; mask_brush(0.8); }

static void c_isearch_fwd(int a);
static void c_isearch_back(int a);

enum { G_PAINT, G_PICTURES, G_REFS, G_MASK, G_ROWS, G_EDIT, G_HELP, NGROUPS };
static const char *const group_name[NGROUPS] = {
	"painting", "pictures", "reference pictures", "the mask", "rows", "editing text", "help and view",
};
#define CF_MINI 1              /* also in the minibuffer */

typedef struct {
	const char *name;
	void (*fn)(int);
	int group, flags;
	const char *extra;         /* keys outside the table, as the help shows them */
	const char *doc;
} Cmd;

static const Cmd cmds[] = {
	{ "paint", c_paint, G_PAINT, 0, NULL, "paint the request as the rows say" },
	{ "cancel-painting", c_cancel, G_PAINT, 0, NULL, "ask the server to stop; again: stop waiting for it" },
	{ "keyboard-quit", c_quit_kbd, G_PAINT, CF_MINI, NULL, "leave a prefix, the minibuffer, a typed number or the mark" },
	{ "escape", c_escape, G_PAINT, 0, NULL, "cancel the painting, else leave mask painting, a typed number, the help" },
	{ "refresh-server", c_refresh, G_PAINT, 0, NULL, "ask the server for its model and options again" },
	{ "connect", c_connect, G_PAINT, 0, "a click on the server's name in the top bar",
	  "connect to another server: host:port or a URL; the ones used before are offered" },
	{ "save-picture", c_save, G_PICTURES, 0, NULL, "save the shown picture in the -o folder" },
	{ "save-picture-as", c_save_as, G_PICTURES, 0, NULL, "save the shown picture under a name" },
	{ "previous-picture", c_prev_pic, G_PICTURES, 0, "[ (outside text)", "the session's previous picture" },
	{ "next-picture", c_next_pic, G_PICTURES, 0, "] (outside text)", "the session's next picture" },
	{ "first-picture", c_first_pic, G_PICTURES, 0, NULL, "the session's first picture" },
	{ "last-picture", c_last_pic, G_PICTURES, 0, NULL, "the session's newest picture" },
	{ "reuse-settings", c_reuse, G_PICTURES, 0, NULL, "the shown picture's prompt, size, steps, seed... back into the rows" },
	{ "zoom-in", c_zoom_in, G_PICTURES, 0, "+ (outside text and numbers) · the wheel over the picture", "zoom into the picture" },
	{ "zoom-out", c_zoom_out, G_PICTURES, 0, "- · the wheel over the picture", "zoom out of the picture" },
	{ "zoom-fit", c_zoom_fit, G_PICTURES, 0, "0", "the whole picture in the window" },
	{ "zoom-actual-size", c_zoom_one, G_PICTURES, 0, "1", "one screen pixel per picture pixel" },
	{ "add-reference", c_add_ref, G_REFS, 0, "drop files", "add a picture file to the references: the newest is <imageN>" },
	{ "find-picture", c_find, G_REFS, 0, NULL, "a picture file for the focused picture row (else the references)" },
	{ "insert-image-reference", c_insert_ref, G_REFS, 0, "C-c 1 ... C-c 9; drag a thumbnail onto the prompt",
	  "type <imageN> into the prompt at the caret; M-x lets you pick one by its file" },
	{ "shown-as-reference", c_shown_ref, G_REFS, 0, NULL, "the picture on the canvas becomes the newest reference" },
	{ "reference-earlier", c_ref_earlier, G_REFS, 0, NULL, "the selected reference one place up; the prompt's names follow" },
	{ "reference-later", c_ref_later, G_REFS, 0, NULL, "the selected reference one place down; the prompt's names follow" },
	{ "clear-references", c_clear_refs, G_REFS, 0, NULL, "remove every reference picture" },
	{ "set-init-picture", c_set_init, G_MASK, 0, NULL, "a picture file to start from (img2img)" },
	{ "shown-as-init", c_shown_init, G_MASK, 0, NULL, "the picture on the canvas becomes the init picture" },
	{ "clear-init-picture", c_clear_init, G_MASK, 0, NULL, "back to painting from noise" },
	{ "paint-mask", c_mask_mode, G_MASK, 0, NULL, "paint the mask on the init picture, or stop: left button paints, right erases" },
	{ "load-mask", c_set_mask, G_MASK, 0, NULL, "a mask file: white is repainted, black kept" },
	{ "clear-mask", c_clear_mask, G_MASK, 0, NULL, "no mask: the whole init picture is repainted" },
	{ "mask-erase-all", c_mask_clear, G_MASK, 0, NULL, "the painted mask empty: nothing repainted" },
	{ "mask-fill", c_mask_fill, G_MASK, 0, NULL, "the painted mask full: everything repainted" },
	{ "mask-negate", c_mask_negate, G_MASK, 0, NULL, "swap the painted and the unpainted part" },
	{ "brush-larger", c_brush_up, G_MASK, 0, "] or C-wheel up while painting the mask", "a larger brush" },
	{ "brush-smaller", c_brush_down, G_MASK, 0, "[ or C-wheel down while painting the mask", "a smaller brush" },
	{ "new-seed", c_new_seed, G_ROWS, 0, "r on the seed row", "draw a new seed" },
	{ "toggle-random-seed", c_random_seed, G_ROWS, 0, "x on the seed row", "a random seed for every painting, or back to 42" },
	{ "next-row", c_next_row, G_ROWS, 0, "RET (outside text)", "the next row" },
	{ "previous-row", c_prev_row, G_ROWS, 0, NULL, "the previous row" },
	{ "go-to-prompt", c_go_prompt, G_ROWS, 0, NULL, "the prompt row" },
	{ "scroll-rows-down", c_scroll_down, G_ROWS, 0, "the wheel over the rows, or their scroll bar", "the rows a page down (the wheel only scrolls; it changes no value)" },
	{ "scroll-rows-up", c_scroll_up, G_ROWS, 0, NULL, "the rows a page up" },
	{ "increase-more", c_inc_more, G_ROWS, 0, NULL, "a value ten steps up (the size four)" },
	{ "decrease-more", c_dec_more, G_ROWS, 0, NULL, "a value ten steps down" },
	{ "forward-char", c_fwd_char, G_EDIT, CF_MINI, NULL, "a character on; on a value row: the next value" },
	{ "backward-char", c_back_char, G_EDIT, CF_MINI, NULL, "a character back; on a value row: the previous value" },
	{ "forward-word", c_fwd_word, G_EDIT, CF_MINI, NULL, "a word on; on a value row: ten steps up" },
	{ "backward-word", c_back_word, G_EDIT, CF_MINI, NULL, "a word back; on a value row: ten steps down" },
	{ "next-line", c_next_line, G_EDIT, 0, NULL, "a line down; past the last line: the next row" },
	{ "previous-line", c_prev_line, G_EDIT, 0, NULL, "a line up; past the first: the previous row" },
	{ "beginning-of-line", c_bol, G_EDIT, CF_MINI, NULL, "the start of the line" },
	{ "end-of-line", c_eol, G_EDIT, CF_MINI, NULL, "the end of the line" },
	{ "beginning-of-text", c_text_begin, G_EDIT, CF_MINI, NULL, "the start of the text; outside text: the first row" },
	{ "end-of-text", c_text_end, G_EDIT, CF_MINI, NULL, "the end of the text; outside text: the last row" },
	{ "delete-char", c_del_char, G_EDIT, CF_MINI, NULL, "delete the next character; on a value row: its default; on a picture row: remove it" },
	{ "delete-backward-char", c_del_back, G_EDIT, CF_MINI, NULL, "delete the previous character" },
	{ "kill-word", c_kill_word, G_EDIT, CF_MINI, NULL, "kill to the end of the word" },
	{ "backward-kill-word", c_bkill_word, G_EDIT, CF_MINI, NULL, "kill to the start of the word" },
	{ "kill-line", c_kill_line, G_EDIT, CF_MINI, NULL, "kill to the end of the line (the clipboard gets it)" },
	{ "kill-region", c_kill_region, G_EDIT, CF_MINI, NULL, "kill between the mark and the caret" },
	{ "copy-region", c_copy_region, G_EDIT, CF_MINI, NULL, "copy between the mark and the caret" },
	{ "yank", c_yank, G_EDIT, CF_MINI, "middle click: the selection", "paste the clipboard" },
	{ "set-mark", c_set_mark, G_EDIT, CF_MINI, NULL, "set the mark: the region runs from it to the caret" },
	{ "mark-whole-row", c_mark_all, G_EDIT, CF_MINI, NULL, "the whole text as the region" },
	{ "isearch-forward", c_isearch_fwd, G_EDIT, 0, NULL, "search the focused text row as you type; C-s again: the next match" },
	{ "isearch-backward", c_isearch_back, G_EDIT, 0, NULL, "search the focused text row backwards; C-r again: the previous match" },
	{ "undo", c_undo, G_EDIT, 0, NULL, "undo a change of a text row (painting the mask: a stroke)" },
	{ "redo", c_redo, G_EDIT, 0, NULL, "redo what undo took back" },
	{ "newline", c_newline, G_EDIT, 0, NULL, "a new line in the prompt" },
	{ "transpose-chars", c_transpose, G_EDIT, CF_MINI, NULL, "swap the characters around the caret" },
	{ "upcase-word", c_upcase, G_EDIT, CF_MINI, NULL, "the word to capitals" },
	{ "downcase-word", c_downcase, G_EDIT, CF_MINI, NULL, "the word to small letters" },
	{ "capitalize-word", c_capitalize, G_EDIT, CF_MINI, NULL, "the word capitalized" },
	{ "clear-row", c_clear_row, G_EDIT, CF_MINI, NULL, "empty the text (a value row: its default)" },
	{ "execute-command", c_mx, G_HELP, 0, NULL, "run any command by its name; set-<row> sets a row" },
	{ "toggle-help", c_help, G_HELP, CF_MINI, NULL, "this help pane" },
	{ "describe-key", c_describe_key, G_HELP, CF_MINI, NULL, "what a key does" },
	{ "describe-command", c_describe_cmd, G_HELP, 0, NULL, "what a command does and its keys" },
	{ "reference-guide", c_ref_guide, G_HELP, CF_MINI, NULL, "how reference pictures are named in the prompt" },
	{ "help-scroll-down", c_help_scroll, G_HELP, CF_MINI, "C-M-V: up; the wheel over the pane", "the help pane a page down" },
	{ "text-scale-increase", c_scale_up, G_HELP, CF_MINI, NULL, "larger letters (and everything else)" },
	{ "text-scale-decrease", c_scale_down, G_HELP, CF_MINI, NULL, "smaller letters" },
	{ "text-scale-reset", c_scale_reset, G_HELP, CF_MINI, NULL, "the letters at Xft.dpi" },
	{ "quit", c_quit, G_HELP, 0, NULL, "quit pinsel (a painting is cancelled)" },
};
#define NCMDS ((int)(sizeof cmds / sizeof *cmds))

typedef struct { const char *keys, *cmd; int arg; } Bind;

static const Bind binds[] = {
	{ "C-c C-c", "paint", 0 }, { "C-RET", "paint", 0 }, { "C-c C-k", "cancel-painting", 0 },
	{ "ESC", "escape", 0 }, { "C-g", "keyboard-quit", 0 },
	{ "<f5>", "refresh-server", 0 }, { "C-c g", "refresh-server", 0 }, { "C-c c", "connect", 0 },
	{ "C-x C-s", "save-picture", 0 }, { "C-x C-w", "save-picture-as", 0 }, { "C-x C-c", "quit", 0 },
	{ "M-p", "previous-picture", 0 }, { "M-n", "next-picture", 0 }, { "C-c s", "reuse-settings", 0 },
	{ "C-l", "zoom-fit", 0 },
	{ "C-c r", "add-reference", 0 }, { "C-x C-f", "find-picture", 0 }, { "C-c R", "shown-as-reference", 0 },
	{ "C-c 1", "insert-image-reference", 1 }, { "C-c 2", "insert-image-reference", 2 },
	{ "C-c 3", "insert-image-reference", 3 }, { "C-c 4", "insert-image-reference", 4 },
	{ "C-c 5", "insert-image-reference", 5 }, { "C-c 6", "insert-image-reference", 6 },
	{ "C-c 7", "insert-image-reference", 7 }, { "C-c 8", "insert-image-reference", 8 },
	{ "C-c 9", "insert-image-reference", 9 }, { "C-c '", "insert-image-reference", 0 },
	{ "M-<up>", "reference-earlier", 0 }, { "M-<down>", "reference-later", 0 },
	{ "C-c i", "set-init-picture", 0 }, { "C-c I", "shown-as-init", 0 },
	{ "C-c M", "paint-mask", 0 }, { "C-c m", "load-mask", 0 },
	{ "C-c n", "new-seed", 0 }, { "C-c x", "toggle-random-seed", 0 },
	{ "TAB", "next-row", 0 }, { "<backtab>", "previous-row", 0 }, { "C-c p", "go-to-prompt", 0 },
	{ "C-v", "scroll-rows-down", 0 }, { "M-v", "scroll-rows-up", 0 }, { "<next>", "scroll-rows-down", 0 },
	{ "<prior>", "scroll-rows-up", 0 },
	{ "S-<right>", "increase-more", 0 }, { "S-<left>", "decrease-more", 0 },
	{ "C-f", "forward-char", 0 }, { "<right>", "forward-char", 0 }, { "C-b", "backward-char", 0 },
	{ "<left>", "backward-char", 0 }, { "M-f", "forward-word", 0 }, { "C-<right>", "forward-word", 0 },
	{ "M-b", "backward-word", 0 }, { "C-<left>", "backward-word", 0 },
	{ "C-n", "next-line", 0 }, { "<down>", "next-line", 0 }, { "C-p", "previous-line", 0 }, { "<up>", "previous-line", 0 },
	{ "C-a", "beginning-of-line", 0 }, { "<home>", "beginning-of-line", 0 }, { "C-e", "end-of-line", 0 },
	{ "<end>", "end-of-line", 0 }, { "M-<", "beginning-of-text", 0 }, { "M->", "end-of-text", 0 },
	{ "C-d", "delete-char", 0 }, { "<delete>", "delete-char", 0 }, { "DEL", "delete-backward-char", 0 },
	{ "M-d", "kill-word", 0 }, { "M-DEL", "backward-kill-word", 0 }, { "C-DEL", "backward-kill-word", 0 },
	{ "C-k", "kill-line", 0 }, { "C-w", "kill-region", 0 }, { "M-w", "copy-region", 0 }, { "C-y", "yank", 0 },
	{ "C-s", "isearch-forward", 0 }, { "C-r", "isearch-backward", 0 },
	{ "C-SPC", "set-mark", 0 }, { "C-@", "set-mark", 0 }, { "C-x h", "mark-whole-row", 0 },
	{ "C-/", "undo", 0 }, { "C-_", "undo", 0 }, { "C-x u", "undo", 0 }, { "C-?", "redo", 0 }, { "C-M-_", "redo", 0 },
	{ "C-j", "newline", 0 }, { "S-RET", "newline", 0 }, { "C-t", "transpose-chars", 0 },
	{ "M-u", "upcase-word", 0 }, { "M-l", "downcase-word", 0 }, { "M-c", "capitalize-word", 0 },
	{ "M-x", "execute-command", 0 },
	{ "<f1>", "toggle-help", 0 }, { "C-h ?", "toggle-help", 0 }, { "C-h b", "toggle-help", 0 },
	{ "C-h k", "describe-key", 0 }, { "C-h f", "describe-command", 0 }, { "C-h r", "reference-guide", 0 },
	{ "C-M-v", "help-scroll-down", 1 }, { "C-M-V", "help-scroll-down", -1 },
	{ "C-x C-=", "text-scale-increase", 0 }, { "C-x C-+", "text-scale-increase", 0 },
	{ "C-x C--", "text-scale-decrease", 0 }, { "C-x C-0", "text-scale-reset", 0 },
};
#define NBINDS ((int)(sizeof binds / sizeof *binds))

static const Cmd *
cmd_find(const char *name)
{
	for(int i = 0; i < NCMDS; i++)
		if(!strcmp(cmds[i].name, name)) return &cmds[i];
	return NULL;
}

/* the keys of a command, as the help shows them: "C-c C-c, C-RET" */
static void
cmd_keys(const Cmd *c, char *out, size_t n)
{
	size_t at = 0;
	out[0] = 0;
	for(int i = 0; i < NBINDS && at < n; i++)
		if(!strcmp(binds[i].cmd, c->name) && !(binds[i].arg > 0 && strcmp(c->name, "help-scroll-down")) &&
		   !(binds[i].arg < 0))
			at += (size_t)snprintf(out + at, n - at, "%s%s", at ? " · " : "", binds[i].keys);
	if(c->extra && at < n) snprintf(out + at, n - at, "%s%s", at ? " · " : "", c->extra);
}

/* the commands of the rows: set-steps, toggle-hires-fix ... */
static void
field_cmd_name(int k, char *out, size_t n)
{
	snprintf(out, n, "%s-%s", F[k].kind == F_BOOL ? "toggle" : "set", field_cmd[k]);
}

static void
field_command(int k)
{
	Field *f = &F[k];
	char label[64], init[256];
	if(f->hidden) {
		set_message(&c_warn, "the model has no %s", f->label);
		return;
	}
	set_focus(k);
	scroll_to_focus();
	switch(f->kind) {
	case F_BOOL:
		f->v = !f->v;
		set_message(&c_ok, "%s: %s", f->label, f->v ? "on" : "off");
		return;
	case F_TEXT:
		f->caret = f->text.n;
		set_message(&c_dim, "%s: type it here", f->label);
		return;
	case F_REFS: open_path(K_REFS); return;
	case F_IMAGE: open_path(k); return;
	case F_LINE: snprintf(init, sizeof init, "%s", buf_str(&f->text)); break;
	case F_CHOICE: init[0] = 0; break;
	case F_FLOAT: if(isnan(f->v)) { init[0] = 0; break; } /* fall through */
	default: value_text(k, init, sizeof init);
	}
	snprintf(label, sizeof label, "%s", f->label);
	prompt_open(P_VALUE, label, k, init);
}

static void
run_cmd(const Cmd *c, int arg)
{
	if(prompt.open && !(c->flags & CF_MINI)) {
		set_message(&c_dim, "%s is not for the minibuffer - C-g leaves it", c->name);
		return;
	}
	c->fn(arg);
}

/* by name, from M-x: a command or a row's set-<name> */
static int
run_named(const char *name)
{
	const Cmd *c = cmd_find(name);
	char fn[64];
	if(c) {
		run_cmd(c, 0);
		return 1;
	}
	for(int k = 0; k < NFIELDS; k++) {
		if(!field_cmd[k]) continue;
		field_cmd_name(k, fn, sizeof fn);
		if(!strcmp(fn, name)) {
			field_command(k);
			return 1;
		}
	}
	return 0;
}

static const Bind *
bind_find(const char *seq)
{
	for(int i = 0; i < NBINDS; i++)
		if(!strcmp(binds[i].keys, seq)) return &binds[i];
	return NULL;
}

static int
bind_prefix(const char *seq)
{
	const size_t n = strlen(seq);
	for(int i = 0; i < NBINDS; i++)
		if(!strncmp(binds[i].keys, seq, n) && binds[i].keys[n] == ' ') return 1;
	return 0;
}

/* ----------------------------------------------------------------- the minibuffer */

static int
cand_cmp(const void *a, const void *b)
{
	const Cand *x = a, *y = b;
	if(x->id != y->id) return y->id - x->id;  /* folders first */
	return strcmp(x->name, y->name);
}

/* every word of q in s, any case: 2 if s starts with q, 1 if it only has the words, else 0 */
static int
cand_match(const char *s, const char *q)
{
	char *w = g_strdup(q), *save = NULL;
	int ok = 1;
	for(char *t = strtok_r(w, " ", &save); t && ok; t = strtok_r(NULL, " ", &save))
		if(!strcasestr(s, t)) ok = 0;
	g_free(w);
	if(!ok) return 0;
	return !g_ascii_strncasecmp(s, q, strlen(q)) ? 2 : 1;
}

static void
cand_add(const char *name, const char *note, int id)
{
	if(ncand == MAX_CAND) return;
	snprintf(cand[ncand].name, sizeof cand[ncand].name, "%s", name);
	snprintf(cand[ncand].note, sizeof cand[ncand].note, "%s", note);
	cand[ncand].keys[0] = 0;
	cand[ncand].id = id;
	ncand++;
}

static void
path_cands(void)
{
	char *full = expand_tilde(buf_str(&prompt.text)), *slash = strrchr(full, '/');
	char *dir = slash ? g_strndup(full, (size_t)(slash - full + 1)) : g_strdup("./");
	const char *base = slash ? slash + 1 : full;
	DIR *d = opendir(*dir ? dir : "/");
	struct dirent *e;
	if(d) {
		while((e = readdir(d)) && ncand < MAX_CAND) {
			char path[PATH_MAX * 2], nm[PATH_MAX];
			struct stat st;
			int isdir;
			if(!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
			if(e->d_name[0] == '.' && base[0] != '.') continue;
			if(strncmp(e->d_name, base, strlen(base))) continue;
			snprintf(path, sizeof path, "%s%s", dir, e->d_name);
			isdir = !stat(path, &st) && S_ISDIR(st.st_mode);
			snprintf(nm, sizeof nm, "%s%s", e->d_name, isdir ? "/" : "");
			cand_add(nm, "", isdir);
		}
		closedir(d);
	}
	qsort(cand, (size_t)ncand, sizeof *cand, cand_cmp);
	g_free(dir);
	g_free(full);
}

/* C-s / C-r: incremental search in the focused text row. The match is shown as the region; the
 * minibuffer holds what is searched for. */
static size_t is_origin, is_at;
static int is_dir = 1, is_fail;

static void
isearch_run(int step)
{
	Field *f = &F[prompt.target];
	const char *t = buf_str(&f->text), *q = buf_str(&prompt.text);
	const size_t n = strlen(q), len = f->text.n;
	long hit = -1;
	if(!n) {
		f->caret = is_origin, f->mark_on = 0, is_at = is_origin, is_fail = 0;
		return;
	}
	for(int wrap = 0; wrap < 2 && hit < 0; wrap++) {
		long i, from = (long)is_at + (step ? is_dir : 0);
		if(wrap) {
			if(!step) break;
			from = is_dir > 0 ? 0 : (long)len - (long)n;
		}
		if(is_dir > 0) {
			for(i = from < 0 ? 0 : from; i + (long)n <= (long)len; i++)
				if(!g_ascii_strncasecmp(t + i, q, n)) { hit = i; break; }
		} else {
			if(from > (long)len - (long)n) from = (long)len - (long)n;
			for(i = from; i >= 0; i--)
				if(!g_ascii_strncasecmp(t + i, q, n)) { hit = i; break; }
		}
	}
	is_fail = hit < 0;
	if(is_fail) {
		set_message(&c_error, "failing isearch: %s", q);
		return;
	}
	is_at = (size_t)hit;
	f->mark = is_dir > 0 ? is_at : is_at + n;
	f->caret = is_dir > 0 ? is_at + n : is_at;
	f->mark_on = 1;
	message[0] = 0;
}

static void
isearch_begin(int dir)
{
	Field *f = &F[focus];
	if(f->kind != F_TEXT && f->kind != F_LINE) {
		set_message(&c_dim, "C-s and C-r search the text of a text row (the prompt, the negative...)");
		return;
	}
	is_dir = dir;
	is_origin = is_at = f->caret < f->text.n ? f->caret : f->text.n;
	is_fail = 0;
	f->editing = 0;
	prompt_open(P_SEARCH, dir > 0 ? "isearch" : "isearch backward", focus, "");
}
static void c_isearch_fwd(int a) { (void)a; isearch_begin(1); }
static void c_isearch_back(int a) { (void)a; isearch_begin(-1); }

static void
cands_update(void)
{
	const char *q = buf_str(&prompt.text);
	char keys[160], note[256], fn[64];
	ncand = 0;
	prompt.top = 0;
	prompt.moved = 0;
	switch(prompt.kind) {
	case P_PATH:
	case P_SAVE:
		path_cands();
		prompt.sel = -1;
		return;
	case P_SEARCH:
		isearch_run(0);
		prompt.sel = -1;
		return;
	case P_COMMAND:
	case P_DESCRIBE:
		for(int pass = 2; pass >= 1; pass--) {
			for(int i = 0; i < NCMDS; i++) {
				if(cand_match(cmds[i].name, q) != pass) continue;
				cmd_keys(&cmds[i], keys, sizeof keys);
				cand_add(cmds[i].name, cmds[i].doc, i);
				if(ncand && cand[ncand - 1].id == i && !strcmp(cand[ncand - 1].name, cmds[i].name))
					snprintf(cand[ncand - 1].keys, sizeof cand[ncand - 1].keys, "%s", keys);
			}
			for(int k = 0; k < NFIELDS; k++) {
				if(!field_cmd[k] || F[k].hidden) continue;
				field_cmd_name(k, fn, sizeof fn);
				if(cand_match(fn, q) != pass) continue;
				cand_add(fn, F[k].help ? F[k].help : "", 1000 + k);
			}
		}
		break;
	case P_VALUE: {
		const Field *f = &F[prompt.target];
		if(f->kind != F_CHOICE) break;
		for(int pass = 2; pass >= 1; pass--)
			for(int i = 0; i < f->nch; i++)
				if(!*q ? pass == 2 : cand_match(f->choices[i], q) == pass) cand_add(f->choices[i], i == f->ch ? "(now)" : "", i);
		if(!*q) {
			prompt.sel = f->ch < ncand ? f->ch : 0;
			return;
		}
	} break;
	case P_SERVER: {
		char *list[MAX_SERVERS + 2];
		int n = servers_read(list, MAX_SERVERS);
		int have_now = 0, have_def = 0;
		for(int i = 0; i < n; i++) have_now |= !strcmp(list[i], server), have_def |= !strcmp(list[i], DEFAULT_SERVER);
		if(!have_now) list[n++] = xstrdup(server);
		if(!have_def) list[n++] = xstrdup(DEFAULT_SERVER);
		for(int i = 0; i < n; i++) {
			if(!*q || strcasestr(list[i], q))
				cand_add(list[i], !strcmp(list[i], server) ? (state == S_OFFLINE ? "now - not answering" : "now") :
					!strcmp(list[i], DEFAULT_SERVER) ? "the default (qi-serve, WebUI)" : "used before", i);
			free(list[i]);
		}
	} break;
	case P_IMGREF:
		for(int i = 0; i < F[K_REFS].npics; i++) {
			char nm[32];
			snprintf(nm, sizeof nm, "<image%d>", i + 1);
			snprintf(note, sizeof note, "%s  %d × %d", F[K_REFS].pics[i].name, F[K_REFS].pics[i].w, F[K_REFS].pics[i].h);
			if(!*q || strcasestr(nm, q) || strcasestr(F[K_REFS].pics[i].name, q)) cand_add(nm, note, i + 1);
		}
		break;
	}
	prompt.sel = ncand ? 0 : -1;
}

static void
prompt_open(int kind, const char *label, int target, const char *initial)
{
	pending[0] = 0;
	prompt.open = 1;
	prompt.kind = kind;
	snprintf(prompt.labelbuf, sizeof prompt.labelbuf, "%s", label);
	prompt.label = prompt.labelbuf;
	prompt.target = target;
	buf_set(&prompt.text, initial);
	prompt.caret = prompt.text.n;
	prompt.mark_on = 0;
	cands_update();
}

/* TAB: a path to the longest common prefix, as a shell does; a name to the chosen candidate */
static void
prompt_complete(void)
{
	if(prompt.kind == P_PATH || prompt.kind == P_SAVE) {
		char *full = expand_tilde(buf_str(&prompt.text)), *slash = strrchr(full, '/');
		char common[PATH_MAX] = "", path[PATH_MAX * 2];
		if(!ncand) {
			g_free(full);
			return;
		}
		if(prompt.sel >= 0) snprintf(common, sizeof common, "%s", cand[prompt.sel].name);
		else {
			snprintf(common, sizeof common, "%s", cand[0].name);
			for(int i = 1; i < ncand; i++) {
				size_t j = 0;
				while(common[j] && common[j] == cand[i].name[j]) j++;
				common[j] = 0;
			}
		}
		if(slash) slash[1] = 0;
		snprintf(path, sizeof path, "%s%s", slash ? full : "", common);
		{
			char *t = tilde(path);
			buf_set(&prompt.text, t);
			g_free(t);
		}
		prompt.caret = prompt.text.n;
		if(ncand > 1 && prompt.sel < 0) set_message(&c_dim, "%d names start so - C-n / C-p choose", ncand);
		g_free(full);
		cands_update();
		return;
	}
	if(prompt.sel >= 0 && prompt.sel < ncand) {
		buf_set(&prompt.text, cand[prompt.sel].name);
		prompt.caret = prompt.text.n;
		cands_update();
	}
}

static void
value_accept(int k, const char *t)
{
	Field *f = &F[k];
	char v[128];
	switch(f->kind) {
	case F_CHOICE: {
		int ch = -1;
		for(int i = 0; i < f->nch; i++)
			if(!g_ascii_strcasecmp(f->choices[i], t)) ch = i;
		if(ch < 0 && prompt.sel >= 0 && prompt.sel < ncand) ch = cand[prompt.sel].id;
		if(ch < 0) {
			set_message(&c_error, "%s has no %s", f->label, t);
			return;
		}
		f->ch = ch;
		if(k == K_ASPECT || k == K_PIXELS) size_from_shape();
	} break;
	case F_LINE: buf_set(&f->text, t), f->caret = f->text.n; break;
	default:
		if(!*t && f->nan_ok) f->v = NAN;
		else if(f->kind == F_SEED && !g_ascii_strcasecmp(t, "random")) f->seed = -1;
		else {
			buf_set(&f->text, t);
			f->editing = 1;
			commit_number(k);
		}
	}
	value_text(k, v, sizeof v);
	set_message(&c_ok, "%s: %s", f->label, f->kind == F_LINE ? buf_str(&f->text) : v);
}

static int
name_known(const char *name)
{
	char fn[64];
	if(cmd_find(name)) return 1;
	for(int k = 0; k < NFIELDS; k++) {
		if(!field_cmd[k]) continue;
		field_cmd_name(k, fn, sizeof fn);
		if(!strcmp(fn, name)) return 1;
	}
	return 0;
}

static void
prompt_accept(void)
{
	char *t = xstrdup(buf_str(&prompt.text));
	const int kind = prompt.kind, target = prompt.target, sel = prompt.sel;
	if((kind == P_PATH || kind == P_SAVE) && sel >= 0 && sel < ncand && cand[sel].id) {
		/* a folder chosen: into it */
		prompt_complete();
		free(t);
		return;
	}
	if((kind == P_PATH || kind == P_SAVE) && sel >= 0 && sel < ncand) {
		prompt_complete();
		free(t);
		t = xstrdup(buf_str(&prompt.text));
	}
	prompt.open = 0;
	switch(kind) {
	case P_SEARCH:
		F[target].mark_on = 0;
		if(*t && !is_fail) set_message(&c_dim, "found %s - the mark is where the search began", t);
		F[target].mark = is_origin;
		break;
	case P_PATH:
	case P_SAVE: {
		char *path = expand_tilde(t);
		if(*path) {
			if(kind == P_PATH) add_picture(target, path);
			else save_picture(path);
		}
		g_free(path);
	} break;
	case P_COMMAND:
	case P_DESCRIBE: {
		const char *name = t;
		if(!name_known(name) && sel >= 0 && sel < ncand) name = cand[sel].name;
		if(kind == P_COMMAND) {
			if(!run_named(name)) set_message(&c_error, "no command %s - TAB completes", name);
		} else {
			const Cmd *c = cmd_find(name);
			char keys[160];
			if(c) {
				cmd_keys(c, keys, sizeof keys);
				set_message(&c_accent, "%s (%s): %s", c->name, *keys ? keys : "M-x only", c->doc);
			} else {
				int found = 0;
				for(int k = 0; k < NFIELDS && !found; k++) {
					char fn[64];
					if(!field_cmd[k]) continue;
					field_cmd_name(k, fn, sizeof fn);
					if(!strcmp(fn, name)) {
						set_message(&c_accent, "%s: %s", fn, field_doc[k] ? field_doc[k] : F[k].help);
						found = 1;
					}
				}
				if(!found) set_message(&c_error, "no command %s", name);
			}
		}
	} break;
	case P_VALUE:
		value_accept(target, t);
		break;
	case P_SERVER:
		if((prompt.moved || !*t) && sel >= 0 && sel < ncand) connect_to(cand[sel].name);
		else connect_to(t);
		break;
	case P_IMGREF: {
		int n = sel >= 0 && sel < ncand ? cand[sel].id : 0;
		if(!n && sscanf(t, "%*[^0-9]%d", &n) != 1 && sscanf(t, "%d", &n) != 1) n = 0;
		if(n > 0) insert_image_name(focus == K_NEG ? K_NEG : K_PROMPT,
			focus == K_NEG || focus == K_PROMPT ? F[focus].caret : F[K_PROMPT].text.n, n);
	} break;
	}
	free(t);
}

/* the minibuffer's own keys; 1 if taken */
static int
mini_key(const char *kn)
{
	if(!strcmp(kn, "C-g") || !strcmp(kn, "ESC")) {
		if(prompt.kind == P_SEARCH) {
			F[prompt.target].caret = is_origin;
			F[prompt.target].mark_on = 0;
		}
		prompt.open = 0;
		set_message(&c_dim, "quit");
		return 1;
	}
	if(prompt.kind == P_SEARCH && (!strcmp(kn, "C-s") || !strcmp(kn, "C-r"))) {
		is_dir = kn[2] == 's' ? 1 : -1;
		snprintf(prompt.labelbuf, sizeof prompt.labelbuf, "%s", is_dir > 0 ? "isearch" : "isearch backward");
		isearch_run(1);
		return 1;
	}
	if(!strcmp(kn, "RET")) { prompt_accept(); return 1; }
	if(!strcmp(kn, "TAB")) { prompt_complete(); return 1; }
	if(!strcmp(kn, "C-n") || !strcmp(kn, "<down>") || !strcmp(kn, "C-p") || !strcmp(kn, "<up>") ||
	   !strcmp(kn, "<next>") || !strcmp(kn, "<prior>")) {
		int d = kn[2] == 'n' || !strcmp(kn, "<down>") ? 1 : kn[2] == 'p' || !strcmp(kn, "<up>") ? -1 :
			!strcmp(kn, "<next>") ? 8 : -8;
		if(!ncand) return 1;
		prompt.sel = prompt.sel < 0 ? (d > 0 ? 0 : ncand - 1) : prompt.sel + d;
		if(prompt.sel < 0) prompt.sel = 0;
		if(prompt.sel >= ncand) prompt.sel = ncand - 1;
		prompt.moved = 1;
		return 1;
	}
	return 0;
}

/* --------------------------------------------------------------- keyboard */

/* a painting in progress is interrupted on the way out; the window is gone at once and the
 * server gets at most 2 s */
static void
quit(void)
{
	pthread_t t;
	if(job.running && !pthread_create(&t, NULL, interrupt_thread, NULL)) {
		struct timespec ts;
		if(dpy) {
			XUnmapWindow(dpy, win);
			XFlush(dpy);
		}
		clock_gettime(CLOCK_REALTIME, &ts);
		ts.tv_sec += 2;
		pthread_timedjoin_np(t, NULL, &ts);
	}
	exit(0);
}

/* a key in emacs's notation: C-x, M-<, S-<left>, C-M-v; 0 for a modifier alone */
static int
key_name(KeySym ks, unsigned state, char *out, size_t n)
{
	char base[32];
	int named = 1;
	switch(ks) {
	case XK_Return: case XK_KP_Enter: strcpy(base, "RET"); break;
	case XK_Tab: strcpy(base, "TAB"); break;
	case XK_ISO_Left_Tab: strcpy(base, "<backtab>"); state &= ~ShiftMask; break;
	case XK_BackSpace: strcpy(base, "DEL"); break;
	case XK_Delete: case XK_KP_Delete: strcpy(base, "<delete>"); break;
	case XK_Escape: strcpy(base, "ESC"); break;
	case XK_space: case XK_KP_Space: strcpy(base, "SPC"); break;
	case XK_Left: case XK_KP_Left: strcpy(base, "<left>"); break;
	case XK_Right: case XK_KP_Right: strcpy(base, "<right>"); break;
	case XK_Up: case XK_KP_Up: strcpy(base, "<up>"); break;
	case XK_Down: case XK_KP_Down: strcpy(base, "<down>"); break;
	case XK_Home: case XK_KP_Home: strcpy(base, "<home>"); break;
	case XK_End: case XK_KP_End: strcpy(base, "<end>"); break;
	case XK_Prior: case XK_KP_Prior: strcpy(base, "<prior>"); break;
	case XK_Next: case XK_KP_Next: strcpy(base, "<next>"); break;
	case XK_KP_Add: strcpy(base, "+"), named = 0; break;
	case XK_KP_Subtract: strcpy(base, "-"), named = 0; break;
	default:
		if(ks >= XK_F1 && ks <= XK_F35) snprintf(base, sizeof base, "<f%d>", (int)(ks - XK_F1 + 1));
		else if((ks >= 0x21 && ks <= 0x7e) || (ks >= 0xa0 && ks <= 0xff) || (ks >= 0x1000100 && ks <= 0x110ffff)) {
			gunichar u = ks >= 0x1000000 ? (gunichar)(ks - 0x1000000) : (gunichar)ks;
			if((state & LockMask) && !(state & ShiftMask)) u = g_unichar_tolower(u);
			base[g_unichar_to_utf8(u, base)] = 0;
			named = 0;
		} else if(IsModifierKey(ks) || ks == XK_ISO_Level3_Shift || ks == XK_Mode_switch || !ks)
			return 0;
		else {
			const char *s = XKeysymToString(ks);
			snprintf(base, sizeof base, "<%s>", s ? s : "?");
		}
	}
	/* Meta is Alt or Super: emacs here runs with x-super-keysym set to meta */
	snprintf(out, n, "%s%s%s%s", state & ControlMask ? "C-" : "", state & (Mod1Mask | Mod4Mask) ? "M-" : "",
		named && (state & ShiftMask) ? "S-" : "", base);
	return 1;
}

/* keys no command has: typing, and the one-letter keys of some rows */
static void
plain_key(KeySym ks, const char *s, int n, unsigned state)
{
	Field *f = &F[focus];
	Ed e;
	if(ed_get(&e)) {
		if(ks == XK_Return || ks == XK_KP_Enter) {
			commit_number(focus);
			move_focus(1);
			return;
		}
		if(n && (unsigned char)s[0] >= 0x20 && s[0] != 0x7f) ed_insert(&e, s, (size_t)n, s[0] == ' ' ? 0 : 1);
		return;
	}
	if(mask_mode && (ks == XK_bracketleft || ks == XK_bracketright)) { mask_brush(ks == XK_bracketright ? 1.25 : 0.8); return; }
	if(ks == XK_bracketleft && !f->editing) { c_prev_pic(0); return; }
	if(ks == XK_bracketright && !f->editing) { c_next_pic(0); return; }
	if(!is_number(focus)) {
		if(ks == XK_plus || ks == XK_equal || ks == XK_KP_Add) { c_zoom(1); return; }
		if(ks == XK_minus || ks == XK_KP_Subtract) { c_zoom(-1); return; }
		if(ks == XK_0) { c_zoom(0); return; }
		if(ks == XK_1) { c_zoom(2); return; }
	}
	if(ks == XK_Return || ks == XK_KP_Enter) {
		commit_number(focus);
		if(f->kind == F_BOOL) f->v = !f->v;
		else if(f->kind == F_REFS || f->kind == F_IMAGE) {
			if(!f->npics) open_path(focus);
			else if(focus == K_REFS) c_insert_ref(f->cur + 1);
			else if(focus == K_INIT) c_mask_mode(0);
			else move_focus(1);
		} else
			move_focus(1);
		return;
	}
	if(ks == XK_space && (f->kind == F_BOOL || f->kind == F_CHOICE)) { adjust(focus, 1, 0); return; }
	if(f->kind == F_SEED && !f->editing && (ks == XK_r || ks == XK_x)) {
		if(ks == XK_r) c_new_seed(0);
		else c_random_seed(0);
		return;
	}
	if(is_number(focus)) {
		if((n == 1 && (isdigit((unsigned char)s[0]) || (s[0] && strchr(".-x ", s[0])))) ||
		   (f->kind == F_SIZE && !strcmp(s, "×"))) {
			if(!f->editing) {
				f->editing = 1;
				buf_set(&f->text, "");
			}
			buf_add(&f->text, s, (size_t)n);
		}
		return;
	}
	(void)state;
}

/* a key with its text (n bytes of valid UTF-8 in s, NUL ended) */
static void
key_input(const XKeyEvent *e, const char *s, int n, KeySym ks)
{
	char kn[48], seq[160];
	const Bind *b;
	const unsigned ver = edit_ver;
	keyno++;
	if(!key_name(ks, e->state, kn, sizeof kn)) {
		/* text without a key (an input method's): typed */
		Ed ed;
		if(n && ed_get(&ed)) ed_insert(&ed, s, (size_t)n, 1);
		goto out;
	}
	if(*pending && (!strcmp(kn, "C-g") || !strcmp(kn, "ESC"))) {
		set_message(&c_dim, "%s - quit", pending);
		pending[0] = 0;
		describing = 0;
		goto out;
	}
	if(prompt.open && !*pending && !describing && mini_key(kn)) goto out;
	snprintf(seq, sizeof seq, "%s%s%s", pending, *pending ? " " : "", kn);
	if((b = bind_find(seq))) {
		const Cmd *c = cmd_find(b->cmd);
		pending[0] = 0;
		if(describing && c) {
			describing = 0;
			set_message(&c_accent, "%s runs %s: %s", seq, c->name, c->doc);
			goto out;
		}
		if(c) run_cmd(c, b->arg);
		goto out;
	}
	if(bind_prefix(seq)) {
		snprintf(pending, sizeof pending, "%.60s", seq);
		goto out;
	}
	if(*pending || describing) {
		if(describing && !*pending && !(e->state & (ControlMask | Mod1Mask | Mod4Mask)))
			set_message(&c_accent, "%s is not a command: in text it types itself; [ ] + - 0 1 r x act on some rows", seq);
		else
			set_message(&c_dim, "%s is undefined - F1 lists the keys", seq);
		pending[0] = 0;
		describing = 0;
		goto out;
	}
	if(e->state & (ControlMask | Mod1Mask | Mod4Mask)) {
		set_message(&c_dim, "%s is undefined - F1 lists the keys, M-x the commands", seq);
		goto out;
	}
	plain_key(ks, s, n, e->state);
out:
	if(prompt.open && edit_ver != ver) cands_update();
}

/* ---------------------------------------------------------- paste and drop */

/* the field under a point, or -1 */
static int
field_at(int x, int y)
{
	double top = bar_h + pad;
	if(x >= panel_w || y < bar_h || y > win_h - bar_h) return -1;
	for(int k = 0; k < NFIELDS; k++) {
		double fy = top + F[k].y - panel_scroll;
		if(visible(k) && y >= fy && y < fy + F[k].hgt) return k;
	}
	return -1;
}

/* the byte of a text row's text under a point */
static size_t
text_index_at(int k, int x, int y)
{
	const char *t = buf_str(&F[k].text);
	double vx = pad + label_w, vw = panel_w - label_w - 3 * pad, fy = bar_h + pad + F[k].y - panel_scroll;
	int idx, tr;
	if(!*t) return 0;
	pango_layout_set_attributes(wrap, NULL);
	pango_layout_set_width(wrap, (int)(vw * PANGO_SCALE));
	pango_layout_set_text(wrap, t, -1);
	pango_layout_xy_to_index(wrap, (int)((x - vx) * PANGO_SCALE), (int)((y - fy - pad / 2) * PANGO_SCALE), &idx, &tr);
	while(tr-- > 0) idx = (int)utf8_next(t, F[k].text.n, (size_t)idx);
	return (size_t)idx > F[k].text.n ? F[k].text.n : (size_t)idx;
}

/* XDND, version 5: files dropped from xfiles (text/uri-list) */
static Window dnd_source;
static int dnd_x, dnd_y;

static void
dnd_message(XClientMessageEvent *e)
{
	XEvent r = { 0 };
	/* every XDND message names its source: the reply goes there, not to one remembered */
	if(e->message_type == a_xdnd_enter || e->message_type == a_xdnd_position || e->message_type == a_xdnd_drop)
		dnd_source = (Window)e->data.l[0];
	if(e->message_type == a_xdnd_position) {
		int rx = (int)(e->data.l[2] >> 16), ry = (int)(e->data.l[2] & 0xffff);
		Window child;
		XTranslateCoordinates(dpy, DefaultRootWindow(dpy), win, rx, ry, &dnd_x, &dnd_y, &child);
		r.xclient.type = ClientMessage;
		r.xclient.window = dnd_source;
		r.xclient.message_type = a_xdnd_status;
		r.xclient.format = 32;
		r.xclient.data.l[0] = (long)win;
		r.xclient.data.l[1] = 1;
		r.xclient.data.l[4] = (long)a_xdnd_action_copy;
		XSendEvent(dpy, dnd_source, False, NoEventMask, &r);
	} else if(e->message_type == a_xdnd_drop) {
		XConvertSelection(dpy, a_xdnd_selection, a_uri_list, a_xdnd_selection, win, (Time)e->data.l[2]);
	}
}

static void
dnd_finished(int ok)
{
	XEvent r = { 0 };
	r.xclient.type = ClientMessage;
	r.xclient.window = dnd_source;
	r.xclient.message_type = a_xdnd_finished;
	r.xclient.format = 32;
	r.xclient.data.l[0] = (long)win;
	r.xclient.data.l[1] = ok;
	r.xclient.data.l[2] = ok ? (long)a_xdnd_action_copy : 0;
	XSendEvent(dpy, dnd_source, False, NoEventMask, &r);
}

/* files on a picture row go to it; on a prompt they become references, named where they fell */
static void
dnd_drop(const char *uris)
{
	int k = field_at(dnd_x, dnd_y), into = -1;
	size_t pos = 0;
	char *list = xstrdup(uris), *save = NULL;
	if(k == K_PROMPT || k == K_NEG) into = k, pos = text_index_at(k, dnd_x, dnd_y);
	if(k < 0 || (F[k].kind != F_REFS && F[k].kind != F_IMAGE)) k = K_REFS;
	if(F[k].hidden) k = !F[K_INIT].hidden ? K_INIT : -1, into = -1;
	if(k < 0) {
		set_message(&c_warn, "this model takes no pictures");
		free(list);
		return;
	}
	for(char *u = strtok_r(list, "\r\n", &save); u; u = strtok_r(NULL, "\r\n", &save)) {
		char *path;
		if(*u == '#') continue;
		if(!strncmp(u, "file://", 7)) {
			path = g_filename_from_uri(u, NULL, NULL);
			if(!path) continue;
		} else
			path = g_strdup(u);
		if(!add_picture(k, path) && into >= 0) {
			const size_t before = F[into].text.n;
			insert_image_name(into, pos, F[K_REFS].npics);
			pos += F[into].text.n - before;
		}
		g_free(path);
		if(F[k].kind == F_IMAGE) break;
	}
	free(list);
	if(into < 0) {
		set_focus(k);
		scroll_to_focus();
	}
}

/* The text of a key. Xutf8LookupString writes nothing and returns the length it needs when an
 * input method commits more than the buffer holds: then it is asked again with room. */
static void
key(XKeyEvent *e)
{
	char buf[64], *s = buf;
	KeySym ks = 0;
	Status st = XLookupBoth;
	int n;
	if(xic) {
		n = Xutf8LookupString(xic, e, buf, (int)sizeof buf - 1, &ks, &st);
		if(st == XBufferOverflow && n > 0) {
			s = xmalloc((size_t)n + 1);
			n = Xutf8LookupString(xic, e, s, n, &ks, &st);
		}
		if(st != XLookupChars && st != XLookupBoth) n = 0;
		if(st != XLookupKeySym && st != XLookupBoth) ks = 0;
	} else
		n = XLookupString(e, buf, (int)sizeof buf - 1, &ks, NULL);
	if(n < 0) n = 0;
	s[n] = 0;
	if(n && !g_utf8_validate(s, n, NULL)) n = 0, s[0] = 0;  /* XLookupString: Latin-1 */
	key_input(e, s, n, ks);
	if(s != buf) free(s);
}

/* -------------------------------------------------------------- the help pane */

static void
hm(GString *g, const char *fmt, ...)
{
	va_list ap;
	char *t;
	va_start(ap, fmt);
	t = g_markup_vprintf_escaped(fmt, ap);
	va_end(ap);
	g_string_append(g, t);
	g_free(t);
}

/* c_accent, c_dim and c_fg, as pango markup wants them */
#define H_ACC  "<span foreground='#66ccff'>"
#define H_DIM  "<span foreground='#7a7a7a'>"
#define H_HEAD "<span foreground='#ffffff' weight='bold'>"
#define H_END  "</span>"

static void
help_refs(GString *g)
{
	const Field *r = &F[K_REFS];
	unsigned long long m;
	named_refs(buf_str(&F[K_PROMPT].text), &m);
	hm(g, "\n" H_HEAD "reference pictures" H_END "\n");
	hm(g, "The pictures on the references row are shown to the model before the prompt, labelled "
	      H_ACC "&lt;image1&gt;" H_END ", " H_ACC "&lt;image2&gt;" H_END "... in the order of the row. Name them so in the "
	      "prompt:\n");
	hm(g, "  " H_ACC "Put the cat from &lt;image1&gt; on the sofa in &lt;image2&gt;" H_END "\n");
	hm(g, "  " H_ACC "Turn &lt;image1&gt; into a watercolor Christmas card" H_END "\n");
	hm(g, "  " H_ACC "The woman in &lt;image1&gt; wearing the dress of &lt;image2&gt;" H_END "\n");
	hm(g, "To put a name in the prompt: " H_ACC "C-c 1" H_END " ... " H_ACC "C-c 9" H_END " at the caret, "
	      "drag a thumbnail from the references row onto the prompt, RET on the references row (the selected "
	      "one), or drop picture files from a file manager straight onto the prompt (they are added and named "
	      "where they fall). The prompt shows names in blue, and in red when no such picture is there; the line "
	      "under it says which pictures it names. " H_ACC "M-&lt;up&gt;" H_END " / " H_ACC "M-&lt;down&gt;" H_END " move the "
	      "selected reference and the names in the prompt follow; removing one renumbers the rest.\n");
	hm(g, "Without an init picture the size takes the last reference's shape. The model takes up to %d.\n",
		r->maxpics);
	if(r->hidden) hm(g, H_DIM "This server's model takes no reference pictures." H_END "\n");
	for(int i = 0; i < r->npics; i++)
		hm(g, "  " H_ACC "&lt;image%d&gt;" H_END "  %s  " H_DIM "%d × %d  %s" H_END "\n", i + 1, r->pics[i].name, r->pics[i].w,
			r->pics[i].h, m >> i & 1 ? "named in the prompt" : "not named yet");
}

static void
help_text(GString *g, size_t *refs_at)
{
	const Field *f = &F[focus];
	char keys[200], fn[64];
	hm(g, H_HEAD "help" H_END H_DIM "   F1 closes   C-h k a key   C-h f a command   M-x any command" H_END "\n");
	hm(g, "\n" H_HEAD "this row: %s" H_END "\n%s\n", f->label, field_doc[focus] ? field_doc[focus] : f->help ? f->help : "");
	if(field_cmd[focus]) {
		field_cmd_name(focus, fn, sizeof fn);
		hm(g, H_DIM "M-x %s sets it from the minibuffer." H_END "\n", fn);
	}
	*refs_at = g->len;
	help_refs(g);
	hm(g, "\n" H_HEAD "the mask" H_END "\n");
	hm(g, "With an init picture, a mask says what is repainted. " H_ACC "C-c M" H_END " paints it on the init "
	      "picture: the left button paints (red: repainted), the right button or shift erases, " H_ACC "[ ]" H_END
	      " or ctrl+wheel size the brush, " H_ACC "C-/" H_END " undoes a stroke, the wheel zooms and the middle "
	      "button pans. " H_ACC "C-c M" H_END " or Esc ends it; the mask row then holds it. " H_ACC "C-c m" H_END
	      " loads a mask file instead (white repainted). Strength 1 repaints freely, lower keeps more.\n");
	for(int gi = 0; gi < NGROUPS; gi++) {
		hm(g, "\n" H_HEAD "%s" H_END "\n", group_name[gi]);
		for(int i = 0; i < NCMDS; i++) {
			if(cmds[i].group != gi) continue;
			cmd_keys(&cmds[i], keys, sizeof keys);
			hm(g, H_ACC "%s" H_END "  %s\n  " H_DIM "%s" H_END "\n", *keys ? keys : "M-x", cmds[i].name, cmds[i].doc);
		}
	}
	hm(g, "\n" H_HEAD "rows, by M-x" H_END "\n");
	for(int k = 0; k < NFIELDS; k++) {
		if(!field_cmd[k] || F[k].hidden) continue;
		field_cmd_name(k, fn, sizeof fn);
		hm(g, "%s  ", fn);
	}
	hm(g, "\n");
}

static void
draw_help(cairo_t *cr)
{
	const double w = help_w(), x = win_w - w, y0 = bar_h, h = win_h - 2 * bar_h;
	GString *g = g_string_new("");
	size_t refs_at;
	int tw, th;
	help_text(g, &refs_at);
	pango_layout_set_width(hlay, (int)((w - 3 * pad) * PANGO_SCALE));
	if(help_to_refs) {
		char *pre = g_strndup(g->str, refs_at);
		pango_layout_set_markup(hlay, pre, -1);
		pango_layout_get_pixel_size(hlay, &tw, &th);
		help_scroll = th;
		help_to_refs = 0;
		g_free(pre);
	}
	if(!pango_parse_markup(g->str, -1, 0, NULL, NULL, NULL, NULL)) {
		g_string_assign(g, "(the help text did not parse)");
	}
	pango_layout_set_markup(hlay, g->str, -1);
	pango_layout_get_pixel_size(hlay, &tw, &th);
	if(help_scroll > th - h / 2) help_scroll = fmax(0, th - h / 2);
	fill_rect(cr, x, y0, w, h, &c_bg);
	fill_rect(cr, x, y0, lw, h, &c_grid);
	cairo_save(cr);
	cairo_rectangle(cr, x, y0, w, h);
	cairo_clip(cr);
	set_color(cr, &c_text);
	cairo_move_to(cr, x + 2 * pad, y0 + pad - help_scroll);
	pango_cairo_show_layout(cr, hlay);
	cairo_restore(cr);
	g_string_free(g, TRUE);
}

/* above the status bar: the minibuffer's candidates, or what may follow a prefix key */
static void
draw_popup(cairo_t *cr)
{
	static Cand wk[64];
	const int which = !prompt.open && *pending && !describing;
	const Cand *list = cand;
	int n = ncand, rows, first = 0, sel = -1;
	double y, h, nw = 0;
	char b[64];
	if(which) {
		const size_t pl = strlen(pending);
		n = 0;
		for(int i = 0; i < NBINDS && n < 64; i++)
			if(!strncmp(binds[i].keys, pending, pl) && binds[i].keys[pl] == ' ') {
				const Cmd *c = cmd_find(binds[i].cmd);
				snprintf(wk[n].name, sizeof wk[n].name, "%s", binds[i].keys + pl + 1);
				snprintf(wk[n].note, sizeof wk[n].note, "%s  %s", binds[i].cmd, c ? c->doc : "");
				n++;
			}
		list = wk;
	} else if(!prompt.open)
		return;
	if(!n) return;
	rows = (int)fmin(n, fmin(12, fmax(3, (win_h - 3 * bar_h) / row_h / 2)));
	if(!which) {
		sel = prompt.sel;
		if(sel >= 0) {
			if(sel < prompt.top) prompt.top = sel;
			if(sel >= prompt.top + rows) prompt.top = sel - rows + 1;
		}
		if(prompt.top > n - rows) prompt.top = n - rows;
		if(prompt.top < 0) prompt.top = 0;
		first = prompt.top;
	}
	h = rows * row_h + pad;
	y = win_h - bar_h - h;
	for(int i = 0; i < n; i++) nw = fmax(nw, text_width(list[i].name));
	nw = fmin(nw, win_w * 0.45);
	fill_rect(cr, 0, y, win_w, h, &c_bg);
	fill_rect(cr, 0, y, win_w, lw, &c_grid);
	for(int i = 0; i < rows && first + i < n; i++) {
		const Cand *c = &list[first + i];
		const double ry = y + pad / 2 + i * row_h, right = win_w - char_w * 9 - 2 * pad;
		double kw = 0;
		if(first + i == sel) fill_rect(cr, 0, ry, win_w, row_h, &c_hdr_sel);
		/* after a prefix the names are keys: in the accent, as the help shows keys */
		draw_text(cr, c->name, 2 * pad, ry, nw, 0, which || first + i == sel || (!which && prompt.kind <= P_SAVE && c->id) ? &c_accent : &c_fg);
		/* a command's keys right aligned, as emacs's M-x shows them */
		if(c->keys[0]) kw = draw_text(cr, c->keys, right - fmin(char_w * 28, (right - 4 * pad - nw) / 2), ry,
			fmin(char_w * 28, (right - 4 * pad - nw) / 2), 1, &c_dim) + 2 * pad;
		draw_text(cr, c->note, 4 * pad + nw, ry, right - 4 * pad - nw - kw, 0, &c_dim);
	}
	snprintf(b, sizeof b, "%d/%d", sel >= 0 ? sel + 1 : 0, n);
	if(!which) draw_text(cr, b, win_w - char_w * 9 - pad, y + pad / 2, char_w * 9, 1, &c_dim);
}

/* a reference's thumbnail being dragged: its name under the pointer */
static void
draw_drag(cairo_t *cr)
{
	char b[32];
	if(drag_ref < 0 || abs(mx - drag_x) + abs(my - drag_y) <= (int)row_h / 2) return;
	snprintf(b, sizeof b, "<image%d>", drag_ref + 1);
	chip(cr, b, mx + pad, my - row_h / 2, row_h, &c_bg, &c_accent);
}

/* C-x C-= and C-x C--: everything is measured in the font's line, so a new font is a new size */
static void setup_font(void);

static void
apply_scale(void)
{
	if(!dpy && !surface) return;
	g_object_unref(layout);
	g_object_unref(wrap);
	g_object_unref(hlay);
	g_object_unref(pctx);
	g_object_unref(fontmap);
	dpi = dpi0 * ui_scale;
	setup_font();
	resize(win_w, win_h);
	layout_panel();
	scroll_to_focus();
	set_message(&c_dim, "letters at %.0f %%", ui_scale * 100);
}

/* ------------------------------------------------------------------- mouse */

static void
canvas_to_image(int x, int y, double *ix, double *iy)
{
	*ix = (x - round(ox)) / zoom;
	*iy = (y - round(oy)) / zoom;
}

static void
button(XButtonEvent *e)
{
	const int ctrl = e->state & ControlMask;
	if(e->button == Button1 && e->y < bar_h && e->x >= server_x0 && e->x < server_x1) {
		c_connect(0);
		return;
	}
	/* the help pane: the wheel scrolls it */
	if(help_open && e->x >= win_w - help_w() && e->y > bar_h && e->y < win_h - bar_h) {
		if(e->button == Button4) help_scroll = fmax(0, help_scroll - 3 * row_h);
		else if(e->button == Button5) help_scroll += 3 * row_h;
		return;
	}
	if(e->x < panel_w && e->y > bar_h && e->y < win_h - bar_h) {
		int k = field_at(e->x, e->y);
		/* the wheel only scrolls the rows: values change by keys and clicks */
		if(e->button == Button4 || e->button == Button5) {
			panel_scroll_to(panel_scroll + (e->button == Button4 ? -3 : 3) * row_h);
			return;
		}
		/* the scroll bar: a press puts the thumb under the pointer, dragging moves it */
		if(e->button == Button1 && panel_bar(NULL, NULL, NULL) && e->x >= panel_w - bar_grab()) {
			drag_bar = 1;
			bar_drag_to(e->y);
			return;
		}
		if(e->button == Button2) {
			if(k >= 0 && F[k].kind != F_SECTION) set_focus(k);
			if(is_text(focus)) F[focus].caret = text_index_at(focus, e->x, e->y);
			request_paste(XA_PRIMARY);
			return;
		}
		if(k >= 0 && F[k].kind != F_SECTION && e->button == Button1) {
			if(prompt.open) prompt.open = 0;
			set_focus(k);
			if(F[k].kind == F_BOOL) F[k].v = !F[k].v;
			else if(F[k].kind == F_CHOICE || F[k].kind == F_SIZE) {
				/* the arrows: left or right half of the value */
				double vx = pad + label_w;
				if(e->x > vx) adjust(k, e->x < vx + (panel_w - vx) / 2 ? -1 : 1, 0);
			} else if(F[k].kind == F_REFS) {
				double ty = e->y - (bar_h + pad + F[k].y - panel_scroll) - row_h;
				if(ty >= 0 && F[k].npics) {
					F[k].cur = (int)(ty / (thumb_h + pad));
					if(F[k].cur >= F[k].npics) F[k].cur = F[k].npics - 1;
					/* a thumbnail picked up: dropped on a prompt it names itself there */
					drag_ref = F[k].cur, drag_x = e->x, drag_y = e->y;
				}
			} else if(is_text(k)) {
				F[k].caret = text_index_at(k, e->x, e->y);
				F[k].mark_on = 0;
			}
		}
		return;
	}
	/* the history strip */
	if(nhist && !mask_mode && e->y >= win_h - bar_h - strip_h && e->y < win_h - bar_h && e->x >= canvas_x() &&
	   e->x < canvas_x() + canvas_w() && e->button == Button1) {
		double x = canvas_x() + canvas_w() - pad, th = strip_h - 2 * pad;
		for(int i = nhist - 1; i >= 0; i--) {
			double w = th * hist[i].pic.w / hist[i].pic.h;
			x -= w;
			if(e->x >= x && e->x < x + w) { shown = i; fitted = 1; return; }
			x -= pad;
		}
		return;
	}
	/* the canvas */
	if(e->button == Button4 || e->button == Button5) {
		if(mask_mode && ctrl) mask_brush(e->button == Button4 ? 1.25 : 0.8);
		else zoom_at(e->button == Button4 ? ZOOM_STEP : 1 / ZOOM_STEP, e->x, e->y);
	} else if(mask_mode && !job.running && (e->button == Button1 || e->button == Button3)) {
		mask_check();
		if(!mask_mode) return;
		stroke = e->button == Button3 || (e->state & ShiftMask) ? -1 : 1;
		mask_push();
		canvas_to_image(e->x, e->y, &stroke_x, &stroke_y);
		mask_line(stroke_x, stroke_y, stroke_x, stroke_y);
	} else if(e->button == Button2 || e->button == Button1) {
		drag_pan = 1, pan_x0 = e->x, pan_y0 = e->y, pan_ox0 = ox, pan_oy0 = oy;
	}
}

static void
button_release(XButtonEvent *e)
{
	drag_pan = 0;
	drag_bar = 0;
	if(stroke) {
		stroke = 0;
		if(mask_mode) mask_commit();
	}
	if(drag_ref >= 0) {
		const int i = drag_ref, k = field_at(e->x, e->y);
		const int moved = abs(e->x - drag_x) + abs(e->y - drag_y) > (int)row_h / 2;
		drag_ref = -1;
		if(moved && (k == K_PROMPT || k == K_NEG) && i < F[K_REFS].npics)
			insert_image_name(k, text_index_at(k, e->x, e->y), i + 1);
		else if(moved)
			set_message(&c_dim, "drop the thumbnail on the prompt: it names itself there as <image%d>", i + 1);
	}
}

static void
motion(XMotionEvent *e)
{
	mx = e->x, my = e->y;
	if(drag_bar) {
		bar_drag_to(e->y);
	} else if(stroke && mask_mode) {
		double ix, iy;
		canvas_to_image(e->x, e->y, &ix, &iy);
		mask_line(stroke_x, stroke_y, ix, iy);
		stroke_x = ix, stroke_y = iy;
	} else if(drag_pan) {
		const Pic *p = canvas_pic();
		ox = pan_ox0 + e->x - pan_x0;
		oy = pan_oy0 + e->y - pan_y0;
		fitted = 0;
		if(p) clamp_view(p);
	}
}

/* --------------------------------------------------------------- x11 setup */

static void
read_dpi(void)
{
	char *rms = XResourceManagerString(dpy), *type;
	XrmValue v;
	XrmDatabase db;
	XrmInitialize();
	if(!rms || !(db = XrmGetStringDatabase(rms))) return;
	if(XrmGetResource(db, "Xft.dpi", "Xft.Dpi", &type, &v) && v.addr && atof(v.addr) > 0)
		dpi = atof(v.addr);
	XrmDestroyDatabase(db);
}

/* every length a multiple of the font's line at Xft.dpi, as nebu and ocr_tool */
static void
setup_font(void)
{
	PangoFontDescription *fd = pango_font_description_from_string(font_name);
	PangoFontMetrics *m;
	cairo_font_options_t *fo = cairo_font_options_create();
	fontmap = pango_cairo_font_map_new();
	pctx = pango_font_map_create_context(fontmap);
	pango_cairo_context_set_resolution(pctx, dpi);
	cairo_font_options_set_antialias(fo, CAIRO_ANTIALIAS_GRAY);
	cairo_font_options_set_hint_style(fo, CAIRO_HINT_STYLE_SLIGHT);
	cairo_font_options_set_hint_metrics(fo, CAIRO_HINT_METRICS_ON);
	pango_cairo_context_set_font_options(pctx, fo);
	cairo_font_options_destroy(fo);
	pango_context_set_font_description(pctx, fd);
	layout = pango_layout_new(pctx);
	pango_layout_set_font_description(layout, fd);
	pango_layout_set_single_paragraph_mode(layout, TRUE);
	pango_layout_set_auto_dir(layout, FALSE);
	wrap = pango_layout_new(pctx);
	pango_layout_set_font_description(wrap, fd);
	pango_layout_set_wrap(wrap, PANGO_WRAP_WORD_CHAR);
	hlay = pango_layout_new(pctx);
	pango_layout_set_font_description(hlay, fd);
	pango_layout_set_wrap(hlay, PANGO_WRAP_WORD_CHAR);
	m = pango_context_get_metrics(pctx, fd, NULL);
	line_h = ceil((pango_font_metrics_get_ascent(m) + pango_font_metrics_get_descent(m)) / (double)PANGO_SCALE);
	char_w = pango_font_metrics_get_approximate_digit_width(m) / (double)PANGO_SCALE;
	pango_font_metrics_unref(m);
	pango_font_description_free(fd);
	if(line_h < 1) line_h = 1;
	pango_layout_set_indent(hlay, -(int)(2 * char_w * PANGO_SCALE));  /* wrapped lines hang under the first */
	pad = round(line_h / 4);
	row_h = line_h + pad;
	bar_h = row_h + pad;
	lw = fmax(1, round(dpi / 96));
	label_w = label_w0 = round(char_w * 13 + 2 * pad);
	thumb_h = 2 * row_h;
	strip_h = round(4 * row_h + 2 * pad);
}

static void
resize(int w, int h)
{
	win_w = w, win_h = h;
	panel_w = round(fmin(fmax(char_w * 52, win_w * 0.34), win_w * 0.6));
	/* a narrow window (or a large Xft.dpi) still leaves the values most of the panel */
	label_w = fmin(label_w0, round(panel_w * 0.4));
	if(surface && dpy) cairo_xlib_surface_set_size(surface, w, h);
	fitted = fitted || !canvas_pic();
	scroll_to_focus();
}

/* A window of another program can be gone by the time pinsel answers it (a drag source that
 * gave up, a paste requestor that quit): Xlib's default handler would end pinsel for that.
 * Such errors are only noted. */
static int
x_error(Display *d, XErrorEvent *e)
{
	char text[128];
	XGetErrorText(d, e->error_code, text, sizeof text);
	fprintf(stderr, "pinsel: X error ignored: %s (request %d)\n", text, e->request_code);
	return 0;
}

/* the window's icon: a brush in neon, drawn the way veda draws its tool icons (INTERFACE.md):
 * a 24x24 design space, a wide translucent halo stroke, then the crisp core over it */
static void
icon_brush(cairo_t *cr, int core)
{
	const double k = 1.6 / M_SQRT2;   /* half the ferrule's width, across the handle */
	cairo_set_line_cap(cr, CAIRO_LINE_CAP_ROUND);
	cairo_set_line_join(cr, CAIRO_LINE_JOIN_ROUND);
	cairo_set_line_width(cr, core ? 1.8 : 5.0);
	/* the handle */
	cairo_move_to(cr, 20, 4);
	cairo_line_to(cr, 14, 10);
	cairo_stroke(cr);
	/* the ferrule */
	cairo_move_to(cr, 14 + k, 10 + k);
	cairo_line_to(cr, 11 + k, 13 + k);
	cairo_line_to(cr, 11 - k, 13 - k);
	cairo_line_to(cr, 14 - k, 10 - k);
	cairo_close_path(cr);
	cairo_stroke(cr);
	/* the tip, solid */
	cairo_move_to(cr, 11 + k, 13 + k);
	cairo_curve_to(cr, 9.5, 17.5, 7.5, 19.5, 4.5, 19.5);
	cairo_curve_to(cr, 4.5, 16.5, 6.5, 14.5, 11 - k, 13 - k);
	cairo_close_path(cr);
	if(core) cairo_fill_preserve(cr);
	cairo_stroke(cr);
}

static void
set_wm_icon(void)
{
	static const int sizes[] = { 16, 32, 48, 64, 128 };
	size_t n = 0, at = 0;
	unsigned long *data;
	for(size_t i = 0; i < sizeof sizes / sizeof *sizes; i++) n += 2 + (size_t)sizes[i] * sizes[i];
	data = xmalloc(n * sizeof *data);
	for(size_t i = 0; i < sizeof sizes / sizeof *sizes; i++) {
		const int sz = sizes[i];
		cairo_surface_t *sf = cairo_image_surface_create(CAIRO_FORMAT_ARGB32, sz, sz);
		cairo_t *cr = cairo_create(sf);
		cairo_scale(cr, sz / 24.0, sz / 24.0);
		/* the halo as one group, so that its overlapping strokes do not add up */
		cairo_push_group(cr);
		cairo_set_source_rgba(cr, c_accent.r, c_accent.g, c_accent.b, 1);
		icon_brush(cr, 0);
		cairo_pop_group_to_source(cr);
		cairo_paint_with_alpha(cr, 0.22);
		cairo_set_source_rgba(cr, c_accent.r, c_accent.g, c_accent.b, 1);
		icon_brush(cr, 1);
		cairo_destroy(cr);
		cairo_surface_flush(sf);
		data[at++] = (unsigned long)sz;
		data[at++] = (unsigned long)sz;
		{
			const unsigned char *px = cairo_image_surface_get_data(sf);
			const int stride = cairo_image_surface_get_stride(sf);
			for(int y = 0; y < sz; y++)
				for(int x = 0; x < sz; x++) {
					/* cairo's pixels are premultiplied, _NET_WM_ICON's are not */
					uint32_t p = *(const uint32_t *)(px + y * stride + x * 4), a = p >> 24, r = p >> 16 & 0xff,
						g = p >> 8 & 0xff, b = p & 0xff;
					if(a) r = r * 255 / a, g = g * 255 / a, b = b * 255 / a;
					data[at++] = (unsigned long)(a << 24 | r << 16 | g << 8 | b);
				}
		}
		cairo_surface_destroy(sf);
	}
	XChangeProperty(dpy, win, XInternAtom(dpy, "_NET_WM_ICON", False), XA_CARDINAL, 32, PropModeReplace,
		(unsigned char *)data, (int)n);
	free(data);
}

static void
setup_x(void)
{
	XSetWindowAttributes wa = { 0 };
	XClassHint ch = { "pinsel", "Pinsel" };
	long version = 5;
	char title[512];
	if(!(dpy = XOpenDisplay(NULL))) {
		fprintf(stderr, "pinsel: cannot open display\n");
		exit(1);
	}
	XSetErrorHandler(x_error);
	read_dpi();
	dpi0 = dpi;
	setup_font();
	{
		/* a window measured in the font: the rows' 52 characters and about as much for the
		 * picture, 32 lines high - at most half the screen wide and 60 % high; -g says otherwise */
		const int sw = DisplayWidth(dpy, DefaultScreen(dpy)), sh = DisplayHeight(dpy, DefaultScreen(dpy));
		if(geom_w > 0 && geom_h > 0)
			win_w = geom_w, win_h = geom_h;
		else {
			win_w = (int)fmin(round(char_w * 100), sw * 0.5);
			win_h = (int)fmin(round(row_h * 32), sh * 0.6);
		}
		if(win_w > sw) win_w = sw;
		if(win_h > sh) win_h = sh;
	}
	wa.background_pixel = BlackPixel(dpy, DefaultScreen(dpy));
	wa.event_mask = ExposureMask | KeyPressMask | ButtonPressMask | ButtonReleaseMask | PointerMotionMask |
		StructureNotifyMask | FocusChangeMask | LeaveWindowMask;
	win = XCreateWindow(dpy, DefaultRootWindow(dpy), 0, 0, (unsigned)win_w, (unsigned)win_h, 0, CopyFromParent,
		InputOutput, CopyFromParent, CWBackPixel | CWEventMask, &wa);
	XSetClassHint(dpy, win, &ch);
	{
		XSizeHints *sz = XAllocSizeHints();
		if(sz) {
			sz->flags = PMinSize | PSize | (geom_w > 0 ? USSize : 0);
			sz->min_width = (int)round(char_w * 60), sz->min_height = (int)round(row_h * 16);
			sz->width = win_w, sz->height = win_h;
			XSetWMNormalHints(dpy, win, sz);
			XFree(sz);
		}
	}
	snprintf(title, sizeof title, "pinsel - %s", server);
	XStoreName(dpy, win, title);
	set_wm_icon();
	a_wm_protocols = XInternAtom(dpy, "WM_PROTOCOLS", False);
	a_wm_delete = XInternAtom(dpy, "WM_DELETE_WINDOW", False);
	XSetWMProtocols(dpy, win, &a_wm_delete, 1);
	a_clip = XInternAtom(dpy, "CLIPBOARD", False);
	a_utf8 = XInternAtom(dpy, "UTF8_STRING", False);
	a_targets = XInternAtom(dpy, "TARGETS", False);
	a_incr = XInternAtom(dpy, "INCR", False);
	a_pinsel_paste = XInternAtom(dpy, "PINSEL_PASTE", False);
	a_xdnd_aware = XInternAtom(dpy, "XdndAware", False);
	a_xdnd_enter = XInternAtom(dpy, "XdndEnter", False);
	a_xdnd_position = XInternAtom(dpy, "XdndPosition", False);
	a_xdnd_status = XInternAtom(dpy, "XdndStatus", False);
	a_xdnd_drop = XInternAtom(dpy, "XdndDrop", False);
	a_xdnd_finished = XInternAtom(dpy, "XdndFinished", False);
	a_xdnd_selection = XInternAtom(dpy, "XdndSelection", False);
	a_xdnd_action_copy = XInternAtom(dpy, "XdndActionCopy", False);
	a_uri_list = XInternAtom(dpy, "text/uri-list", False);
	XChangeProperty(dpy, win, a_xdnd_aware, XA_ATOM, 32, PropModeReplace, (unsigned char *)&version, 1);
	if((xim = XOpenIM(dpy, NULL, NULL, NULL)))
		xic = XCreateIC(xim, XNInputStyle, XIMPreeditNothing | XIMStatusNothing, XNClientWindow, win, XNFocusWindow,
			win, NULL);
	XMapWindow(dpy, win);
	surface = cairo_xlib_surface_create(dpy, win, DefaultVisual(dpy, DefaultScreen(dpy)), win_w, win_h);
	resize(win_w, win_h);
}

/* a selection arrived: a paste (UTF8_STRING) or a drop (text/uri-list) */
static void
selection(XSelectionEvent *e)
{
	Atom type;
	int fmt;
	unsigned long n, after;
	unsigned char *data = NULL;
	if(e->property == None) {
		if(e->selection == a_xdnd_selection) dnd_finished(0);
		return;
	}
	if(XGetWindowProperty(dpy, win, e->property, 0, 1 << 24, True, AnyPropertyType, &type, &fmt, &n, &after, &data) != Success) {
		if(e->selection == a_xdnd_selection) dnd_finished(0);
		return;
	}
	/* only 8-bit text; INCR (a large selection, sent in pieces) is not read */
	if(e->selection == a_xdnd_selection) {
		if(data && fmt == 8 && type != a_incr) {
			char *u = g_strndup((const char *)data, n);
			/* the source hears at once: loading the pictures takes a while, and a source that
			 * gave up meanwhile has destroyed its window */
			dnd_finished(1);
			dnd_drop(u);
			g_free(u);
		} else
			dnd_finished(0);
	} else if(type == a_incr)
		set_message(&c_error, "the selection is too large to paste");
	else if(data && n && fmt == 8 && type == XA_STRING) {
		gsize w;
		char *u = g_convert((const char *)data, (gssize)n, "UTF-8", "ISO-8859-1", NULL, &w, NULL);
		if(u) paste_text(u, w);
		g_free(u);
	} else if(data && n && fmt == 8 && type == a_utf8)
		paste_text((const char *)data, n);
	if(data) XFree(data);
}

/* ------------------------------------------------------------------- main */

/* -R: the window as a PNG, without a display (as veda --render): the frame pinsel would draw
 * at that size and resolution, after asking the server, with -P pictures in the session */
static int
render_png(const char *out, int w, int h, char **pics, int npics)
{
	dpi0 = dpi;
	setup_font();
	surface = cairo_image_surface_create(CAIRO_FORMAT_RGB24, w, h);
	resize(w, h);
	caps_thread(NULL);
	caps.done = 0;
	caps_apply();
	for(int i = 0; i < npics && nhist < MAX_HIST; i++) {
		Result *r = &hist[nhist];
		memset(r, 0, sizeof *r);
		if(pic_load(&r->pic, pics[i])) continue;
		r->params = xstrdup("{}");
		r->seed = 42 + i;
		r->w = r->pic.w, r->h = r->pic.h;
		r->secs = 0;
		nhist++;
	}
	shown = nhist - 1;
	if(nhist) state = S_DONE, set_message(&c_ok, "%d picture%s", nhist, nhist > 1 ? "s" : "");
	layout_panel();
	zoom_fit();
	draw();
	return cairo_surface_write_to_png(surface, out) == CAIRO_STATUS_SUCCESS ? 0 : 1;
}

static void
usage(void)
{
	fputs("usage: pinsel [-s server] [-f font] [-o directory] [-g WxH] [prompt]\n"
	      "       pinsel -R out.png [-W width] [-H height] [-d dpi] [-P picture]... [prompt]\n"
	      "  -s  host:port of a WebUI-style image server (default " DEFAULT_SERVER ")\n"
	      "  -f  font, pango style (default \"" DEFAULT_FONT "\")\n"
	      "  -o  where C-x C-s saves (default .)\n"
	      "  -g  the window's size in pixels (default: from the font, at most half the screen wide, 60 % high)\n"
	      "The keys are emacs's: F1 (or C-h ?) in the window shows them, M-x runs any command.\n", stderr);
	exit(2);
}

int
main(int argc, char **argv)
{
	int c, xfd, rw = 1400, rh = 900;
	struct pollfd pf[2];
	const char *render_out = NULL;
	char *rpics[16];
	int nrpics = 0;
	setlocale(LC_ALL, "");
	XSetLocaleModifiers("");
	srand((unsigned)time(NULL) ^ (unsigned)getpid());
	while((c = getopt(argc, argv, "s:f:o:g:R:W:H:d:P:h")) != -1)
		switch(c) {
		case 'g':
			if(sscanf(optarg, "%dx%d", &geom_w, &geom_h) != 2 || geom_w < 200 || geom_h < 150) usage();
			break;
		case 'R': render_out = optarg; break;
		case 'W': rw = atoi(optarg); break;
		case 'H': rh = atoi(optarg); break;
		case 'd': dpi = atof(optarg); break;
		case 'P': if(nrpics < 16) rpics[nrpics++] = optarg; break;
		case 's': server = optarg; break;
		case 'f': font_name = optarg; break;
		case 'o': outdir = optarg; break;
		default: usage();
		}
	fields_init();
	if(optind < argc) {
		buf_set(&F[K_PROMPT].text, argv[optind]);
		F[K_PROMPT].caret = F[K_PROMPT].text.n;
	}
	curl_global_init(CURL_GLOBAL_DEFAULT);
	if(render_out) return render_png(render_out, rw, rh, rpics, nrpics);
	if(pipe(wake_fd)) { perror("pinsel"); return 1; }
	fcntl(wake_fd[0], F_SETFL, O_NONBLOCK);
	fcntl(wake_fd[1], F_SETFL, O_NONBLOCK);
	setup_x();
	set_message(&c_dim, "asking %s", server);
	caps_fetch();
	xfd = ConnectionNumber(dpy);
	pf[0].fd = xfd, pf[0].events = POLLIN;
	pf[1].fd = wake_fd[0], pf[1].events = POLLIN;
	for(;;) {
		int dirty = 0;
		while(XPending(dpy)) {
			XEvent ev;
			XNextEvent(dpy, &ev);
			if(XFilterEvent(&ev, None)) continue;
			/* extension events do not change the window: cairo's MIT-SHM uploads answer with
			 * a ShmCompletion each, and redrawing for those would draw forever */
			if(ev.type < LASTEvent) dirty = 1;
			switch(ev.type) {
			case ConfigureNotify:
				if(ev.xconfigure.width != win_w || ev.xconfigure.height != win_h)
					resize(ev.xconfigure.width, ev.xconfigure.height);
				break;
			case KeyPress: key(&ev.xkey); break;
			case ButtonPress: button(&ev.xbutton); break;
			case ButtonRelease: button_release(&ev.xbutton); break;
			case SelectionRequest: selection_request(&ev.xselectionrequest); break;
			case SelectionClear: if(ev.xselectionclear.selection == a_clip) clip_owned = 0; break;
			case MotionNotify: motion(&ev.xmotion); break;
			case LeaveNotify: mx = my = -1; break;
			case FocusIn: if(xic) XSetICFocus(xic); win_focused = 1; break;
			case FocusOut: if(xic) XUnsetICFocus(xic); if(ev.xfocus.detail != NotifyInferior) win_focused = 0; break;
			case SelectionNotify: selection(&ev.xselection); break;
			case ClientMessage:
				if(ev.xclient.message_type == a_wm_protocols && (Atom)ev.xclient.data.l[0] == a_wm_delete) quit();
				dnd_message(&ev.xclient);
				break;
			}
		}
		{
			char b[64];
			while(read(wake_fd[0], b, sizeof b) > 0) dirty = 1;
		}
		{
			int caps_new, finished;
			pthread_mutex_lock(&lock);
			caps_new = caps.done;
			caps.done = 0;
			/* the progress thread's preview becomes the main thread's */
			if(job.preview_new) {
				pic_free(&live);
				live = job.preview;
				memset(&job.preview, 0, sizeof job.preview);
				job.preview_new = 0;
				dirty = 1;
			}
			finished = job.running && job.done;
			/* no answer 10 s after the interrupt: stop waiting */
			if(job.running && job.cancel && !job.abort && now() - job.t_cancel > 10) job.abort = 1;
			pthread_mutex_unlock(&lock);
			if(caps_new) {
				caps_apply();
				dirty = 1;
			}
			if(finished) {
				finish_job();
				dirty = 1;
			}
		}
		/* Redrawn for an event, else on a clock while painting (the spinner, the time left) or
		 * while a message fades - never back to back without one: the threads take the lock
		 * between frames. */
		{
			const double t = now(), tick = job.running ? 0.15 : message[0] && t - message_time < 9 ? 0.5 : -1;
			int wait;
			if(dirty || (tick > 0 && t - last_draw >= tick)) {
				pthread_mutex_lock(&lock);
				draw();
				pthread_mutex_unlock(&lock);
				last_draw = now();
			}
			/* drawing may have read events into Xlib's queue, which poll would not see (cairo's
			 * MIT-SHM completions among them: taken above without a redraw) */
			if(XEventsQueued(dpy, QueuedAlready)) continue;
			wait = tick > 0 ? (int)fmax(1, (tick - (now() - last_draw)) * 1000) : -1;
			poll(pf, 2, wait);
		}
	}
}

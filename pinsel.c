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

/* the palette of nebu, veda, ocr_tool and ~/.Xresources */
static const Color
	c_bg       = RGB(0x000000),
	c_fg       = RGB(0xffffff),
	c_text     = RGB(0xe6e6e6),
	c_dim      = RGB(0x7a7a7a),
	c_grid     = RGB(0x1c1c1c),
	c_hdr_bg   = RGB(0x101010),
	c_hdr_sel  = RGB(0x0f2a38),
	c_accent   = RGB(0x66ccff),
	c_sel_fill = RGBA(0x66ccff, 0.12),
	c_busy     = RGB(0xffff66),
	c_error    = RGB(0xff6666),
	c_ok       = RGB(0x66ff66),
	c_shade    = RGBA(0x000000, 0.6);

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
} Pic;

static void
pic_free(Pic *p)
{
	if(p->s) cairo_surface_destroy(p->s);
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
	size_t caret;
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
	field(K_PROMPT, F_TEXT, "prompt", "prompt", "what to draw - Shift+Enter starts a new line");
	field(K_NEG, F_TEXT, "negative_prompt", "negative", "what to steer away from (empty: the model's blank)");
	field(K_S_IMAGE, F_SECTION, NULL, "image", NULL);
	field(K_SIZE, F_SIZE, NULL, "size", "left/right steps the size, or type 1280x720");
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
	field(K_SEED, F_SEED, "seed", "seed", "r draws a new seed, x toggles random per request, or type a number");
	F[K_SEED].seed = 42;
	field(K_SAMPLER, F_CHOICE, "sampler_name", "sampler", "the integrator");
	choices_set(&F[K_SAMPLER], samplers, 1, NULL);
	field(K_SCHED, F_CHOICE, "scheduler", "scheduler", "the sigma schedule");
	choices_set(&F[K_SCHED], scheds, 1, NULL);
	field(K_ETA, F_FLOAT, "eta", "eta", "noise of the stochastic samplers; Delete restores the default");
	number(K_ETA, NAN, 0, 2, 0.05, 2);
	F[K_ETA].nan_ok = 1;
	field(K_SHIFT, F_FLOAT, "flow_shift", "flow shift", "timestep shift; Delete restores the model's");
	number(K_SHIFT, NAN, 0.1, 20, 0.1, 1);
	F[K_SHIFT].nan_ok = 1;
	field(K_RNG, F_CHOICE, "rng", "rng", "the noise generator: cuda matches torch on a GPU");
	choices_set(&F[K_RNG], rngs, 3, "cuda");
	field(K_SRNG, F_CHOICE, "sampler_rng", "sampler rng", "the generator of the samplers' own noise");
	choices_set(&F[K_SRNG], srngs, 4, "same");
	field(K_S_EDIT, F_SECTION, NULL, "edit", NULL);
	field(K_REFS, F_REFS, "extra_images", "references", "Ctrl+O adds a picture, or drop files here; Delete removes");
	F[K_REFS].maxpics = MAX_REFS;
	field(K_INIT, F_IMAGE, "init_images", "init", "start from this picture instead of noise (Ctrl+O, drop, Delete)");
	F[K_INIT].maxpics = 1;
	field(K_STRENGTH, F_FLOAT, "denoising_strength", "strength", "how far from the init picture: 0 keeps it, 1 ignores it");
	number(K_STRENGTH, 0.75, 0, 1, 0.05, 2);
	field(K_MASK, F_IMAGE, "mask", "mask", "white is repainted, black kept (Ctrl+O, drop, Delete)");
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
	const int progress = !pthread_create(&pt, NULL, progress_thread, NULL);
	(void)arg;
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
static void *
caps_thread(void *arg)
{
	Buf r = { 0 };
	json_object *j, *v, *qi = NULL;
	char **samplers = NULL, **scheds = NULL;
	int nsamplers = 0, nscheds = 0, ok = 0;
	(void)arg;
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
		set_message(&c_error, "%s does not answer - F5 asks again", server);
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
	if(with_images) {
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
	job_clear();
	o = request_json(1);
	job.body = xstrdup(json_object_to_json_string_ext(o, JSON_C_TO_STRING_PLAIN));
	json_object_put(o);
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
	pic_free(&job.preview);
	job.preview_new = 0;
	pthread_mutex_unlock(&lock);
	pic_free(&live);
	state = S_BUSY;
	message[0] = 0;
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
		set_message(&c_busy, "stopped waiting for %s", server);
		return;
	}
	job.cancel = 1;
	job.t_cancel = now();
	if(!pthread_create(&t, NULL, interrupt_thread, NULL)) pthread_detach(t);
	set_message(&c_busy, "cancelling - Esc again stops waiting");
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
		stopped ? " - stopped" : "", got > 1 ? " - [ ] steps through them" : "");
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
static PangoLayout *layout, *wrap;   /* single line / wrapped */
static PangoFontMap *fontmap;
static int win_w = 1400, win_h = 900;
static double dpi = 96, line_h, char_w, row_h, bar_h, pad, lw;
static double panel_w, label_w, label_w0, thumb_h, strip_h, panel_scroll;
static int help_open;
static Atom a_clip, a_utf8, a_targets, a_incr, a_wm_protocols, a_wm_delete, a_xdnd_aware, a_xdnd_enter, a_xdnd_position,
	a_xdnd_status, a_xdnd_drop, a_xdnd_finished, a_xdnd_selection, a_xdnd_action_copy, a_uri_list,
	a_pinsel_paste;

/* canvas view */
static double zoom = 1, ox, oy;
static int fitted = 1;
static int mx = -1, my = -1, drag_pan, pan_x0, pan_y0;
static double pan_ox0, pan_oy0;

/* a prompt in the status bar (Ctrl+O, Ctrl+Shift+S), nebu style */
static struct {
	int open;
	const char *label;
	Buf text;
	size_t caret;
	int target;                /* the field a path goes to, or -1 to save */
} prompt;

static double
canvas_x(void)
{
	return panel_w;
}

static double
canvas_w(void)
{
	return win_w - panel_w;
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

/* wrapped text (the prompts): its height, drawn if cr; the caret's position if caret >= 0 */
static double
wrapped(cairo_t *cr, const char *s, double x, double y, double w, const Color *c, long caret, int show_caret)
{
	int tw, th;
	pango_layout_set_width(wrap, (int)(w * PANGO_SCALE));
	pango_layout_set_text(wrap, *s ? s : " ", -1);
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
	return th + pad;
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

/* the height a field takes in the panel */
static double
field_height(int k)
{
	Field *f = &F[k];
	double vw = panel_w - label_w - 3 * pad;
	switch(f->kind) {
	case F_SECTION: return row_h + pad;
	case F_TEXT:
	case F_LINE: return fmax(row_h, wrapped(NULL, buf_str(&f->text), 0, 0, vw, NULL, -1, 0));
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
draw_thumb(cairo_t *cr, const Pic *p, double x, double y, double h, double maxw)
{
	double s = h / p->h, w = p->w * s;
	if(w > maxw) s = maxw / p->w, w = maxw;
	cairo_save(cr);
	cairo_rectangle(cr, x, y, w, p->h * s);
	cairo_clip(cr);
	cairo_translate(cr, x, y);
	cairo_scale(cr, s, s);
	cairo_set_source_surface(cr, p->s, 0, 0);
	cairo_pattern_set_filter(cairo_get_source(cr), CAIRO_FILTER_GOOD);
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
			fill_rect(cr, 0, y, panel_w - lw, f->hgt, &c_sel_fill);
			fill_rect(cr, 0, y, 2 * lw, f->hgt, &c_accent);
		}
		draw_text(cr, f->label, x0 + pad, y, label_w - 2 * pad, 0, foc ? &c_accent : &c_dim);
		switch(f->kind) {
		case F_TEXT:
			if(!f->text.n && !foc) draw_text(cr, k == K_NEG ? "(none)" : "(empty)", vx, y, vw, 0, &c_grid);
			else wrapped(cr, buf_str(&f->text), vx, y, vw, &c_fg, (long)(f->caret < f->text.n ? f->caret : f->text.n), foc);
			break;
		case F_LINE:
			if(!f->text.n && !foc) draw_text(cr, "(model default)", vx, y, vw, 0, &c_grid);
			else wrapped(cr, buf_str(&f->text), vx, y, vw, &c_fg, (long)(f->caret < f->text.n ? f->caret : f->text.n), foc);
			break;
		case F_REFS:
			if(!f->npics)
				draw_text(cr, foc ? "Ctrl+O or drop pictures" : "(none)", vx, y, vw, 0, foc ? &c_dim : &c_grid);
			else
				draw_text(cr, (snprintf(buf, sizeof buf, "%d of %d", f->npics, f->maxpics), buf), vx, y, vw, 0, &c_text);
			for(int i = 0; i < f->npics; i++) {
				double ty = y + row_h + i * (thumb_h + pad);
				draw_thumb(cr, &f->pics[i], vx, ty, thumb_h, thumb_h * 2);
				snprintf(buf, sizeof buf, "%d  %s", i + 1, f->pics[i].name);
				draw_text(cr, buf, vx + thumb_h * 2 + pad, ty, vw - thumb_h * 2 - pad, 0, foc && f->cur == i ? &c_accent : &c_text);
				snprintf(buf, sizeof buf, "%d × %d", f->pics[i].w, f->pics[i].h);
				draw_text(cr, buf, vx + thumb_h * 2 + pad, ty + row_h, vw - thumb_h * 2 - pad, 0, &c_dim);
			}
			break;
		case F_IMAGE:
			if(!f->npics) {
				draw_text(cr, foc ? "Ctrl+O or drop a picture" : "(none)", vx, y, vw, 0, foc ? &c_dim : &c_grid);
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
}

/* the main thread's pictures only: the progress thread's preview reaches it as live */
static const Pic *
canvas_pic(void)
{
	if(job.running && live.s) return &live;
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
	const Pic *p = shown >= 0 && shown < nhist ? &hist[shown].pic : canvas_pic();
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
		const char *s = state == S_OFFLINE ? "no server" : job.running ? "waiting for the first step" : "Ctrl+Enter paints";
		double w = text_width(s);
		draw_text(cr, s, canvas_x() + (canvas_w() - w) / 2, canvas_y() + canvas_h() / 2 - row_h / 2, w + 1, 0, &c_dim);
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
		cairo_scale(cr, zoom, zoom);
		cairo_set_source_surface(cr, p->s, 0, 0);
		cairo_pattern_set_filter(cairo_get_source(cr), zoom >= 4 ? CAIRO_FILTER_NEAREST : CAIRO_FILTER_GOOD);
		cairo_rectangle(cr, 0, 0, p->w, p->h);
		cairo_fill(cr);
	}
	cairo_restore(cr);
}

/* the session's pictures, newest right; the shown one outlined */
static void
draw_strip(cairo_t *cr)
{
	double y = win_h - bar_h - strip_h, x, th = strip_h - 2 * pad;
	if(!nhist) return;
	fill_rect(cr, canvas_x(), y, canvas_w(), strip_h, &c_hdr_bg);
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
	x += chip(cr, "pinsel", 0, 0, bar_h - lw, &c_bg, &c_accent) + pad;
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
	x += draw_text(cr, server, x, y, win_w - x - rw, 0, &c_dim) + 3 * pad;
	if(shown >= 0 && shown < nhist && !job.running) {
		const Result *r = &hist[shown];
		if(r->seed >= 0) snprintf(buf, sizeof buf, "%d / %d   %d × %d   seed %lld", shown + 1, nhist, r->w, r->h, r->seed);
		else snprintf(buf, sizeof buf, "%d / %d   %d × %d", shown + 1, nhist, r->w, r->h);
		draw_text(cr, buf, x, y, win_w - x - rw, 0, &c_dim);
	}
	fill_rect(cr, 0, bar_h - lw, win_w, lw, &c_accent);
}

static const Color *
state_color(int s)
{
	switch(s) {
	case S_BUSY: return &c_busy;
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
		const char *hint = prompt.target >= 0 ? "Tab completes    ~ is home    Esc cancels" : "Enter saves    Esc cancels";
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
		if(job.est && job.phase[0]) {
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
			fill_rect(cr, 0, y0, win_w * job.step / job.steps, lw, &c_busy);
	} else if(shown >= 0 && shown < nhist) {
		snprintf(buf, sizeof buf, "%.1f s", hist[shown].secs);
		rw = draw_text(cr, buf, win_w / 2.0, y, win_w / 2.0 - pad, 1, &c_dim) + 3 * pad;
	}
	if(*message && now() - message_time < 8)
		draw_text(cr, message, x, y, win_w - x - rw, 0, message_color);
	else if(F[focus].help && !job.running)
		draw_text(cr, F[focus].help, x, y, win_w - x - rw, 0, &c_dim);
	else if(*message)
		draw_text(cr, message, x, y, win_w - x - rw, 0, &c_dim);
}

static void
draw_help(cairo_t *cr)
{
	static const char *rows[][2] = {
		{ "Ctrl+Enter", "paint" },
		{ "Esc", "cancel the painting (again: stop waiting), close a prompt, leave a field" },
		{ "Tab  Shift+Tab", "next / previous row (Up / Down outside the prompts)" },
		{ "Left  Right", "change a value (Shift: ten times); in text, move" },
		{ "typing", "edits text; on a number, types a new one" },
		{ "Shift+Enter", "a new line in a prompt" },
		{ "Ctrl+V  middle click", "paste (clipboard / selection)" },
		{ "Ctrl+U", "clear the row" },
		{ "Delete", "default / remove the picture" },
		{ "Ctrl+O", "add a picture to the references, init or mask row" },
		{ "drop", "files from xfiles: on a row or anywhere (references)" },
		{ "r  x", "seed: draw a new one / random per painting" },
		{ "[  ]", "previous / next picture of the session" },
		{ "Ctrl+R", "take the shown picture's settings" },
		{ "Ctrl+I", "the shown picture becomes the init picture" },
		{ "Ctrl+E", "the shown picture becomes a reference" },
		{ "Ctrl+S  Ctrl+Shift+S", "save / save as" },
		{ "wheel  + -  0  1", "zoom, fit, 100 % (keys: not on a number row); middle drag pans" },
		{ "F5", "ask the server again" },
		{ "F1", "this help" },
		{ "Ctrl+Q", "quit" },
	};
	const int n = (int)(sizeof rows / sizeof *rows);
	double kw = 0, w, h = (n + 2) * row_h, x, y;
	for(int i = 0; i < n; i++) kw = fmax(kw, text_width(rows[i][0]));
	w = fmin(win_w - 4 * pad, kw + 4 * pad + char_w * 58);
	x = (win_w - w) / 2, y = (win_h - h) / 2;
	fill_rect(cr, 0, bar_h, win_w, win_h - 2 * bar_h, &c_shade);
	fill_rect(cr, x, y, w, h, &c_bg);
	set_color(cr, &c_accent);
	cairo_set_line_width(cr, lw);
	cairo_rectangle(cr, x + lw / 2, y + lw / 2, w - lw, h - lw);
	cairo_stroke(cr);
	for(int i = 0; i < n; i++) {
		draw_text(cr, rows[i][0], x + 2 * pad, y + (i + 1) * row_h, kw, 0, &c_accent);
		draw_text(cr, rows[i][1], x + 3 * pad + kw, y + (i + 1) * row_h, w - kw - 5 * pad, 0, &c_text);
	}
}

static void
draw(void)
{
	cairo_t *cr = cairo_create(surface);
	cairo_push_group_with_content(cr, CAIRO_CONTENT_COLOR);
	set_color(cr, &c_bg);
	cairo_paint(cr);
	draw_canvas(cr);
	draw_strip(cr);
	draw_panel(cr);
	draw_top(cr);
	draw_bottom(cr);
	if(help_open) draw_help(cr);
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
			set_message(&c_busy, "a seed is at most %lld", LLONG_MAX);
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

static void
remove_pic(int k)
{
	Field *f = &F[k];
	if(!f->npics) return;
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
		set_message(&c_busy, "the model takes %d reference pictures", f->maxpics);
		return -1;
	}
	t = tilde(path);
	if(k == K_REFS && !F[K_INIT].npics) {
		size_from_reference();
		set_message(&c_ok, "%s: %s (%d × %d) - the size follows it: %d × %d", f->label, t, f->pics[f->cur].w,
			f->pics[f->cur].h, F[K_SIZE].w, F[K_SIZE].h);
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

/* -------------------------------------------------------------- the prompt */

static void
prompt_open(const char *label, int target, const char *initial)
{
	prompt.open = 1;
	prompt.label = label;
	prompt.target = target;
	buf_set(&prompt.text, initial);
	prompt.caret = prompt.text.n;
}

/* Tab: complete the path as a shell does, to the longest common prefix */
static void
prompt_complete(void)
{
	char *full = expand_tilde(buf_str(&prompt.text)), *slash = strrchr(full, '/'), *dir, *base, common[PATH_MAX] = "";
	DIR *d;
	struct dirent *e;
	int n = 0;
	dir = slash ? g_strndup(full, (size_t)(slash - full + 1)) : g_strdup("./");
	base = slash ? slash + 1 : full;
	if(!(d = opendir(*dir ? dir : "/"))) goto out;
	while((e = readdir(d))) {
		if(e->d_name[0] == '.' && base[0] != '.') continue;
		if(strncmp(e->d_name, base, strlen(base))) continue;
		if(!n++) snprintf(common, sizeof common, "%s", e->d_name);
		else {
			size_t i = 0;
			while(common[i] && common[i] == e->d_name[i]) i++;
			common[i] = 0;
		}
	}
	closedir(d);
	if(n) {
		char path[PATH_MAX];
		struct stat st;
		snprintf(path, sizeof path, "%s%s", slash ? dir : "", common);
		if(n == 1 && !stat(path, &st) && S_ISDIR(st.st_mode)) strncat(path, "/", sizeof path - strlen(path) - 1);
		char *t = tilde(path);
		buf_set(&prompt.text, t);
		g_free(t);
		prompt.caret = prompt.text.n;
		if(n > 1) set_message(&c_dim, "%d names start so", n);
	}
out:
	g_free(dir);
	g_free(full);
}

static void
prompt_accept(void)
{
	char *path = expand_tilde(buf_str(&prompt.text));
	prompt.open = 0;
	if(!*path) {
		g_free(path);
		return;
	}
	if(prompt.target >= 0) add_picture(prompt.target, path);
	else save_picture(path);
	g_free(path);
}

/* ---------------------------------------------------------- paste and drop */

/* pasted bytes as valid UTF-8 (a NUL or a stray byte becomes U+FFFD), so pango shows them */
static void
paste_text(const char *raw, size_t rn)
{
	char *s = g_utf8_make_valid(raw, (gssize)rn);
	const size_t n = strlen(s);
	if(prompt.open) {
		for(size_t i = 0; i < n; i++)
			if(s[i] != '\n' && s[i] != '\r') text_insert(&prompt.text, &prompt.caret, s + i, 1);
	} else if(is_text(focus)) {
		Field *f = &F[focus];
		if(f->kind == F_LINE) {
			for(size_t i = 0; i < n; i++)
				if(s[i] != '\n' && s[i] != '\r') text_insert(&f->text, &f->caret, s + i, 1);
		} else
			text_insert(&f->text, &f->caret, s, n);
	}
	g_free(s);
}

static void
request_paste(Atom selection)
{
	XConvertSelection(dpy, selection, a_utf8, a_pinsel_paste, win, CurrentTime);
}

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

/* XDND, version 5: files dropped from xfiles (text/uri-list) */
static Window dnd_source;
static int dnd_x, dnd_y;

static void
dnd_message(XClientMessageEvent *e)
{
	XEvent r = { 0 };
	if(e->message_type == a_xdnd_enter) {
		dnd_source = (Window)e->data.l[0];
	} else if(e->message_type == a_xdnd_position) {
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

static void
dnd_drop(const char *uris)
{
	int k = field_at(dnd_x, dnd_y), n = 0;
	char *list = xstrdup(uris), *save = NULL;
	if(k < 0 || (F[k].kind != F_REFS && F[k].kind != F_IMAGE)) k = K_REFS;
	if(F[k].hidden) k = !F[K_INIT].hidden ? K_INIT : -1;
	if(k < 0) {
		set_message(&c_busy, "this model takes no pictures");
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
		if(!add_picture(k, path)) n++;
		g_free(path);
		if(F[k].kind == F_IMAGE) break;
	}
	free(list);
	set_focus(k);
	scroll_to_focus();
	(void)n;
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

/* a key with its text (n bytes of valid UTF-8 in s, NUL ended) */
static void
key_input(const XKeyEvent *e, const char *s, int n, KeySym ks)
{
	const int ctrl = e->state & ControlMask, shift = e->state & ShiftMask;
	Field *f = &F[focus];

	if(help_open) {
		help_open = 0;
		return;
	}
	/* the status-bar prompt has the keyboard while it is open */
	if(prompt.open) {
		switch(ks) {
		case XK_Escape: prompt.open = 0; return;
		case XK_Return: case XK_KP_Enter: prompt_accept(); return;
		case XK_Tab: if(prompt.target >= 0) prompt_complete(); return;
		case XK_BackSpace:
			if(prompt.caret) {
				size_t p = utf8_prev(prompt.text.d, prompt.caret);
				text_delete(&prompt.text, p, prompt.caret);
				prompt.caret = p;
			}
			return;
		case XK_Left: prompt.caret = utf8_prev(buf_str(&prompt.text), prompt.caret); return;
		case XK_Right: prompt.caret = utf8_next(buf_str(&prompt.text), prompt.text.n, prompt.caret); return;
		case XK_Home: prompt.caret = 0; return;
		case XK_End: prompt.caret = prompt.text.n; return;
		}
		if(ctrl && (ks == XK_u || ks == XK_U)) { buf_set(&prompt.text, ""); prompt.caret = 0; return; }
		if(ctrl && (ks == XK_v || ks == XK_V)) { request_paste(a_clip); return; }
		if(n && !ctrl && (unsigned char)s[0] >= 0x20) text_insert(&prompt.text, &prompt.caret, s, (size_t)n);
		return;
	}

	/* everywhere */
	if(ctrl && (ks == XK_Return || ks == XK_KP_Enter)) { commit_number(focus); start_job(); return; }
	if(ctrl && (ks == XK_q || ks == XK_Q)) quit();
	if(ks == XK_F1) { help_open = 1; return; }
	if(ks == XK_F5) { set_message(&c_dim, "asking %s", server); caps_fetch(); return; }
	if(ks == XK_Escape) {
		if(job.running) cancel_job();
		else if(f->editing) f->editing = 0;
		else message[0] = 0;
		return;
	}
	if(ctrl && (ks == XK_s || ks == XK_S)) {
		if(shift) {
			char *t = tilde(outdir), *init = g_strdup_printf("%s%s", t, *t && t[strlen(t) - 1] == '/' ? "" : "/");
			prompt_open("save as", -1, init);
			g_free(init);
			g_free(t);
		} else
			save_picture(NULL);
		return;
	}
	if(ctrl && (ks == XK_o || ks == XK_O)) {
		int k = f->kind == F_REFS || f->kind == F_IMAGE ? focus : K_REFS;
		if(F[k].hidden) k = K_INIT;
		if(!F[k].hidden) {
			char *cwd = getcwd(NULL, 0), *t = tilde(cwd ? cwd : ".");
			char *init = g_strdup_printf("%s/", t);
			prompt_open(k == K_REFS ? "add reference" : k == K_INIT ? "init picture" : "mask", k, init);
			g_free(init);
			g_free(t);
			free(cwd);
		}
		return;
	}
	if(ctrl && (ks == XK_r || ks == XK_R)) { reuse_settings(); return; }
	if(ctrl && (ks == XK_i || ks == XK_I)) { if(!F[K_INIT].hidden) use_shown(K_INIT); return; }
	if(ctrl && (ks == XK_e || ks == XK_E)) { if(!F[K_REFS].hidden) use_shown(K_REFS); return; }
	if(ctrl && (ks == XK_v || ks == XK_V)) { request_paste(a_clip); return; }
	if(ctrl && (ks == XK_u || ks == XK_U)) {
		if(is_text(focus)) { buf_set(&f->text, ""); f->caret = 0; }
		return;
	}
	if(ks == XK_bracketleft && !is_text(focus) && !f->editing) { if(shown > 0) shown--, fitted = 1; return; }
	if(ks == XK_bracketright && !is_text(focus) && !f->editing) { if(shown < nhist - 1) shown++, fitted = 1; return; }
	/* zoom keys; on a number row 0, 1 and - start a number instead */
	if(!is_text(focus) && !is_number(focus) && !ctrl) {
		const Pic *p = canvas_pic();
		double cx = canvas_x() + canvas_w() / 2, cy = canvas_y() + canvas_h() / 2;
		if(ks == XK_plus || ks == XK_equal || ks == XK_KP_Add) { zoom_at(ZOOM_STEP, cx, cy); return; }
		if(ks == XK_minus || ks == XK_KP_Subtract) { zoom_at(1 / ZOOM_STEP, cx, cy); return; }
		if(ks == XK_0) { zoom_fit(); return; }
		if(ks == XK_1 && p) { zoom_at(1 / zoom, cx, cy); return; }
	}

	/* moving between rows */
	if(ks == XK_Tab || ks == XK_ISO_Left_Tab) {
		commit_number(focus);
		move_focus(ks == XK_ISO_Left_Tab || shift ? -1 : 1);
		return;
	}
	if(!is_text(focus) && (ks == XK_Up || ks == XK_Down)) {
		commit_number(focus);
		move_focus(ks == XK_Up ? -1 : 1);
		return;
	}
	if((ks == XK_Return || ks == XK_KP_Enter) && !(f->kind == F_TEXT && shift)) {
		commit_number(focus);
		if(f->kind == F_BOOL) f->v = !f->v;
		else move_focus(1);
		return;
	}

	/* text rows */
	if(is_text(focus)) {
		const char *t = buf_str(&f->text);
		if(f->caret > f->text.n) f->caret = f->text.n;
		switch(ks) {
		case XK_Return: case XK_KP_Enter: text_insert(&f->text, &f->caret, "\n", 1); return; /* Shift+Enter, F_TEXT */
		case XK_BackSpace:
			if(f->caret) {
				size_t p = utf8_prev(t, f->caret);
				text_delete(&f->text, p, f->caret);
				f->caret = p;
			}
			return;
		case XK_Delete:
			text_delete(&f->text, f->caret, utf8_next(t, f->text.n, f->caret));
			return;
		case XK_Left: f->caret = utf8_prev(t, f->caret); return;
		case XK_Right: f->caret = utf8_next(t, f->text.n, f->caret); return;
		case XK_Home: while(f->caret && t[f->caret - 1] != '\n') f->caret--; return;
		case XK_End: while(f->caret < f->text.n && t[f->caret] != '\n') f->caret++; return;
		case XK_Up: case XK_Down: {
			/* by display line, through pango */
			int line, x, idx, tr;
			double vw = panel_w - label_w - 3 * pad;
			pango_layout_set_width(wrap, (int)(vw * PANGO_SCALE));
			pango_layout_set_text(wrap, *t ? t : " ", -1);
			pango_layout_index_to_line_x(wrap, (int)f->caret, 0, &line, &x);
			if((ks == XK_Up && line == 0) || (ks == XK_Down && line >= pango_layout_get_line_count(wrap) - 1)) {
				move_focus(ks == XK_Up ? -1 : 1);
				return;
			}
			PangoLayoutLine *pl = pango_layout_get_line_readonly(wrap, line + (ks == XK_Up ? -1 : 1));
			if(pango_layout_line_x_to_index(pl, x, &idx, &tr) || 1) {
				while(tr-- > 0) idx = (int)utf8_next(t, f->text.n, (size_t)idx);
				f->caret = (size_t)idx > f->text.n ? f->text.n : (size_t)idx;
			}
			return;
		}
		}
		if(n && !ctrl && (unsigned char)s[0] >= 0x20 && s[0] != 0x7f) text_insert(&f->text, &f->caret, s, (size_t)n);
		return;
	}

	/* value rows */
	if(ks == XK_Left || ks == XK_Right) {
		commit_number(focus);
		adjust(focus, ks == XK_Left ? -1 : 1, shift);
		return;
	}
	if(ks == XK_Delete) {
		if(f->kind == F_REFS || f->kind == F_IMAGE) remove_pic(focus);
		else if(f->nan_ok) f->v = NAN;
		else if(f->kind == F_SEED) f->seed = -1;
		return;
	}
	if(f->kind == F_SEED && !f->editing && (ks == XK_r || ks == XK_x)) {
		if(ks == XK_r) f->seed = (long long)(((unsigned)rand() << 8 ^ (unsigned)rand()) & 0x7fffffff);
		else f->seed = f->seed < 0 ? 42 : -1;
		return;
	}
	if(f->kind == F_INT || f->kind == F_FLOAT || f->kind == F_SEED || f->kind == F_SIZE) {
		if(ks == XK_BackSpace && f->editing) {
			if(f->text.n) f->text.n = utf8_prev(f->text.d, f->text.n), f->text.d[f->text.n] = 0;
			return;
		}
		if((n == 1 && (isdigit((unsigned char)s[0]) || (s[0] && strchr(".-x ", s[0])))) ||
		   (f->kind == F_SIZE && !strcmp(s, "×"))) {
			if(!f->editing) {
				f->editing = 1;
				buf_set(&f->text, "");
			}
			buf_add(&f->text, s, (size_t)n);
		}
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

/* ------------------------------------------------------------------- mouse */

static void
button(XButtonEvent *e)
{
	const int ctrl = e->state & ControlMask;
	if(help_open) { help_open = 0; return; }
	if(e->x < panel_w && e->y > bar_h && e->y < win_h - bar_h) {
		int k = field_at(e->x, e->y);
		if(e->button == Button4 || e->button == Button5) {
			if(k >= 0 && !is_text(k) && F[k].kind != F_REFS && F[k].kind != F_SECTION) {
				set_focus(k);
				adjust(k, e->button == Button4 ? 1 : -1, ctrl);
			} else {
				panel_scroll += (e->button == Button4 ? -3 : 3) * row_h;
				if(panel_scroll > panel_total() - (win_h - 2 * bar_h - 2 * pad)) panel_scroll = panel_total() - (win_h - 2 * bar_h - 2 * pad);
				if(panel_scroll < 0) panel_scroll = 0;
			}
			return;
		}
		if(e->button == Button2) {
			if(k >= 0 && F[k].kind != F_SECTION) set_focus(k);
			request_paste(XA_PRIMARY);
			return;
		}
		if(k >= 0 && F[k].kind != F_SECTION && e->button == Button1) {
			set_focus(k);
			if(F[k].kind == F_BOOL) F[k].v = !F[k].v;
			else if(F[k].kind == F_CHOICE || F[k].kind == F_SIZE) {
				/* the arrows: left or right half of the value */
				double vx = pad + label_w;
				if(e->x > vx) adjust(k, e->x < vx + (panel_w - vx) / 2 ? -1 : 1, 0);
			} else if(F[k].kind == F_REFS) {
				double ty = e->y - (bar_h + pad + F[k].y - panel_scroll) - row_h;
				if(ty >= 0) F[k].cur = (int)(ty / (thumb_h + pad));
				if(F[k].cur >= F[k].npics) F[k].cur = F[k].npics ? F[k].npics - 1 : 0;
			} else if(is_text(k))
				F[k].caret = F[k].text.n;
		}
		return;
	}
	/* the history strip */
	if(nhist && e->y >= win_h - bar_h - strip_h && e->y < win_h - bar_h && e->x >= canvas_x() && e->button == Button1) {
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
	if(e->button == Button4) zoom_at(ZOOM_STEP, e->x, e->y);
	else if(e->button == Button5) zoom_at(1 / ZOOM_STEP, e->x, e->y);
	else if(e->button == Button2 || e->button == Button1) {
		drag_pan = 1, pan_x0 = e->x, pan_y0 = e->y, pan_ox0 = ox, pan_oy0 = oy;
	}
}

static void
motion(XMotionEvent *e)
{
	mx = e->x, my = e->y;
	if(drag_pan) {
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
	m = pango_context_get_metrics(pctx, fd, NULL);
	line_h = ceil((pango_font_metrics_get_ascent(m) + pango_font_metrics_get_descent(m)) / (double)PANGO_SCALE);
	char_w = pango_font_metrics_get_approximate_digit_width(m) / (double)PANGO_SCALE;
	pango_font_metrics_unref(m);
	pango_font_description_free(fd);
	if(line_h < 1) line_h = 1;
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
	read_dpi();
	setup_font();
	win_w = (int)round(dpi / 96 * 1200), win_h = (int)round(dpi / 96 * 760);
	if(win_w > DisplayWidth(dpy, DefaultScreen(dpy)) - 40) win_w = DisplayWidth(dpy, DefaultScreen(dpy)) - 40;
	if(win_h > DisplayHeight(dpy, DefaultScreen(dpy)) - 80) win_h = DisplayHeight(dpy, DefaultScreen(dpy)) - 80;
	wa.background_pixel = BlackPixel(dpy, DefaultScreen(dpy));
	wa.event_mask = ExposureMask | KeyPressMask | ButtonPressMask | ButtonReleaseMask | PointerMotionMask |
		StructureNotifyMask | FocusChangeMask | LeaveWindowMask;
	win = XCreateWindow(dpy, DefaultRootWindow(dpy), 0, 0, (unsigned)win_w, (unsigned)win_h, 0, CopyFromParent,
		InputOutput, CopyFromParent, CWBackPixel | CWEventMask, &wa);
	XSetClassHint(dpy, win, &ch);
	snprintf(title, sizeof title, "pinsel - %s", server);
	XStoreName(dpy, win, title);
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
			dnd_drop(u);
			g_free(u);
			dnd_finished(1);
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
	fputs("usage: pinsel [-s server] [-f font] [-o directory] [prompt]\n"
	      "       pinsel -R out.png [-W width] [-H height] [-d dpi] [-P picture]... [prompt]\n"
	      "  -s  host:port of a WebUI-style image server (default " DEFAULT_SERVER ")\n"
	      "  -f  font, pango style (default \"" DEFAULT_FONT "\")\n"
	      "  -o  where Ctrl+S saves (default .)\n"
	      "F1 in the window lists the keys.\n", stderr);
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
	while((c = getopt(argc, argv, "s:f:o:R:W:H:d:P:h")) != -1)
		switch(c) {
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
			dirty = 1;
			switch(ev.type) {
			case ConfigureNotify:
				if(ev.xconfigure.width != win_w || ev.xconfigure.height != win_h)
					resize(ev.xconfigure.width, ev.xconfigure.height);
				break;
			case KeyPress: key(&ev.xkey); break;
			case ButtonPress: button(&ev.xbutton); break;
			case ButtonRelease: drag_pan = 0; break;
			case MotionNotify: motion(&ev.xmotion); break;
			case LeaveNotify: mx = my = -1; break;
			case FocusIn: if(xic) XSetICFocus(xic); break;
			case FocusOut: if(xic) XUnsetICFocus(xic); break;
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
		if(job.running || dirty || (message[0] && now() - message_time < 9)) {
			pthread_mutex_lock(&lock);
			draw();
			pthread_mutex_unlock(&lock);
		}
		/* drawing may have read events into Xlib's queue: poll would not see them */
		if(XEventsQueued(dpy, QueuedAlready)) continue;
		poll(pf, 2, job.running ? 150 : *message && now() - message_time < 9 ? 500 : -1);
	}
}

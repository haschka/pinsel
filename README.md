# pinsel

**Paint with an image model in an X11 window.** pinsel shows every option a model takes as
rows on the left, the picture on the right (live while it is being made), and the session's
pictures along the bottom. It talks to a server over HTTP and nothing else:
[qi-serve](https://github.com/haschka/qi) (Qwen-Image 2.1 on a CPU),
stable-diffusion.cpp's `sd-server`, or anything else with the Stable Diffusion WebUI API.

Plain C, Xlib, cairo and pango, like nebu, veda, xfiles and ocr_tool: black, white text,
`#66ccff`, and every length a multiple of the font's line at `Xft.dpi`, so it is the same
window at 96 dpi and at 290.

```
pinsel [-s host:port] [-f font] [-o directory] [prompt]
```

## What it shows

The rows are the request. A server that answers `/qi/v1/capabilities` says what its model
takes, and pinsel shows exactly that; against any other WebUI-style server it shows the
WebUI fields and the server's own sampler and scheduler lists.

| section | rows |
|---|---|
| prompt | prompt, negative (multi-line; Shift+Enter breaks a line) |
| image | size (left/right steps it, or type `1280x720`), aspect, pixels, batch |
| sampling | steps, cfg, seed (r draws one, x makes it random), sampler, scheduler, eta, flow shift, rng, sampler rng |
| edit | references (up to the model's limit), init picture and strength, mask and invert |
| hires | hires fix, scale, steps, strength |
| more | system prompt, sampler args |

Pictures come from files (Ctrl+O with Tab completion), from xfiles or any other
drag-and-drop source, or from the session itself (Ctrl+E makes the shown picture a
reference, Ctrl+I the init picture). Imlib2 decodes them, so pinsel opens whatever feh
opens - PNG, JPEG, HEIC/HEIF, AVIF, WebP, TIFF, GIF, SVG, ... - and sends the server a
lossless PNG of the pixels, so any server that reads PNG takes any of them.

While a picture is being made the status bar counts the steps, the seconds a step and the
time left, and the canvas shows the server's preview of each step. Results keep the
request that made them: Ctrl+R puts a picture's settings back into the rows. Ctrl+S saves the
PNG as the server sent it (qi-serve writes the settings into it, as WebUI does).

## Keys

F1 in the window lists them. The ones that matter:

| | |
|---|---|
| Ctrl+Enter | paint |
| Esc | stop the painting (again: stop waiting for the server); close a prompt |
| Tab, Shift+Tab | next, previous row (Up/Down outside the prompts) |
| Left, Right | change a value (Shift: ten times) |
| Delete | a row's default; remove a picture |
| Ctrl+O | add a picture to the row (references, init, mask) |
| [ ] | previous, next picture |
| Ctrl+R / Ctrl+E / Ctrl+I | settings / reference / init picture from the shown one |
| Ctrl+S, Ctrl+Shift+S | save, save as |
| wheel, + - 0 1, middle drag | zoom, fit, 100 %, pan (the keys not on a number row, where they type) |
| F5 | ask the server again |

## Building

```sh
./autogen.sh && ./configure && make
```

Needs Xlib, cairo (with Xlib), pango, Imlib2 1.11 or newer, libcurl and json-c. A Gentoo
ebuild is `pinsel-9999.ebuild`.

## License

MIT.

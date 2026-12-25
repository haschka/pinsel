# pinsel

**Paint with an image model in an X11 window.** pinsel shows every option a model takes as
rows on the left, the picture on the right (live while it is being made), and the session's
pictures along the bottom. It talks to a server over HTTP and nothing else:
[qi-serve](https://github.com/haschka/qi) (Qwen-Image 2.1 on a CPU),
stable-diffusion.cpp's `sd-server`, or anything else with the Stable Diffusion WebUI API.

Plain C, Xlib, cairo and pango. It shares one interface with nebu, veda, xfiles and netglobe:
white DejaVu Sans Mono 8 on black with `#66ccff` for focus, every length a multiple of the
font's line at `Xft.dpi` (the same window at 96 dpi and at 290), a top bar whose accent rule
turns white when the window loses focus (as fvwm and emacs draw an inactive window), the echo
area and minibuffer at the bottom, emacs keys, `M-x`, and a neon window icon.

```
pinsel [-s host:port] [-f font] [-o directory] [-g WxH] [prompt]
```

The window opens sized by the font (at most half the screen wide and 60 % high); `-g 1600x1000`
gives it a size in pixels. `-s` is only where it starts: `C-c c` (or a click on the server's name in the top bar)
connects to another server from inside pinsel. pinsel offers the servers that answered
before; it keeps them in `~/.config/pinsel/servers`.

![pinsel: an edit with two reference pictures named in the prompt](screenshots/main.png)

*An edit with two reference pictures (made with qi as well): the prompt names them `<image1>`
and `<image2>`, highlighted, and the line under it shows which picture each name is.*

## What it shows

The rows are the request. A server that answers `/qi/v1/capabilities` says what its model
takes, and pinsel shows exactly that; against any other WebUI-style server it shows the
WebUI fields and the server's own sampler and scheduler lists.

| section | rows |
|---|---|
| prompt | prompt, negative (multi-line; C-j or S-RET breaks a line) |
| image | size (C-b / C-f steps it, or type `1280x720`), aspect, pixels, batch |
| sampling | steps, cfg, seed (r draws one, x makes it random), sampler, scheduler, eta, flow shift, rng, sampler rng |
| edit | references (up to the model's limit), init picture (the size takes its shape) and strength, mask and invert |
| hires | hires fix, scale, steps, strength |
| more | system prompt, sampler args |

Pictures come from files (C-c r, C-c i, C-c m, with completion), from xfiles or any other
drag-and-drop source, or from the session itself (C-c R makes the shown picture a reference,
C-c I the init picture). Imlib2 decodes them, so pinsel opens whatever feh opens - PNG, JPEG,
HEIC/HEIF, AVIF, WebP, TIFF, GIF, SVG, ... - and sends the server a lossless PNG of the
pixels, so any server that reads PNG takes any of them.

While a picture is being made the status bar counts the steps, the seconds a step and the
time left, and the canvas shows the server's preview of each step. Results keep the
request that made them: C-c s puts a picture's settings back into the rows. C-x C-s saves the
PNG as the server sent it (qi-serve writes the settings into it, as WebUI does).

## Reference pictures in the prompt

The model sees the pictures on the references row as `<image1>`, `<image2>`, ... in the
order of the row, and the prompt names them so:

```
Put the cat from <image1> on the sofa in <image2>
```

- `C-c 1` ... `C-c 9` type a name at the caret, and `C-c '` picks one by its file.
- Dragging a reference's thumbnail onto the prompt drops its name where you let go.
- Picture files dropped on the prompt from a file manager become references and are named
  where they fall.
- In the prompt, names show in blue, or in red when that picture is not there. A line under
  the prompt lists every reference and whether the prompt names it.
- `M-<up>` / `M-<down>` move a reference, and the names in the prompt follow. Removing a
  reference takes its name out and renumbers the rest.

## Painting a mask

![painting the mask on the init picture](screenshots/mask.png)

With an init picture, `C-c M` paints the mask on it:
- The left button paints the part to repaint, shown in red; the right button (or shift) erases.
- `[` `]` or ctrl+wheel size the brush, and `C-/` undoes a stroke.
- The wheel zooms and the middle button pans.

`C-c M` or Esc ends it, and the mask row then holds the painted mask. `C-c m` loads a mask
file instead (white is repainted).

![the painted part repainted: a black cat instead of the ginger one, the room untouched](screenshots/inpaint.png)

## Keys

The keys are emacs's, and Meta is Alt or Super (as in emacs with `x-super-keysym` set to
meta), so `M-x` is also Super-x.
- `F1` (or `C-h ?`, `C-h b`) opens a help pane beside the picture. It explains the focused row, the
  reference pictures and the mask, and lists every command with its keys.
- `M-x` runs any command by name, with completion. Every row has a command, `set-steps`,
  `set-sampler`, `toggle-hires-fix` ..., and choices complete in the minibuffer.
- `C-h k` tells what a key does, and `C-h f` what a command does.
- After a prefix key (`C-x`, `C-c`, `C-h`) the keys that may follow are listed.
- `C-x C-=` / `C-x C--` make the letters, and with them the whole window, larger or smaller.

![the help pane: the focused row, the reference pictures, the mask and every key](screenshots/help.png)

![M-x: every command and every row by name, with completion](screenshots/mx.png)

| | |
|---|---|
| C-c C-c, C-RET | paint |
| C-c C-k | stop the painting (again: stop waiting for the server) |
| C-g, ESC | quit a prefix, the minibuffer, a typed number, the mark, mask painting, the help (ESC also stops a painting) |
| C-s, C-r | search the focused text row as you type; again: the next / previous match |
| TAB, S-TAB, C-n, C-p | next, previous row (in text: line) |
| C-f, C-b (Right, Left) | in text a character; on a value row the next / previous value (M-f, M-b: ten) |
| C-a C-e M-f M-b M-< M-> | line start / end, words, start / end of the text |
| C-d, DEL, M-d, M-DEL, C-k | delete, kill; kills go to the clipboard |
| C-SPC, C-w, M-w, C-y, C-x h | mark, kill / copy the region, yank, mark the whole row |
| C-/, C-? | undo, redo (painting the mask: a stroke) |
| C-c r, C-c i, C-c m, C-x C-f | add a reference, set the init picture, load a mask, a file for the row |
| C-c 1 ... C-c 9 | name a reference in the prompt |
| C-c M | paint the mask on the init picture |
| M-p, M-n ([ ]) | previous, next picture |
| C-c s, C-c R, C-c I | settings / reference / init picture from the shown one |
| C-c n, C-c x | new seed, random seed |
| C-x C-s, C-x C-w | save, save as |
| wheel over the rows, their scroll bar, C-v, M-v | scroll the rows (the wheel changes no value) |
| wheel over the picture, + - 0 1, C-l, middle drag | zoom, fit, 100 %, pan (the keys not on a number row, where they type) |
| C-c c, a click on the server's name | connect to another server (the ones used before are offered) |
| F5 | ask the server again |
| C-x C-c | quit |

## Building

```sh
./autogen.sh && ./configure && make
```

Needs Xlib, cairo (with Xlib), pango, Imlib2 1.11 or newer, libcurl and json-c. A Gentoo
ebuild is `pinsel-9999.ebuild`.

## License

MIT.

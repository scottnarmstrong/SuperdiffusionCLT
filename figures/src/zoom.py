"""The animation at the top of the README: one particle in one flow, seen in larger and larger squares."""
import os, sys
from multiprocessing import Pool
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
from PIL import Image
from shells import psi, run, shells, spline

MAP = LinearSegmentedColormap.from_list("m", ["#6fa3e3", "#cfe0f5", "#f4f4f2", "#f6dccd", "#e59a72"])
INK, PATH, BLUE, GREY = "#191919", "#c2410c", "#2563a8", "#8a8f98"
nu, L, dt, TOP = 0.5, 11, 0.01, 8
sigma = lambda r: np.sqrt(nu**2 + np.maximum(np.log(r) / np.log(3), 0))  # nu^2 + 2 c* log r for shells of variance one
SEED_F, SEED_P = int(sys.argv[2]), int(sys.argv[3])
c = np.stack([spline(a) for a in shells(L, SEED_F)])
cache = sys.argv[1] + ".path.npy"
if not os.path.exists(cache):
    tau = lambda r: 0.0737 * r**2 / sigma(r)  # mean exit time from a square of side r, from its center
    when = np.unique(np.concatenate([np.arange(1, 3 * 6000) * max(1, int(tau(3.0**k) / dt / 6000)) for k in range(1, TOP + 1)]))
    np.save(cache, run(c, 0.0, nu, dt, 8, when, seed=1))
X = np.load(cache)[SEED_P]
M = np.maximum.accumulate(np.abs(X).max(1))


def leave(W):
    """The path up to the first exit from the square of side W."""
    i = np.searchsorted(M, W / 2)
    if i == len(M):
        sys.exit("no exit at %g" % W)
    keep = np.unique(np.linspace(0, i, 9000).astype(int))
    return np.vstack([[0, 0], X[keep[keep < i]], X[i]])


frames = 64
sides = np.geomspace(9, 3.0**TOP, frames)
P, Q, D = 420, 380, 100


def frame(W):
    fig = plt.figure(figsize=((P + Q) / D, P / D), dpi=2 * D, facecolor="white")
    ax = fig.add_axes([0, 0, P / (P + Q), 1])
    g = np.linspace(-W / 2, W / 2, 181)
    s = 0
    for n in range(L):  # shells much smaller than the picture are invisible and fade out
        a = np.clip((n - np.log(W / 30) / np.log(3)) + 0.5, 0, 1)
        if a > 0:
            s = s + a * (psi(c[: n + 1], 0.0, g, g, lo=n) - psi(c[: n + 1], 0.0, np.zeros(1), np.zeros(1), lo=n))
    s = (s - np.median(s)) / sigma(W)
    lev = np.linspace(-2.0, 2.0, 17)
    ax.contourf(g, g, np.clip(s.T, -1.99, 1.99), levels=lev, cmap=MAP)
    ax.contour(g, g, s.T, levels=lev, colors="#5c6675", linewidths=0.4, linestyles="solid")
    x = leave(W)
    ax.plot(x[:, 0], x[:, 1], color=PATH, lw=0.9, solid_joinstyle="round")
    ax.plot(0, 0, "o", ms=5, color=INK, mec="white", mew=1)
    ax.plot(*x[-1], "o", ms=6, color=PATH, mec="white", mew=1, clip_on=False)
    ax.set_xlim(-W / 2, W / 2), ax.set_ylim(-W / 2, W / 2), ax.axis("off")
    b = fig.add_axes([(P + 62) / (P + Q), 0.14, (Q - 78) / (P + Q), 0.70])
    rs = np.geomspace(1, 3.0**TOP, 300)
    b.semilogx(rs, 1 / sigma(rs), color=BLUE, lw=1.6)
    b.axhline(0, color=GREY, lw=1.2, ls=(0, (4, 3)))
    b.semilogx([W], [1 / sigma(W)], "o", ms=7, color=BLUE, mec="white", mew=1)
    b.set_xlim(1, 1e4), b.set_ylim(-0.08, 2.1)
    b.set_xlabel("side $r$ of the square", fontsize=9, color=INK, labelpad=2)
    b.set_title("strength of the flow / diffusivity", fontsize=9.5, color=INK, pad=8)
    b.tick_params(labelsize=8, colors="#555a63", which="both", length=2)
    b.minorticks_off()
    for q in ("top", "right"):
        b.spines[q].set_visible(False)
    for q in ("left", "bottom"):
        b.spines[q].set_color("#b9bdc4")
    fig.text((P + 62) / (P + Q), 0.955, "side of the square: r = {:,.0f}".format(W if W > 6000 else float("%.2g" % W)), fontsize=11, color=INK, va="center")
    fig.canvas.draw()
    im = Image.fromarray(np.asarray(fig.canvas.buffer_rgba())[..., :3]).resize((P + Q, P), Image.LANCZOS)
    plt.close(fig)
    return im


if len(sys.argv) > 4:  # a quick look at three frames
    ims = [frame(sides[i]) for i in (0, 31, 63)]
    o = Image.new("RGB", (P + Q, 3 * P)); [o.paste(q, (0, i * P)) for i, q in enumerate(ims)]; o.save(sys.argv[4]); sys.exit()
with Pool(6) as pool:
    ims = pool.map(frame, sides)
must = [INK, PATH, BLUE, GREY, "#555a63", "#8c8c8c", "#5c6675"] + [tuple(int(255 * v) for v in MAP(x)[:3]) for x in np.linspace(0, 1, 16)]
pal = Image.new("RGB", (P + Q, 3 * P + 60 * len(must)), "white")
for i, col in enumerate(must):  # colors which must be in the palette
    pal.paste(Image.new("RGB", (P + Q, 60), col), (0, 3 * P + 60 * i))
for i, j in enumerate((0, frames // 2, frames - 1)):
    pal.paste(ims[j], (0, i * P))
pal = pal.quantize(60, method=Image.Quantize.MEDIANCUT, dither=Image.Dither.NONE)
q = [im.quantize(palette=pal, dither=Image.Dither.NONE) for im in ims]
q[0].save(sys.argv[1], save_all=True, append_images=q[1:], duration=[900] + [95] * (frames - 2) + [2600], loop=0, optimize=False, disposal=1)

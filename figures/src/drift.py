"""Spreading and being carried away: pictures of the averages over all flows and in one flow (data of the critical flow: drift_data.py)."""
import io, sys
from math import erf, pi, sqrt
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image

matplotlib.rcParams.update({"font.size": 10.5, "svg.fonttype": "path", "mathtext.fontset": "cm", "svg.hashsalt": "a", "axes.edgecolor": "#b9bdc4", "xtick.color": "#555a63", "ytick.color": "#555a63", "axes.labelcolor": "#191919"})
INK, ORANGE, BLUE, GREEN, PURPLE = "#191919", "#c2410c", "#2563a8", "#2f7d4f", "#7a5195"
COLS = (ORANGE, BLUE, GREEN, PURPLE)
rng = np.random.default_rng(3)
TIMES = np.linspace(0, 40, 49)  # for the constant flow, with nu = 1/2


def walks(n, times):
    """n Brownian motions in the plane, with variance t in each coordinate."""
    return np.cumsum(rng.standard_normal((n, len(times), 2)) * np.sqrt(np.diff(times, prepend=0))[None, :, None], axis=1)


def constant(n, times, angle):
    return walks(n, times) + times[None, :, None] * np.stack([np.cos(angle), np.sin(angle)], -1).reshape(-1, 1, 2)


def layers(particles, t, dt=0.05):
    """Horizontal layers of thickness one, with the velocities 1 and -1 chosen by coin tosses, and nu = 1/2."""
    V, off = rng.choice([-1.0, 1.0], 4096), rng.random()
    z = np.zeros((particles, 2))
    for _ in range(int(t / dt)):
        z[:, 0] += dt * V[np.floor(z[:, 1] + off).astype(int) % 4096]
        z += sqrt(dt) * rng.standard_normal(z.shape)
    return z


def share_layers(t):
    """The exact share of the mean: C(u) is the probability that two points at the distance N(0, u) lie in the same layer."""
    u = np.concatenate([[0], np.geomspace(1e-6 * min(t, 1), 2 * t, 40001)])
    s = np.sqrt(np.maximum(u, 1e-300))
    C = np.array([erf(1 / (sqrt(2) * a)) for a in s]) - s * sqrt(2 / pi) * (1 - np.exp(-1 / (2 * s * s)))
    I = lambda g: ((g[1:] + g[:-1]) / 2 * np.diff(u)).sum()
    return I(np.minimum(u, 2 * t - u) * C) / (2 * I(np.where(u <= t, t - u, 0) * C) + 2 * t)


def bare(a, title, size=11):
    a.set_aspect("equal"), a.set_xticks([]), a.set_yticks([]), a.set_title(title, fontsize=size, color=INK, pad=7)


def dots(a, x, col):
    a.plot(x[:, 0], x[:, 1], ".", ms=3.2, color=col, alpha=0.7, mew=0)


def center(a, x, col):
    a.plot(*x.mean(0), "o", ms=8, color=col, mec="white", mew=1.6)


def start(a):
    a.plot(0, 0, "+", ms=9, color=INK, mew=1.4)


def gif(out, frames, draw, hold=12, colors=48):
    ims = []
    for i in range(frames):
        fig = draw(i); b = io.BytesIO(); fig.savefig(b, dpi=88, facecolor="white"); plt.close(fig)
        ims.append(Image.open(b).convert("RGB"))
    pal = Image.new("RGB", (ims[0].width, 3 * ims[0].height)); [pal.paste(ims[j], (0, k * ims[0].height)) for k, j in enumerate((0, frames // 2, frames - 1))]
    pal = pal.quantize(colors, dither=Image.Dither.NONE)
    q = [im.quantize(palette=pal, dither=Image.Dither.NONE) for im in ims]
    q[0].save(out, save_all=True, append_images=q[1:], duration=[90] * (frames - 1) + [90 * hold], loop=0, optimize=True)


def draw_constant():
    n, R = 400, 58
    one = constant(n, TIMES, rng.uniform(0, 2 * np.pi, n))
    all_ = constant(n, TIMES, np.full(n, 0.6))

    def draw(i):
        fig, ax = plt.subplots(1, 3, figsize=(10.2, 3.55), gridspec_kw={"width_ratios": [1, 1, 1]})
        for a, x, col, s in ((ax[0], one, ORANGE, "one particle in each of 400 flows"), (ax[1], all_, BLUE, "400 particles in one flow")):
            dots(a, x[:, i], col), start(a), a.set_xlim(-R, R), a.set_ylim(-R, R), bare(a, s)
        t = TIMES[: i + 1]
        ax[2].plot(TIMES, TIMES**2 + 2 * TIMES, color="#e6e8eb", lw=2), ax[2].plot(TIMES, 2 * TIMES, color="#e6e8eb", lw=2)
        ax[2].plot(t, t**2 + 2 * t, color=ORANGE, lw=2.2), ax[2].plot(t, 2 * t, color=BLUE, lw=2.2)
        ax[2].text(27, 1130, "mean square distance,\nover all flows", color=ORANGE, ha="right", va="center", fontsize=10)
        ax[2].text(39.5, 170, "variance in one flow", color=BLUE, ha="right", va="center", fontsize=10)
        ax[2].set_xlim(0, 40), ax[2].set_ylim(0, 1720), ax[2].set_xlabel("time"), ax[2].set_box_aspect(1), ax[2].set_yticks([0, 500, 1000, 1500])
        [ax[2].spines[e].set_visible(False) for e in ("top", "right")]
        fig.subplots_adjust(0.01, 0.12, 0.985, 0.91, wspace=0.14)
        return fig

    gif(sys.argv[2], len(TIMES), draw)


def draw_critical():
    d = np.load(sys.argv[3])
    t, few, many = d["t"], d["few"][:400, 0].astype(float), d["many"][0].astype(float)
    sd = np.sqrt((d["few"].astype(float) ** 2).sum(-1).mean((0, 1)) / 2)

    def draw(i):
        fig, ax = plt.subplots(1, 2, figsize=(7.4, 3.95))
        for a, x, col, s in ((ax[0], few, ORANGE, "one particle in each of 400 flows"), (ax[1], many, BLUE, "400 particles in one flow")):
            dots(a, x[:, i] / sd[i], col), start(a), center(a, x[:, i] / sd[i], col), a.set_xlim(-3.6, 3.6), a.set_ylim(-3.6, 3.6), bare(a, s)
        fig.text(0.5, 0.035, "time {:,.0f}".format(float("%.2g" % t[i])), ha="center", color=INK, fontsize=12)
        fig.subplots_adjust(0.01, 0.1, 0.99, 0.92, wspace=0.05)
        return fig

    gif(sys.argv[2], len(t), draw)


def draw_clouds():
    many = np.load(sys.argv[3])["many"][:, :, -1].astype(float)
    fig, ax = plt.subplots(1, 3, figsize=(12, 4.35))
    A = [constant(400, np.array([0.0, 40.0]), np.full(400, a))[:, 1] for a in (0.5, 1.9, 3.6, 5.2)]
    B = [layers(400, 1000) for _ in range(4)]
    for a, X, s in zip(ax, (A, B, many), ("a constant velocity", "layers", "the critical flow")):
        R = 1.02 * np.quantile(np.abs(np.concatenate(X)), 0.998)
        for x, c in zip(X, COLS):
            dots(a, x, c)
        for x, c in zip(X, COLS):
            center(a, x, c)
        start(a), a.set_xlim(-R, R), a.set_ylim(-R, R), bare(a, s, 14)
        if s == "layers":
            a.set_aspect("auto"), a.set_box_aspect(1), a.set_ylim(-110, 110)
    fig.subplots_adjust(0.006, 0.012, 0.994, 0.91, wspace=0.035)
    fig.savefig(sys.argv[2], dpi=92)


def draw_share():
    d = np.load(sys.argv[3])
    t, x = d["t"], d["few"].astype(float)
    v = x.var(1, ddof=1).sum(-1); m = (x.mean(1) ** 2).sum(-1) - v / x.shape[1]
    s, e = m.mean(0) / (m + v).mean(0), m.std(0) / sqrt(len(m)) / (m + v).mean(0)
    T = np.geomspace(1, 1e4, 60)
    fig, ax = plt.subplots(figsize=(7.4, 3.9))
    ax.semilogx(T, T / (T + 2), color=ORANGE, lw=2.2), ax.semilogx(T, [share_layers(a) for a in T], color=GREEN, lw=2.2)
    ax.fill_between(t, s - 2 * e, s + 2 * e, color=BLUE, alpha=0.18, lw=0), ax.semilogx(t, s, color=BLUE, lw=2.2)
    ax.axhline(sqrt(2) - 1, color=GREEN, lw=1, ls=(0, (4, 3)), alpha=0.7)
    ax.text(300, 0.93, "constant velocity", color=ORANGE, va="top"), ax.text(300, 0.45, "layers (limit $\\sqrt{2}-1$)", color=GREEN, va="bottom"), ax.text(300, 0.085, "critical flow", color=BLUE, va="bottom")
    ax.set_xlim(1, 1e4), ax.set_ylim(0, 1.03), ax.set_xlabel("time (logarithmic scale)"), ax.minorticks_off()
    ax.set_yticks([0, 0.25, 0.5, 0.75, 1], ["0", "25 %", "50 %", "75 %", "100 %"])
    ax.set_title("share of the mean displacement in the mean square distance", fontsize=11, color=INK, pad=9)
    [ax.spines[k].set_visible(False) for k in ("top", "right")]
    fig.savefig(sys.argv[2], bbox_inches="tight", metadata={"Date": None})
    for T_ in (1, 10, 100, 1000, 10000):
        i = np.argmin(abs(np.log(t / T_))); print("t %.0f  critical flow %.3f +- %.3f   layers %.3f" % (t[i], s[i], e[i], share_layers(t[i])))


{"constant": draw_constant, "critical": draw_critical, "clouds": draw_clouds, "share": draw_share}[sys.argv[1]]()

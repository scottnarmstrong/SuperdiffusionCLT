"""3000 particles in one flow at four times, each picture in units of the standard deviation (data: cloud_data.py)."""
import sys
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
from shells import psi, shells, spline

MAP = LinearSegmentedColormap.from_list("m", ["#8fb8ea", "#cfe0f5", "#f4f4f2", "#f6dccd", "#eeb394"])
INK, PATH = "#191919", "#c2410c"
d = np.load(sys.argv[1])
t, X, L, B = d["t"], d["x"], 9, 3.3
c = [spline(f) for f in shells(L, int(d["seed"]))]
fig, ax = plt.subplots(1, 4, figsize=(16, 4.45), facecolor="white")
for a, T in zip(ax, (2, 50, 2000, 100000)):
    i = np.argmin(abs(np.log(t / T)))
    x = X[:, i].astype(float); m = x.mean(0); s = np.sqrt(((x - m) ** 2).sum(1).mean() / 2)
    g = [m[q] + s * np.linspace(-B, B, 261) for q in (0, 1)]
    lo = max(0, int(np.ceil(np.log(2 * B * s / 30) / np.log(3))))  # the smaller shells are not visible at this size
    f = psi(c, 0.0, g[0], g[1], lo=lo); f = (f - np.median(f)) / np.sqrt(float(d["nu"]) ** 2 + lo)
    lev = np.linspace(-4, 4, 15)
    a.contourf(g[0], g[1], np.clip(f.T, -3.99, 3.99), levels=lev, cmap=MAP)
    a.plot(x[:, 0], x[:, 1], ".", ms=3.4, color="#a83200", alpha=0.75, mew=0)
    a.plot(0, 0, "o", ms=6, color=INK, mec="white", mew=1)
    a.set_xlim(g[0][0], g[0][-1]), a.set_ylim(g[1][0], g[1][-1]), a.set_aspect("equal"), a.axis("off")
    a.set_title("t = {:,.0f}".format(float("%.1g" % t[i])), fontsize=16, color=INK, pad=8)
    C = np.cov(x.T); w = np.linalg.eigvalsh(C); z = (x - m) @ np.linalg.inv(np.linalg.cholesky(C)).T
    print("t %.1f  side %.0f  shells from %d  mean/sd %.2f  ratio of variances %.2f  kurtosis %.2f" % (t[i], 2 * B * s, lo, np.sqrt((m**2).sum() / 2) / s, w[1] / w[0], ((z**2).sum(1) ** 2).mean() / 8 * 3))
fig.subplots_adjust(0.004, 0.01, 0.996, 0.9, wspace=0.03)
fig.savefig(sys.argv[2], dpi=75)

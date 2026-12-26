"""One solution near the center of a large square, at three lengths: the solution minus its value in the center, divided by the length and by the slope (data: flat_data.py)."""
import sys
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap

MAP = LinearSegmentedColormap.from_list("m", ["#8fb8ea", "#cfe0f5", "#f4f4f2", "#f6dccd", "#eeb394"])
INK = "#191919"
d = np.load(sys.argv[1])
u, h = d["u"].astype(float), int(d["cells"])
ci, cj = (int(q) * h for q in (sys.argv[3:5] if len(sys.argv) > 4 else (int(d["side"]) // 2, int(d["side"]) // 2)))
fig, ax = plt.subplots(1, 3, figsize=(14, 5.05), facecolor="white")
for a, r in zip(ax, (135, 45, 15)):
    k = r * h // 2
    v = u[ci - k : ci + k + 1, cj - k : cj + k + 1]; x = np.arange(-k, k + 1) / h
    X, Y = np.meshgrid(x, x, indexing="ij")
    A = np.stack([X.ravel(), Y.ravel(), np.ones(X.size)], 1); s = np.linalg.lstsq(A, v.ravel(), rcond=None)[0]
    e = np.sqrt(((v.ravel() - A @ s) ** 2).mean()) / v.std(); n = np.hypot(*s[:2])
    z = (v - s[2]) / (n * r)
    lev = np.linspace(-0.75, 0.75, 16)
    a.contourf(x, x, np.clip(z.T, -0.749, 0.749), levels=lev, cmap=MAP); a.contour(x, x, z.T, levels=lev, colors="#33415c", linewidths=0.9, linestyles="solid")
    q = 0.22 * r; a.annotate("", s[:2] / n * q, -s[:2] / n * q, arrowprops=dict(arrowstyle="-|>", color="#c2410c", lw=2.4, mutation_scale=22))
    a.set_title("side %d, slope %.2f" % (r, n), fontsize=16, color=INK, pad=8), a.set_aspect("equal"), a.axis("off")
    print("side", r, "slope", np.round(s[:2], 3), "size %.3f" % n, "distance to affine / size: %.3f" % e)
fig.subplots_adjust(0.004, 0.01, 0.996, 0.92, wspace=0.03)
fig.savefig(sys.argv[2], dpi=75)

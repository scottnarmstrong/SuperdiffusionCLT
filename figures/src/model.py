"""Three shells of the model and the sum of all of them, in the same square."""
import sys
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
from shells import psi, shells, spline

MAP = LinearSegmentedColormap.from_list("m", ["#8fb8ea", "#cfe0f5", "#f4f4f2", "#f6dccd", "#eeb394"])
W = 243
c = np.stack([spline(a) for a in shells(7, 7)])
g = np.linspace(40, 40 + W, 541)
one = [psi(c[: n + 1], 0.0, g, g, lo=n) for n in range(7)]
fig, ax = plt.subplots(1, 4, figsize=(16, 4.35), facecolor="white")
for a, s, t in zip(ax, (one[2], one[3], one[4], sum(one)), ("$\\mathbf{j}_2$", "$\\mathbf{j}_3$", "$\\mathbf{j}_4$", "the sum of all shells")):
    s, m = s - np.median(s), 2.8 if a is not ax[-1] else 5.2
    lev = np.linspace(-m, m, 14)
    a.contourf(g, g, np.clip(s.T, -m + 0.01, m - 0.01), levels=lev, cmap=MAP)
    if a is not ax[-1]:  # the contour lines of the sum are too rough to draw
        a.contour(g, g, s.T, levels=lev, colors="#5c6675", linewidths=0.45, linestyles="solid")
    a.set_title(t, fontsize=16, color="#191919", pad=8)
    a.set_aspect("equal"), a.axis("off")
fig.subplots_adjust(0.004, 0.01, 0.996, 0.9, wspace=0.03)
fig.savefig(sys.argv[1], dpi=75)

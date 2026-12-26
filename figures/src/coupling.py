"""The strength g(r) = 1 / sigma(r) of the newest shell, and sigma(r)^2 = nu^2 + 2 c* log r (formulas, no simulation)."""
import sys
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

matplotlib.rcParams.update({"font.size": 10.5, "svg.fonttype": "path", "mathtext.fontset": "cm", "svg.hashsalt": "a", "axes.edgecolor": "#b9bdc4", "xtick.color": "#555a63", "ytick.color": "#555a63", "axes.labelcolor": "#191919"})
cs, cols = 0.5, ("#0f3d6e", "#2563a8", "#5b8fc9", "#8fb2dc")
fig, ax = plt.subplots(1, 2, figsize=(9.6, 3.4), gridspec_kw={"wspace": 0.24})
v = np.linspace(0, 20, 600) * np.log(10)
for nu, c in zip((4, 2, 1, 0.5), cols):
    s2 = nu**2 + 2 * cs * v
    ax[0].semilogx(np.exp(v), 1 / np.sqrt(s2), color=c, lw=1.8, label="$\\nu=%g$" % nu)
    ax[1].semilogx(np.exp(v), s2, color=c, lw=1.8, label="$\\nu=%g$" % nu)
ax[0].axhline(0, color="#c2410c", lw=1.4, ls=(0, (4, 3)))
ax[0].text(1e20, 0.02, "the fixed point $g=0$", color="#c2410c", va="bottom", ha="right")
ax[0].set_ylim(-0.03, 1.05), ax[1].set_ylim(0, 66)
ax[0].set_title("strength $g=1/\\sigma$ of the newest shell", fontsize=11, color="#191919", pad=8)
ax[1].set_title("square $\\sigma^2$ of the diffusivity", fontsize=11, color="#191919", pad=8)
for a, l in zip(ax, ("upper right", "upper left")):
    a.set_xlabel("length $r$"), a.minorticks_off(), a.legend(frameon=False, fontsize=9.5, loc=l, ncols=2), a.set_xlim(1, 1e20)
    for e in ("top", "right"):
        a.spines[e].set_visible(False)
fig.savefig(sys.argv[1], bbox_inches="tight", metadata={"Date": None} if sys.argv[1].endswith("svg") else None, dpi=110)

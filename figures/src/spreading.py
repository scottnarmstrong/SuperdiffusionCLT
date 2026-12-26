"""The square of variance / 4t against log t, for three molecular diffusivities, with lines of slope c* (data: spreading_data.py)."""
import sys
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from shells import CSTAR

matplotlib.rcParams.update({"font.size": 10.5, "svg.fonttype": "path", "mathtext.fontset": "cm", "svg.hashsalt": "a", "axes.edgecolor": "#b9bdc4", "xtick.color": "#555a63", "ytick.color": "#555a63", "axes.labelcolor": "#191919"})
INK, BLUE, COLS = "#191919", "#2563a8", ("#c2410c", "#7a5195", "#2f7d4f")
fig, ax = plt.subplots(figsize=(7.6, 4.3))
for f, c in zip(sys.argv[2:], COLS):
    d = np.load(f)
    t, nu, P = d["t"], float(d["nu"]), float(d["particles"])
    v = (d["second"] - (d["mean"] ** 2).sum(-1)) * P / (P - 1) / (4 * t)
    ax.semilogx(t, (v**2).T, color=c, lw=0.7, alpha=0.35)
    ax.semilogx(t, v.mean(0) ** 2, color=c, lw=2)
    ax.semilogx(t, nu**2 + CSTAR * np.log(t), color=BLUE, lw=1.5, ls=(0, (4, 3)))
    ax.text(1.25e5, v.mean(0)[-1] ** 2 + {0.25: -0.35, 1: 0.35}.get(nu, 0), "$\\nu=%g$" % nu, color=c, va="center", fontsize=12)
    j = t > 10
    print("nu", nu, "flows", len(v), "slope of the mean, t > 10: %.3f (c* = %.3f)" % (np.polyfit(np.log(t[j]), v.mean(0)[j] ** 2, 1)[0], CSTAR), "last / line: %.2f" % (v.mean(0)[-1] ** 2 / (nu**2 + CSTAR * np.log(t[-1]))), "sd between flows %.2f" % (v.std(0, ddof=1) / v.mean(0))[j].mean())
ax.set_xlim(1, 1e5), ax.set_ylim(0, 13), ax.set_xlabel("time $t$ (logarithmic scale)"), ax.minorticks_off()
ax.set_title("(variance of the position / 4t)$^2$, in six flows for each $\\nu$", fontsize=11, color=INK, pad=8)
ax.text(1.4, 11.6, "dashed: $\\nu^2+c_\\star\\log t$", color=BLUE)
for e in ("top", "right"):
    ax.spines[e].set_visible(False)
fig.savefig(sys.argv[1], bbox_inches="tight", metadata={"Date": None} if sys.argv[1].endswith("svg") else None, dpi=110)

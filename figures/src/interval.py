"""The intervals [s_*, s] of random squares: with two shells only, and with all shells up to the size of the square (data: interval_data.py)."""
import sys
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

matplotlib.rcParams.update({"font.size": 10.5, "svg.fonttype": "path", "mathtext.fontset": "cm", "svg.hashsalt": "a", "axes.edgecolor": "#b9bdc4", "xtick.color": "#555a63", "ytick.color": "#555a63", "axes.labelcolor": "#191919"})
INK, UP, LOW, LINE = "#191919", "#c2410c", "#2563a8", "#b9bdc4"
r = np.load(sys.argv[1])["r"]
fig, ax = plt.subplots(1, 2, figsize=(9.6, 3.6), sharey=True, gridspec_kw={"wspace": 0.06})
for a, sel, t in ((ax[0], lambda m: 1, "only the shells of length 1 and 3"), (ax[1], lambda m: m, "all shells up to the side of the square")):
    for m in (1, 2, 3, 4):
        q = r[(r[:, 0] == m) & (r[:, 1] == sel(m))][:12]
        x = m + np.linspace(-0.3, 0.3, len(q))
        a.vlines(x, q[:, 3], q[:, 2], color=LINE, lw=1.6)
        a.plot(x, q[:, 2], "o", ms=4, color=UP, label="$\\mathbf{s}$" if m == 1 else None)
        a.plot(x, q[:, 3], "o", ms=4, color=LOW, label="$\\mathbf{s}_\\star$" if m == 1 else None)
    a.set_title(t, fontsize=11, color=INK, pad=8), a.set_xticks([1, 2, 3, 4]), a.set_xticklabels(["3", "9", "27", "81"]), a.set_xlabel("side of the square")
    a.tick_params(axis="x", length=0)
    for e in ("top", "right"):
        a.spines[e].set_visible(False)
ax[0].set_ylim(1, 3.6), ax[0].set_ylabel("diffusivity"), ax[0].legend(frameon=False, loc="upper right", ncols=2, fontsize=12, handletextpad=0.2)
print("largest value drawn", max(r[(r[:, 0] == m) & (r[:, 1] == L)][:12, 2].max() for m in (1, 2, 3, 4) for L in {1, m}))
fig.savefig(sys.argv[2], bbox_inches="tight", metadata={"Date": None} if sys.argv[2].endswith("svg") else None, dpi=110)

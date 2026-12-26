"""The steps of the proof and what each of them gives to the next ones (no computation)."""
import sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch

matplotlib.rcParams.update({"font.size": 11, "svg.fonttype": "path", "mathtext.fontset": "cm", "svg.hashsalt": "a"})
INK, BLUE, ORANGE, GREEN, GREY = "#191919", "#dce9f7", "#fbe6da", "#dfeee3", "#6b7280"
fig, ax = plt.subplots(figsize=(12.4, 3.45))
W, H = 2.6, 1.3


def box(x, y, col, title, text):
    ax.add_patch(FancyBboxPatch((x, y), W, H, boxstyle="round,pad=0,rounding_size=0.12", fc=col, ec="#b9bdc4", lw=1))
    ax.text(x + W / 2, y + H - 0.17, title, ha="center", va="top", color=INK, fontweight="bold", fontsize=11)
    ax.text(x + W / 2, y + H - 0.55, text, ha="center", va="top", color=INK, fontsize=10, linespacing=1.35)


def arrow(p, q, **k):
    ax.add_patch(FancyArrowPatch(p, q, arrowstyle="-|>", mutation_scale=15, color=GREY, lw=1.6, shrinkA=0, shrinkB=0, **k))


X, Y = (0, 3.25, 6.5, 9.75), (1.85, 0)
box(X[0], Y[0], ORANGE, "Step 1: matrices", "large shells hardly act\nin small cubes, if the\ndiffusivity is large")
box(X[1], Y[0], ORANGE, "Step 2: a lower bound", "$\\bar{\\mathbf{s}}_m\\geq c\\,m^{1/2}$, up to a\npower of $\\log m$")
box(X[2], Y[0], ORANGE, "Step 3: homogenization", "shells up to $3^m$ act like\n$\\bar{\\mathbf{s}}_m\\Delta$, already below $3^m$")
box(X[3], Y[0], BLUE, "Step 4: the recurrence", "$\\bar{\\mathbf{s}}_m=(2c_\\star(\\log 3)m)^{1/2}$,\nup to $C\\log^2 m$")
box(X[3], Y[1], GREEN, "Step 5: regularity", "solutions of slow growth are\nflat: Theorem D")
box(X[2], Y[1], GREEN, "Step 6: solutions", "close at every point:\nTheorems B and C")
box(X[1], Y[1], GREEN, "Step 7: the particle", "the generators converge:\nTheorem A")
h = H / 2
for i in range(3):
    arrow((X[i] + W, Y[0] + h), (X[i + 1], Y[0] + h))
for i in (3, 2):
    arrow((X[i], Y[1] + h), (X[i - 1] + W, Y[1] + h))
arrow((X[3] + W / 2, Y[0]), (X[3] + W / 2, Y[1] + H))
ax.set_xlim(-0.08, X[3] + W + 0.08), ax.set_ylim(-0.08, Y[0] + H + 0.08), ax.axis("off")
fig.subplots_adjust(0, 0, 1, 1)
fig.savefig(sys.argv[1], metadata={"Date": None} if sys.argv[1].endswith("svg") else None, dpi=100)

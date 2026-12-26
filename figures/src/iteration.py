"""One step of the iteration for the diffusivity (no computation)."""
import sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch

matplotlib.rcParams.update({"font.size": 11, "svg.fonttype": "path", "mathtext.fontset": "cm", "svg.hashsalt": "a"})
INK, BLUE, ORANGE, GREEN, GREY = "#191919", "#dce9f7", "#fbe6da", "#dfeee3", "#6b7280"
fig, ax = plt.subplots(figsize=(11.6, 2.55))
W, H, Y = 2.35, 1.2, 0.95


def box(x, col, title, text):
    ax.add_patch(FancyBboxPatch((x, Y), W, H, boxstyle="round,pad=0,rounding_size=0.12", fc=col, ec="#b9bdc4", lw=1))
    ax.text(x + W / 2, Y + H - 0.17, title, ha="center", va="top", color=INK, fontweight="bold", fontsize=11)
    ax.text(x + W / 2, Y + H - 0.56, text, ha="center", va="top", color=INK, fontsize=10.5, linespacing=1.4)


def arrow(p, q):
    ax.add_patch(FancyArrowPatch(p, q, arrowstyle="-|>", mutation_scale=15, color=GREY, lw=1.6, shrinkA=0, shrinkB=0))


X = [0, 3.1, 6.2, 9.3]
box(X[0], BLUE, "The length $3^n$", "the shells up to $n$\nact like $\\bar{\\mathbf{s}}_n\\Delta$")
box(X[1], ORANGE, "New shells", "add $h\\leq\\bar{\\mathbf{s}}_n$ shells:\nrelative size $h^{1/2}/\\bar{\\mathbf{s}}_n$")
box(X[2], GREEN, "Perturbation", "they add $c_\\star(\\log3)h/\\bar{\\mathbf{s}}_n$,\nerror $C(\\log^2n)/\\bar{\\mathbf{s}}_n$")
box(X[3], BLUE, "The length $3^{n+h}$", "the shells up to $n+h$\nact like $\\bar{\\mathbf{s}}_{n+h}\\Delta$")
for i in range(3):
    arrow((X[i] + W, Y + H / 2), (X[i + 1], Y + H / 2))
a, b = X[0] + W / 2, X[3] + W / 2
ax.plot([b, b, a], [Y, 0.45, 0.45], color=GREY, lw=1.6, solid_joinstyle="round")
arrow((a, 0.45), (a, Y))
ax.text((a + b) / 2, 0.36, "go on with $n+h$ in the place of $n$", ha="center", va="top", color=INK, fontsize=10.5)
ax.set_xlim(-0.08, X[3] + W + 0.08), ax.set_ylim(0, Y + H + 0.08), ax.axis("off")
fig.subplots_adjust(0, 0, 1, 1)
fig.savefig(sys.argv[1], metadata={"Date": None} if sys.argv[1].endswith("svg") else None, dpi=100)

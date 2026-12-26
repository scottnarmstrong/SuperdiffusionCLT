"""The mean of the stream function and the matrix s_* in 27 x 27 neighbouring squares (data: averages_data.py)."""
import sys
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
matplotlib.rcParams["mathtext.fontset"] = "cm"
from matplotlib.colors import LinearSegmentedColormap

MAP = LinearSegmentedColormap.from_list("m", ["#5b93d6", "#cfe0f5", "#f4f4f2", "#f6dccd", "#dd8a62"])
INK = "#191919"
r = np.load(sys.argv[1])["r"]
fig, ax = plt.subplots(1, 2, figsize=(9.6, 5.0), facecolor="white")
for a, q, t in zip(ax, (r[..., 0], r[..., 2]), ("average of the stream function in each square", "coarse-grained diffusivity $\\mathbf{s}_\\star$ of each square")):
    z = (q - q.mean()) / q.std()
    a.imshow(z.T, origin="lower", cmap=MAP, vmin=-2.4, vmax=2.4, interpolation="nearest")
    a.set_title(t, fontsize=12, color=INK, pad=8), a.axis("off")
fig.subplots_adjust(0.005, 0.01, 0.995, 0.92, wspace=0.05)
fig.savefig(sys.argv[2], dpi=100)

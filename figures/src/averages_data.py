"""The mean of the stream function and the matrix s_* in 27 x 27 neighbouring squares of side 9 (read by averages.py)."""
import sys
from multiprocessing import Pool
import numpy as np
from matrices import matrices, split
from shells import psi, shells, spline

NU, CELLS, SIDE, K, L = 0.5, 4, 9, 27, 6
c = [spline(f) for f in shells(L, 77)]


def row(i):
    out = []
    for j in range(K):
        x, y = (np.arange(CELLS * SIDE + 1) / CELLS + SIDE * q for q in (i, j))
        p = psi(c, 0.0, x, y)
        s, ss, _ = split(matrices(p, NU))
        out.append((p.mean(), np.trace(s) / 2, np.trace(ss) / 2))
    return out


if __name__ == "__main__":
    with Pool(5) as p:
        r = np.array(p.map(row, range(K), chunksize=1))
    np.savez(sys.argv[1], r=r, nu=NU)
    for q, name in enumerate(("mean of psi", "s", "s_*")):
        z = r[..., q] - r[..., q].mean(); print(name, "mean %.3f std %.3f" % (r[..., q].mean(), z.std()), "correlation at distance 1, 2, 4, 8:", [round(float((z[k:] * z[:-k]).mean() / 2 + (z[:, k:] * z[:, :-k]).mean() / 2) / z.var(), 2) for k in (1, 2, 4, 8)])

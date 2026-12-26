"""Coarse-grained matrices s and s_* of random squares of side 3^m: with the shells 0, 1 only, and with the shells 0, ..., m (read by interval.py)."""
import sys
from multiprocessing import Pool
import numpy as np
from matrices import matrices, split
from shells import psi, shells, spline

NU, CELLS, HOW_MANY = 1.0, {1: 16, 2: 12, 3: 6, 4: 4}, {1: 40, 2: 40, 3: 24, 4: 12}


def one(a):
    m, L, k = a
    c = [spline(f) for f in shells(L + 1, 1000 * m + k)]
    x = np.arange(CELLS[m] * 3**m + 1) / CELLS[m]
    s, ss, _ = split(matrices(psi(c, 0.0, x, x), NU, tol=1e-3))
    return m, L, np.trace(s) / 2, np.trace(ss) / 2


if __name__ == "__main__":
    jobs = [(m, L, k) for m in (4, 3, 2, 1) for L in sorted({1, m}) for k in range(HOW_MANY[m])]
    with Pool(6) as p:
        r = np.array(p.map(one, jobs, chunksize=1))
    np.savez(sys.argv[1], r=r, nu=NU)
    for m, L in sorted({(int(a), int(b)) for a, b in r[:, :2]}):
        q = r[(r[:, 0] == m) & (r[:, 1] == L)]
        print("side 3^%d, shells up to %d:  s %.3f +- %.3f   s_* %.3f +- %.3f   relative width %.3f" % (m, L, q[:, 2].mean(), q[:, 2].std(), q[:, 3].mean(), q[:, 3].std(), ((q[:, 2] - q[:, 3]) / q[:, 2:].mean(1)).mean()))

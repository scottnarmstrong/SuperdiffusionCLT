"""The critical flow, for drift.py: eight particles in each of many flows, and 400 particles in each of four flows. All start from the origin."""
import os, sys
os.environ.setdefault("OMP_NUM_THREADS", "1")
from multiprocessing import Pool
import numpy as np
from shells import lib, run, shells, spline

NU, DT, L = 0.5, 0.02, 9  # with the step 0.04 the grid of the smallest shell gives a small false mean velocity
WHEN = np.unique(np.round(np.geomspace(1, 1e4, 49) / DT).astype(int))


def flow(a):
    env, seed, particles = a
    c = np.stack([spline(f) for f in shells(L, env)])
    return run(c, 0.0, NU, DT, particles, WHEN, seed=seed).astype(np.float32)


if __name__ == "__main__":
    lib()  # compile once
    with Pool(int(sys.argv[2])) as p:
        few = p.map(flow, [(5000 + i, 5000 + i, 8) for i in range(600)], chunksize=2)
        parts = p.map(flow, [(9000 + i, 100 * i + j + 1, 50) for i in range(4) for j in range(8)], chunksize=1)
    many = np.array(parts).reshape(4, 400, len(WHEN), 2)
    np.savez_compressed(sys.argv[1], t=WHEN * DT, few=np.array(few), many=many, nu=NU)

"""Many particles in one flow, all from the origin; writes their positions at four times (read by cloud.py)."""
import sys
import numpy as np
from shells import run, shells, spline

nu, dt, L, particles, seed = 0.5, 0.04, 9, 3000, int(sys.argv[2])
c = np.stack([spline(f) for f in shells(L, seed)])
when = np.round(np.geomspace(1, 1e5, 61)[[4, 20, 40, 60]] / dt).astype(int)
x = run(c, 0.0, nu, dt, particles, when, seed=5)
np.savez_compressed(sys.argv[1], t=when * dt, x=x.astype(np.float32), nu=nu, seed=seed)

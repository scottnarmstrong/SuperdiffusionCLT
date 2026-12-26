"""Mean and second moment of the displacement in six fixed flows, for one molecular diffusivity; writes an .npz file (read by spreading.py)."""
import sys
import numpy as np
from shells import run, shells, spline

out, nu, dt = sys.argv[1], float(sys.argv[2]), float(sys.argv[3])
L, particles = 9, 250
when = np.unique(np.round(np.geomspace(1, 1e5, 41) / dt).astype(int))
m1, m2 = [], []
for env in range(6):
    c = np.stack([spline(f) for f in shells(L, 300 + env)])
    x = run(c, 0.0, nu, dt, particles, when, seed=env + 1)
    m1.append(x.mean(0)); m2.append((x**2).sum(-1).mean(0))
    np.savez(out, t=when * dt, mean=np.array(m1), second=np.array(m2), nu=nu, particles=particles)

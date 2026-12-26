"""One solution in a large square with the boundary values x_1 (read by flat.py): finite elements, BiCGStab with the Laplacian as preconditioner."""
import sys
import numpy as np
from matrices import J, div, grad, poisson
from shells import psi, shells, spline

M, CELLS, NU, SEED = 5, 3, 1.0, int(sys.argv[2])
n = CELLS * 3**M
c = [spline(f) for f in shells(M + 1, SEED)]
x = np.arange(n + 1) / CELLS
p = psi(c, 0.0, x, x)
a, b, e, d = p[:-1, :-1], p[1:, :-1], p[:-1, 1:], p[1:, 1:]
k = np.stack([(a + b + d) / 3, (a + e + d) / 3])
A = lambda g: div(NU * g + k * J(g))
scale = np.sqrt(NU**2 + len(c))
P = lambda r: poisson(r) / (2 * scale)
e1 = np.zeros((2, 2, n, n)); e1[0] = 1.0
r = -A(e1); u = np.zeros_like(r); r0 = r.copy(); rho = al = om = 1.0; v = q = np.zeros_like(r); b0 = np.sqrt((r * P(r)).sum())
for it in range(600):
    new = (r0 * r).sum(); q = r + new / rho * al / om * (q - om * v); rho = new
    y = P(q); v = A(grad(y)); al = rho / (r0 * v).sum(); s = r - al * v
    z = P(s); t = A(grad(z)); om = (t * s).sum() / (t * t).sum()
    u += al * y + om * z; r = s - om * t
    err = np.sqrt((r * P(r)).sum()) / b0
    if it % 20 == 0:
        print(it, err, flush=True)
    if err < 1e-5:
        break
print("iterations", it, "error", err)
g = e1 + grad(u)
print("energy: %.3f" % (NU * (g**2).sum(0).mean()), " maximum principle:", (u + np.arange(n + 1)[:, None]).min() / n, (u + np.arange(n + 1)[:, None]).max() / n)
np.savez_compressed(sys.argv[1], u=((u + np.arange(n + 1)[:, None]) / CELLS).astype(np.float32), cells=CELLS, side=3**M, nu=NU)

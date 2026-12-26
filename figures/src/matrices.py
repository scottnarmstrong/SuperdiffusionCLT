"""The coarse-grained matrices s and s_* of squares, for the operator div (nu + psi J) grad, from their variational formula.

(p, q).A(p, q) is the minimum of the mean of nu |P|^2 + |Q - psi J P|^2 / nu over P = p + grad u and Q = q + J grad f, where u and f vanish
on the boundary, and A = (s + k^t k / s_*, -k^t / s_*; -k / s_*, 1 / s_*). Linear finite elements, so s is computed from above and s_* from below."""
import numpy as np

J = lambda v: np.stack([-v[1], v[0]])


def grad(u):
    """Gradients on the two triangles of each cell (grid spacing one); u has shape (..., n+1, n+1)."""
    a, b, c, d = u[..., :-1, :-1], u[..., 1:, :-1], u[..., :-1, 1:], u[..., 1:, 1:]
    return np.stack([np.stack([b - a, d - c]), np.stack([d - b, c - a])])  # (component, triangle, ..., n, n)


def div(g):
    """The transpose of grad, at the interior points."""
    n = g.shape[-1]
    r = np.zeros(g.shape[2:-2] + (n + 1, n + 1))
    (x0, x1), (y0, y1) = g
    r[..., :-1, :-1] += -x0 - y1; r[..., 1:, :-1] += x0 - y0; r[..., :-1, 1:] += -x1 + y1; r[..., 1:, 1:] += x1 + y0
    r[..., 0, :] = r[..., -1, :] = r[..., :, 0] = r[..., :, -1] = 0
    return r


def poisson(r):
    """The inverse of div grad / 2 (the five-point Laplacian with a minus sign) by sine transforms."""
    n = r.shape[-1] - 1

    def dst(a):
        for _ in range(2):
            e = np.zeros(a.shape[:-1] + (2 * n,)); e[..., :n + 1] = a; e[..., n + 1:] = -a[..., 1:n][..., ::-1]
            a = np.swapaxes(-np.fft.rfft(e).imag, -1, -2)
        return a

    l = 2 - 2 * np.cos(np.pi * np.arange(n + 1) / n); l = l[:, None] + l; l[0, 0] = 1
    return dst(dst(r) / l) / (4 * n * n)


def matrices(psi, nu, tol=1e-5):
    """psi: values at the (n+1)^2 grid points. Returns the 4 x 4 matrix A."""
    n = psi.shape[0] - 1
    a, b, c, d = psi[:-1, :-1], psi[1:, :-1], psi[:-1, 1:], psi[1:, 1:]
    k = np.stack([(a + b + d) / 3, (a + c + d) / 3])  # triangles (a, b, d) and (a, d, c)
    # gradients of the triangles (a, b, d): (b - a, d - b), and (a, d, c): (d - c, c - a)
    k = k[:, None]
    m2 = nu + (k**2).mean() / nu
    e = np.eye(4)
    P0, Q0 = e[:2][:, None, :, None, None] * np.ones((1, 2, 1, n, n)), e[2:][:, None, :, None, None] * np.ones((1, 2, 1, n, n))

    def flux(P, Q):
        F = (Q - k * J(P)) / nu
        return nu * P + k * J(F), F  # derivatives of the energy in P and in Q; J^t = -J

    apply = lambda u, f: (lambda A, B: np.stack([div(A), div(-J(B))]))(*flux(grad(u), J(grad(f))))
    b0 = (lambda A, B: -np.stack([div(A), div(-J(B))]))(*flux(P0, Q0))
    pre = lambda r: np.stack([poisson(r[0]) / m2, poisson(r[1]) * nu]) / 2
    dot = lambda x, y: (x * y).sum((0, 2, 3))[None, :, None, None]
    x, r = np.zeros_like(b0), b0
    z = pre(r); p = z; rz = dot(r, z); r0 = rz.copy()
    for it in range(2000):
        if not r0.min() > 0:  # constant coefficients: nothing to solve
            break
        Ap = apply(p[0], p[1]); al = rz / dot(p, Ap)
        x = x + al * p; r = r - al * Ap
        z = pre(r); new = dot(r, z)
        if (new / r0).max() < tol**2:
            break
        p = z + new / rz * p; rz = new
    P, Q = P0 + grad(x[0]), Q0 + J(grad(x[1]))
    A, B = flux(P, Q)
    return np.einsum("ctiab,ctjab->ij", P, A) / (2 * n * n) + np.einsum("ctiab,ctjab->ij", Q, B) / (2 * n * n)


def split(A):
    """(s, s_*, k) from A."""
    ss = np.linalg.inv(A[2:, 2:]); k = -ss @ A[2:, :2]
    return A[:2, :2] - k.T @ np.linalg.inv(ss) @ k, ss, k


if __name__ == "__main__":  # tests: constant stream function; a layered one, for which s is known
    n = 32
    s, ss, k = split(matrices(np.full((n + 1, n + 1), 2.0), 0.5)); print(np.round(s, 6), np.round(ss, 6), np.round(k, 6))
    rng = np.random.default_rng(0); y = np.fft.irfft2(np.fft.rfft2(rng.standard_normal((n + 1, n + 1))) * np.exp(-0.5 * (np.fft.fftfreq(n + 1)[:, None]**2 + np.fft.rfftfreq(n + 1)**2) * 400), (n + 1, n + 1)); y /= y.std()
    A = matrices(3 * y, 1.0); B = matrices(3 * y + 5, 1.0); print("asymmetry", abs(A - A.T).max(), "gauge", [np.abs(p - q).max() for p, q in zip(split(A)[:2], split(B)[:2])], np.round(split(B)[2] - split(A)[2], 4)); print([np.round(q, 3) for q in split(A)])
    print("order s_* <= s:", np.linalg.eigvalsh(split(A)[0] - split(A)[1]))

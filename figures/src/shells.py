"""The model in two dimensions: independent shells g_n(x / 3^n) 3^(gamma n), and particles in the flow of their sum (shells.c)."""
import ctypes, os, subprocess
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
N, H = 1024, 8  # grid of one shell, cells per unit length


def bump():
    """A smooth radial kernel with support of radius 0.7, so that a shell has a finite range of dependence."""
    x = np.fft.fftfreq(N) * N / H
    r2 = (x[:, None] ** 2 + x[None, :] ** 2) / 0.49
    return np.where(r2 < 1, (1 - np.minimum(r2, 1)) ** 3, 0)


def shells(L, seed):
    """L independent stationary fields with variance one."""
    g = np.random.default_rng(seed)
    b = bump()
    B = np.fft.rfft2(b / np.sqrt((b**2).sum()))
    return np.stack([np.fft.irfft2(np.fft.rfft2(g.standard_normal((N, N))) * B, (N, N)) for _ in range(L)])


def spline(f):
    d = (4 + 2 * np.cos(np.fft.fftfreq(N) * 2 * np.pi)) / 6
    return np.ascontiguousarray(np.fft.ifft2(np.fft.fft2(f) / (d[:, None] * d[None, :])).real.astype(np.float32))


def basis(x):
    """Rows of the values of the periodic cubic B-splines at the points x (in cells), as (indices, weights)."""
    i = np.floor(x).astype(int)
    t = x - i
    w = np.stack([(1 - t) ** 3, 4 - 6 * t**2 + 3 * t**3, 4 - 6 * (1 - t) ** 2 + 3 * (1 - t) ** 3, t**3]) / 6
    return (i + np.arange(-1, 3)[:, None]) % N, w


def psi(c, gamma, x, y, lo=0):
    """The stream function at the points (x_i, y_j), from the spline coefficients c, without the shells below lo."""
    s = 0
    for n in range(lo, len(c)):
        (i, u), (j, v) = basis(x * H / 3.0**n), basis(y * H / 3.0**n)
        s = s + 3 ** (gamma * n) * sum(u[a][:, None] * v[b][None, :] * c[n][i[a]][:, j[b]] for a in range(4) for b in range(4))
    return s


CSTAR = 1 / (2 * np.log(3))  # for shells of variance one: E|grad Lap^-1 div(j e)|^2 = 1/2 by isotropy, and this is c* log 3


def lib():
    so = os.path.join(os.environ.get("TMPDIR", "/tmp"), "shells_%d.so" % os.getuid())
    if not os.path.exists(so) or os.path.getmtime(so) < os.path.getmtime(HERE + "/shells.c"):
        subprocess.run(["gcc", "-O3", "-march=native", "-ffast-math", "-fopenmp", "-shared", "-fPIC", HERE + "/shells.c", "-o", so, "-lm"], check=True)
    return ctypes.CDLL(so)


def run(c, gamma, nu, dt, np_, when, seed=1, start=(0.0, 0.0)):
    when = np.asarray(when, np.int64)
    out = np.empty((np_, len(when), 2))
    P = lambda a, t: a.ctypes.data_as(ctypes.POINTER(t))
    D, G = ctypes.c_double, ctypes.c_long
    lib().run(P(c, ctypes.c_float), G(N), D(H), len(c), D(gamma), D(nu), D(dt), G(np_), D(start[0]), D(start[1]), P(when, G), G(len(when)), ctypes.c_uint64(seed), P(out, D))
    return out

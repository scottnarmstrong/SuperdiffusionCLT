/* Particles in a planar random flow which is a sum of shells: psi(x) = sum_n 3^(gamma n) g_n(x / 3^n), n = 0..L-1.
   Each g_n is a periodic field on an N x N grid with H cells per unit length, interpolated by a cubic B-spline.
   The velocity of shell n varies on the length 3^n, so it is renewed only every 2^n steps. */
#include <math.h>
#include <stdint.h>
typedef struct { uint64_t s; } rng;
static inline double U(rng *r) { r->s ^= r->s << 13; r->s ^= r->s >> 7; r->s ^= r->s << 17; return ((r->s >> 11) + 0.5) / 9007199254740992.0; }
/* a step of the random walk: independent signs, which after a few steps cannot be distinguished from Gaussian steps */
static inline void signs(rng *r, double *a, double *b) { U(r); *a = (r->s >> 40 & 1) ? 1 : -1; *b = (r->s >> 50 & 1) ? 1 : -1; }
static inline void w(float t, float *b, float *d) {
  float s = 1 - t;
  b[0] = s * s * s / 6; b[1] = (4 - 6 * t * t + 3 * t * t * t) / 6; b[2] = (4 - 6 * s * s + 3 * s * s * s) / 6; b[3] = t * t * t / 6;
  d[0] = -s * s / 2; d[1] = (-4 * t + 3 * t * t) / 2; d[2] = (4 * s - 3 * s * s) / 2; d[3] = t * t / 2;
}
/* N is a power of two; coordinates in cells */
static inline void grad(const float *c, long N, double x, double y, double *px, double *py) {
  double fx = floor(x), fy = floor(y); float bx[4], dx[4], by[4], dy[4], gx = 0, gy = 0;
  long i0 = (long)fx, j0 = (long)fy, M = N - 1; w((float)(x - fx), bx, dx); w((float)(y - fy), by, dy);
  for (int a = 0; a < 4; a++) {
    const float *row = c + ((i0 + a - 1) & M) * N; float r = 0, q = 0;
    for (int b = 0; b < 4; b++) { float v = row[(j0 + b - 1) & M]; r += v * by[b]; q += v * dy[b]; }
    gx += dx[a] * r; gy += bx[a] * q;
  }
  *px = gx; *py = gy;
}
/* np particles start at (x0, y0); positions are written after the steps when[0] < when[1] < ... (nout of them) */
void run(const float *c, long N, double H, int L, double gamma, double nu, double dt, long np, double x0, double y0,
         const long *when, long nout, uint64_t seed, double *out) {
#pragma omp parallel for schedule(dynamic, 4)
  for (long p = 0; p < np; p++) {
    rng r = {(88172645463325252ULL ^ (seed * 1000003ULL + 7919ULL * (uint64_t)(p + 1))) * 2654435761ULL}; for (int k = 0; k < 20; k++) U(&r);
    double X = x0, Y = y0, s = sqrt(2 * nu * dt), a, b, vx[16] = {0}, vy[16] = {0}, inv[16], amp[16], VX = 0, VY = 0;
    for (int n = 0; n < L; n++) { inv[n] = H * pow(3, -n); amp[n] = pow(3, gamma * n) * inv[n]; }
    long k = 0;
    for (long o = 0; o < nout; o++) {
      for (; k < when[o]; k++) {
        for (int n = 0; n < L && !(k & ((1L << n) - 1)); n++) {
          double gx, gy; grad(c + (long)n * N * N, N, X * inv[n], Y * inv[n], &gx, &gy);
          VX += amp[n] * gy - vx[n]; VY += -amp[n] * gx - vy[n]; vx[n] = amp[n] * gy; vy[n] = -amp[n] * gx;
        }
        signs(&r, &a, &b); X += dt * VX + s * a; Y += dt * VY + s * b;
      }
      out[2 * (p * nout + o)] = X; out[2 * (p * nout + o) + 1] = Y;
    }
  }
}

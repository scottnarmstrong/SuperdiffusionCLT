# The theorems

[Overview](../README.md) · [← Step 7](7-particle.md)

These are the statements of the paper. The formalization proves them with two small differences. There the shells have continuous second derivatives, and the process is described by its generator.

## The assumptions

The dimension is $d\geq2$. The shells $\mathbf j_0,\mathbf j_1,\mathbf j_2,\ldots$ are stationary random fields on $\mathbb R^d$ whose values are antisymmetric matrices. We write $\square_n$ for the cube with center zero and side $3^n$.

- **(J1)** In regions whose distance is at least $\sqrt d 3^n$, the restrictions of $\mathbf j_n$ are independent.
- **(J2)** The shells are independent of each other.
- **(J3)** The shells have locally Lipschitz first derivatives, and for all $t\geq1$ the sum of the maxima of $|\mathbf j_n|$, $\sqrt d 3^n|\nabla\mathbf j_n|$ and $d 3^{2n}|\nabla^2\mathbf j_n|$ on $\square_n$ is larger than $t$ with a probability of at most $\exp(-t^2)$.
- **(J4)** The joint law of the shells does not change under the symmetries of the cube, which act on the points and on the matrices. It also does not change if all the shells are replaced by their negatives.
- **(J5)** There are constants $c_\star \gt 0$ and $\breve A \gt 0$ such that for all $n \lt m$ and every unit vector $e$,

$$\Big|\mathbb E\Big[\Big|\nabla\Delta^{-1}\nabla\cdot\sum_{l=n+1}^m\mathbf j_le\Big|^2(0)\Big]-c_\star(\log3)(m-n)\Big|\leq\breve A .$$

The stream matrix is $\mathbf k=\sum_n\mathbf j_n$. The sum does not converge, but the differences $\mathbf k(x)-\mathbf k(y)$ do, and only these matter. The process $X_t$ is the diffusion with the generator $\nabla\cdot(\nu\mathrm I+\mathbf k)\nabla$, where $0\lt\nu\leq1$. We write $\mathbb P$ and $\mathbb E$ for the probability and the mean over the flows, and $\mathbf E$ for the mean over the paths which start from the origin, in a given flow. We write $(u)_B$ for the average of $u$ over $B$, and

$$\Vert u\Vert_{\underline L^2(B)}=\big(\text{mean of }|u|^2\text{ over }B\big)^{1/2} .$$

All constants $C$ depend on $d$, $\nu$, $c_\star$, $\breve A$ and on the exponents in the statement. In Theorem B they also depend on the domain.

## Theorem A (the particle)

For almost every flow and every starting point, as $\varepsilon\to0$,

$$|\log\varepsilon^2|^{-1/4} \varepsilon X_{t/\varepsilon^2}\quad\text{converges in law to}\quad\big(2c_\star^{1/2}\big)^{1/2} W_t ,$$

where $W$ is a standard Brownian motion on $\mathbb R^d$. The convergence is in law on the space of continuous paths, with locally uniform convergence.

Moreover, let the particle start from the origin, and let $0\lt\delta\lt\frac14$ and $0\lt\beta\lt4\delta$. For $t\geq10$ let

$$\mathcal D(t)=\Big|\frac1t\mathbf E\big[|X_t|^2\big]-2d c_\star^{1/2}(\log t)^{1/2}\Big|+\frac1t\big|\mathbf E[X_t]\big|^2 .$$

Then

$$\mathbb P\big[\mathcal D(t) \gt C(\log t)^{1/4+\delta}\big]\leq C\exp\big(-C^{-1}(\log t)^\beta\big) ,$$

and for every $p\geq1$, with $C$ depending also on $p$,

$$\mathbb E\big[\mathcal D(t)^p\big]^{1/p}\leq C(\log t)^{1/4+\delta} .$$

The variance in a given flow is the difference of $\mathbf E[|X_t|^2]$ and $|\mathbf E[X_t]|^2$. So it is also equal to $2dc_\star^{1/2}t(\log t)^{1/2}$, up to an error which is smaller by the factor $(\log t)^{-1/4+\delta}$. The page [Second moment and superdiffusion](second-moment-and-variance.md) explains why this is important.

## Theorem B (the generator)

Let $\alpha,\beta\in(0,1]$ with $\beta+2\alpha\lt1$, and let $U$ be a bounded domain with a smooth boundary. There is a random variable $\mathcal Z$ with

$$\mathbb P[\mathcal Z\geq\xi]\leq C\exp\big(-C^{-1}(\log\xi)^\beta\big)\qquad\text{for all }\xi\geq1 ,$$

such that the following holds for all $0\lt\varepsilon\leq\frac12$ with $\varepsilon^{-1}\geq\mathcal Z$. Let $f$ be bounded, let $g$ be Lipschitz, and let $\mathbf k^\varepsilon(x)=\mathbf k(x/\varepsilon)$. Let $u^\varepsilon$ and $\bar u$ be the solutions of

$$-(2c_\star|\log\varepsilon|)^{-1/2}\nabla\cdot(\nu\mathrm I+\mathbf k^\varepsilon)\nabla u^\varepsilon=f ,\qquad-\Delta\bar u=f\qquad\text{in }U ,$$

both with the boundary values $g$. Then

$$\sup_U|u^\varepsilon-\bar u|+\big\Vert\nabla u^\varepsilon-\nabla\bar u\big\Vert_{H^{-1}(U)}+\Big\Vert\frac{\nu\mathrm I+\mathbf k^\varepsilon-(\mathbf k^\varepsilon)_U}{(2c_\star|\log\varepsilon|)^{1/2}}\nabla u^\varepsilon-\nabla\bar u\Big\Vert_{H^{-1}(U)}\leq C|\log\varepsilon|^{-\alpha}\Big(\sup_U|\nabla g|+\sup_U|f|\Big) .$$

The second and the third term say that the averages of the gradients and of the fluxes converge. In general the gradients themselves do not converge, because they oscillate.

## Theorem C (Hölder regularity)

Let $\beta,\gamma\in(0,1)$. There is a random length $\mathcal X\geq2$ with

$$\mathbb P[\mathcal X \gt r]\leq C\exp\big(-C^{-1}(\log r)^\beta\big)\qquad\text{for all }r\geq2 ,$$

such that the following statements hold. Let $B_r$ be the ball of radius $r$ with center zero.

1. For almost every flow, if $\nabla\cdot(\nu\mathrm I+\mathbf k)\nabla u=0$ in the whole space and

$$\liminf_{r\to\infty}r^{-\gamma}\Vert u\Vert_{\underline L^2(B_r)}=0 ,$$

   then $u$ is constant.

2. If $R\geq\mathcal X$, $f$ is bounded and $-\nabla\cdot(\nu\mathrm I+\mathbf k)\nabla u=f$ in the ball $B_R$, then for all $r$ with $\mathcal X\leq r\leq R/2$,

$$\sup_{B_r}\big|u-(u)_{B_r}\big|\leq C\Big(\frac rR\Big)^\gamma\Big(\big\Vert u-(u)_{B_R}\big\Vert_{\underline L^2(B_R)}+(\log R)^{-1/2}R^2\sup_{B_R}|f|\Big) .$$

The factor $(\log R)^{-1/2}$ is one over the diffusivity at the length $R$, up to a constant. The estimate is false for $\gamma=1$.

## Theorem D (solutions close to affine functions)

Let $\beta,\gamma\in(0,1)$ and $0\lt\alpha\lt\frac12(1-\beta)$. Let $\mathcal A_{1+\gamma}$ be the space of the solutions of $\nabla\cdot(\nu\mathrm I+\mathbf k)\nabla u=0$ in the whole space with

$$\limsup_{r\to\infty}r^{-(1+\gamma)}\Vert u\Vert_{\underline L^2(B_r)}\lt\infty .$$

There is a random length $\mathcal X\geq2$ with the same bound as in Theorem C, such that the following statements hold.

1. For almost every flow, the space $\mathcal A_{1+\gamma}$ has dimension $1+d$ and does not depend on $\gamma$.

2. For every $\varphi$ in $\mathcal A_{1+\gamma}$ and every $r\geq\mathcal X$ there is a vector $e$ with

$$\big\Vert\varphi-e\cdot x-(\varphi)_{B_r}\big\Vert_{\underline L^2(B_r)}\leq C(\log r)^{-\alpha}\Vert\varphi\Vert_{\underline L^2(B_r)} .$$

   The vector $e$ depends on $r$.

3. Let $R\geq\mathcal X$ and let $u$ be a solution of $\nabla\cdot(\nu\mathrm I+\mathbf k)\nabla u=0$ in $B_R$. There is a $\varphi$ in $\mathcal A_{1+\gamma}$ such that for all $r$ with $\mathcal X\leq r\lt R$,

$$\Vert\nabla u-\nabla\varphi\Vert_{\underline L^2(B_r)}\leq C\Big(\frac rR\Big)^\gamma\Vert\nabla u\Vert_{\underline L^2(B_R)} .$$

For the Laplacian these are the properties of affine functions and of the Taylor expansion of the first order.

## Theorem 5.1 (the diffusivity)

Let $\bar{\mathbf s}_ m$ be the diffusivity at large lengths of the operator $\nabla\cdot(\nu\mathrm I+\mathbf j_0+\cdots+\mathbf j_m)\nabla$. There are a constant $C$, which depends only on $d$, and a number $M$, which depends on $d$, $c_\star$, $\nu$ and $\breve A$, such that for all $m\geq M$

$$\Big|\bar{\mathbf s}_m-\big(2c_\star(\log3)m\big)^{1/2}\Big|\leq\frac C{c_\star}\big(\log^2m+\breve A\big) .$$

## In Lean

| Result | File |
|---|---|
| Theorem A | [`TheoremA.lean`](../SuperdiffusionCLT/Frozen/Section8/TheoremA.lean) |
| Theorem B | [`Superdiffusivity.lean`](../SuperdiffusionCLT/Frozen/Section7/Superdiffusivity.lean) |
| Theorem C | [`LargeScaleHolder.lean`](../SuperdiffusionCLT/Frozen/Section7/LargeScaleHolder.lean) |
| Theorem D | [`C1Beta.lean`](../SuperdiffusionCLT/Frozen/Section6/C1Beta.lean) |
| Theorem 5.1 | [`SigmaBarSharpBounds.lean`](../SuperdiffusionCLT/Frozen/Section5/SigmaBarSharpBounds.lean) |
| (J1) to (J5) | [`Frozen/Assumptions`](../SuperdiffusionCLT/Frozen/Assumptions) |

There are models which satisfy all the assumptions. In Lean this is proved for a [Gaussian model](../SuperdiffusionCLT/Assumptions/ShellLaw/Model/AllShellLaws.lean). In the paper it is shown for the log-correlated Gaussian fields, after multiplication with a constant (Appendix A).

---

[← Step 7](7-particle.md) · [Overview](../README.md)

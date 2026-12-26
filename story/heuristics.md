# The argument

[Overview](../README.md) · [Step 1 →](1-coarse-grained-matrices.md)

This page contains the computation behind the formula

$$\sigma(r)=\big(\nu^2+2c_\star\log r\big)^{1/2} ,$$

with the constants. It is the renormalization group argument of the physicists, written for the operator $\nabla\cdot(\nu\mathrm I+\mathbf k)\nabla$ and not for the particle.

## Two approximations

Let $\mathbf k=\mathbf j_0+\mathbf j_1+\cdots$ be the sum of the shells, and fix a length $3^n$.

- **Larger shells are almost constant.** In a cube which is much smaller than $3^n$, the shell $\mathbf j_n$ is nearly a constant antisymmetric matrix. Such a matrix has no effect on the equation, because $\nabla\cdot(\mathbf h\nabla u)=0$ if $\mathbf h$ is constant and antisymmetric. So in small cubes we may forget the large shells.
- **Smaller shells average out.** The operator with the shells up to $n$ only has a finite range of dependence of order $3^n$. By the theory of homogenization, in cubes which are much larger than $3^n$ it acts like a constant multiple of the Laplacian, $\sigma_n\Delta$. That it is a multiple of the Laplacian follows from the symmetry assumption.

If we use both at the same length, then we may replace all the shells up to $n$ by the number $\sigma_n$ and keep the larger ones:

$$\nabla\cdot\Big(\nu\mathrm I+\sum_{k\geq0}\mathbf j_k\Big)\nabla\quad\text{acts like}\quad\nabla\cdot\Big(\sigma_n\mathrm I+\sum_{k \gt n}\mathbf j_k\Big)\nabla .$$

The scales near $3^n$ are neither much larger nor much smaller, and here the argument is not rigorous.

## One more shell

Suppose that the shells up to $n-1$ act together like $\sigma\Delta$. Add the shell $\mathbf j=\mathbf j_n$, an antisymmetric matrix field with mean zero. What is the effective diffusivity of $\sigma\mathrm I+\mathbf j$?

Fix a unit vector $e$, and let the solution have the mean slope $e$. We write it as $e\cdot x+w$. Then

$$-\sigma\Delta w=\nabla\cdot(\mathbf je)+\nabla\cdot(\mathbf j\nabla w) .$$

If $\mathbf j$ is small compared with $\sigma$, then we may forget the last term. The energy of the solution is

$$\sigma \text{mean}|e+\nabla w|^2=\sigma+\sigma \text{mean}|\nabla w|^2=\sigma+\frac1\sigma \text{mean}\big|\nabla\Delta^{-1}\nabla\cdot(\mathbf je)\big|^2 .$$

There is no term of the first order in $\mathbf j$, because $\mathbf j$ is antisymmetric. The effect of a shell is quadratic, and it is always an *increase*. This is why an incompressible flow can only help a particle to spread.

Here $\nabla\Delta^{-1}\nabla\cdot F$ is the gradient part of a vector field $F$. If all shells are equally strong, then the number $c_\star$ is defined by $\text{mean}|\nabla\Delta^{-1}\nabla\cdot(\mathbf j_ne)|^2=c_\star\log3$. In the paper this is assumed only for sums of many shells, up to a bounded error, so that $c_\star\log3$ is what one shell adds on average. So

$$\sigma_n=\sigma_{n-1}+\frac{(\log3) c_\star}{\sigma_{n-1}} .$$

In the plane $\mathbf j_n$ is given by one function $\psi_n$. If its law is isotropic, then $c_\star\log3$ is one half of the variance of $\psi_n$. The mollified Gaussian free field has $c_\star=\frac1{4\pi}$. Its version in dimension $d$ has

$$c_\star=\frac{(d-1) 2^{1-d}}{d \pi^{d/2} \Gamma(d/2)} ,$$

where the entries of $\mathbf k$ above the diagonal are independent log-correlated Gaussian fields.

## All shells

We square both sides and drop the term of higher order. Each shell adds the same amount:

$$\sigma_n^2=\sigma_{n-1}^2+2(\log3) c_\star .$$

Hence $\sigma_m^2=\nu^2+2(\log3) c_\star m$, up to lower order terms. With $r=3^m$ this is the formula at the top.

We assumed that each shell is small compared with $\sigma$. Now we can check this. The shells have the size one, and $\sigma_m$ is of order $m^{1/2}$. So the assumption is false for the first few shells if $\nu$ is small, and it becomes better and better.

## The flow equation

Let $g=1/\sigma$ be the strength of the newest shell, compared with the diffusivity. From $\sigma\frac{d\sigma}{d\log r}=c_\star$ we get

$$\frac{dg}{d\log r}=-c_\star g^3 ,\qquad g(r)=\big(\nu^2+2c_\star\log r\big)^{-1/2} .$$

In the language of the renormalization group, the coupling $g$ is *marginally irrelevant*. If one only counts dimensions, then it does not change, since all shells have the same size. The term $-c_\star g^3$ comes from the interaction of the shells, and it makes $g$ tend to zero, but only like a power of the logarithm.

Physicists know this behavior from the $\phi^4$ model in dimension four. There too the coupling tends to zero like a power of a logarithm, the large scale limit is Gaussian, and logarithms appear as corrections. This is an analogy, and the proof does not use it.

## From lengths to times

A particle with the diffusivity $\sigma(r)$ needs the time $t=r^2/\sigma(r)$ for the distance $r$. So $\log t=2\log r-\log\sigma(r)$, and $\log\sigma(r)$ is only of order $\log\log r$. Therefore $\log r$ is close to $\frac12\log t$, and

$$\sigma\approx(2c_\star\log r)^{1/2}\approx(c_\star\log t)^{1/2} .$$

A Brownian motion with the generator $\sigma\Delta$ has the mean square $2d\sigma t$. This gives

$$\mathbf E\big[|X_t|^2\big]\approx2d c_\star^{1/2} t(\log t)^{1/2} .$$

To obtain a limit, we choose a small $\varepsilon$ and look at the length $1/\varepsilon$. The diffusivity is then $(2c_\star|\log\varepsilon|)^{1/2}$. It is almost the same at the lengths $1/\varepsilon$, $10/\varepsilon$ and $100/\varepsilon$, because the logarithm changes so slowly. After dividing by it, we see a Brownian motion with a constant diffusivity, although the diffusivity grows forever.

## How large is the error?

The corrector $w$ of a single shell has a slope of order $g$. In a cube of the size of the eddies this is a random quantity which has nothing to average with. So the relative difference between a solution and a harmonic function in this cube is about $g$, which is $(2c_\star\log r)^{-1/2}$. For a shell which is $3^k$ times smaller than the cube, one averages over $3^{dk}$ independent regions, and the effect is much smaller. So the error comes from the last few shells. The error in Theorem B is $(\log r)^{-\alpha}$ for any $\alpha \lt \frac12$, and we expect that one cannot do better than $(\log r)^{-1/2}$.

The same reasoning explains the probabilities in the theorems. For an error larger than $m^{-\alpha}$ at the length $3^m$, it is enough that one shell near this length is larger than usual by the factor $m^{1/2-\alpha}$. For Gaussian shells this has the probability $\exp(-cm^{1-2\alpha})$. In Theorem B the probability is at most $C\exp(-m^\beta/C)$ for every $\beta \lt 1-2\alpha$.

---

[Overview](../README.md) · [Step 1 →](1-coarse-grained-matrices.md)

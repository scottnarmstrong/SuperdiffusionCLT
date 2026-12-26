# Step 7. The particle

[Overview](../README.md) · [← Step 6](6-solutions.md) · [The theorems →](theorems.md)

**In the argument** the particle needs the time $r^2/\sigma(r)$ for the distance $r$. This step returns from the operator to the particle and proves Theorem A.

![3000 particles in the same flow at four times](../figures/cloud.png)

*3000 particles in the same flow (ν = 0.5, in the plane). All start at the black point. Each picture is drawn in units of the standard deviation at this time. The colors show the stream function. The eddies which are too small to be seen are left out, and the stream function is divided by the diffusivity which they should produce by the formula of the theory. The particles move in the flow with all eddies. At first the cloud has the shape of the eddies. Later it becomes round, and the landscape fades.*

## What is hard

Theorem B is about equations in a domain. For the particle, this is a statement about the time and the place at which it leaves the domain. Theorem A is about the whole path, and about the position at a fixed time.

## What the paper does

**The scaling.** Let $\varepsilon$ be small, and let $\mathcal L^\varepsilon$ be the generator of the particle at the length $1/\varepsilon$, divided by the diffusivity:

$$\mathcal L^\varepsilon=\frac12(2c_\star|\log\varepsilon|)^{-1/2}\nabla\cdot\big(\nu\mathrm I+\mathbf k(\cdot/\varepsilon)\big)\nabla .$$

Theorem B says that $\mathcal L^\varepsilon$ is close to $\frac12\Delta$, the generator of a Brownian motion. The process $X^\varepsilon$ with the generator $\mathcal L^\varepsilon$ is the particle in rescaled variables,

$$X^\varepsilon_t=\varepsilon X_{\tau t} ,\qquad\tau=\frac{\varepsilon^{-2}}{2c_\star^{1/2}|\log\varepsilon^2|^{1/2}} .$$

The factor $|\log\varepsilon^2|^{-1/4}$ in Theorem A is another way to write this change of time.

**The limit.** A theorem on Markov processes says that $X^\varepsilon$ converges in law to a Brownian motion, as a random path, if the generators converge in the following sense: for each smooth function $u$ with compact support there are functions $u^\varepsilon$ with

$$u^\varepsilon\to u\quad\text{and}\quad\mathcal L^\varepsilon u^\varepsilon\to\frac12\Delta u ,$$

uniformly in the whole space. The paper takes the solution of $\mathcal L^\varepsilon u^\varepsilon=\frac12\Delta u$, so that the second condition holds without an error. The first one is Theorem B, applied in very large balls, and an estimate which shows that the solutions decay far away. This is why Theorem B has to hold at every point, and why $\mathcal L^\varepsilon$ and not the particle is the main object of the proof.

**The mean square.** Let $u^\varepsilon$ be the solution of $\mathcal L^\varepsilon u^\varepsilon=1$ in the unit ball, with the boundary values $\frac1d|x|^2$. The function $\frac1d|x|^2$ solves the same problem for $\frac12\Delta$, so by Theorem B the two are close. Stop the particle when it leaves the ball. By Itô's formula, the mean of $u^\varepsilon(X^\varepsilon_t)$ grows like $t$ as long as the particle is not stopped. If it is rarely stopped before the time $t$, then

$$\mathbf E\big[|X^\varepsilon_t|^2\big]\approx d t .$$

The rare paths which leave early could still go very far. The paper excludes this with a crude bound for the fourth moment, which comes from the heat kernel estimates of Nash and Aronson.

With $e\cdot x$ in place of the quadratic function, one finds that the mean of $X^\varepsilon_t$ is close to zero. In the original variables this is the formula of Theorem A.

**The particle does not leave early.** For this argument, the time $t$ has to be small compared with the time at which the particle leaves the ball. The paper shows that for $t\leq1$, for all starting points in the ball of radius $\frac12$, and for $1/\varepsilon$ larger than a random length,

$$\mathbf P\big[X^\varepsilon\text{ leaves the unit ball before the time }t\big]\leq2\exp\big(-c\min(t^{-1/2},|\log\varepsilon|^{\alpha/6})\big) .$$

1. The paper first transfers Theorem B to the parabolic equation, by way of the resolvents. The probability of an early exit, as a function of the starting point, solves this equation.
2. Compare it with a solution of the heat equation. If $t$ is less than a small multiple of $h^2$, then the maximum of this probability over a ball is at most half of its maximum over the ball whose radius is larger by $h$. For the particle this means that it covers the distance $h$ in the time $t$ with a probability of at most $\frac12$.
3. Repeat this for about $1/h$ balls between the radius $\frac12$ and the radius one. So the probability is at most $2^{-c/h}$.
4. The smallest possible $h$ is a multiple of $t^{1/2}+|\log\varepsilon|^{-\alpha/6}$. The first term comes from the diffusion, and the second from the error in Theorem B.

If the ball is larger than the typical distance by a power of $\log t$, then this probability is smaller than any power of $1/\log t$. Such a factor changes the logarithm of the length only a little, and so it hardly changes the diffusivity.

**In Lean.** The formal proof does not use the parabolic equation. It obtains the bound for early exits from elliptic problems only. It also constructs the process from its generator, with continuous paths.

## Where to read more

- Paper: Section 8. The estimate for early exits is Lemma 8.4, the mean square is in Subsection 8.3, and the convergence of the generators is Proposition 8.5. The theorem on Markov processes is Theorem 19.25 in O. Kallenberg, *Foundations of Modern Probability*, second edition.
- Lean: [`TheoremA.lean`](../SuperdiffusionCLT/Frozen/Section8/TheoremA.lean), [`Generators.lean`](../SuperdiffusionCLT/Frozen/Section8/Generators.lean), [`ExitTimeEstimate.lean`](../SuperdiffusionCLT/Frozen/Section8/ExitTimeEstimate.lean), and the proofs in [`Section8`](../SuperdiffusionCLT/Section8). The general theory of the processes is in the library [MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess).

---

[← Step 6](6-solutions.md) · [Overview](../README.md) · [The theorems →](theorems.md)

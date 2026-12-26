# SuperdiffusionCLT

[![CI](https://github.com/scottnarmstrong/SuperdiffusionCLT/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/scottnarmstrong/SuperdiffusionCLT/actions/workflows/build.yml)
[![Comparator audit](https://github.com/scottnarmstrong/SuperdiffusionCLT/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/scottnarmstrong/SuperdiffusionCLT/actions/workflows/comparator.yml)

**Author of the formalization: Scott Armstrong**

This repository contains a proof in Lean 4 of the main theorems of the paper

> Scott Armstrong, Ahmed Bou-Rabee and Tuomo Kuusi, *Superdiffusive central limit theorem for a Brownian particle in a critically-correlated incompressible random drift*, [Inventiones mathematicae (2026)](https://doi.org/10.1007/s00222-026-01455-z), [arXiv:2404.01115](https://arxiv.org/abs/2404.01115),

and a guide to the proof. The Lean code is described [below](#the-formalization).

![One particle in a random flow, seen in larger and larger squares](figures/zoom.gif)

*One particle in one random flow, seen in larger and larger squares. The flow does not change in time and follows the contour lines of a random landscape (low in blue, high in orange). At every length there are new eddies, and all of them have the same strength. But the diffusivity of the particle grows with the length, and the colors show the landscape divided by this diffusivity, as given by the formula of the theory. So the landscape fades, and the path looks more and more like a Brownian motion. The curve on the right is one over the diffusivity. It tends to zero very slowly.*

## The problem

A particle is carried by an incompressible flow in $\mathbb R^d$, $d\geq2$, and also diffuses:

$$dX_t=\mathbf f(X_t) dt+\sqrt{2\nu} dW_t ,\qquad \nabla\cdot\mathbf f=0 .$$

The number $\nu\in(0,1]$ is the molecular diffusivity. The flow $\mathbf f$ is random, but it is chosen once and does not depend on time. We write $\mathbf f=\nabla\cdot\mathbf k$, where the *stream matrix* $\mathbf k$ is antisymmetric and is a sum of independent *shells*,

$$\mathbf k=\mathbf j_0+\mathbf j_1+\mathbf j_2+\cdots .$$

The shell $\mathbf j_n$ varies on the length $3^n$. In the main example all shells have the same size. In general their sizes are bounded, and many consecutive shells together have a definite strength. In the plane $\mathbf k$ is a single function, the stream function, and the flow follows its contour lines. The main example is a Gaussian free field which is made smooth at the length one, but nothing has to be Gaussian.

![Three shells and the sum of seven shells](figures/model.png)

*Three consecutive shells in the same square, and the sum of the first seven shells. In the plane, each shell is one function.*

The eddies of the length $3^n$ have the velocity $3^{-n}$, and the correlations of $\mathbf f$ decay like $|x-y|^{-2}$. This decay is critical. If the correlations decay faster, then the flow changes the diffusivity of the particle to another constant, and the variance of $X_t$ in a given flow grows like $t$. If they decay more slowly, then the variance is expected to grow like a larger power of $t$. In the critical case, physicists predicted in the 1980s that it grows like

$$t\sqrt{\log t} ,$$

by means of the renormalization group ([Fisher et al. 1985](https://doi.org/10.1103/PhysRevA.31.3841), [Kravtsov, Lerner and Yudson 1985](https://doi.org/10.1088/0305-4470/18/12/003), [Bouchaud, Comtet, Georges and Le Doussal 1987](https://doi.org/10.1051/jphys:019870048090144500), and in a related model already [Forster, Nelson and Stephen 1977](https://doi.org/10.1103/PhysRevA.16.732)).

We prove this in every dimension and for almost every flow, with the constant in front, and we show that the particle has a Brownian motion as its limit. We do not follow the particle. Since $\mathbf k$ is antisymmetric,

$$\nu\Delta u+\mathbf f\cdot\nabla u=\nabla\cdot(\nu\mathrm I+\mathbf k)\nabla u .$$

So the generator of the particle is an elliptic operator in divergence form, and we may study this equation instead.

## What we prove

The strength of the flow is measured by one number $c_\star \gt 0$, which is defined [below](#the-argument-without-rigor). For the Gaussian free field in the plane it is $\frac1{4\pi}$.

- **Theorem A (the particle).** For almost every flow, as $\varepsilon\to0$,

  $$\frac{\varepsilon X_{t/\varepsilon^2}}{|\log\varepsilon^2|^{1/4}}\quad\text{converges in law to}\quad\big(2c_\star^{1/2}\big)^{1/2} W_t ,$$

  where $W$ is a Brownian motion, and the convergence is that of the whole path. The mean square of the distance is, in a given flow,

  $$\mathbf E\big[|X_t|^2\big]=2d c_\star^{1/2} t(\log t)^{1/2}\big(1+O\big((\log t)^{-1/4+\delta}\big)\big) ,$$

  and the square of the mean $\mathbf E[X_t]$ is not larger than the error. So this is also the variance. The estimate holds at each large time $t$, except for flows with a very small probability.

- **Theorem B (the generator).** In a large domain of size $r$, the operator $\nabla\cdot(\nu\mathrm I+\mathbf k)\nabla$ acts like the Laplacian multiplied by $(2c_\star\log r)^{1/2}$. The solutions of the two equations with the same data are close, uniformly in the domain. The relative error is at most $C(\log r)^{-\alpha}$, for any $\alpha \lt \frac12$.

- **Theorems C and D (the solutions).** At all large lengths, the solutions of $\nabla\cdot(\nu\mathrm I+\mathbf k)\nabla u=0$ are almost as regular as harmonic functions. The solutions in the whole space which grow at most like $|x|^{1+\gamma}$, for some $\gamma \lt 1$, form a space of dimension $1+d$, as for the Laplacian. Each of them is close to an affine function at every large length, but the slope of the affine function depends on the length. A solution in a large ball is close to one of them in smaller balls.

The limit in Theorem A does not depend on $\nu$, and neither does the leading term in Theorem B. The [precise statements](story/theorems.md) contain the probabilities and the norms.

![The square of the diffusivity in six random flows, for three molecular diffusivities, compared with the prediction](figures/spreading.svg)

*A simulation in the plane. For three values of ν, the variance of the position is computed in the same six random flows, with 250 particles in each. A Brownian motion with the diffusivity σ has the variance 4σt, so the variance divided by 4t is the diffusivity at the time t. The picture shows its square, which should grow like c⋆ log t. The thin lines are the six flows, and the thick lines are computed from the average of the variance over them. The dashed lines are for ν = 0.25, 1 and 2, from bottom to top. Only their slope comes from the theory. Their height is a choice, because the theory gives it only up to lower order terms.*

## The argument, without rigor

**1. One more shell.** Suppose that we have understood the shells up to the length $r$, and that together with the molecular diffusion they act like a diffusion with the diffusivity $\sigma$. Now add the next shell, with eddies of size $r$ and velocity $r^{-1}$. The particle diffuses through one such eddy in the time $r^2/\sigma$. During this time the eddy carries it over the distance $r^{-1}\cdot r^2/\sigma=r/\sigma$. These displacements in different eddies are independent, so they add to the diffusivity

$$\frac{(\text{distance})^2}{\text{time}}=\frac1\sigma .$$

**2. All shells.** So $\sigma$ grows by $c_\star/\sigma$ for each unit of $\log r$, and this is the definition of $c_\star$. Then $\sigma^2$ grows by $2c_\star$, and

$$\sigma(r)^2=\nu^2+2c_\star\log r .$$

Each shell adds the same amount to $\sigma^2$. There is no last shell which matters, and so the diffusivity never stops growing. For large $r$ the first term does not matter.

**3. From lengths to times.** At the length $r$ the particle needs the time $t=r^2/\sigma(r)$. So $\log r$ is close to $\frac12\log t$, and $\sigma$ is close to $(c_\star\log t)^{1/2}$. The mean square of the distance is $2d\sigma t$, and this is the formula of Theorem A.

The page [**The argument**](story/heuristics.md) has the computation with the constants.

## The renormalization group flow

The same computation can be read as a flow. At the length $r$, take $r$ as the unit of length and divide the operator by $\sigma(r)$. The smaller shells are now part of $\sigma(r)$. The much larger ones are almost constant and do nothing. What is left is the Laplacian, perturbed by the shells of length about $r$. The strength of the newest shell in these units is

$$g(r)=\frac1{\sigma(r)} .$$

This number is the *coupling*, and the computation above says how it changes with the length:

$$\frac{dg}{d\log r}=-c_\star g^3 .$$

A new shell always has the size one, but it makes $\sigma$ larger, and so the next shell will be weaker compared with $\sigma$. The only fixed point is $g=0$. All solutions tend to it, whatever $\nu$ is, and they become more and more like $(2c_\star\log r)^{-1/2}$.

![The coupling tends to zero, and the square of the diffusivity grows linearly](figures/coupling.svg)

*The flow for four values of ν, with c⋆ = 1/2. (The theorems assume ν ≤ 1. A larger ν can be reduced to this case by scaling.) Left: the coupling tends to zero, but slowly. At the length 10²⁰ it is still larger than 0.1. Right: the square of the diffusivity. The lines are parallel, because each shell adds the same amount to it.*

This is a computation and not a theorem, but the theorems confirm it. The point $g=0$ is the Laplacian. So at large lengths, the operator is a multiple of the Laplacian and a small perturbation, whose relative size $g$ tends to zero. This is why the particle has a Brownian motion as its limit, and why the errors in the theorems are powers of the logarithm.

If the shells grow like $3^{\gamma n}$ for a small $\gamma \gt 0$, then the coupling is $g=r^\gamma/\sigma$, and the same computation gives $\frac{dg}{d\log r}=\gamma g-c_\star g^3$. There is another fixed point, $g_\star=(\gamma/c_\star)^{1/2}$. The coupling does not tend to zero, the variance grows like a larger power of $t$, and a Brownian limit is not expected. This is the subject of a later paper and of the repository [Superdiffusion](https://github.com/scottnarmstrong/Superdiffusion).

## Why this is not a proof

- **There is no gap between the scales.** The first step treats the smaller shells as if they had already averaged out at the length $r$. But the shell before the new one has eddies of the size $r/3$. In a cube of side $r$ there are only a few of them.

- **At first the shells are not small.** The first step needs that the new shell is weak compared with $\sigma$. This is true if $\sigma$ is large. But that $\sigma$ becomes large is what we want to prove. All we know at the beginning is $\sigma\geq\nu$. If $\nu$ is used in the estimates, then the ratio of $\mathbf k$ and $\nu$ matters, and in a cube of side $3^m$ it is typically $m^{1/2}/\nu$, which grows without a bound.

- **The errors must not add up.** Each new shell adds $c_\star(\log3)/\sigma$ to the diffusivity. This is a small number for large $\sigma$, and there are infinitely many shells. An error of the same size in each step would change the constant in the result.

- **The flow is given.** It is not enough to know what happens on average over the flows. We need statements in each cube and for almost every flow, and there are always places where a shell is much larger than usual.

## How it becomes a proof

**The diffusivity of a cube.** Instead of one number $\sigma(r)$, each cube $U$ gets a pair of random matrices $\mathbf s_\star(U)\leq\mathbf s(U)$. They describe how the average flux of a solution in $U$ depends on its average gradient. If the two matrices are close, then the flux is given by a matrix up to a small error, for *all* solutions at the same time, and the cube acts like a small piece of a homogeneous material. So the pair is like a confidence interval for the diffusivity of the cube, and its length measures the error.

**Independence after coarse-graining.** The field $\mathbf k$ has very long correlations. But in a small cube, a large shell is almost a constant matrix, and adding a constant antisymmetric matrix to $\mathbf k$ does not change the equation. So the matrices $\mathbf s$ and $\mathbf s_\star$ of the cube hardly depend on the large shells, and in distant cubes they are almost independent. The picture shows both in the same flow.

![The averages of the stream function and the coarse-grained diffusivities in 27 x 27 squares](figures/averages.png)

*A square is divided into 27 × 27 smaller ones. Left: the average of the stream function in each of them. Nearby squares have similar averages, over long distances. Right: the coarse-grained diffusivity s⋆ of the same squares. No pattern is left. In both pictures large values are orange and small values are blue.*

**A first lower bound.** To use this, one has to know that the shells are weak compared with the diffusivity of the cube, and at first we know only $\nu$. So the first main step is a lower bound for the diffusivity. We know a crude upper bound. Therefore there is a long range of lengths in which the diffusivity hardly changes. In this range the equation homogenizes, certain solutions are almost affine, and one can compute what the shells in this range do. This is possible only if the diffusivity is already large. The result is $\sigma\geq c(\log r)^{1/2}$, up to a power of $\log\log r$ and with a bad constant. From here on, each shell *is* weak.

### The iteration

With the lower bound, the argument can be done as in the heuristics, but not with one shell at a time. Let $\bar{\mathbf s}_n$ be the number which plays the role of $\sigma$ at the length $3^n$. It is the diffusivity at very large lengths if only the shells up to $n$ are kept.

![The iteration: from the diffusivity at one length to the diffusivity at the next](figures/iteration.svg)

*One step of the iteration. The blue boxes are the quantity which is passed on.*

1. Start from the length $3^n$, where the shells up to $n$ act like $\bar{\mathbf s}_n\Delta$, up to a small error.
2. Add the next $h$ shells at once, where $h$ is about equal to $\bar{\mathbf s}_n$. Together they have the size $h^{1/2}$. Compared with $\bar{\mathbf s}_n$ this is $\bar{\mathbf s}_n^{-1/2}$, and so it is still small.
3. For a small perturbation of the Laplacian one can compute the new diffusivity. It is

$$\bar{\mathbf s}_{n+h}=\bar{\mathbf s}_n+\frac{c_\star(\log3)h}{\bar{\mathbf s}_n}+\text{error} ,\qquad|\text{error}|\leq\frac{C\log^2n}{\bar{\mathbf s}_n} .$$

4. Now $n+h$ takes the place of $n$.

The new shells add a number of order one, and the error is much smaller. This is the reason for taking many shells at once. The error comes from the passage from the old shells to the new ones, at the lengths near $3^n$ where both are present. The new shells may overlap with each other, because perturbation theory treats all of them together. So this error is the same for one new shell and for many, and with one shell at a time it would be larger than what the shell adds. Perturbation theory has an error of its own, which grows with $h$. It is of order $h^2/\bar{\mathbf s}_n^3$, and for $h\leq\bar{\mathbf s}_n$ it is not larger than the first one.

It remains to add everything up. In each step, $\bar{\mathbf s}^2$ grows by $2c_\star(\log3)h$ up to an error of order $\log^2n$. How many steps there are until the length $3^m$ depends on the size of $\bar{\mathbf s}_n$, since this is the number of shells in one step. So the iteration is done twice. The first time one uses only the lower bound above, and finds that $\bar{\mathbf s}_n$ is of order $n^{1/2}$. The second time one knows that there are about $m^{1/2}$ steps, and the errors add up to about $m^{1/2}\log^2m$. The square root of the sum is

$$\bar{\mathbf s}_m=\big(2c_\star(\log3)m\big)^{1/2}+O(\log^2m) .$$

This is the formula of the heuristic argument, since $(\log3)m=\log r$ for $r=3^m$. The main term is of order $m^{1/2}$, and the error is much smaller.

### From the diffusivity to the particle

The rest of the proof transfers this from cubes to solutions, and from solutions to the particle.

![The steps of the proof](figures/steps.svg)

*The steps of the proof. Orange: the way to weak shells. Blue: the renormalization of the diffusivity. Green: what follows for the solutions and for the particle.*

## Remarks on the proof

- **Nothing is Gaussian.** The proof uses that the shells are independent, that each of them has a finite range of dependence, a symmetry, a bound for the shells and their derivatives, and that many shells together have a definite strength, which is measured by $c_\star$.

- **Flat at every length, but not with the same slope.** In the usual theory of homogenization, a solution in the whole space with linear growth is an affine function and a correction which grows more slowly. Here we expect that the slope tends to zero like $(\log r)^{-1/4}$, because the diffusivity grows. The proof has to work without the usual corrections. [Step 5](story/5-regularity.md) explains how.

- **There are bad places at all lengths.** The theorems hold above a random length $\mathcal X$, and all that we know is a bound like $\mathbb P[\mathcal X \gt r]\leq C\exp(-(\log r)^\beta/C)$ with $\beta \lt 1$. This does not even give a finite mean of $\mathcal X$. We expect that the bound cannot be improved much. A shell at the length $r$ which is larger than usual by a power of $\log r$ has a probability of this kind, and it changes the solutions at this length.

## The proof, step by step

Each page explains what is hard about the step, what the paper does, and where to read more.

| Step | In the argument | In the proof |
|---|---|---|
| [1. Coarse-grained matrices](story/1-coarse-grained-matrices.md) | the diffusivity at the length $r$ | two random matrices for each cube, which hardly depend on the larger shells |
| [2. A lower bound](story/2-lower-bound.md) | the new shell is weak | in a long range where the diffusivity hardly changes, one can compute what the shells do |
| [3. Below the cutoff](story/3-below-the-cutoff.md) | the smaller shells have averaged out | homogenization already at lengths where the field still has long correlations |
| [4. The recurrence](story/4-recurrence.md) | $\sigma$ grows by $c_\star/\sigma$ | many shells at once, an upper and a lower bound, and the iteration |
| [5. Regularity](story/5-regularity.md) | the operator is close to a Laplacian | flat at every length, with a slope which changes: Theorem D |
| [6. The solutions](story/6-solutions.md) | the same for boundary value problems | from averages to all points: Theorems B and C |
| [7. The particle](story/7-particle.md) | the time $r^2/\sigma(r)$ | the generators converge, and the particle does not leave early: Theorem A |

## What was known

The prediction $t\sqrt{\log t}$ goes back to the papers of the physicists cited above. The review of [Bouchaud and Georges 1990](https://doi.org/10.1016/0370-1573%2890%2990099-N) explains them and many related models. For the Gaussian model in all dimensions, the constant was already predicted by Bouchaud, Comtet, Georges and Le Doussal. The heuristic argument of this page is close to the one of [Fannjiang 1998](https://doi.org/10.1007/978-1-4612-1728-2_6).

The first rigorous results are for the Gaussian free field in the plane, and for the second moment of $X_t$ averaged also over the flows. [Tóth and Valkó 2012](https://doi.org/10.1007/s10955-012-0462-5) proved that this average, divided by $t$ and averaged in time, is at least of order $\log\log t$ and at most of order $\log t$. [Cannizzaro, Haunschmid-Sibitz and Toninelli 2022](https://doi.org/10.1214/22-AOP1589) found the order $\sqrt{\log t}$ up to powers of $\log\log t$, for the Laplace transform in time, and [Chatzigeorgiou, Morfe, Otto and Wang 2025](https://doi.org/10.1214/24-AOP1740) found it at each time and up to a constant factor. The survey of [Tóth 2018](https://doi.org/10.1142/9789813272880_0171) has more on the history. Theorem A is about the variance in a given flow. A separate page explains [the difference between a large annealed second moment and superdiffusion](story/second-moment-and-variance.md).

Limit theorems with a logarithmic factor were known for a different model, a particle among periodic obstacles ([Szász and Varjú 2007](https://doi.org/10.1007/s10955-007-9367-0), [Marklof and Tóth 2016](https://doi.org/10.1007/s00220-016-2578-y)). There the distance is of order $(t\log t)^{1/2}$, and here it is of order $t^{1/2}(\log t)^{1/4}$.

[Bricmont and Kupiainen 1991](https://doi.org/10.1007/BF02102067) and [Sznitman and Zeitouni 2006](https://doi.org/10.1007/s00222-005-0477-5) used renormalization to prove that a particle with a small random drift is diffusive in dimensions three and higher, if the drift has no long correlations and its law is isotropic. The first paper is about random walks and the second one about diffusions. [Armstrong and Vicol 2025](https://doi.org/10.1007/s40818-024-00189-6) and [Burczak, Székelyhidi and Wu](https://arxiv.org/abs/2310.02934) homogenized flows with infinitely many scales which were built so that this is possible. The coarse-grained matrices come from the theory of [quantitative homogenization](https://arxiv.org/abs/2210.06488). The proof uses a theorem of [Armstrong and Kuusi 2025](https://doi.org/10.1007/s00222-025-01370-9) for equations with a large contrast.

There are three other repositories on related problems:

- [Superdiffusion](https://github.com/scottnarmstrong/Superdiffusion): shells which grow like $3^{\gamma n}$, for small $\gamma$, in every dimension.
- [planar-superdiffusion](https://github.com/scottnarmstrong/planar-superdiffusion): the same problem in the plane, for larger $\gamma$ and with a different method.
- [drift-problem-2d](https://github.com/scottnarmstrong/drift-problem-2d): a small random drift in the plane which is not divergence free, without long correlations.

## What we do not know

- **The slopes.** Let $\varphi$ be one of the solutions in the whole space in Theorem D. Conjecture E of the paper says that its energy density $\nu|\nabla\varphi|^2$ is a stationary field, and that its slope at the length $r$, multiplied by $(2c_\star\log r)^{1/4}$, converges to the square root of the mean energy density. Then $\varphi$ would grow like $|x|(\log|x|)^{-1/4}$, if it is not constant.
- **The fluctuations.** For each length $r$, let $\varphi_r$ be the solution in this space which has the slope $e$ at the length $r$. Conjecture F says that $\nabla\varphi_r-e$, multiplied by $(2c_\star\log r)^{1/2}$ and seen at the length $r$, converges in law to the gradient of $\Delta^{-1}\nabla\cdot(\mathbf k e)$ as $r\to\infty$.
- **The last power.** Whether Theorem B holds with $\alpha=\frac12$. A larger $\alpha$ is not possible, we expect, because $(\log r)^{-1/2}$ is the relative strength of the last few shells, and they do not average out.
- **Small lengths.** What the solutions look like below the random length $\mathcal X$. We expect them to be very irregular in a few places. We do not have a Hölder estimate which holds down to the length one with the same constant everywhere.
- **Flows without symmetry.** The proof uses that the law of the flow does not change under the symmetries of the cube. Without this assumption another power is possible. For certain models in the plane the prediction is $t(\log t)^{2/3}$ ([Tóth and Valkó 2012](https://doi.org/10.1007/s10955-012-0462-5)).

## The formalization

Theorems A, B, C and D and the formula for the diffusivity (Theorem 5.1 of the paper) are proved in Lean 4, from the assumptions of the paper on the flow, together with everything from Sections 2 to 8 which their proofs use.

| Result | Declaration in `SuperdiffusionCLT.Frozen` |
|---|---|
| Theorem A, the particle | [`Section8.theoremA`](SuperdiffusionCLT/Frozen/Section8/TheoremA.lean) |
| Theorem B, the generator | [`Section7.superdiffusivity`](SuperdiffusionCLT/Frozen/Section7/Superdiffusivity.lean) |
| Theorem C, Hölder regularity | [`Section7.large_scale_holder`](SuperdiffusionCLT/Frozen/Section7/LargeScaleHolder.lean) |
| Theorem D, solutions close to affine functions | [`Section6.c1beta`](SuperdiffusionCLT/Frozen/Section6/C1Beta.lean) |
| Theorem 5.1, the diffusivity | [`Section5.sigmaBar_sharp_bounds`](SuperdiffusionCLT/Frozen/Section5/SigmaBarSharpBounds.lean) |

- **The statements.** Each file in [`SuperdiffusionCLT/Frozen`](SuperdiffusionCLT/Frozen) states one result or one assumption of the paper, with an explanation of how the printed statement is read.
- **One different proof.** For Theorem A, the paper uses parabolic equations and the heat kernel bounds of Nash and Aronson (Lemmas 8.2 and 8.3 and Appendix B). The formal proof replaces them by an argument with elliptic equations only.
- **The input from homogenization.** The theorem on equations with a large contrast (Theorem 6.1 of [Armstrong and Kuusi 2025](https://doi.org/10.1007/s00222-025-01370-9)) is also proved here, for the flows of this paper and in a corrected form (see the [errata](ERRATA.md)).
- **Small differences.** In Lean the shells have continuous second derivatives. In the paper it is enough that the first derivatives are locally Lipschitz. The process is described by its generator, and it is part of Theorem A that such a process exists, with continuous paths. Some lemmas are proved in the form in which the proof uses them. The files with the statements and [`formalization.yaml`](formalization.yaml) give the details.
- **What is not included.** The log-correlated Gaussian fields of Appendix A are not formalized. That the assumptions can be satisfied is proved for a [simpler Gaussian model](SuperdiffusionCLT/Assumptions/ShellLaw/Model/AllShellLaws.lean).
- **Errata.** The formalization found some errors in the paper. All of them could be repaired, and none changes the statements of the main theorems. They are listed in [`ERRATA.md`](ERRATA.md).

**What is checked.** The library contains no `sorry`, and the theorems use only the three standard axioms of Lean, `propext`, `Classical.choice` and `Quot.sound`. The CI workflow [checks this](SuperdiffusionCLT/Meta/AxiomsAudit.lean). The statement of Theorem A can be read without the library: a [file of about 540 lines](SuperdiffusionCLTAudit/TheoremA/Challenge.lean) states it with all definitions and uses nothing but [Mathlib](https://github.com/leanprover-community/mathlib4). In this file the proof is left out on purpose, and the word `sorry` stands in its place. The file is not part of the library. The program [comparator](https://github.com/leanprover/comparator) then checks that the library proves exactly this statement, also with an independent implementation of Lean's kernel. The [audit page](SuperdiffusionCLTAudit/README.md) explains the details.

**Size.** The library has about 527,000 lines in 1,976 files. It builds on Mathlib and on two other libraries, [CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining) for homogenization, by Scott Armstrong and Tuomo Kuusi, and [MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess) for Markov processes in continuous time, by Scott Armstrong.

**Building.** The versions of Lean (`v4.35.0-rc2`) and of all libraries are fixed in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json). With [elan](https://github.com/leanprover/elan) installed, run

```bash
lake exe cache get   # download the compiled Mathlib
lake build
lake env lean SuperdiffusionCLT/Meta/AxiomsAudit.lean   # print the axioms of the theorems
```

The first build also compiles the two other libraries and takes several hours.

## What is in this repository

| | |
|---|---|
| [`story/`](story) | the argument, the seven steps of the proof, the precise statements, and the difference between second moment and superdiffusion |
| [`figures/`](figures) | the figures, and the programs which draw them |
| [`SuperdiffusionCLT/Frozen/`](SuperdiffusionCLT/Frozen) | the statements of the paper, one in each file |
| [`SuperdiffusionCLT/Assumptions/`](SuperdiffusionCLT/Assumptions), [`Probability/`](SuperdiffusionCLT/Probability) | the shells and their law, concentration inequalities |
| [`Section2/`](SuperdiffusionCLT/Section2), [`Section3/`](SuperdiffusionCLT/Section3), [`Section4/`](SuperdiffusionCLT/Section4), [`Section5/`](SuperdiffusionCLT/Section5), [`Section6/`](SuperdiffusionCLT/Section6), [`Section7/`](SuperdiffusionCLT/Section7), [`Section8/`](SuperdiffusionCLT/Section8) | the proofs, by section of the paper |
| [`SuperdiffusionCLT/AKHC61/`](SuperdiffusionCLT/AKHC61) | homogenization with a large contrast |
| [`SuperdiffusionCLT/Sobolev/`](SuperdiffusionCLT/Sobolev) | tools for Sobolev spaces |
| [`SuperdiffusionCLTAudit/`](SuperdiffusionCLTAudit) | the statement of Theorem A which uses only Mathlib |
| [`ERRATA.md`](ERRATA.md) | corrections to the paper |
| [`formalization.yaml`](formalization.yaml) | data about the formalization in a standard format |

## Use of AI

The Lean code was written by AI models under the close supervision of the author, mostly by Claude (Opus 5.5, Fable 5.1 and Opus 5, with Sonnet subagents), with contributions from OpenAI models through Codex. The file [`formalization.yaml`](formalization.yaml) gives the models, the tools and the state of the review. This guide and its figures were also made with the help of Claude.

## Authors, citation and license

The Lean development is by Scott Armstrong. The paper is by Scott Armstrong, Ahmed Bou-Rabee and Tuomo Kuusi. To cite the formalization, use [`CITATION.cff`](CITATION.cff). It is licensed under the [Apache License 2.0](LICENSE).

# Step 5. Regularity

[Overview](../README.md) · [← Step 4](4-recurrence.md) · [Step 6 →](6-solutions.md)

This step proves Theorem D. The solutions in the whole space which grow more slowly than a quadratic function are close to an affine function at every large length, and they approximate all other solutions.

![One solution in three squares around the same point](../figures/flat.png)

*One solution in a flow in the plane, in three squares around the same point (ν = 1), and its level curves. In each square the arrow shows the direction of the closest affine function, and the slope is the length of its gradient. The slope and the direction change from one square to the next. At these lengths the shells are not weak yet, and so the level curves are far from being straight. Here the slope is larger in the larger squares. At very large lengths we expect the opposite, but the change from one shell to the next is random, and at these lengths it is larger than this trend.*

## What is hard

By Steps 3 and 4, the operator at the length $3^m$ is close to a multiple of the Laplacian. So a solution is close to a harmonic function at each length, and a harmonic function is close to an affine function in a smaller cube. In this way one can go from large cubes to small ones. The usual theory does this with *correctors*. For each slope $e$ there is a solution in the whole space which is $e\cdot x$ and a correction which grows more slowly. All other solutions are compared with these.

Here we do not expect such solutions. If a solution in the whole space has the slope $e_r$ at the length $r$, then its energy density is

$$\nu|\nabla\varphi|^2\approx\bar{\mathbf s} |e_r|^2$$

on average over the ball of radius $r$, where $\bar{\mathbf s}$ is the diffusivity at the length $r$. The diffusivity grows like $(\log r)^{1/2}$. If the left side does not depend on $r$, then the slope has to become smaller, like $(\log r)^{-1/4}$, and no solution stays close to one affine function. This is Conjecture E of the paper. The proof must not use the usual correctors.

## What the paper does

**Corrected affine functions in finite volume.** In a cube of side $3^m$ there is, for each vector $e$, a special solution with the average gradient $e$. It comes from the variational problem which defines the matrices of Step 1. By the homogenization in Step 3, it is close to $e\cdot x$ in this cube, up to a constant. The relative error is

$$\delta_m=m^{-(1-\beta)/2}\log m ,$$

up to a small constant, for any $\beta\in(0,1)$. In a smaller cube there is again an affine function which is close to it, but with a slightly different slope. From one length to the next, the slope changes by a relative amount of at most $C\delta_m$.

**Flat at every length.** One would like to add up these changes. But the sum of all $\delta_m$ is infinite, so the slopes need not converge. What the paper shows by an induction over the lengths is the statement that *at every length there is some affine function* with a relative error of at most $C\delta_m$. The induction contains two claims at the same time. The first is the flatness of the corrected affine functions. The second is that a general solution comes closer to the space of the corrected affine functions by a fixed factor from one length to the next. The first is needed for the second, and the second at large lengths gives the first at smaller ones. The proof begins with blocks of about $\log m$ lengths, in which the changes of the slope add up to very little.

**The whole space.** How can the corrected affine functions converge, if their slopes do not? The paper matches them. To each slope in one cube belongs a slope in the next larger cube, such that the two functions are close. By the second claim, their difference on a fixed small cube becomes smaller by a fixed factor from one length to the next. So these differences can be summed, although the slopes keep changing. The limits are solutions in the whole space. Together with the constants, they form a space of dimension $1+d$. Any solution which grows more slowly than $|x|^{1+\gamma}$ with $\gamma \lt 1$ belongs to it. This is the Liouville theorem in Theorem D.

**Why this suffices.** The product of the factors $1+C\delta_j$ over all $j\leq m$ is at most $\exp(Cm^{(1+\beta)/2}\log m)$. This is unbounded, but it is less than any power $3^{\theta m}$ of the length. So one loses only an arbitrarily small power, and solutions are Hölder continuous at large lengths with every exponent less than one. If one goes down only a limited number of scales, fewer than $c/\delta_m$, then nothing is lost at all, and one has a Lipschitz estimate. The same two arguments appear again in [Step 6](6-solutions.md).

**The random length.** All this holds in balls whose radius is larger than a random length $\mathcal X$, with

$$\mathbb P[\mathcal X \gt r]\leq C\exp\big(-C^{-1}(\log r)^\beta\big) ,$$

with the same $\beta$ as in $\delta_m$. The bound comes from Step 3. If $\beta$ is close to one, then bad places are rare, but the error is larger.

## Where to read more

- Paper: Section 6. The estimates at one length are in Lemma 6.1, and the theorem is proved in the form of Proposition 6.2. The expected behavior of the slopes is Conjecture E.
- Lean: [`SharpScaleInputs.lean`](../SuperdiffusionCLT/Frozen/Section6/SharpScaleInputs.lean), [`C1BetaSharp.lean`](../SuperdiffusionCLT/Frozen/Section6/C1BetaSharp.lean), [`C1Beta.lean`](../SuperdiffusionCLT/Frozen/Section6/C1Beta.lean).

---

[← Step 4](4-recurrence.md) · [Overview](../README.md) · [Step 6 →](6-solutions.md)

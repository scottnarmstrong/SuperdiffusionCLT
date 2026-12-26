# Step 4. The recurrence

[Overview](../README.md) · [← Step 3](3-below-the-cutoff.md) · [Step 5 →](5-regularity.md)

**In the argument** each new shell adds $c_\star(\log3)/\sigma$ to the diffusivity. This step proves it, up to an error which can be summed, and finds the diffusivity at all lengths.

## What is hard

The diffusivity $\bar{\mathbf s}_n$ is of order $n^{1/2}$, and a new shell changes it by about $n^{-1/2}$. The homogenization in Step 3 is not exact: around the length $3^n$ there are about $\log^2n$ scales where old and new eddies overlap. The effect of these scales on the diffusivity is about $n^{-1/2}\log^2n$. This is more than what the new shell adds.

## What the paper does

**Many shells at once.** This error comes only from the passage from the old shells to the new ones. The new shells may overlap with each other, because perturbation theory treats all of them together. So this error is the same for one new shell and for many, but what they add is not. The paper takes $h$ new shells with $h\leq\bar{\mathbf s}_n$ and proves

$$\Big|\bar{\mathbf s}_{n+h}-\bar{\mathbf s}_n-\frac{c_\star(\log3)h}{\bar{\mathbf s}_n}\Big|\leq C \frac{\log^2n+\breve A}{\bar{\mathbf s}_n} .$$

Here $\breve A$ is the error in the assumption on $c_\star$. For $h$ close to $\bar{\mathbf s}_n$, the new shells add a number of order one, and the error is much smaller.

The new shells together have the size $h^{1/2}$. Compared with the diffusivity this is at most $\bar{\mathbf s}_n^{-1/2}$. It is small, and so perturbation theory applies to all of them at the same time. Terms of higher order are of relative size $h^2/\bar{\mathbf s}_n^4$. For $h\leq\bar{\mathbf s}_n$ they are smaller than the error which we already have. This is the reason for the limit on $h$.

**An upper and a lower bound.** The operator is not symmetric, so its diffusivity is not simply the minimum of an energy. But the three matrices of Step 1 are the blocks of one larger matrix, and this one is given by a minimum over pairs of a gradient and a flux. After averaging over the flows and in large cubes, one of its diagonal blocks is the diffusivity, and the other one is its inverse. So every test function gives an upper bound for the diffusivity or for its inverse, and the second one is a lower bound for the diffusivity. The paper inserts the affine function and the first order response to the new shells, for the operator $\bar{\mathbf s}_n\Delta$. In each small cube the coefficients are then replaced by the coarse-grained ones, which are close to $\bar{\mathbf s}_n\mathrm I$ by Step 3. For the upper bound the response has Neumann conditions, and for the lower bound it has Dirichlet conditions. Up to the error, both give the same number

$$\text{mean}\Big|\nabla\Delta^{-1}\nabla\cdot\big((\mathbf j_{n+1}+\cdots+\mathbf j_{n+h})e\big)\Big|^2=c_\star(\log3)h+O(\breve A) ,$$

divided by $\bar{\mathbf s}_n$.

**The iteration.** The estimate is applied with $n$, then with $n+h$ in the place of $n$, and so on. It is best to look at the square of the diffusivity:

$$\bar{\mathbf s}_{n+h}^2-\bar{\mathbf s}_n^2=2c_\star(\log3)h+O\big(\log^2n+\breve A\big) .$$

![One step of the iteration](../figures/iteration.svg)

If the blocks have the length $h$ of order $n^{1/2}$, then there are about $m^{1/2}$ blocks up to the length $3^m$. The sum of their errors is of order $m^{1/2}\log^2m$. The main term is $2c_\star(\log3)m$. Taking the square root, we find

$$\Big|\bar{\mathbf s}_m-\big(2c_\star(\log3)m\big)^{1/2}\Big|\leq\frac C{c_\star}\big(\log^2m+\breve A\big)$$

for all large $m$. This is Theorem 5.1 of the paper. The constant $C$ depends only on the dimension. The result does not depend on where the iteration started. The diffusivity $\nu$ and all the losses of Step 2 only influence how large $m$ has to be.

The number of blocks depends on the size of $\bar{\mathbf s}_n$, which at first is known only up to the losses of Step 2. So the paper goes through the iteration twice. The first time, the number of blocks is estimated with the bound of Step 2, and this gives the main term with a larger error. Now one knows that $\bar{\mathbf s}_n$ is of order $n^{1/2}$. The second time, the blocks have this length, and the error is the right one.

**The flow of the coupling.** With $g=1/\bar{\mathbf s}$, the recurrence is a discrete version of the equation $\frac{dg}{d\log r}=-c_\star g^3$ from the [overview](../README.md#the-renormalization-group-flow). The proof follows this flow, block after block, with an error which is small compared to each step.

## Where to read more

- Paper: Section 5. The recurrence is Proposition 5.2 and the result is Theorem 5.1. The upper bound is Corollary 5.7, and the lower bound is Corollary 5.9.
- Lean: [`SigmaBarApproximateRecurrence.lean`](../SuperdiffusionCLT/Frozen/Section5/SigmaBarApproximateRecurrence.lean), [`SigmaBarSharpBounds.lean`](../SuperdiffusionCLT/Frozen/Section5/SigmaBarSharpBounds.lean).

---

[← Step 3](3-below-the-cutoff.md) · [Overview](../README.md) · [Step 5 →](5-regularity.md)

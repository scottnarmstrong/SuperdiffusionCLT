# Step 2. A lower bound

[Overview](../README.md) · [← Step 1](1-coarse-grained-matrices.md) · [Step 3 →](3-below-the-cutoff.md)

**In the argument** the new shell was weak compared with the diffusivity. This is true if the diffusivity is large. This step shows that it becomes large.

## What is hard

Each fact seems to need the other. To compute what a shell adds, it has to be weak. It is weak if the diffusivity is large, and the diffusivity is large because of what the shells add. At the beginning we know only that the diffusivity is at least $\nu$, while the shells have the size one and there are more and more of them.

## What the paper does

The result is a lower bound with the right power, but with a bad constant and an additional factor. For all large $m$ and all cutoffs $L$ with $m\leq L\leq2m$,

$$\bar{\mathbf s}_{L,\star}(\square_m)\geq c c_\star^{3/2}\nu^2\frac{m^{1/2}}{\log^{9/2}(m/\nu)} .$$

Here $\square_m$ is the cube of side $3^m$, and $\bar{\mathbf s}_ {L,\star}$ is obtained from the matrix $\mathbf s_\star$ with the shells up to $L$ by averaging its inverse over the flows. The number $\bar{\mathbf s}_ L(\square_m)$ belongs to the upper end in the same way. It is the average of $\mathbf s+\mathbf k^t\mathbf s_\star^{-1}\mathbf k$, with the three matrices of the cube, so it also contains the fluctuations of the third one. A corresponding bound holds in almost every flow.

**A window in which nothing happens.** We know that $\bar{\mathbf s}_{L,\star}(\square_k)$ can only grow with $k$. It starts from at least $\nu$, and it is at most of order $L/\nu$. Divide the lengths into windows $[m-2h,m]$ with $h$ of order $L/\log(L/\nu)$. If the number grew by a constant factor in each of them, then it would become too large at the end. So there is a window in which it changes only by a small factor. The paper does this for both ends of the interval at the same time.

**Flat solutions.** Take the solution in the large cube which is optimal in the variational problem of Step 1. In this window it is also almost optimal in the small cubes, on average. If it were not, then the averages of the matrices would change more. So in the small cubes it is close to the optimal solutions of these cubes. In distant small cubes these are almost independent, and so their gradients and fluxes average out to constants. In this sense, the solution in the large cube is close to an affine function.

**What the shells do.** Let $w$ be the first order response to the shells in the window, as in the [heuristic computation](heuristics.md#one-more-shell). The paper uses $w$ as a test function in the equation of the flat solution. This gives an identity. On one side is the energy of $w$. By the assumption on $c_\star$ it is $c_\star(\log3)h$, up to a bounded error, divided by the diffusivity. On the other side, every important term contains the difference between the solution and an affine function, or between its flux and a constant. Since the solution is flat, these terms are at most a small multiple of the energy of $w$ and of the diffusivity $\bar{\mathbf s}_ L(\square_m)$. So

$$\bar{\mathbf s}_L(\square_m)\geq c \frac{c_\star h}{\bar{\mathbf s}_{L,\star}(\square_m)} .$$

If both sides had the same diffusivity, then its square would be at least of order $h$, and $h$ is almost $m$.

**The two ends of the interval.** On the left there is $\mathbf s$, the upper end, and on the right $\mathbf s_\star$, the lower end. They could be far apart, because the contrast between $\mathbf k$ and $\nu$ is large. Here the paper uses a theorem on homogenization with a large contrast. The contrast $\Theta$ measures how large the coefficients are compared with $\nu$. Here it is about $m^2/\nu^2$. The theorem says that the equation homogenizes after about $\log^2\Theta$ scales, and not only after a power of $\Theta$. In our case these are about $\log^2m$ scales. This is much less than $h$, and so $\mathbf s$ and $\mathbf s_\star$ are comparable, up to a power of the logarithm. The factor $\log^{9/2}$ in the result comes from such losses.

In summary, the diffusivity is at most of order $L/\nu$, so it cannot grow by a constant factor in every window. In a window where it is almost constant the computation can be done, and it shows that the diffusivity is already large there. At larger lengths it can only be larger.

## Where to read more

- Paper: Section 3. The result is Proposition 3.1, the responses to the shells are in Lemma 3.2, and the comparison of $\mathbf s$ and $\mathbf s_\star$ is Lemma 3.10.
- Lean: [`SstarLowerBound.lean`](../SuperdiffusionCLT/Frozen/Section3/SstarLowerBound.lean), and the other files in [`Frozen/Section3`](../SuperdiffusionCLT/Frozen/Section3).
- Homogenization with a large contrast: S. Armstrong and T. Kuusi, *Renormalization group and elliptic homogenization in high contrast* ([Invent. Math. 2025](https://doi.org/10.1007/s00222-025-01370-9)).

---

[← Step 1](1-coarse-grained-matrices.md) · [Overview](../README.md) · [Step 3 →](3-below-the-cutoff.md)

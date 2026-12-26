# Step 1. Coarse-grained matrices

[Overview](../README.md) · [← The argument](heuristics.md) · [Step 2 →](2-lower-bound.md)

**In the argument** we spoke of the diffusivity at the length $r$, and we said that the larger shells can be forgotten. This step gives both a meaning in a fixed flow and a fixed cube.

## What is hard

The equation is $\nabla\cdot(\nu\mathrm I+\mathbf k)\nabla u=0$. The usual estimates for it depend on the ratio of the size of $\mathbf k$ and $\nu$. In a cube of side $3^m$, after subtracting a constant matrix, $\mathbf k$ typically has the size $m^{1/2}$, and its maximum is even larger, so the ratio is not bounded. It describes the worst case at the smallest length, and a solution at the length $3^m$ does not feel this. It feels the diffusivity which the smaller eddies produce.

There is a second difficulty. The field $\mathbf k$ has correlations at all distances. Averages of independent quantities are close to their mean, but at first nothing here is independent.

## What the paper does

**The matrices.** To each cube $U$ belong three matrices. Two of them are symmetric, $\mathbf s_\star(U)\leq\mathbf s(U)$. The third one, $\mathbf k(U)$, is a kind of average of the field $\mathbf k(x)$ over the cube. They are defined by a variational problem, and they contain what a solution in $U$ can do on average. Two of their properties explain what they are. (The letter $t$ stands for the transpose of a matrix.)

- For every solution $u$ in $U$, the average gradient $p$ and the mean of the energy density $\nu|\nabla u|^2$ satisfy

$$p\cdot\mathbf s_\star(U)p\leq\text{mean}_U \nu|\nabla u|^2 .$$

  This is the energy estimate with the diffusivity of the cube in place of $\nu$.

- For every solution $u$ in $U$, the average flux is given by the average gradient, up to an error:

$$\Big|\text{mean}_U(\nu\mathrm I+\mathbf k)\nabla u-\big(\mathbf s_\star-\mathbf k^t\big)(U) p\Big|\leq2^{1/2}\big|\mathbf s(U)-\mathbf s_\star(U)\big|^{1/2}\big(\text{mean}_U \nu|\nabla u|^2\big)^{1/2} .$$

  If $\mathbf s$ and $\mathbf s_\star$ are close, then the cube has *one* diffusivity, for all solutions.

So we may think of $\mathbf s_\star$ and $\mathbf s$ as the ends of a confidence interval for the diffusivity of the cube.

![The intervals between the two matrices in random squares](../figures/interval.svg)

*The two ends of the interval, for 12 random squares of each size (ν = 1, in the plane; for each matrix, half of its trace). Left: with two shells only, the interval closes as the square becomes larger. This is homogenization. Right: with all shells up to the size of the square. The interval moves up, because the diffusivity grows. The length of the interval, divided by its height, becomes smaller in the end, but slowly.*

**Larger cubes.** The matrices of a large cube are controlled by the averages over its parts. For example, $\mathbf s_\star^{-1}$ of a cube is at most the average of $\mathbf s_\star^{-1}$ over the parts. So on average, $\mathbf s_\star$ can only grow with the cube.

**Cutoffs.** Let $\mathbf k_L=\mathbf j_0+\cdots+\mathbf j_L$ be the sum of the shells up to $L$. This field has a finite range of dependence, of order $3^L$. By homogenization, the operator with $\mathbf k_L$ has a diffusivity $\bar{\mathbf s}_L$ at lengths much larger than $3^L$. This is a number, by symmetry. The aim of the first four steps is to find how it depends on $L$.

**Localization.** Take a cube of side $3^n$ and a shell with $3^l$ much larger than $3^n$. In this cube, the shell is a constant antisymmetric matrix and a small rest. The constant does not change $\mathbf s$ and $\mathbf s_\star$ at all, and it is just added to $\mathbf k(U)$. The rest is of order $3^{-(l-n)}$. It follows that $\mathbf s$ and $\mathbf s_\star$ of the cube change by at most

$$C\nu^{-2} 3^{-(m-n)}$$

if all the shells larger than $3^m$ are removed, relative to their size and up to a random factor. So up to a small error, $\mathbf s$ and $\mathbf s_\star$ depend only on the shells up to a length which is slightly larger than the cube, and in distant cubes they are almost independent. This is what the [picture](../figures/averages.png) in the overview shows.

The factor $\nu^{-2}$ does no harm if $m-n$ is larger than a multiple of $\log(1/\nu)$. But the shells between $n$ and $m$ remain. To handle them one has to compare them with the diffusivity of the cube, and for this the next step is needed.

## Where to read more

- Paper: Section 2. The matrices are in Subsections 2.1 and 2.2, the Poincaré and Caccioppoli inequalities with these matrices in 2.3, the cutoffs in 2.5, and localization in 2.6 (Lemma 2.12).
- Lean: [`CutoffLocalization.lean`](../SuperdiffusionCLT/Frozen/Section2/CutoffLocalization.lean), [`LocalizationA.lean`](../SuperdiffusionCLT/Frozen/Section2/LocalizationA.lean), [`LocalizationAverage.lean`](../SuperdiffusionCLT/Frozen/Section2/LocalizationAverage.lean). The general theory is in the library [CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining).
- The theory of these matrices: S. Armstrong and T. Kuusi, *Elliptic homogenization from qualitative to quantitative* ([arXiv:2210.06488](https://arxiv.org/abs/2210.06488)).

---

[← The argument](heuristics.md) · [Overview](../README.md) · [Step 2 →](2-lower-bound.md)

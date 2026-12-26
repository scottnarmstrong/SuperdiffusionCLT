# Step 3. Below the cutoff

[Overview](../README.md) · [← Step 2](2-lower-bound.md) · [Step 4 →](4-recurrence.md)

**In the argument** we replaced the smaller shells by a number and kept the larger ones. This needs a length at which the smaller shells have already averaged out and the larger ones are still almost constant. This step shows that such lengths exist.

## What is hard

Let $\mathbf k_L$ be the sum of the shells up to $L$. In cubes much larger than $3^L$, the operator with $\mathbf k_L$ acts like $\bar{\mathbf s}_L\Delta$. This is homogenization for a field with a finite range of dependence. But the full field $\mathbf k$ can be replaced by $\mathbf k_L$ only in cubes *smaller* than $3^L$. The two statements hold at different lengths, and there is nothing in between.

So we need homogenization below the length $3^L$. There the field $\mathbf k_L$ has the same long correlations as the full field.

## What the paper does

**The matrices are almost independent.** Consider cubes of side $3^n$, where $n$ is a little smaller than $L$. The matrices of these cubes depend on the shells up to $n$, which have a finite range of dependence, and on the shells between $n$ and $L$. In each cube, the latter are almost constant. The constants have no effect on $\mathbf s$ and $\mathbf s_\star$. So these two matrices are almost independent if the cubes are far from each other, although the field is not. The constants are added to the third matrix $\mathbf k(U)$, and there they have long correlations. This does no harm if they are small compared with the diffusivity of the cube. There are $L-n$ shells, so the constants have the size $(L-n)^{1/2}$, and compared with the diffusivity this is

$$\frac{(L-n)^{1/2}}{\bar{\mathbf s}_{L,\star}(\square_n)} .$$

By Step 2 this is small as long as $L-n$ is much smaller than $L$, up to logarithms.

**Homogenization.** The theorem on equations with a large contrast needs exactly this. It does not ask for independence of the coefficients. It is enough that the averages of the coarse-grained matrices over many cubes are close to their mean. So the paper can apply it at lengths below $3^L$. The result is, for $m$ slightly smaller than $L$,

$$\Big|\frac{\bar{\mathbf s}_L(\square_m)}{\bar{\mathbf s}_L}-1\Big|+\Big|\frac{\bar{\mathbf s}_L}{\bar{\mathbf s}_{L,\star}(\square_m)}-1\Big|\leq C \frac{L-m+\log^2L}{\bar{\mathbf s}_L^2}+\text{a much smaller term} .$$

The first number in the numerator is the number of missing shells. The second one is the number of scales which homogenization needs.

**Almost every flow.** This is a statement about averages over the flows. The paper then shows that in almost every flow, the matrices of *all* cubes of side $3^n$ in $\square_m$, for $n$ between $m-C\log m$ and $m$, are close to $\bar{\mathbf s}_m$, if the average of $\mathbf k$ over the large cube is subtracted. The relative error is at most

$$\frac{m^\rho\log m}{\bar{\mathbf s}_m}$$

for any small $\rho \gt 0$. This holds for all $m$ with $3^m\geq\mathcal X$, where $\mathcal X$ is a random length. The smaller $\rho$ is, the worse is the bound for $\mathcal X$. The error is almost $1/\bar{\mathbf s}_ m$, the strength of a single shell, and we do not expect a better one. The distance between $\mathbf s$ and $\mathbf s_\star$ is even smaller, of the order of the square of this number. This is important later, because the estimate for the flux in [Step 1](1-coarse-grained-matrices.md) contains the square root of this distance.

It holds for the flow with all shells and for the flow without the shells larger than $3^m$. In this sense the operator is close to $\bar{\mathbf s}_m\Delta$ at the length $3^m$, although there are eddies of every size.

## Where to read more

- Paper: Section 4. The averages of the matrices over many cubes are in Proposition 4.2, homogenization below the cutoff is Proposition 4.5, the bounds in a given flow are in Proposition 4.8, and the main result is Proposition 4.1.
- Lean: [`MixingBelowCutoff.lean`](../SuperdiffusionCLT/Frozen/Section4/MixingBelowCutoff.lean), [`HomogenizationBelowCutoff.lean`](../SuperdiffusionCLT/Frozen/Section4/HomogenizationBelowCutoff.lean), [`MinimalScales.lean`](../SuperdiffusionCLT/Frozen/Section4/MinimalScales.lean). The theorem for a large contrast is in [`AKHC61`](../SuperdiffusionCLT/AKHC61), and its application in [`AKHCWeakerP3.lean`](../SuperdiffusionCLT/Frozen/Section4/AKHCWeakerP3.lean).

---

[← Step 2](2-lower-bound.md) · [Overview](../README.md) · [Step 4 →](4-recurrence.md)

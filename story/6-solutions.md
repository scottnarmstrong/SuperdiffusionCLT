# Step 6. The solutions

[Overview](../README.md) · [← Step 5](5-regularity.md) · [Step 7 →](7-particle.md)

This step proves Theorem B, on boundary value problems in a large domain, and Theorem C, on the Hölder regularity.

## What is hard

Let $u$ be a solution in a domain of size $3^K$, and $\bar u$ the solution of $-\bar{\mathbf s}_K\Delta\bar u=f$ with the same data. We want to show that $u-\bar u$ is small *at every point*. The theory of homogenization naturally gives estimates in the mean square. For the particle this is not enough, since it starts at one point, and this point might be a bad one.

For equations with bounded coefficients, one passes from the mean square to all points by the theorem of De Giorgi and Nash. It says that solutions are Hölder continuous, with constants which depend on the contrast. In our problem the contrast in a cube of side $3^K$ is of order $K^2/\nu^2$, and it is not bounded.

## What the paper does

**In the mean square.** The matrices of Step 1 contain more than what is needed for cubes. Subtract from $\mathbf k$ its average over a cube. Then the average flux of any solution in the cube is its average gradient times $\bar{\mathbf s}_K$, up to an error of at most $\delta_K$, the number from [Step 5](5-regularity.md), times the square root of $\bar{\mathbf s}_K$ and of the mean energy density $\nu|\nabla u|^2$. In other words, the flux is close to that of a harmonic function in a weak norm, which sees only averages over cubes. The paper cuts off the solution near the boundary of the domain, smooths it at a slightly smaller length, and uses it in the equation for $\bar u$. This gives

$$3^{-K}\big(\text{mean of }|u-\bar u|^2\big)^{1/2}\leq C\delta_K\times\text{the data} ,$$

with the right scaling of the data.

**The Caccioppoli inequality.** This inequality bounds the energy of a solution in a small cube by its oscillation in a larger one. In the usual form the constant contains the contrast. In the coarse-grained form it is what it should be: for a solution without a right side and all cubes above the random length,

$$\nu \text{mean}_{\square_{m-1}}|\nabla u|^2\leq C\bar{\mathbf s}_m3^{-2m} \text{mean}_{\square_m}\big|u-(u)_{\square_m}\big|^2 .$$

On the left is the energy with the small diffusivity $\nu$, and on the right is the one of a homogeneous material with the large diffusivity $\bar{\mathbf s}_ m$. Here $(u)_ {\square_m}$ is the average of $u$.

**From the mean square to all points.** We rescale the domain to size one and write $\varepsilon=3^{-K}$, so that the number of scales is about $|\log\varepsilon|$.

1. As in [Step 5](5-regularity.md), solutions satisfy a Lipschitz estimate over a limited number of scales. So in balls of radius $|\log\varepsilon|^{-q}$ the oscillation of $u$ in the mean square is at most of order $|\log\varepsilon|^{-q}$, for a large power $q$. Such a radius is only $C\log|\log\varepsilon|$ scales below the size of the domain.
2. In each of these small balls, use the theorem of De Giorgi and Nash (in the form of a bound of the maximum by the mean square). Its constant is a power of the contrast, so it is a power of $|\log\varepsilon|$.
3. Take $q$ large enough. Then the small radius compensates the bad constant, and $u$ is close to its average in each small ball, at all points.

Why not smaller balls? One needs good balls around all points of the domain, and a bad ball at the length $r$ has a probability of about $\exp(-(\log r)^\beta)$ with $\beta \lt 1$. If the radius is a power of $|\log\varepsilon|$, then there are not many balls, and with a large probability all of them are good. If the radius is a power of $\varepsilon$, then there are too many of them.

It remains to compare the averages of $u$ over these small balls with $\bar u$. Since $u-\bar u$ is small in the mean square, it is also small at every point, but with a worse power. So the paper uses the equation once more. By the first point, the energy of $u$ in every small cube is not larger than it should be. Hence the error in the flux is at most of order $\delta_K$ in each of them, and not only on average. The classical estimates for the Laplacian then show that the averages of $u$ are close to $\bar u$ at every point. The paper does all this up to the boundary. There the boundary data are smoothed first, and the estimates above are also proved for cubes which meet the boundary. This proves Theorem B, with an error of $|\log\varepsilon|^{-\alpha}$ for any $\alpha \lt \frac12$, since $\delta_K$ is of this order up to a small power.

**Theorem C.** The same argument in the interior gives the Hölder estimate with every exponent less than one, in balls above the random length. For the exponent one it is false. Such an estimate would contradict the growth of the diffusivity, because of the slopes in [Step 5](5-regularity.md).

## Where to read more

- Paper: Section 7. The estimate in the mean square is Proposition 7.2, the Caccioppoli inequality is Lemma 7.3, the Lipschitz estimate is Proposition 7.4, and the estimate at all points is Proposition 7.6. The proof of Theorem C is in Subsection 7.5.
- Lean: [`Superdiffusivity.lean`](../SuperdiffusionCLT/Frozen/Section7/Superdiffusivity.lean) (Theorem B), [`LargeScaleHolder.lean`](../SuperdiffusionCLT/Frozen/Section7/LargeScaleHolder.lean) (Theorem C), [`InteriorPointwise.lean`](../SuperdiffusionCLT/Frozen/Section7/InteriorPointwise.lean), and the proofs in [`Section7`](../SuperdiffusionCLT/Section7).

---

[← Step 5](5-regularity.md) · [Overview](../README.md) · [Step 7 →](7-particle.md)

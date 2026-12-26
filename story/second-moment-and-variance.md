# Second moment and superdiffusion

[Overview](../README.md) · [The theorems](theorems.md)

A large mean square distance does not mean that a particle spreads fast. The flow may simply carry it away. This page explains the difference between

- the **annealed second moment** $\mathbb E\mathbf E\big[|X_t|^2\big]$, the mean square distance from the starting point, averaged over the paths and also over the flows, and
- the **variance in a given flow** $\mathbf E\big[|X_t-\mathbf E[X_t]|^2\big]$, which measures how uncertain the position is if one knows the flow.

Here $\mathbf E$ is the mean over the paths in a given flow, and $\mathbb E$ is the mean over the flows. Diffusion is about the second quantity, and we use the word *superdiffusion* only if the variance in a given flow grows faster than $t$.

## A constant velocity

Choose a unit vector $V$ at random, and let the flow be equal to $V$ at all points. Then

$$X_t=t V+\sqrt{2\nu} W_t .$$

The annealed second moment is $t^2+2d\nu t$. It grows like $t^2$, much faster than for a Brownian motion. But in each flow the variance is $2d\nu t$, exactly as without any flow. The particle does not spread faster. It moves away with a velocity which we did not know before we looked at the flow.

![Particles in a constant random velocity: one particle in each of many flows, and many particles in one flow](../figures/drift_constant.gif)

*A constant velocity with a random direction (ν = 1/2, in the plane). All particles start at the cross. Left: each particle has its own flow. The cloud becomes a large ring. Middle: all particles are in the same flow. The cloud moves away, but its size is that of a Brownian motion. Right: the mean square distance over all flows, and the variance in one flow.*

The left picture mixes two kinds of uncertainty: we do not know the flow, and we do not know the path in it. Only the second one is diffusion.

## The two parts of the second moment

In every flow the mean square distance is the sum of the variance and the square of the mean displacement. After averaging over the flows,

$$\mathbb E\mathbf E\big[|X_t|^2\big]=\mathbb E\Big[\mathbf E\big[|X_t-\mathbf E[X_t]|^2\big]\Big]+\mathbb E\Big[\big|\mathbf E[X_t]\big|^2\Big] .$$

The first term is the spreading, and the second one is the drift. So an *upper* bound for the annealed second moment is also an upper bound for the average variance. But a *lower* bound says nothing about the variance, unless one also knows that the drift is small.

## Layers

One may object that a constant velocity is not a typical random flow, since it does not look different at different places. But the drift can also matter if the flow has no preferred direction and averages out in space. A classical example is due to [Matheron and de Marsily 1980](https://doi.org/10.1029/WR016i005p00901). Divide the plane into horizontal layers of thickness one, and choose the velocity in each of them by a coin toss, to the right or to the left with speed one.

The particle diffuses up and down and visits about $t^{1/2}$ layers up to the time $t$. The sum of their velocities does not cancel completely, and the annealed second moment grows like $t^{3/2}$. Two particles in the same flow visit many of the same layers, and so they are carried in the same direction. One can compute that the part of the drift in the second moment tends to

$$\sqrt2-1\approx41\ \text{percent} .$$

The rest is the variance. It also grows like $t^{3/2}$ on average, so in this flow the particle does spread faster than a Brownian motion. But the second moment alone does not show this, and it gives a wrong constant.

![Clouds in four flows of each kind](../figures/drift_clouds.png)

*Clouds of 400 particles which all start at the cross. In each picture the four colors are four different flows, and the large dots are the centers of the clouds. Left: a constant velocity, at the time 40. Middle: layers, at the time 1000 (the vertical scale is stretched). Right: the flow of this paper, at the time 10,000.*

## The flow of this paper

Here the drift is a small part. Theorem A contains both statements. At each large time $t$, except for flows with a very small probability,

$$\mathbf E\big[|X_t|^2\big]\approx2d c_\star^{1/2} t(\log t)^{1/2}\qquad\text{and}\qquad\big|\mathbf E[X_t]\big|^2\leq C t(\log t)^{1/4+\delta} .$$

So the part of the drift is at most of order $(\log t)^{-1/4+\delta}$, and the variance in a given flow grows like $t(\log t)^{1/2}$. This is superdiffusion. The estimate for the mean displacement is a part of the theorem, and [Step 7](7-particle.md) explains how it is proved.

![Particles in the critical flow: one particle in each of many flows, and many particles in one flow](../figures/drift_critical.gif)

*The same comparison as at the top, for the critical flow (ν = 1/2, in the plane). At each time, the unit of length is the typical distance at this time. The large dots are the centers of the clouds. At first the cloud in one flow has its own shape and center. Later one can hardly distinguish the two pictures.*

![The share of the drift in the second moment, for the three flows](../figures/drift_share.svg)

*The part of the drift in the annealed second moment, for ν = 1/2 in the plane. For the constant velocity and for the layers it is computed from a formula. For the critical flow it comes from a simulation with 600 flows, and the light band shows two standard errors. It decreases from 14 percent at the time 1 to about 3 percent at the time 10,000.*

## What the earlier results say

The [earlier rigorous results](../README.md#what-was-known) for the Gaussian free field in the plane are bounds for the annealed second moment. They show that it is larger than $t$ by a factor which grows, and the last of them finds the order $t(\log t)^{1/2}$. We therefore call them bounds for the annealed second moment, and not proofs of superdiffusion. The upper bounds also hold for the average variance. The lower bounds do not exclude by themselves that a part of the growth, or all of it, comes from the drift. That the drift is small in this model follows from Theorem A.

---

[Overview](../README.md) · [The theorems](theorems.md)

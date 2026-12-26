# Figures

[Overview](../README.md)

The pictures are simulations in the plane. They show what the objects of the paper look like, and they are not evidence for the theorems.

**The flow** ([`shells.py`](src/shells.py)). Each shell is a Gaussian field with variance one on a periodic grid with eight cells per unit of length. It is a moving average of independent random numbers, stretched by $3^n$ and interpolated. All shells have the same size. This is close to the model of the paper, but not exactly the same, because of the grid. In the model $c_\star=1/(2\log3)\approx0.455$, and the formula for the diffusivity at the length $3^m$ is $(\nu^2+m)^{1/2}$.

**The particle** ([`shells.c`](src/shells.c)). A random walk with small time steps in the flow of a smooth interpolation of the stream function. The program is compiled when it is first used.

**The variance** ([`spreading.py`](src/spreading.py)). For each of three values of $\nu$ we use nine shells, the same six flows and 250 particles in each flow, which all start from the origin. The dashed lines are $\nu^2+c_\star\log t$. Only the slope comes from the theory, and it is not fitted. For $t \gt 10$ the slopes of the averages over the flows are 0.55, 0.42 and 0.44 for $\nu=0.25$, $1$ and $2$. The variance differs from flow to flow by 6 to 8 %. About 6 % would come from the number of particles alone. At the last time, the averages lie 9 to 26 % above the dashed lines (4 to 12 % if one does not take the square).

**The matrices** ([`matrices.py`](src/matrices.py)). The matrices $\mathbf s$ and $\mathbf s_\star$ of a square are computed from their variational formula with linear finite elements. In each triangle the stream function is replaced by a constant. For these coefficients, finite elements make $\mathbf s$ a little too large and $\mathbf s_\star$ a little too small. On a finer grid, $\mathbf s_\star$ changes by up to about 4 % and $\mathbf s$ by up to about 1.5 % for the squares in `interval.svg`. In `averages.png` the squares have the side 9, there are six shells, $\nu=0.5$, and the grid is coarser. The correlation of neighbouring squares is 0.78 for the average of the stream function and 0.06 for $\mathbf s_\star$. For squares at the distance four it is 0.34 and less than 0.05.

**The solution** ([`flat_data.py`](src/flat_data.py)). The equation in a square of side 243 with the boundary values $x_1$ and six shells, by linear finite elements with three cells per unit of length. The three pictures in `flat.png` have the center in common. In each of them the solution is divided by the slope and by the side of the square, so that one can compare the colors.

**Drift and spreading** ([`drift.py`](src/drift.py), [`drift_data.py`](src/drift_data.py)). For the critical flow we use $\nu=0.5$, nine shells, 600 flows with eight particles in each, and four flows with 400 particles in each. The square of the mean displacement is estimated without the bias which comes from the small number of particles. The time step is 0.02. With the step 0.04 there was a small false mean velocity at large times, because of the grid. It hardly changes the variance. For the layers, the share of the drift is computed by a numerical integration of the exact formula.

| Picture | Program | |
|---|---|---|
| `zoom.gif` | [`zoom.py`](src/zoom.py) | one path, up to the time at which it leaves the square, for $\nu=0.5$ |
| `model.png` | [`model.py`](src/model.py) | three shells, and the sum of seven shells |
| `spreading.svg` | [`spreading.py`](src/spreading.py), [`spreading_data.py`](src/spreading_data.py) | the variance in six flows, for three values of $\nu$ |
| `coupling.svg` | [`coupling.py`](src/coupling.py) | the flow of the coupling $g$, by the formula, with $c_\star=0.5$ |
| `averages.png` | [`averages.py`](src/averages.py), [`averages_data.py`](src/averages_data.py) | averages and matrices of 729 squares |
| `interval.svg` | [`interval.py`](src/interval.py), [`interval_data.py`](src/interval_data.py) | the matrices of random squares |
| `iteration.svg`, `steps.svg` | [`iteration.py`](src/iteration.py), [`steps.py`](src/steps.py) | schematic, no computation |
| `flat.png` | [`flat.py`](src/flat.py), [`flat_data.py`](src/flat_data.py) | one solution at three lengths |
| `cloud.png` | [`cloud.py`](src/cloud.py), [`cloud_data.py`](src/cloud_data.py) | 3000 particles in one flow |
| `drift_constant.gif`, `drift_critical.gif`, `drift_clouds.png`, `drift_share.svg` | [`drift.py`](src/drift.py), [`drift_data.py`](src/drift_data.py) | the second moment and the variance in three kinds of flows |

In `zoom.gif` the curve is $(\nu^2+m)^{-1/2}$ for the side $r=3^m$, by the formula and not from the simulation. In the landscapes of `zoom.gif` and `cloud.png`, eddies which are too small to be seen are left out. The landscape is divided by the diffusivity from the formula, at the side of the picture in `zoom.gif` and at the length of the smallest visible eddies in `cloud.png`. The particles always move in the flow with all shells.

```bash
cd src                                          # needs numpy, matplotlib, Pillow and a C compiler
for a in "0.25 0.04" "1 0.03" "2 0.02"; do      # nu and the time step; several minutes, the results are in data/
  set -- $a; python3 spreading_data.py data/spreading_$1.npz $1 $2; done
python3 averages_data.py data/averages.npz; python3 interval_data.py data/interval.npz
python3 cloud_data.py data/cloud.npz 21; python3 flat_data.py flat.npz 3

python3 spreading.py ../spreading.svg data/spreading_0.25.npz data/spreading_1.npz data/spreading_2.npz
python3 interval.py data/interval.npz ../interval.svg; python3 averages.py data/averages.npz ../averages.png
python3 cloud.py data/cloud.npz ../cloud.png; python3 flat.py flat.npz ../flat.png; python3 model.py ../model.png
for p in coupling iteration steps; do python3 $p.py ../$p.svg; done
python3 zoom.py ../zoom.gif 7 0

python3 drift_data.py data/drift.npz 12         # 12 processes
python3 drift.py constant ../drift_constant.gif; python3 drift.py critical ../drift_critical.gif data/drift.npz
python3 drift.py clouds ../drift_clouds.png data/drift.npz; python3 drift.py share ../drift_share.svg data/drift.npz
```

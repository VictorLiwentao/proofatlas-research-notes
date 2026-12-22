# #378 · Localization of Coulomb energy

The [proof of Lemma 3.1 and Proposition 3.2](../../problems/378/lieb-oxford.tex)
requires an estimate on the difference of two energies. Each energy is
nonnegative before subtraction. In Lean the kernel takes values in the
extended nonnegative reals, so the singularity at coincident points is
retained throughout the calculations.

All declarations are in `ProofAtlas.LiebOxford`.

| Step | Lean declaration | What it establishes |
|---|---|---|
| Intersection of balls | [slice_preserving](../ProofAtlas/LiebOxford/Slices.lean), [volume_lens](../ProofAtlas/LiebOxford/Balls.lean) | Axial slicing gives the exact cubic fraction of the volume shared by two balls of diameter a. |
| Ball potentials | [newton](../ProofAtlas/LiebOxford/Newton.lean), [newton_overlap](../ProofAtlas/LiebOxford/Convolution.lean) | The potential at nonzero separation times the distance equals one minus the overlap. |
| Mixing density | [weight_integral, weight_self, mixture_density](../ProofAtlas/LiebOxford/Mixture.lean) | The weight integrates to one, the potential at zero is 12/(5r), and the density of the ball mixture equals the scaled overlap. |
| Convolution | [uniform_difference, mixture_difference, smeared_zero, split_coulomb](../ProofAtlas/LiebOxford/Convolution.lean) | The difference of two independent uniform ball samples has the required law. The Coulomb kernel equals the retained part plus the doubly averaged potential, including on the diagonal. |
| Positive kernel representation | [coulomb_layers, coulomb_factor](../ProofAtlas/LiebOxford/Layer.lean) | The Coulomb kernel is an integral of products of two ball indicators. |
| Prop. 3.2 | [budget_total, budget_drop](../ProofAtlas/LiebOxford/Budget.lean), [integrate_children, averaged_budget_drop, uniform_depth](../ProofAtlas/LiebOxford/Adaptive.lean) | The budget pays the self-interaction error for a unit-weight cover. Absolute continuity of the integral gives a common finite stopping depth. |

The positive kernel identity uses the reciprocal diameter t as the integration
variable. For distance d > 0, the overlap is zero beyond 1/d. Its integral
from 0 to 1/d is 3/(8d). For d = 0 the overlap is identically one on the
positive half-line. Introducing the center of the ball expresses this overlap
as the integral of two indicators divided by the volume of the ball. This
route to positivity uses only nonnegative integrals.

The variance bound for the smoothed kernel, the integration over child
energies and the stopping induction remain to be connected to the
fixed-particle inequality in [Problem.lean](../ProofAtlas/LiebOxford/Problem.lean).

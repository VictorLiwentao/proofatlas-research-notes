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
| Variance | [smeared_factor](../ProofAtlas/LiebOxford/Positive.lean), [Law.variance](../ProofAtlas/LiebOxford/Variance.lean), [Local.restricted_variance](../ProofAtlas/LiebOxford/Restricted.lean) | Jensen’s inequality on each ball layer and the intensity identity control the omitted energy of any measurable piece. The diagonal contributes 12/(5r) per expected particle before dividing the ordered sum by two. |
| Averaging | [Local.cover_point, Local.split_keep](../ProofAtlas/LiebOxford/Cover.lean), [Local.split_direct, Local.split_energy](../ProofAtlas/LiebOxford/Tonelli.lean) | Each point has weight one. Integrate the two energy components separately over an infinite measure of child balls. |
| Lemma 3.1 | [Local.ball_localization](../ProofAtlas/LiebOxford/BallStep.lean) | The child energy is integrable, and the parent’s advantage is at most 6m/(5r). |
| Prop. 3.2 | [budget_total, budget_drop](../ProofAtlas/LiebOxford/Budget.lean), [integrate_children, averaged_budget_drop, uniform_depth](../ProofAtlas/LiebOxford/Adaptive.lean) | The budget pays the self-interaction error for a unit-weight cover. Absolute continuity of the integral gives a common finite stopping depth. |

The positive kernel identity uses the reciprocal diameter t as the integration
variable. For distance d > 0, the overlap is zero beyond 1/d. Its integral
from 0 to 1/d is 3/(8d). For d = 0 the overlap is identically one on the
positive half-line. Introducing the center of the ball expresses this overlap
as the integral of two indicators divided by the volume of the ball. This
route to positivity uses only nonnegative integrals.

The smoothed factor is the probability of lying in a layer after a uniform
ball displacement. Factoring the two displacements and applying the second
moment inequality avoids interchanging any signed integrals. The final
conversion to real numbers uses finiteness of each of the two energies.

## Stopping and passage to the full measure

The argument in [Stopping.lean](../ProofAtlas/LiebOxford/Stopping.lean)
uses the enclosing radius r/2 for every child. This choice works because
a child ball has radius at most r/2 and the budget estimate controls even
this larger radius. It lets the child budget have a fixed integrand.

* `Local.join` integrates the children's bounds. The moment and the
  budget integrals are finite. The energy is integrable by Lemma 3.1.
* `Local.stop` uses induction on the common number of remaining splits.
  A child with zero mass is covered by the same terminal estimate.
* `valid_of_bounded` in [Limit.lean](../ProofAtlas/LiebOxford/Limit.lean)
  passes to increasing balls by taking limits of the two energy terms
  and of the density moment separately.
* `local_to_global` proves the loss of 5M⁻¹ᐟ³ for arbitrary positive M
  given the terminal estimate for measurable bounded pieces of mass at
  most M. [Effective.lean](../ProofAtlas/LiebOxford/Effective.lean) proves
  these estimates with no further hypotheses, first for M = 1 and then
  for M = t³ at the specified grid level.

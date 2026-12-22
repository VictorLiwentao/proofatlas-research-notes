# Finite radial observations, problem 326

All declarations in this note are in `ProofAtlas.FPP.Lattice`. The references
use the second manuscript. The direction vector is `diamondPoint s`, with
coordinates `((1+s)/2,(1-s)/2)`. Theorem 1.2 concerns the *gauge* at this
point. The radii along those rays are reciprocals of the entries.

## Section 6.1, path length in Lemma 6.1

The proof gives the needed estimate directly, without taking Kesten's
proposition as a hypothesis. The simple paths used below are the finite
search paths in `Paths.lean`. The search removes each visited vertex before
the next recursive search. Finite passage times can be minimized among
these paths.

* `Animal.lean`, `Animal.search_facts` and `Animal.walked_insert`.
  A path of length m visits m+1 vertices. After replacing each vertex by
  the index of its cell of side ℓ, the set T of visited cells is visited
  by a walk of length 2|T| starting at zero, using the step set for H=4.
  At first discovery of a new cell insert a two-step excursion from an
  adjacent old cell. This avoids any assumption that the original coarse
  walk visits each cell just once. Splitting the path at the nonzero edges
  leaves at most one more zero-connected piece than the number of these
  edges.
* `Animal.good_link_short`, `Animal.charge_cells`,
  `Animal.length_or_rare`. In a good cell a zero link cannot reach a point
  at distance 4ℓ. Thus each representative of a zero-connected piece
  accounts for at most 121 good cells. Unless half or more of T is bad,
  the path length is at most 242ℓ² times one plus the number of nonzero
  edges. In the exceptional event it is at most kℓ² for k=2|T|.
* `Kesten.lean`, `Animal.uniform_window`. Replace weights below a by zero
  and the others by one. For every law with mass below a at most ρ, the
  zero-crossing probability is controlled by subcritical exponential decay
  for Bernoulli ρ. A common ℓ makes that probability at most
  (4 · 121)⁻⁴⁸⁴. Applying the earlier independent-color walk bound gives
  probability at most 2⁻ᵏ for the exceptional event at index k.
* `Animal.envelope` and `kesten`. The sum over k of k times the indicator
  of a measurable hull of the exceptional event has finite mean uniformly
  in the law. Together with a times the number of edges of weight at
  least a being bounded by the path cost, this gives
  `length ≤ C * cost + R` almost surely, for all boxes, endpoints and
  search paths simultaneously. Here R is nonnegative and integrable with
  mean at most C. This bound suffices for the resampling comparison.
  The remaining proof of `labelled_lipschitz` is mapped in
  [detours.md](detours.md).

## Section 6.1, Theorem 1.2 upper bound

| Step | Module | Lean declaration |
| --- | --- | --- |
| Concentration on a finite set of cardinality at most k | Atoms | `FewAtoms` |
| Remove zero labels. Express the law as an exact positive finite sum of Dirac measures | Atoms | `Atoms.labels_of_few`, `Atoms.few_of_labels` |
| Countable cover by the subcritical patches of Lemma 6.1 | Atoms | `Atoms.small_mass`, `Atoms.exists_patch`, `Atoms.few_iff` |
| Homogeneous gauge agrees with the time constant on the entire plane | AtomData | `gauge_limitShape` |
| Remove the first probability and bound the distortion of reinserting it | AtomData | `Atoms.addProb_dropProb`, `Atoms.dist_addProb_le` |
| Exact chart cover of any d-coordinate image | AtomData | `Atoms.observations_eq` |
| Hausdorff dimension on a chart with j+1 labels is at most 2j+1 | Dimension | `Atoms.dimH_graph_le` |
| Countable stability and the ambient dimension bound | Dimension | `dimH_observations_le`, `dimH_radialData_le` |
| Zero d-dimensional volume when d is greater than 2k−1 | Dimension | `volume_radialData_eq_zero` |
| Dense complement, even after adjoining the zero profile | Dimension | `dense_compl_observations_zero` |

The countable cover uses one index n to make the location bound grow, the
probability floor and the small-weight threshold shrink, and the allowed
mass below the threshold increase to the bond threshold. Continuity from
above of each law gives membership for all sufficiently large n. Rational
values of the upper mass bound are unnecessary here. The domain of each
chart is a subset of a product of two real coordinate spaces of dimensions
j+1 and j. The Lipschitz bound on the restricted domain follows from
`labelled_lipschitz` and `Atoms.dist_addProb_le`. No assertion about the
regularity of the observation map outside this domain is used.

The upper bound applies to arbitrary sampling points, including repetitions.
These proofs establish no general lower bound or interpolation theorem.

## Section 8, compactness and exclusion

`CompactAtoms.lean` proves compactness by retaining both a list of k scaled
locations and a normalized law. The condition that the law be concentrated
on the list is closed. Indeed, if a point in the limiting support lies
outside the list, disjoint neighborhoods separate that point from the
finitely many locations. The Portmanteau inequality forces nearby laws to
give positive mass to the neighborhood missing all nearby locations. This
proves `Atoms.incidence_closed`. Compactness of the normalized law family and
the location cube gives `Atoms.incidence_compact`. The equivalence
`Atoms.incidence_iff` includes repeated or unused entries.

For any positive bound M, `boundedData_eq` identifies the observation
vectors of laws supported on at most k points in [0,M], with zero adjoined,
as the rescaled image of this compact set with zero adjoined. The proof
uses `planeTime_eq_zero_of_supercritical` at and above the bond threshold.
Joint continuity on normalized laws yields `boundedData_compact`.
Theorems `boundedData_dimH_lt`, `dense_compl_boundedData` and
`boundedData_avoid_box` show that every nonempty open target set in more
than 2k−1 coordinates contains a closed box of positive side lengths
avoiding all these laws. This applies in particular to M=k and d=2k.

`FewAtoms.eventually_bounded` shows that every finite competitor appears
in all sufficiently large stages. The theorem `no_finite_competitor`
therefore needs separation only along an unbounded subsequence of stages.
This proves the obstruction in §8. The existence, interpolation and
effectivity of a separating family are separate assertions.

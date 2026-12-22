# #259 · Interpolation and the sharp Sobolev topology

[Manuscript §6](../../problems/259/paper.tex) · [Main theorem and geometry](259.md)

## The norm and its topology

[Area](../ProofAtlas/Nirenberg/Area.lean) proves `Surface.total_eq_four_pi` and `Surface.average_eq_integral`. The stereographic density is 4/(1+|p|²)² and the normalizing divisor is 4π. Thus `Surface.pairing` integrates products with respect to the normalized round area used throughout the manuscript.

The remaining declarations are in `ProofAtlas.Nirenberg.Interpolation`. [Negative](../ProofAtlas/Nirenberg/Negative.lean) uses the Hilbert sequence space `lp (fun _ : Mode => ℝ) 2` in Mathlib. Each harmonic coefficient fᵢ is represented by fᵢ / √((1+λᵢ)ˢ) for the H⁻ˢ norm. Every real square summable sequence is allowed as a target. The equality `negative_hasSum` proves that squared ℓ² distance is exactly the sum of the squared coefficient differences with weight (1+λᵢ)⁻ˢ. In particular the series converges. The set `atFloor` contains the images of all curvatures of smooth reciprocal factors v ≥ b. The closure operator is Mathlib's `closure` for the norm topology.

## Theorem map

| Manuscript step | Source and declaration | Verified conclusion |
|---|---|---|
| §6, linear cost for narrow oscillations | [LinearCost](../ProofAtlas/Nirenberg/LinearCost.lean) · `roundNorm_lap_band`, `lap_linear`, `linear_cost` | For degree m ≤ DL and uniform deviation from c at most C/L, the curvature has L² norm at most BL. Here B depends only on D,C,c. |
| Theorem 1.2 | [Exact](../ProofAtlas/Nirenberg/Exact.lean) · `prescribed_constant`, `linear_matches`, `interpolation_cost` | Uniformly small oscillations produce exact matches of linear cost. The theorem also gives the two cases for the asymptotic infimum. |
| §6, every cutoff | [SharpTopology](../ProofAtlas/Nirenberg/SharpTopology.lean) · `all_linear_matches` | A single bound C(L+1) works for every L, including L = 0. Match to the higher cutoff L+N, where N is large enough for the asymptotic estimate. |
| Corollary 6.2, H⁻¹ | [Negative](../ProofAtlas/Nirenberg/Negative.lean) · `closure_one` | For smooth K, membership in the strong H⁻¹ closure is equivalent to a realization at that floor. The proof combines the positive dual gap with attainment. |
| Corollary 6.2, approximation | [Negative](../ProofAtlas/Nirenberg/Negative.lean) · `Match.negative_tail`, `Match.negative_rate`, `negative_dense` | Matching through degree L with L² cost ≤ CL gives squared H⁻ˢ error ≤ (C+‖K‖₂)²/(L²)ˢ⁻¹. Finite harmonic polynomials are dense in the whole space. |
| Corollary 6.2 | [SharpTopology](../ProofAtlas/Nirenberg/SharpTopology.lean) · `closure_gt_one`, `sharp_topology` | For every b > 0 and every real s > 1 the strong H⁻ˢ closure is the entire space. The combined theorem includes the H⁻¹ characterization. |

The linear curvature estimate uses the exact identity Q(v) = v² + 2vΔv − Δ(v²)/2. The Laplacian has L² operator norm at most m(m+1) on harmonics through degree m. Subtract c from v and c² from v² before applying the bound. Both differences are uniformly O(1/L), and v² has degree at most 2m. This yields O(L) for both Laplacians. For the density conclusion, matching through L leaves only modes with 1+λᵢ ≥ L². The negative norm tail then tends to zero for every fixed s > 1. The estimate for a smooth target need not be uniform over targets. Rescaling arbitrary finite truncations of an ℓ² vector and synthesizing a polynomial yields density without such uniformity.

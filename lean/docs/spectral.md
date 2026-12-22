# Nirenberg spectral matrix

[Lean source](../ProofAtlas/Nirenberg/Spectral.lean) · [Paper](../../problems/259/paper.tex)

Names in the first table are in `ProofAtlas.Nirenberg.Spectral`. Theorem 1.1 is `Spectral.Series.spectral_characterization` in [Main.lean](../ProofAtlas/Nirenberg/Main.lean). See the final sections below for the steps relating the finite calculations to the geometric problem.

| Paper | Lean declarations | What is proved |
| --- | --- | --- |
| §1.1, coordinate shifts | `jacobi`, `act`, `act_diagonalization` | The one-coordinate matrix has the two square-root weights in the raising and lowering formula. Tensoring its real orthogonal eigenbasis diagonalizes all shifts at once on the large box. |
| (1.4), (1.5), (1.6) | `Data.V`, `Data.R`, `Data.unshifted`, `Data.testMatrix` | The curvature polynomial is evaluated in the matrix algebra before taking the submatrix of total degrees through n³. |
| §1.1, eight-step cutoff | `Stable.mul`, `Data.unshifted_stable`, `Data.testMatrix_enlarge` | Enlarging the coordinate box beyond n³ + 8 leaves all entries of the final matrix unchanged. This includes the squared curvature term. |
| (1.3), finite expression | `Data.complete_square`, `Data.testMatrix_hermitian`, `Data.rho` | The unshifted polynomial minus the scalar shift equals the reward less the squared residual penalty. The compressed matrix is real symmetric. |
| Lemma 3.1, finite alternative | `mass_nonneg`, `mass_total`, `largest_spec`, `Data.rho_rayleigh`, `Data.lower_certificate` | The shifted top eigenvalue is an attained maximum of a finite weighted average of the penalized objective. Each nonzero test vector gives a lower bound. |
| Proposition 3.2, point selection | `Data.exists_node_ge_rho` | At least one node attains a pointwise score at least as large as the shifted top eigenvalue. |

## Finite quadrature argument

Write U for the tensor product of the orthogonal eigenvector matrices of the one-coordinate Jacobi matrix. A coordinate shift is conjugate by U to the diagonal matrix of the corresponding coordinate of the product grid. Conjugation preserves products and linear combinations, so this diagonalizes the entire polynomial before compression. For a vector x in the compressed space let P be the inclusion into the box. Its weights at the nodes are the squares of the entries of UᵀPx. They sum to xᵀx. Subtraction of the scalar shift therefore completes the square at each node. The ordinary finite-dimensional Rayleigh principle gives the stated maximum.

This argument avoids a Gaussian integral for the point selection step. It does not identify a Gaussian expectation for arbitrary input polynomials. The formal `Data` fields are the target coefficients, eigenvalues, distinguished constant mode and two triple-integral tables, with arbitrary finite index types. The next sections construct test vectors for increasing n, estimate their scores and specialize the tables to real harmonics. The finite result does not give compactness for the metrics or the upper bound in the limit.

## Dimension and invariance in §§1.1 and 3

[Dimension.lean](../ProofAtlas/Nirenberg/Dimension.lean) gives a bijection `lowSym` from the retained multi-indices to multisets with exactly m entries on d+1 labels. The extra label fills the unused degree. Thus `hermite_dimension` proves the binomial count for m = n³ and d = 1+(n+1)².

The invariance proof works in the same finite coordinate box as the actual matrix. It allows independent orthogonal changes within degrees at each of the three harmonic cutoffs. The basis through 2n retains the constant 1.

| Step | Proof |
| --- | --- |
| Degree cutoff and commutator | [Ladder.lean](../ProofAtlas/Nirenberg/Ladder.lean) gives `Ladder.create_adjoint`, `create_add` and `commute` for creation and annihilation below the upper boundary. [Rotated.lean](../ProofAtlas/Nirenberg/Rotated.lean) proves `commute_rotated` for their orthogonal linear combinations. |
| Orthogonal substitution of the d coordinates | [Correspondence.lean](../ProofAtlas/Nirenberg/Correspondence.lean) defines `Ladder.Corr` by starting with the vector at multi-index zero, applying corresponding creation operators and taking linear combinations. `Corr.inner` proves preservation of dot products. `basis_partner` supplies every multi-index basis vector. [BasisInvariance.lean](../ProofAtlas/Nirenberg/BasisInvariance.lean) proves `Data.orthogonal_substitution`. The two **compressed** matrices are conjugate by an orthogonal matrix that depends only on n and the substitution. |
| Changes of harmonic basis | [Rebase.lean](../ProofAtlas/Nirenberg/Rebase.lean) proves `contract_tensor` for three indices of a Gaunt tensor and `tensor_weight` for the Laplacian weights. [TableInvariance.lean](../ProofAtlas/Nirenberg/TableInvariance.lean) defines `Data.rebase` by rotating the two Gaunt tables and the target vector. `Data.WithinDegrees.polynomial` proves equality of the uncompressed polynomial after rotating the harmonic coordinates, leaving the scalar coordinate fixed. `eigenvalues_eq` gives the entire spectrum, and `rho_eq` gives the shifted test value. |

The geometric specialization includes every real orthogonal transformation U of the ambient three-dimensional space. [Spatial.lean](../ProofAtlas/Nirenberg/Spatial.lean) defines `Harmonic.Spatial.rotate` on the unit sphere. The proof `pull_mem` shows that pullback preserves polynomial degree, and `lap_pull` verifies covariance of the Laplacian in the two charts by induction on polynomial expressions. [SpatialPairing.lean](../ProofAtlas/Nirenberg/SpatialPairing.lean) proves invariance of the normalized integral first for each harmonic and then by uniform density for all continuous functions. The matrix `action U n` is the orthogonal action on the actual basis through degree n. [SpatialInvariance.lean](../ProofAtlas/Nirenberg/SpatialInvariance.lean) proves `gaunt_action` and `table_action` by transforming all three factors in each triple integral. For every continuous K the theorems `eigenvalues_rotate`, `rho_rotate` and `spectralScore_rotate` identify respectively the entire spectrum, the shifted top eigenvalue and the score sequence for K and K ∘ rotate U.

[Equivariance.lean](../ProofAtlas/Nirenberg/Equivariance.lean) extends the geometric verification. `truncation_pull` proves that harmonic projection commutes with rotation and `orders_pull` proves exact equality of each finite weighted norm. Thus `smooth_rotate` and `lapSphere_rotate` hold for arbitrary smooth inputs. `realizes_rotate` gives an explicit transformed metric through the Gauss curvature formula. The inverse transformation proves `prescribable_rotate` for every target. For smooth K, `beta_rotate` proves equality of β by uniqueness of the spectral limit.

## A finite alternative for translations in §4

`Coherent.translated_coordinates` constructs one nonzero vector x of total degree at most n³ for n ≥ 4096, at most (n+1)² harmonic inputs, and every translation μ with ∑ μᵢ² ≤ n³/2. For each coordinate j the weighted average of (zⱼ − μⱼ)⁸ at the quadrature nodes z is at most 253. The weights are those of the same Rayleigh quotient as above. This estimate is uniform in the number of coordinates.

* `Coherent.down_centered` and `Coherent.down_power` prove the commutator identities on supported vectors. The hypothesis excluding the top coordinate is essential because the trace of a finite commutator is zero.
* For coordinate μ use the recurrence c₀ = 1 and cₖ₊₁ = μcₖ/(2√(k+1)). Truncate the vector at r = ⌈μ²⌉ + ⌊n/8⌋. By `Coherent.state_error` the defect of the lowering eigenvector is exactly −μcᵣ/2 in the last retained entry. `Coherent.state_moment` gives the centered Gaussian moment recurrence with this boundary term included.
* `Coherent.coeff_tail`, `Coherent.power_bound` and `Coherent.moment_error` bound each recurrence error through order eight by the squared vector norm. The bounds on the second, fourth, sixth and eighth normalized moments obtained successively are 2, 7, 36 and 253. `Coherent.state_eighth` gives the last bound for the actual quadrature.
* `Coherent.product_coordinate` computes a coordinate marginal of the product vector. `Coherent.cutoff_budget` proves that the sum of the truncation indices fits in n³. `Coherent.restricted_product` shows that restricting to the admissible total degree preserves the norm and all quadrature weights.

The finite argument bypasses the Gaussian density approximation of Lemma 4.2. That auxiliary approximation is not a dependency of the proof. The final rate theorem recovers the constants and starting index of Proposition 4.3.

### Mixed noise moment and the lower bound

[Lower.lean](../ProofAtlas/Nirenberg/Lower.lean) uses the same spectral namespace. `Coherent.Mode n` has 2ℓ + 1 entries per degree ℓ through n. `Coherent.card_mode`, `Coherent.sum_strongWeight` and `Coherent.sum_weakWeight` verify the mode count and both Sobolev weight sums. Write S and W for the squared H² and H¹ lengths, respectively, of the noise Xₙ(z − μ), including the scalar coordinate. `Coherent.translated_mixed` proves that the same vector x satisfies

$$
\mathbb E_x[(a+S)^3(b+W)] \le 253(a+5)^3(b+2h(n)/n^2)
$$

for every pair of nonnegative offsets a,b. The expectation uses the normalized quadrature weights. Two applications of Cauchy–Schwarz give this estimate from the individual moments. Independence is unnecessary in that step.

For C ≥ 1 let D be the maximum of zero and the finite grid ratios of the squared residual to $(C+S)^3(C/n^2+W)$. Then `Data.translated_lower` proves

$$
\rho_n\ge (1-1/n)(\mu_*/n)^2 -
253(1+D)(C+5)^3(C+2h(n))/n .
$$

This applies unconditionally to the finite tables in the stated range of dimensions, n and translations. The uniform bound on D for translates of projected realizing profiles comes from multiplication estimates and control of the projection error.

### Separating multiplication estimates from the residual

[Products.lean](../ProofAtlas/Nirenberg/Products.lean) proves an explicit estimate of D. `Product.Pairing.bound` takes the supremum of the squared output norm over the product of two weighted unit balls. `Product.compact_ellipsoid` and `Product.Pairing.estimate` establish boundedness and rescale the estimate to arbitrary inputs. All weights used by the application are positive at positive n and for nonnegative Laplace eigenvalues.

The polarizations `Data.vProduct` and `Data.rProduct` symmetrize the two quadratic formulas, so `Data.v_difference` and `Data.r_difference` hold even for nonsymmetric input tables. Write P for `Data.productConstant`, the product of the squared norms for the three maps

* the reciprocal profile pairing from H² × H² to H²,
* the same pairing from H² × H¹ to H¹,
* the curvature pairing from H² × H¹ to H⁻¹.

The scalar input coordinate is included. Write E for `Data.centerError`, the squared H⁻¹ error at the translated center. `Data.curvature_product` bounds the squared variation between any two inputs. `Data.residualScale_le` then gives D ≤ 216P + 2n²E whenever the squared strong norm of the center is at most C. Finally, `Data.lower_via_products` substitutes this bound in the inequality for ρₙ for all n ≥ max(4096,2C). The sphere estimates below give uniform control of P and n²E.

### Projection and the lower limit

[Projection.lean](../ProofAtlas/Nirenberg/Projection.lean) and [LowerLimit.lean](../ProofAtlas/Nirenberg/LowerLimit.lean) relate these weighted norms to the coefficient spaces of [Compactness.lean](../ProofAtlas/Nirenberg/Compactness.lean). The following results use the `Spectral.Series` namespace, except for `Harmonic.H2Bound`.

| Step | Checked statements |
| --- | --- |
| Translation to the finite matrix variables | `translation_a`, `translation_c`, `translation_strong`, `translation_weak_diff` compute the scalar, all coefficients and both norm expressions. |
| Consistency of truncation | `table_V` and `table_R` match the two polynomial stages. `R_padding` proves that extending by zero does not change any curvature coefficient when Gᵢₚᵩ vanishes for degrees ℓᵢ > ℓₚ + ℓᵩ. |
| H² projection tail | `Harmonic.H2Bound.tail` gives a squared H¹ error at most C/n² for squared H² norm at most C. |
| Center error | `truncation_error` compares the outputs at n and m ≥ n using the product constant at m. If these constants are eventually bounded, `curvature_converges` gives a limit K coordinatewise and `center_rate` gives E = O(n⁻²). |
| Passage to the limit | `harmonic_div` proves h(n)/n → 0 by Cesàro convergence. `lowerValue_le` and `profile_lower` show that for each profile (a,f) with f in H², the shifted top eigenvalue for its coefficient limit eventually exceeds every b < a² under the degree support and bounded product hypotheses. |

The arrays in this argument are supplied as numerical data. For the sphere `Harmonic.gaunt_supported` proves the degree support hypothesis. The uniform multiplication estimates are proved below. Identifying the coefficient limit with the geometric curvature is a separate step in [ProfileLimit.lean](../ProofAtlas/Nirenberg/ProfileLimit.lean).

### Upper selection

[Upper.lean](../ProofAtlas/Nirenberg/Upper.lean) reverses the transformation from a finite node to a finitely supported harmonic profile. Under the degree support rule, `Series.score_identity` shows that the subtracted sum is n times the **full** squared H⁻¹ error against the projection of the target. At a positive level `Series.select` finds such a profile with a pointwise score at least the spectral score. The estimate uses the uncompressed polynomial and the actual shifted eigenvalue.

For a positive threshold exceeded infinitely often, `Series.select_subseq` extracts a strictly increasing sequence of levels and profiles with scalar rewards above the threshold. Its last implication records exactly where the geometric energy inequality is needed. If the fourth power of each selected reward is bounded by three times the squared dual curvature norm, the curvatures converge to the unprojected target in H⁻¹. [Coercivity.lean](../ProofAtlas/Nirenberg/Coercivity.lean) relates that bound to the two test identities and cubic estimate. For the geometric specialization and compactness up to a smooth metric see the following sections.

### Geometric interpretation of the spectral tables

These names are in `ProofAtlas.Nirenberg.Surface` and `ProofAtlas.Nirenberg.Harmonic`.

| Paper | Sources and checked results |
| --- | --- |
| Normalized area and integration by parts | [Decay.lean](../ProofAtlas/Nirenberg/Decay.lean) proves `gradient_decay` by comparing the two stereographic charts. [Green.lean](../ProofAtlas/Nirenberg/Green.lean) proves `total_pos` and divides the area integral by this finite mass. The boundary integrals of the flux on growing squares tend to zero by `derivative_integral_limit`. This gives `green`, `green_swap` and `eigenfunction_orthogonality`. |
| §1.1 real orthonormal harmonics | [Normalization.lean](../ProofAtlas/Nirenberg/Normalization.lean) defines `Yhat`, with `Yhat_zero` the constant 1 and `lap_Yhat` the Laplace equation. [Azimuth.lean](../ProofAtlas/Nirenberg/Azimuth.lean) proves skew symmetry of vertical rotation by `pairing_az`, computes its action by `az_tower` and separates different angular orders within a degree. [Orthonormal.lean](../ProofAtlas/Nirenberg/Orthonormal.lean) proves nonvanishing from the recurrence and establishes `Ynorm_pos` and `pairing_Yhat`. |
| (1.4)–(1.5) | [Reconstruction.lean](../ProofAtlas/Nirenberg/Reconstruction.lean) proves `synth_coefficient`, `coefficient_R` and `synth_R` for the Gaunt table of these harmonics. |
| Lemma 2.1, Proposition 3.2 | [Bessel.lean](../ProofAtlas/Nirenberg/Bessel.lean) proves `bessel`, `bessel_l2` and `pairing_energy` by finite orthogonal subtraction. The dual estimate pairs a polynomial with an arbitrary smooth test function. [MetricSelection.lean](../ProofAtlas/Nirenberg/MetricSelection.lean) applies it to the two geometric test identities in `polynomial_estimates` and extracts actual spherical metrics in `select_metrics`. |

### Uniform Sobolev estimates and the actual product constants

The following steps supply the uniform bound on P used in the lower limit. The norms are squared throughout. None of the bounds depends on the degree cutoff.

* [Rotation.lean](../ProofAtlas/Nirenberg/Rotation.lean) proves that each of the three infinitesimal rotations preserves the space through degree n by induction on products of coordinates. `Rotation.skew` proves skew symmetry by Green's identity. [Addition.lean](../ProofAtlas/Nirenberg/Addition.lean) derives `spin_pair` from the metric in coordinates, and proves `addition_diagonal`, the identity that the sum of the squared normalized harmonics at degree ℓ is 2ℓ+1. Indeed each rotation annihilates the sum through degree n by skew symmetry. Green's identity kills the nonconstant coefficients of that sum, and integration gives the constant.
* [Sobolev.lean](../ProofAtlas/Nirenberg/Sobolev.lean) proves `Harmonic.Sobolev.linfty`, the pointwise square estimate by 256 times the squared H² norm. The proof bounds the series of √(2ℓ+1)/(1+ℓ(ℓ+1)) by 16 using a telescoping comparison. [L4.lean](../ProofAtlas/Nirenberg/L4.lean) uses the same series to bound the squared L² norm of fg by 256 times the product of squared H¹ norms in `mul_l2`. For each pair of degrees, integration costs at most the smaller of the two dimensions.
* [Derivatives.lean](../ProofAtlas/Nirenberg/Derivatives.lean) establishes the exact recursion `normSq_succ`. The squared Hᵏ⁺¹ norm is the sum of the squared Hᵏ norms of the polynomial and its three infinitesimal rotations. [Multiplication.lean](../ProofAtlas/Nirenberg/Multiplication.lean) uses Leibniz's rule and this recursion. `strong_weak` bounds H² × H¹ → H¹ by 3328 and `strong_strong` bounds H² × H² → H² by 43264.
* [Polar.lean](../ProofAtlas/Nirenberg/Polar.lean) proves `polar_bound` for the bilinear curvature expression fg + fΔg + gΔf − Δ(fg)/2. Testing against p transfers the weak derivative term to fp. The resulting bound from H² × H¹ to H⁻¹ is 53248. The maximizing dual test can be taken in the finite harmonic space.
* [TablePairings.lean](../ProofAtlas/Nirenberg/TablePairings.lean) identifies both finite products in `Spectral.Series.vPair_real` and `rPair_real`. [GauntBound.lean](../ProofAtlas/Nirenberg/GauntBound.lean) proves `products_gaunt_le` for every positive n, including the scalar coordinate. `products_gaunt` supplies the exact eventual bound required by `profile_lower`.

### The explicit lower rate of Proposition 4.3

[ProfileRate.lean](../ProofAtlas/Nirenberg/ProfileRate.lean) proves `Spectral.Series.profile_rate`. Assume a smooth w with curvature K for the profile a²+w², C ≥ 1 and squared H² norm of w at most C²−a². For every n ≥ 64C² the positive part of the shifted top eigenvalue is at least a² − 10²¹ C⁸ h(n)/n. The construction works independently of a bound on the L² norm of K.

For n < 4096 the asserted right side is nonpositive. For larger n, `Coherent.harmonic_eight` gives h(n) ≥ 8 by grouping dyadic ranges. Set D = C² and use P = 53248(2+2×43264)(2+2×3328). The sharper profile estimate `Data.profile_min` retains D⁴ in the numerator. The projection contribution to the squared center error is at most 32PD⁴/n² by `center_rate`. Thus `Data.scale_rate` bounds the residual scale by 280P. In `loss_bound` the inequalities D+5 ≤ 6D and D+2h ≤ 17Dh/8 suffice to obtain the stated constant. The formalization proves the necessary multiplication estimates with different intermediate constants from the paper.

### Compactness and Theorem 1.1

For details of the full compactness argument see [the main mapping](259.md). The following are the stages using the Sobolev estimates in this note.

1. [WeakEquation.lean](../ProofAtlas/Nirenberg/WeakEquation.lean) gives `Family.h2_limit`. [ContinuousLimit.lean](../ProofAtlas/Nirenberg/ContinuousLimit.lean) gives a continuous limit of the logarithmic factors in `Family.continuous_limit`, with the elliptic equation in each harmonic mode.
2. [Orders.lean](../ProofAtlas/Nirenberg/Orders.lean) uses the derivative recursion to prove `Sobolev.algebra` at every integer order k ≥ 2 and `smooth_orders` for smooth inputs. [Exponential.lean](../ProofAtlas/Nirenberg/Exponential.lean) bounds the polynomial (1 + 2Pₙv/n)ⁿ in Hᵏ whenever v has the corresponding coefficient bounds. `expPoly_limit` proves convergence to exp(2v) given uniform convergence of the projections. [Bootstrap.lean](../ProofAtlas/Nirenberg/Bootstrap.lean) passes the bounds to K exp(2v) by dominated convergence. Each nonconstant coefficient of the equation then gains two derivatives. `Harmonic.bootstrap` gives finite Sobolev sums bounded at all orders.
3. [SmoothLimit.lean](../ProofAtlas/Nirenberg/SmoothLimit.lean) proves `Sobolev.smooth_of_all_orders` by differentiating the uniform limits of rotation derivatives. [Strong.lean](../ProofAtlas/Nirenberg/Strong.lean) supplies convergence in H¹. [Closure.lean](../ProofAtlas/Nirenberg/Closure.lean) proves `metric_compactness` and `beta_attained`.
4. [SpectralLower.lean](../ProofAtlas/Nirenberg/SpectralLower.lean) proves `Series.eventual_lower`. [Main.lean](../ProofAtlas/Nirenberg/Main.lean) identifies the matrix in `Series.spectralScore_eq`, derives `frequent_floor` by compactness and proves `eventual_upper`. The conjunction `spectral_characterization` includes convergence to β(K), the equivalence between prescription and strict positivity of β(K), and attainment when positive.

### Low frequencies of the perturbations in §6

The proof of the interpolation estimate uses polynomial masks and a finite harmonic calculation. These results are in `ProofAtlas.Nirenberg.Interpolation`. For an axial coordinate u, set b = 1−u² and W = Tₙ(u), where Tₙ is the Chebyshev polynomial of the first kind. The choice of mask b¹⁶ replaces the smooth cutoff at the poles. The estimate needed in the fixed point argument has a fixed inverse power of n. The argument here does not claim arbitrary inverse powers for this fixed polynomial mask.

| Paper step | Formal proof |
| --- | --- |
| (6.1), restriction to a single axis | [Chebyshev.lean](../ProofAtlas/Nirenberg/Chebyshev.lean) proves `Axis.wave_mem`, `Axis.wave_bound`, `Axis.wave_grad` and `Axis.wave_lap`. In particular ΔW = −n²W − uTₙ′(u). |
| Transfer of derivatives to the test polynomial | [WaveCalculus.lean](../ProofAtlas/Nirenberg/WaveCalculus.lean) proves `grad_parts`, `Axis.mask_grad` and `Axis.mask_lap`. [WaveTransfer.lean](../ProofAtlas/Nirenberg/WaveTransfer.lean) gives `Axis.transfer_identity`. Pairing bʳ⁺¹W against (Δ+n²)φ is the same as pairing bʳW against a first-order operator on φ of degree at most deg φ + 2. |
| Low-mode decay | [WaveNorm.lean](../ProofAtlas/Nirenberg/WaveNorm.lean) proves `sup_band`, `mul_band`, `lap_band` and `Axis.cross_band`. In [WaveResolvent.lean](../ProofAtlas/Nirenberg/WaveResolvent.lean), `resolvent` explicitly inverts Δ+n² on the low-degree subspace. Iterating the transfer gives `Axis.wave_low`. If deg φ ≤ m, r ≤ 16 and n ≥ 2(m+2r+1), the absolute pairing of bʳW with φ is at most (5000/n)ʳ times its L² norm. |
| Low modes of a squared wave | [WaveCurvature.lean](../ProofAtlas/Nirenberg/WaveCurvature.lean) proves `curvature_mul_val`, `Axis.curvature_mask_val` and `Axis.ripple_eq`. For any amplitude A the exact identity Q(AW) = W² Q(A) − n²A² − A²uT₂ₙ′(u)/4 isolates the doubled frequency. With A = b¹⁶a, Q(A) = b³²(Q(a)−32a²). Thus the term containing the polynomial derivative also has enough mask powers for the transfer. |
| Combining the frequencies | [WaveMixed.lean](../ProofAtlas/Nirenberg/WaveMixed.lean) transfers the derivatives in the mixed term to the lower-frequency input and the test. [WaveIncrement.lean](../ProofAtlas/Nirenberg/WaveIncrement.lean) proves `Axis.abs_ripple` and `increment`. These apply first to a constant, then to a constant plus the first wave. |

In `increment`, take v and a of degrees at most m and d, respectively, and let P denote projection through degree L. For n ≥ 2(m+2d+L+160), the L² norm of

$$
P\left(Q(v+AW/n)-Q(v)+A^2-\frac{Q(A)}{2n^2}\right)
$$

is at most $100\cdot 5000^{16}(\|v\|_2+\|a\|_2)\|a\|_2/n^3$, where these norms are L² norms. The correction Q(A)/2 agrees with the numerator in the paper by the product rule. This bound uses polynomial amplitudes a. The full interpolation argument separately estimates the truncated amplitudes and constructs the correction.

### All entries of the first matrix in §7

[FirstMatrix.lean](../ProofAtlas/Nirenberg/FirstMatrix.lean) proves `Spectral.First.matrix_exact` for the Gaunt table of the actual normalized spherical harmonics and the coefficients of the zero function. Its `firstOrder` is a bijection from six indices onto the whole compressed Hermite basis. The ordering is the constant, the scalar coordinate, the constant spherical harmonic coordinate, then the degree-one coordinates in the order z, x, y. With this order the matrix is exactly

$$
-\frac{1}{154791}\operatorname{diag}(51543048,280717266,209029776,60413776,60413776,60413776).
$$

The proof compares the full matrix to a finite sum over the tensor quadrature. It uses the following identities in the namespace `Spectral.First`.

| Step | Formal proof |
| --- | --- |
| Curvature on a linear harmonic | [FirstPolynomial.lean](../ProofAtlas/Nirenberg/FirstPolynomial.lean) defines `spot`, `penalty`, and `firstScore`. In [FirstLinear.lean](../ProofAtlas/Nirenberg/FirstLinear.lean), `linear_synth` gives the harmonic polynomial as b + y, where y is linear on the sphere. Its squared amplitude s is one third of the sum of the squares of the three degree-one coordinates. Its Laplacian is −2y and squared gradient is s−y². The identity `field_spot` computes the curvature of a²+(b+y)² as a quartic in y. |
| Negative Sobolev norm | [FirstZonal.lean](../ProofAtlas/Nirenberg/FirstZonal.lean) proves `zonal_energy`. On powers of y the Laplacian is triangular, so one can invert 1−Δ explicitly on the quartic. Green's identity gives zero odd moments and the average of $y^{2m}$ as $s^m/(2m+1)$, including the case s = 0. Pairing the quartic with its inverse yields `penalty`. This gives `first_score` for every input vector. |
| Jacobi moments | [FirstUnivariate.lean](../ProofAtlas/Nirenberg/FirstUnivariate.lean) proves `univariate` from the Hermite recurrence at 10 levels. For row indices i,j ≤ 1 the degree n entry is the vacuum moment at n+i+j, covering all powers through 10. |
| Multivariate sum | [FirstGaussian.lean](../ProofAtlas/Nirenberg/FirstGaussian.lean) proves `gaussian` by an exact polynomial identity after scaling by 48759165. Tensor factorization evaluates each monomial. A differing coordinate between two distinct basis vectors makes its moment odd and hence zero. The six diagonal sums reduce to integer identities checked by the kernel. [FirstMatrix.lean](../ProofAtlas/Nirenberg/FirstMatrix.lean) transports this calculation back to the compressed matrix by reindexing the quadrature. |

### The level 64 check in §7

[FirstMeasure.lean](../ProofAtlas/Nirenberg/FirstMeasure.lean) defines the product weights `Spectral.Round.μ` using the unit coordinate vector at degree zero in each unshifted coordinate. [FirstVacuum.lean](../ProofAtlas/Nirenberg/FirstVacuum.lean) proves `Spectral.Round.vacuum_moments` for any real linear form on a finite index set, with at least nine Hermite levels per coordinate. If the coefficient squares sum to V, its fourth and eighth moments are exactly 3V² and 105V⁴. This supplies the fourth- and eighth-moment factors used for the field and its derivatives.

For the proof, tensor diagonalization identifies each moment with the degree-zero entry of a power of the linear combination of Jacobi matrices. On the vector obtained by applying the combination r times, only degrees at most r occur. The creation and annihilation commutator then gives the recurrence Mᵣ₊₂ = (r+1)VMᵣ whenever the number of levels exceeds r+1. This justifies the Gaussian factors directly in the finite matrix.

import ProofAtlas

namespace ProofAtlas.Checkpoints

alias localization := LiebOxford.budget_drop
alias momentEstimate := LiebOxford.score_loss

alias curvature := Nirenberg.gauss_density
alias radialMinimum := FPP.rowValue_isLeast
alias transfer := LiebOxford.Transfer.exists_improving_move

alias reciprocal := Nirenberg.prescribable_iff_solves
alias rayleigh := Nirenberg.Spectral.Data.rho_rayleigh
alias arrayWitness := LiebOxford.b_witness
alias particleCap := LiebOxford.Transfer.support_reduction
alias weakCompactness := FPP.normalizedLaws_compact
alias passageMoment := FPP.Lattice.finiteTime_secondMoment

alias sampleCriterion := Nirenberg.Samples.prescribable_iff_feasible
alias compactness := Nirenberg.Harmonic.rellich
alias upperTable := FPP.Lattice.upper_eventually_lt
alias kernelSplit := LiebOxford.split_coulomb
alias kernelLayers := LiebOxford.coulomb_factor
alias rounding := LiebOxford.round_level_family

alias eigenmodes := Nirenberg.Harmonic.lap_Y
alias orthonormal := Nirenberg.Harmonic.pairing_Yhat
alias directional := FPP.Lattice.tendsto_travel_L1
alias lowerCertificate := FPP.Lattice.lower_certificate
alias interiorCertificate := FPP.Lattice.interior_certificate
alias particleWitness := LiebOxford.fixed_particle_witness
alias snapping := LiebOxford.snap_and_round
alias boundedEncoding := LiebOxford.encode_bounded_piece
alias ballStep := LiebOxford.Local.ball_localization

alias selectMetrics := Nirenberg.Spectral.Series.select_metrics

alias liebOxford := LiebOxford.sharp_lieb_oxford
alias effectiveSeries := LiebOxford.theorem_1_1
alias particleReduction := LiebOxford.theorem_1_2
alias curvatureControl := Nirenberg.Harmonic.apriori
alias addition := Nirenberg.Harmonic.addition_diagonal
alias subcritical := FPP.Lattice.subcritical_of_positive
alias uniformGap := FPP.Lattice.uniform_gap

alias firstPassage := FPP.Lattice.occurrence_criterion
alias optimalMoment := FPP.Lattice.optimal_moment
alias sparseFamily := FPP.Lattice.family_sparse
alias rationalTest := FPP.Lattice.testRat_eq
alias convergence := FPP.Lattice.normalized_limit
alias fixedNumber := LiebOxford.uniform_fixed
alias logCompactness := Nirenberg.Family.log_rellich
alias profileLimit := Nirenberg.Harmonic.profile_coeff_tendsto
alias spectralLower := Nirenberg.Spectral.Series.beta_le_liminf

alias smoothness := Nirenberg.smooth_iff_contDiff
alias nirenbergProblem := Nirenberg.nirenberg
alias bestMetric := Nirenberg.optimal_floor
alias spectralLimit := Nirenberg.Spectral.Series.spectral_characterization
alias metricCompactness := Nirenberg.metric_compactness
alias profileRate := Nirenberg.Spectral.Series.profile_rate

alias phaseThreshold := FPP.Lattice.positive_iff_subcritical
alias uniqueLimitShape := FPP.Lattice.exists_unique_limitShape

alias exactIntegrals := Nirenberg.Harmonic.Exact.gaunt_eq
alias algebraicConstants := Nirenberg.Harmonic.Exact.gaunt_algebraic
alias affineMatrix := Nirenberg.Arithmetic.matrix_affine
alias finiteObstructions := Nirenberg.finite_obstructions
alias principalMinors := Nirenberg.prescribable_iff_minors
alias allCutoffs := Nirenberg.Interpolation.exact_match
alias prescribedConstant := Nirenberg.Interpolation.prescribed_constant
alias interpolationCost := Nirenberg.Interpolation.interpolation_cost
alias sharpTopology := Nirenberg.Interpolation.sharp_topology

alias polarDistance := FPP.Lattice.polar_distance_bound
alias finiteBox := FPP.Lattice.windowStart_spec
alias modulus := FPP.Lattice.computed_modulus
alias finiteLawContinuity := FPP.Lattice.labelled_lipschitz
alias upperDimension := FPP.Lattice.dimH_radialData_le

alias matrixSize := Nirenberg.Spectral.hermite_dimension
alias heightObstruction := Nirenberg.Height.no_affine_height

alias mirandaBox := FPP.miranda
alias diamondContact := FPP.Lattice.diamond_contact
alias nearAxis := FPP.Lattice.Oriented.example_near_axis_contact
alias commonBox := FPP.Lattice.radial_box
alias sharpDimension := FPP.Lattice.dimH_radialData
alias simultaneousRadii := FPP.Interpolation.infinite_interpolation
alias rectangleExcluded := FPP.Lattice.Examples.rectangle_excluded
alias finiteSeparation := FPP.Exclusion.gap_sound

alias rationalGaugeBox := FPP.Lattice.rationalBox_spec
alias radiusDimension := FPP.Lattice.dimH_radiiData
alias rationalRadiusBox := FPP.Lattice.rationalRadiiBox_spec
alias smoothAgreement := FPP.Lattice.smooth_nonidentification
alias smoothPolynomials := FPP.Lattice.smooth_rayRadius_polynomial
alias radialSigns := FPP.Interpolation.prescribed_signs
alias finiteAgreement := FPP.Interpolation.finite_agreement
alias infiniteSupport := FPP.Exclusion.computable_infinite_support
alias threeGauges := FPP.Lattice.Examples.explicit_box
alias levelOne := FPP.Lattice.Examples.first_evaluation

alias extendedMoment := FPP.Lattice.extended_moment
alias recovery := FPP.Lattice.recoveredLaw_spec
alias polarEstimate := FPP.Lattice.PolyEval.estimate_spec
alias finiteDensity := FPP.Lattice.finite_shapes_dense
alias almostSureAgreement := FPP.Interpolation.finite_agreement_ae
alias rationalMasses := FPP.Exclusion.approximateMasses_spec
alias remainder := LiebOxford.sharp_remainder
alias scanError := LiebOxford.enumerate_error
alias scanRegisters := LiebOxford.running_size
alias firstScore := Nirenberg.Spectral.Series.score_one_zero
alias negativeMatch := Nirenberg.HeightCheck.example_match
alias sphereRotation := Nirenberg.Harmonic.Spatial.eigenvalues_rotate

alias minimumDilation := Nirenberg.least_dilation
alias roundCertificate := Nirenberg.Spectral.Round.round_three_quarters

alias firstMatrix := Nirenberg.Spectral.First.matrix_exact

end ProofAtlas.Checkpoints

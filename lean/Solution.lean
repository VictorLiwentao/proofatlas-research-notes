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

end ProofAtlas.Checkpoints

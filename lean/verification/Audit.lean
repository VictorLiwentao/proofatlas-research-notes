import Solution
import Lean.Util.CollectAxioms

#print axioms ProofAtlas.Checkpoints.localization
#print axioms ProofAtlas.Checkpoints.momentEstimate
#print axioms ProofAtlas.Checkpoints.curvature
#print axioms ProofAtlas.Checkpoints.radialMinimum
#print axioms ProofAtlas.Checkpoints.transfer
#print axioms ProofAtlas.Checkpoints.reciprocal
#print axioms ProofAtlas.Checkpoints.rayleigh
#print axioms ProofAtlas.Checkpoints.arrayWitness
#print axioms ProofAtlas.Checkpoints.particleCap
#print axioms ProofAtlas.Checkpoints.weakCompactness
#print axioms ProofAtlas.Checkpoints.passageMoment
#print axioms ProofAtlas.Checkpoints.sampleCriterion
#print axioms ProofAtlas.Checkpoints.compactness
#print axioms ProofAtlas.Checkpoints.upperTable
#print axioms ProofAtlas.Checkpoints.kernelSplit
#print axioms ProofAtlas.Checkpoints.kernelLayers
#print axioms ProofAtlas.Checkpoints.rounding
#print axioms ProofAtlas.Checkpoints.eigenmodes
#print axioms ProofAtlas.Checkpoints.orthonormal
#print axioms ProofAtlas.Checkpoints.directional
#print axioms ProofAtlas.Checkpoints.lowerCertificate
#print axioms ProofAtlas.Checkpoints.interiorCertificate
#print axioms ProofAtlas.Checkpoints.particleWitness
#print axioms ProofAtlas.Checkpoints.snapping
#print axioms ProofAtlas.Checkpoints.boundedEncoding
#print axioms ProofAtlas.Checkpoints.ballStep
#print axioms ProofAtlas.Checkpoints.selectMetrics
#print axioms ProofAtlas.Checkpoints.liebOxford
#print axioms ProofAtlas.Checkpoints.effectiveSeries
#print axioms ProofAtlas.Checkpoints.particleReduction
#print axioms ProofAtlas.Checkpoints.curvatureControl
#print axioms ProofAtlas.Checkpoints.addition
#print axioms ProofAtlas.Checkpoints.subcritical
#print axioms ProofAtlas.Checkpoints.uniformGap
#print axioms ProofAtlas.Checkpoints.firstPassage
#print axioms ProofAtlas.Checkpoints.optimalMoment
#print axioms ProofAtlas.Checkpoints.sparseFamily
#print axioms ProofAtlas.Checkpoints.rationalTest
#print axioms ProofAtlas.Checkpoints.convergence
#print axioms ProofAtlas.Checkpoints.fixedNumber
#print axioms ProofAtlas.Checkpoints.logCompactness
#print axioms ProofAtlas.Checkpoints.profileLimit
#print axioms ProofAtlas.Checkpoints.spectralLower
#print axioms ProofAtlas.Checkpoints.smoothness
#print axioms ProofAtlas.Checkpoints.nirenbergProblem
#print axioms ProofAtlas.Checkpoints.bestMetric
#print axioms ProofAtlas.Checkpoints.spectralLimit
#print axioms ProofAtlas.Checkpoints.metricCompactness
#print axioms ProofAtlas.Checkpoints.profileRate
#print axioms ProofAtlas.Checkpoints.phaseThreshold
#print axioms ProofAtlas.Checkpoints.uniqueLimitShape
#print axioms ProofAtlas.Checkpoints.exactIntegrals
#print axioms ProofAtlas.Checkpoints.algebraicConstants
#print axioms ProofAtlas.Checkpoints.affineMatrix
#print axioms ProofAtlas.Checkpoints.finiteObstructions
#print axioms ProofAtlas.Checkpoints.principalMinors
#print axioms ProofAtlas.Checkpoints.allCutoffs
#print axioms ProofAtlas.Checkpoints.prescribedConstant
#print axioms ProofAtlas.Checkpoints.interpolationCost
#print axioms ProofAtlas.Checkpoints.sharpTopology
#print axioms ProofAtlas.Checkpoints.polarDistance
#print axioms ProofAtlas.Checkpoints.finiteBox
#print axioms ProofAtlas.Checkpoints.modulus
#print axioms ProofAtlas.Checkpoints.finiteLawContinuity
#print axioms ProofAtlas.Checkpoints.upperDimension
#print axioms ProofAtlas.Checkpoints.matrixSize
#print axioms ProofAtlas.Checkpoints.heightObstruction
#print axioms ProofAtlas.Checkpoints.mirandaBox
#print axioms ProofAtlas.Checkpoints.diamondContact
#print axioms ProofAtlas.Checkpoints.nearAxis
#print axioms ProofAtlas.Checkpoints.commonBox
#print axioms ProofAtlas.Checkpoints.sharpDimension
#print axioms ProofAtlas.Checkpoints.simultaneousRadii
#print axioms ProofAtlas.Checkpoints.rectangleExcluded
#print axioms ProofAtlas.Checkpoints.finiteSeparation
#print axioms ProofAtlas.Checkpoints.rationalGaugeBox
#print axioms ProofAtlas.Checkpoints.radiusDimension
#print axioms ProofAtlas.Checkpoints.rationalRadiusBox
#print axioms ProofAtlas.Checkpoints.smoothAgreement
#print axioms ProofAtlas.Checkpoints.smoothPolynomials
#print axioms ProofAtlas.Checkpoints.radialSigns
#print axioms ProofAtlas.Checkpoints.finiteAgreement
#print axioms ProofAtlas.Checkpoints.infiniteSupport
#print axioms ProofAtlas.Checkpoints.threeGauges
#print axioms ProofAtlas.Checkpoints.levelOne
#print axioms ProofAtlas.Checkpoints.extendedMoment
#print axioms ProofAtlas.Checkpoints.recovery
#print axioms ProofAtlas.Checkpoints.polarEstimate
#print axioms ProofAtlas.Checkpoints.finiteDensity
#print axioms ProofAtlas.Checkpoints.almostSureAgreement
#print axioms ProofAtlas.Checkpoints.rationalMasses
#print axioms ProofAtlas.Checkpoints.remainder
#print axioms ProofAtlas.Checkpoints.scanError
#print axioms ProofAtlas.Checkpoints.scanRegisters
#print axioms ProofAtlas.Checkpoints.firstScore
#print axioms ProofAtlas.Checkpoints.negativeMatch
#print axioms ProofAtlas.Checkpoints.sphereRotation
#print axioms ProofAtlas.Checkpoints.minimumDilation
#print axioms ProofAtlas.Checkpoints.roundCertificate
#print axioms ProofAtlas.Checkpoints.firstMatrix

-- Check all declarations by defining module, including private auxiliaries.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules := env.header.moduleNames
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := modules[idx.toNat]!
    if (`ProofAtlas).isPrefixOf mod || mod == `Solution || mod == `Challenge then
      count := count + 1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "{name} in {mod} depends on unexpected axiom {ax}"
  if count == 0 then throwError "Empty project audit"
  logInfo m!"Checked {count} project declarations"

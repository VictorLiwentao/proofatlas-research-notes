import ProofAtlas.Nirenberg.FirstMatrix
import ProofAtlas.Nirenberg.Dilation
import ProofAtlas.Nirenberg.RoundCheck
import ProofAtlas.FPP.ExtendedMoment
import ProofAtlas.FPP.Selection
import ProofAtlas.FPP.PolarEval
import ProofAtlas.FPP.AbsoluteSeparation
import ProofAtlas.FPP.MassTable
import ProofAtlas.FPP.DenseShapes
import ProofAtlas.LiebOxford.Remainder
import ProofAtlas.LiebOxford.Register
import ProofAtlas.Nirenberg.FirstLevel
import ProofAtlas.Nirenberg.HeightCheck
import ProofAtlas.Nirenberg.SpatialInvariance
import ProofAtlas.FPP.RadiusBox
import ProofAtlas.FPP.NonIdentifiability
import ProofAtlas.FPP.PrefixSeparation
import ProofAtlas.FPP.InfiniteSupport
import ProofAtlas.FPP.ExplicitBox
import ProofAtlas.FPP.FirstLevel
import ProofAtlas.FPP.AtomDistance
import ProofAtlas.FPP.SharpDimension
import ProofAtlas.FPP.ContactCriterion
import ProofAtlas.FPP.InfiniteInterpolation
import ProofAtlas.FPP.Endpoint
import ProofAtlas.FPP.Rectangle
import ProofAtlas.FPP.StageGap
import ProofAtlas.Nirenberg.KazdanWarner
import ProofAtlas.Nirenberg.Dimension
import ProofAtlas.Nirenberg.Arithmetic
import ProofAtlas.Nirenberg.SharpTopology
import ProofAtlas.FPP.FiniteBox
import ProofAtlas.FPP.Modulus
import ProofAtlas.FPP.PolarDistance
import ProofAtlas.FPP.Dimension
import ProofAtlas.FPP.LawNorm
import ProofAtlas.Nirenberg.Original
import ProofAtlas.Nirenberg.ProfileRate
import ProofAtlas.FPP.Computed
import ProofAtlas.FPP.Occurrence
import ProofAtlas.LiebOxford.FixedUniform
import ProofAtlas.Nirenberg.SpectralLower
import ProofAtlas.Nirenberg.Noncollapse
import ProofAtlas.LiebOxford.ParticleReduction
import ProofAtlas.Nirenberg.Addition
import ProofAtlas.Nirenberg.Parseval
import ProofAtlas.FPP.Subcritical
import ProofAtlas.FPP.Uniform
import ProofAtlas.Nirenberg.MetricSelection
import ProofAtlas.Nirenberg.Orthonormal
import ProofAtlas.FPP.Certificate
import ProofAtlas.FPP.Interior
import ProofAtlas.LiebOxford.Partition
import ProofAtlas.LiebOxford.Realization
import ProofAtlas.LiebOxford.BallStep
import ProofAtlas.Nirenberg.Samples
import ProofAtlas.Nirenberg.Compactness
import ProofAtlas.FPP.Upper
import ProofAtlas.LiebOxford.Layer
import ProofAtlas.LiebOxford.Rounding
import ProofAtlas.Nirenberg.Extrema
import ProofAtlas.Nirenberg.Spectral
import ProofAtlas.LiebOxford.Witness
import ProofAtlas.FPP.Detours
import ProofAtlas.LiebOxford.Transfer
import ProofAtlas.Nirenberg.Geometry
import ProofAtlas.FPP.Row
import ProofAtlas.LiebOxford.Budget
import ProofAtlas.LiebOxford.Moments

/-! Fixed checkpoint statements. Each has a checked proof so that the challenge
itself also builds without introducing axioms or holes. -/

open MeasureTheory
namespace ProofAtlas.Checkpoints

theorem localization {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ}
    [IsFiniteMeasure μ] {M r : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hn : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ μ)
    (hI : Integrable (fun x => ρ x ^ (4/3 : ℝ)) μ)
    (hv : μ.real Set.univ ≤ 4 * Real.pi / 3 * r^3) (hm : M ≤ ∫ x, ρ x ∂μ) :
    6 * (∫ x, ρ x ∂μ) / (5*r) ≤
      (∫ x, LiebOxford.budget M r (ρ x) ∂μ) - ∫ x, LiebOxford.budget M (r/2) (ρ x) ∂μ :=
  LiebOxford.budget_drop hM hr hn hρ hI hv hm

theorem momentEstimate {ι : Type*} [Fintype ι]
    {f : ι → ℚ} (hf : ∀ i, 0 ≤ f i) {u : ι} (hu : 0 < f u)
    {a q : ℕ} (ha : 1 < a) (hq : 0 < q)
    (hcard : Fintype.card ι ≤ 2 ^ q) (i : ι) :
    f i * (1 - 1 / a) ≤ LiebOxford.moment f (a * q) :=
  LiebOxford.score_loss hf hu ha hq hcard i

open Nirenberg in
theorem curvature {u : Sphere → ℝ} (hu : Smooth u) (c : Bool) (p : Plane) :
    gauss (density (u ∘ chart c)) p =
      Real.exp (-(2 * u (chart c p))) * (1 - lap (u ∘ chart c) p) :=
  gauss_density hu c p

theorem radialMinimum {V : Type*} [Fintype V] [Nonempty V] {n : ℚ}
    (hn : 0 < n) (L U : V → ℚ) (g : V → ℝ) :
    IsLeast (FPP.scaleCost n L U g '' Set.Ici 0) (FPP.rowValue n L U g) :=
  FPP.rowValue_isLeast hn L U g

theorem transfer {E ι κ : Type*} [MetricSpace E]
    (s : Finset ι) (t : Finset κ) (x : ι → E) (y : κ → E)
    (hs : 1 < s.card) (h : 3 * t.card < s.card) (hx : Set.InjOn x s) :
    ∃ i ∈ s, (∀ k ∈ t, x i ≠ y k) ∧
      ∑ k ∈ t, (dist (x i) (y k))⁻¹ < ∑ j ∈ s, (dist (x i) (x j))⁻¹ :=
  LiebOxford.Transfer.exists_improving_move s t x y hs h hx

open Nirenberg in
theorem reciprocal (K : Sphere → ℝ) : Prescribable K ↔ ∃ v, Solves K v :=
  prescribable_iff_solves K

open Nirenberg.Spectral Nirenberg.Spectral.Data Matrix in
theorem rayleigh {I J L : Type*} [Fintype I] [Fintype J] [Fintype L] [DecidableEq J]
    (d : Data I J L) (n : ℕ) [DecidableEq I] :
    IsGreatest {r | ∃ x : Low I n → ℝ, x ≠ 0 ∧
      r = (∑ k, d.score n (node n k) * mass (transform I n) Subtype.val x k) / (x ⬝ᵥ x)}
      (d.rho n) :=
  d.rho_rayleigh n

open LiebOxford in
theorem arrayWitness (n : ℕ) : ∃ w, b n < (level n).score w ∧
    (2 + b n) * ((level n).K : ℚ)^2 / (level n).paddingRadius w <
      (level n).G w - b n * (level n).Hhat w :=
  b_witness n

open scoped ENNReal NNReal

open LiebOxford.Transfer in
theorem particleCap {E : Type*} [MetricSpace E] {n : ℕ}
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    (μ : Measure (Config E n)) [IsProbabilityMeasure μ]
    (M : ℕ) (hM : 0 < M) (hmean : (∫⁻ z, (z.1.card : ℝ≥0∞) ∂μ) ≤ M) :
    ∃ ν, Reduction (3 * M) μ ν :=
  support_reduction μ M hM hmean

theorem weakCompactness : IsCompact FPP.normalizedLaws :=
  FPP.normalizedLaws_compact

open FPP FPP.Lattice in
theorem passageMoment {ν : ProbabilityMeasure ℝ≥0} (hν : ν ∈ normalizedLaws)
    (z : Vertex) {b : ℕ} (hb : radius z + 2 ≤ b) :
    (∫⁻ w, ↑(finiteTime b z w ^ 2) ∂(boxLaw b ν).toMeasure) ≤ (1458 * ↑(radius z)) ^ 2 :=
  finiteTime_secondMoment hν z hb

open Filter Topology

open Nirenberg Nirenberg.Samples in
theorem sampleCriterion (K : Sphere → ℝ) :
    Prescribable K ↔ ∃ (k : ℕ) (M : Bounds), ∀ T, Feasible K (1 / (k + (1:ℝ))) M T :=
  prescribable_iff_feasible K

open Nirenberg.Harmonic in
theorem compactness {C : ℝ} {u : ℕ → Coeff} (hu : ∀ n, H1Bound (u n) C) :
    ∃ f : Coeff, ∃ φ : ℕ → ℕ, StrictMono φ ∧ H1Bound f C ∧
      Tendsto (u ∘ φ) atTop (𝓝 f) ∧
      Tendsto (fun n => ∑' i, (u (φ n) i - f i) ^ 2) atTop (𝓝 0) :=
  rellich hu

open FPP FPP.Lattice in
theorem upperTable {α : Type*} {l : Filter α}
    {ν : normalizedLaws} {x : Direction} {laws : α → normalizedLaws}
    {dirs : α → Direction} {levels : α → ℕ}
    (hν : Tendsto laws l (𝓝 ν)) (hx : Tendsto dirs l (𝓝 x)) (hn : Tendsto levels l atTop)
    {a : ℝ} (ha : planeTime ν x.val < a) :
    ∀ᶠ i in l, upper (laws i) (dirs i) (levels i) < a :=
  upper_eventually_lt hν hx hn ha

open LiebOxford in
theorem kernelSplit {r : ℝ} (hr : 0 < r) (x : Point) :
    coulomb 0 x = (∫⁻ u in Set.Ioc (0:ℝ) 1,
        ENNReal.ofReal (weight u) * ENNReal.ofReal (overlap (r*u) ‖x‖) * coulomb 0 x) +
      smeared r x :=
  split_coulomb hr x

open LiebOxford in
theorem kernelLayers (x y : Point) :
    coulomb x y = ∫⁻ p, layerFactor p * layerTest p x * layerTest p y ∂layerMeasure :=
  coulomb_factor x y

open LiebOxford in
theorem rounding (n : ℕ) {C : Type*} [Fintype C] (p : C → (level n).Row → ℝ)
    (hp : ∀ c i, 0 ≤ p c i) (hprob : ∀ c, (∑ i, p c i) = 1)
    (hm : (∑ c, ∑ i, (level n).meanCount (p c) i) ≤ ((level n).t : ℝ)^3) :
    ∃ w : C → (level n).Word,
      (∑ c, (level n).H (w c)) ≤ ∑ c, (level n).rowH (p c) ∧
      (∑ c, (level n).rowG (p c)) ≤ (∑ c, ((level n).G (w c) : ℝ)) + 1 / (2 * (level n).t) :=
  round_level_family n p hp hprob hm

open Nirenberg Nirenberg.Harmonic in
theorem eigenmodes (i : Mode) (c : Bool) (p : Plane) :
    L (Y i) c p = -eigen i * Y i (chart c p) :=
  lap_Y i c p

open Nirenberg.Harmonic Nirenberg.Surface in
theorem orthonormal (i j : Mode) :
    pairing (Yhat i) (Yhat j) = if i = j then 1 else 0 :=
  pairing_Yhat i j

open FPP FPP.Lattice in
theorem directional (ν : normalizedLaws) (z : Vertex) :
    Tendsto (fun n : ℕ ↦ ∫ w, |travel (n • z) w / (n : ℝ) - timeConstant ν z| ∂field ν.val)
      atTop (𝓝 0) :=
  tendsto_travel_L1 ν z

open FPP FPP.Lattice in
theorem lowerCertificate {H ℓ : ℕ} {a δ : ℝ} {q : Plane →ₗ[ℝ] ℝ}
    (ν : normalizedLaws) (hH : 0 < H) (hℓ : 0 < ℓ)
    (ha : 0 ≤ a) (hq : ∀ y, q y ≤ a * ‖y‖) (hδ : 0 < δ) (sep : 4*a ≤ δ * H)
    (rare : field ν.val (crossing H ℓ q δ) ≤ threshold H a δ) (v : Plane) :
    q v ≤ planeTime ν v :=
  lower_certificate ν hH hℓ ha hq hδ sep rare v

open FPP FPP.Lattice in
theorem interiorCertificate {q : Plane →ₗ[ℝ] ℝ} {a δ : ℝ}
    (ν : normalizedLaws) (ha : 0 ≤ a) (hq : ∀ u, q u ≤ a * ‖u‖) (hδ : 0 < δ)
    (slack : ∀ u, q u + 4*δ*‖u‖ ≤ planeTime ν u) :
    ∃ H ℓ : ℕ, 0 < H ∧ 0 < ℓ ∧ 4*a ≤ δ*H ∧
      ∀ᶠ ν' in 𝓝 ν.val, field ν' (crossing H ℓ q δ) < threshold H a δ :=
  interior_certificate ν ha hq hδ slack

open LiebOxford in
theorem particleWitness (n : ℕ) :
    ∃ L : Law (3 * 2^(3*n)), L.indirectEnergy < -(b n : ℝ) * (densityMoment L.ρ).toReal :=
  fixed_particle_witness n

open LiebOxford in
theorem snapping {N : ℕ} {C : Type*} [Fintype C] {D : Set Point}
    (n : ℕ) (L : Law N) (hD : MeasurableSet D)
    (hmass : (volume.withDensity L.ρ) D ≤ ((level n).t : ℝ≥0∞)^3)
    (hI : (∫⁻ x in D, L.ρ x ^ (4/3 : ℝ)) ≤ 1)
    (z : C → Point) (hdis : Pairwise (Function.onFun Disjoint fun c => (level n).box (z c))) :
    ∃ w : C → (level n).Word, (∑ c, (level n).H (w c)) ≤ 1 ∧
      (∑ c, Grid.localF L (D ∩ (level n).box (z c))) ≤
        (∑ c, ((level n).G (w c) : ℝ)) + 9 / (2 * (level n).t) :=
  snap_and_round n L hD hmass hI z hdis

open LiebOxford in
theorem boundedEncoding {N : ℕ} {D : Set Point} (n : ℕ) (L : Law N) (hD : MeasurableSet D)
    (hb : Bornology.IsBounded D) (hmass : (volume.withDensity L.ρ) D ≤ ((level n).t : ℝ≥0∞)^3)
    (hI : (∫⁻ x in D, L.ρ x ^ (4/3 : ℝ)) ≤ 1) :
    ∃ m : ℕ, ∃ w : Fin m → (level n).Word, (∑ c, (level n).H (w c)) ≤ 1 ∧
      Grid.localF L D ≤ (∑ c, ((level n).G (w c) : ℝ)) + 11 / (2 * (level n).t) :=
  encode_bounded_piece n L hD hb hmass hI

open LiebOxford LiebOxford.Local in
theorem ballStep {N : ℕ} {A : Set Point} {r : ℝ}
    (L : Law N) (hA : MeasurableSet A) (hr : 0 < r) :
    Integrable (fun p => Grid.localF L (A ∩ child r p)) (cover r) ∧
    Grid.localF L A ≤ (∫ p, Grid.localF L (A ∩ child r p) ∂cover r) +
      6 * (∫ x in A, (L.ρ x).toReal) / (5*r) :=
  ball_localization L hA hr

open Nirenberg Nirenberg.Surface Nirenberg.Harmonic Nirenberg.Spectral.Series in
theorem selectMetrics {K : Sphere → ℝ} (hK : Smooth K) {b : ℝ} (hb : 0 ≤ b)
    (h : ∃ᶠ n in atTop, b < spectralScore K n) :
    ∃ (φ : ℕ → ℕ) (v F : ℕ → Sphere → ℝ), StrictMono φ ∧
      (∀ j, F j ∈ space (4*φ j) ∧ Solves (F j) (v j) ∧
        b < spectralScore K (φ j) ∧ spectralScore K (φ j) ≤ minimum (v j)) ∧
      Tendsto (fun j => dualSq (coefficient (F j) - coefficient K)) atTop (𝓝 0) :=
  select_metrics hK hb h

open LiebOxford in
theorem liebOxford :
    IsLeast {c : ℝ | ∀ n : ℕ, 0 < n →
      ∀ P : Measure (Fin n → EuclideanSpace ℝ (Fin 3)), IsProbabilityMeasure P →
      (∀ σ : Equiv.Perm (Fin n), P.map (fun z => z ∘ σ) = P) →
      let μ := ∑ i : Fin n, P.map (fun z => z i)
      let ρ := μ.rnDeriv volume
      let W := ∫⁻ z, ∑ i, ∑ j, if i < j then (edist (z i) (z j))⁻¹ else 0 ∂P
      let D := (∫⁻ x, ∫⁻ y, ρ x * ρ y * (edist x y)⁻¹) / 2
      let I := ∫⁻ x, ρ x ^ (4/3 : ℝ)
      μ ≪ volume → W ≠ ∞ → D ≠ ∞ → I ≠ ∞ →
        -c * I.toReal ≤ W.toReal - D.toReal}
      ((b 1 : ℝ) + ∑' n : ℕ, ((b (n+2) : ℝ) - b (n+1))) :=
  sharp_lieb_oxford

open LiebOxford in
theorem effectiveSeries :
    IsLeast {c | ValidConstant c} sharp ∧
    (∀ n : ℕ, 1 ≤ n → ∃ Λ : ℝ,
      IsLeast {c | ValidAt (3 * 2^(3*n)) c} Λ ∧
      (b n : ℝ) < Λ ∧ Λ ≤ sharp ∧ sharp ≤ (b n : ℝ) + 12 / 2^n ∧
      (level n).K = 3 * 2^(3*n) ∧
      (level n).witnessLaw.indirectEnergy <
        -(b n : ℝ) * (densityMoment (level n).witnessLaw.ρ).toReal) ∧
    Summable (fun n : ℕ => |(b (n+2) : ℝ) - b (n+1)|) ∧
    sharp = (b 1 : ℝ) + (∑' n : ℕ, ((b (n+2) : ℝ) - b (n+1))) ∧
    (∀ p : ℕ, 0 < sharp - (b (p+4) : ℝ) ∧ sharp - (b (p+4) : ℝ) < 1 / (2:ℝ)^p) ∧
    (∀ c : ℝ, c < sharp → ∃ n : ℕ, 1 ≤ n ∧ (level n).witnessLaw.indirectEnergy <
      -c * (densityMoment (level n).witnessLaw.ρ).toReal) :=
  theorem_1_1

open LiebOxford in
theorem particleReduction (M : ℕ) (hM : 1 ≤ M) :
    ∃ Λ : ℝ, IsLeast {c | ValidAt (3*M) c} Λ ∧
      0 ≤ sharp - Λ ∧ sharp - Λ ≤ 5 * (M:ℝ) ^ (-(1/3:ℝ)) :=
  theorem_1_2 M hM

open Nirenberg Nirenberg.Surface Nirenberg.Harmonic in
theorem curvatureControl {u K : Sphere → ℝ} {b : ℝ} (hK : Smooth K)
    (h : Realizes K u) (hb : 0 ≤ b) (hf : ∀ s, b ≤ Nirenberg.reciprocal u s) :
    b ^ 4 ≤ 3 * dualSq (coefficient K) ∧
    b ^ 8 * energy (areaRatio u) ≤ 9 * dualSq (coefficient K) :=
  apriori hK h hb hf

open Nirenberg Nirenberg.Harmonic in
theorem addition (n : ℕ) (s : Sphere) :
    ∑ j : Fin (2*n+1), (Yhat ⟨n,j⟩ s)^2 = 2 * (n:ℝ) + 1 :=
  addition_diagonal n s

open FPP FPP.Lattice in
theorem subcritical (ν : normalizedLaws) (h : 0 < timeConstant ν east) :
    ν.val {0} < bondThreshold :=
  subcritical_of_positive ν h

open FPP FPP.Lattice in
theorem uniformGap {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (ν : normalizedLaws) (x : Direction), upper ν x n - lower ν x n < ε :=
  uniform_gap hε

open scoped Pointwise

open FPP FPP.Lattice in
theorem firstPassage {K : Set (ℝ × ℝ)} (hk : IsCompact K) (hc : Convex ℝ K) :
    (∃ ν : ProbabilityMeasure ℝ≥0, ν {0} < bondThreshold ∧ momentSq ν ≠ ∞ ∧
      ∀ᵐ w ∂field ν, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ t : ℝ in atTop,
        ((1-ε)*t) • K ⊆ wetRegion w t ∧ wetRegion w t ⊆ ((1+ε)*t) • K) ↔
      0 ∈ interior K ∧ BddAbove (Set.range (test K)) :=
  occurrence_criterion hk hc

open FPP FPP.Lattice in
theorem optimalMoment {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K)
    (ho : 0 ∈ interior K) :
    (BddAbove (Set.range (test K)) ∧
      IsLeast (shapeMoments K) (sSup (Set.range (test K))) ∧
      sSup (Set.range (test K)) = sInf (shapeMoments K) ∧
      Tendsto (test K) atTop (𝓝 (sSup (Set.range (test K))))) ∨
    (¬ BddAbove (Set.range (test K)) ∧ shapeMoments K = ∅ ∧
      Tendsto (test K) atTop atTop) :=
  optimal_moment hk hc ho

open FPP FPP.Lattice in
theorem sparseFamily {n : ℕ} {F : Finset (Grid n → ℚ)} (hF : F ∈ family n)
    {z : Grid n → ℚ} (hz : z ∈ F) : (Finset.univ.filter fun v => z v ≠ 0).card ≤ 2 :=
  family_sparse hF hz

open FPP FPP.Lattice in
theorem rationalTest (K : Set Plane) (k : ℕ) (g : Grid (k+1) → ℚ)
    (hg : ∀ p, (g p : ℝ) = radial K (direction (Nat.succ_pos k) p)) :
    (testRat k g : ℝ) = test K k :=
  testRat_eq K k g hg

open FPP FPP.Lattice in
theorem convergence : NormalizedLimit := normalized_limit

open LiebOxford in
theorem fixedNumber (n N : ℕ) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    ∃ Λ : ℝ, IsLeast {c | ValidAt N c} Λ ∧
      0 ≤ Λ - (bFixed n N : ℝ) ∧ Λ - (bFixed n N : ℝ) ≤ 12 / 2^n :=
  uniform_fixed n N hn hN

open Nirenberg Nirenberg.Harmonic in
theorem logCompactness {K : Sphere → ℝ} {F u : ℕ → Sphere → ℝ} {b : ℝ}
    (h : Family K F u b) :
    ∃ f : Coeff, ∃ φ : ℕ → ℕ, ∃ E : ℝ, StrictMono φ ∧ H1Bound f E ∧
      (∀ n, H1Bound (coefficient (u n)) E) ∧
      Tendsto (fun n => coefficient (u (φ n))) atTop (𝓝 f) ∧
      Tendsto (fun n => ∑' i, (coefficient (u (φ n)) i - f i)^2) atTop (𝓝 0) :=
  h.log_rellich

open Nirenberg Nirenberg.Harmonic in
theorem profileLimit {w K : Sphere → ℝ} {a : ℝ} (hw : Smooth w)
    (he : ∀ c p, R a w c p = K (chart c p)) :
    Tendsto (Spectral.Series.R gaunt a (coefficient w)) atTop (𝓝 (coefficient K)) :=
  profile_coeff_tendsto hw he

open Nirenberg Nirenberg.Spectral.Series in
theorem spectralLower {K : Sphere → ℝ} (hK : Smooth K) :
    beta K ≤ liminf (spectralScore K) atTop :=
  beta_le_liminf hK

open scoped ContDiff

open Nirenberg in
theorem smoothness (f : Sphere → ℝ) :
    Smooth f ↔ ∀ c : Bool, ContDiff ℝ ∞ (f ∘ chart c) :=
  smooth_iff_contDiff f

open Nirenberg Nirenberg.Harmonic Nirenberg.Spectral Nirenberg.Spectral.Series in
theorem nirenbergProblem {K : Sphere → ℝ} (hK : ∀ c : Bool, ContDiff ℝ ∞ (K ∘ chart c)) :
    (∃ u : Sphere → ℝ, (∀ c : Bool, ContDiff ℝ ∞ (u ∘ chart c)) ∧
      ∀ c : Bool, ∀ p : Plane, gauss (fun q =>
        Real.exp (2 * u (chart c q)) * 4 / (1 + q.1^2 + q.2^2)^2) p = K (chart c p)) ↔
    ∃ b : ℝ, 0 < b ∧ Tendsto (fun n : ℕ =>
      max 0 (largest ((table gaunt (coefficient K) n).testMatrix_hermitian n) -
        (n : ℝ) * ∑ i ∈ modes (4*n), coefficient K i ^ 2 / (1 + eigen i))) atTop (𝓝 b) :=
  nirenberg hK

open Nirenberg Nirenberg.Spectral.Series in
theorem bestMetric {K : Sphere → ℝ} (hK : ∀ c : Bool, ContDiff ℝ ∞ (K ∘ chart c)) :
    Tendsto (spectralScore K) atTop (𝓝 (beta K)) ∧
    (0 < beta K → IsGreatest
      {m | ∃ u : Sphere → ℝ, Realizes K u ∧ m = sInf (Set.range fun s => Real.exp (-u s))}
      (beta K)) :=
  optimal_floor hK

open Nirenberg Nirenberg.Spectral.Series in
theorem spectralLimit {K : Sphere → ℝ} (hK : Smooth K) :
    Tendsto (spectralScore K) atTop (𝓝 (beta K)) ∧
    (Prescribable K ↔ 0 < beta K) ∧
    (0 < beta K → ∃ v, Solves K v ∧ minimum v = beta K) :=
  spectral_characterization hK

open Nirenberg Nirenberg.Harmonic in
theorem metricCompactness {K : Sphere → ℝ} {F w : ℕ → Sphere → ℝ} {b : ℝ}
    (hK : Smooth K) (hw : ∀ n, Solves (F n) (w n))
    (hb : 0 < b) (hf : ∀ n s, b ≤ w n s)
    (ht : Tendsto (fun n => dualSq (coefficient (F n) - coefficient K)) atTop (𝓝 0)) :
    ∃ v, Solves K v ∧ (∀ s, b ≤ v s) ∧
      (∀ t : ℝ, 0 < t → (∀ᶠ n in atTop, ∀ s, t ≤ w n s) → ∀ s, t ≤ v s) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => h1Sq (coefficient (logFactor (w (φ n))) - coefficient (logFactor v)))
          atTop (𝓝 0) :=
  metric_compactness hK hw hb hf ht

open Nirenberg Nirenberg.Harmonic Nirenberg.Spectral Nirenberg.Spectral.Series in
theorem profileRate {n : ℕ} {a C : ℝ} {w K : Sphere → ℝ}
    (hw : Smooth w) (he : ∀ c p, Nirenberg.R a w c p = K (chart c p))
    (hC : 1 ≤ C) (hb : H2Bound (coefficient w) (C^2-a^2)) (hn : 64*C^2 ≤ n) :
    a^2 - 10^21 * C^8 * Coherent.harmonic n / n ≤ score gaunt (coefficient K) n :=
  profile_rate hw he hC hb hn

open FPP FPP.Lattice in
theorem phaseThreshold (ν : normalizedLaws) :
    0 < timeConstant ν east ↔ ν.val {0} < bondThreshold :=
  positive_iff_subcritical ν

open FPP FPP.Lattice in
theorem uniqueLimitShape (ν : AdmissibleLaw) :
    ∃! K : Set Plane, IsCompact K ∧ ∀ᵐ w ∂field ν.val, ShapeInclusions K w :=
  exists_unique_limitShape ν

open Nirenberg.Harmonic in
theorem exactIntegrals (i p q : Mode) :
    gaunt i p q = (Exact.triple i p q:ℝ) /
      (Real.sqrt (Exact.square i) * Real.sqrt (Exact.square p) * Real.sqrt (Exact.square q)) :=
  Exact.gaunt_eq i p q

open Nirenberg.Harmonic in
theorem algebraicConstants (i p q : Mode) : IsAlgebraic ℚ (gaunt i p q) :=
  Exact.gaunt_algebraic i p q

open Nirenberg Nirenberg.Harmonic Nirenberg.Spectral.Series in
theorem affineMatrix (n : ℕ) (K : Sphere → ℝ) (x y : Arithmetic.Row n) :
    (table gaunt (coefficient K) n).testMatrix n x y =
      Arithmetic.fixed n x y + ∑ i, Arithmetic.linear n i x y * coefficient K (incl i) :=
  Arithmetic.matrix_affine n K x y

open Nirenberg Nirenberg.Surface Nirenberg.Spectral Nirenberg.Spectral.Series in
theorem finiteObstructions {K : Sphere → ℝ} {b B : ℝ} (hK : Smooth K) (hb : 0 < b)
    (hB : max 1 (Real.sqrt (pairing K K)) ≤ B) :
    b ≤ beta K ↔
      ∀ t : ℚ, 0 < t → (t:ℝ) < b → ∀ n : ℕ, 64 * testC b B t ^ 2 ≤ n →
        (t:ℝ) - 10^21 * testC b B t ^ 8 * Coherent.harmonic n / n ≤ spectralScore K n :=
  finite_obstructions hK hb hB

open Nirenberg Nirenberg.Surface Nirenberg.Spectral in
theorem principalMinors {K : Sphere → ℝ} {B : ℝ} (hK : Smooth K)
    (hB : max 1 (Real.sqrt (pairing K K)) ≤ B) :
    Prescribable K ↔
      ∃ j : ℕ, let b := 1 / ((j:ℝ)+1)
        ∀ t : ℚ, 0 < t → (t:ℝ) < b → ∀ n : ℕ, 64 * testC b B t ^ 2 ≤ n →
          let r := (t:ℝ) - 10^21 * testC b B t ^ 8 * Coherent.harmonic n / n
          0 < r → ¬ PositiveMinors (shiftedTest K n r) :=
  prescribable_iff_minors hK hB

open Nirenberg Nirenberg.Interpolation in
theorem allCutoffs {K : Sphere → ℝ} {b : ℝ} (hK : Smooth K) (hb : 0 < b) (L : ℕ) :
    ∃ F v, Match K b L F v :=
  exact_match hK hb L

open Nirenberg Nirenberg.Interpolation in
theorem prescribedConstant {K : Sphere → ℝ} {b c : ℝ} (hK : Smooth K) (hb : 0 < b)
    (hbc : b < c) (hc : ∀ s, K s < c^2) :
    ∃ B R : ℝ, 0 < B ∧ 0 < R ∧ ∀ᶠ L in atTop, ∃ F v, Match K b L F v ∧
      roundNorm F ≤ B * L ∧ ∀ s, |v s - c| ≤ R / (L:ℝ) :=
  prescribed_constant hK hb hbc hc

open Nirenberg Nirenberg.Interpolation in
theorem interpolationCost {K : Sphere → ℝ} {b : ℝ} (hK : Smooth K) (hb : 0 < b) :
    (∀ L : ℕ, (costs K b L).Nonempty) ∧
    (b ≤ beta K → Tendsto (cost K b) atTop (𝓝 (roundNorm K))) ∧
    (beta K < b → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ L in atTop,
      A * L ≤ cost K b L ∧ cost K b L ≤ B * L) :=
  interpolation_cost hK hb

open Nirenberg Nirenberg.Interpolation in
theorem sharpTopology {b : ℝ} (hb : 0 < b) :
    (∀ K, ∀ hK : Smooth K, negative zero_le_one hK ∈ closure (atFloor zero_le_one b) ↔
      ∃ v, Solves K v ∧ ∀ q, b ≤ v q) ∧
    (∀ s, ∀ hs : 1 < s, closure (atFloor (zero_le_one.trans hs.le) b) = Set.univ) :=
  sharp_topology hb

open FPP FPP.Lattice in
theorem polarDistance {c : ℝ≥0} (K : Set Plane) (hc : 0 < c) (k : ℕ) :
    |budgetDistance K c - polygonDistance K c k| ≤ (c : ℝ) * errorRat k :=
  polar_distance_bound K hc k

open FPP FPP.Lattice in
theorem finiteBox {x : Vertex} (ε : ℚ) (hε : 0 < ε) (ν : normalizedLaws)
    (hx : windowStart ε hε ≤ radius x) :
    let n := firstLevel (ε/2) (half_pos hε) + 1
    (finiteMean (radius x + n + 2) x ν - timeConstant ν x) / radius x < (ε : ℝ) :=
  windowStart_spec ε hε ν hx

open FPP FPP.Lattice ProbabilityTheory in
theorem modulus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν ρ : normalizedLaws} {X Y : Ω → ℝ≥0} {t : ℝ≥0}
    (hX : Measurable X) (hY : Measurable Y)
    (hlX : HasLaw X ν.val P) (hlY : HasLaw Y ρ.val P)
    (hpr : P {ξ | (t : ℝ) < |(X ξ : ℝ) - Y ξ|} ≤ t)
    (ε : ℚ) (hε : 0 < ε) (ht : (t : ℝ) ≤ (couplingTolerance ε hε : ℝ)) (x : Direction) :
    |planeTime ν x.val - planeTime ρ x.val| < (ε : ℝ) :=
  computed_modulus hX hY hlX hlY hpr ε hε ht x

open FPP FPP.Lattice in
theorem finiteLawContinuity {M b : ℝ} {a ρ : ℝ≥0}
    (hM : 0 < M) (hb : 0 < b) (ha : 0 < a) (hρ : ρ < bondThreshold) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : ℕ} (ν ν' : AdmissibleLaw) (u v : LabelData k),
      LabelPatch M b a ρ ν u → LabelPatch M b a ρ ν' v → ∀ x : Plane,
        |lawTime ν x - lawTime ν' x| ≤ C * dist u v * ‖x‖ :=
  labelled_lipschitz hM hb ha hρ

open FPP.Lattice MeasureTheory.Measure in
theorem upperDimension {d : ℕ} (k : ℕ) (S : Fin d → ℝ) :
    dimH (radialData k S) ≤ min (d:ℝ≥0∞) ((2*k-1:ℕ):ℝ≥0∞) :=
  dimH_radialData_le k S

open Nirenberg.Spectral Nirenberg.Spectral.Data in
theorem matrixSize (n : ℕ) :
    Fintype.card (Low (Coherent.Mode n) n) = (n^3 + ((n+1)^2+1)).choose ((n+1)^2+1) :=
  hermite_dimension n

open Nirenberg Nirenberg.Harmonic in
theorem heightObstruction (a ε : ℝ) (hε : ε ≠ 0) :
    ¬Prescribable (fun s => a + ε * z s) :=
  Height.no_affine_height a ε hε

open FPP Set in
theorem mirandaBox {ι : Type*} [Fintype ι] {a b : ι → ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (h : ∀ i, a i < b i) (hf : ContinuousOn f (Icc a b))
    (hl : ∀ x ∈ Icc a b, ∀ i, x i = a i → f x i < 0)
    (hr : ∀ x ∈ Icc a b, ∀ i, x i = b i → 0 < f x i) :
    ∃ x ∈ Icc a b, f x = 0 :=
  miranda h hf hl hr

open FPP.Lattice Set in
theorem diamondContact :
    StrictMonoOn contactThreshold (Icc (0:ℝ) 1) ∧
    LipschitzOnWith 1 contactThreshold (Icc (0:ℝ) 1) ∧
    0 < contactThreshold 0 ∧ contactThreshold 1 = 1 ∧
    ∀ (ν : AdmissibleLaw) (M : ℝ≥0), (∀ᵐ x ∂ν.val.toMeasure, x ∈ Icc 1 M) →
      ∀ s ∈ Icc (0:ℝ) 1, lawTime ν (diamondPoint s) = 1 ↔ contactThreshold s ≤ ν.val {1} :=
  diamond_contact

open FPP.Lattice in
theorem nearAxis :
    lawTime (twoPoint (1-(2:ℝ≥0)⁻¹^60)) (diamondPoint (1-2/(2^20:ℝ))) = 1 :=
  Oriented.example_near_axis_contact

open FPP.Lattice Set in
theorem commonBox {d k : ℕ} {S : Fin d → ℝ} (hk : 0 < k)
    (hs : ∀ i, S i ∈ Icc (0:ℝ) 1) (hi : Function.Injective S)
    (hd : d ≤ 2*k-1) {ε : ℝ≥0} (hε : 0 < ε) : RadialBox k S ε :=
  radial_box hk hs hi hd hε

open FPP.Lattice Set MeasureTheory.Measure in
theorem sharpDimension {d k : ℕ} {S : Fin d → ℝ} (hk : 0 < k)
    (hs : ∀ i, S i ∈ Icc (0:ℝ) 1) (hi : Function.Injective S) :
    dimH (radialData k S) = min (d:ℝ≥0∞) ((2*k-1:ℕ):ℝ≥0∞) :=
  dimH_radialData hk hs hi

open FPP.Lattice FPP.Interpolation Set TopologicalSpace in
theorem simultaneousRadii {ε r : ℝ} {s : ℕ → ℝ}
    (hstart : s 0 ≤ 1) (ha : StrictAnti s) (ht : Tendsto s atTop (𝓝 r))
    (hr : 0 ≤ r) (hε : 0 < ε) :
    ∃ lo hi : ℕ → ℝ, (∀ j, 1 < lo j ∧ lo j < hi j ∧ hi j < 1+ε) ∧
      ∃ ν : Data lo hi → AdmissibleLaw, Continuous ν ∧
        (∀ y, ∀ᵐ (x : ℝ≥0) ∂(ν y).val.toMeasure, (x : ℝ) ∈ Icc 1 (1+ε)) ∧
        (∀ y j, lawTime (ν y) (diamondPoint (s j)) = (y j).val) ∧
        (∀ y t, t ∈ Icc (0:ℝ) 1 → (lawTime (ν y) (diamondPoint t) = 1 ↔ t ≤ r)) ∧
        IsClosedEmbedding (fun y ↦ compactShape (ν y)) ∧
        ∃ e : (ℕ → unitInterval) ≃ₜ Data lo hi,
          IsClosedEmbedding (fun x ↦ compactShape (ν (e x))) :=
  infinite_interpolation hstart ha ht hr hε

open FPP.Lattice FPP.Lattice.Examples in
theorem rectangleExcluded : ¬ Occurs rectangle :=
  rectangle_excluded

open FPP.Exclusion in
theorem finiteSeparation {k n : ℕ} {P : Code} {δ : ℚ} {Y : Fin (2*k) → ℚ × ℚ}
    (hk : 0 < k) (hp : valid P 1) (h : GapTest k P δ Y n) :
    Gap k P δ Y :=
  gap_sound hk hp h

open FPP.Lattice Set in
theorem rationalGaugeBox {d k : ℕ} {S : Fin d → ℚ} {ε : ℚ} (hk : 0 < k)
    (hs : ∀ i, S i ∈ Icc (0:ℚ) 1) (hi : Function.Injective S)
    (hd : d ≤ 2*k-1) (hε : 0 < ε) :
    BoxSearch.Realized k S ε (rationalBox k S ε hk hs hi hd hε) :=
  rationalBox_spec hk hs hi hd hε

open FPP.Lattice Set MeasureTheory.Measure in
theorem radiusDimension {d k : ℕ} {S : Fin d → ℝ} (hk : 0 < k)
    (hs : ∀ i, S i ∈ Icc (0:ℝ) 1) (hi : Function.Injective S) :
    dimH (radiiData k S) = min (d:ℝ≥0∞) ((2*k-1:ℕ):ℝ≥0∞) :=
  dimH_radiiData hk hs hi

open FPP.Lattice Set in
theorem rationalRadiusBox {d k : ℕ} {S : Fin d → ℚ} {ε : ℚ} (hk : 0 < k)
    (hs : ∀ i, S i ∈ Icc (0:ℚ) 1) (hi : Function.Injective S)
    (hd : d ≤ 2*k-1) (hε : 0 < ε) :
    let V := rationalRadiiBox k S ε hk hs hi hd hε
    RealizedRadii k (fun i => S i) (ε:ℝ).toNNReal
      (fun i => ((V i).1:ℝ)) (fun i => ((V i).2:ℝ)) :=
  rationalRadiiBox_spec hk hs hi hd hε

open FPP FPP.Lattice in
theorem smoothAgreement {d : ℕ} {ε : ℝ≥0} (V : Fin d → Direction) (hε : 0 < ε) :
    ∃ μ ν : AdmissibleLaw, SmoothDensity μ.val (1+ε) ∧ SmoothDensity ν.val (1+ε) ∧
      limitShape μ ≠ limitShape ν ∧ ∀ i,
        FPP.radius (limitShape μ) (V i) = FPP.radius (limitShape ν) (V i) :=
  smooth_nonidentification V hε

open FPP.Lattice Set in
theorem smoothPolynomials {d : ℕ} {S : Fin d → ℝ} {ε : ℝ≥0}
    (hs : ∀ i, S i ∈ Icc (0:ℝ) 1) (hi : Function.Injective S)
    (hε : 0 < ε) {P : MvPolynomial (Fin d) ℝ}
    (hp : ∀ ν : AdmissibleLaw, SmoothDensity ν.val (1+ε) →
      MvPolynomial.eval (fun i => rayRadius ν (S i)) P = 0) :
    P = 0 :=
  smooth_rayRadius_polynomial hs hi hε hp

open FPP.Lattice FPP.Interpolation in
theorem radialSigns {s : ℕ → ℝ} {ε r : ℝ}
    (hstart : s 0 ≤ 1) (ha : StrictAnti s) (ht : Tendsto s atTop (𝓝 r))
    (hr : 0 ≤ r) (hε : 0 < ε) (σ : ℕ → Ordering) :
    ∃ μ ν : AdmissibleLaw, Window μ ε ∧ Window ν ε ∧
      (∀ t, lawTime μ (diamondPoint t) = 1 ↔ |t| ≤ r) ∧
      (∀ t, lawTime ν (diamondPoint t) = 1 ↔ |t| ≤ r) ∧
      ∀ n, Signed (σ n) (radialFactor μ (s n)) (radialFactor ν (s n)) :=
  prescribed_signs hstart ha ht hr hε σ

open FPP FPP.Lattice FPP.Interpolation Set in
theorem finiteAgreement {ε : ℝ} {D : Set Direction} (hD : D.Finite) (hε : 0 < ε) :
    ∃ μ : AdmissibleLaw, FewAtoms μ.val ((sector '' D \ {0}).ncard + 1) ∧ Window μ ε ∧
      ∃ ν : (ℕ → unitInterval) → AdmissibleLaw, Continuous ν ∧
        IsClosedEmbedding (fun y ↦ compactShape (ν y)) ∧
        ∀ y, Window (ν y) ε ∧ NoFiniteLaw (limitShape (ν y)) ∧
          ∀ v ∈ D, FPP.radius (limitShape μ) v = FPP.radius (limitShape (ν y)) v :=
  finite_agreement hD hε

open FPP.Lattice FPP.Interpolation FPP.Exclusion Set Metric in
theorem infiniteSupport :
    IsCompact body ∧ Convex ℝ body ∧ body = limitShape law ∧
    (∀ᵐ t ∂law.val.toMeasure, t ∈ Icc (1:ℝ≥0) 2 ∧ ∃ q : ℚ, (q:ℝ) = t) ∧
    (∀ᵐ w ∂field law.val, ShapeInclusions body w) ∧
    (∀ (ν : ProbabilityMeasure ℝ≥0) (k : ℕ), FewAtoms ν k →
      ∀ᵐ w ∂field ν, ¬ShapeInclusions body w) ∧
    ∀ ε : ℚ, ∀ hε : 0 < ε,
      valid (approximateLaw ε hε) 1 ∧
      tvDist law.val.toMeasure (edgeLaw (X (approximateLaw ε hε))).val.toMeasure < (ε:ℝ) ∧
      (rationalHull (approximateBody ε hε)).Nonempty ∧
      hausdorffDist (rationalHull (approximateBody ε hε)) body < (ε:ℝ) :=
  computable_infinite_support

open FPP.Lattice FPP.Lattice.Examples Set in
theorem threeGauges {a b c : ℝ}
    (ha : a ∈ Icc ((2:ℝ)⁻¹^78) ((2:ℝ)⁻¹^76))
    (hb : b ∈ Icc ((2:ℝ)⁻¹^106) ((2:ℝ)⁻¹^102))
    (hc : c ∈ Icc ((2:ℝ)⁻¹^110) ((2:ℝ)⁻¹^109)) :
    (∃ x ∈ Icc left right, FewAtoms (inputLaw x).val 2 ∧
      (∀ᵐ t ∂(inputLaw x).val.toMeasure, t ∈ Icc 1 2) ∧ realizes (inputLaw x) a b c) ∧
    (∃ x ∈ Icc left right, SmoothDensity (inputSmooth x).val 2 ∧ realizes (inputSmooth x) a b c) :=
  explicit_box ha hb hc

open FPP FPP.Lattice FPP.Lattice.Examples in
theorem levelOne (K : Set Plane) : test K 0 = firstMax K / 1458 :=
  first_evaluation K

open FPP FPP.Lattice in
theorem extendedMoment {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K) :
    Tendsto (fun k ↦ ENNReal.ofReal (test K k)) atTop
      (𝓝 (⨆ k, ENNReal.ofReal (test K k))) ∧
    (⨆ k, ENNReal.ofReal (test K k)) = optimalScale K ∧
    (optimalScale K ≠ ⊤ → ∃ ν : AdmissibleLaw,
      (∀ᵐ w ∂field ν.val, ShapeInclusions K w) ∧ (momentScale ν.val : ℝ≥0∞) = optimalScale K) :=
  extended_moment hk hc ho

open FPP FPP.Lattice Set in
theorem recovery {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K) (ho : 0 ∈ interior K)
    (hb : BddAbove (range (phi K))) :
    Tendsto (selectedLaw K ∘ recoveryIndex K) atTop (𝓝 (recoveredLaw K)) ∧
    ∃ ν : AdmissibleLaw, ν.val = recoveredLaw K ∧ limitShape ν = K ∧
      (momentScale ν.val:ℝ) = sInf (realizingMoments K) ∧
      ∀ᵐ w ∂field ν.val, ShapeInclusions K w :=
  recoveredLaw_spec hk hc ho hb

open FPP FPP.Lattice FPP.Lattice.PolyEval FPP.Exclusion in
theorem polarEstimate (S : Finset (ℚ × ℚ)) (h : (0 : Plane) ∈ interior (rationalHull S))
    (r ε : ℚ) (hr : 0 < r) (hε : 0 < ε) :
    |budgetDistance (rationalHull S) (r : ℝ).toNNReal - estimate S r ε hr hε| < ε :=
  estimate_spec S h r ε hr hε

open FPP.Lattice Set in
theorem finiteDensity :
    range compactShape ⊆ closure (compactShape '' {ρ : AdmissibleLaw | ∃ k, FewAtoms ρ.val k}) :=
  finite_shapes_dense

open FPP FPP.Lattice FPP.Interpolation Set in
theorem almostSureAgreement {D : Set Direction} (hD : D.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : AdmissibleLaw, FewAtoms μ.val ((sector '' D \ {0}).ncard + 1) ∧ Window μ ε ∧
      (∀ᵐ w ∂field μ.val, ShapeInclusions (limitShape μ) w) ∧
      ∃ ν : (ℕ → unitInterval) → AdmissibleLaw, Continuous ν ∧
        IsClosedEmbedding (fun y ↦ compactShape (ν y)) ∧
        ∀ y, Window (ν y) ε ∧
          (∀ᵐ w ∂field (ν y).val, ShapeInclusions (limitShape (ν y)) w) ∧
          (∀ ρ : ProbabilityMeasure ℝ≥0, ∀ k : ℕ, FewAtoms ρ k →
            ∀ᵐ w ∂field ρ, ¬ShapeInclusions (limitShape (ν y)) w) ∧
          ∀ v ∈ D, FPP.radius (limitShape μ) v = FPP.radius (limitShape (ν y)) v :=
  finite_agreement_ae hD hε

open FPP.Exclusion Set in
theorem rationalMasses (ε : ℚ) (hε : 0 < ε) :
    (∀ v ∈ approximateMasses ε hε, v.1 ∈ Icc (1:ℚ) 2 ∧ 0 < v.2) ∧
    (∑ v ∈ approximateMasses ε hε, v.2) = 1 ∧
    ∀ S : Set ℝ≥0, MeasurableSet S →
      |(law.val S : ℝ) - ∑ v ∈ approximateMasses ε hε,
        S.indicator (fun _ ↦ (v.2:ℝ)) (v.1:ℝ).toNNReal| < (ε:ℝ)/2 :=
  approximateMasses_spec ε hε

open LiebOxford in
theorem remainder (n : ℕ) (hn : 1 ≤ n) :
    0 < sharp - (b n : ℝ) ∧ sharp - (b n : ℝ) ≤ (23/2) / 2^n :=
  sharp_remainder n hn

open LiebOxford in
theorem scanError (p : ℕ) :
    0 ≤ sharp - ((level (p+4)).enumerate : ℝ) ∧
      sharp - ((level (p+4)).enumerate : ℝ) < 1 / (2 : ℝ)^p :=
  enumerate_error p

open LiebOxford in
theorem scanRegisters (n : ℕ) (hn : 1 ≤ n) {m : ℕ} {best : ℚ}
    (hr : (level n).Running m best) :
    m.size ≤ 70 * 9 * 2^16 * n * (level n).t^66 + 1 ∧
    best.num.natAbs ≤ 2^scoreBits (2^n) ∧ best.den ≤ 2^scoreBits (2^n) :=
  running_size n hn hr

open Nirenberg Nirenberg.Spectral.Series in
theorem firstScore (K : Sphere → ℝ) : spectralScore K 1 = 0 :=
  score_one_zero K

open Nirenberg Nirenberg.Harmonic Nirenberg.Interpolation Nirenberg.HeightCheck in
theorem negativeMatch :
    Match (fun _ => -1) 1 1 (Nirenberg.Interpolation.curvature v) v ∧
      1 < minimum v ∧ ¬Prescribable (fun _ => -1) :=
  example_match

open Nirenberg Nirenberg.Harmonic Nirenberg.Harmonic.Spatial Nirenberg.Spectral.Series in
theorem sphereRotation (U : Orthogonal) {K : Sphere → ℝ} (hK : Continuous K) (n : ℕ) :
    ((table gaunt (coefficient (K ∘ rotate U)) n).testMatrix_hermitian n).eigenvalues =
      ((table gaunt (coefficient K) n).testMatrix_hermitian n).eigenvalues :=
  eigenvalues_rotate U hK n

open Nirenberg Set in
theorem minimumDilation {K : Sphere → ℝ} (hK : ∀ c : Bool, ContDiff ℝ ∞ (K ∘ chart c))
    (hb : 0 < beta K) :
    IsLeast {D : ℝ | ∃ u, Realizes K u ∧ IsGreatest (range fun s => Real.exp (u s)) D}
      (beta K)⁻¹ :=
  least_dilation hK hb

open Nirenberg Nirenberg.Harmonic Nirenberg.Spectral.Series in
theorem roundCertificate :
    3/4 ≤ (table gaunt (coefficient (fun _ => 1)) 64).rho 64 :=
  Spectral.Round.round_three_quarters

open Nirenberg.Harmonic Nirenberg.Spectral Nirenberg.Spectral.First in
theorem firstMatrix :
    ((Series.table gaunt (coefficient (fun _ => 0)) 1).testMatrix 1).submatrix
      firstOrder firstOrder =
    (-1 / 154791 : ℝ) • Matrix.diagonal
      ![51543048, 280717266, 209029776, 60413776, 60413776, 60413776] :=
  matrix_exact

end ProofAtlas.Checkpoints

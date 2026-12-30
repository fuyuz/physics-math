module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.MasslessCrossSection
public import PhysicsMath.ParticlePhysics.WeakBosons.FermionDecays
public import PhysicsMath.ParticlePhysics.WeakBosons.ZAmplitude

/-!
# The Z resonance in `e⁺e⁻` collisions

`e⁺e⁻ → f f̄` without masses, `f ≠ e`, with the exchange of a photon and of a Z boson: for the
chiralities `i, j` of the electron and the fermion the coefficient of the currents is
`A_ij = e² Q_e Q_f/s + c_i^e c_j^f/(s - M² + iMΓ)`. In the centre of momentum frame

`¼ ∑ |amplitude|² = (s²/4) [(|A_LL|² + |A_RR|²)(1 + cos θ)² + (|A_LR|² + |A_RL|²)(1 - cos θ)²]`

and `σ = (s/(48π)) ∑_ij |A_ij|²`. At `s = M²` the Z boson alone gives
`σ = 12π Γ_e Γ_f/(M² Γ²)`, with the partial widths of `FermionDecays.lean`, and the asymmetry
between the two hemispheres is `¾ 𝒜_e 𝒜_f`.

## Physical assumptions
The golden rule; the free Dirac equation for the four fermions, which have no mass. The amplitude
`resonanceAmplitude` with the coefficients `exchangeCoefficient` is an input; so are the form of
the propagator of the unstable boson and its total width `Γ`. The couplings `c_i` of the Z boson
are those of `neutralCoupling`, the charge of the photon is `elementaryCharge`
(`Electroweak/Masses.lean`, `neutral_coupling`).

## Main definitions
- `exchangeCoefficient`, `resonanceSquare`, `chiralAsymmetry`

## Main results
- `resonanceSquare_massless`: **the angular distribution**
- `isCrossSection_resonance_iff`: **`σ = (s/(48π)) ∑ |A_ij|²`**
- `isCrossSection_forward_iff`, `isCrossSection_backward_iff`
- `resonance_peak`: **`σ = 12π Γ_e Γ_f/(M² Γ²)`**; `resonance_peak_le`: `σ ≤ 3π/M²`
- `isCrossSection_resonance_photon_iff`: `4πα²/(3s)` for the photon alone
- `partialWidth_of_peak`: the height and the width of the peak give the partial width
- `forwardBackward_asymmetry`: **`A_FB = ¾ 𝒜_e 𝒜_f`**
- `chiralAsymmetry_lepton_eq_zero_iff`: for charged leptons `𝒜 = 0` iff `sin²θ_W = ¼`

## Not covered
`f = e`, where a boson is also exchanged between the incoming and the outgoing particle; the masses
of the fermions; radiative corrections, in particular the photons radiated by the beams, which
lower the peak by about a quarter.

## References
- The ALEPH, DELPHI, L3, OPAL and SLD Collaborations and others, *Precision electroweak
  measurements on the Z resonance*, Phys. Rep. **427**, 257 (2006)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §5.2
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.WeakBosons

open Matrix Complex MeasureTheory Set Real PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.Electroweak
open scoped RealInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The coefficient of the currents of chiralities `i` of the electron and `j` of the fermion:
the photon, `e² Q_e Q_f/s`, and the Z boson of mass `M` and width `Γ` with the couplings `ce i`,
`cf j`. -/
noncomputable def exchangeCoefficient (e Qe Qf : ℝ) (ce cf : Fin 2 → ℝ) (s M Γ : ℝ)
    (i j : Fin 2) : ℂ :=
  ((e ^ 2 * Qe * Qf / s : ℝ) : ℂ) + (ce i * cf j : ℝ) / (((s - M ^ 2 : ℝ) : ℂ) + I * (M * Γ : ℝ))

/-- The square of the amplitude, averaged over the spins of the electron and the positron and
summed over those of the fermion (momentum `p`) and the antifermion (momentum `q`). -/
noncomputable def resonanceSquare (γ : Fin 4 → Matrix n n ℂ) (A : Fin 2 → Fin 2 → ℂ)
    (vb ua : Fin 2 → n → ℂ) (uc vd : Momentum → Fin 2 → n → ℂ) (p q : Momentum) : ℝ :=
  4⁻¹ * ∑ a, ∑ b, ∑ c, ∑ d, normSq (resonanceAmplitude γ A (vb a) (ua b) (uc p c) (vd q d))

/-- `|A_LL|² + |A_RR|²`. -/
noncomputable def sameChirality (A : Fin 2 → Fin 2 → ℂ) : ℝ := normSq (A 0 0) + normSq (A 1 1)

/-- `|A_LR|² + |A_RL|²`. -/
noncomputable def oppositeChirality (A : Fin 2 → Fin 2 → ℂ) : ℝ :=
  normSq (A 0 1) + normSq (A 1 0)

variable (A : Fin 2 → Fin 2 → ℂ) {s : ℝ} {k : Momentum} {ua vb : Fin 2 → n → ℂ}
  {uc vd : Momentum → Fin 2 → n → ℂ}

/-- The square of the amplitude for the final momenta `p`, `-p`, off the energy shell. -/
theorem resonanceSquare_cm (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (hua : IsSpinorPair γ 0 (fourMomentum 0 k) ua)
    (hvb : IsSpinorPair γ 0 (fourMomentum 0 (-k)) vb)
    (huc : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (uc p))
    (hvd : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (vd q)) (p : Momentum) :
    resonanceSquare γ A vb ua uc vd p (-p)
      = 4 * (sameChirality A * (‖k‖ * ‖p‖ + ⟪k, p⟫) ^ 2
        + oppositeChirality A * (‖k‖ * ‖p‖ - ⟪k, p⟫) ^ 2) := by
  rw [resonanceSquare, sum_normSq_resonanceAmplitude h hcard A (spinSum_massless h hcard hua)
    (spinSum_massless h hcard hvb) (spinSum_massless h hcard (huc p))
    (spinSum_massless h hcard (hvd (-p)))]
  simp only [minkowski_massless, norm_neg, inner_neg_left, inner_neg_right, neg_neg,
    sub_neg_eq_add, sameChirality, oppositeChirality]
  ring

/-- **The angular distribution**:
`(s²/4) [(|A_LL|² + |A_RR|²)(1 + cos θ)² + (|A_LR|² + |A_RL|²)(1 - cos θ)²]`. -/
theorem resonanceSquare_massless (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (hs : 0 < s)
    (hk : ‖k‖ = √s / 2) {p : Momentum} (hp : ‖p‖ = √s / 2)
    (hua : IsSpinorPair γ 0 (fourMomentum 0 k) ua)
    (hvb : IsSpinorPair γ 0 (fourMomentum 0 (-k)) vb)
    (huc : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (uc p))
    (hvd : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (vd q)) :
    resonanceSquare γ A vb ua uc vd p (-p)
      = s ^ 2 / 4 * (sameChirality A * (1 + ⟪k, p⟫ / (‖k‖ * ‖p‖)) ^ 2
        + oppositeChirality A * (1 - ⟪k, p⟫ / (‖k‖ * ‖p‖)) ^ 2) := by
  have hw : (√s) ≠ 0 := (sqrt_pos.2 hs).ne'
  have hs2 : s = √s ^ 2 := (sq_sqrt hs.le).symm
  rw [resonanceSquare_cm A h hcard hua hvb huc hvd, hk, hp]
  generalize √s = w at hs2 hw ⊢
  subst hs2
  field_simp
  ring

/-- The rule for a square of the amplitude that is `4 |p|²` times a function `f` of the cosine of
the angle to the beam. -/
private theorem isCrossSection_angle_iff {σ : ℝ} (hs : 0 < s) (hk : ‖k‖ = √s / 2)
    {W : Momentum → Momentum → ℝ} {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ z ∈ Icc (-1 : ℝ) 1, |f z| ≤ C)
    (hW : ∀ p : Momentum, p ≠ 0 → W p (-p) = 4 * ‖p‖ ^ 2 * f (⟪k, p⟫ / (‖k‖ * ‖p‖))) :
    IsCrossSection s 0 0 W σ ↔ σ = (∫ z in (-1 : ℝ)..1, f z) / (32 * π) := by
  have hk0 : 0 < ‖k‖ := hk ▸ div_pos (sqrt_pos.2 hs) two_pos
  set u : Momentum := ‖k‖⁻¹ • k with hu
  have hu1 : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1 hk0)
  refine isCrossSection_massless_angle_iff hs hu1 (g := fun _ z => f z)
    (hf.comp measurable_snd) (fun ρ => ⟨ρ ^ 2 * C, fun r z h0 hr hz => ?_⟩) (fun p hp => ?_)
    (by fun_prop)
  · exact mul_le_mul (pow_le_pow_left₀ h0.le hr 2) (hC z hz) (abs_nonneg _) (sq_nonneg _)
  · have hp0 := norm_ne_zero_iff.2 hp
    have hc : ⟪u, p⟫ / ‖p‖ = ⟪k, p⟫ / (‖k‖ * ‖p‖) := by
      rw [hu, real_inner_smul_left]
      ring
    rw [hW p hp, hc]
    field_simp

/-- `∫ X (1 + z)² + Y (1 - z)² dz` between `a` and `b`. -/
private theorem integral_angular (X Y a b : ℝ) :
    ∫ z in a..b, (X * (1 + z) ^ 2 + Y * (1 - z) ^ 2)
      = X * ((1 + b) ^ 3 - (1 + a) ^ 3) / 3 + Y * ((1 - a) ^ 3 - (1 - b) ^ 3) / 3 := by
  have h : ∀ z : ℝ, HasDerivAt (fun z => X * (1 + z) ^ 3 / 3 - Y * (1 - z) ^ 3 / 3)
      (X * (1 + z) ^ 2 + Y * (1 - z) ^ 2) z := fun z => by
    have h1 := ((((hasDerivAt_id' z).const_add 1).fun_pow 3).const_mul X).div_const 3
    have h2 := ((((hasDerivAt_id' z).const_sub 1).fun_pow 3).const_mul Y).div_const 3
    refine (h1.fun_sub h2).congr_deriv ?_
    rw [show 3 - 1 = 2 from rfl]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => h z)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

private theorem angular_bound (X Y : ℝ) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    |X * (1 + z) ^ 2 + Y * (1 - z) ^ 2| ≤ |X| * 4 + |Y| * 4 := by
  have h1 : |(1 + z) ^ 2| ≤ 4 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [hz.1, hz.2]
  have h2 : |(1 - z) ^ 2| ≤ 4 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [hz.1, hz.2]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

/-- The square of the amplitude for `p`, `-p` as a function of the angle. -/
private theorem resonanceSquare_angle (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (hs : 0 < s) (hk : ‖k‖ = √s / 2) (hua : IsSpinorPair γ 0 (fourMomentum 0 k) ua)
    (hvb : IsSpinorPair γ 0 (fourMomentum 0 (-k)) vb)
    (huc : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (uc p))
    (hvd : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (vd q)) {p : Momentum} (hp : p ≠ 0) :
    resonanceSquare γ A vb ua uc vd p (-p)
      = 4 * ‖p‖ ^ 2 * (s / 4 * sameChirality A * (1 + ⟪k, p⟫ / (‖k‖ * ‖p‖)) ^ 2
        + s / 4 * oppositeChirality A * (1 - ⟪k, p⟫ / (‖k‖ * ‖p‖)) ^ 2) := by
  have hk0 : ‖k‖ ≠ 0 := hk ▸ (div_pos (sqrt_pos.2 hs) two_pos).ne'
  have hp0 := norm_ne_zero_iff.2 hp
  have hks : s = 4 * ‖k‖ ^ 2 := by
    rw [hk, div_pow, sq_sqrt hs.le]
    ring
  rw [resonanceSquare_cm A h hcard hua hvb huc hvd]
  generalize ⟪k, p⟫ = c
  rw [hks]
  field_simp

/-- **The cross section**: `σ = (s/(48π)) ∑_ij |A_ij|²`. -/
theorem isCrossSection_resonance_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (hs : 0 < s) (hk : ‖k‖ = √s / 2) (hua : IsSpinorPair γ 0 (fourMomentum 0 k) ua)
    (hvb : IsSpinorPair γ 0 (fourMomentum 0 (-k)) vb)
    (huc : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (uc p))
    (hvd : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (vd q)) {σ : ℝ} :
    IsCrossSection s 0 0 (resonanceSquare γ A vb ua uc vd) σ
      ↔ σ = s / (48 * π) * (sameChirality A + oppositeChirality A) := by
  rw [isCrossSection_angle_iff hs hk (f := fun z => s / 4 * sameChirality A * (1 + z) ^ 2
    + s / 4 * oppositeChirality A * (1 - z) ^ 2) (by fun_prop)
    (fun z hz => angular_bound _ _ hz)
    (fun p hp => resonanceSquare_angle A h hcard hs hk hua hvb huc hvd hp), integral_angular]
  rw [show (s / 4 * sameChirality A * ((1 + 1) ^ 3 - (1 + -1) ^ 3) / 3
        + s / 4 * oppositeChirality A * ((1 - -1) ^ 3 - (1 - 1) ^ 3) / 3) / (32 * π)
      = s / (48 * π) * (sameChirality A + oppositeChirality A) by
    have := pi_ne_zero
    field_simp
    ring]

/-- **The forward hemisphere**, `cos θ > 0`: `σ_F = (s/(384π)) (7X + Y)` with
`X = |A_LL|² + |A_RR|²`, `Y = |A_LR|² + |A_RL|²`. -/
theorem isCrossSection_forward_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (hs : 0 < s) (hk : ‖k‖ = √s / 2) (hua : IsSpinorPair γ 0 (fourMomentum 0 k) ua)
    (hvb : IsSpinorPair γ 0 (fourMomentum 0 (-k)) vb)
    (huc : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (uc p))
    (hvd : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (vd q)) {σ : ℝ} :
    IsCrossSection s 0 0
        (fun p q => if 0 < ⟪k, p⟫ then resonanceSquare γ A vb ua uc vd p q else 0) σ
      ↔ σ = s / (384 * π) * (7 * sameChirality A + oppositeChirality A) := by
  set f : ℝ → ℝ := fun z => s / 4 * sameChirality A * (1 + z) ^ 2
    + s / 4 * oppositeChirality A * (1 - z) ^ 2 with hf
  have hfm : Measurable f := by fun_prop
  have hfc : Continuous f := by fun_prop
  have hk0 : 0 < ‖k‖ := hk ▸ div_pos (sqrt_pos.2 hs) two_pos
  rw [isCrossSection_angle_iff hs hk (f := fun z => if 0 < z then f z else 0)
    (Measurable.ite measurableSet_Ioi hfm measurable_const)
    (C := |s / 4 * sameChirality A| * 4 + |s / 4 * oppositeChirality A| * 4) (fun z hz => ?_)
    (fun p hp => ?_)]
  · have h0 : EqOn (fun z => if 0 < z then f z else 0) (fun _ => 0) (uIcc (-1) 0) := by
      intro z hz
      rw [uIcc_of_le (by norm_num)] at hz
      exact ite_eq_right (not_lt.2 hz.2)
    have h1 : ∀ᵐ z : ℝ, z ∈ uIoc (0 : ℝ) 1 → (if 0 < z then f z else 0) = f z := by
      refine Filter.Eventually.of_forall fun z hz => ?_
      rw [uIoc_of_le zero_le_one] at hz
      exact ite_eq_left hz.1
    have hi0 : IntervalIntegrable (fun z => if 0 < z then f z else 0) volume (-1) 0 :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr (h0.symm.mono uIoc_subset_uIcc)
    have hi1 : IntervalIntegrable (fun z => if 0 < z then f z else 0) volume 0 1 :=
      (hfc.intervalIntegrable 0 1).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).2 (h1.mono fun z h hz => (h hz).symm))
    rw [← intervalIntegral.integral_add_adjacent_intervals hi0 hi1,
      intervalIntegral.integral_congr h0, intervalIntegral.integral_congr_ae h1,
      intervalIntegral.integral_zero, zero_add, hf, integral_angular]
    rw [show (s / 4 * sameChirality A * ((1 + 1) ^ 3 - (1 + 0) ^ 3) / 3
          + s / 4 * oppositeChirality A * ((1 - 0) ^ 3 - (1 - 1) ^ 3) / 3) / (32 * π)
        = s / (384 * π) * (7 * sameChirality A + oppositeChirality A) by
      have := pi_ne_zero
      field_simp
      ring]
  · split_ifs
    · exact angular_bound _ _ hz
    · rw [abs_zero]
      positivity
  · have hpos : 0 < ⟪k, p⟫ / (‖k‖ * ‖p‖) ↔ 0 < ⟪k, p⟫ :=
      div_pos_iff_of_pos_right (mul_pos hk0 (norm_pos_iff.2 hp))
    simp only [hpos]
    split_ifs
    · exact resonanceSquare_angle A h hcard hs hk hua hvb huc hvd hp
    · rw [mul_zero]

/-- **The backward hemisphere**, `cos θ < 0`: `σ_B = (s/(384π)) (X + 7Y)`. -/
theorem isCrossSection_backward_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (hs : 0 < s) (hk : ‖k‖ = √s / 2) (hua : IsSpinorPair γ 0 (fourMomentum 0 k) ua)
    (hvb : IsSpinorPair γ 0 (fourMomentum 0 (-k)) vb)
    (huc : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (uc p))
    (hvd : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (vd q)) {σ : ℝ} :
    IsCrossSection s 0 0
        (fun p q => if ⟪k, p⟫ < 0 then resonanceSquare γ A vb ua uc vd p q else 0) σ
      ↔ σ = s / (384 * π) * (sameChirality A + 7 * oppositeChirality A) := by
  set f : ℝ → ℝ := fun z => s / 4 * sameChirality A * (1 + z) ^ 2
    + s / 4 * oppositeChirality A * (1 - z) ^ 2 with hf
  have hfm : Measurable f := by fun_prop
  have hfc : Continuous f := by fun_prop
  have hk0 : 0 < ‖k‖ := hk ▸ div_pos (sqrt_pos.2 hs) two_pos
  rw [isCrossSection_angle_iff hs hk (f := fun z => if z < 0 then f z else 0)
    (Measurable.ite measurableSet_Iio hfm measurable_const)
    (C := |s / 4 * sameChirality A| * 4 + |s / 4 * oppositeChirality A| * 4) (fun z hz => ?_)
    (fun p hp => ?_)]
  · have h0 : EqOn (fun z => if z < 0 then f z else 0) (fun _ => 0) (uIcc 0 1) := by
      intro z hz
      rw [uIcc_of_le zero_le_one] at hz
      exact ite_eq_right (not_lt.2 hz.1)
    have h1 : ∀ᵐ z : ℝ, z ∈ uIoc (-1 : ℝ) 0 → (if z < 0 then f z else 0) = f z := by
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with z h0 hz
      rw [uIoc_of_le (by norm_num)] at hz
      exact ite_eq_left (lt_of_le_of_ne hz.2 h0)
    have hi0 : IntervalIntegrable (fun z => if z < 0 then f z else 0) volume 0 1 :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr (h0.symm.mono uIoc_subset_uIcc)
    have hi1 : IntervalIntegrable (fun z => if z < 0 then f z else 0) volume (-1) 0 :=
      (hfc.intervalIntegrable (-1) 0).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).2 (h1.mono fun z h hz => (h hz).symm))
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi0,
      intervalIntegral.integral_congr h0, intervalIntegral.integral_congr_ae h1,
      intervalIntegral.integral_zero, add_zero, hf, integral_angular]
    rw [show (s / 4 * sameChirality A * ((1 + 0) ^ 3 - (1 + -1) ^ 3) / 3
          + s / 4 * oppositeChirality A * ((1 - -1) ^ 3 - (1 - 0) ^ 3) / 3) / (32 * π)
        = s / (384 * π) * (sameChirality A + 7 * oppositeChirality A) by
      have := pi_ne_zero
      field_simp
      ring]
  · split_ifs
    · exact angular_bound _ _ hz
    · rw [abs_zero]
      positivity
  · have hneg : ⟪k, p⟫ / (‖k‖ * ‖p‖) < 0 ↔ ⟪k, p⟫ < 0 := by
      rw [div_lt_iff₀ (mul_pos hk0 (norm_pos_iff.2 hp)), zero_mul]
    simp only [hneg]
    split_ifs
    · exact resonanceSquare_angle A h hcard hs hk hua hvb huc hvd hp
    · rw [mul_zero]

/-- **The photon alone**: `A_ij = e²/s` for all chiralities gives `σ = 4πα²/(3s)` with
`α = e²/(4π)`, as in `MuonPairs.lean`. -/
theorem isCrossSection_resonance_photon_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (e M Γ : ℝ) (hs : 0 < s) (hk : ‖k‖ = √s / 2)
    (hua : IsSpinorPair γ 0 (fourMomentum 0 k) ua)
    (hvb : IsSpinorPair γ 0 (fourMomentum 0 (-k)) vb)
    (huc : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (uc p))
    (hvd : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (vd q)) {σ : ℝ} :
    IsCrossSection s 0 0 (resonanceSquare γ
        (exchangeCoefficient e (-1) (-1) 0 0 s M Γ) vb ua uc vd) σ
      ↔ σ = 4 * π * (e ^ 2 / (4 * π)) ^ 2 / (3 * s) := by
  have hA : ∀ i j, exchangeCoefficient e (-1) (-1) 0 0 s M Γ i j = ((e ^ 2 / s : ℝ) : ℂ) := by
    intro i j
    simp [exchangeCoefficient]
  rw [isCrossSection_resonance_iff _ h hcard hs hk hua hvb huc hvd]
  simp only [sameChirality, oppositeChirality, hA, normSq_ofReal]
  refine Eq.congr_right ?_
  have := pi_ne_zero
  have := hs.ne'
  field_simp
  ring

/-! ### At the resonance -/

/-- At `s = M²` and without the photon, `|A_ij|² = (c_i^e c_j^f)²/(MΓ)²`. -/
theorem normSq_exchangeCoefficient_peak (ce cf : Fin 2 → ℝ) (M Γ : ℝ) (i j : Fin 2) :
    normSq (exchangeCoefficient 0 0 0 ce cf (M ^ 2) M Γ i j)
      = ce i ^ 2 * cf j ^ 2 / (M * Γ) ^ 2 := by
  have h : exchangeCoefficient 0 0 0 ce cf (M ^ 2) M Γ i j
      = (ce i * cf j : ℝ) / (I * (M * Γ : ℝ)) := by
    rw [exchangeCoefficient, sub_self, ofReal_zero, zero_add]
    norm_num
  rw [h, normSq_div, normSq_mul, normSq_I, one_mul, normSq_ofReal, normSq_ofReal]
  ring

/-- **The peak of the resonance**: at `s = M²` the Z boson alone gives
`σ = 12π Γ_e Γ_f/(M² Γ²)`, where `Γ_e`, `Γ_f` are the rates of `Z → e⁺e⁻` and `Z → f f̄` and `Γ`
the total width. -/
theorem resonance_peak (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (ce cf : Fin 2 → ℝ)
    {M Γ Γe Γf σ : ℝ} (hM : 0 < M) (hΓ : Γ ≠ 0) (hk : ‖k‖ = M / 2)
    (hua : IsSpinorPair γ 0 (fourMomentum 0 k) ua)
    (hvb : IsSpinorPair γ 0 (fourMomentum 0 (-k)) vb)
    (huc : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (uc p))
    (hvd : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (vd q))
    {ε : Fin 3 → FourVector} (hε : IsPolarizationTriple (fourMomentum M 0) M ε)
    (hΓe : IsDecayRate₂ M 0 0 (vectorFermionSquare γ (ce 0) (ce 1) ε uc vd) Γe)
    (hΓf : IsDecayRate₂ M 0 0 (vectorFermionSquare γ (cf 0) (cf 1) ε uc vd) Γf)
    (hσ : IsCrossSection (M ^ 2) 0 0 (resonanceSquare γ
      (exchangeCoefficient 0 0 0 ce cf (M ^ 2) M Γ) vb ua uc vd) σ) :
    σ = 12 * π * Γe * Γf / (M ^ 2 * Γ ^ 2) := by
  have hk' : ‖k‖ = √(M ^ 2) / 2 := by rw [hk, sqrt_sq hM.le]
  have hrate : ∀ (c : Fin 2 → ℝ) (G : ℝ),
      IsDecayRate₂ M 0 0 (vectorFermionSquare γ (c 0) (c 1) ε uc vd) G
        → G = M * (c 0 ^ 2 + c 1 ^ 2) / (24 * π) := fun c G hG => by
    have := (isDecayRate_vectorFermion_iff h hcard (c 0) (c 1) 1 hM hε huc hvd).1
      (by simpa only [one_mul] using hG)
    rwa [one_mul] at this
  rw [isCrossSection_resonance_iff _ h hcard (pow_pos hM 2) hk' hua hvb huc hvd] at hσ
  rw [hσ, hrate ce Γe hΓe, hrate cf Γf hΓf, sameChirality, oppositeChirality]
  simp only [normSq_exchangeCoefficient_peak]
  have := pi_ne_zero
  have := hM.ne'
  field_simp
  ring

/-- **The peak is bounded**: if the two channels are part of the total width, `σ ≤ 3π/M²`. -/
theorem resonance_peak_le {M Γ Γe Γf : ℝ} (hM : 0 < M) (he : 0 ≤ Γe) (hf : 0 ≤ Γf)
    (hΓ : 0 < Γ) (hsum : Γe + Γf ≤ Γ) :
    12 * π * Γe * Γf / (M ^ 2 * Γ ^ 2) ≤ 3 * π / M ^ 2 := by
  have h1 : 4 * (Γe * Γf) ≤ Γ ^ 2 := by
    have := pow_le_pow_left₀ (add_nonneg he hf) hsum 2
    nlinarith [sq_nonneg (Γe - Γf)]
  rw [div_le_div_iff₀ (mul_pos (pow_pos hM 2) (pow_pos hΓ 2)) (pow_pos hM 2)]
  have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3)
    pi_pos.le) (sq_nonneg M))
  linear_combination this

/-- **The height and the width of the peak give the partial width**: if the peak of the channel
of a second lepton of the same partial width `Γℓ` has the height `σ`, then `Γℓ = MΓ √(σ/(12π))`.
The invisible width is then what is missing in `Γ`. -/
theorem partialWidth_of_peak {M Γ Γℓ σ : ℝ} (hM : 0 < M) (hΓ : 0 < Γ) (hℓ : 0 ≤ Γℓ)
    (hσ : σ = 12 * π * Γℓ * Γℓ / (M ^ 2 * Γ ^ 2)) : Γℓ = M * Γ * √(σ / (12 * π)) := by
  have h1 : σ / (12 * π) = (Γℓ / (M * Γ)) ^ 2 := by
    have := pi_ne_zero
    rw [hσ]
    field_simp
  rw [h1, sqrt_sq (div_nonneg hℓ (mul_pos hM hΓ).le), mul_div_cancel₀ _ (mul_pos hM hΓ).ne']

/-- The asymmetry `𝒜 = (c_L² - c_R²)/(c_L² + c_R²)` of the couplings of a fermion. It is `0`, with
no meaning, if both couplings vanish. -/
noncomputable def chiralAsymmetry (c : Fin 2 → ℝ) : ℝ := (c 0 ^ 2 - c 1 ^ 2) / (c 0 ^ 2 + c 1 ^ 2)

/-- **The asymmetry between forwards and backwards at the resonance**:
`(σ_F - σ_B)/(σ_F + σ_B) = ¾ 𝒜_e 𝒜_f`. -/
theorem forwardBackward_asymmetry (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    {ce cf : Fin 2 → ℝ} (hce : ce 0 ^ 2 + ce 1 ^ 2 ≠ 0) (hcf : cf 0 ^ 2 + cf 1 ^ 2 ≠ 0)
    {M Γ σF σB : ℝ} (hM : 0 < M) (hΓ : Γ ≠ 0) (hk : ‖k‖ = M / 2)
    (hua : IsSpinorPair γ 0 (fourMomentum 0 k) ua)
    (hvb : IsSpinorPair γ 0 (fourMomentum 0 (-k)) vb)
    (huc : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (uc p))
    (hvd : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (vd q))
    (hF : IsCrossSection (M ^ 2) 0 0 (fun p q => if 0 < ⟪k, p⟫ then resonanceSquare γ
      (exchangeCoefficient 0 0 0 ce cf (M ^ 2) M Γ) vb ua uc vd p q else 0) σF)
    (hB : IsCrossSection (M ^ 2) 0 0 (fun p q => if ⟪k, p⟫ < 0 then resonanceSquare γ
      (exchangeCoefficient 0 0 0 ce cf (M ^ 2) M Γ) vb ua uc vd p q else 0) σB) :
    (σF - σB) / (σF + σB) = 3 / 4 * chiralAsymmetry ce * chiralAsymmetry cf := by
  have hk' : ‖k‖ = √(M ^ 2) / 2 := by rw [hk, sqrt_sq hM.le]
  rw [isCrossSection_forward_iff _ h hcard (pow_pos hM 2) hk' hua hvb huc hvd] at hF
  rw [isCrossSection_backward_iff _ h hcard (pow_pos hM 2) hk' hua hvb huc hvd] at hB
  set X := sameChirality (exchangeCoefficient 0 0 0 ce cf (M ^ 2) M Γ) with hX
  set Y := oppositeChirality (exchangeCoefficient 0 0 0 ce cf (M ^ 2) M Γ) with hY
  have hXv : X = (ce 0 ^ 2 * cf 0 ^ 2 + ce 1 ^ 2 * cf 1 ^ 2) / (M * Γ) ^ 2 := by
    rw [hX, sameChirality, normSq_exchangeCoefficient_peak, normSq_exchangeCoefficient_peak,
      add_div]
  have hYv : Y = (ce 0 ^ 2 * cf 1 ^ 2 + ce 1 ^ 2 * cf 0 ^ 2) / (M * Γ) ^ 2 := by
    rw [hY, oppositeChirality, normSq_exchangeCoefficient_peak, normSq_exchangeCoefficient_peak,
      add_div]
  have hsum : X + Y = (ce 0 ^ 2 + ce 1 ^ 2) * (cf 0 ^ 2 + cf 1 ^ 2) / (M * Γ) ^ 2 := by
    rw [hXv, hYv]
    ring
  have hXY : X + Y ≠ 0 := by
    rw [hsum]
    exact div_ne_zero (mul_ne_zero hce hcf) (pow_ne_zero 2 (mul_ne_zero hM.ne' hΓ))
  have h1 : (σF - σB) / (σF + σB) = 3 / 4 * ((X - Y) / (X + Y)) := by
    have h0 : M ^ 2 / (384 * π) * 8 ≠ 0 :=
      mul_ne_zero (div_ne_zero (pow_ne_zero 2 hM.ne') (by positivity)) (by norm_num)
    rw [show σF - σB = M ^ 2 / (384 * π) * 8 * (3 / 4 * (X - Y)) by rw [hF, hB]; ring,
      show σF + σB = M ^ 2 / (384 * π) * 8 * (X + Y) by rw [hF, hB]; ring,
      mul_div_mul_left _ _ h0, mul_div_assoc]
  have h2 : X - Y = (ce 0 ^ 2 - ce 1 ^ 2) * (cf 0 ^ 2 - cf 1 ^ 2) / (M * Γ) ^ 2 := by
    rw [hXv, hYv]
    ring
  rw [h1, h2, hsum, chiralAsymmetry, chiralAsymmetry]
  have := mul_ne_zero hM.ne' hΓ
  field_simp

/-- **For charged leptons the asymmetry vanishes iff `sin²θ_W = ¼`**: their couplings to the Z
boson are those of `T₃ = -½`, `Q = -1`. -/
theorem chiralAsymmetry_lepton_eq_zero_iff {g : ℝ} (hg : g ≠ 0) (g' : ℝ) :
    chiralAsymmetry ![neutralCoupling g g' (-1 / 2) (-1 / 2), neutralCoupling g g' 0 (-1)] = 0
      ↔ sinWeinberg g g' ^ 2 = 1 / 4 := by
  have h0 : 0 < g ^ 2 + g' ^ 2 := add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
  have hc : g / cosWeinberg g g' ≠ 0 :=
    div_ne_zero hg (div_ne_zero hg (sqrt_pos.2 h0).ne')
  set x := sinWeinberg g g' ^ 2 with hx
  have e1 : neutralCoupling g g' (-1 / 2) (-1 / 2) = g / cosWeinberg g g' * (x - 1 / 2) := by
    rw [neutralCoupling_eq hg, hx]
    ring
  have e2 : neutralCoupling g g' 0 (-1) = g / cosWeinberg g g' * x := by
    rw [neutralCoupling_eq hg, hx]
    ring
  have hden : (g / cosWeinberg g g' * (x - 1 / 2)) ^ 2 + (g / cosWeinberg g g' * x) ^ 2 ≠ 0 := by
    have h1 : 0 < (x - 1 / 2) ^ 2 + x ^ 2 := by nlinarith [sq_nonneg (x - 1 / 4)]
    have h2 := mul_pos (pow_two_pos_of_ne_zero hc) h1
    refine (lt_of_lt_of_eq h2 ?_).ne'
    ring
  have hnum : (g / cosWeinberg g g' * (x - 1 / 2)) ^ 2 - (g / cosWeinberg g g' * x) ^ 2
      = (g / cosWeinberg g g') ^ 2 * (1 / 4 - x) := by
    ring
  simp only [chiralAsymmetry, cons_val_zero, cons_val_one, cons_val_fin_one, e1, e2]
  rw [div_eq_zero_iff, or_iff_left hden, hnum, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 hc), sub_eq_zero, eq_comm]

end PhysicsMath.ParticlePhysics.WeakBosons

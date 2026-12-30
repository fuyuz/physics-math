module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.PolarizedMuonStates

/-!
# The electrons of polarized muons

The decay rate of a muon at rest with its spin along `n`, into an electron (mass neglected) of
energy at most `x M/2` whose direction makes with `n` an angle of cosine at most `c`, is

`Γ(x, c) = G² M⁵/(192 π³) ∫₀ˣ ∫_{-1}^c y² [(3 - 2y) - (2y - 1) cos θ] d cos θ dy`.

Integrated over all energies the angular distribution is proportional to `1 - ⅓ cos θ`: more
electrons are emitted against the spin than along it.

## Physical assumptions
Those of `PolarizedMuon.lean`, and the golden rule `IsDecayRate₃`. The mass of the electron is
neglected.

## Main results
- `isDecayRate_polarizedMuon_iff`: **the distribution in energy and angle**
- `isDecayRate_polarizedMuon_cos_iff`: the angular distribution `1 - ⅓ cos θ`
- `isDecayRate_polarizedMuon_backward_iff`: `7/12` of the electrons go against the spin

## References
- R. L. Garwin, L. M. Lederman, M. Weinrich, *Observations of the failure of conservation of
  parity and charge conjugation in meson decays: the magnetic moment of the free muon*, Phys. Rev.
  **105**, 1415 (1957)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex MeasureTheory Filter Set Metric Real PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
open scoped Topology ENNReal RealInnerProductSpace

variable {m : Type*} [Fintype m] [DecidableEq m] {γ : Fin 4 → Matrix m m ℂ} {M : ℝ}
  {n : Momentum} {u : m → ℂ}

/-- The golden rule for the states with electron energy in `S`, where
`[0, s T] = [0, T/2] ∩ S`. -/
private theorem isDecayRate_polarizedMuonOn_iff (h : IsGammaFamily γ)
    (hcard : Fintype.card m = 4) (G : ℝ) {c Γ : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) (hM : 0 < M)
    (hn : ‖n‖ = 1) (hu : slash γ (fourMomentum M 0) *ᵥ u = (M : ℂ) • u)
    (hu2 : star u ⬝ᵥ u = ((2 * M : ℝ) : ℂ))
    (hspin : (gamma5 γ * slash γ (spinVector n)) *ᵥ u = u)
    {uν ue v : Momentum → Fin 2 → m → ℂ}
    (hν : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (uν k))
    (he : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (ue q))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k)) {S : Set ℝ} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) {s : ℝ → ℝ} (hs : Continuous s) (hs0 : ∀ T, 0 ≤ T → 0 ≤ s T)
    (hsT : ∀ T, 0 ≤ T → s T ≤ T / 2)
    (hSs : ∀ T, 0 ≤ T → Icc 0 (T / 2) ∩ S = Icc 0 (s T)) :
    IsDecayRate₃ M 0 0 0 (polarizedMuonSquareOn S c γ G u uν ue v n) Γ
      ↔ Γ = G ^ 2 / (16 * π ^ 3) * (c + 1)
        * ((c + 1) * (2 * M ^ 2 * s M ^ 3 / 9 - M * s M ^ 4 / 3)
          + (3 - c) * (M ^ 2 * s M ^ 3 / 9)) := by
  set k : ℝ := 32 * G ^ 2 * M with hk
  have hk0 : 0 ≤ k := by positivity
  -- the integral over the states below the energy `E`
  set g : ℝ → ℝ → ℝ := fun σ T => k * (T ^ 2 * s T ^ 3 / 9
    + (1 + σ) / 2 * (T ^ 2 * s T ^ 3 / 9 - T * s T ^ 4 / 3)) with hg
  set f : ℝ → ℝ := fun T => (c + 1) ^ 2 / 8 * g 1 T + (c + 1) * (3 - c) / 8 * g (-1) T with hf
  have hgc : ∀ σ, Continuous (g σ) := fun σ => by
    simp only [hg]
    fun_prop
  have hfc : Continuous f := ((hgc 1).const_mul _).add ((hgc (-1)).const_mul _)
  have hstates := polarized_states_integral h hcard G hc1 hc2 hM hn hu hu2 hspin hν he hv hS
  have hW : ∀ E, 0 ≤ E → π ^ 2 * (ENNReal.ofReal ((c + 1) ^ 2 / 8)
          * (∫⁻ e in energyTriangle 0 0 0, spinWeight k 1 S E e)
        + ENNReal.ofReal ((c + 1) * (3 - c) / 8)
          * ∫⁻ e in energyTriangle 0 0 0, spinWeight k (-1) S E e).toReal
      = π ^ 2 * ∫ T in (0 : ℝ)..E, f T := by
    intro E hE
    have ha : 0 ≤ (c + 1) ^ 2 / 8 := by positivity
    have hb : 0 ≤ (c + 1) * (3 - c) / 8 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    have hg0 : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → 0 ≤ ∫ T in (0 : ℝ)..E, g σ T := by
      intro σ hσ
      refine intervalIntegral.integral_nonneg hE fun T hT => ?_
      have h0 := hs0 T hT.1
      have h1 := hsT T hT.1
      have hT0 := hT.1
      rcases hσ with h | h
      · have h2 : g σ T = k * T * s T ^ 3 * (2 * T - 3 * s T) / 9 := by
          simp only [hg, h]
          ring
        have h3 : 0 ≤ 2 * T - 3 * s T := by linarith
        rw [h2]
        positivity
      · have h2 : g σ T = k * (T ^ 2 * s T ^ 3) / 9 := by
          simp only [hg, h]
          ring
        rw [h2]
        positivity
    have h1 := hg0 1 (Or.inl rfl)
    have h2 := hg0 (-1) (Or.inr rfl)
    have hsum : ∫ T in (0 : ℝ)..E, f T = (c + 1) ^ 2 / 8 * (∫ T in (0 : ℝ)..E, g 1 T)
        + (c + 1) * (3 - c) / 8 * ∫ T in (0 : ℝ)..E, g (-1) T := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_add (((hgc 1).const_mul _).intervalIntegrable _ _)
        (((hgc (-1)).const_mul _).intervalIntegrable _ _)
    rw [dalitz_spinWeight hk0 (Or.inl rfl) hS hs hs0 hsT hSs hE,
      dalitz_spinWeight hk0 (Or.inr rfl) hS hs hs0 hsT hSs hE, ← ENNReal.ofReal_mul ha,
      ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add (mul_nonneg ha h1) (mul_nonneg hb h2),
      ENNReal.toReal_ofReal (add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)), hsum]
  have hrule : IsDecayRate₃ M 0 0 0 (polarizedMuonSquareOn S c γ G u uν ue v n)
      (G ^ 2 / (16 * π ^ 3) * (c + 1)
        * ((c + 1) * (2 * M ^ 2 * s M ^ 3 / 9 - M * s M ^ 4 / 3)
          + (3 - c) * (M ^ 2 * s M ^ 3 / 9))) := by
    refine ⟨fun E => (hstates E).1, ?_⟩
    have h1 := ((hfc.integral_hasStrictDerivAt 0 M).hasDerivAt.const_mul (π ^ 2)).const_mul
      ((2 * M)⁻¹ * ((2 * π) ^ (3 * 3 - 4))⁻¹)
    have h2 : (2 * M)⁻¹ * ((2 * π) ^ (3 * 3 - 4))⁻¹ * (π ^ 2 * f M)
        = G ^ 2 / (16 * π ^ 3) * (c + 1)
          * ((c + 1) * (2 * M ^ 2 * s M ^ 3 / 9 - M * s M ^ 4 / 3)
            + (3 - c) * (M ^ 2 * s M ^ 3 / 9)) := by
      have := pi_ne_zero
      have := hM.ne'
      rw [show 3 * 3 - 4 = 5 from rfl]
      simp only [hf, hg, hk]
      field_simp
      ring
    rw [h2] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hM] with E hE
    exact congrArg _ ((hstates E).2.trans (hW E hE.le))
  exact ⟨fun h1 => h1.hasDerivAt.unique hrule.hasDerivAt, fun h1 => h1 ▸ hrule⟩

/-- The integral of the distribution in energy and angle. -/
private theorem integral_michel (x c : ℝ) :
    ∫ y in (0 : ℝ)..x, ∫ z in (-1 : ℝ)..c, y ^ 2 * ((3 - 2 * y) - (2 * y - 1) * z)
      = (c + 1) * (2 * (c + 5) * x ^ 3 - 3 * (c + 1) * x ^ 4) / 12 := by
  have h1 : ∀ y : ℝ, ∫ z in (-1 : ℝ)..c, y ^ 2 * ((3 - 2 * y) - (2 * y - 1) * z)
      = (c + 1) * ((c + 5) / 2) * y ^ 2 - (c + 1) * (c + 1) * y ^ 3 := by
    intro y
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      smul_eq_mul]
    ring
  simp only [h1]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  push_cast
  ring

/-- **The distribution of the electrons of polarized muons** in energy and angle: the rate into
electrons of energy at most `x M/2` whose direction has at most the cosine `c` with the spin. -/
theorem isDecayRate_polarizedMuon_iff (h : IsGammaFamily γ) (hcard : Fintype.card m = 4)
    (G : ℝ) {x c Γ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) (hM : 0 < M)
    (hn : ‖n‖ = 1) (hu : slash γ (fourMomentum M 0) *ᵥ u = (M : ℂ) • u)
    (hu2 : star u ⬝ᵥ u = ((2 * M : ℝ) : ℂ))
    (hspin : (gamma5 γ * slash γ (spinVector n)) *ᵥ u = u)
    {uν ue v : Momentum → Fin 2 → m → ℂ}
    (hν : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (uν k))
    (he : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (ue q))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k)) :
    IsDecayRate₃ M 0 0 0 (polarizedMuonSquareOn (Iic (x * M / 2)) c γ G u uν ue v n) Γ
      ↔ Γ = G ^ 2 * M ^ 5 / (192 * π ^ 3)
        * ∫ y in (0 : ℝ)..x, ∫ z in (-1 : ℝ)..c, y ^ 2 * ((3 - 2 * y) - (2 * y - 1) * z) := by
  have hxM : 0 ≤ x * M / 2 := by positivity
  rw [isDecayRate_polarizedMuonOn_iff h hcard G hc1 hc2 hM hn hu hu2 hspin hν he hv
    (S := Iic (x * M / 2)) measurableSet_Iic (s := fun T => min (T / 2) (x * M / 2))
    (by fun_prop) (fun T hT => le_min (by positivity) hxM) (fun T _ => min_le_left _ _)
    (fun T _ => by
      ext a
      simp only [mem_inter_iff, mem_Icc, mem_Iic, le_min_iff, and_assoc]), integral_michel]
  have hs : min (M / 2) (x * M / 2) = x * M / 2 :=
    min_eq_right (by nlinarith)
  have hval : G ^ 2 / (16 * π ^ 3) * (c + 1)
        * ((c + 1) * (2 * M ^ 2 * (x * M / 2) ^ 3 / 9 - M * (x * M / 2) ^ 4 / 3)
          + (3 - c) * (M ^ 2 * (x * M / 2) ^ 3 / 9))
      = G ^ 2 * M ^ 5 / (192 * π ^ 3)
        * ((c + 1) * (2 * (c + 5) * x ^ 3 - 3 * (c + 1) * x ^ 4) / 12) := by
    have := pi_ne_zero
    field_simp
    ring
  rw [hs, hval]

/-- **The angular distribution is `1 - ⅓ cos θ`**: the rate into electrons of any energy whose
direction has at most the cosine `c` with the spin. -/
theorem isDecayRate_polarizedMuon_cos_iff (h : IsGammaFamily γ) (hcard : Fintype.card m = 4)
    (G : ℝ) {c Γ : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) (hM : 0 < M) (hn : ‖n‖ = 1)
    (hu : slash γ (fourMomentum M 0) *ᵥ u = (M : ℂ) • u)
    (hu2 : star u ⬝ᵥ u = ((2 * M : ℝ) : ℂ))
    (hspin : (gamma5 γ * slash γ (spinVector n)) *ᵥ u = u)
    {uν ue v : Momentum → Fin 2 → m → ℂ}
    (hν : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (uν k))
    (he : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (ue q))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k)) :
    IsDecayRate₃ M 0 0 0 (polarizedMuonSquareOn (Iic (M / 2)) c γ G u uν ue v n) Γ
      ↔ Γ = G ^ 2 * M ^ 5 / (384 * π ^ 3) * ∫ z in (-1 : ℝ)..c, (1 - z / 3) := by
  have h1 := isDecayRate_polarizedMuon_iff (Γ := Γ) h hcard G zero_le_one le_rfl hc1 hc2 hM hn
    hu hu2 hspin hν he hv
  rw [one_mul, integral_michel] at h1
  have h2 : ∫ z in (-1 : ℝ)..c, (1 - z / 3) = (c + 1) * (7 - c) / 6 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_div, integral_id, smul_eq_mul]
    ring
  have h3 : G ^ 2 * M ^ 5 / (192 * π ^ 3)
        * ((c + 1) * (2 * (c + 5) * 1 ^ 3 - 3 * (c + 1) * 1 ^ 4) / 12)
      = G ^ 2 * M ^ 5 / (384 * π ^ 3) * ((c + 1) * (7 - c) / 6) := by ring
  rw [h2, ← h3]
  exact h1

/-- **The electrons prefer the direction against the spin**: `7/12` of the muons emit the electron
into the backward half space, not `1/2`. -/
theorem isDecayRate_polarizedMuon_backward_iff (h : IsGammaFamily γ)
    (hcard : Fintype.card m = 4) (G : ℝ) {Γ : ℝ} (hM : 0 < M) (hn : ‖n‖ = 1)
    (hu : slash γ (fourMomentum M 0) *ᵥ u = (M : ℂ) • u)
    (hu2 : star u ⬝ᵥ u = ((2 * M : ℝ) : ℂ))
    (hspin : (gamma5 γ * slash γ (spinVector n)) *ᵥ u = u)
    {uν ue v : Momentum → Fin 2 → m → ℂ}
    (hν : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (uν k))
    (he : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (ue q))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k)) :
    IsDecayRate₃ M 0 0 0 (polarizedMuonSquareOn (Iic (M / 2)) 0 γ G u uν ue v n) Γ
      ↔ Γ = 7 / 12 * (G ^ 2 * M ^ 5 / (192 * π ^ 3)) := by
  have h2 : ∫ z in (-1 : ℝ)..0, (1 - z / 3) = 7 / 6 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_div, integral_id, smul_eq_mul]
    norm_num
  have h3 : G ^ 2 * M ^ 5 / (384 * π ^ 3) * (7 / 6)
      = 7 / 12 * (G ^ 2 * M ^ 5 / (192 * π ^ 3)) := by ring
  rw [isDecayRate_polarizedMuon_cos_iff h hcard G (by norm_num) zero_le_one hM hn hu hu2 hspin
    hν he hv, h2, h3]

end PhysicsMath.ParticlePhysics.DecaysAndCollisions

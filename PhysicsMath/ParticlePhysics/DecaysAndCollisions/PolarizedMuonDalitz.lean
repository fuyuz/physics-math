module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.DalitzTriangle

/-!
# Dalitz integrals of the polarized muon

The integrals over the energies of the three final particles, all without mass, of the parts of
the squared amplitude with the angular factors `1 + cos θ` and `1 - cos θ`. Calculus only; the
physics is in `PolarizedMuonStates.lean`.

## Main definitions
- `spinWeight`

## Main results
- `dalitz_spinWeight`

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open MeasureTheory Set Real PhysicsMath.Mathematics
open scoped ENNReal

/-- The weight of the energies `(a, b, d)` of `ν̄_e`, electron and `ν_μ` in the part of the rate
with the angular factor `1 ± cos θ`, `σ = ±1`. -/
noncomputable def spinWeight (k σ : ℝ) (S : Set ℝ) (E : ℝ) : ℝ × ℝ × ℝ → ℝ≥0∞ :=
  {e : ℝ × ℝ × ℝ | e.1 + e.2.1 + e.2.2 ≤ E}.indicator
    ((Prod.snd ⁻¹' (Prod.fst ⁻¹' S)).indicator fun e => ENNReal.ofReal
      (k * ((e.2.1 + e.2.2) ^ 2 - e.1 ^ 2)
        * (e.1 + σ * ((e.2.2 ^ 2 - e.1 ^ 2 - e.2.1 ^ 2) / (2 * e.2.1)))))

theorem measurable_spinWeight (k σ : ℝ) {S : Set ℝ} (hS : MeasurableSet S) (E : ℝ) :
    Measurable (spinWeight k σ S E) :=
  Measurable.indicator (Measurable.indicator (Measurable.ennreal_ofReal (by fun_prop))
    (hS.preimage (measurable_fst.comp measurable_snd)))
    (measurableSet_le (by fun_prop) measurable_const)

/-- The integrand of Dalitz's integral is nonnegative. -/
theorem spinIntegrand_nonneg {k σ T s : ℝ} (hk : 0 ≤ k) (hσ : σ = 1 ∨ σ = -1) (hT : 0 ≤ T)
    (hs0 : 0 ≤ s) (hsT : s ≤ T / 2) :
    0 ≤ k * (T ^ 2 * s ^ 3 / 9 + (1 + σ) / 2 * (T ^ 2 * s ^ 3 / 9 - T * s ^ 4 / 3)) := by
  rcases hσ with h | h <;> rw [h]
  · have h2 : k * (T ^ 2 * s ^ 3 / 9 + (1 + 1) / 2 * (T ^ 2 * s ^ 3 / 9 - T * s ^ 4 / 3))
        = k * T * s ^ 3 * (2 * T - 3 * s) / 9 := by ring
    have h3 : 0 ≤ 2 * T - 3 * s := by linarith
    rw [h2]
    positivity
  · have h2 : k * (T ^ 2 * s ^ 3 / 9 + (1 + -1) / 2 * (T ^ 2 * s ^ 3 / 9 - T * s ^ 4 / 3))
        = k * (T ^ 2 * s ^ 3) / 9 := by ring
    rw [h2]
    positivity

/-- Dalitz's integral of the two weights, for electron energies `b` in `[0, s T]`. -/
theorem dalitz_spinWeight {k σ : ℝ} (hk : 0 ≤ k) (hσ : σ = 1 ∨ σ = -1) {S : Set ℝ}
    (hS : MeasurableSet S) {s : ℝ → ℝ} (hs : Continuous s) (hs0 : ∀ T, 0 ≤ T → 0 ≤ s T)
    (hsT : ∀ T, 0 ≤ T → s T ≤ T / 2)
    (hSs : ∀ T, 0 ≤ T → Icc 0 (T / 2) ∩ S = Icc 0 (s T)) {E : ℝ} (hE : 0 ≤ E) :
    ∫⁻ e in energyTriangle 0 0 0, spinWeight k σ S E e
      = ENNReal.ofReal (∫ T in (0 : ℝ)..E, k * (T ^ 2 * s T ^ 3 / 9
          + (1 + σ) / 2 * (T ^ 2 * s T ^ 3 / 9 - T * s T ^ 4 / 3))) := by
  set g : ℝ → ℝ := fun T => k * (T ^ 2 * s T ^ 3 / 9
    + (1 + σ) / 2 * (T ^ 2 * s T ^ 3 / 9 - T * s T ^ 4 / 3)) with hg
  have hg0 : ∀ T, 0 ≤ T → 0 ≤ g T := fun T hT =>
    spinIntegrand_nonneg hk hσ hT (hs0 T hT) (hsT T hT)
  have hgc : Continuous g := by
    rw [hg]
    fun_prop
  set F : ℝ × ℝ × ℝ → ℝ≥0∞ := (Prod.snd ⁻¹' (Prod.fst ⁻¹' S)).indicator fun e =>
    ENNReal.ofReal (k * ((e.2.1 + e.2.2) ^ 2 - e.1 ^ 2)
      * (e.1 + σ * ((e.2.2 ^ 2 - e.1 ^ 2 - e.2.1 ^ 2) / (2 * e.2.1)))) with hF
  have hFm : Measurable F :=
    Measurable.indicator (Measurable.ennreal_ofReal (by fun_prop))
      (hS.preimage (measurable_fst.comp measurable_snd))
  have hTm : MeasurableSet {e : ℝ × ℝ × ℝ | e.1 + e.2.1 + e.2.2 ≤ E} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [← setLIntegral_ofReal_Icc hgc hE fun T hT => hg0 T hT.1]
  unfold spinWeight
  rw [← hF, setLIntegral_indicator hTm, inter_comm, setLIntegral_energyTriangle_zero hFm]
  refine setLIntegral_congr_fun measurableSet_Icc fun T hT => ?_
  have hT0 : 0 ≤ T := hT.1
  set G : ℝ → ℝ := fun a => k * T * (a ^ 2 * (T - 2 * a)
    * ((σ + 1) / 2 * (2 * a / 3 - 0) ) ) with hG
  -- the integral over the energy of `ν̄_e` at fixed energy `a` of the electron
  have inner : ∀ a ∈ Ioc 0 (T / 2), a ∈ S →
      ∫⁻ b in Icc (T / 2 - a) (T / 2), F (b, a, T - a - b)
        = ENNReal.ofReal (k * T * a ^ 2 * (T / 3 + (1 + σ) / 2 * (T / 3 - 4 * a / 3))) := by
    intro a ha haS
    have ha0 : 0 < a := ha.1
    set f : ℝ → ℝ := fun b => k * (T * (T - 2 * b))
      * (b + σ * ((T ^ 2 - 2 * T * b - 2 * T * a + 2 * a * b) / (2 * a))) with hf
    have hfc : Continuous f := by
      rw [hf]
      fun_prop
    have hf0 : ∀ b ∈ Icc (T / 2 - a) (T / 2), 0 ≤ f b := by
      intro b hb
      have h1 : 0 ≤ T - 2 * b := by linarith [hb.2]
      have h2 : 0 ≤ b + σ * ((T ^ 2 - 2 * T * b - 2 * T * a + 2 * a * b) / (2 * a)) := by
        rcases hσ with h | h <;> rw [h]
        · have e : b + 1 * ((T ^ 2 - 2 * T * b - 2 * T * a + 2 * a * b) / (2 * a))
              = (T - 2 * b) * (T - 2 * a) / (2 * a) := by
            field_simp
            ring
          rw [e]
          exact div_nonneg (mul_nonneg h1 (by linarith [ha.2])) (by positivity)
        · have e : b + -1 * ((T ^ 2 - 2 * T * b - 2 * T * a + 2 * a * b) / (2 * a))
              = T * (2 * a + 2 * b - T) / (2 * a) := by
            field_simp
            ring
          rw [e]
          exact div_nonneg (mul_nonneg hT0 (by linarith [hb.1])) (by positivity)
      exact mul_nonneg (mul_nonneg hk (mul_nonneg hT0 h1)) h2
    have hFf : ∀ b, F (b, a, T - a - b) = ENNReal.ofReal (f b) := by
      intro b
      have h1 : F (b, a, T - a - b) = ENNReal.ofReal (k * ((a + (T - a - b)) ^ 2 - b ^ 2)
          * (b + σ * (((T - a - b) ^ 2 - b ^ 2 - a ^ 2) / (2 * a)))) :=
        indicator_of_mem (show (b, a, T - a - b) ∈ Prod.snd ⁻¹' (Prod.fst ⁻¹' S) from haS) _
      rw [h1, hf]
      congr 1
      ring
    simp only [hFf]
    rw [setLIntegral_ofReal_Icc hfc (by linarith) hf0]
    congr 1
    set P : ℝ → ℝ := fun b => k * T * (T * (σ * (T ^ 2 - 2 * T * a) / (2 * a)) * b
      + (T * (1 + σ * (2 * a - 2 * T) / (2 * a)) - 2 * (σ * (T ^ 2 - 2 * T * a) / (2 * a)))
        * b ^ 2 / 2 * 1
      - 2 * (1 + σ * (2 * a - 2 * T) / (2 * a)) * b ^ 3 / 3
      + 0 * T) with hP
    set α : ℝ := σ * (T ^ 2 - 2 * T * a) / (2 * a) with hα
    set β : ℝ := 1 + σ * (2 * a - 2 * T) / (2 * a) with hβ
    have hfP : ∀ b, f b = k * T * (T * α + (T * β - 2 * α) * b - 2 * β * b ^ 2) := by
      intro b
      simp only [hf, hα, hβ]
      field_simp
      ring
    have hd : ∀ b ∈ uIcc (T / 2 - a) (T / 2), HasDerivAt
        (fun b => k * T * (T * α * b + (T * β - 2 * α) * b ^ 2 / 2 - 2 * β * b ^ 3 / 3))
        (f b) b := by
      intro b _
      have h1 := (((hasDerivAt_id' b).const_mul (T * α)).fun_add
        (((hasDerivAt_pow 2 b).const_mul (T * β - 2 * α)).div_const 2)).fun_sub
        (((hasDerivAt_pow 3 b).const_mul (2 * β)).div_const 3)
      refine (h1.const_mul (k * T)).congr_deriv ?_
      rw [hfP]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hfc.intervalIntegrable _ _), hα, hβ]
    field_simp
    ring
  -- the integral over the energy of the electron
  have houter : ∫⁻ a in Icc 0 (T / 2), ∫⁻ b in Icc (T / 2 - a) (T / 2), F (b, a, T - a - b)
      = ∫⁻ a in Icc 0 (s T),
        ENNReal.ofReal (k * T * a ^ 2 * (T / 3 + (1 + σ) / 2 * (T / 3 - 4 * a / 3))) := by
    rw [← hSs T hT0, inter_comm, ← setLIntegral_indicator hS,
      ← restrict_Ioc_eq_restrict_Icc]
    refine setLIntegral_congr_fun measurableSet_Ioc fun a ha => ?_
    by_cases haS : a ∈ S
    · rw [indicator_of_mem haS, inner a ha haS]
    · rw [indicator_of_notMem haS]
      refine (lintegral_congr fun b => ?_).trans lintegral_zero
      exact indicator_of_notMem (show (b, a, T - a - b) ∉ Prod.snd ⁻¹' (Prod.fst ⁻¹' S)
        from haS) _
  have hh : Continuous fun a : ℝ =>
      k * T * a ^ 2 * (T / 3 + (1 + σ) / 2 * (T / 3 - 4 * a / 3)) := by
    fun_prop
  rw [houter, setLIntegral_ofReal_Icc hh (hs0 T hT0)]
  swap
  · intro a ha
    have h1 := hsT T hT0
    have h2 : 0 ≤ T / 3 + (1 + σ) / 2 * (T / 3 - 4 * a / 3) := by
      rcases hσ with h | h <;> rw [h]
      · linarith [ha.2]
      · linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg hk hT0) (sq_nonneg _)) h2
  congr 1
  have hd : ∀ a ∈ uIcc 0 (s T), HasDerivAt
      (fun a => k * T * (T / 3 * a ^ 3 / 3
        + (1 + σ) / 2 * (T / 3 * a ^ 3 / 3 - a ^ 4 / 3)))
      (k * T * a ^ 2 * (T / 3 + (1 + σ) / 2 * (T / 3 - 4 * a / 3))) a := by
    intro a _
    have h1 := ((hasDerivAt_pow 3 a).const_mul (T / 3)).div_const 3
    have h2 := (h1.fun_add ((h1.fun_sub ((hasDerivAt_pow 4 a).div_const 3)).const_mul
      ((1 + σ) / 2))).const_mul (k * T)
    refine h2.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hh.intervalIntegrable _ _), hg]
  ring

end PhysicsMath.ParticlePhysics.DecaysAndCollisions

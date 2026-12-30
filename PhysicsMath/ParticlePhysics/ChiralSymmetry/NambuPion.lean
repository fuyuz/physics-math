module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhysicsMath.ParticlePhysics.ChiralSymmetry.NambuJonaLasinio

/-!
# The pion of the model of Nambu and Jona-Lasinio

A bound state of energy `ω < 2M` at rest in the pseudoscalar channel solves `1 = 2G Π_P(ω)` with
`Π_P(ω) = ν ∫ d³p/(2π)³ 4E/(4E² - ω²)`, `E = √(p² + M²)`; in the scalar channel
`1 = 2G Π_S(ω)` with `Π_S(ω) = ν ∫ d³p/(2π)³ 4p²/(E (4E² - ω²))`. At `ω = 0` the first equation
is the gap equation: a massless pion, and no other solution. The scalar has exactly `ω = 2M`.

## Physical assumptions
As in `NambuJonaLasinio.lean` (**mean field**, **cutoff**). The equations `1 = 2G Π(ω)` for the
bound states, the sum of the chains of loops (random-phase approximation), are inputs.

## Main definitions
- `pseudoscalarLoop ν Λ M ω`, `scalarLoop ν Λ M ω`
- `boundStateIntegral Λ M w`: `∫₀^Λ p²/(E (4E² - w)) dp`

## Main results
- `pion_zero_iff`: at `ω = 0` the pion equation is the gap equation
- `pion_iff_eq_zero`: **the pion is massless**
- `scalar_iff_eq_two_mul`: the scalar has the mass `2M`

## References
- Y. Nambu, G. Jona-Lasinio, *Dynamical Model of Elementary Particles Based on an Analogy with
  Superconductivity. I*, Phys. Rev. 122, 345 (1961)
- J. Goldstone, *Field theories with « superconductor » solutions*, Nuovo Cimento 19, 154 (1961)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ChiralSymmetry

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology Real

variable {nu G L M w ω m0 : ℝ}

/-- `Π_P(ω) = ν ∫ d³p/(2π)³ 4E/(4E² - ω²)`, the loop of the pseudoscalar channel. -/
noncomputable def pseudoscalarLoop (nu L M ω : ℝ) : ℝ :=
  nu * momentumIntegral L fun p => 4 * √(p ^ 2 + M ^ 2) / (4 * (p ^ 2 + M ^ 2) - ω ^ 2)

/-- `Π_S(ω) = ν ∫ d³p/(2π)³ 4p²/(E (4E² - ω²))`, the loop of the scalar channel. -/
noncomputable def scalarLoop (nu L M ω : ℝ) : ℝ :=
  nu * momentumIntegral L fun p =>
    4 * p ^ 2 / (√(p ^ 2 + M ^ 2) * (4 * (p ^ 2 + M ^ 2) - ω ^ 2))

/-- `∫₀^Λ p²/(E (4E² - w)) dp`, used for `w < 4M²`. -/
noncomputable def boundStateIntegral (L M w : ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..L, p ^ 2 / (√(p ^ 2 + M ^ 2) * (4 * (p ^ 2 + M ^ 2) - w))

/-- The denominator `E (4E² - w)` is positive for `w < 4M²`. -/
theorem boundStateDenom_pos (hM : 0 < M) (hw : w < 4 * M ^ 2) (p : ℝ) :
    0 < √(p ^ 2 + M ^ 2) * (4 * (p ^ 2 + M ^ 2) - w) :=
  mul_pos (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg p) (pow_pos hM 2)))
    (by nlinarith [sq_nonneg p])

theorem continuous_boundStateIntegrand (hM : 0 < M) (hw : w < 4 * M ^ 2) :
    Continuous fun p : ℝ => p ^ 2 / (√(p ^ 2 + M ^ 2) * (4 * (p ^ 2 + M ^ 2) - w)) :=
  (continuous_pow 2).div (by fun_prop) fun p => (boundStateDenom_pos hM hw p).ne'

theorem boundStateIntegral_pos (hL : 0 < L) (hM : 0 < M) (hw : w < 4 * M ^ 2) :
    0 < boundStateIntegral L M w :=
  intervalIntegral.integral_pos hL (continuous_boundStateIntegrand hM hw).continuousOn
    (fun p _ => div_nonneg (sq_nonneg p) (boundStateDenom_pos hM hw p).le)
    ⟨L, right_mem_Icc.2 hL.le, div_pos (pow_pos hL 2) (boundStateDenom_pos hM hw L)⟩

theorem boundStateIntegral_mono (hL : 0 ≤ L) (hM : 0 < M) {w' : ℝ} (h : w ≤ w')
    (hw : w' < 4 * M ^ 2) : boundStateIntegral L M w ≤ boundStateIntegral L M w' := by
  refine intervalIntegral.integral_mono_on hL
    ((continuous_boundStateIntegrand hM (h.trans_lt hw)).intervalIntegrable 0 L)
    ((continuous_boundStateIntegrand hM hw).intervalIntegrable 0 L) fun p _ => ?_
  exact div_le_div_of_nonneg_left (sq_nonneg p) (boundStateDenom_pos hM hw p)
    (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _))

/-- `4E/(4E² - w) = 1/E + w/(E (4E² - w))`. -/
theorem pseudoscalarLoop_eq (hL : 0 ≤ L) (hM : 0 < M) (hω : ω ^ 2 < 4 * M ^ 2) :
    pseudoscalarLoop nu L M ω = nu / (2 * π ^ 2)
      * (inverseRootIntegral L (M ^ 2) + ω ^ 2 * boundStateIntegral L M (ω ^ 2)) := by
  have h : ∀ p : ℝ, p ^ 2 * (4 * √(p ^ 2 + M ^ 2) / (4 * (p ^ 2 + M ^ 2) - ω ^ 2))
      = p ^ 2 / √(p ^ 2 + M ^ 2) + ω ^ 2 * (p ^ 2
        / (√(p ^ 2 + M ^ 2) * (4 * (p ^ 2 + M ^ 2) - ω ^ 2))) := by
    intro p
    have h0 : 0 < p ^ 2 + M ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg p) (pow_pos hM 2)
    have h1 : √(p ^ 2 + M ^ 2) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    have h2 : 4 * (p ^ 2 + M ^ 2) - ω ^ 2 ≠ 0 := by nlinarith [sq_nonneg p]
    have h3 : √(p ^ 2 + M ^ 2) ^ 2 = p ^ 2 + M ^ 2 := Real.sq_sqrt h0.le
    field_simp
    rw [h3]
    ring
  rw [pseudoscalarLoop, momentumIntegral_eq hL, intervalIntegral.integral_congr fun p _ => h p,
    intervalIntegral.integral_add (intervalIntegrable_sq_div_sqrt (sq_nonneg M) 0 L)
      (((continuous_boundStateIntegrand hM hω).intervalIntegrable 0 L).const_mul _),
    intervalIntegral.integral_const_mul, inverseRootIntegral, boundStateIntegral]
  ring

/-- `4p²/(E (4E² - w)) = 1/E + (w - 4M²)/(E (4E² - w))`. -/
private theorem scalarLoop_eq (hL : 0 ≤ L) (hM : 0 < M) (hω : ω ^ 2 < 4 * M ^ 2) :
    scalarLoop nu L M ω = nu / (2 * π ^ 2) * (inverseRootIntegral L (M ^ 2)
      + (ω ^ 2 - 4 * M ^ 2) * boundStateIntegral L M (ω ^ 2)) := by
  have h : ∀ p : ℝ, p ^ 2 * (4 * p ^ 2 / (√(p ^ 2 + M ^ 2) * (4 * (p ^ 2 + M ^ 2) - ω ^ 2)))
      = p ^ 2 / √(p ^ 2 + M ^ 2) + (ω ^ 2 - 4 * M ^ 2) * (p ^ 2
        / (√(p ^ 2 + M ^ 2) * (4 * (p ^ 2 + M ^ 2) - ω ^ 2))) := by
    intro p
    have h0 : 0 < p ^ 2 + M ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg p) (pow_pos hM 2)
    have h1 : √(p ^ 2 + M ^ 2) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    have h2 : 4 * (p ^ 2 + M ^ 2) - ω ^ 2 ≠ 0 := by nlinarith [sq_nonneg p]
    field_simp
    ring
  rw [scalarLoop, momentumIntegral_eq hL, intervalIntegral.integral_congr fun p _ => h p,
    intervalIntegral.integral_add (intervalIntegrable_sq_div_sqrt (sq_nonneg M) 0 L)
      (((continuous_boundStateIntegrand hM hω).intervalIntegrable 0 L).const_mul _),
    intervalIntegral.integral_const_mul, inverseRootIntegral, boundStateIntegral]
  ring

/-- At the energy `2M` the integrand of the scalar loop is `1/E`. -/
private theorem scalarLoop_two_mul (hL : 0 ≤ L) (hM : 0 < M) :
    scalarLoop nu L M (2 * M) = nu / (2 * π ^ 2) * inverseRootIntegral L (M ^ 2) := by
  have h : ∀ p : ℝ, p ^ 2 * (4 * p ^ 2
        / (√(p ^ 2 + M ^ 2) * (4 * (p ^ 2 + M ^ 2) - (2 * M) ^ 2)))
      = p ^ 2 / √(p ^ 2 + M ^ 2) := by
    intro p
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    have h1 : √(p ^ 2 + M ^ 2) ≠ 0 :=
      (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg p) (pow_pos hM 2))).ne'
    have h2 : 4 * (p ^ 2 + M ^ 2) - (2 * M) ^ 2 = 4 * p ^ 2 := by ring
    rw [h2]
    field_simp
  rw [scalarLoop, momentumIntegral_eq hL, intervalIntegral.integral_congr fun p _ => h p,
    inverseRootIntegral]
  ring

/-- **At `ω = 0` the equation of the pion is the gap equation.** -/
theorem pion_zero_iff (hL : 0 ≤ L) (hG : G ≠ 0) (hM : 0 < M) :
    2 * G * pseudoscalarLoop nu L M 0 = 1 ↔ SolvesGap nu G L M := by
  rw [pseudoscalarLoop_eq hL hM (by rw [zero_pow two_ne_zero]; positivity), zero_pow two_ne_zero,
    zero_mul, add_zero, SolvesGap, div_eq_iff (mul_ne_zero two_ne_zero hG)]
  constructor <;> intro h <;> linear_combination -h

/-- **The pion is massless**: for a solution `M > 0` of the gap equation, the only bound state of
energy `ω < 2M` in the pseudoscalar channel is at `ω = 0`. -/
theorem pion_iff_eq_zero (hnu : nu ≠ 0) (hL : 0 < L) (hM : 0 < M)
    (hgap : SolvesGap nu G L M) (hω : ω ^ 2 < 4 * M ^ 2) :
    2 * G * pseudoscalarLoop nu L M ω = 1 ↔ ω = 0 := by
  have hGn := mul_pos_of_solvesGap hnu hL hgap
  have hG : G ≠ 0 := left_ne_zero_of_mul hGn.ne'
  have h1 : 2 * G * (nu / (2 * π ^ 2) * inverseRootIntegral L (M ^ 2)) = 1 := by
    rw [← show 1 / (2 * G) = _ from hgap]
    field_simp
  have h : 2 * G * pseudoscalarLoop nu L M ω
      = 1 + 2 * G * (nu / (2 * π ^ 2)) * boundStateIntegral L M (ω ^ 2) * ω ^ 2 := by
    rw [pseudoscalarLoop_eq hL.le hM hω]
    linear_combination h1
  have hK := boundStateIntegral_pos hL hM hω
  rw [h, add_eq_left, mul_eq_zero, pow_eq_zero_iff two_ne_zero, or_iff_right]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hG)
    (div_ne_zero hnu (by positivity))) hK.ne'

/-- **The scalar has the mass `2M`**: for a solution `M > 0` of the gap equation, the only
solution in `0 ≤ ω ≤ 2M` of the scalar channel is `ω = 2M`. -/
theorem scalar_iff_eq_two_mul (hnu : nu ≠ 0) (hL : 0 < L) (hM : 0 < M)
    (hgap : SolvesGap nu G L M) (hω0 : 0 ≤ ω) (hω : ω ≤ 2 * M) :
    2 * G * scalarLoop nu L M ω = 1 ↔ ω = 2 * M := by
  have hGn := mul_pos_of_solvesGap hnu hL hgap
  have hG : G ≠ 0 := left_ne_zero_of_mul hGn.ne'
  have h1 : 2 * G * (nu / (2 * π ^ 2) * inverseRootIntegral L (M ^ 2)) = 1 := by
    rw [← show 1 / (2 * G) = _ from hgap]
    field_simp
  refine ⟨fun h => ?_, fun h => by rw [h, scalarLoop_two_mul hL.le hM, h1]⟩
  by_contra hne
  have hlt : ω ^ 2 < 4 * M ^ 2 := by
    have := pow_lt_pow_left₀ (hω.lt_of_ne hne) hω0 two_ne_zero
    linear_combination this
  have h2 : 2 * G * scalarLoop nu L M ω = 1 + 2 * G * (nu / (2 * π ^ 2))
      * boundStateIntegral L M (ω ^ 2) * (ω ^ 2 - 4 * M ^ 2) := by
    rw [scalarLoop_eq hL.le hM hlt]
    linear_combination h1
  have hK := boundStateIntegral_pos hL hM hlt
  have hpos : 0 < 2 * G * (nu / (2 * π ^ 2)) * boundStateIntegral L M (ω ^ 2) := by
    have e : 2 * G * (nu / (2 * π ^ 2)) = G * nu / π ^ 2 := by
      field_simp
    rw [e]
    exact mul_pos (div_pos hGn (by positivity)) hK
  have := mul_neg_of_pos_of_neg hpos (sub_neg.2 hlt)
  linarith

end PhysicsMath.ParticlePhysics.ChiralSymmetry

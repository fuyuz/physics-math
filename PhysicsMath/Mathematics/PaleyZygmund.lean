module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The inequality of Paley and Zygmund

A square integrable random variable with a nonnegative mean is at least half its mean with a
probability of at least `(E Z)² / (4 E Z²)`. It is pure probability theory; no physical assumption
is used.

## Main results
- `sq_integral_le_measureReal_half_integral_le`: `(E Z)² ≤ 4 E Z² · P (E Z / 2 ≤ Z)`
-/

@[expose] public section

open MeasureTheory

namespace PhysicsMath.Mathematics

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ}

/-- **Paley and Zygmund**: `(E Z)² ≤ 4 E Z² · P (E Z / 2 ≤ Z)` if `0 ≤ E Z`. -/
theorem sq_integral_le_measureReal_half_integral_le (hZm : Measurable Z) (hZ : MemLp Z 2 μ)
    (hm : 0 ≤ ∫ ω, Z ω ∂μ) :
    (∫ ω, Z ω ∂μ) ^ 2
      ≤ 4 * (∫ ω, Z ω ^ 2 ∂μ) * μ.real {ω | (∫ ω, Z ω ∂μ) / 2 ≤ Z ω} := by
  set m := ∫ ω, Z ω ∂μ with hmdef
  set V := ∫ ω, Z ω ^ 2 ∂μ with hVdef
  set A : Set Ω := {ω | m / 2 ≤ Z ω}
  have hAm : MeasurableSet A := measurableSet_le measurable_const hZm
  have hZi : Integrable Z μ := hZ.integrable one_le_two
  have hZ2 : Integrable (fun ω => Z ω ^ 2) μ := hZ.integrable_sq
  have hV0 : 0 ≤ V := integral_nonneg fun ω => sq_nonneg _
  rcases hm.eq_or_lt with h0 | hm0
  · rw [← h0, zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg zero_le_four hV0) measureReal_nonneg
  have hmV : m ^ 2 ≤ V := by
    have h : ∫ ω, (2 * m * Z ω - m ^ 2) ∂μ ≤ V :=
      integral_mono ((hZi.const_mul _).sub (integrable_const _)) hZ2 fun ω => by
        nlinarith [sq_nonneg (Z ω - m)]
    rw [integral_sub (hZi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul, ← hmdef] at h
    linarith
  have hVpos : 0 < V := lt_of_lt_of_le (pow_pos hm0 2) hmV
  -- `Z ≤ m / 2 + (t Z² + 1_A / t) / 2` for every `t > 0`; take `t = m / (2 V)`
  set t := m / (2 * V) with ht
  have ht0 : 0 < t := div_pos hm0 (by positivity)
  have hpt : ∀ ω, Z ω ≤ m / 2 + (t * Z ω ^ 2 + A.indicator (fun _ => t⁻¹) ω) / 2 := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      have h1 : 0 ≤ t⁻¹ * (t * Z ω - 1) ^ 2 := mul_nonneg (inv_nonneg.2 ht0.le) (sq_nonneg _)
      have e : t⁻¹ * (t * Z ω - 1) ^ 2 = t * Z ω ^ 2 - 2 * Z ω + t⁻¹ := by
        have := ht0.ne'
        field_simp
        ring
      linarith
    · rw [Set.indicator_of_notMem hω, add_zero]
      have h1 : Z ω < m / 2 := not_le.1 hω
      have h2 : 0 ≤ t * Z ω ^ 2 := mul_nonneg ht0.le (sq_nonneg _)
      linarith
  have hind : Integrable (A.indicator fun _ => t⁻¹) μ := (integrable_const _).indicator hAm
  have h2 : Integrable (fun ω => (t * Z ω ^ 2 + A.indicator (fun _ => t⁻¹) ω) / 2) μ :=
    ((hZ2.const_mul t).add hind).div_const 2
  have h3 : Integrable (fun ω => m / 2 + (t * Z ω ^ 2 + A.indicator (fun _ => t⁻¹) ω) / 2) μ :=
    (integrable_const _).add h2
  have h := integral_mono hZi h3 hpt
  rw [integral_add (integrable_const _) h2, integral_const, probReal_univ, one_smul,
    integral_div, integral_add (hZ2.const_mul t) hind, integral_const_mul,
    integral_indicator_const _ hAm, smul_eq_mul, ← hmdef, ← hVdef] at h
  have htV : t * V = m / 2 := by
    rw [ht]
    field_simp
  have h4 : m / 2 ≤ μ.real A * t⁻¹ := by linarith
  rw [← div_eq_mul_inv, le_div_iff₀ ht0] at h4
  have e : m / 2 * t = m ^ 2 / (4 * V) := by
    rw [ht]
    ring
  rw [e, div_le_iff₀ (by positivity)] at h4
  linarith

end PhysicsMath.Mathematics

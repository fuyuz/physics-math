module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Topology.Algebra.Polynomial
public import PhysicsMath.Mathematics.Tanhc

/-!
# The derivatives of powers of `1 / cosh`

Every derivative of `1 / cosh^m` is a polynomial in `tanh` times `1 / cosh^m`, so that it decays as
fast as the function itself. Pure analysis; no physical assumption is used.

## Main results
- `iteratedDeriv_inv_cosh_pow`
- `exists_abs_iteratedDeriv_inv_cosh_pow_le`: `|∂ⁿ (cosh x)^(-m)| ≤ C (cosh x)^(-m)`
- `inv_cosh_sub_le`: a shift changes `1 / cosh` by at most a bounded factor
- `tendsto_inv_cosh_cocompact`: `1 / cosh x` vanishes far away
-/

@[expose] public section

open Real Polynomial Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The polynomial `Pₙ` with `∂ⁿ (cosh x)^(-m) = Pₙ (tanh x) (cosh x)^(-m)`. -/
noncomputable def sechPoly (m : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => derivative (sechPoly m n) * (1 - X ^ 2) - (m : ℝ[X]) * X * sechPoly m n

theorem hasDerivAt_eval_tanh_mul_inv_cosh_pow (P : ℝ[X]) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun x => P.eval (tanh x) * (cosh x ^ m)⁻¹)
      ((derivative P * (1 - X ^ 2) - (m : ℝ[X]) * X * P).eval (tanh x) * (cosh x ^ m)⁻¹) x := by
  have c := (cosh_pos x).ne'
  have h1 := (P.hasDerivAt (tanh x)).comp x (hasDerivAt_tanh_one_sub_sq x)
  have h2 := ((hasDerivAt_cosh x).pow m).inv (pow_ne_zero m c)
  refine (h1.mul h2).congr_deriv ?_
  simp only [eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_natCast, Function.comp_apply,
    tanh_eq_sinh_div_cosh, Pi.pow_apply, Pi.inv_apply]
  rcases m with _ | m
  · simp
  · rw [add_tsub_cancel_right]
    field_simp
    ring

theorem iteratedDeriv_inv_cosh_pow (m n : ℕ) :
    iteratedDeriv n (fun x => (cosh x ^ m)⁻¹)
      = fun x => (sechPoly m n).eval (tanh x) * (cosh x ^ m)⁻¹ := by
  induction n with
  | zero => simp [sechPoly]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (hasDerivAt_eval_tanh_mul_inv_cosh_pow _ m x).deriv

theorem exists_abs_eval_tanh_le (P : ℝ[X]) : ∃ C, 0 ≤ C ∧ ∀ x, |P.eval (tanh x)| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    P.continuous.continuousOn
  have h : ∀ x, tanh x ∈ Set.Icc (-1 : ℝ) 1 := fun x =>
    ⟨(neg_one_lt_tanh x).le, (tanh_lt_one x).le⟩
  simp only [Real.norm_eq_abs] at hC
  exact ⟨C, (abs_nonneg _).trans (hC _ (h 0)), fun x => hC _ (h x)⟩

/-- Every derivative of `(cosh x)^(-m)` is bounded by a multiple of it. -/
theorem exists_abs_iteratedDeriv_inv_cosh_pow_le (m n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x, |iteratedDeriv n (fun x => (cosh x ^ m)⁻¹) x| ≤ C * (cosh x ^ m)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_eval_tanh_le (sechPoly m n)
  refine ⟨C, hC0, fun x => ?_⟩
  have h : 0 ≤ (cosh x ^ m)⁻¹ := inv_nonneg.2 (pow_nonneg (cosh_pos x).le _)
  rw [iteratedDeriv_inv_cosh_pow, abs_mul, abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_right (hC x) h

/-- `1 / cosh (x - a) ≤ 2 cosh a / cosh x`. -/
theorem inv_cosh_sub_le (x a : ℝ) : (cosh (x - a))⁻¹ ≤ 2 * cosh a * (cosh x)⁻¹ := by
  have h : cosh x ≤ 2 * cosh a * cosh (x - a) := by
    have e := cosh_add (x - a) a
    rw [sub_add_cancel] at e
    have s : ∀ y : ℝ, |sinh y| ≤ cosh y := fun y => by
      rw [abs_sinh, ← cosh_abs y]
      exact (sinh_lt_cosh _).le
    have h1 : sinh (x - a) * sinh a ≤ cosh (x - a) * cosh a := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (s _) (s _) (abs_nonneg _) (cosh_pos _).le
    linarith
  rw [← div_eq_mul_inv, le_div_iff₀ (cosh_pos x), inv_mul_le_iff₀ (cosh_pos _), mul_comm _ (2 * _)]
  exact h

/-- `1 / cosh x` vanishes far away on both sides. -/
theorem tendsto_inv_cosh_cocompact :
    Tendsto (fun x => (cosh x)⁻¹) (cocompact ℝ) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  exact ⟨tendsto_inv_cosh_atBot, tendsto_inv_cosh_atTop⟩

theorem tendsto_inv_cosh_sq_cocompact {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun x => (cosh (a * x) ^ 2)⁻¹) (cocompact ℝ) (𝓝 0) := by
  have h := (tendsto_inv_cosh_cocompact.comp
    (Homeomorph.mulLeft₀ a ha).isClosedEmbedding.tendsto_cocompact).pow 2
  rw [zero_pow two_ne_zero] at h
  simpa [Function.comp_def, inv_pow] using h

end PhysicsMath.Mathematics

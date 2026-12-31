module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A linear differential inequality with a rate that depends on time

If `y' = -μ(t) y + f(t)` for `t ≥ 0` with `μ ≥ λ > 0` and `|f| ≤ F`, then
`|y t| ≤ |y 0| e^{-λt} + F/λ`. Nothing is assumed about the continuity of `μ` and `f`. Pure
analysis; no physical assumption is used.

## Main results
- `abs_le_of_hasDerivWithinAt_neg_mul_add`
-/

@[expose] public section

open Set Real

namespace PhysicsMath.Mathematics

private theorem le_of_hasDerivWithinAt_neg_mul_add {y μ f : ℝ → ℝ} {lam F : ℝ} (hlam : 0 < lam)
    (hF : 0 ≤ F) (hy : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (-μ t * y t + f t) (Ici 0) t)
    (hμ : ∀ t ∈ Ici (0 : ℝ), lam ≤ μ t) (hf : ∀ t ∈ Ici (0 : ℝ), f t ≤ F) {T : ℝ} (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) : y T ≤ |y 0| * exp (-lam * T) + F / lam * (1 - exp (-lam * T)) + ε := by
  set B : ℝ → ℝ := fun t => |y 0| * exp (-lam * t) + F / lam * (1 - exp (-lam * t)) + ε with hB
  have hBd : ∀ t, HasDerivAt B (F - lam * (B t - ε)) t := fun t => by
    have he : HasDerivAt (fun t => exp (-lam * t)) (exp (-lam * t) * -lam) t := by
      simpa using ((hasDerivAt_id t).const_mul (-lam)).exp
    refine (((he.const_mul |y 0|).add ((he.const_sub 1).const_mul (F / lam))).add_const ε
      ).congr_deriv ?_
    have := hlam.ne'
    simp only [hB]
    field_simp
    ring
  have hBpos : ∀ t, 0 ≤ t → 0 ≤ B t := fun t ht => by
    have h1 : exp (-lam * t) ≤ 1 :=
      exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hlam.le) ht)
    have h2 := sub_nonneg.2 h1
    positivity
  refine image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := T) (f := y)
    (f' := fun t => -μ t * y t + f t) (B := B) (B' := fun t => F - lam * (B t - ε))
    (fun t ht => (hy t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun t ht => (hy t ht.1).mono (Ici_subset_Ici.2 ht.1)) ?_ hBd (fun t ht h => ?_) ⟨hT, le_rfl⟩
  · simp only [hB, mul_zero, exp_zero, mul_one, sub_self, add_zero]
    exact (le_abs_self _).trans (le_add_of_nonneg_right hε.le)
  · have h1 : lam * B t ≤ μ t * B t := mul_le_mul_of_nonneg_right (hμ t ht.1) (hBpos t ht.1)
    have h2 : 0 < lam * ε := mul_pos hlam hε
    have h3 := hf t ht.1
    rw [h]
    linear_combination h1 + h3 + h2

/-- **A linear differential inequality**: if `y' = -μ(t) y + f(t)` with `μ ≥ λ > 0` and `|f| ≤ F`,
then `|y t| ≤ |y 0| e^{-λt} + (F/λ)(1 - e^{-λt})`. -/
theorem abs_le_of_hasDerivWithinAt_neg_mul_add {y μ f : ℝ → ℝ} {lam F : ℝ} (hlam : 0 < lam)
    (hy : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (-μ t * y t + f t) (Ici 0) t)
    (hμ : ∀ t ∈ Ici (0 : ℝ), lam ≤ μ t) (hf : ∀ t ∈ Ici (0 : ℝ), |f t| ≤ F) {T : ℝ} (hT : 0 ≤ T) :
    |y T| ≤ |y 0| * exp (-lam * T) + F / lam * (1 - exp (-lam * T)) := by
  have hF : 0 ≤ F := (abs_nonneg _).trans (hf 0 self_mem_Ici)
  refine abs_le'.2 ⟨le_of_forall_pos_le_add fun ε hε =>
    le_of_hasDerivWithinAt_neg_mul_add hlam hF hy hμ (fun t ht => (abs_le.1 (hf t ht)).2) hT hε,
    le_of_forall_pos_le_add fun ε hε => ?_⟩
  have h := le_of_hasDerivWithinAt_neg_mul_add (y := fun t => -y t) (μ := μ) (f := fun t => -f t)
    hlam hF (fun t ht => (hy t ht).fun_neg.congr_deriv (by ring)) hμ
    (fun t ht => (neg_le_abs _).trans (hf t ht)) hT hε
  rwa [abs_neg] at h

end PhysicsMath.Mathematics

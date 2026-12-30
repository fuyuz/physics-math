module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Bounded solutions of `y'' = λ² y` on a half line

For `Re λ > 0` the only solutions on `[0, ∞)` that stay bounded are the multiples of `e^{−λs}`.
Pure analysis; no physical assumption is used.

## Main results
- `eq_exp_of_bounded`
-/

@[expose] public section

open Set Complex

namespace PhysicsMath.Mathematics

private theorem eqOn_Ici_const {g : ℝ → ℂ} (hg : ContinuousOn g (Ici 0))
    (hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt g 0 s) : ∀ s ∈ Ici (0 : ℝ), g s = g 0 := by
  obtain ⟨d, h⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hd s hs).deriv)
  have hcl : EqOn g (fun _ => d) (Ici 0) := by
    refine EqOn.of_subset_closure h hg continuousOn_const Ioi_subset_Ici_self ?_
    rw [closure_Ioi]
  intro s hs
  rw [hcl hs, hcl self_mem_Ici]

/-- **Bounded solutions of `y'' = λ² y`** on `s ≥ 0` with `Re λ > 0` decay: `y = y(0) e^{−λs}`,
and hence `y'(0) = −λ y(0)`. The equation is only required for `s > 0`. -/
theorem eq_exp_of_bounded {y y' : ℝ → ℂ} {l : ℂ} (hl : 0 < l.re) (hy : ContinuousOn y (Ici 0))
    (hy' : ContinuousOn y' (Ici 0)) (d1 : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt y (y' s) s)
    (d2 : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt y' (l ^ 2 * y s) s)
    (hb : ∃ C, ∀ s ∈ Ici (0 : ℝ), ‖y s‖ ≤ C) :
    (∀ s ∈ Ici (0 : ℝ), y s = y 0 * exp (-(l * s))) ∧ y' 0 = -(l * y 0) := by
  have hl0 : l ≠ 0 := fun h => by simp [h] at hl
  have de : ∀ (m : ℂ) (s : ℝ), HasDerivAt (fun r : ℝ => exp (m * r)) (exp (m * s) * m) s := by
    intro m s
    simpa using (((hasDerivAt_id s).ofReal_comp).const_mul m).cexp
  have ce : ∀ m : ℂ, Continuous fun r : ℝ => exp (m * r) := fun m => by fun_prop
  set g0 : ℂ := y' 0 + l * y 0 with hg0
  have h1 : ∀ s ∈ Ici (0 : ℝ), y' s + l * y s = g0 * exp (l * s) := by
    intro s hs
    have h := eqOn_Ici_const (g := fun r : ℝ => (y' r + l * y r) * exp (-l * r))
      ((hy'.add (continuousOn_const.mul hy)).mul (ce _).continuousOn)
      (fun r hr => by
        refine (((d2 r hr).add ((d1 r hr).const_mul l)).mul (de (-l) r)).congr_deriv ?_
        simp only [Pi.add_apply]
        ring) s hs
    simp only [ofReal_zero, mul_zero, exp_zero, mul_one, ← hg0] at h
    rw [← h, mul_assoc, ← exp_add]
    simp
  have h2 : ∀ s ∈ Ici (0 : ℝ),
      y s = (y 0 - g0 / (2 * l)) * exp (-(l * s)) + g0 / (2 * l) * exp (l * s) := by
    intro s hs
    have h := eqOn_Ici_const (g := fun r : ℝ => y r * exp (l * r) - g0 / (2 * l) * exp (2 * l * r))
      ((hy.mul (ce _).continuousOn).sub (continuousOn_const.mul (ce _).continuousOn))
      (fun r hr => by
        refine (((d1 r hr).mul (de l r)).sub ((de (2 * l) r).const_mul _)).congr_deriv ?_
        have e := h1 r (Ioi_subset_Ici_self hr)
        have e2 : exp (2 * l * r) = exp (l * r) * exp (l * r) := by
          rw [← exp_add]
          ring_nf
        rw [e2]
        field_simp
        linear_combination exp (l * r) * e) s hs
    simp only [ofReal_zero, mul_zero, exp_zero, mul_one] at h
    have e1 : exp (-(l * s)) * exp (l * s) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have e2 : exp (2 * l * s) = exp (l * s) * exp (l * s) := by
      rw [← exp_add]
      ring_nf
    rw [e2] at h
    linear_combination exp (-(l * s)) * h + (g0 / (2 * l) * exp (l * s) - y s) * e1
  have hg : g0 = 0 := by
    by_contra hne
    obtain ⟨C, hC⟩ := hb
    set a := g0 / (2 * l) with ha
    have ha0 : 0 < ‖a‖ := norm_pos_iff.2 (div_ne_zero hne (mul_ne_zero two_ne_zero hl0))
    set M := (C + ‖y 0 - a‖) / ‖a‖ with hM
    set s := max 0 (M / l.re) with hs
    have hs0 : s ∈ Ici (0 : ℝ) := le_max_left _ _
    have hMs : M ≤ l.re * s := by
      rw [mul_comm, ← div_le_iff₀ hl]
      exact le_max_right _ _
    have big : M < Real.exp (l.re * s) :=
      hMs.trans_lt (lt_of_lt_of_le (lt_add_one _) (Real.add_one_le_exp _))
    have small : ‖(y 0 - a) * exp (-(l * s))‖ ≤ ‖y 0 - a‖ := by
      rw [norm_mul, norm_exp]
      refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      simpa using mul_nonneg hl.le (show 0 ≤ s from hs0)
    have key : ‖a‖ * Real.exp (l.re * s) ≤ C + ‖y 0 - a‖ := by
      have e : a * exp (l * s) = y s - (y 0 - a) * exp (-(l * s)) := by
        rw [h2 s hs0]
        ring
      have n : ‖a * exp (l * s)‖ = ‖a‖ * Real.exp (l.re * s) := by
        rw [norm_mul, norm_exp]
        simp
      rw [← n, e]
      exact (norm_sub_le _ _).trans (add_le_add (hC s hs0) small)
    rw [hM, div_lt_iff₀ ha0, mul_comm] at big
    exact absurd key (not_le.2 big)
  refine ⟨fun s hs => ?_, ?_⟩
  · rw [h2 s hs, hg]
    simp
  · rw [hg] at hg0
    linear_combination -hg0

end PhysicsMath.Mathematics

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import PhysicsMath.Mathematics.ConstantOfDerivZero

/-!
# The bounded solutions of `u'' = k² u` with a complex `k` on a half line

For `Re k > 0` the only solutions of `u'' = k² u` on `[0, ∞)` that stay bounded are the multiples
of `e^{-kx}`. Pure mathematics; no physical assumption is used.

## Main results
- `eq_mul_cexp_of_bounded`
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

private theorem eqOn_Ici_of_hasDerivAt_zero {g : ℝ → ℂ} (hg : ContinuousOn g (Ici 0))
    (hd : ∀ x, 0 < x → HasDerivAt g 0 x) : EqOn g (fun _ => g 0) (Ici 0) := by
  have h1 : EqOn g (fun _ => g 1) (Ioi 0) := fun x hx =>
    eq_of_hasDerivAt_zero isOpen_Ioi isPreconnected_Ioi hd hx (mem_Ioi.2 one_pos)
  have h2 : EqOn g (fun _ => g 1) (Ici 0) :=
    h1.of_subset_closure hg continuousOn_const Ioi_subset_Ici_self (closure_Ioi (0 : ℝ)).ge
  exact fun x hx => (h2 hx).trans (h2 self_mem_Ici).symm

private theorem hasDerivAt_cexp_mul (k : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (k * x)) (Complex.exp (k * x) * k) x := by
  refine ((hasDerivAt_id x).ofReal_comp.const_mul k).cexp.congr_deriv ?_
  simp

/-- **A bounded solution of `u'' = k² u` on a half line decays**: `u x = u 0 e^{-kx}` and
`u' x = -k u x`. -/
theorem eq_mul_cexp_of_bounded {k : ℂ} {M : ℝ} {u u' : ℝ → ℂ} (hk : 0 < k.re)
    (hu : ContinuousOn u (Ici 0)) (hu' : ContinuousOn u' (Ici 0))
    (h1 : ∀ x, 0 < x → HasDerivAt u (u' x) x)
    (h2 : ∀ x, 0 < x → HasDerivAt u' (k ^ 2 * u x) x) (hM : ∀ x, 0 ≤ x → ‖u x‖ ≤ M) :
    ∀ x, 0 ≤ x → u x = u 0 * Complex.exp (-(k * x)) ∧ u' x = -(k * u x) := by
  have hk0 : k ≠ 0 := fun h => by simp [h] at hk
  have hc : ∀ a : ℂ, Continuous fun x : ℝ => Complex.exp (a * x) := fun a => by fun_prop
  set w : ℝ → ℂ := fun x => u' x + k * u x with hw
  have hwsol : ∀ x, 0 ≤ x → w x = w 0 * Complex.exp (k * x) := fun x hx => by
    have h := eqOn_Ici_of_hasDerivAt_zero (g := fun x => w x * Complex.exp (-k * x))
      ((hu'.add (continuousOn_const.mul hu)).mul (hc (-k)).continuousOn) (fun s hs => by
        refine (((h2 s hs).add ((h1 s hs).const_mul k)).mul
          (hasDerivAt_cexp_mul (-k) s)).congr_deriv ?_
        simp only [Pi.add_apply]
        ring) (mem_Ici.2 hx)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    rw [← h, mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
  set B : ℂ := w 0 / (2 * k) with hB
  have hBk : w 0 = B * (2 * k) := by
    rw [hB, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hk0)]
  have husol : ∀ x, 0 ≤ x →
      u x = (u 0 - B) * Complex.exp (-k * x) + B * Complex.exp (k * x) := fun x hx => by
    have h := eqOn_Ici_of_hasDerivAt_zero
      (g := fun x => u x * Complex.exp (k * x) - B * Complex.exp (2 * k * x))
      ((hu.mul (hc k).continuousOn).sub (continuousOn_const.mul (hc (2 * k)).continuousOn))
      (fun s hs => by
        refine (((h1 s hs).mul (hasDerivAt_cexp_mul k s)).sub
          ((hasDerivAt_cexp_mul (2 * k) s).const_mul B)).congr_deriv ?_
        have hs' : u' s + k * u s = w 0 * Complex.exp (k * s) := hwsol s hs.le
        have e : Complex.exp (2 * k * s) = Complex.exp (k * s) * Complex.exp (k * s) := by
          rw [← Complex.exp_add]
          ring_nf
        rw [e]
        linear_combination Complex.exp (k * s) * hs'
          + Complex.exp (k * s) * Complex.exp (k * s) * hBk) (mem_Ici.2 hx)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    have e : Complex.exp (k * x) * Complex.exp (-k * x) = 1 := by
      rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
    have e' : Complex.exp (2 * k * x) * Complex.exp (-k * x) = Complex.exp (k * x) := by
      rw [← Complex.exp_add]
      ring_nf
    linear_combination Complex.exp (-k * x) * h - u x * e + B * e'
  have hB0 : B = 0 := by
    by_contra hne
    obtain ⟨x, hx, hxM⟩ : ∃ x, 0 ≤ x ∧ M + ‖u 0 - B‖ < ‖B‖ * Real.exp (k.re * x) := by
      have h := (Real.tendsto_exp_atTop.comp
        (tendsto_id.const_mul_atTop hk)).const_mul_atTop (norm_pos_iff.2 hne)
      obtain ⟨x, h1, h2⟩ := ((h.eventually_gt_atTop (M + ‖u 0 - B‖)).and
        (eventually_ge_atTop 0)).exists
      exact ⟨x, h2, h1⟩
    have h3 : ‖B * Complex.exp (k * x)‖ ≤ ‖u x‖ + ‖(u 0 - B) * Complex.exp (-k * x)‖ := by
      have e : B * Complex.exp (k * x) = u x - (u 0 - B) * Complex.exp (-k * x) := by
        rw [husol x hx]
        ring
      rw [e]
      exact norm_sub_le _ _
    have h4 : ‖(u 0 - B) * Complex.exp (-k * x)‖ ≤ ‖u 0 - B‖ := by
      rw [norm_mul, Complex.norm_exp]
      refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      simp only [neg_mul, Complex.neg_re, Complex.re_mul_ofReal]
      exact neg_nonpos.2 (mul_nonneg hk.le hx)
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal] at h3
    linarith [hM x hx]
  have hw0 : w 0 = 0 := by rw [hBk, hB0, zero_mul]
  intro x hx
  refine ⟨?_, ?_⟩
  · rw [husol x hx, hB0, sub_zero, zero_mul, add_zero, neg_mul]
  · have h := hwsol x hx
    rw [hw0, zero_mul] at h
    exact eq_neg_of_add_eq_zero_left h

end PhysicsMath.Mathematics

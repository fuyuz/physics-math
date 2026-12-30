module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sturm's comparison with the sine

A solution of `w'' + q w = 0` with `q ≥ q₀ > 0` cannot stay positive on a closed interval of length
`π/√q₀`. Pure analysis; no physical assumption is used.

## Main results
- `false_of_pos_of_oscillator_le`
-/

@[expose] public section

open Set
open scoped Real

open Real

namespace PhysicsMath.Mathematics

/-- A positive function cannot oscillate at least as fast as `sin (√q₀ x)` over a half period. -/
theorem false_of_pos_of_oscillator_le {w w' q : ℝ → ℝ} {X q₀ : ℝ} (hq₀ : 0 < q₀)
    (hw : ∀ x ∈ Icc X (X + π / √q₀), HasDerivAt w (w' x) x)
    (hw' : ∀ x ∈ Icc X (X + π / √q₀), HasDerivAt w' (-(q x * w x)) x)
    (hq : ∀ x ∈ Icc X (X + π / √q₀), q₀ ≤ q x)
    (hpos : ∀ x ∈ Icc X (X + π / √q₀), 0 < w x) : False := by
  set k := √q₀ with hk
  have hk0 : 0 < k := sqrt_pos.2 hq₀
  have hk2 : k ^ 2 = q₀ := sq_sqrt hq₀.le
  have hlen : X ≤ X + π / k := le_add_of_nonneg_right (div_nonneg pi_pos.le hk0.le)
  -- the Wronskian with `sin (k (x - X))`
  set W : ℝ → ℝ := fun x => w' x * sin (k * (x - X)) - w x * (cos (k * (x - X)) * k) with hW
  have hWd : ∀ x ∈ Icc X (X + π / k),
      HasDerivAt W (-((q x - q₀) * w x * sin (k * (x - X)))) x := by
    intro x hx
    have harg : HasDerivAt (fun x => k * (x - X)) (k * 1) x :=
      ((hasDerivAt_id x).sub_const X).const_mul k
    refine (((hw' x hx).mul harg.sin).sub ((hw x hx).mul (harg.cos.mul_const k))).congr_deriv ?_
    rw [← hk2]
    ring
  have hanti : AntitoneOn W (Icc X (X + π / k)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x hx => (hWd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hWd x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    have hx' := Ioo_subset_Icc_self hx
    have hsin : 0 ≤ sin (k * (x - X)) := by
      refine sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hk0.le (sub_nonneg.2 hx'.1)) ?_
      rw [mul_comm, ← le_div_iff₀ hk0]
      linarith [hx'.2]
    exact neg_nonpos.2 (mul_nonneg (mul_nonneg (sub_nonneg.2 (hq x hx')) (hpos x hx').le) hsin)
  have h := hanti ⟨le_rfl, hlen⟩ ⟨hlen, le_rfl⟩ hlen
  have hend : k * (X + π / k - X) = π := by
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hk0.ne']
  simp only [hW, hend, sub_self, mul_zero, sin_zero, cos_zero, sin_pi, cos_pi, zero_sub,
    one_mul, neg_one_mul, mul_neg, neg_neg] at h
  have h1 := mul_pos (hpos X ⟨le_rfl, hlen⟩) hk0
  have h2 := mul_pos (hpos (X + π / k) ⟨hlen, le_rfl⟩) hk0
  linarith

end PhysicsMath.Mathematics

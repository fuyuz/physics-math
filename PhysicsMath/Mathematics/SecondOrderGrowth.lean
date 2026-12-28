module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Growth of the solutions of `y'' = q y`

Bounds from above and below on an interval on which the coefficient is bounded. No physical
assumption is used.

## Main results
- `mul_cosh_le_of_sq_le`: for `q ≥ κ²` a positive solution that starts with a slope that is not
  negative grows at least like `cosh`
- `energy_le_of_abs_le_sq`: for `|q| ≤ κ²` the quantity `κ²‖y‖² + ‖y'‖²` grows at most like
  `exp (2κx)`
-/

@[expose] public section

open Set Real
open scoped InnerProductSpace

namespace PhysicsMath.Mathematics

/-- **Growth from below**: if `y'' = q y` with `q ≥ κ²` on `[c, d]`, `y(c) > 0` and `y'(c) ≥ 0`,
then `y(d) ≥ y(c) cosh κ(d-c)` and `y'(d) ≥ 0`. -/
theorem mul_cosh_le_of_sq_le {q y z : ℝ → ℝ} {c d κ : ℝ} (hcd : c ≤ d)
    (hy : ∀ x ∈ Icc c d, HasDerivAt y (z x) x)
    (hz : ∀ x ∈ Icc c d, HasDerivAt z (q x * y x) x)
    (hq : ∀ x ∈ Icc c d, κ ^ 2 ≤ q x) (h0 : 0 < y c) (h1 : 0 ≤ z c) :
    y c * cosh (κ * (d - c)) ≤ y d ∧ 0 ≤ z d := by
  have mono : ∀ f f' : ℝ → ℝ, (∀ x ∈ Icc c d, HasDerivAt f (f' x) x) →
      (∀ x ∈ Icc c d, 0 ≤ f' x) → MonotoneOn f (Icc c d) := fun f f' hf hf' =>
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc c d)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hf' x (interior_subset hx))
  have hqy : ∀ x ∈ Icc c d, 0 ≤ q x := fun x hx => (sq_nonneg κ).trans (hq x hx)
  have hc : c ∈ Icc c d := ⟨le_rfl, hcd⟩
  have hd : d ∈ Icc c d := ⟨hcd, le_rfl⟩
  have hyz : MonotoneOn (fun x => y x * z x) (Icc c d) :=
    mono _ (fun x => z x * z x + y x * (q x * y x)) (fun x hx => (hy x hx).mul (hz x hx))
      fun x hx => by
        have := mul_nonneg (hqy x hx) (mul_self_nonneg (y x))
        nlinarith [mul_self_nonneg (z x)]
  have hsq : MonotoneOn (fun x => y x * y x) (Icc c d) :=
    mono _ (fun x => z x * y x + y x * z x) (fun x hx => (hy x hx).mul (hy x hx)) fun x hx => by
      have : 0 ≤ y x * z x := (mul_nonneg h0.le h1).trans (hyz hc hx hx.1)
      linarith [mul_comm (z x) (y x)]
  have hpos : ∀ x ∈ Icc c d, 0 < y x := by
    intro x hx
    by_contra h
    have hcont : ContinuousOn y (Icc c x) := fun u hu =>
      (hy u ⟨hu.1, hu.2.trans hx.2⟩).continuousAt.continuousWithinAt
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hx.1 hcont ⟨not_lt.1 h, h0.le⟩
    have := hsq hc ⟨hu.1, hu.2.trans hx.2⟩ hu.1
    simp only [hu0, mul_zero] at this
    exact absurd this (not_le.2 (mul_pos h0 h0))
  have hzmono : MonotoneOn z (Icc c d) :=
    mono _ _ hz fun x hx => mul_nonneg (hqy x hx) (hpos x hx).le
  refine ⟨?_, h1.trans (hzmono hc hd hcd)⟩
  set u : ℝ → ℝ := fun x => y x - y c * cosh (κ * (x - c)) with hu
  set v : ℝ → ℝ := fun x => z x - y c * (sinh (κ * (x - c)) * κ) with hv
  have dl : ∀ x, HasDerivAt (fun x => κ * (x - c)) κ x := fun x => by
    simpa using ((hasDerivAt_id x).sub_const c).const_mul κ
  have du : ∀ x ∈ Icc c d, HasDerivAt u (v x) x := fun x hx =>
    (hy x hx).sub ((dl x).cosh.const_mul (y c))
  have dv : ∀ x ∈ Icc c d,
      HasDerivAt v (q x * y x - y c * (cosh (κ * (x - c)) * κ * κ)) x := fun x hx =>
    (hz x hx).sub (((dl x).sinh.mul_const κ).const_mul (y c))
  have de : ∀ (s x : ℝ), HasDerivAt (fun x => exp (s * x)) (exp (s * x) * s) x := fun s x => by
    simpa using ((hasDerivAt_id x).const_mul s).exp
  have hw : MonotoneOn (fun x => exp (-κ * x) * (v x + κ * u x)) (Icc c d) := by
    refine mono _ (fun x => exp (-κ * x) * (-κ) * (v x + κ * u x) + exp (-κ * x)
      * (q x * y x - y c * (cosh (κ * (x - c)) * κ * κ) + κ * v x))
      (fun x hx => (de (-κ) x).mul ((dv x hx).add ((du x hx).const_mul κ))) fun x hx => ?_
    have key : 0 ≤ (q x - κ ^ 2) * y x :=
      mul_nonneg (sub_nonneg.2 (hq x hx)) (hpos x hx).le
    have e : exp (-κ * x) * -κ * (v x + κ * u x) + exp (-κ * x)
        * (q x * y x - y c * (cosh (κ * (x - c)) * κ * κ) + κ * v x)
        = exp (-κ * x) * ((q x - κ ^ 2) * y x) := by
      simp only [hu]
      ring
    rw [e]
    exact mul_nonneg (exp_nonneg _) key
  have hw0 : ∀ x ∈ Icc c d, 0 ≤ v x + κ * u x := by
    intro x hx
    have h := hw hc hx hx.1
    have e : v c + κ * u c = z c := by simp [hu, hv]
    simp only [e] at h
    exact nonneg_of_mul_nonneg_right ((mul_nonneg (exp_nonneg _) h1).trans h) (exp_pos _)
  have hf : MonotoneOn (fun x => exp (κ * x) * u x) (Icc c d) := by
    refine mono _ (fun x => exp (κ * x) * κ * u x + exp (κ * x) * v x)
      (fun x hx => (de κ x).mul (du x hx)) fun x hx => ?_
    have e : exp (κ * x) * κ * u x + exp (κ * x) * v x = exp (κ * x) * (v x + κ * u x) := by
      ring
    rw [e]
    exact mul_nonneg (exp_nonneg _) (hw0 x hx)
  have h := hf hc hd hcd
  have e : u c = 0 := by simp [hu]
  simp only [e, mul_zero] at h
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h (exp_pos _))

/-- **Growth from above**: if `y'' = q y` with `|q| ≤ κ²` on `[c, d]`, then
`κ²‖y‖² + ‖y'‖²` grows at most by the factor `exp 2κ(d-c)`. -/
theorem energy_le_of_abs_le_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q : ℝ → ℝ} {y z : ℝ → E} {c d κ : ℝ} (hcd : c ≤ d) (hκ : 0 ≤ κ)
    (hy : ∀ x ∈ Icc c d, HasDerivAt y (z x) x)
    (hz : ∀ x ∈ Icc c d, HasDerivAt z (q x • y x) x) (hq : ∀ x ∈ Icc c d, |q x| ≤ κ ^ 2) :
    κ ^ 2 * ‖y d‖ ^ 2 + ‖z d‖ ^ 2
      ≤ (κ ^ 2 * ‖y c‖ ^ 2 + ‖z c‖ ^ 2) * exp (2 * κ * (d - c)) := by
  set F : ℝ → ℝ := fun x => κ ^ 2 * ‖y x‖ ^ 2 + ‖z x‖ ^ 2 with hF
  have dF : ∀ x ∈ Icc c d, HasDerivAt F
      (κ ^ 2 * (2 * ⟪y x, z x⟫_ℝ) + 2 * ⟪z x, q x • y x⟫_ℝ) x := fun x hx =>
    ((hy x hx).norm_sq.const_mul (κ ^ 2)).add (hz x hx).norm_sq
  have de : ∀ x : ℝ, HasDerivAt (fun x => exp (-(2 * κ) * x))
      (exp (-(2 * κ) * x) * -(2 * κ)) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul (-(2 * κ))).exp
  have anti : AntitoneOn (fun x => exp (-(2 * κ) * x) * F x) (Icc c d) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c d)
      (fun x hx => ((de x).mul (dF x hx)).continuousAt.continuousWithinAt)
      (fun x hx => ((de x).mul (dF x (interior_subset hx))).hasDerivWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    have key : κ ^ 2 * (2 * ⟪y x, z x⟫_ℝ) + 2 * ⟪z x, q x • y x⟫_ℝ ≤ 2 * κ * F x := by
      have e : κ ^ 2 * (2 * ⟪y x, z x⟫_ℝ) + 2 * ⟪z x, q x • y x⟫_ℝ
          = 2 * ((κ ^ 2 + q x) * ⟪y x, z x⟫_ℝ) := by
        rw [real_inner_smul_right, real_inner_comm (z x)]
        ring
      have h1 : (κ ^ 2 + q x) * ⟪y x, z x⟫_ℝ ≤ 2 * κ ^ 2 * (‖y x‖ * ‖z x‖) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        refine mul_le_mul ?_ (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (sq_nonneg κ), two_mul]
        exact add_le_add le_rfl (hq x hx')
      have h2 : 2 * κ ^ 2 * (‖y x‖ * ‖z x‖) ≤ κ * F x := by
        have := mul_nonneg hκ (sq_nonneg (κ * ‖y x‖ - ‖z x‖))
        simp only [hF]
        nlinarith
      rw [e]
      linarith
    have e : exp (-(2 * κ) * x) * -(2 * κ) * F x + exp (-(2 * κ) * x)
        * (κ ^ 2 * (2 * ⟪y x, z x⟫_ℝ) + 2 * ⟪z x, q x • y x⟫_ℝ)
        = exp (-(2 * κ) * x)
          * (κ ^ 2 * (2 * ⟪y x, z x⟫_ℝ) + 2 * ⟪z x, q x • y x⟫_ℝ - 2 * κ * F x) := by ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_nonneg _) (sub_nonpos.2 key)
  have h := anti ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩ hcd
  have e : ∀ x, F x = exp (2 * κ * x) * (exp (-(2 * κ) * x) * F x) := fun x => by
    rw [← mul_assoc, ← exp_add, neg_mul, add_neg_cancel, exp_zero, one_mul]
  have key : F d ≤ F c * exp (2 * κ * (d - c)) := calc
      F d = exp (2 * κ * d) * (exp (-(2 * κ) * d) * F d) := e d
    _ ≤ exp (2 * κ * d) * (exp (-(2 * κ) * c) * F c) :=
        mul_le_mul_of_nonneg_left h (exp_nonneg _)
    _ = F c * exp (2 * κ * (d - c)) := by
        rw [← mul_assoc, ← exp_add, mul_comm (F c)]
        congr 2
        ring
  simpa only [hF] using key

end PhysicsMath.Mathematics

module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The adiabatic invariant of an oscillator

For `η'' = -Ω(t)² η` the quantity `I = |η'|²/(2Ω) + Ω |η|²/2` changes little if `Ω` varies
slowly: `I + g ⟨η, η'⟩` with `g = Ω'/(2Ω²)` has the derivative `g' ⟨η, η'⟩`. Pure analysis; no
physical assumption is used.

## Main results
- `abs_oscillatorAction_sub_le`
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace PhysicsMath.Mathematics

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The action `|p|²/(2Ω) + Ω |η|²/2` of an oscillator of frequency `Ω`. -/
noncomputable def oscillatorAction (Ω : ℝ) (η p : V) : ℝ :=
  ‖p‖ ^ 2 / (2 * Ω) + Ω * ‖η‖ ^ 2 / 2

theorem abs_inner_le_oscillatorAction {Ω : ℝ} (hΩ : 0 < Ω) (η p : V) :
    |⟪η, p⟫_ℝ| ≤ oscillatorAction Ω η p := by
  refine (abs_real_inner_le_norm η p).trans ?_
  have h : oscillatorAction Ω η p - ‖η‖ * ‖p‖ = (‖p‖ - Ω * ‖η‖) ^ 2 / (2 * Ω) := by
    unfold oscillatorAction
    field_simp
    ring
  have : 0 ≤ (‖p‖ - Ω * ‖η‖) ^ 2 / (2 * Ω) := by positivity
  linarith

/-- **The adiabatic invariant**: if `|g| ≤ γ ≤ 1/2` and `|g'| ≤ κ` on `[0, τ]` for
`g = Ω'/(2Ω²)`, the action of a solution of `η'' = -Ω² η` stays close to its initial value. -/
theorem abs_oscillatorAction_sub_le {η p : ℝ → V} {Ω Ω' g' : ℝ → ℝ} {τ γ κ : ℝ}
    (hη : ∀ t, HasDerivAt η (p t) t) (hp : ∀ t, HasDerivAt p (-(Ω t ^ 2) • η t) t)
    (hΩ : ∀ t ∈ Icc 0 τ, 0 < Ω t) (hΩ' : ∀ t ∈ Icc 0 τ, HasDerivAt Ω (Ω' t) t)
    (hg : ∀ t ∈ Icc 0 τ, HasDerivAt (fun s => Ω' s / (2 * Ω s ^ 2)) (g' t) t)
    (hγ : ∀ t ∈ Icc 0 τ, |Ω' t / (2 * Ω t ^ 2)| ≤ γ) (hγ2 : γ ≤ 1 / 2)
    (hκ : ∀ t ∈ Icc 0 τ, |g' t| ≤ κ) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    |oscillatorAction (Ω t) (η t) (p t) - oscillatorAction (Ω 0) (η 0) (p 0)|
      ≤ (γ * (4 * Real.exp (2 * κ * τ) + 1) + 4 * κ * τ * Real.exp (2 * κ * τ))
        * oscillatorAction (Ω 0) (η 0) (p 0) := by
  have hτ : 0 ≤ τ := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ⟩
  have hγ0 : 0 ≤ γ := (abs_nonneg _).trans (hγ 0 h0)
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hκ 0 h0)
  set I : ℝ → ℝ := fun s => oscillatorAction (Ω s) (η s) (p s) with hI
  set g : ℝ → ℝ := fun s => Ω' s / (2 * Ω s ^ 2) with hgd
  set J : ℝ → ℝ := fun s => I s + g s * ⟪η s, p s⟫_ℝ with hJ
  have hIi : ∀ s ∈ Icc 0 τ, |⟪η s, p s⟫_ℝ| ≤ I s := fun s hs =>
    abs_inner_le_oscillatorAction (hΩ s hs) _ _
  have hI0 : ∀ s ∈ Icc 0 τ, 0 ≤ I s := fun s hs => (abs_nonneg _).trans (hIi s hs)
  have hJI : ∀ s ∈ Icc 0 τ, |J s - I s| ≤ γ * I s := fun s hs => by
    simp only [hJ, add_sub_cancel_left, abs_mul]
    exact mul_le_mul (hγ s hs) (hIi s hs) (abs_nonneg _) hγ0
  have hhalf : ∀ s ∈ Icc 0 τ, I s ≤ 2 * J s := fun s hs => by
    have h1 := (abs_le.1 (hJI s hs)).1
    have h2 := mul_le_mul_of_nonneg_right hγ2 (hI0 s hs)
    linarith
  have hJd : ∀ s ∈ Icc 0 τ, HasDerivAt J (g' s * ⟪η s, p s⟫_ℝ) s := by
    intro s hs
    have hw := (hΩ s hs).ne'
    have h1 := (hp s).norm_sq.div ((hΩ' s hs).const_mul 2) (mul_ne_zero two_ne_zero hw)
    have h2 := ((hΩ' s hs).mul (hη s).norm_sq).div_const 2
    have h3 := (hg s hs).mul ((hη s).inner ℝ (hp s))
    refine ((h1.add h2).add h3).congr_deriv ?_
    rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm (η s) (p s)]
    simp only [hgd]
    field_simp
    ring
  have hJ' : ∀ s ∈ Icc 0 τ, |g' s * ⟪η s, p s⟫_ℝ| ≤ 2 * κ * J s := fun s hs => by
    rw [abs_mul]
    refine (mul_le_mul (hκ s hs) ((hIi s hs).trans (hhalf s hs)) (abs_nonneg _) hκ0).trans_eq ?_
    ring
  -- `J` grows at most exponentially
  have hgrow : ∀ s ∈ Icc 0 τ, J s ≤ J 0 * Real.exp (2 * κ * τ) := by
    intro s hs
    set K : ℝ → ℝ := fun s => J s * Real.exp (-(2 * κ * s)) with hK
    have hKd : ∀ u ∈ Icc 0 τ, HasDerivAt K
        ((g' u * ⟪η u, p u⟫_ℝ - 2 * κ * J u) * Real.exp (-(2 * κ * u))) u := by
      intro u hu
      refine ((hJd u hu).mul (((hasDerivAt_id' u).const_mul (2 * κ)).neg.exp)).congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
    have hanti : AntitoneOn K (Icc 0 τ) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 τ)
        (fun u hu => (hKd u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hKd u (interior_subset hu)).hasDerivWithinAt) fun u hu => ?_
      have := (le_abs_self _).trans (hJ' u (interior_subset hu))
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 this) (Real.exp_pos _).le
    have h1 := hanti h0 hs hs.1
    simp only [hK, mul_zero, neg_zero, Real.exp_zero, mul_one] at h1
    have h2 : J s = J s * Real.exp (-(2 * κ * s)) * Real.exp (2 * κ * s) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hJ0 : 0 ≤ J 0 := by linarith [hhalf 0 h0, hI0 0 h0]
    rw [h2]
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left hs.2 (mul_nonneg zero_le_two hκ0))) hJ0
  set X := Real.exp (2 * κ * τ) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hJ00 : 0 ≤ J 0 := by linarith [hhalf 0 h0, hI0 0 h0]
  have hJ02 : J 0 ≤ 2 * I 0 := by
    have h1 := (abs_le.1 (hJI 0 h0)).2
    have h2 := mul_le_mul_of_nonneg_right hγ2 (hI0 0 h0)
    linarith [hI0 0 h0]
  have hdiff : |J t - J 0| ≤ 4 * κ * τ * X * I 0 := by
    have h1 := (convex_Icc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := J) (f' := fun s => g' s * ⟪η s, p s⟫_ℝ) (C := 2 * κ * (J 0 * X))
      (fun s hs => (hJd s hs).hasDerivWithinAt)
      (fun s hs => (hJ' s hs).trans (mul_le_mul_of_nonneg_left (hgrow s hs)
        (mul_nonneg zero_le_two hκ0))) h0 ht
    rw [Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg ht.1] at h1
    refine h1.trans ?_
    have h2 : 2 * κ * (J 0 * X) * t ≤ 2 * κ * (2 * I 0 * X) * τ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ02 hX0.le)
        (mul_nonneg zero_le_two hκ0)) ht.2 ht.1
        (mul_nonneg (mul_nonneg zero_le_two hκ0)
          (mul_nonneg (mul_nonneg zero_le_two (hI0 0 h0)) hX0.le))
    exact h2.trans_eq (by ring)
  have hIt : I t ≤ 4 * X * I 0 := by
    have h1 := (hhalf t ht).trans (mul_le_mul_of_nonneg_left (hgrow t ht) zero_le_two)
    have h2 := mul_le_mul_of_nonneg_right hJ02 hX0.le
    linarith
  change |I t - I 0| ≤ _
  have h1 := abs_le.1 (hJI t ht)
  have h2 := abs_le.1 (hJI 0 h0)
  have h3 := abs_le.1 hdiff
  have h4 := mul_le_mul_of_nonneg_left hIt hγ0
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end PhysicsMath.Mathematics

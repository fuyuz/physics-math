module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The adiabatic invariant of an oscillator

For `x' = (ω/k) p`, `p' = -ω k x`, with `k` and `ω` that depend on the time, the action
`J = |p|²/(2k) + k |x|²/2` has the derivative `(k'/2) (|x|² - |p|²/k²)`. It changes little if the
parameters vary slowly: `J + g ⟨x, p⟩` with `g = k'/(2kω)` has the derivative `g' ⟨x, p⟩`. For
`k = ω = Ω` this is `η'' = -Ω² η`; for `k = mω` it is `(m x')' = -m ω² x`. Pure analysis; no
physical assumption is used.

## Main results
- `abs_oscillatorAction_sub_le_of_le`: the estimate from bounds on `g`, `g'` and the action
- `abs_oscillatorAction_sub_le`: the case `η'' = -Ω² η`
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

theorem oscillatorAction_nonneg {k : ℝ} (hk : 0 < k) (x p : V) : 0 ≤ oscillatorAction k x p :=
  (abs_nonneg _).trans (abs_inner_le_oscillatorAction hk x p)

/-- A function with `|f'| ≤ c f` grows at most like `e^{ct}`. -/
theorem le_mul_exp_of_abs_deriv_le {f f' : ℝ → ℝ} {T c t : ℝ}
    (hf : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (f' s) (Icc 0 T) s)
    (hb : ∀ s ∈ Icc 0 T, |f' s| ≤ c * f s) (hc : 0 ≤ c) (h0 : 0 ≤ f 0) (ht : t ∈ Icc 0 T) :
    f t ≤ f 0 * Real.exp (c * t) := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := f 0)
    (K := c) (ε := 0) (a := 0) (b := T) (fun s hs => (hf s hs).continuousWithinAt)
    (fun s hs => (hf s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs))
    (Real.norm_of_nonneg h0).le
    (fun s hs => by
      rw [add_zero]
      exact (hb s (Ico_subset_Icc_self hs)).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) hc)) t ht
  rw [gronwallBound_ε0, sub_zero] at h
  exact (le_abs_self _).trans h

/-- The derivative of the action of `x' = (ω/k) p`, `p' = -ω k x`. -/
theorem hasDerivWithinAt_oscillatorAction {x p : ℝ → V} {k ω : ℝ → ℝ} {k' t : ℝ} {s : Set ℝ}
    (hx : HasDerivWithinAt x ((ω t / k t) • p t) s t)
    (hp : HasDerivWithinAt p (-(ω t * k t) • x t) s t) (hk : HasDerivWithinAt k k' s t)
    (k0 : k t ≠ 0) :
    HasDerivWithinAt (fun t => oscillatorAction (k t) (x t) (p t))
      (k' / 2 * (‖x t‖ ^ 2 - ‖p t‖ ^ 2 / k t ^ 2)) s t := by
  have h1 := hp.norm_sq.div (hk.const_mul 2) (mul_ne_zero two_ne_zero k0)
  have h2 := (hk.mul hx.norm_sq).div_const 2
  refine (h1.add h2).congr_deriv ?_
  rw [inner_smul_right, inner_smul_right, real_inner_comm (x t) (p t)]
  field_simp
  ring

omit [InnerProductSpace ℝ V] in
theorem abs_deriv_oscillatorAction_le {k : ℝ} (hk : 0 < k) (k' : ℝ) (x p : V) :
    |k' / 2 * (‖x‖ ^ 2 - ‖p‖ ^ 2 / k ^ 2)| ≤ |k' / k| * oscillatorAction k x p := by
  have e : k' / 2 * (‖x‖ ^ 2 - ‖p‖ ^ 2 / k ^ 2)
      = k' / k * ((k * ‖x‖ ^ 2 - ‖p‖ ^ 2 / k) / 2) := by
    have := hk.ne'
    field_simp
  rw [e, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : 0 ≤ k * ‖x‖ ^ 2 := by positivity
  have h2 : 0 ≤ ‖p‖ ^ 2 / k := by positivity
  have h3 : oscillatorAction k x p = (‖p‖ ^ 2 / k + k * ‖x‖ ^ 2) / 2 := by
    rw [oscillatorAction]
    ring
  rw [h3, abs_le]
  constructor <;> linarith

/-- The corrected action `J + g ⟨x, p⟩`, with `g = k'/(2kω)`, has the derivative `g' ⟨x, p⟩`. -/
theorem hasDerivWithinAt_oscillatorAction_add {x p : ℝ → V} {k k' ω : ℝ → ℝ} {g' t : ℝ}
    {s : Set ℝ} (hx : HasDerivWithinAt x ((ω t / k t) • p t) s t)
    (hp : HasDerivWithinAt p (-(ω t * k t) • x t) s t) (hk : HasDerivWithinAt k (k' t) s t)
    (hg : HasDerivWithinAt (fun t => k' t / (2 * k t * ω t)) g' s t) (k0 : k t ≠ 0)
    (ω0 : ω t ≠ 0) :
    HasDerivWithinAt
      (fun t => oscillatorAction (k t) (x t) (p t) + k' t / (2 * k t * ω t) * ⟪x t, p t⟫_ℝ)
      (g' * ⟪x t, p t⟫_ℝ) s t := by
  refine ((hasDerivWithinAt_oscillatorAction hx hp hk k0).add
    (hg.mul (hx.inner ℝ hp))).congr_deriv ?_
  rw [inner_smul_right, inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    conj_trivial]
  field_simp
  ring

/-- **The adiabatic invariant**: with `g = k'/(2kω)`, `|g| ≤ γ`, `|g'| ≤ κ` and an action below
`B` on `[0, T]`, the action of a solution of `x' = (ω/k) p`, `p' = -ω k x` changes by at most
`γ (J(t) + J(0)) + κ B t`. -/
theorem abs_oscillatorAction_sub_le_of_le {x p : ℝ → V} {k k' ω g' : ℝ → ℝ} {T γ κ B t : ℝ}
    (hx : ∀ s ∈ Icc 0 T, HasDerivWithinAt x ((ω s / k s) • p s) (Icc 0 T) s)
    (hp : ∀ s ∈ Icc 0 T, HasDerivWithinAt p (-(ω s * k s) • x s) (Icc 0 T) s)
    (hk : ∀ s ∈ Icc 0 T, HasDerivWithinAt k (k' s) (Icc 0 T) s)
    (hg : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun s => k' s / (2 * k s * ω s)) (g' s) (Icc 0 T) s)
    (k0 : ∀ s ∈ Icc 0 T, 0 < k s) (ω0 : ∀ s ∈ Icc 0 T, ω s ≠ 0)
    (hγ : ∀ s ∈ Icc 0 T, |k' s / (2 * k s * ω s)| ≤ γ) (hκ : ∀ s ∈ Icc 0 T, |g' s| ≤ κ)
    (hB : ∀ s ∈ Icc 0 T, oscillatorAction (k s) (x s) (p s) ≤ B) (ht : t ∈ Icc 0 T) :
    |oscillatorAction (k t) (x t) (p t) - oscillatorAction (k 0) (x 0) (p 0)|
      ≤ γ * (oscillatorAction (k t) (x t) (p t) + oscillatorAction (k 0) (x 0) (p 0))
        + κ * B * t := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 (ht.1.trans ht.2)
  have corr : ∀ s ∈ Icc 0 T, |k' s / (2 * k s * ω s) * ⟪x s, p s⟫_ℝ|
      ≤ γ * oscillatorAction (k s) (x s) (p s) := fun s hs => by
    rw [abs_mul]
    exact mul_le_mul (hγ s hs) (abs_inner_le_oscillatorAction (k0 s hs) _ _) (abs_nonneg _)
      ((abs_nonneg _).trans (hγ s hs))
  have main := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => hasDerivWithinAt_oscillatorAction_add (hx s hs) (hp s hs) (hk s hs) (hg s hs)
      (k0 s hs).ne' (ω0 s hs)) (C := κ * B)
    (fun s hs => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hκ s hs) ((abs_inner_le_oscillatorAction (k0 s hs) _ _).trans (hB s hs))
        (abs_nonneg _) ((abs_nonneg _).trans (hκ s hs))) h0 ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at main
  have a := abs_le.1 main
  have b := abs_le.1 (corr 0 h0)
  have c := abs_le.1 (corr t ht)
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-- **The adiabatic invariant** for `η'' = -Ω² η`: if `|g| ≤ γ ≤ 1/2` and `|g'| ≤ κ` on `[0, τ]` for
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
  have h0 : (0 : ℝ) ∈ Icc 0 τ := left_mem_Icc.2 hτ
  have hγ0 : 0 ≤ γ := (abs_nonneg _).trans (hγ 0 h0)
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hκ 0 h0)
  have e : ∀ s, Ω' s / (2 * Ω s ^ 2) = Ω' s / (2 * Ω s * Ω s) := fun s => by ring
  have hx : ∀ s ∈ Icc 0 τ, HasDerivWithinAt η ((Ω s / Ω s) • p s) (Icc 0 τ) s := fun s hs => by
    rw [div_self (hΩ s hs).ne', one_smul]
    exact (hη s).hasDerivWithinAt
  have hp' : ∀ s ∈ Icc 0 τ, HasDerivWithinAt p (-(Ω s * Ω s) • η s) (Icc 0 τ) s := fun s _ => by
    rw [← sq]
    exact (hp s).hasDerivWithinAt
  have hg' : ∀ s ∈ Icc 0 τ,
      HasDerivWithinAt (fun s => Ω' s / (2 * Ω s * Ω s)) (g' s) (Icc 0 τ) s := fun s hs => by
    simpa only [e] using (hg s hs).hasDerivWithinAt
  have hγ' : ∀ s ∈ Icc 0 τ, |Ω' s / (2 * Ω s * Ω s)| ≤ γ := fun s hs => e s ▸ hγ s hs
  set I : ℝ → ℝ := fun s => oscillatorAction (Ω s) (η s) (p s) with hI
  set J : ℝ → ℝ := fun s => I s + Ω' s / (2 * Ω s * Ω s) * ⟪η s, p s⟫_ℝ with hJ
  have hIi : ∀ s ∈ Icc 0 τ, |⟪η s, p s⟫_ℝ| ≤ I s := fun s hs =>
    abs_inner_le_oscillatorAction (hΩ s hs) _ _
  have hI0 : ∀ s ∈ Icc 0 τ, 0 ≤ I s := fun s hs => (abs_nonneg _).trans (hIi s hs)
  have hJI : ∀ s ∈ Icc 0 τ, |J s - I s| ≤ γ * I s := fun s hs => by
    simp only [hJ, add_sub_cancel_left, abs_mul]
    exact mul_le_mul (hγ' s hs) (hIi s hs) (abs_nonneg _) hγ0
  have hhalf : ∀ s ∈ Icc 0 τ, I s ≤ 2 * J s := fun s hs => by
    have h1 := (abs_le.1 (hJI s hs)).1
    have h2 := mul_le_mul_of_nonneg_right hγ2 (hI0 s hs)
    linarith
  have hJ00 : 0 ≤ J 0 := by linarith [hhalf 0 h0, hI0 0 h0]
  have hJ02 : J 0 ≤ 2 * I 0 := by
    have h1 := (abs_le.1 (hJI 0 h0)).2
    have h2 := mul_le_mul_of_nonneg_right hγ2 (hI0 0 h0)
    linarith [hI0 0 h0]
  set X := Real.exp (2 * κ * τ) with hX
  have hB : ∀ s ∈ Icc 0 τ, I s ≤ 4 * X * I 0 := fun s hs => by
    have hgrow : J s ≤ J 0 * Real.exp (2 * κ * s) :=
      le_mul_exp_of_abs_deriv_le
        (fun u hu => hasDerivWithinAt_oscillatorAction_add (hx u hu) (hp' u hu)
          (hΩ' u hu).hasDerivWithinAt (hg' u hu) (hΩ u hu).ne' (hΩ u hu).ne')
        (fun u hu => by
          rw [abs_mul]
          refine (mul_le_mul (hκ u hu) ((hIi u hu).trans (hhalf u hu)) (abs_nonneg _)
            hκ0).trans_eq ?_
          ring) (mul_nonneg zero_le_two hκ0) hJ00 hs
    have h1 : J 0 * Real.exp (2 * κ * s) ≤ 2 * I 0 * X :=
      mul_le_mul hJ02 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2
        (mul_nonneg zero_le_two hκ0))) (Real.exp_pos _).le (mul_nonneg zero_le_two (hI0 0 h0))
    linarith [hhalf s hs]
  have main := abs_oscillatorAction_sub_le_of_le hx hp' (fun s hs => (hΩ' s hs).hasDerivWithinAt)
    hg' hΩ (fun s hs => (hΩ s hs).ne') hγ' hκ hB ht
  refine main.trans ?_
  have h1 := mul_le_mul_of_nonneg_left (hB t ht) hγ0
  have h2 : κ * (4 * X * I 0) * t ≤ κ * (4 * X * I 0) * τ :=
    mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hκ0 (mul_nonneg
      (mul_nonneg (by norm_num) (Real.exp_pos _).le) (hI0 0 h0)))
  linarith

end PhysicsMath.Mathematics

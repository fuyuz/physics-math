module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.ClosedRiccati
public import PhysicsMath.Mathematics.LinearODE

/-!
# Existence of a closed solution of the Riccati equation

Let `k > 0` and `M > 0` be continuous. For every `z` in the upper half-plane the equation
`r' = z M - k (r + r²)` has a solution with values in the upper half-plane and `r ℓ = r 0`.

It is the logarithmic derivative `v/u` of a solution of the linear equation `u' = k v`,
`v' = -k v + z M u` whose values at `ℓ` are a multiple `μ` of its values at `0`. The product of the
two multipliers is `e^(-A)` with `A = ∫ k`, by the equation for the Wronskian. For the one with
`|μ|² e^A ≥ 1` the quantity `e^(∫ k) Im (ū v)`, which increases, is positive at `0` and hence
everywhere. Pure mathematics; no physical assumption is used.

## Main results
- `exists_isClosedRiccati`: **existence**
-/

@[expose] public section

open Complex Set Filter
open scoped Topology ComplexConjugate

namespace PhysicsMath.Mathematics

variable {k M : ℝ → ℝ} {z : ℂ} {ℓ : ℝ}

/-- A solution of `u' = k v`, `v' = z M u - k v`. -/
private structure IsSol (k M : ℝ → ℝ) (z : ℂ) (u v : ℝ → ℂ) : Prop where
  hu : ∀ x, HasDerivAt u (k x * v x) x
  hv : ∀ x, HasDerivAt v (z * M x * u x - k x * v x) x

private theorem exists_isSol (hk : Continuous k) (hM : Continuous M) (z a b : ℂ) :
    ∃ u v, IsSol k M z u v ∧ u 0 = a ∧ v 0 = b := by
  set P := ContinuousLinearMap.fst ℝ ℂ ℂ
  set Q := ContinuousLinearMap.snd ℝ ℂ ℂ
  set B₁ : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := Q.prod (-Q)
  set B₂ : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
    (0 : (ℂ × ℂ) →L[ℝ] ℂ).prod ((ContinuousLinearMap.mul ℝ ℂ z).comp P)
  obtain ⟨Y, h0, hY⟩ := exists_hasDerivAt_linear (A := fun x => k x • B₁ + M x • B₂)
    (by fun_prop) (g := fun _ => 0) continuous_const (a, b)
  refine ⟨fun x => (Y x).1, fun x => (Y x).2, ⟨fun x => ?_, fun x => ?_⟩, by simp only [h0],
    by simp only [h0]⟩
  · refine (P.hasFDerivAt.comp_hasDerivAt x (hY x)).congr_deriv ?_
    simp [B₁, B₂, P, Q, real_smul]
  · refine (Q.hasFDerivAt.comp_hasDerivAt x (hY x)).congr_deriv ?_
    simp [B₁, B₂, P, Q, real_smul]
    ring

private theorem IsSol.combine {u₁ v₁ u₂ v₂ : ℝ → ℂ} (h₁ : IsSol k M z u₁ v₁)
    (h₂ : IsSol k M z u₂ v₂) (α β : ℂ) :
    IsSol k M z (fun x => α * u₁ x + β * u₂ x) fun x => α * v₁ x + β * v₂ x where
  hu x := (((h₁.hu x).const_mul α).add ((h₂.hu x).const_mul β)).congr_deriv (by ring)
  hv x := (((h₁.hv x).const_mul α).add ((h₂.hv x).const_mul β)).congr_deriv (by ring)

private theorem hasDerivAt_phase (hk : Continuous k) (x : ℝ) :
    HasDerivAt (fun x => ∫ y in 0..x, k y) (k x) x :=
  (hk.integral_hasStrictDerivAt 0 x).hasDerivAt

/-- The Wronskian of two solutions decays with the rate `k`. -/
private theorem IsSol.wronskian {u₁ v₁ u₂ v₂ : ℝ → ℂ} (h₁ : IsSol k M z u₁ v₁)
    (h₂ : IsSol k M z u₂ v₂) (hk : Continuous k) (x : ℝ) :
    (u₁ x * v₂ x - u₂ x * v₁ x) * Real.exp (∫ y in 0..x, k y) = u₁ 0 * v₂ 0 - u₂ 0 * v₁ 0 := by
  have hd : ∀ x, HasDerivAt (fun x => (u₁ x * v₂ x - u₂ x * v₁ x)
      * (Real.exp (∫ y in 0..x, k y) : ℂ)) 0 x := fun x => by
    refine ((((h₁.hu x).mul (h₂.hv x)).sub ((h₂.hu x).mul (h₁.hv x))).mul
      (hasDerivAt_phase hk x).exp.ofReal_comp).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply]
    push_cast
    ring
  have h := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) x 0
  simpa using h

/-- The quantity `e^(∫ k) Im (ū v)` grows. -/
private theorem IsSol.hasDerivAt_angular {u v : ℝ → ℂ} (h : IsSol k M z u v) (hk : Continuous k)
    (x : ℝ) : HasDerivAt
      (fun x => Real.exp (∫ y in 0..x, k y) * ((u x).re * (v x).im - (u x).im * (v x).re))
      (Real.exp (∫ y in 0..x, k y) * (z.im * M x * normSq (u x))) x := by
  have h1 := reCLM.hasFDerivAt.comp_hasDerivAt x (h.hu x)
  have h2 := imCLM.hasFDerivAt.comp_hasDerivAt x (h.hu x)
  have h3 := reCLM.hasFDerivAt.comp_hasDerivAt x (h.hv x)
  have h4 := imCLM.hasFDerivAt.comp_hasDerivAt x (h.hv x)
  refine ((hasDerivAt_phase hk x).exp.mul ((h1.mul h4).sub (h2.mul h3))).congr_deriv ?_
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply, sub_re, sub_im, mul_re, mul_im,
    ofReal_re, ofReal_im, normSq_apply, Pi.mul_apply, Pi.sub_apply]
  ring

/-- Two complex numbers with the product `δ` and the sum `t`, the first of which is not smaller. -/
private theorem exists_root (t δ : ℂ) : ∃ μ : ℂ, μ ^ 2 - t * μ + δ = 0 ∧ ‖δ‖ ≤ ‖μ‖ ^ 2 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4 * δ) two_pos
  have h1 : (t + s) / 2 * ((t - s) / 2) = δ := by linear_combination -hs / 4
  rcases le_total ‖(t - s) / 2‖ ‖(t + s) / 2‖ with h | h
  · refine ⟨(t + s) / 2, by linear_combination hs / 4, ?_⟩
    rw [← h1, norm_mul, pow_two]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  · refine ⟨(t - s) / 2, by linear_combination hs / 4, ?_⟩
    rw [← h1, norm_mul, pow_two]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- A solution that returns to a multiple of its initial value, with the larger multiplier. -/
private theorem exists_multiplier (hk : Continuous k) (hM : Continuous M) (z : ℂ) (ℓ : ℝ) :
    ∃ u v μ, IsSol k M z u v ∧ (u 0 ≠ 0 ∨ v 0 ≠ 0) ∧ u ℓ = μ * u 0 ∧ v ℓ = μ * v 0
      ∧ 1 ≤ Real.exp (∫ y in 0..ℓ, k y) * ‖μ‖ ^ 2 := by
  obtain ⟨u₁, v₁, h₁, a₁, b₁⟩ := exists_isSol hk hM z 1 0
  obtain ⟨u₂, v₂, h₂, a₂, b₂⟩ := exists_isSol hk hM z 0 1
  have hW := h₁.wronskian h₂ hk ℓ
  rw [a₁, b₁, a₂, b₂, mul_one, mul_zero, sub_zero] at hW
  obtain ⟨μ, h3, h4⟩ := exists_root (u₁ ℓ + v₂ ℓ) (u₁ ℓ * v₂ ℓ - u₂ ℓ * v₁ ℓ)
  have hdet : (!![u₁ ℓ - μ, u₂ ℓ; v₁ ℓ, v₂ ℓ - μ]).det = 0 := by
    rw [Matrix.det_fin_two_of]
    linear_combination h3
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have e1 := congrFun hw 0
  have e2 := congrFun hw 1
  simp only [Matrix.mulVec, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, dotProduct, Fin.sum_univ_two,
    Pi.zero_apply] at e1 e2
  refine ⟨_, _, μ, h₁.combine h₂ (w 0) (w 1), ?_, ?_, ?_, ?_⟩
  · by_contra! h5
    rw [a₁, a₂, b₁, b₂] at h5
    refine hw0 (funext fun i => ?_)
    fin_cases i
    · simpa using h5.1
    · simpa using h5.2
  · rw [a₁, a₂]
    linear_combination e1
  · rw [b₁, b₂]
    linear_combination e2
  · have h5 := congrArg norm hW
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_one] at h5
    rw [← h5, mul_comm]
    exact mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le

/-- For a solution that does not vanish identically `e^(∫ k) Im (ū v)` is larger at `ℓ` than at
`0`: it increases and is not constant. -/
private theorem IsSol.angular_lt {u v : ℝ → ℂ} (h : IsSol k M z u v) (hk : Continuous k)
    (hℓ : 0 < ℓ) (hk0 : ∀ x ∈ Icc 0 ℓ, 0 < k x) (hM0 : ∀ x ∈ Icc 0 ℓ, 0 < M x) (hz : 0 < z.im)
    (h0 : u 0 ≠ 0 ∨ v 0 ≠ 0) {G : ℝ → ℝ}
    (hG : G = fun x => Real.exp (∫ y in 0..x, k y) * ((u x).re * (v x).im - (u x).im * (v x).re)) :
    MonotoneOn G (Icc 0 ℓ) ∧ G 0 < G ℓ := by
  have hd : ∀ x, HasDerivAt G (Real.exp (∫ y in 0..x, k y) * (z.im * M x * normSq (u x))) x :=
    hG ▸ h.hasDerivAt_angular hk
  have hmono : MonotoneOn G (Icc 0 ℓ) := monotoneOn_of_deriv_nonneg (convex_Icc 0 ℓ)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => by
      rw [(hd x).deriv]
      have := hM0 x (interior_subset hx)
      have := normSq_nonneg (u x)
      positivity
  have hl : (0 : ℝ) ∈ Icc 0 ℓ := left_mem_Icc.2 hℓ.le
  have hr : ℓ ∈ Icc 0 ℓ := right_mem_Icc.2 hℓ.le
  refine ⟨hmono, (hmono hl hr hℓ.le).lt_of_ne fun h1 => ?_⟩
  have hconst : ∀ x ∈ Icc 0 ℓ, G x = G 0 := fun x hx =>
    le_antisymm ((hmono hx hr hx.2).trans_eq h1.symm) (hmono hl hx hx.1)
  have hu0 : ∀ x ∈ Ioo 0 ℓ, u x = 0 := fun x hx => by
    have h2 : HasDerivAt G 0 x := (hasDerivAt_const x (G 0)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) hconst)
    have h3 := (hd x).unique h2
    have h4 := hM0 x (Ioo_subset_Icc_self hx)
    exact normSq_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left
      (Real.exp_pos _).ne')).resolve_left (by positivity))
  have hv0 : ∀ x ∈ Ioo 0 ℓ, v x = 0 := fun x hx => by
    have h2 : HasDerivAt u 0 x := (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) hu0)
    exact (mul_eq_zero.1 ((h.hu x).unique h2)).resolve_left
      (ofReal_ne_zero.2 (hk0 x (Ioo_subset_Icc_self hx)).ne')
  have hcl : ∀ f : ℝ → ℂ, Continuous f → (∀ x ∈ Ioo 0 ℓ, f x = 0) → f 0 = 0 := fun f hf hf0 => by
    have h2 : EqOn f (fun _ => 0) (closure (Ioo 0 ℓ)) := EqOn.closure hf0 hf continuous_const
    rw [closure_Ioo hℓ.ne] at h2
    exact h2 hl
  have huc : Continuous u := continuous_iff_continuousAt.2 fun x => (h.hu x).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun x => (h.hv x).continuousAt
  exact h0.elim (fun h2 => h2 (hcl u huc hu0)) fun h2 => h2 (hcl v hvc hv0)

/-- **Existence of a closed solution** for every exponent in the upper half-plane. -/
theorem exists_isClosedRiccati (hℓ : 0 < ℓ) (hk : Continuous k) (hM : Continuous M)
    (hk0 : ∀ x ∈ Icc 0 ℓ, 0 < k x) (hM0 : ∀ x ∈ Icc 0 ℓ, 0 < M x) (hz : 0 < z.im) :
    ∃ r, IsClosedRiccati ℓ k M z r := by
  obtain ⟨u, v, μ, h, h0, hu, hv, hμ⟩ := exists_multiplier hk hM z ℓ
  set G : ℝ → ℝ := fun x =>
    Real.exp (∫ y in 0..x, k y) * ((u x).re * (v x).im - (u x).im * (v x).re) with hG
  obtain ⟨hmono, hlt⟩ := h.angular_lt hk hℓ hk0 hM0 hz h0 hG
  have hl : (0 : ℝ) ∈ Icc 0 ℓ := left_mem_Icc.2 hℓ.le
  have hGℓ : G ℓ = Real.exp (∫ y in 0..ℓ, k y) * ‖μ‖ ^ 2 * G 0 := by
    simp only [hG, hu, hv, mul_re, mul_im, intervalIntegral.integral_same, Real.exp_zero, one_mul,
      ← normSq_eq_norm_sq, normSq_apply]
    ring
  have hG0 : 0 < G 0 := by
    rw [hGℓ] at hlt
    refine pos_of_mul_pos_right (a := Real.exp (∫ y in 0..ℓ, k y) * ‖μ‖ ^ 2 - 1) ?_
      (sub_nonneg.2 hμ)
    linarith
  have hpos : ∀ x ∈ Icc 0 ℓ, 0 < (u x).re * (v x).im - (u x).im * (v x).re := fun x hx =>
    pos_of_mul_pos_right (hG0.trans_le (hmono hl hx hx.1)) (Real.exp_pos _).le
  have hne : ∀ x ∈ Icc 0 ℓ, u x ≠ 0 := fun x hx h1 => by
    have := hpos x hx
    simp [h1] at this
  have hμ0 : μ ≠ 0 := fun h1 => by
    rw [h1, norm_zero] at hμ
    norm_num at hμ
  refine ⟨fun x => v x / u x, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [div_im, ← sub_div]
    exact div_pos (by linarith [hpos x hx]) (normSq_pos.2 (hne x hx))
  · have := hne x hx
    refine ((h.hv x).div (h.hu x) this).congr_deriv ?_
    field_simp
    ring
  · rw [hu, hv, mul_div_mul_left _ _ hμ0]

end PhysicsMath.Mathematics

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Solutions of `h'' = k h` on a half line that vanish at infinity

For a real constant `k` the only solutions on `[0, ∞)` with `h → 0` are
`h z = h 0 e^{-√k z}`, and `h = 0` if `k ≤ 0`. Pure analysis; no physical assumption is used.

## Main results
- `decaying_solution`, `solution_on_Icc`
-/

@[expose] public section

open Set Filter Complex
open scoped Topology

namespace PhysicsMath.Mathematics

/-- A function with `g' = c g` on `[0, ∞)` is an exponential there. -/
private theorem eq_mul_cexp_of_hasDerivAt {g : ℝ → ℂ} {c : ℂ}
    (hg : ∀ z, 0 ≤ z → HasDerivAt g (c * g z) z) {z : ℝ} (hz : 0 ≤ z) :
    g z = g 0 * exp (c * z) := by
  have hd : ∀ s, 0 ≤ s → HasDerivAt (fun s : ℝ => g s * exp (-(c * s))) 0 s := fun s hs => by
    have h : HasDerivAt (fun s : ℝ => -(c * s)) (-c) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.const_mul c).fun_neg
    refine ((hg s hs).mul h.cexp).congr_deriv ?_
    ring
  have h := constant_of_has_deriv_right_zero (f := fun s : ℝ => g s * exp (-(c * s))) (a := 0)
    (b := z) (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivWithinAt) z (right_mem_Icc.mpr hz)
  rw [ofReal_zero, mul_zero, neg_zero, exp_zero, mul_one] at h
  rw [← h, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- The general solution of `h'' = μ² h` for `μ ≠ 0`. -/
private theorem eq_two_exponentials {h h' : ℝ → ℂ} {μ : ℂ} (hμ : μ ≠ 0)
    (h1 : ∀ z, 0 ≤ z → HasDerivAt h (h' z) z)
    (h2 : ∀ z, 0 ≤ z → HasDerivAt h' (μ ^ 2 * h z) z) {z : ℝ} (hz : 0 ≤ z) :
    h z = (h 0 - (h' 0 + μ * h 0) / (2 * μ)) * exp (-μ * z)
      + (h' 0 + μ * h 0) / (2 * μ) * exp (μ * z) := by
  set A := (h' 0 + μ * h 0) / (2 * μ) with hA
  have hg : ∀ s, 0 ≤ s → h' s + μ * h s = (h' 0 + μ * h 0) * exp (μ * s) := fun s hs =>
    eq_mul_cexp_of_hasDerivAt (g := fun s => h' s + μ * h s) (fun s hs =>
      ((h2 s hs).add ((h1 s hs).const_mul μ)).congr_deriv (by ring)) hs
  have hk : ∀ s, 0 ≤ s → HasDerivAt (fun s : ℝ => h s - A * exp (μ * s))
      (-μ * (h s - A * exp (μ * s))) s := fun s hs => by
    have he : HasDerivAt (fun s : ℝ => exp (μ * s)) (exp (μ * s) * μ) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.const_mul μ).cexp
    refine ((h1 s hs).sub (he.const_mul A)).congr_deriv ?_
    have e : A * (2 * μ) = h' 0 + μ * h 0 := by
      rw [hA, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hμ)]
    linear_combination hg s hs - exp (μ * s) * e
  have h3 := eq_mul_cexp_of_hasDerivAt hk hz
  rw [ofReal_zero, mul_zero, exp_zero, mul_one] at h3
  linear_combination h3

/-- For `k < 0` the solutions oscillate, so only `0` vanishes at infinity. -/
private theorem eq_zero_of_tendsto_of_neg {h h' : ℝ → ℂ} {k : ℝ} (hk : k < 0)
    (h1 : ∀ z, 0 ≤ z → HasDerivAt h (h' z) z)
    (h2 : ∀ z, 0 ≤ z → HasDerivAt h' (k * h z) z) (h0 : Tendsto h atTop (𝓝 0)) :
    h 0 = 0 ∧ h' 0 = 0 ∧ ∀ z, 0 ≤ z → h z = 0 := by
  set w := √(-k) with hw
  have hw0 : 0 < w := Real.sqrt_pos.mpr (neg_pos.mpr hk)
  set μ : ℂ := I * w with hμ
  have hμ0 : μ ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hw0.ne')
  have hμ2 : μ ^ 2 = k := by
    have e : (w : ℂ) ^ 2 = -(k : ℂ) := by exact_mod_cast Real.sq_sqrt (neg_nonneg.mpr hk.le)
    rw [hμ, mul_pow, I_sq, e]
    ring
  have hsol := fun z (hz : 0 ≤ z) =>
    eq_two_exponentials (μ := μ) hμ0 h1 (fun z hz => hμ2 ▸ h2 z hz) hz
  set A := (h' 0 + μ * h 0) / (2 * μ) with hA
  set B := h 0 - A with hB
  have hf : Tendsto (fun z : ℝ => B + A * exp (2 * μ * z)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp h0)
    filter_upwards [eventually_ge_atTop 0] with z hz
    have e : B + A * exp (2 * μ * z) = h z * exp (μ * z) := by
      have e1 : exp (-μ * z) * exp (μ * z) = 1 := by
        rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
      have e2 : exp (2 * μ * z) = exp (μ * z) * exp (μ * z) := by
        rw [← exp_add]
        ring_nf
      rw [hsol z hz, e2]
      linear_combination (-B) * e1
    rw [e, norm_mul, hμ, mul_assoc, ← ofReal_mul, mul_comm I, norm_exp_ofReal_mul_I, mul_one]
  have hper : ∀ z : ℝ, exp (2 * μ * ((z + Real.pi / (2 * w) : ℝ) : ℂ)) = -exp (2 * μ * z) := by
    intro z
    have hw' : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw0.ne'
    have e : 2 * μ * ((z + Real.pi / (2 * w) : ℝ) : ℂ) = 2 * μ * z + Real.pi * I := by
      rw [hμ]
      push_cast
      field_simp
    rw [e, exp_add, exp_pi_mul_I, mul_neg_one]
  have hB0 : B = 0 := by
    have h' := hf.comp (tendsto_atTop_add_const_right _ (Real.pi / (2 * w)) tendsto_id)
    have h'' := hf.add h'
    rw [add_zero] at h''
    have : (fun z : ℝ => B + A * exp (2 * μ * z)
        + ((fun z : ℝ => B + A * exp (2 * μ * z)) ∘ fun z => id z + Real.pi / (2 * w)) z)
        = fun _ => B + B := by
      funext z
      simp only [Function.comp_apply, id_eq, hper]
      ring
    rw [this, tendsto_const_nhds_iff] at h''
    exact add_self_eq_zero.mp h''
  have hA0 : A = 0 := by
    have h' := tendsto_zero_iff_norm_tendsto_zero.mp hf
    have : (fun z : ℝ => ‖B + A * exp (2 * μ * z)‖) = fun _ => ‖A‖ := by
      funext z
      rw [hB0, zero_add, norm_mul, hμ, show 2 * (I * (w : ℂ)) * z = ((2 * w * z : ℝ) : ℂ) * I by
        push_cast; ring, norm_exp_ofReal_mul_I, mul_one]
    rw [this, tendsto_const_nhds_iff, norm_eq_zero] at h'
    exact h'
  have ha : h 0 = 0 := by rw [← sub_add_cancel (h 0) A, ← hB, hB0, hA0, add_zero]
  have hd : h' 0 = 0 := by
    have e := hA.symm.trans hA0
    rwa [ha, mul_zero, add_zero, div_eq_zero_iff,
      or_iff_left (mul_ne_zero two_ne_zero hμ0)] at e
  refine ⟨ha, hd, fun z hz => ?_⟩
  rw [hsol z hz, hB0, hA0, zero_mul, zero_mul, add_zero]

/-- For `k = 0` the solutions are linear, so only `0` vanishes at infinity. -/
private theorem eq_zero_of_tendsto_of_zero {h h' : ℝ → ℂ} {k : ℝ} (hk : k = 0)
    (h1 : ∀ z, 0 ≤ z → HasDerivAt h (h' z) z)
    (h2 : ∀ z, 0 ≤ z → HasDerivAt h' (k * h z) z) (h0 : Tendsto h atTop (𝓝 0)) :
    h 0 = 0 ∧ h' 0 = 0 ∧ ∀ z, 0 ≤ z → h z = 0 := by
  have hd : ∀ z, 0 ≤ z → h' z = h' 0 := fun z hz => by
    have h := eq_mul_cexp_of_hasDerivAt (g := h') (c := 0) (fun z hz => by
      simpa [hk] using h2 z hz) hz
    rwa [zero_mul, exp_zero, mul_one] at h
  have hlin : ∀ z : ℝ, 0 ≤ z → h z = h 0 + h' 0 * z := fun z hz => by
    have hd' : ∀ s, 0 ≤ s → HasDerivAt (fun s : ℝ => h s - h' 0 * s) 0 s := fun s hs => by
      have e : HasDerivAt (fun s : ℝ => h' 0 * (s : ℂ)) (h' 0) s := by
        simpa using (hasDerivAt_id s).ofReal_comp.const_mul (h' 0)
      refine ((h1 s hs).sub e).congr_deriv ?_
      rw [hd s hs, sub_self]
    have h := constant_of_has_deriv_right_zero (f := fun s : ℝ => h s - h' 0 * s) (a := 0)
      (b := z) (fun s hs => (hd' s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hd' s hs.1).hasDerivWithinAt) z (right_mem_Icc.mpr hz)
    rw [ofReal_zero, mul_zero, sub_zero] at h
    linear_combination h
  have hstep : h' 0 = 0 := by
    have hs := (h0.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub h0
    rw [sub_zero] at hs
    have e : (fun z : ℝ => h' 0) =ᶠ[atTop]
        fun z => (h ∘ fun z => id z + 1) z - h z := by
      filter_upwards [eventually_ge_atTop 0] with z hz
      rw [Function.comp_apply, id_eq, hlin _ (by linarith), hlin z hz]
      push_cast
      ring
    exact tendsto_const_nhds_iff.mp (hs.congr' e.symm)
  have ha : h 0 = 0 := by
    refine tendsto_const_nhds_iff.mp (h0.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with z hz
    rw [hlin z hz, hstep, zero_mul, add_zero]
  exact ⟨ha, hstep, fun z hz => by rw [hlin z hz, ha, hstep, zero_mul, add_zero]⟩

/-- For `k > 0` the growing exponential is excluded. -/
private theorem eq_exp_of_tendsto_of_pos {h h' : ℝ → ℂ} {k : ℝ} (hk : 0 < k)
    (h1 : ∀ z, 0 ≤ z → HasDerivAt h (h' z) z)
    (h2 : ∀ z, 0 ≤ z → HasDerivAt h' (k * h z) z) (h0 : Tendsto h atTop (𝓝 0)) :
    h' 0 = -(√k : ℂ) * h 0 ∧ ∀ z, 0 ≤ z → h z = h 0 * Real.exp (-(√k * z)) := by
  set κ := √k with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.mpr hk
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hκ0.ne'
  have hκ2 : (κ : ℂ) ^ 2 = k := by exact_mod_cast Real.sq_sqrt hk.le
  have hsol := fun z (hz : 0 ≤ z) =>
    eq_two_exponentials (μ := (κ : ℂ)) hκ' h1 (fun z hz => hκ2 ▸ h2 z hz) hz
  set A := (h' 0 + κ * h 0) / (2 * κ) with hA
  have hre : ∀ z : ℝ, exp (κ * z) = (Real.exp (κ * z) : ℂ) ∧
      exp (-κ * z) = (Real.exp (-(κ * z)) : ℂ) := fun z => by
    constructor <;> push_cast <;> ring_nf
  have hA0 : A = 0 := by
    have h3 : Tendsto (fun z : ℝ => A * (Real.exp (κ * z) : ℂ)) atTop (𝓝 0) := by
      have h4 : Tendsto (fun z : ℝ => (h 0 - A) * (Real.exp (-(κ * z)) : ℂ)) atTop (𝓝 0) := by
        have h5 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop hκ0)).ofReal
        simpa using h5.const_mul (h 0 - A)
      have h6 := h0.sub h4
      rw [sub_zero] at h6
      refine h6.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with z hz
      rw [hsol z hz, (hre z).1, (hre z).2]
      ring
    by_contra hne
    have h4 : Tendsto (fun z : ℝ => ‖A‖ * Real.exp (κ * z)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hκ0)).const_mul_atTop
        (norm_pos_iff.mpr hne)
    refine not_tendsto_nhds_of_tendsto_atTop h4 0 ?_
    have h5 := tendsto_zero_iff_norm_tendsto_zero.mp h3
    simpa [abs_of_pos (Real.exp_pos _), ← ofReal_exp, norm_real] using h5
  refine ⟨?_, fun z hz => ?_⟩
  · have e := hA.symm.trans hA0
    rw [div_eq_zero_iff, or_iff_left (mul_ne_zero two_ne_zero hκ')] at e
    linear_combination e
  · rw [hsol z hz, hA0, sub_zero, zero_mul, add_zero, (hre z).2]

/-- **The solutions of `h'' = k h` that vanish at infinity**: `h z = h 0 e^{-√k z}`, with
`h' 0 = -√k h 0`, and only `0` if `k ≤ 0`. -/
theorem decaying_solution {h h' : ℝ → ℂ} {k : ℝ} (h1 : ∀ z, 0 ≤ z → HasDerivAt h (h' z) z)
    (h2 : ∀ z, 0 ≤ z → HasDerivAt h' (k * h z) z) (h0 : Tendsto h atTop (𝓝 0)) :
    (∀ z, 0 ≤ z → h z = h 0 * Real.exp (-(√k * z))) ∧ h' 0 = -(√k : ℂ) * h 0 ∧
      (k ≤ 0 → h 0 = 0) := by
  -- it suffices to find the two constants
  suffices hk : (0 < k ∧ h' 0 = -(√k : ℂ) * h 0 ∧
      ∀ z, 0 ≤ z → h z = h 0 * Real.exp (-(√k * z))) ∨
      (h 0 = 0 ∧ h' 0 = 0 ∧ ∀ z, 0 ≤ z → h z = 0) by
    rcases hk with ⟨hk, hd, hz⟩ | ⟨ha, hd, hz⟩
    · exact ⟨hz, hd, fun h => absurd hk (not_lt.mpr h)⟩
    · exact ⟨fun z hz' => by rw [hz z hz', ha, zero_mul], by rw [hd, ha, mul_zero], fun _ => ha⟩
  rcases lt_trichotomy k 0 with hk | hk | hk
  · exact Or.inr (eq_zero_of_tendsto_of_neg hk h1 h2 h0)
  · exact Or.inr (eq_zero_of_tendsto_of_zero hk h1 h2 h0)
  · exact Or.inl ⟨hk, eq_exp_of_tendsto_of_pos hk h1 h2 h0⟩

/-- The solutions of `h'' = β² h` on an interval `[0, d]`. -/
theorem solution_on_Icc {h h' : ℝ → ℂ} {β d : ℝ} (hβ : β ≠ 0)
    (h1 : ∀ z ∈ Icc 0 d, HasDerivAt h (h' z) z)
    (h2 : ∀ z ∈ Icc 0 d, HasDerivAt h' (((β ^ 2 : ℝ) : ℂ) * h z) z) :
    ∃ P Q : ℂ, ∀ z ∈ Icc 0 d, h z = P * Real.exp (β * z) + Q * Real.exp (-(β * z)) ∧
      h' z = β * (P * Real.exp (β * z) - Q * Real.exp (-(β * z))) := by
  have key : ∀ σ : ℝ, σ ^ 2 = β ^ 2 → ∀ z ∈ Icc 0 d,
      (h' z + σ * h z) * Real.exp (-(σ * z)) = h' 0 + σ * h 0 := by
    intro σ hσ
    have hd : ∀ z ∈ Icc 0 d,
        HasDerivAt (fun z => (h' z + σ * h z) * (Real.exp (-(σ * z)) : ℂ)) 0 z := by
      intro z hz
      have he : HasDerivAt (fun z => (Real.exp (-(σ * z)) : ℂ))
          (-σ * Real.exp (-(σ * z))) z := by
        have h := ((((hasDerivAt_id z).const_mul σ).fun_neg).exp).ofReal_comp
        simp only [id_eq, mul_one] at h
        refine h.congr_deriv ?_
        push_cast
        ring
      refine (((h2 z hz).add ((h1 z hz).const_mul (σ : ℂ))).mul he).congr_deriv ?_
      have hσ' : (σ : ℂ) ^ 2 = β ^ 2 := by exact_mod_cast hσ
      rw [Pi.add_apply, ofReal_pow]
      linear_combination (-(h z * Real.exp (-(σ * z)))) * hσ'
    intro z hz
    have h := constant_of_has_deriv_right_zero
      (f := fun z => (h' z + σ * h z) * (Real.exp (-(σ * z)) : ℂ)) (a := 0) (b := d)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (Ico_subset_Icc_self hy)).hasDerivWithinAt) z hz
    simpa using h
  have hβ' : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ
  refine ⟨(h' 0 + β * h 0) / (2 * β), -(h' 0 - β * h 0) / (2 * β), fun z hz => ?_⟩
  have a := key β rfl z hz
  have b := key (-β) (neg_sq β) z hz
  rw [neg_mul, neg_neg, ofReal_neg] at b
  have e : (Real.exp (β * z) : ℂ) * Real.exp (-(β * z)) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
  have u : h' z + β * h z = (h' 0 + β * h 0) * Real.exp (β * z) := by
    linear_combination (Real.exp (β * z) : ℂ) * a - (h' z + β * h z) * e
  have w : h' z - β * h z = (h' 0 - β * h 0) * Real.exp (-(β * z)) := by
    linear_combination (Real.exp (-(β * z)) : ℂ) * b - (h' z - β * h z) * e
  constructor
  · field_simp
    linear_combination u - w
  · field_simp
    linear_combination u + w

end PhysicsMath.Mathematics

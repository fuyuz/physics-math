module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Damped oscillations with a complex coefficient

`u'' + a u' + c u = 0` with real `a > 0` and complex `c`. Both roots of `z² + a z + c` have a
negative real part exactly if `(Im c)² < a² Re c`, and then every solution and its derivative tend
to zero. Pure analysis; no physical assumption is used.

## Main results
- `exists_root_of_damped`
- `forall_root_re_neg_iff_of_complex`: the criterion of Routh and Hurwitz for a complex quadratic
- `exists_root_re_pos_of_complex`: a root with positive real part if the criterion fails strictly
- `tendsto_zero_of_damped`
-/

@[expose] public section

open Complex Filter Set
open scoped Topology

namespace PhysicsMath.Mathematics

variable {a : ℝ} {c : ℂ}

/-- `z² + a z + c` has a root; then `-a - z` is the other one. -/
theorem exists_root_of_damped (a : ℝ) (c : ℂ) : ∃ z : ℂ, z ^ 2 + a * z + c = 0 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.isSquare ((a : ℂ) ^ 2 - 4 * c)
  exact ⟨(-a + d) / 2, by linear_combination -hd / 4⟩

private theorem other_root {z : ℂ} (hz : z ^ 2 + a * z + c = 0) :
    (-a - z) ^ 2 + a * (-a - z) + c = 0 := by linear_combination hz

private theorem re_im_of_root {z : ℂ} (hz : z ^ 2 + a * z + c = 0) :
    (2 * z.re + a) ^ 2 - a ^ 2 - 4 * z.im ^ 2 + 4 * c.re = 0
      ∧ z.im * (2 * z.re + a) + c.im = 0 := by
  have h1 := congrArg Complex.re hz
  have h2 := congrArg Complex.im hz
  simp only [sq, add_re, mul_re, ofReal_re, ofReal_im, zero_re, zero_mul, sub_zero] at h1
  simp only [sq, add_im, mul_im, ofReal_re, ofReal_im, zero_im, zero_mul, add_zero] at h2
  exact ⟨by linear_combination 4 * h1, by linear_combination h2⟩

/-- **Both roots of `z² + a z + c` lie in the left half plane** exactly if
`(Im c)² < a² Re c`. -/
theorem forall_root_re_neg_iff_of_complex (ha : 0 < a) (c : ℂ) :
    (∀ z : ℂ, z ^ 2 + a * z + c = 0 → z.re < 0) ↔ c.im ^ 2 < a ^ 2 * c.re := by
  constructor
  · intro h
    by_contra hc
    rw [not_lt] at hc
    obtain ⟨z₀, hz₀⟩ := exists_root_of_damped a c
    -- one of the two roots has `2 Re z + a ≥ 0`
    obtain ⟨z, hz, hs⟩ : ∃ z : ℂ, z ^ 2 + a * z + c = 0 ∧ 0 ≤ 2 * z.re + a := by
      rcases le_total 0 (2 * z₀.re + a) with h0 | h0
      · exact ⟨z₀, hz₀, h0⟩
      · refine ⟨_, other_root hz₀, ?_⟩
        simp only [sub_re, neg_re, ofReal_re]
        linarith
    have hre := h z hz
    obtain ⟨e1, e2⟩ := re_im_of_root hz
    set s := 2 * z.re + a with hsdef
    have hsa : s < a := by linarith
    have hci : c.im ^ 2 = z.im ^ 2 * s ^ 2 := by
      rw [show c.im = -(z.im * s) by linear_combination e2]
      ring
    rcases hs.eq_or_lt with hs0 | hs0
    · rw [← hs0] at e1 hci
      have h1 : 0 < c.re := by nlinarith [sq_nonneg z.im]
      nlinarith [mul_pos (pow_pos ha 2) h1]
    · have h1 : s ^ 2 < a ^ 2 := pow_lt_pow_left₀ hsa hs two_ne_zero
      have h3 : 0 < c.re := by nlinarith [sq_nonneg z.im]
      have h2 : c.im ^ 2 ≤ s ^ 2 * c.re := by
        rw [hci, mul_comm (z.im ^ 2)]
        exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      nlinarith [mul_lt_mul_of_pos_right h1 h3]
  · intro h z hz
    by_contra hre
    rw [not_lt] at hre
    obtain ⟨e1, e2⟩ := re_im_of_root hz
    set s := 2 * z.re + a with hsdef
    have hsa : a ≤ s := by linarith
    have h1 : a ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ ha.le hsa 2
    have hci : c.im ^ 2 = z.im ^ 2 * s ^ 2 := by
      rw [show c.im = -(z.im * s) by linear_combination e2]
      ring
    have h3 : 0 < c.re := by
      by_contra h3
      nlinarith [sq_nonneg c.im, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (not_lt.1 h3)]
    have h4 : c.re ≤ z.im ^ 2 := by linarith
    nlinarith [mul_le_mul h1 h4 h3.le (sq_nonneg s)]

/-- **A root in the right half plane** exists if the criterion of Routh and Hurwitz fails strictly,
`a² Re c < (Im c)²`. -/
theorem exists_root_re_pos_of_complex (ha : 0 < a) (h : a ^ 2 * c.re < c.im ^ 2) :
    ∃ z : ℂ, z ^ 2 + a * z + c = 0 ∧ 0 < z.re := by
  have hnot : ¬ ∀ z : ℂ, z ^ 2 + a * z + c = 0 → z.re < 0 := fun hall =>
    lt_asymm h ((forall_root_re_neg_iff_of_complex ha c).1 hall)
  obtain ⟨z, hz⟩ := not_forall.1 hnot
  obtain ⟨hroot, hre⟩ := Classical.not_imp.1 hz
  refine ⟨z, hroot, lt_of_le_of_ne (not_lt.1 hre) fun h0 => ?_⟩
  -- a purely imaginary root would give equality in the criterion
  obtain ⟨e1, e2⟩ := re_im_of_root hroot
  rw [← h0] at e1 e2
  have hre : c.re = z.im ^ 2 + 0 := by linear_combination e1 / 4
  have him : c.im = -(a * z.im) := by linear_combination e2
  rw [hre, him] at h
  exact h.ne (by ring)

/-- The bound on `u` from `u' - z u`, if this grows like `exp (z' t)`. -/
private theorem norm_le_of_factor {z₁ z₂ d : ℂ} {μ : ℝ} {u U : ℝ → ℂ}
    (hr1 : z₁.re ≤ μ) (hr2 : z₂.re ≤ μ) (hU : U = fun t : ℝ => u t * cexp (-z₂ * t))
    (hUd : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt U (d * cexp ((z₁ - z₂) * t)) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    ‖u t‖ ≤ ‖u 0‖ * Real.exp (μ * t) + ‖d‖ * (t * Real.exp (μ * t)) := by
  have hC : ∀ s ∈ Ico 0 t, ‖d * cexp ((z₁ - z₂) * s)‖
      ≤ ‖d‖ * Real.exp ((μ - z₂.re) * t) := by
    intro s hs
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    simp only [mul_re, sub_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_right (hr1) _) hs.1).trans
      (mul_le_mul_of_nonneg_left hs.2.le (sub_nonneg.2 (hr2)))
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := U) (a := 0) (b := t)
    (fun s hs => (hUd s hs.1).mono Icc_subset_Ici_self) hC t (right_mem_Icc.2 ht)
  have hU0 : U 0 = u 0 := by simp [hU]
  rw [sub_zero, hU0] at hmv
  have hUt : ‖u t‖ = ‖U t‖ * Real.exp (z₂.re * t) := by
    rw [hU, norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add]
    simp [mul_re]
  have h3 : ‖U t‖ ≤ ‖u 0‖ + ‖d‖ * Real.exp ((μ - z₂.re) * t) * t :=
    (norm_le_norm_add_norm_sub' (U t) (u 0)).trans (add_le_add le_rfl hmv)
  rw [hUt]
  refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_
  have e : Real.exp ((μ - z₂.re) * t) * Real.exp (z₂.re * t) = Real.exp (μ * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 : Real.exp (z₂.re * t) ≤ Real.exp (μ * t) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hr2) ht)
  calc (‖u 0‖ + ‖d‖ * Real.exp ((μ - z₂.re) * t) * t) * Real.exp (z₂.re * t)
      = ‖u 0‖ * Real.exp (z₂.re * t)
        + ‖d‖ * (t * (Real.exp ((μ - z₂.re) * t) * Real.exp (z₂.re * t))) := by ring
    _ ≤ _ := by
        rw [e]
        exact add_le_add (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)) le_rfl

/-- **Every solution of `u'' + a u' + c u = 0` tends to zero**, with its derivative, if both roots
of `z² + a z + c` have a negative real part. -/
theorem tendsto_zero_of_damped (hroots : ∀ z : ℂ, z ^ 2 + a * z + c = 0 → z.re < 0)
    {u u' : ℝ → ℂ} (h1 : ∀ t, 0 ≤ t → HasDerivWithinAt u (u' t) (Ici 0) t)
    (h2 : ∀ t, 0 ≤ t → HasDerivWithinAt u' (-a * u' t - c * u t) (Ici 0) t) :
    Tendsto u atTop (𝓝 0) ∧ Tendsto u' atTop (𝓝 0) := by
  obtain ⟨z₁, hz₁⟩ := exists_root_of_damped a c
  set z₂ : ℂ := -a - z₁ with hz₂
  have hr1 := hroots z₁ hz₁
  have hr2 := hroots z₂ (other_root hz₁)
  set μ := max z₁.re z₂.re with hμ
  have hμ0 : μ < 0 := max_lt hr1 hr2
  have hexp : ∀ (z : ℂ) (t : ℝ),
      HasDerivAt (fun s : ℝ => cexp (-z * s)) (cexp (-z * t) * -z) t := fun z t => by
    have h : HasDerivAt (fun s : ℝ => -z * (s : ℂ)) (-z) t := by
      simpa using (ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
    exact h.cexp
  -- `w = u' - z₂ u` satisfies `w' = z₁ w`
  set w : ℝ → ℂ := fun t => u' t - z₂ * u t with hw
  have hwd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s : ℝ => w s * cexp (-z₁ * s)) 0 (Ici 0) t := by
    intro t ht
    refine (((h2 t ht).sub ((h1 t ht).const_mul z₂)).mul
      (hexp z₁ t).hasDerivWithinAt).congr_deriv ?_
    simp only [Pi.sub_apply, hz₂]
    linear_combination -(u t * cexp (-z₁ * t)) * hz₁
  have hwsol : ∀ t : ℝ, 0 ≤ t → w t * cexp (-z₁ * t) = w 0 := by
    intro t ht
    have := constant_of_has_deriv_right_zero (a := 0) (b := t)
      (f := fun s : ℝ => w s * cexp (-z₁ * s))
      (fun s hs => (hwd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun s hs => (hwd s hs.1).mono (Ici_subset_Ici.2 hs.1)) t (right_mem_Icc.2 ht)
    simpa using this
  set U : ℝ → ℂ := fun t => u t * cexp (-z₂ * t) with hU
  have hUd : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt U (w 0 * cexp ((z₁ - z₂) * t)) (Ici 0) t := by
    intro t ht
    refine ((h1 t ht).mul (hexp z₂ t).hasDerivWithinAt).congr_deriv ?_
    rw [← hwsol t ht, mul_assoc (w t), ← Complex.exp_add,
      show -z₁ * (t : ℂ) + (z₁ - z₂) * t = -z₂ * t by ring, hw]
    ring
  have bound : ∀ t : ℝ, 0 ≤ t →
      ‖u t‖ ≤ ‖u 0‖ * Real.exp (μ * t) + ‖w 0‖ * (t * Real.exp (μ * t)) := fun t ht =>
    norm_le_of_factor (le_max_left _ _) (le_max_right _ _) hU hUd ht
  have hlin : Tendsto (fun t : ℝ => -μ * t) atTop atTop :=
    tendsto_id.const_mul_atTop (neg_pos.2 hμ0)
  have e0 : Tendsto (fun t : ℝ => Real.exp (μ * t)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).congr fun t => by simp
  have e1 : Tendsto (fun t : ℝ => t * Real.exp (μ * t)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin).const_mul (-μ)⁻¹
    rw [mul_zero] at h
    refine h.congr fun t => ?_
    have : μ ≠ 0 := hμ0.ne
    simp only [Function.comp_apply, pow_one, neg_mul, neg_neg]
    field_simp
  have hu : Tendsto u atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono bound) ?_
    simpa using (e0.const_mul ‖u 0‖).add (e1.const_mul ‖w 0‖)
  have hwt : Tendsto w atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => ‖w 0‖ * Real.exp (μ * t))
      ((eventually_ge_atTop 0).mono fun t ht => ?_) (by simpa using e0.const_mul ‖w 0‖)
    have h : w t = w 0 * cexp (z₁ * t) := by
      rw [← hwsol t ht, mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero,
        mul_one]
    rw [h, norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) ht
  refine ⟨hu, ?_⟩
  have h := hwt.add (hu.const_mul z₂)
  rw [mul_zero, add_zero] at h
  exact h.congr fun t => sub_add_cancel _ _

end PhysicsMath.Mathematics

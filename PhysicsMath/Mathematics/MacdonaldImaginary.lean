module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.AsymptoticOscillation
public import PhysicsMath.Mathematics.LinearODEUnique

/-!
# Macdonald's function of imaginary order

`K(x) = ∫₀^∞ e^{-x cosh t} cos(st) dt` for `x > 0`, the modified Bessel function `K_{is}`. It
solves `K'' + K'/x + (s²/x² - 1) K = 0`, it and its derivative decay at infinity, it is positive
for large `x`, and near zero it oscillates in `ln x`: `K(x) = a cos(s ln x) + b sin(s ln x) +
o(1)` with `(a, b) ≠ (0, 0)`. No physical assumption is used.

## Main definitions
- `macdonaldIm`

## Main results
- `hasDerivAt_macdonaldIm`, `macdonaldIm_ode`
- `tendsto_macdonaldIm_atTop`, `tendsto_deriv_macdonaldIm_atTop`
- `eventually_macdonaldIm_pos`
- `exists_macdonaldIm_asymptotic`

## References
- NIST Digital Library of Mathematical Functions, §10.45
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `∫₀^∞ coshⁿt e^{-x cosh t} cos(st) dt`. -/
noncomputable def macdonaldMoment (s : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Ioi 0, cosh t ^ n * exp (-(x * cosh t)) * cos (s * t)

/-- Macdonald's function `K_{is}(x)` of imaginary order. -/
noncomputable def macdonaldIm (s x : ℝ) : ℝ :=
  macdonaldMoment s 0 x

variable {s x : ℝ}

private theorem le_cosh_self (t : ℝ) : t ≤ cosh t := by
  rcases le_total 0 t with h | h
  · exact (self_le_sinh_iff.2 h).trans (sinh_lt_cosh t).le
  · exact h.trans (cosh_pos t).le

private theorem pow_mul_exp_neg_le {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (n : ℕ) :
    c ^ n * exp (-(a * c)) ≤ n.factorial / a ^ n := by
  have h := pow_div_factorial_le_exp (a * c) (mul_nonneg ha.le hc) n
  rw [div_le_iff₀ (by positivity)] at h
  rw [le_div_iff₀ (by positivity), exp_neg]
  have e : c ^ n * (exp (a * c))⁻¹ * a ^ n = (a * c) ^ n / exp (a * c) := by
    rw [mul_pow, div_eq_mul_inv]
    ring
  rw [e, div_le_iff₀ (exp_pos _)]
  linarith

private theorem integrableOn_exp_neg_cosh {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => exp (-(a * cosh t))) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 ha) 0).mono'
    (by fun_prop) (Eventually.of_forall fun t => ?_)
  rw [norm_of_nonneg (exp_pos _).le, exp_le_exp, neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (le_cosh_self t) ha.le)

private theorem pow_cosh_mul_exp_le {y : ℝ} (hx : 0 < x) (hy : x / 2 ≤ y) (n : ℕ) (t : ℝ) :
    cosh t ^ n * exp (-(y * cosh t))
      ≤ n.factorial / (x / 4) ^ n * exp (-(x / 4 * cosh t)) := by
  have hc := (cosh_pos t).le
  have h1 : exp (-(y * cosh t)) ≤ exp (-(x / 4 * cosh t)) * exp (-(x / 4 * cosh t)) := by
    rw [← exp_add, exp_le_exp]
    have := mul_le_mul_of_nonneg_right hy hc
    linarith
  calc cosh t ^ n * exp (-(y * cosh t))
      ≤ cosh t ^ n * (exp (-(x / 4 * cosh t)) * exp (-(x / 4 * cosh t))) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hc n)
    _ = cosh t ^ n * exp (-(x / 4 * cosh t)) * exp (-(x / 4 * cosh t)) := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_mul_exp_neg_le (by positivity) hc n) (exp_pos _).le

private theorem norm_integrand_le {y : ℝ} (hx : 0 < x) (hy : x / 2 ≤ y) (n : ℕ) (t : ℝ) :
    ‖cosh t ^ n * exp (-(y * cosh t)) * cos (s * t)‖
      ≤ n.factorial / (x / 4) ^ n * exp (-(x / 4 * cosh t)) := by
  have h0 : 0 ≤ cosh t ^ n * exp (-(y * cosh t)) :=
    mul_nonneg (pow_nonneg (cosh_pos t).le n) (exp_pos _).le
  rw [norm_mul, norm_of_nonneg h0, norm_eq_abs]
  exact (mul_le_of_le_one_right h0 (abs_cos_le_one _)).trans (pow_cosh_mul_exp_le hx hy n t)

theorem integrableOn_macdonald (s : ℝ) (n : ℕ) (hx : 0 < x) :
    IntegrableOn (fun t => cosh t ^ n * exp (-(x * cosh t)) * cos (s * t)) (Ioi 0) :=
  ((integrableOn_exp_neg_cosh (div_pos hx four_pos)).const_mul _).mono' (by fun_prop)
    (Eventually.of_forall (norm_integrand_le hx (by linarith) n))

theorem hasDerivAt_macdonaldMoment (s : ℝ) (n : ℕ) (hx : 0 < x) :
    HasDerivAt (macdonaldMoment s n) (-macdonaldMoment s (n + 1) x) x := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun y t => cosh t ^ n * exp (-(y * cosh t)) * cos (s * t))
    (F' := fun y t => -(cosh t ^ (n + 1) * exp (-(y * cosh t)) * cos (s * t)))
    (bound := fun t => (n + 1).factorial / (x / 4) ^ (n + 1) * exp (-(x / 4 * cosh t)))
    (s := Ioi (x / 2)) (x₀ := x) (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun y => by fun_prop) (integrableOn_macdonald s n hx) (by fun_prop)
    (Eventually.of_forall fun t y hy => by
      rw [norm_neg]
      exact norm_integrand_le hx (le_of_lt hy) (n + 1) t)
    ((integrableOn_exp_neg_cosh (div_pos hx four_pos)).const_mul _)
    (Eventually.of_forall fun t y _ => by
      have h := (((hasDerivAt_id y).mul_const (cosh t)).neg.exp.const_mul (cosh t ^ n)).mul_const
        (cos (s * t))
      refine h.congr_deriv ?_
      simp only [id_eq, Pi.neg_apply]
      ring)
  refine h.2.congr_deriv ?_
  rw [integral_neg]
  rfl

theorem hasDerivAt_macdonaldIm (s : ℝ) (hx : 0 < x) :
    HasDerivAt (macdonaldIm s) (-macdonaldMoment s 1 x) x :=
  hasDerivAt_macdonaldMoment s 0 hx

/-- The integral identity behind the differential equation. -/
private theorem moment_identity (s : ℝ) (hx : 0 < x) :
    x ^ 2 * (macdonaldMoment s 2 x - macdonaldMoment s 0 x) - x * macdonaldMoment s 1 x
      + s ^ 2 * macdonaldMoment s 0 x = 0 := by
  set F : ℝ → ℝ := fun t => -(x * sinh t * exp (-(x * cosh t)) * cos (s * t))
    + s * (exp (-(x * cosh t)) * sin (s * t)) with hF
  set G : ℝ → ℝ := fun t =>
    x ^ 2 * (cosh t ^ 2 * exp (-(x * cosh t)) * cos (s * t)
      - cosh t ^ 0 * exp (-(x * cosh t)) * cos (s * t))
    - x * (cosh t ^ 1 * exp (-(x * cosh t)) * cos (s * t))
    + s ^ 2 * (cosh t ^ 0 * exp (-(x * cosh t)) * cos (s * t)) with hG
  have i0 := integrableOn_macdonald s 0 hx
  have i1 := integrableOn_macdonald s 1 hx
  have i2 := integrableOn_macdonald s 2 hx
  have iG : IntegrableOn G (Ioi 0) :=
    (((i2.sub i0).const_mul _).sub (i1.const_mul _)).add (i0.const_mul _)
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (G t) t := by
    intro t _
    have he : HasDerivAt (fun t => exp (-(x * cosh t)))
        (exp (-(x * cosh t)) * -(x * sinh t)) t := ((hasDerivAt_cosh t).const_mul x).neg.exp
    have hst : HasDerivAt (fun t => s * t) s t := by
      simpa using (hasDerivAt_id t).const_mul s
    have h := (((((hasDerivAt_sinh t).const_mul x).mul he).mul hst.cos).neg).add
      ((he.mul hst.sin).const_mul s)
    refine h.congr_deriv ?_
    simp only [hG, Pi.mul_apply]
    linear_combination (x ^ 2 * exp (-(x * cosh t)) * cos (s * t)) * sinh_sq t
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hb : Tendsto (fun t => (x * (1 / (x / 2)) + |s|) * exp (-(x / 2 * cosh t))) atTop
        (𝓝 0) := by
      have hc : Tendsto cosh atTop atTop :=
        tendsto_atTop_mono le_cosh_self tendsto_id
      have h := (tendsto_exp_atBot.comp ((hc.const_mul_atTop (div_pos hx two_pos)
        ).const_mul_atTop_of_neg (neg_lt_zero.2 one_pos))).const_mul (x * (1 / (x / 2)) + |s|)
      rw [mul_zero] at h
      refine h.congr fun t => ?_
      simp only [Function.comp_apply, neg_mul, one_mul]
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hsh : 0 ≤ sinh t := sinh_nonneg_iff.2 ht
    have hshc : sinh t ≤ cosh t := (sinh_lt_cosh t).le
    have hsplit : exp (-(x * cosh t)) = exp (-(x / 2 * cosh t)) * exp (-(x / 2 * cosh t)) := by
      rw [← exp_add]
      ring_nf
    have h1 : cosh t * exp (-(x / 2 * cosh t)) ≤ 1 / (x / 2) := by
      simpa using pow_mul_exp_neg_le (div_pos hx two_pos) (cosh_pos t).le 1
    have h2 : exp (-(x * cosh t)) ≤ exp (-(x / 2 * cosh t)) := by
      rw [exp_le_exp]
      nlinarith [cosh_pos t]
    have h3 : sinh t * exp (-(x * cosh t)) ≤ 1 / (x / 2) * exp (-(x / 2 * cosh t)) := by
      rw [hsplit, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hshc (exp_pos _).le).trans h1) (exp_pos _).le
    have a1 : ‖-(x * sinh t * exp (-(x * cosh t)) * cos (s * t))‖
        ≤ x * (1 / (x / 2)) * exp (-(x / 2 * cosh t)) := by
      rw [norm_neg, norm_mul, norm_of_nonneg (by positivity), norm_eq_abs]
      refine (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 hx.le
    have a2 : ‖s * (exp (-(x * cosh t)) * sin (s * t))‖ ≤ |s| * exp (-(x / 2 * cosh t)) := by
      rw [norm_mul, norm_mul, norm_of_nonneg (exp_pos _).le, norm_eq_abs, norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)).trans h2
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add a1 a2)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd iG hlim
  have h0 : F 0 = 0 := by simp [hF]
  rw [h0, sub_zero] at h
  have e : ∫ t in Ioi 0, G t
      = x ^ 2 * (macdonaldMoment s 2 x - macdonaldMoment s 0 x) - x * macdonaldMoment s 1 x
        + s ^ 2 * macdonaldMoment s 0 x := by
    have j1 : IntegrableOn (fun t => x ^ 2 * (cosh t ^ 2 * exp (-(x * cosh t)) * cos (s * t)
        - cosh t ^ 0 * exp (-(x * cosh t)) * cos (s * t))) (Ioi 0) := (i2.sub i0).const_mul _
    have j2 : IntegrableOn (fun t => x * (cosh t ^ 1 * exp (-(x * cosh t)) * cos (s * t)))
        (Ioi 0) := i1.const_mul _
    have j3 : IntegrableOn (fun t => s ^ 2 * (cosh t ^ 0 * exp (-(x * cosh t)) * cos (s * t)))
        (Ioi 0) := i0.const_mul _
    have j12 : IntegrableOn (fun t => x ^ 2 * (cosh t ^ 2 * exp (-(x * cosh t)) * cos (s * t)
        - cosh t ^ 0 * exp (-(x * cosh t)) * cos (s * t))
        - x * (cosh t ^ 1 * exp (-(x * cosh t)) * cos (s * t))) (Ioi 0) := j1.sub j2
    simp only [hG]
    rw [integral_add j12 j3, integral_sub j1 j2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_sub i2 i0]
    rfl
  rwa [e] at h

/-- **Bessel's modified equation** `K'' + K'/x + (s²/x² - 1) K = 0`, with `K' = -M₁` and
`K'' = M₂`. -/
theorem macdonaldIm_ode (s : ℝ) (hx : 0 < x) :
    macdonaldMoment s 2 x + -macdonaldMoment s 1 x / x
      + (s ^ 2 / x ^ 2 - 1) * macdonaldIm s x = 0 := by
  have h := moment_identity s hx
  have hx0 := hx.ne'
  unfold macdonaldIm
  field_simp
  linear_combination h

theorem norm_macdonaldMoment_le (s : ℝ) (n : ℕ) (hx : 1 ≤ x) :
    ‖macdonaldMoment s n x‖
      ≤ (∫ t in Ioi 0, cosh t ^ n * exp (-(1 * cosh t))) * exp (-(x - 1)) := by
  have i : IntegrableOn (fun t => cosh t ^ n * exp (-(1 * cosh t))) (Ioi 0) := by
    refine (integrableOn_macdonald 0 n one_pos).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [zero_mul, cos_zero, mul_one]
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (i.mul_const _) (Eventually.of_forall fun t => ?_)
  have h0 : 0 ≤ cosh t ^ n * exp (-(x * cosh t)) :=
    mul_nonneg (pow_nonneg (cosh_pos t).le n) (exp_pos _).le
  rw [norm_mul, norm_of_nonneg h0, norm_eq_abs]
  refine (mul_le_of_le_one_right h0 (abs_cos_le_one _)).trans ?_
  rw [mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (pow_nonneg (cosh_pos t).le n)
  nlinarith [one_le_cosh t]

theorem tendsto_macdonaldMoment_atTop (s : ℝ) (n : ℕ) :
    Tendsto (macdonaldMoment s n) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => (∫ t in Ioi 0, cosh t ^ n * exp (-(1 * cosh t)))
      * exp (-(x - 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ (-1) tendsto_id
    have h2 := (tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul
      (∫ t in Ioi 0, cosh t ^ n * exp (-(1 * cosh t)))
    rwa [mul_zero] at h2
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop 1] with x hx
  exact norm_macdonaldMoment_le s n hx

theorem tendsto_macdonaldIm_atTop (s : ℝ) : Tendsto (macdonaldIm s) atTop (𝓝 0) :=
  tendsto_macdonaldMoment_atTop s 0

/-- `K_{is}(x)` is positive for large `x`. -/
theorem eventually_macdonaldIm_pos (hs : 0 < s) : ∀ᶠ x in atTop, 0 < macdonaldIm s x := by
  set δ := π / (3 * s) with hδ
  have hδ0 : 0 < δ := div_pos pi_pos (by positivity)
  set c₁ := cosh (δ / 2) with hc₁
  set c₂ := cosh δ with hc₂
  have hc : c₁ < c₂ := by
    rw [hc₁, hc₂, cosh_lt_cosh, abs_of_pos (half_pos hδ0), abs_of_pos hδ0]
    exact half_lt_self hδ0
  set I := ∫ t in Ioi 0, exp (-(1 * cosh t)) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => (exp_pos _).le
  have hbig : ∀ᶠ x in atTop, 4 * I * exp c₂ / δ < exp ((c₂ - c₁) * x) :=
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.2 hc))).eventually_gt_atTop _
  filter_upwards [hbig, eventually_ge_atTop 1] with x hx hx1
  have hx0 : 0 < x := one_pos.trans_le hx1
  have i := integrableOn_macdonald s 0 hx0
  simp only [pow_zero, one_mul] at i
  have split : macdonaldIm s x = (∫ t in Ioc 0 δ, exp (-(x * cosh t)) * cos (s * t))
      + ∫ t in Ioi δ, exp (-(x * cosh t)) * cos (s * t) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (i.mono_set Ioc_subset_Ioi_self) (i.mono_set (Ioi_subset_Ioi hδ0.le)),
      Ioc_union_Ioi_eq_Ioi hδ0.le]
    simp only [macdonaldIm, macdonaldMoment, pow_zero, one_mul]
  have hcos : ∀ t ∈ Ioc 0 δ, 1 / 2 ≤ cos (s * t) := by
    intro t ht
    have h1 : s * t ≤ π / 3 := by
      have h := mul_le_mul_of_nonneg_left ht.2 hs.le
      have e : s * δ = π / 3 := by
        rw [hδ]
        field_simp
      linarith
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hs.le ht.1.le)
      (by linarith [pi_pos]) h1
  have low : δ / 4 * exp (-(x * c₁)) ≤ ∫ t in Ioc 0 δ, exp (-(x * cosh t)) * cos (s * t) := by
    have h1 : ∫ _ in Ioc 0 (δ / 2), 1 / 2 * exp (-(x * c₁))
        ≤ ∫ t in Ioc 0 (δ / 2), exp (-(x * cosh t)) * cos (s * t) := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (i.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => ?_
      have htm : t ∈ Ioc 0 δ := ⟨ht.1, ht.2.trans (by linarith)⟩
      rw [mul_comm]
      refine mul_le_mul (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hx0.le)))
        (hcos t htm) (by norm_num) (exp_pos _).le
      rw [hc₁, cosh_le_cosh, abs_of_pos ht.1, abs_of_pos (half_pos hδ0)]
      exact ht.2
    have h2 : ∫ t in Ioc 0 (δ / 2), exp (-(x * cosh t)) * cos (s * t)
        ≤ ∫ t in Ioc 0 δ, exp (-(x * cosh t)) * cos (s * t) := by
      refine setIntegral_mono_set (i.mono_set Ioc_subset_Ioi_self) ?_
        (Eventually.of_forall fun _ ht => Ioc_subset_Ioc_right (by linarith) ht)
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
      exact mul_nonneg (exp_pos _).le (le_trans (by norm_num) (hcos t ht))
    rw [setIntegral_const, volume_real_Ioc_of_le (by linarith), sub_zero, smul_eq_mul] at h1
    calc δ / 4 * exp (-(x * c₁)) = δ / 2 * (1 / 2 * exp (-(x * c₁))) := by ring
      _ ≤ _ := h1.trans h2
  have high : ‖∫ t in Ioi δ, exp (-(x * cosh t)) * cos (s * t)‖
      ≤ I * exp (-((x - 1) * c₂)) := by
    have i1 := integrableOn_exp_neg_cosh one_pos
    have h1 : ‖∫ t in Ioi δ, exp (-(x * cosh t)) * cos (s * t)‖
        ≤ ∫ t in Ioi δ, exp (-(1 * cosh t)) * exp (-((x - 1) * c₂)) := by
      refine norm_integral_le_of_norm_le ((i1.mono_set (Ioi_subset_Ioi hδ0.le)).mul_const _) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      rw [norm_mul, norm_of_nonneg (exp_pos _).le, norm_eq_abs]
      refine (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans ?_
      rw [← exp_add, exp_le_exp]
      have h2 : c₂ ≤ cosh t := by
        rw [hc₂, cosh_le_cosh, abs_of_pos hδ0, abs_of_pos (hδ0.trans ht)]
        exact le_of_lt ht
      nlinarith
    rw [integral_mul_const] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    refine setIntegral_mono_set i1 (Eventually.of_forall fun _ => (exp_pos _).le)
      (Eventually.of_forall fun _ ht => Ioi_subset_Ioi hδ0.le ht)
  have key : I * exp (-((x - 1) * c₂)) < δ / 4 * exp (-(x * c₁)) := by
    have e1 : exp (-((x - 1) * c₂)) = exp c₂ * exp (-(x * c₂)) := by
      rw [← exp_add]
      ring_nf
    have e2 : exp (-(x * c₁)) = exp ((c₂ - c₁) * x) * exp (-(x * c₂)) := by
      rw [← exp_add]
      ring_nf
    rw [e1, e2, ← mul_assoc, ← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ (exp_pos _)
    rw [div_lt_iff₀ hδ0] at hx
    linarith
  have := neg_le_of_abs_le ((norm_eq_abs _).symm.trans_le high)
  rw [split]
  linarith

/-- **Near zero `K_{is}` oscillates in `ln x`**: `K(x) = a cos(s ln x) + b sin(s ln x) + o(1)`,
and not both of `a`, `b` vanish. -/
theorem exists_macdonaldIm_asymptotic (hs : 0 < s) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Tendsto
      (fun x => macdonaldIm s x - (a * cos (s * log x) + b * sin (s * log x))) (𝓝[>] 0)
      (𝓝 0) := by
  set X : ℝ → ℝ := fun τ => exp (τ / s) with hX
  set w : ℝ → ℂ := fun τ => (macdonaldIm s (X τ) : ℂ) with hw
  set v : ℝ → ℂ := fun τ => ((-macdonaldMoment s 1 (X τ) * (X τ / s) : ℝ) : ℂ) with hv
  set q : ℝ → ℝ := fun τ => X τ ^ 2 / s ^ 2 with hq
  have hXd : ∀ τ, HasDerivAt X (X τ / s) τ := fun τ => by
    refine ((hasDerivAt_id τ).div_const s).exp.congr_deriv ?_
    simp only [hX, id_eq]
    ring
  have hw' : ∀ τ, HasDerivAt w (v τ) τ := fun τ =>
    (((hasDerivAt_macdonaldIm s (exp_pos (τ / s))).comp τ (hXd τ))).ofReal_comp
  have hv' : ∀ τ, HasDerivAt v (-(1 - q τ) • w τ) τ := fun τ => by
    have hx : 0 < X τ := exp_pos (τ / s)
    have h1 := (((hasDerivAt_macdonaldMoment s 1 hx).comp τ (hXd τ)).neg.mul
      ((hXd τ).div_const s)).ofReal_comp
    refine h1.congr_deriv ?_
    simp only [hw, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_inj, Pi.neg_apply,
      Function.comp_apply, hq]
    have h := macdonaldIm_ode s hx
    have h0 := hx.ne'
    have hs0 := hs.ne'
    have e : macdonaldMoment s 2 (X τ) = macdonaldMoment s 1 (X τ) / X τ
        - (s ^ 2 / X τ ^ 2 - 1) * macdonaldIm s (X τ) := by
      rw [neg_div] at h
      linear_combination h
    rw [e]
    field_simp
    ring
  have hsol : IsOscillatorSolutionOn (fun τ => 1 - q τ) (Iio 0) w v :=
    ⟨fun τ _ => hw' τ, fun τ _ => hv' τ⟩
  have hXc : Continuous X := Real.continuous_exp.comp (continuous_id.div_const s)
  have hqc : Continuous q := (hXc.pow 2).div_const _
  have hqi : IntegrableOn q (Iic (-1)) := by
    have h := (integrableOn_exp_mul_Iic (a := 2 / s) (div_pos two_pos hs) (-1)).div_const (s ^ 2)
    refine IntegrableOn.congr_fun h (fun τ _ => ?_) measurableSet_Iic
    simp only [hq, hX, ← exp_natCast_mul]
    ring_nf
  obtain ⟨A, B, hA, -⟩ := exists_asymptotic_form hsol hqc.continuousOn hqi
  set a := A.re + B.re with ha
  set b := A.im - B.im with hb
  -- the real part of the asymptotic form
  have real : Tendsto (fun τ => macdonaldIm s (X τ) - (a * cos τ + b * sin τ)) atBot (𝓝 0) := by
    have h := (Complex.continuous_re.tendsto 0).comp hA
    rw [Complex.zero_re] at h
    refine h.congr fun τ => ?_
    have e1 : Complex.exp (-(Complex.I * τ)) = Complex.exp (((-τ : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring_nf
    have e2 : Complex.exp (Complex.I * τ) = Complex.exp ((τ : ℂ) * Complex.I) := by
      rw [mul_comm]
    simp only [Function.comp_apply, hw, e1, e2, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_neg,
      sin_neg, ha, hb]
    ring
  refine ⟨a, b, ?_, ?_⟩
  · by_contra h
    rw [not_or, not_not, not_not] at h
    have h0 : Tendsto (fun τ => w τ - (fun _ => (0 : ℂ)) τ) atBot (𝓝 0) := by
      have h1 := (Complex.continuous_ofReal.tendsto 0).comp real
      rw [Complex.ofReal_zero] at h1
      refine h1.congr fun τ => ?_
      simp [hw, h.1, h.2]
    have zero : IsOscillatorSolutionOn (fun τ => 1 - q τ) (Iio 0) (fun _ => (0 : ℂ))
        (fun _ => 0) :=
      ⟨fun τ _ => hasDerivAt_const τ _, fun τ _ => by
        simpa using hasDerivAt_const τ (0 : ℂ)⟩
    obtain ⟨e1, e2⟩ := eqOn_of_asymptotic_form hsol zero hqc.continuousOn hqi h0
    -- uniqueness on the whole line
    set M : ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := fun τ =>
      (ContinuousLinearMap.snd ℝ ℂ ℂ).prod (-(1 - q τ) • ContinuousLinearMap.fst ℝ ℂ ℂ)
      with hM
    have hMc : Continuous M := by
      have e : M = fun τ => (ContinuousLinearMap.inl ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
          + (-(1 - q τ)) • (ContinuousLinearMap.inr ℝ ℂ ℂ).comp
            (ContinuousLinearMap.fst ℝ ℂ ℂ) := by
        funext τ
        refine ContinuousLinearMap.ext fun p => ?_
        simp [hM]
      rw [e]
      exact continuous_const.add ((continuous_const.sub hqc).neg.smul continuous_const)
    have hY : ∀ τ, HasDerivAt (fun τ => (w (τ - 1), v (τ - 1)))
        (M (τ - 1) (w (τ - 1), v (τ - 1))) τ := fun τ =>
      ((hw' (τ - 1)).comp_sub_const τ 1).prodMk ((hv' (τ - 1)).comp_sub_const τ 1)
    have hZ : ∀ τ, HasDerivAt (fun _ : ℝ => (0 : ℂ × ℂ)) (M (τ - 1) 0) τ := fun τ => by
      rw [map_zero]
      exact hasDerivAt_const τ _
    have all := eq_of_hasDerivAt_linear (A := fun τ => M (τ - 1))
      (hMc.comp (continuous_id.sub continuous_const)) hY hZ (by
        have hm : (0 : ℝ) - 1 ∈ Iio (0 : ℝ) := by norm_num
        exact Prod.ext (e1 hm) (e2 hm))
    obtain ⟨x, hpos, hx⟩ := ((eventually_macdonaldIm_pos hs).and (eventually_gt_atTop 0)).exists
    have h1 := congrArg Prod.fst (congrFun all (s * log x + 1))
    have e3 : X (s * log x + 1 - 1) = x := by
      simp only [hX]
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hs.ne', exp_log hx]
    simp only [hw, e3, Prod.fst_zero, Complex.ofReal_eq_zero] at h1
    exact hpos.ne' h1
  · have hlog : Tendsto (fun x => s * log x) (𝓝[>] 0) atBot :=
      tendsto_log_nhdsGT_zero.const_mul_atBot hs
    refine (real.comp hlog).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have e : X (s * log x) = x := by
      simp only [hX]
      rw [mul_div_cancel_left₀ _ hs.ne', exp_log hx]
    simp only [Function.comp_apply, e]

end PhysicsMath.Mathematics

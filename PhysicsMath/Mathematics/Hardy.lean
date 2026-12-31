module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Hardy's inequality in three dimensions

`∫ |f|²/‖x‖² ≤ 4 ∫ |∇f|²` for Schwartz functions `f` on `ℝ³`. It follows from
`0 ≤ ∫ |∇f + x f/(2(‖x‖² + ε²))|²` and an integration by parts, in the limit `ε → 0`. No physical
assumption is used.

## Main results
- `hardy_inequality`

## References
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* II, §X.2
-/

@[expose] public section

open MeasureTheory Filter SchwartzMap Topology
open scoped SchwartzMap LineDeriv ComplexConjugate ENNReal

namespace PhysicsMath.Mathematics

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private noncomputable abbrev e (i : Fin 3) : ℝ³ := EuclideanSpace.single i 1

private theorem sum_sq (x : ℝ³) : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

private theorem integrable_norm_sq (f : 𝓢(ℝ³, ℂ)) : Integrable fun x => ‖f x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp
    (f.memLp 2 two_ne_zero volume)

section Soft

variable {ε : ℝ}

/-! The vector field `x/(2 (‖x‖² + ε²))`, its components and their derivatives. -/

private noncomputable def softField (ε : ℝ) (i : Fin 3) (x : ℝ³) : ℝ :=
  x i / (2 * (‖x‖ ^ 2 + ε ^ 2))

private noncomputable def softFieldDeriv (ε : ℝ) (i : Fin 3) (x : ℝ³) : ℝ :=
  1 / (2 * (‖x‖ ^ 2 + ε ^ 2)) - x i ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2

private theorem soft_pos (hε : 0 < ε) (x : ℝ³) : 0 < ‖x‖ ^ 2 + ε ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hε 2)

private theorem continuous_soft (ε : ℝ) : Continuous fun x : ℝ³ => ‖x‖ ^ 2 + ε ^ 2 :=
  (continuous_norm.pow 2).add continuous_const

private theorem abs_apply_le_norm (x : ℝ³) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  rwa [Real.norm_eq_abs] at this

private theorem continuous_softField (hε : 0 < ε) (i : Fin 3) : Continuous (softField ε i) :=
  (PiLp.continuous_apply 2 _ i).div (continuous_const.mul (continuous_soft ε)) fun x =>
    (mul_pos two_pos (soft_pos hε x)).ne'

private theorem continuous_softFieldDeriv (hε : 0 < ε) (i : Fin 3) :
    Continuous (softFieldDeriv ε i) :=
  (continuous_const.div (continuous_const.mul (continuous_soft ε)) fun x =>
    (mul_pos two_pos (soft_pos hε x)).ne').sub
      (((PiLp.continuous_apply 2 _ i).pow 2).div ((continuous_soft ε).pow 2) fun x =>
        pow_ne_zero 2 (soft_pos hε x).ne')

private theorem norm_softField_le (hε : 0 < ε) (i : Fin 3) (x : ℝ³) :
    ‖softField ε i x‖ ≤ 1 / (4 * ε) := by
  have hρ := soft_pos hε x
  have h1 : 4 * ε * |x i| ≤ 2 * (‖x‖ ^ 2 + ε ^ 2) := by
    have h2 := mul_le_mul_of_nonneg_left (abs_apply_le_norm x i) hε.le
    have h3 := sq_nonneg (‖x‖ - ε)
    nlinarith
  rw [softField, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos two_pos hρ),
    div_le_div_iff₀ (mul_pos two_pos hρ) (by positivity)]
  linarith

private theorem norm_softFieldDeriv_le (hε : 0 < ε) (i : Fin 3) (x : ℝ³) :
    ‖softFieldDeriv ε i x‖ ≤ 2 / ε ^ 2 := by
  have hρ := soft_pos hε x
  have hρε : ε ^ 2 ≤ ‖x‖ ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
  have h1 : 1 / (2 * (‖x‖ ^ 2 + ε ^ 2)) ≤ 1 / ε ^ 2 := by
    refine one_div_le_one_div_of_le (pow_pos hε 2) ?_
    linarith
  have h2 : x i ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 ≤ 1 / ε ^ 2 := by
    have h3 : x i ^ 2 ≤ ‖x‖ ^ 2 + ε ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_norm x i) 2
      rw [sq_abs] at this
      exact this.trans (le_add_of_nonneg_right (sq_nonneg _))
    rw [div_le_div_iff₀ (pow_pos hρ 2) (pow_pos hε 2), one_mul, sq (‖x‖ ^ 2 + ε ^ 2)]
    exact mul_le_mul h3 hρε (sq_nonneg _) hρ.le
  have p1 : 0 ≤ 1 / (2 * (‖x‖ ^ 2 + ε ^ 2)) := by positivity
  have p2 : 0 ≤ x i ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 := by positivity
  rw [softFieldDeriv, Real.norm_eq_abs, abs_le, show 2 / ε ^ 2 = 1 / ε ^ 2 + 1 / ε ^ 2 by ring]
  constructor <;> linarith

private theorem hasLineDerivAt_softField (hε : 0 < ε) (i : Fin 3) (x : ℝ³) :
    HasLineDerivAt ℝ (softField ε i) (softFieldDeriv ε i x) x (e i) := by
  have hρ := (soft_pos hε x).ne'
  have h0 : x + (0 : ℝ) • e i = x := by simp
  have hxi : HasDerivAt (fun t : ℝ => (x + t • e i) i) 1 0 := by
    have c : (fun t : ℝ => (x + t • e i) i) = fun t => x i + t := by
      funext t
      simp
    rw [c]
    exact (hasDerivAt_id (0 : ℝ)).const_add (x i)
  have hn : HasLineDerivAt ℝ (fun y : ℝ³ => ‖y‖ ^ 2) (2 * x i) x (e i) := by
    have := (hasFDerivAt_id x).norm_sq.hasLineDerivAt (e i)
    refine this.congr_deriv ?_
    simp [EuclideanSpace.inner_single_right]
  rw [HasLineDerivAt] at hn ⊢
  have h1 := hxi.div ((hn.add_const (ε ^ 2)).const_mul 2)
    (by rw [h0]; exact (mul_pos two_pos (soft_pos hε x)).ne')
  rw [h0] at h1
  refine h1.congr_deriv ?_
  simp only [softFieldDeriv]
  field_simp

private theorem integrable_softField_sq_mul (hε : 0 < ε) (f : 𝓢(ℝ³, ℂ)) (i : Fin 3) :
    Integrable fun x => softField ε i x ^ 2 * ‖f x‖ ^ 2 :=
  (integrable_norm_sq f).bdd_mul (c := (1 / (4 * ε)) ^ 2)
    ((continuous_softField hε i).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_softField_le hε i x) 2)

private theorem integrable_softFieldDeriv_mul (hε : 0 < ε) (f : 𝓢(ℝ³, ℂ)) (i : Fin 3) :
    Integrable fun x => softFieldDeriv ε i x * ‖f x‖ ^ 2 :=
  (integrable_norm_sq f).bdd_mul (continuous_softFieldDeriv hε i).aestronglyMeasurable
    (Eventually.of_forall (norm_softFieldDeriv_le hε i))

/-- Completing the square and integrating by parts in the direction `i`. -/
private theorem soft_direction (hε : 0 < ε) (f : 𝓢(ℝ³, ℂ)) (i : Fin 3) :
    0 ≤ (∫ x, ‖(∂_{e i} f : 𝓢(ℝ³, ℂ)) x‖ ^ 2)
      + (∫ x, softField ε i x ^ 2 * ‖f x‖ ^ 2) - ∫ x, softFieldDeriv ε i x * ‖f x‖ ^ 2 := by
  set g : 𝓢(ℝ³, ℂ) := ∂_{e i} f with hg
  set d : ℝ³ → ℝ := fun x => 2 * (conj (f x) * g x).re with hd
  have hf2 := integrable_norm_sq f
  have hdi : Integrable d := by
    have h : Integrable fun x => conj (f x) * g x := by
      refine (f.integrable.norm.mul_const ‖g.toBoundedContinuousFunction‖).mono'
        ((Complex.continuous_conj.comp f.continuous).mul g.continuous).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (g.toBoundedContinuousFunction.norm_coe_le_norm x)
        (norm_nonneg _)
    exact h.re.const_mul 2
  have hu := (continuous_softField hε i).aestronglyMeasurable (μ := volume)
  have hud : Integrable fun x => softField ε i x * d x :=
    hdi.bdd_mul hu (Eventually.of_forall (norm_softField_le hε i))
  have huf : Integrable fun x => softField ε i x * ‖f x‖ ^ 2 :=
    hf2.bdd_mul hu (Eventually.of_forall (norm_softField_le hε i))
  have huuf := integrable_softField_sq_mul hε f i
  have hibp : ∫ x, softField ε i x * d x = -∫ x, softFieldDeriv ε i x * ‖f x‖ ^ 2 := by
    have hf' : ∀ x, HasLineDerivAt ℝ (fun y => ‖f y‖ ^ 2) (d x) x (e i) := by
      intro x
      have h := (f.differentiableAt (x := x)).hasFDerivAt.hasLineDerivAt (e i)
      rw [HasLineDerivAt] at h ⊢
      have h2 := h.norm_sq
      simp only [zero_smul, add_zero] at h2
      refine h2.congr_deriv ?_
      simp only [hd, hg]
      rw [Complex.inner, lineDerivOp_apply_eq_fderiv, mul_comm (conj _)]
    exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ) (v := e i)
      (f := softField ε i) (f' := softFieldDeriv ε i) (g := fun x => ‖f x‖ ^ 2) (g' := d)
      (integrable_softFieldDeriv_mul hε f i) hud huf
      (fun x _ => hasLineDerivAt_softField hε i x) (fun x _ => hf' x)
  have hexp : ∀ x, ‖g x + (softField ε i x : ℂ) * f x‖ ^ 2
      = ‖g x‖ ^ 2 + softField ε i x ^ 2 * ‖f x‖ ^ 2 + softField ε i x * d x := by
    intro x
    simp only [hd, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have h1 := integrable_norm_sq g
  have h0 : 0 ≤ ∫ x, ‖g x + (softField ε i x : ℂ) * f x‖ ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have h12 : Integrable fun x => ‖g x‖ ^ 2 + softField ε i x ^ 2 * ‖f x‖ ^ 2 := h1.add huuf
  simp_rw [hexp] at h0
  rw [integral_add h12 hud, integral_add h1 huuf, hibp] at h0
  linarith

/-- The inequality with `‖x‖² + ε²` in place of `‖x‖²`. -/
private theorem soft_hardy (f : 𝓢(ℝ³, ℂ)) (hε : 0 < ε) :
    Integrable (fun x => ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * ‖f x‖ ^ 2) ∧
      ∫ x, ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * ‖f x‖ ^ 2
        ≤ 4 * ∑ i, ∫ x, ‖(∂_{e i} f : 𝓢(ℝ³, ℂ)) x‖ ^ 2 := by
  -- the sum over the three directions
  have key : ∀ x, ∑ i, (softFieldDeriv ε i x * ‖f x‖ ^ 2 - softField ε i x ^ 2 * ‖f x‖ ^ 2)
      = 1 / 4 * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * ‖f x‖ ^ 2)
        + 3 * ε ^ 2 / (2 * (‖x‖ ^ 2 + ε ^ 2) ^ 2) * ‖f x‖ ^ 2 := by
    intro x
    have := (soft_pos hε x).ne'
    have s := sum_sq x
    rw [Fin.sum_univ_three] at s ⊢
    simp only [softField, softFieldDeriv]
    rw [← s] at this ⊢
    field_simp
    ring
  have target : Integrable fun x => ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * ‖f x‖ ^ 2 := by
    refine (integrable_norm_sq f).bdd_mul (c := 1 / ε ^ 2)
      ((continuous_norm.pow 2).div ((continuous_soft ε).pow 2)
        fun x => pow_ne_zero 2 (soft_pos hε x).ne').aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have h0 := soft_pos hε x
    rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (pow_pos h0 2) (pow_pos hε 2),
      one_mul, sq (‖x‖ ^ 2 + ε ^ 2)]
    exact mul_le_mul (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_left (sq_nonneg _))
      (sq_nonneg _) h0.le
  refine ⟨target, ?_⟩
  have hvf := integrable_softFieldDeriv_mul hε f
  have huuf := integrable_softField_sq_mul hε f
  have hsub : ∀ i, Integrable fun x =>
      softFieldDeriv ε i x * ‖f x‖ ^ 2 - softField ε i x ^ 2 * ‖f x‖ ^ 2 :=
    fun i => (hvf i).sub (huuf i)
  have lower : 1 / 4 * ∫ x, ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * ‖f x‖ ^ 2
      ≤ ∫ x, ∑ i, (softFieldDeriv ε i x * ‖f x‖ ^ 2 - softField ε i x ^ 2 * ‖f x‖ ^ 2) := by
    rw [← integral_const_mul]
    refine integral_mono (target.const_mul _) (integrable_finsetSum _ fun i _ => hsub i)
      fun x => ?_
    rw [key]
    exact le_add_of_nonneg_right (by positivity)
  have upper : ∫ x, ∑ i, (softFieldDeriv ε i x * ‖f x‖ ^ 2 - softField ε i x ^ 2 * ‖f x‖ ^ 2)
      ≤ ∑ i, ∫ x, ‖(∂_{e i} f : 𝓢(ℝ³, ℂ)) x‖ ^ 2 := by
    rw [integral_finsetSum _ fun i _ => hsub i]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_sub (hvf i) (huuf i)]
    linarith [soft_direction hε f i]
  linarith

end Soft

/-- **Hardy's inequality** in three dimensions. -/
theorem hardy_inequality (f : 𝓢(ℝ³, ℂ)) :
    Integrable (fun x : ℝ³ => ‖f x‖ ^ 2 / ‖x‖ ^ 2) ∧
      ∫ x : ℝ³, ‖f x‖ ^ 2 / ‖x‖ ^ 2
        ≤ 4 * ∑ i : Fin 3, ∫ x, ‖(∂_{EuclideanSpace.single i (1 : ℝ)} f : 𝓢(ℝ³, ℂ)) x‖ ^ 2 := by
  set B := 4 * ∑ i : Fin 3, ∫ x, ‖(∂_{e i} f : 𝓢(ℝ³, ℂ)) x‖ ^ 2 with hB
  have hB0 : 0 ≤ B := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _)
  set ε : ℕ → ℝ := fun n => 1 / (n + 1) with hε
  have ε0 : ∀ n, 0 < ε n := fun n => by positivity
  set F : ℕ → ℝ³ → ℝ := fun n x => ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε n ^ 2) ^ 2 * ‖f x‖ ^ 2 with hF
  set g : ℝ³ → ℝ := fun x => ‖f x‖ ^ 2 / ‖x‖ ^ 2 with hg
  have F0 : ∀ n x, 0 ≤ F n x := fun n x => by positivity
  have g0 : ∀ x, 0 ≤ g x := fun x => by positivity
  have lim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x)) := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hF, hg]
    have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have e0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h := ((tendsto_const_nhds (x := ‖x‖ ^ 2)).div
      (((e0.pow 2).const_add (‖x‖ ^ 2)).pow 2) (by
        rw [zero_pow two_ne_zero, add_zero]
        exact pow_ne_zero 2 (pow_ne_zero 2 hx0))).mul_const (‖f x‖ ^ 2)
    have v : ‖x‖ ^ 2 / (‖x‖ ^ 2 + 0 ^ 2) ^ 2 * ‖f x‖ ^ 2 = g x := by
      simp only [hg]
      field_simp
      ring
    rw [v] at h
    exact h
  have bound : ∀ n, ∫⁻ x, ENNReal.ofReal (F n x) ≤ ENNReal.ofReal B := fun n => by
    obtain ⟨hi, hle⟩ := soft_hardy f (ε0 n)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (F0 n))]
    exact ENNReal.ofReal_le_ofReal hle
  have gm : AEStronglyMeasurable g volume :=
    ((f.continuous.norm.pow 2).measurable.div
      (continuous_norm.pow 2).measurable).aestronglyMeasurable
  have Fm : ∀ n, Measurable fun x => ENNReal.ofReal (F n x) := fun n =>
    ENNReal.measurable_ofReal.comp
      (((continuous_norm.pow 2).measurable.div
        (((continuous_norm.pow 2).add continuous_const).pow 2).measurable).mul
        (f.continuous.norm.pow 2).measurable)
  have fatou : ∫⁻ x, ENNReal.ofReal (g x) ≤ ENNReal.ofReal B := by
    have h1 : ∀ x, ENNReal.ofReal (g x)
        = liminf (fun n => ENNReal.ofReal (F n x)) atTop := fun x =>
      ((ENNReal.tendsto_ofReal (lim x)).liminf_eq).symm
    simp_rw [h1]
    refine (lintegral_liminf_le Fm).trans ?_
    exact liminf_le_of_le (h := fun c hc => by
      obtain ⟨n, hn⟩ := hc.exists
      exact hn.trans (bound n))
  have int : Integrable g := by
    refine ⟨gm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall g0)]
    exact fatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB0,
    ofReal_integral_eq_lintegral_ofReal int (Eventually.of_forall g0)]
  exact fatou

end PhysicsMath.Mathematics

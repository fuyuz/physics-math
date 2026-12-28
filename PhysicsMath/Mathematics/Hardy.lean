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

/-- The inequality with `‖x‖² + ε²` in place of `‖x‖²`. -/
private theorem soft_hardy (f : 𝓢(ℝ³, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * ‖f x‖ ^ 2) ∧
      ∫ x, ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * ‖f x‖ ^ 2
        ≤ 4 * ∑ i, ∫ x, ‖(∂_{e i} f : 𝓢(ℝ³, ℂ)) x‖ ^ 2 := by
  set ρ : ℝ³ → ℝ := fun x => ‖x‖ ^ 2 + ε ^ 2 with hρ
  have hρ0 : ∀ x, 0 < ρ x := fun x => add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hε 2)
  have hρc : Continuous ρ := (continuous_norm.pow 2).add continuous_const
  have hρε : ∀ x, ε ^ 2 ≤ ρ x := fun x => le_add_of_nonneg_left (sq_nonneg _)
  set u : Fin 3 → ℝ³ → ℝ := fun i x => x i / (2 * ρ x) with hu
  set v : Fin 3 → ℝ³ → ℝ := fun i x => 1 / (2 * ρ x) - x i ^ 2 / ρ x ^ 2 with hv
  set d : Fin 3 → ℝ³ → ℝ := fun i x => 2 * (conj (f x) * (∂_{e i} f : 𝓢(ℝ³, ℂ)) x).re with hd
  have coord : ∀ i (x : ℝ³), |x i| ≤ ‖x‖ := fun i x => by
    have := PiLp.norm_apply_le x i
    rwa [Real.norm_eq_abs] at this
  have huc : ∀ i, Continuous (u i) := fun i =>
    (PiLp.continuous_apply 2 _ i).div (continuous_const.mul hρc) fun x =>
      (mul_pos two_pos (hρ0 x)).ne'
  have hvc : ∀ i, Continuous (v i) := fun i =>
    (continuous_const.div (continuous_const.mul hρc) fun x => (mul_pos two_pos (hρ0 x)).ne').sub
      (((PiLp.continuous_apply 2 _ i).pow 2).div (hρc.pow 2) fun x =>
        pow_ne_zero 2 (hρ0 x).ne')
  have hu1 : ∀ i x, ‖u i x‖ ≤ 1 / (4 * ε) := fun i x => by
    have h1 : 4 * ε * |x i| ≤ 2 * ρ x := by
      have h2 := mul_le_mul_of_nonneg_left (coord i x) hε.le
      have h3 := sq_nonneg (‖x‖ - ε)
      simp only [hρ]
      nlinarith
    simp only [hu]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos two_pos (hρ0 x)),
      div_le_div_iff₀ (mul_pos two_pos (hρ0 x)) (by positivity)]
    linarith
  have hv1 : ∀ i x, ‖v i x‖ ≤ 2 / ε ^ 2 := fun i x => by
    have h1 : 1 / (2 * ρ x) ≤ 1 / ε ^ 2 := by
      refine one_div_le_one_div_of_le (pow_pos hε 2) ?_
      linarith [hρε x, (hρ0 x).le]
    have h2 : x i ^ 2 / ρ x ^ 2 ≤ 1 / ε ^ 2 := by
      have h3 : x i ^ 2 ≤ ρ x := by
        have := pow_le_pow_left₀ (abs_nonneg _) (coord i x) 2
        rw [sq_abs] at this
        exact this.trans (le_add_of_nonneg_right (sq_nonneg _))
      rw [div_le_div_iff₀ (pow_pos (hρ0 x) 2) (pow_pos hε 2), one_mul, sq (ρ x)]
      exact mul_le_mul h3 (hρε x) (sq_nonneg _) (hρ0 x).le
    have p1 : 0 ≤ 1 / (2 * ρ x) := by
      have := hρ0 x
      positivity
    have p2 : 0 ≤ x i ^ 2 / ρ x ^ 2 := by positivity
    simp only [hv]
    rw [Real.norm_eq_abs, abs_le, show 2 / ε ^ 2 = 1 / ε ^ 2 + 1 / ε ^ 2 by ring]
    constructor <;> linarith
  have hf2 := integrable_norm_sq f
  have hdi : ∀ i, Integrable (d i) := fun i => by
    have h : Integrable fun x => conj (f x) * (∂_{e i} f : 𝓢(ℝ³, ℂ)) x := by
      obtain ⟨B, hB⟩ : ∃ B, ∀ x, ‖(∂_{e i} f : 𝓢(ℝ³, ℂ)) x‖ ≤ B :=
        ⟨‖(∂_{e i} f : 𝓢(ℝ³, ℂ)).toBoundedContinuousFunction‖,
          (∂_{e i} f : 𝓢(ℝ³, ℂ)).toBoundedContinuousFunction.norm_coe_le_norm⟩
      refine (f.integrable.norm.mul_const B).mono'
        ((Complex.continuous_conj.comp f.continuous).mul
          (∂_{e i} f : 𝓢(ℝ³, ℂ)).continuous).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)
    exact h.re.const_mul 2
  have hud : ∀ i, Integrable fun x => u i x * d i x := fun i =>
    (hdi i).bdd_mul (huc i).aestronglyMeasurable (Eventually.of_forall (hu1 i))
  have hvf : ∀ i, Integrable fun x => v i x * ‖f x‖ ^ 2 := fun i =>
    hf2.bdd_mul (hvc i).aestronglyMeasurable (Eventually.of_forall (hv1 i))
  have huf : ∀ i, Integrable fun x => u i x * ‖f x‖ ^ 2 := fun i =>
    hf2.bdd_mul (huc i).aestronglyMeasurable (Eventually.of_forall (hu1 i))
  have huuf : ∀ i, Integrable fun x => u i x ^ 2 * ‖f x‖ ^ 2 := fun i =>
    hf2.bdd_mul (c := (1 / (4 * ε)) ^ 2) ((huc i).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hu1 i x) 2)
  -- integration by parts
  have hibp : ∀ i, ∫ x, u i x * d i x = -∫ x, v i x * ‖f x‖ ^ 2 := by
    intro i
    have hderiv : ∀ x, HasLineDerivAt ℝ (u i) (v i x) x (e i) := by
      intro x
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
        (by rw [h0]; exact (mul_pos two_pos (hρ0 x)).ne')
      rw [h0] at h1
      refine h1.congr_deriv ?_
      have := (hρ0 x).ne'
      simp only [hv, hρ] at this ⊢
      field_simp
    have hf' : ∀ x, HasLineDerivAt ℝ (fun y => ‖f y‖ ^ 2) (d i x) x (e i) := by
      intro x
      have h := (f.differentiableAt (x := x)).hasFDerivAt.hasLineDerivAt (e i)
      rw [HasLineDerivAt] at h ⊢
      have h2 := h.norm_sq
      simp only [zero_smul, add_zero] at h2
      refine h2.congr_deriv ?_
      simp only [hd]
      rw [Complex.inner, lineDerivOp_apply_eq_fderiv, mul_comm (conj _)]
    exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ) (v := e i)
      (f := u i) (f' := v i) (g := fun x => ‖f x‖ ^ 2) (g' := d i)
      (hvf i) (hud i) (huf i) (fun x _ => hderiv x) (fun x _ => hf' x)
  have hexp : ∀ i x, ‖(∂_{e i} f : 𝓢(ℝ³, ℂ)) x + (u i x : ℂ) * f x‖ ^ 2
      = ‖(∂_{e i} f : 𝓢(ℝ³, ℂ)) x‖ ^ 2 + u i x ^ 2 * ‖f x‖ ^ 2 + u i x * d i x := by
    intro i x
    simp only [hd, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hterm : ∀ i, 0 ≤ (∫ x, ‖(∂_{e i} f : 𝓢(ℝ³, ℂ)) x‖ ^ 2)
      + (∫ x, u i x ^ 2 * ‖f x‖ ^ 2) - ∫ x, v i x * ‖f x‖ ^ 2 := by
    intro i
    have h1 := integrable_norm_sq (∂_{e i} f : 𝓢(ℝ³, ℂ))
    have h0 : 0 ≤ ∫ x, ‖(∂_{e i} f : 𝓢(ℝ³, ℂ)) x + (u i x : ℂ) * f x‖ ^ 2 :=
      integral_nonneg fun x => sq_nonneg _
    have h12 : Integrable fun x => ‖(∂_{e i} f : 𝓢(ℝ³, ℂ)) x‖ ^ 2 + u i x ^ 2 * ‖f x‖ ^ 2 :=
      h1.add (huuf i)
    simp_rw [hexp] at h0
    rw [integral_add h12 (hud i), integral_add h1 (huuf i), hibp] at h0
    linarith
  -- sum over the three directions
  have key : ∀ x, ∑ i, (v i x * ‖f x‖ ^ 2 - u i x ^ 2 * ‖f x‖ ^ 2)
      = 1 / 4 * (‖x‖ ^ 2 / ρ x ^ 2 * ‖f x‖ ^ 2) + 3 * ε ^ 2 / (2 * ρ x ^ 2) * ‖f x‖ ^ 2 := by
    intro x
    have := (hρ0 x).ne'
    have s := sum_sq x
    rw [Fin.sum_univ_three] at s ⊢
    have r : ρ x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + ε ^ 2 := by rw [s]
    simp only [hu, hv]
    rw [← s]
    field_simp
    rw [r]
    ring
  have target : Integrable fun x => ‖x‖ ^ 2 / ρ x ^ 2 * ‖f x‖ ^ 2 := by
    refine hf2.bdd_mul (c := 1 / ε ^ 2) ((continuous_norm.pow 2).div (hρc.pow 2)
      fun x => pow_ne_zero 2 (hρ0 x).ne').aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have h0 := hρ0 x
    rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (pow_pos h0 2) (pow_pos hε 2),
      one_mul, sq (ρ x)]
    exact mul_le_mul (le_add_of_nonneg_right (sq_nonneg _)) (hρε x) (sq_nonneg _) h0.le
  refine ⟨target, ?_⟩
  have sumint : ∫ x, ∑ i, (v i x * ‖f x‖ ^ 2 - u i x ^ 2 * ‖f x‖ ^ 2)
      = ∑ i, ((∫ x, v i x * ‖f x‖ ^ 2) - ∫ x, u i x ^ 2 * ‖f x‖ ^ 2) := by
    have h : ∀ i, Integrable fun x => v i x * ‖f x‖ ^ 2 - u i x ^ 2 * ‖f x‖ ^ 2 :=
      fun i => (hvf i).sub (huuf i)
    rw [integral_finsetSum _ fun i _ => h i]
    exact Finset.sum_congr rfl fun i _ => integral_sub (hvf i) (huuf i)
  have lower : 1 / 4 * ∫ x, ‖x‖ ^ 2 / ρ x ^ 2 * ‖f x‖ ^ 2
      ≤ ∫ x, ∑ i, (v i x * ‖f x‖ ^ 2 - u i x ^ 2 * ‖f x‖ ^ 2) := by
    rw [← integral_const_mul]
    refine integral_mono (target.const_mul _)
      (integrable_finsetSum _ fun i _ => (hvf i).sub (huuf i)) fun x => ?_
    rw [key]
    have := hρ0 x
    exact le_add_of_nonneg_right (by positivity)
  have upper : ∑ i, ((∫ x, v i x * ‖f x‖ ^ 2) - ∫ x, u i x ^ 2 * ‖f x‖ ^ 2)
      ≤ ∑ i, ∫ x, ‖(∂_{e i} f : 𝓢(ℝ³, ℂ)) x‖ ^ 2 :=
    Finset.sum_le_sum fun i _ => by linarith [hterm i]
  linarith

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

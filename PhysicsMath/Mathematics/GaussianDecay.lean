module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PhysicsMath.Mathematics.Radius

/-!
# Functions with Gaussian decay and their moments

Bounds by a Gaussian `C exp (-a |v|²)` on `Fin d → ℝ`, bounds by a power of `1 + |v|²`, the
integrability of their product, and differentiation of the moments `∫ G y v φ v dv` with respect to
a parameter `y`. Pure analysis; no physical assumption is used.

## Main definitions
- `IsPolyBounded φ`: `|φ v| ≤ K (1 + |v|²)^k`
- `IsGaussianBounded f`: `|f v| ≤ C exp (-a |v|²)` with `a > 0`
- `HasGaussianDecay G`: `G y v` is `C¹` in `(y, v)`, and `G` and its derivative are bounded by one
  Gaussian, locally uniformly in `y`

## Main results
- `IsGaussianBounded.integrable_mul`
- `HasGaussianDecay.contDiff_moment`, `HasGaussianDecay.fderiv_moment`
-/

@[expose] public section

open MeasureTheory Real Filter Function
open scoped Topology

namespace PhysicsMath.Mathematics

variable {d : ℕ} {f g φ ψ : (Fin d → ℝ) → ℝ}

/-- `φ` grows at most like a power of `1 + |v|²`. -/
def IsPolyBounded (φ : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ (K : ℝ) (k : ℕ), ∀ v, |φ v| ≤ K * (1 + radiusSq v) ^ k

/-- `f` decays at least like a Gaussian. -/
def IsGaussianBounded (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ C a : ℝ, 0 < a ∧ ∀ v, |f v| ≤ C * exp (-a * radiusSq v)

theorem one_le_one_add_radiusSq (v : Fin d → ℝ) : 1 ≤ 1 + radiusSq v :=
  le_add_of_nonneg_right (radiusSq_nonneg v)

theorem one_add_radiusSq_pos (v : Fin d → ℝ) : 0 < 1 + radiusSq v :=
  one_pos.trans_le (one_le_one_add_radiusSq v)

/-- A bound with a nonnegative constant and any larger power. -/
theorem IsPolyBounded.exists_nonneg (h : IsPolyBounded φ) :
    ∃ (K : ℝ) (k : ℕ), 0 ≤ K ∧ ∀ v, |φ v| ≤ K * (1 + radiusSq v) ^ k := by
  obtain ⟨K, k, hK⟩ := h
  refine ⟨max K 0, k, le_max_right _ _, fun v => (hK v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (pow_nonneg (one_add_radiusSq_pos v).le _)

theorem isPolyBounded_const (c : ℝ) : IsPolyBounded fun _ : Fin d → ℝ => c :=
  ⟨|c|, 0, fun _ => by simp⟩

theorem isPolyBounded_apply (i : Fin d) : IsPolyBounded fun v : Fin d → ℝ => v i := by
  refine ⟨1, 1, fun v => ?_⟩
  have h : v i ^ 2 ≤ radiusSq v :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  have h2 : |v i| ≤ 1 + v i ^ 2 := by
    nlinarith [sq_nonneg (|v i| - 1), sq_abs (v i), abs_nonneg (v i)]
  simp only [one_mul, pow_one]
  linarith

theorem isPolyBounded_radiusSq : IsPolyBounded (radiusSq (d := d)) :=
  ⟨1, 1, fun v => by rw [abs_of_nonneg (radiusSq_nonneg v)]; simp⟩

theorem IsPolyBounded.mul (hφ : IsPolyBounded φ) (hψ : IsPolyBounded ψ) :
    IsPolyBounded fun v => φ v * ψ v := by
  obtain ⟨K, k, hK0, hK⟩ := hφ.exists_nonneg
  obtain ⟨L, l, _, hL⟩ := hψ.exists_nonneg
  refine ⟨K * L, k + l, fun v => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hK v) (hL v) (abs_nonneg _)
    (mul_nonneg hK0 (pow_nonneg (one_add_radiusSq_pos v).le _))

theorem IsPolyBounded.add (hφ : IsPolyBounded φ) (hψ : IsPolyBounded ψ) :
    IsPolyBounded fun v => φ v + ψ v := by
  obtain ⟨K, k, hK0, hK⟩ := hφ.exists_nonneg
  obtain ⟨L, l, hL0, hL⟩ := hψ.exists_nonneg
  refine ⟨K + L, max k l, fun v => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add
    ((hK v).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_one_add_radiusSq v) (le_max_left _ _)) hK0))
    ((hL v).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_one_add_radiusSq v) (le_max_right _ _)) hL0))

theorem IsPolyBounded.neg (hφ : IsPolyBounded φ) : IsPolyBounded fun v => -φ v := by
  obtain ⟨K, k, hK⟩ := hφ
  exact ⟨K, k, fun v => by rw [abs_neg]; exact hK v⟩

theorem IsPolyBounded.sub (hφ : IsPolyBounded φ) (hψ : IsPolyBounded ψ) :
    IsPolyBounded fun v => φ v - ψ v := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

/-- A power of `1 + r` is absorbed by a part of the exponential. -/
theorem one_add_pow_mul_exp_neg_le (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      (1 + r) ^ k * exp (-a * r) ≤ C * exp (-(a / 2) * r) := by
  refine ⟨k.factorial * (2 / a) ^ k * exp (a / 2), by positivity, fun r hr => ?_⟩
  have h := pow_div_factorial_le_exp (a / 2 * (1 + r)) (by positivity) k
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  have h1 : (1 + r) ^ k ≤ k.factorial * (2 / a) ^ k * exp (a / 2 * (1 + r)) := by
    have h2 := mul_le_mul_of_nonneg_left h (pow_nonneg (show 0 ≤ 2 / a by positivity) k)
    rw [← mul_assoc, ← mul_pow, show 2 / a * (a / 2) = 1 by field_simp, one_pow, one_mul] at h2
    exact h2.trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans_eq ?_
  rw [mul_assoc, mul_assoc _ (exp (a / 2)), ← exp_add, ← exp_add]
  congr 2
  ring

theorem integrable_exp_neg_mul_radiusSq {a : ℝ} (ha : 0 < a) :
    Integrable fun v : Fin d → ℝ => exp (-a * radiusSq v) := by
  have h : (fun v : Fin d → ℝ => exp (-a * radiusSq v))
      = fun v => ∏ i, exp (-a * v i ^ 2) := by
    funext v
    rw [radiusSq, Finset.mul_sum, exp_sum]
  rw [h]
  exact Integrable.fintype_prod (f := fun _ x => exp (-a * x ^ 2))
    fun _ => integrable_exp_neg_mul_sq ha

/-- The product of a function with Gaussian decay and a function of polynomial growth is
bounded by a Gaussian. -/
theorem IsGaussianBounded.mul_polyBounded (hf : IsGaussianBounded f) (hφ : IsPolyBounded φ) :
    IsGaussianBounded fun v => f v * φ v := by
  obtain ⟨C, a, ha, hC⟩ := hf
  obtain ⟨K, k, hK0, hK⟩ := hφ.exists_nonneg
  obtain ⟨D, hD0, hD⟩ := one_add_pow_mul_exp_neg_le k ha
  refine ⟨max C 0 * K * D, a / 2, half_pos ha, fun v => ?_⟩
  have h1 : |f v| ≤ max C 0 * exp (-a * radiusSq v) :=
    (hC v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  rw [abs_mul]
  refine (mul_le_mul h1 (hK v) (abs_nonneg _)
    (mul_nonneg (le_max_right _ _) (exp_pos _).le)).trans ?_
  have h2 := mul_le_mul_of_nonneg_left (hD _ (radiusSq_nonneg v))
    (mul_nonneg (le_max_right C 0) hK0)
  refine le_trans (le_of_eq (by ring)) (h2.trans_eq (by ring))

theorem IsGaussianBounded.integrable (hf : IsGaussianBounded f)
    (hm : AEStronglyMeasurable f volume) : Integrable f := by
  obtain ⟨C, a, ha, hC⟩ := hf
  exact ((integrable_exp_neg_mul_radiusSq ha).const_mul C).mono' hm
    (Eventually.of_forall fun v => by simpa only [Real.norm_eq_abs] using hC v)

/-- A function with Gaussian decay times a function of polynomial growth is integrable. -/
theorem IsGaussianBounded.integrable_mul (hf : IsGaussianBounded f)
    (hfm : Continuous f) (hφ : IsPolyBounded φ) (hφm : Continuous φ) :
    Integrable fun v => f v * φ v :=
  (hf.mul_polyBounded hφ).integrable (hfm.mul hφm).aestronglyMeasurable

/-! ### Dependence on a parameter -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Gaussian decay of a family**: `G y v` is continuously differentiable in `(y, v)`, and near
every `y₀` both `G` and its derivative are bounded by one Gaussian in `v`. -/
structure HasGaussianDecay (G : E → (Fin d → ℝ) → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 (uncurry G)
  bound : ∀ y₀, ∃ C a : ℝ, 0 < a ∧ ∀ᶠ y in 𝓝 y₀, ∀ v,
    |G y v| ≤ C * exp (-a * radiusSq v) ∧
      ‖fderiv ℝ (uncurry G) (y, v)‖ ≤ C * exp (-a * radiusSq v)

namespace HasGaussianDecay

variable {G : E → (Fin d → ℝ) → ℝ}

/-- The derivative of `G` with respect to the parameter. -/
noncomputable def paramDeriv (G : E → (Fin d → ℝ) → ℝ) (y : E) (v : Fin d → ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ (uncurry G) (y, v)).comp (ContinuousLinearMap.inl ℝ E (Fin d → ℝ))

theorem hasFDerivAt_param (h : HasGaussianDecay G) (y : E) (v : Fin d → ℝ) :
    HasFDerivAt (fun z => G z v) (paramDeriv G y v) y := by
  have hG : HasFDerivAt (uncurry G) (fderiv ℝ (uncurry G) (y, v)) (y, v) :=
    (h.contDiff.differentiable one_ne_zero (y, v)).hasFDerivAt
  exact hG.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y v)

theorem continuous_right (h : HasGaussianDecay G) (y : E) : Continuous (G y) :=
  h.contDiff.continuous.comp (Continuous.prodMk_right y)

theorem differentiable_right (h : HasGaussianDecay G) (y : E) : Differentiable ℝ (G y) :=
  fun v => ((h.contDiff.differentiable one_ne_zero (y, v))).comp v
    (hasFDerivAt_prodMk_right y v).differentiableAt

theorem contDiff_right (h : HasGaussianDecay G) (y : E) : ContDiff ℝ 1 (G y) :=
  h.contDiff.comp (contDiff_prodMk_right y)

theorem continuous_paramDeriv (h : HasGaussianDecay G) :
    Continuous fun p : E × (Fin d → ℝ) => paramDeriv G p.1 p.2 :=
  (h.contDiff.continuous_fderiv one_ne_zero).clm_comp continuous_const

theorem isGaussianBounded (h : HasGaussianDecay G) (y : E) : IsGaussianBounded (G y) := by
  obtain ⟨C, a, ha, hb⟩ := h.bound y
  exact ⟨C, a, ha, fun v => (hb.self_of_nhds v).1⟩

/-- The derivative with respect to the parameter has Gaussian decay. -/
theorem isGaussianBounded_paramDeriv (h : HasGaussianDecay G) (y e : E) :
    IsGaussianBounded fun v => paramDeriv G y v e := by
  obtain ⟨C, a, ha, hb⟩ := h.bound y
  refine ⟨C * (‖ContinuousLinearMap.inl ℝ E (Fin d → ℝ)‖ * ‖e‖), a, ha, fun v => ?_⟩
  rw [← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _)
    (norm_nonneg _)).trans ?_
  refine le_trans (le_of_eq (mul_assoc _ _ _)) ?_
  refine (mul_le_mul_of_nonneg_right (hb.self_of_nhds v).2 (by positivity)).trans_eq (by ring)

/-- The derivative with respect to `v` has Gaussian decay. -/
theorem isGaussianBounded_fderiv_right (h : HasGaussianDecay G) (y : E) (e : Fin d → ℝ) :
    IsGaussianBounded fun v => fderiv ℝ (G y) v e := by
  obtain ⟨C, a, ha, hb⟩ := h.bound y
  refine ⟨C * (‖ContinuousLinearMap.inr ℝ E (Fin d → ℝ)‖ * ‖e‖), a, ha, fun v => ?_⟩
  have hf : HasFDerivAt (G y)
      ((fderiv ℝ (uncurry G) (y, v)).comp (ContinuousLinearMap.inr ℝ E (Fin d → ℝ))) v := by
    have hG : HasFDerivAt (uncurry G) (fderiv ℝ (uncurry G) (y, v)) (y, v) :=
      (h.contDiff.differentiable one_ne_zero (y, v)).hasFDerivAt
    exact hG.comp v (hasFDerivAt_prodMk_right (𝕜 := ℝ) y v)
  change |fderiv ℝ (G y) v e| ≤ _
  rw [hf.fderiv, ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _)
    (norm_nonneg _)).trans ?_
  refine le_trans (le_of_eq (mul_assoc _ _ _)) ?_
  refine (mul_le_mul_of_nonneg_right (hb.self_of_nhds v).2 (by positivity)).trans_eq (by ring)

private theorem moment_aux (h : HasGaussianDecay G) (hφ : IsPolyBounded φ) (hφc : Continuous φ)
    (y₀ : E) :
    ∃ bound : (Fin d → ℝ) → ℝ, Integrable bound ∧
      ∀ᶠ y in 𝓝 y₀, ∀ v, ‖φ v • paramDeriv G y v‖ ≤ bound v := by
  obtain ⟨C, a, ha, hb⟩ := h.bound y₀
  set M := ‖ContinuousLinearMap.inl ℝ E (Fin d → ℝ)‖ with hM
  have hg : IsGaussianBounded fun v : Fin d → ℝ => C * M * exp (-a * radiusSq v) :=
    ⟨|C * M|, a, ha, fun v => by rw [abs_mul, abs_of_pos (exp_pos _)]⟩
  have habs : IsPolyBounded fun v => |φ v| := by
    obtain ⟨K, k, hK⟩ := hφ
    exact ⟨K, k, fun v => by rw [abs_abs]; exact hK v⟩
  refine ⟨_, hg.integrable_mul (by fun_prop) habs hφc.abs, ?_⟩
  filter_upwards [hb] with y hy v
  rw [norm_smul, Real.norm_eq_abs, mul_comm (C * M * _)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (hy v).2 (norm_nonneg _)).trans_eq ?_
  rw [hM]; ring

/-- The moment `∫ G y v φ v dv` can be differentiated under the integral. -/
theorem hasFDerivAt_moment (h : HasGaussianDecay G) (hφ : IsPolyBounded φ) (hφc : Continuous φ)
    (y₀ : E) :
    HasFDerivAt (fun y => ∫ v, G y v * φ v) (∫ v, φ v • paramDeriv G y₀ v) y₀ := by
  obtain ⟨bound, hbi, hb⟩ := moment_aux h hφ hφc y₀
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun y v => G y v * φ v)
    (F' := fun y v => φ v • paramDeriv G y v) (bound := bound) hb
    (Eventually.of_forall fun y => ((h.continuous_right y).mul hφc).aestronglyMeasurable)
    ((h.isGaussianBounded y₀).integrable_mul (h.continuous_right y₀) hφ hφc)
    (hφc.smul (h.continuous_paramDeriv.comp
      (Continuous.prodMk_right y₀))).aestronglyMeasurable
    (Eventually.of_forall fun v y hy => hy v) hbi
    (Eventually.of_forall fun v y _ => ?_)
  simpa only [mul_comm] using (h.hasFDerivAt_param y v).mul_const (φ v)

/-- The moment `∫ G y v φ v dv` is continuously differentiable in the parameter. -/
theorem contDiff_moment (h : HasGaussianDecay G) (hφ : IsPolyBounded φ) (hφc : Continuous φ) :
    ContDiff ℝ 1 fun y => ∫ v, G y v * φ v := by
  refine contDiff_one_iff_fderiv.2
    ⟨fun y => (h.hasFDerivAt_moment hφ hφc y).differentiableAt, ?_⟩
  have hf : fderiv ℝ (fun y => ∫ v, G y v * φ v) = fun y => ∫ v, φ v • paramDeriv G y v :=
    funext fun y => (h.hasFDerivAt_moment hφ hφc y).fderiv
  rw [hf]
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  obtain ⟨bound, hbi, hb⟩ := moment_aux h hφ hφc y₀
  refine continuousAt_of_dominated (Eventually.of_forall fun y =>
    (hφc.smul (h.continuous_paramDeriv.comp
      (Continuous.prodMk_right y))).aestronglyMeasurable)
    (hb.mono fun y hy => Eventually.of_forall hy) hbi
    (Eventually.of_forall fun v => ?_)
  exact ((h.continuous_paramDeriv.comp (Continuous.prodMk_left v)).const_smul (φ v)).continuousAt

theorem integrable_paramDeriv_mul (h : HasGaussianDecay G) (hφ : IsPolyBounded φ)
    (hφc : Continuous φ) (y e : E) : Integrable fun v => paramDeriv G y v e * φ v :=
  (h.isGaussianBounded_paramDeriv y e).integrable_mul
    ((h.continuous_paramDeriv.comp (Continuous.prodMk_right y)).clm_apply continuous_const)
    hφ hφc

/-- The derivative of a moment in the direction `e`. -/
theorem fderiv_moment (h : HasGaussianDecay G) (hφ : IsPolyBounded φ) (hφc : Continuous φ)
    (y e : E) :
    fderiv ℝ (fun z => ∫ v, G z v * φ v) y e = ∫ v, paramDeriv G y v e * φ v := by
  rw [(h.hasFDerivAt_moment hφ hφc y).fderiv]
  have hi : Integrable fun v => φ v • paramDeriv G y v := by
    obtain ⟨bound, hbi, hb⟩ := moment_aux h hφ hφc y
    exact hbi.mono' (hφc.smul (h.continuous_paramDeriv.comp
      (Continuous.prodMk_right y))).aestronglyMeasurable
      (Eventually.of_forall hb.self_of_nhds)
  rw [ContinuousLinearMap.integral_apply hi]
  exact integral_congr_ae (Eventually.of_forall fun v => by simp [mul_comm])

end HasGaussianDecay

/-! ### Test functions and partial derivatives -/

/-- A test function for moments: continuously differentiable, and it and its partial derivatives
grow at most polynomially. -/
structure IsPolyTest (φ : (Fin d → ℝ) → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 φ
  bounded : IsPolyBounded φ
  bounded_partialDeriv : ∀ i, IsPolyBounded (partialDeriv i φ)

theorem IsPolyTest.continuous (h : IsPolyTest φ) : Continuous φ := h.contDiff.continuous

theorem isPolyTest_const (c : ℝ) : IsPolyTest fun _ : Fin d → ℝ => c :=
  ⟨contDiff_const, isPolyBounded_const c, fun i => by
    have h : partialDeriv i (fun _ : Fin d → ℝ => c) = fun _ => 0 :=
      funext fun x => partialDeriv_const i c x
    rw [h]
    exact isPolyBounded_const 0⟩

theorem partialDeriv_apply (i j : Fin d) (x : Fin d → ℝ) :
    partialDeriv i (fun v : Fin d → ℝ => v j) x = (Pi.single i 1 : Fin d → ℝ) j := by
  rw [partialDeriv, (hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv]
  rfl

theorem isPolyTest_apply (j : Fin d) : IsPolyTest fun v : Fin d → ℝ => v j :=
  ⟨contDiff_pi.1 contDiff_id j, isPolyBounded_apply j, fun i => by
    have h : partialDeriv i (fun v : Fin d → ℝ => v j)
        = fun _ => (Pi.single i 1 : Fin d → ℝ) j := funext fun x => partialDeriv_apply i j x
    rw [h]
    exact isPolyBounded_const _⟩

theorem IsPolyTest.add (hφ : IsPolyTest φ) (hψ : IsPolyTest ψ) :
    IsPolyTest fun v => φ v + ψ v := by
  refine ⟨hφ.contDiff.add hψ.contDiff, hφ.bounded.add hψ.bounded, fun i => ?_⟩
  have h : partialDeriv i (fun v => φ v + ψ v)
      = fun x => partialDeriv i φ x + partialDeriv i ψ x :=
    funext fun x => partialDeriv_add (hφ.contDiff.differentiable one_ne_zero x)
      (hψ.contDiff.differentiable one_ne_zero x)
  rw [h]
  exact (hφ.bounded_partialDeriv i).add (hψ.bounded_partialDeriv i)

theorem partialDeriv_fun_mul (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) (i : Fin d)
    (x : Fin d → ℝ) :
    partialDeriv i (fun v => φ v * ψ v) x
      = φ x * partialDeriv i ψ x + ψ x * partialDeriv i φ x := by
  simp only [partialDeriv, fderiv_fun_mul (hφ.differentiable one_ne_zero x)
    (hψ.differentiable one_ne_zero x), _root_.add_apply, _root_.smul_apply, smul_eq_mul]

theorem IsPolyTest.mul (hφ : IsPolyTest φ) (hψ : IsPolyTest ψ) :
    IsPolyTest fun v => φ v * ψ v := by
  refine ⟨hφ.contDiff.mul hψ.contDiff, hφ.bounded.mul hψ.bounded, fun i => ?_⟩
  have h : partialDeriv i (fun v => φ v * ψ v)
      = fun x => φ x * partialDeriv i ψ x + ψ x * partialDeriv i φ x :=
    funext fun x => partialDeriv_fun_mul hφ.contDiff hψ.contDiff i x
  rw [h]
  exact (hφ.bounded.mul (hψ.bounded_partialDeriv i)).add
    (hψ.bounded.mul (hφ.bounded_partialDeriv i))

namespace HasGaussianDecay

variable {k : ℕ} {H : (Fin k → ℝ) → (Fin d → ℝ) → ℝ}

theorem partialDeriv_param (h : HasGaussianDecay H) (κ : Fin k) (y : Fin k → ℝ)
    (v : Fin d → ℝ) :
    partialDeriv κ (fun z => H z v) y = paramDeriv H y v (Pi.single κ 1) := by
  rw [partialDeriv, (h.hasFDerivAt_param y v).fderiv]

/-- A partial derivative with respect to the parameter has Gaussian decay. -/
theorem isGaussianBounded_partialDeriv_param (h : HasGaussianDecay H) (κ : Fin k)
    (y : Fin k → ℝ) : IsGaussianBounded fun v => partialDeriv κ (fun z => H z v) y := by
  simp only [h.partialDeriv_param]
  exact h.isGaussianBounded_paramDeriv y _

theorem continuous_partialDeriv_param (h : HasGaussianDecay H) (κ : Fin k) (y : Fin k → ℝ) :
    Continuous fun v => partialDeriv κ (fun z => H z v) y := by
  simp only [h.partialDeriv_param]
  exact (h.continuous_paramDeriv.comp (Continuous.prodMk_right y)).clm_apply continuous_const

/-- A partial derivative of a moment is the moment of the partial derivative. -/
theorem partialDeriv_moment (h : HasGaussianDecay H) (hφ : IsPolyBounded φ) (hφc : Continuous φ)
    (κ : Fin k) (y : Fin k → ℝ) :
    partialDeriv κ (fun z => ∫ v, H z v * φ v) y
      = ∫ v, partialDeriv κ (fun z => H z v) y * φ v := by
  simp only [h.partialDeriv_param]
  exact h.fderiv_moment hφ hφc y _

theorem isGaussianBounded_partialDeriv_right (h : HasGaussianDecay H) (y : Fin k → ℝ)
    (i : Fin d) : IsGaussianBounded (partialDeriv i (H y)) :=
  h.isGaussianBounded_fderiv_right y _

theorem continuous_partialDeriv_right (h : HasGaussianDecay H) (y : Fin k → ℝ) (i : Fin d) :
    Continuous (partialDeriv i (H y)) :=
  continuous_partialDeriv (h.contDiff_right y)

/-- **Integration by parts** in the second variable, without boundary terms. -/
theorem integral_partialDeriv_right_mul (h : HasGaussianDecay H) (hφ : IsPolyTest φ)
    (y : Fin k → ℝ) (i : Fin d) :
    ∫ v, partialDeriv i (H y) v * φ v = -∫ v, H y v * partialDeriv i φ v := by
  have h1 := (h.isGaussianBounded_partialDeriv_right y i).integrable_mul
    (h.continuous_partialDeriv_right y i) hφ.bounded hφ.continuous
  have h2 := (h.isGaussianBounded y).integrable_mul (h.continuous_right y)
    (hφ.bounded_partialDeriv i) (PhysicsMath.Mathematics.continuous_partialDeriv hφ.contDiff)
  have h3 := (h.isGaussianBounded y).integrable_mul (h.continuous_right y) hφ.bounded
    hφ.continuous
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := φ) (g := H y) (v := Pi.single i 1)
    (h2.congr (Eventually.of_forall fun v => mul_comm _ _))
    (h1.congr (Eventually.of_forall fun v => mul_comm _ _))
    (h3.congr (Eventually.of_forall fun v => mul_comm _ _))
    (fun v _ => hφ.contDiff.differentiable one_ne_zero v)
    (fun v _ => h.differentiable_right y v)
  calc ∫ v, partialDeriv i (H y) v * φ v = ∫ v, φ v * partialDeriv i (H y) v :=
        integral_congr_ae (Eventually.of_forall fun v => mul_comm _ _)
    _ = -∫ v, partialDeriv i φ v * H y v := key
    _ = -∫ v, H y v * partialDeriv i φ v := by
        simp only [mul_comm]

end HasGaussianDecay

end PhysicsMath.Mathematics

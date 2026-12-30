module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The heat kernel in one dimension

The Gaussian density of variance `2Dt` solves the diffusion (heat) equation `∂ₜp = D ∂ₓ²p`, and so
does its convolution with an integrable function. As `t → 0` the convolution tends to the function.
Bounded initial data are treated in `HeatKernelBounded.lean`.

## Main definitions
- `heatKernel`: `p(t, x) = exp (-x²/(4Dt)) / √(4πDt)`
- `heatSolution`: `u(t, x) = ∫ p(t, x - y) f(y) dy`

## Main results
- `heatKernel_eq_gaussianPDFReal`: it is the Gaussian density of variance `2Dt`
- `hasDerivAt_heatKernel_time`, `hasDerivAt_heatKernelDeriv`: it solves the diffusion equation
- `hasDerivAt_heatSolution_time`, `hasDerivAt_heatSolution_space`,
  `hasDerivAt_heatSolutionDeriv`: so does `heatSolution`, for integrable `f`
- `tendsto_heatSolution`: `u(t, x) → f(x)` as `t → 0`, for bounded `f` continuous at `x`

## References
- L. C. Evans, *Partial Differential Equations*, §2.3
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace PhysicsMath.Mathematics

variable {D t : ℝ}

/-- The heat kernel `exp (-x²/(4Dt)) / √(4πDt)`. -/
noncomputable def heatKernel (D t x : ℝ) : ℝ :=
  exp (-x ^ 2 / (4 * D * t)) / √(4 * π * D * t)

/-- The derivative `∂ₓp` of the heat kernel. -/
noncomputable def heatKernelDeriv (D t x : ℝ) : ℝ :=
  -(x / (2 * D * t)) * heatKernel D t x

/-- The second derivative `∂ₓ²p` of the heat kernel. -/
noncomputable def heatKernelDeriv₂ (D t x : ℝ) : ℝ :=
  (x ^ 2 / (4 * D ^ 2 * t ^ 2) - 1 / (2 * D * t)) * heatKernel D t x

/-- The heat kernel is the density of the Gaussian distribution of variance `2Dt`. -/
theorem heatKernel_eq_gaussianPDFReal (hDt : 0 ≤ D * t) (x : ℝ) :
    heatKernel D t x = gaussianPDFReal 0 (2 * D * t).toNNReal x := by
  have h : ((2 * D * t).toNNReal : ℝ) = 2 * D * t := Real.coe_toNNReal _ (by linarith)
  rw [heatKernel, gaussianPDFReal, h, sub_zero]
  rw [show 2 * π * (2 * D * t) = 4 * π * D * t by ring,
    show 2 * (2 * D * t) = 4 * D * t by ring, inv_mul_eq_div]

theorem hasDerivAt_heatKernel_space (hD : D ≠ 0) (ht : t ≠ 0) (x : ℝ) :
    HasDerivAt (heatKernel D t) (heatKernelDeriv D t x) x := by
  unfold heatKernelDeriv heatKernel
  refine ((((hasDerivAt_pow 2 x).fun_neg.div_const (4 * D * t)).exp).div_const _).congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_heatKernelDeriv (hD : D ≠ 0) (ht : t ≠ 0) (x : ℝ) :
    HasDerivAt (heatKernelDeriv D t) (heatKernelDeriv₂ D t x) x := by
  have h := (((hasDerivAt_id x).div_const (2 * D * t)).fun_neg).fun_mul
    (hasDerivAt_heatKernel_space hD ht x)
  refine h.congr_deriv ?_
  simp only [heatKernelDeriv₂, heatKernelDeriv, id]
  field_simp
  ring

/-- **The heat kernel solves the diffusion equation** `∂ₜp = D ∂ₓ²p`. -/
theorem hasDerivAt_heatKernel_time (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => heatKernel D s x) (D * heatKernelDeriv₂ D t x) t := by
  have h4 : 0 < 4 * π * D * t := by positivity
  have hD' := hD.ne'
  have ht' := ht.ne'
  have hsqrt : HasDerivAt (fun s => √(4 * π * D * s)) (4 * π * D / (2 * √(4 * π * D * t))) t := by
    simpa using ((hasDerivAt_id t).const_mul (4 * π * D)).sqrt h4.ne'
  have hexp : HasDerivAt (fun s => exp (-x ^ 2 / (4 * D * s)))
      (exp (-x ^ 2 / (4 * D * t)) * (x ^ 2 / (4 * D * t ^ 2))) t := by
    have h : HasDerivAt (fun s => -x ^ 2 / (4 * D * s)) (x ^ 2 / (4 * D * t ^ 2)) t := by
      have := (hasDerivAt_const t (-x ^ 2)).fun_div ((hasDerivAt_id t).const_mul (4 * D))
        (by simp [hD', ht'])
      refine this.congr_deriv ?_
      simp only [id]
      field_simp
      ring
    exact h.exp
  refine (hexp.fun_div hsqrt (sqrt_ne_zero'.2 h4)).congr_deriv ?_
  unfold heatKernelDeriv₂ heatKernel
  have hr : √(4 * π * D * t) ^ 2 = 4 * π * D * t := sq_sqrt h4.le
  have hr0 : √(4 * π * D * t) ≠ 0 := sqrt_ne_zero'.2 h4
  have hfrac : 4 * π * D / (2 * √(4 * π * D * t)) = √(4 * π * D * t) / (2 * t) := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hr0) (mul_ne_zero two_ne_zero ht')]
    linear_combination (-2 : ℝ) * hr
  rw [hfrac]
  field_simp

/-! ### Bounds, uniform for `t` away from `0` -/

/-- The bounds on the heat kernel and its derivatives for times `s ∈ [t/2, 2t]`. -/
private theorem abs_heatKernel_le (hD : 0 < D) (ht : 0 < t) {s : ℝ}
    (hs : s ∈ Icc (t / 2) (2 * t)) (z : ℝ) :
    |heatKernel D s z| ≤ 1 / √(4 * π * D * (t / 2))
      ∧ |heatKernelDeriv D s z| ≤ (1 + 8 * D * t) / (D * t) * (1 / √(4 * π * D * (t / 2)))
      ∧ |heatKernelDeriv₂ D s z| ≤ 3 / (D * t) * (1 / √(4 * π * D * (t / 2))) := by
  obtain ⟨hs1, hs2⟩ := hs
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs1
  set M := 1 / √(4 * π * D * (t / 2)) with hM
  have hM0 : 0 < M := by positivity
  set a := z ^ 2 / (4 * D * s) with ha
  have ha0 : 0 ≤ a := by positivity
  have hexpa : exp (-z ^ 2 / (4 * D * s)) = exp (-a) := by rw [ha, neg_div]
  have h1 : exp (-a) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have h2 : a * exp (-a) ≤ 1 := by
    have := add_one_le_exp a
    have h3 : a ≤ exp a := by linarith
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos a)]
    exact h3
  have hsqrt : 1 / √(4 * π * D * s) ≤ M := by
    rw [hM]
    gcongr
  have hp : heatKernel D s z = exp (-a) * (1 / √(4 * π * D * s)) := by
    rw [heatKernel, hexpa, mul_one_div]
  have hp0 : 0 ≤ heatKernel D s z := by unfold heatKernel; positivity
  have hpM : heatKernel D s z ≤ M := by
    rw [hp]
    exact (mul_le_mul h1 hsqrt (by positivity) zero_le_one).trans_eq (one_mul M)
  have hapM : a * heatKernel D s z ≤ M := by
    rw [hp, ← mul_assoc]
    exact (mul_le_mul h2 hsqrt (by positivity) zero_le_one).trans_eq (one_mul M)
  have hz2 : z ^ 2 = a * (4 * D * s) := by rw [ha]; field_simp
  have hzp : |z| * heatKernel D s z ≤ (1 + 8 * D * t) * M := by
    have hz : |z| ≤ 1 + z ^ 2 := by
      nlinarith [sq_nonneg (|z| - 1), sq_abs z, abs_nonneg z]
    refine (mul_le_mul_of_nonneg_right hz hp0).trans ?_
    have h4 : z ^ 2 * heatKernel D s z ≤ 8 * D * t * M := by
      rw [hz2, mul_right_comm, mul_comm (8 * D * t)]
      refine mul_le_mul hapM ?_ (by positivity) hM0.le
      nlinarith
    nlinarith
  have hz2a : z ^ 2 / (4 * D ^ 2 * s ^ 2) = a / (D * s) := by rw [ha]; field_simp
  clear_value a
  refine ⟨by rwa [abs_of_nonneg hp0], ?_, ?_⟩
  · rw [heatKernelDeriv, abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * D * s),
      abs_of_nonneg hp0, div_mul_eq_mul_div, div_mul_eq_mul_div]
    refine div_le_div₀ (by positivity) hzp (by positivity) ?_
    nlinarith
  · have h4 : heatKernelDeriv₂ D s z
        = (a * heatKernel D s z - heatKernel D s z / 2) / (D * s) := by
      rw [heatKernelDeriv₂, hz2a]
      field_simp
    rw [h4, abs_div, abs_of_pos (by positivity : 0 < D * s), div_mul_eq_mul_div]
    have h5 : |a * heatKernel D s z - heatKernel D s z / 2| ≤ 3 / 2 * M := by
      have h6 : 0 ≤ a * heatKernel D s z := mul_nonneg ha0 hp0
      rw [abs_le]
      constructor <;> linarith
    refine (div_le_div_of_nonneg_right h5 (by positivity)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h7 : 0 ≤ M * D := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hs1 h7]

/-! ### Convolution with an integrable function -/

/-- The solution `u(t, x) = ∫ p(t, x - y) f(y) dy` with the initial value `f`. -/
noncomputable def heatSolution (D : ℝ) (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y, heatKernel D t (x - y) * f y

/-- The derivative `∂ₓu`. -/
noncomputable def heatSolutionDeriv (D : ℝ) (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y, heatKernelDeriv D t (x - y) * f y

/-- The second derivative `∂ₓ²u`. -/
noncomputable def heatSolutionDeriv₂ (D : ℝ) (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y, heatKernelDeriv₂ D t (x - y) * f y

variable {f : ℝ → ℝ}

private theorem aestronglyMeasurable_mul {g : ℝ → ℝ} (hg : Measurable g) (hf : Integrable f)
    (x : ℝ) : AEStronglyMeasurable (fun y => g (x - y) * f y) :=
  (hg.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable

private theorem measurable_heatKernel (D t : ℝ) : Measurable (heatKernel D t) := by
  unfold heatKernel; fun_prop

private theorem measurable_heatKernelDeriv (D t : ℝ) : Measurable (heatKernelDeriv D t) := by
  unfold heatKernelDeriv heatKernel; fun_prop

private theorem measurable_heatKernelDeriv₂ (D t : ℝ) : Measurable (heatKernelDeriv₂ D t) := by
  unfold heatKernelDeriv₂ heatKernel; fun_prop

private theorem integrable_mul_of_abs_le {g : ℝ → ℝ} (hg : Measurable g) (hf : Integrable f)
    {C : ℝ} (hC : ∀ z, |g z| ≤ C) (x : ℝ) : Integrable (fun y => g (x - y) * f y) := by
  refine Integrable.mono' (hf.norm.const_mul C) (aestronglyMeasurable_mul hg hf x)
    (ae_of_all _ fun y => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

private theorem norm_mul_le_of_abs_le {a C b : ℝ} (h : |a| ≤ C) : ‖a * b‖ ≤ C * ‖b‖ := by
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem hasDerivAt_heatSolution_space (hD : 0 < D) (ht : 0 < t) (hf : Integrable f) (x : ℝ) :
    HasDerivAt (heatSolution D f t) (heatSolutionDeriv D f t x) x := by
  have hmem : t ∈ Icc (t / 2) (2 * t) := ⟨by linarith, by linarith⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
    (F := fun x y => heatKernel D t (x - y) * f y)
    (F' := fun x y => heatKernelDeriv D t (x - y) * f y)
    (bound := fun y => (1 + 8 * D * t) / (D * t) * (1 / √(4 * π * D * (t / 2))) * ‖f y‖)
    univ_mem
    (Eventually.of_forall fun x => aestronglyMeasurable_mul (measurable_heatKernel D t) hf x)
    (integrable_mul_of_abs_le (measurable_heatKernel D t) hf
      (fun z => (abs_heatKernel_le hD ht hmem z).1) x)
    (aestronglyMeasurable_mul (measurable_heatKernelDeriv D t) hf x)
    (ae_of_all _ fun y z _ => norm_mul_le_of_abs_le (abs_heatKernel_le hD ht hmem _).2.1)
    (hf.norm.const_mul _) (ae_of_all _ fun y z _ => ?_)).2
  exact ((hasDerivAt_heatKernel_space hD.ne' ht.ne' (z - y)).comp_sub_const z y).mul_const _

theorem hasDerivAt_heatSolutionDeriv (hD : 0 < D) (ht : 0 < t) (hf : Integrable f) (x : ℝ) :
    HasDerivAt (heatSolutionDeriv D f t) (heatSolutionDeriv₂ D f t x) x := by
  have hmem : t ∈ Icc (t / 2) (2 * t) := ⟨by linarith, by linarith⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
    (F := fun x y => heatKernelDeriv D t (x - y) * f y)
    (F' := fun x y => heatKernelDeriv₂ D t (x - y) * f y)
    (bound := fun y => 3 / (D * t) * (1 / √(4 * π * D * (t / 2))) * ‖f y‖)
    univ_mem
    (Eventually.of_forall fun x => aestronglyMeasurable_mul (measurable_heatKernelDeriv D t) hf x)
    (integrable_mul_of_abs_le (measurable_heatKernelDeriv D t) hf
      (fun z => (abs_heatKernel_le hD ht hmem z).2.1) x)
    (aestronglyMeasurable_mul (measurable_heatKernelDeriv₂ D t) hf x)
    (ae_of_all _ fun y z _ => norm_mul_le_of_abs_le (abs_heatKernel_le hD ht hmem _).2.2)
    (hf.norm.const_mul _) (ae_of_all _ fun y z _ => ?_)).2
  exact ((hasDerivAt_heatKernelDeriv hD.ne' ht.ne' (z - y)).comp_sub_const z y).mul_const _

/-- **The convolution of the heat kernel with an integrable function solves the diffusion
equation** `∂ₜu = D ∂ₓ²u`. -/
theorem hasDerivAt_heatSolution_time (hD : 0 < D) (ht : 0 < t) (hf : Integrable f) (x : ℝ) :
    HasDerivAt (fun s => heatSolution D f s x) (D * heatSolutionDeriv₂ D f t x) t := by
  have hmem : t ∈ Icc (t / 2) (2 * t) := ⟨by linarith, by linarith⟩
  have hnhds : Icc (t / 2) (2 * t) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => heatKernel D s (x - y) * f y)
    (F' := fun s y => D * (heatKernelDeriv₂ D s (x - y) * f y))
    (bound := fun y => D * (3 / (D * t) * (1 / √(4 * π * D * (t / 2))) * ‖f y‖))
    hnhds
    (Eventually.of_forall fun s => aestronglyMeasurable_mul (measurable_heatKernel D s) hf x)
    (integrable_mul_of_abs_le (measurable_heatKernel D t) hf
      (fun z => (abs_heatKernel_le hD ht hmem z).1) x)
    ((aestronglyMeasurable_mul (measurable_heatKernelDeriv₂ D t) hf x).const_mul D)
    (ae_of_all _ fun y s hs => by
      rw [norm_mul, Real.norm_of_nonneg hD.le]
      exact mul_le_mul_of_nonneg_left
        (norm_mul_le_of_abs_le (abs_heatKernel_le hD ht hs _).2.2) hD.le)
    ((hf.norm.const_mul _).const_mul D) (ae_of_all _ fun y s hs => ?_)).2
  · rw [integral_const_mul] at h
    exact h
  · have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs.1
    refine ((hasDerivAt_heatKernel_time hD hs0 (x - y)).mul_const (f y)).congr_deriv ?_
    ring

/-- `u(t, x)` is the mean of `f(x + √(2Dt) Z)`, where `Z` is a standard Gaussian variable. -/
theorem heatSolution_eq_integral_gaussian (hD : 0 < D) (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ)
    (hf : AEStronglyMeasurable f) :
    heatSolution D f t x = ∫ z, f (x + √(2 * D * t) * z) ∂gaussianReal 0 1 := by
  have hv : (2 * D * t).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    positivity
  have hmap : (gaussianReal 0 1).map (fun z => x + √(2 * D * t) * z)
      = gaussianReal x (2 * D * t).toNNReal := by
    rw [show (fun z => x + √(2 * D * t) * z) = (fun z => x + z) ∘ (fun z => √(2 * D * t) * z)
        from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
    congr 1
    refine NNReal.eq ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    exact sq_sqrt (by positivity)
  have hac : AEStronglyMeasurable f (gaussianReal x (2 * D * t).toNNReal) :=
    hf.mono_ac (gaussianReal_absolutelyContinuous x hv)
  rw [← integral_map (by fun_prop) (by rwa [hmap]), hmap,
    integral_gaussianReal_eq_integral_smul hv]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_eq_mul]
  rw [heatKernel_eq_gaussianPDFReal (by positivity)]
  congr 1
  simp only [gaussianPDFReal, sub_zero]
  rw [show (x - y) ^ 2 = (y - x) ^ 2 by ring]

/-- **The initial condition**: `u(t, x) → f(x)` as `t → 0`, at every point of continuity of a
bounded `f`. -/
theorem tendsto_heatSolution (hD : 0 < D) (hf : AEStronglyMeasurable f) {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) {x : ℝ} (hx : ContinuousAt f x) :
    Tendsto (fun t => heatSolution D f t x) (𝓝[>] 0) (𝓝 (f x)) := by
  have h : Tendsto (fun t => ∫ z, f (x + √(2 * D * t) * z) ∂gaussianReal 0 1) (𝓝[>] 0)
      (𝓝 (∫ _, f x ∂gaussianReal 0 1)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_
      (Eventually.of_forall fun t => ae_of_all _ fun z => hC _) (integrable_const _)
      (ae_of_all _ fun z => ?_)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hc : √(2 * D * t) ≠ 0 := sqrt_ne_zero'.2 (by positivity)
      have hqm : QuasiMeasurePreserving (fun z => x + √(2 * D * t) * z)
          (gaussianReal 0 1) volume := by
        refine ⟨by fun_prop, ?_⟩
        have hmap : (gaussianReal 0 1).map (fun z => x + √(2 * D * t) * z)
            = gaussianReal x (.mk (√(2 * D * t) ^ 2) (sq_nonneg _)) := by
          rw [show (fun z => x + √(2 * D * t) * z)
              = (fun z => x + z) ∘ (fun z => √(2 * D * t) * z) from rfl,
            ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
            gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
        rw [hmap]
        refine gaussianReal_absolutelyContinuous x fun h0 => hc ?_
        exact pow_eq_zero_iff two_ne_zero |>.1 (congrArg NNReal.toReal h0)
      exact hf.comp_quasiMeasurePreserving hqm
    · have h0 : Tendsto (fun t => x + √(2 * D * t) * z) (𝓝[>] 0) (𝓝 x) := by
        have hc : Continuous fun t => x + √(2 * D * t) * z := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact hx.tendsto.comp h0
  rw [integral_const, probReal_univ, one_smul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (heatSolution_eq_integral_gaussian hD ht f x hf).symm

end PhysicsMath.Mathematics

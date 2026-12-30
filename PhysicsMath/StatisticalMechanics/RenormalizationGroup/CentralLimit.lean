module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.MGFAnalytic

/-!
# The central limit theorem as a renormalization group

Add two independent copies of a random variable and divide by `√2`. This map on the
distributions is the simplest renormalization group transformation: a block of two degrees of
freedom is replaced by one, on the same scale. Among the distributions with mean `0` and variance
`1` its only fixed point is the normal distribution, and every such distribution flows to it
(universality). The `n`-th cumulant is multiplied by `2^{1 - n/2}` in every step: the mean grows
(it is relevant), the variance stays (marginal), and all higher cumulants shrink (irrelevant).

## Physical assumptions
None; this is probability theory. The independence of the two blocks is built into the map.

## Main definitions
- `blockStep μ`: the distribution of `(X + Y) / √2` for independent `X, Y` with distribution `μ`
- `cumulant n μ`: the `n`-th derivative at `0` of `log E[exp (t X)]`

## Main results
- `charFun_blockStep`: `φ'(t) = φ(t / √2)²`
- `tendsto_blockStep`: the iteration converges to the normal distribution
- `blockStep_eq_self_iff`: the normal distribution is the only fixed point
- `cumulant_blockStep`, `cumulant_iterate_blockStep`: `κ_n' = 2^{1 - n/2} κ_n`
- `cumulant_one`, `cumulant_two`: the first two cumulants are mean and variance

## Not covered
Cumulants of distributions without all exponential moments; the stable laws, which are fixed
points with infinite variance; correlated variables.

## References
- K. G. Wilson, *Renormalization group and critical phenomena. I. Renormalization group and the
  Kadanoff scaling picture*, Phys. Rev. B 4, 3174 (1971)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Function Complex
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.RenormalizationGroup

/-- The distribution of `(X + Y) / √2` for two independent variables with the distribution `μ`. -/
noncomputable def blockStep (μ : Measure ℝ) : Measure ℝ := (μ ∗ μ).map fun x => x / √2

instance isProbabilityMeasure_blockStep (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (blockStep μ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

instance isProbabilityMeasure_iterate_blockStep (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (blockStep^[n] μ) := by
  induction n with
  | zero => assumption
  | succ n ih => rw [iterate_succ_apply']; infer_instance

/-- The characteristic function after one step, `φ'(t) = φ(t / √2)²`. -/
theorem charFun_blockStep (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    charFun (blockStep μ) t = charFun μ (t / √2) ^ 2 := by
  have h : blockStep μ = (μ ∗ μ).map (fun x => (√2)⁻¹ * x) := by
    simp only [blockStep, div_eq_inv_mul]
  rw [h, charFun_map_mul, charFun_conv, ← sq, div_eq_inv_mul]

private theorem charFun_iterate_blockStep (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    (t : ℝ) :
    charFun (blockStep^[n] μ) t = charFun μ ((√((2 ^ n : ℕ) : ℝ))⁻¹ * t) ^ 2 ^ n := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', charFun_blockStep, ih, ← pow_mul, ← pow_succ]
    have h : √((2 ^ (n + 1) : ℕ) : ℝ) = √((2 ^ n : ℕ) : ℝ) * √2 := by
      push_cast
      rw [pow_succ, sqrt_mul (by positivity)]
    rw [h, mul_inv, div_eq_inv_mul, mul_assoc]

/-- **Universality**: every distribution with mean `0` and variance `1` flows to the normal
distribution (central limit theorem). -/
theorem tendsto_blockStep (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : ∫ x, x ∂μ = 0)
    (h1 : ∫ x, x ^ 2 ∂μ = 1) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n => ⟨blockStep^[n] μ, inferInstance⟩) atTop
      (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  simp only [ProbabilityMeasure.coe_mk]
  have h := (tendsto_charFun_inv_sqrt_mul_pow (P := μ) (X := id) aemeasurable_id h0
    (by simpa using h1) t).comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ)))
  rw [Measure.map_id] at h
  have hg : charFun (gaussianReal 0 1) t = cexp (-(t : ℂ) ^ 2 / 2) := by
    rw [charFun_gaussianReal]
    simp [neg_div]
  rw [hg]
  exact h.congr fun n => (charFun_iterate_blockStep μ n t).symm

theorem blockStep_gaussianReal : blockStep (gaussianReal 0 1) = gaussianReal 0 1 := by
  rw [blockStep, gaussianReal_conv_gaussianReal, gaussianReal_map_div_const]
  congr 1
  · simp
  · ext
    push_cast
    rw [sq_sqrt zero_le_two]
    norm_num

/-- **The only fixed point** with mean `0` and variance `1` is the normal distribution. -/
theorem blockStep_eq_self_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : ∫ x, x ∂μ = 0)
    (h1 : ∫ x, x ^ 2 ∂μ = 1) : blockStep μ = μ ↔ μ = gaussianReal 0 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ blockStep_gaussianReal⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hc := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 (tendsto_blockStep μ h0 h1) t
  simp only [ProbabilityMeasure.coe_mk, iterate_fixed h] at hc
  exact tendsto_nhds_unique tendsto_const_nhds hc

/-! ### Relevant and irrelevant perturbations -/

/-- The `n`-th cumulant, the `n`-th derivative at `0` of the logarithm of the moment generating
function. It is meaningful if `exp (t x)` is integrable for `t` near `0`. -/
noncomputable def cumulant (n : ℕ) (μ : Measure ℝ) : ℝ := iteratedDeriv n (cgf id μ) 0

variable {μ : Measure ℝ}

private theorem exp_blockStep (t : ℝ) :
    (fun p : ℝ × ℝ => Real.exp (t * ((p.1 + p.2) / √2)))
      = fun p => Real.exp (t / √2 * p.1) * Real.exp (t / √2 * p.2) := by
  funext p
  rw [← Real.exp_add]
  congr 1
  ring

private theorem blockStep_eq_map_prod [SFinite μ] :
    blockStep μ = (μ.prod μ).map fun p => (p.1 + p.2) / √2 := by
  rw [blockStep, Measure.conv, Measure.map_map (by fun_prop) (by fun_prop), Function.comp_def]

/-- All exponential moments stay finite. -/
theorem integrable_exp_blockStep [SFinite μ] (h : ∀ t, Integrable (fun x => Real.exp (t * x)) μ)
    (t : ℝ) : Integrable (fun x => Real.exp (t * x)) (blockStep μ) := by
  rw [blockStep_eq_map_prod, integrable_map_measure (by fun_prop) (by fun_prop)]
  simp only [comp_def, exp_blockStep]
  exact (h _).mul_prod (h _)

private theorem mgf_blockStep [SFinite μ] (t : ℝ) :
    mgf id (blockStep μ) t = mgf id μ (t / √2) ^ 2 := by
  rw [mgf, blockStep_eq_map_prod, integral_map (by fun_prop) (by fun_prop)]
  simp only [id, exp_blockStep]
  rw [integral_prod_mul (fun x => Real.exp (t / √2 * x)) fun x => Real.exp (t / √2 * x), sq, mgf]
  simp only [id]

private theorem contDiff_cgf (h : ∀ t, Integrable (fun x => Real.exp (t * x)) μ) (n : ℕ) :
    ContDiff ℝ n (cgf id μ) := by
  have hs : integrableExpSet id μ = Set.univ := Set.eq_univ_of_forall h
  have ha := analyticOnNhd_cgf (X := id) (μ := μ)
  rw [hs, interior_univ] at ha
  exact contDiff_iff_contDiffAt.2 fun x => (ha x trivial).contDiffAt

/-- Two blocks, each scaled by `1/√2` in each of `n` powers, give the factor `2^{1 - n/2}`. -/
theorem two_mul_inv_sqrt_two_pow (n : ℕ) : (2 : ℝ) * (√2)⁻¹ ^ n = 2 ^ (1 - (n : ℝ) / 2) := by
  rw [sqrt_eq_rpow, ← rpow_neg zero_le_two, ← rpow_mul_natCast zero_le_two, rpow_sub two_pos,
    rpow_one, div_eq_mul_inv (2 : ℝ) ((2 : ℝ) ^ ((n : ℝ) / 2)), ← rpow_neg zero_le_two]
  ring_nf

/-- **The `n`-th cumulant is multiplied by `2^{1 - n/2}`** in every step. -/
theorem cumulant_blockStep [SFinite μ] (h : ∀ t, Integrable (fun x => Real.exp (t * x)) μ)
    (n : ℕ) : cumulant n (blockStep μ) = (2 : ℝ) ^ (1 - (n : ℝ) / 2) * cumulant n μ := by
  have hc : cgf id (blockStep μ) = fun t => 2 * cgf id μ ((√2)⁻¹ * t) := by
    funext t
    rw [cgf, mgf_blockStep, Real.log_pow, inv_mul_eq_div, cgf, Nat.cast_ofNat]
  rw [cumulant, cumulant, hc, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul (contDiff_cgf h n), ← two_mul_inv_sqrt_two_pow]
  simp only [mul_zero, mul_assoc]

/-- After `k` steps the `n`-th cumulant has been multiplied by `2^{k (1 - n/2)}`: the mean is
relevant, the variance marginal, all higher cumulants are irrelevant. -/
theorem cumulant_iterate_blockStep [IsProbabilityMeasure μ]
    (h : ∀ t, Integrable (fun x => Real.exp (t * x)) μ) (n k : ℕ) :
    cumulant n (blockStep^[k] μ) = ((2 : ℝ) ^ (1 - (n : ℝ) / 2)) ^ k * cumulant n μ := by
  have hk : ∀ k t, Integrable (fun x => Real.exp (t * x)) (blockStep^[k] μ) := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [iterate_succ_apply']
      exact integrable_exp_blockStep ih
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', cumulant_blockStep (hk k), ih, pow_succ', mul_assoc]

/-- The first cumulant is the mean. -/
theorem cumulant_one [IsProbabilityMeasure μ] (h : ∀ t, Integrable (fun x => Real.exp (t * x)) μ) :
    cumulant 1 μ = ∫ x, x ∂μ := by
  have hs : integrableExpSet id μ = Set.univ := Set.eq_univ_of_forall h
  rw [cumulant, iteratedDeriv_one, deriv_cgf_zero (by rw [hs]; simp)]
  simp

/-- The second cumulant is the variance. -/
theorem cumulant_two [IsProbabilityMeasure μ] (h : ∀ t, Integrable (fun x => Real.exp (t * x)) μ) :
    cumulant 2 μ = variance id μ := by
  have hs : integrableExpSet id μ = Set.univ := Set.eq_univ_of_forall h
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id μ) := by rw [hs]; simp
  rw [cumulant, iteratedDeriv_two_cgf_eq_integral h0, variance_eq_integral aemeasurable_id,
    deriv_cgf_zero h0]
  simp

end PhysicsMath.StatisticalMechanics.RenormalizationGroup

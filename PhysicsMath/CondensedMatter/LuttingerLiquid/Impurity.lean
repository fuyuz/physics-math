module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# One impurity in a Luttinger liquid

A weak impurity adds `λ cos 2φ(0)` to the energy. Averaging the fluctuations of `φ(0)` with momenta
between `Λ/b` and `Λ`, which are Gaussian with the variance `(K/2) log b`, multiplies the term by
`b^{-K}`; the change of the scale of time, which restores the cutoff, multiplies it by `b`. So
`λ(b) = b^{1-K} λ` (Kane and Fisher): **for repulsion (`K < 1`) a weak impurity grows** and in the
end cuts the wire, while a weak link with the amplitude `t` between two halves shrinks,
`t(b) = b^{1-1/K} t`.

## Physical assumptions
- The impurity term `λ cos 2φ` (backscattering) and the Gaussian fluctuations of the field at the
  impurity with the variance `∫ (K/2k) dk` per momentum shell: inputs.
- **Only the lowest order** in `λ` (or `t`): the average of the exponential is replaced by the
  exponential of the average, and no other terms are generated. The flow holds while `λ(b)` is small
  compared with the cutoff.
- For the weak link the dual field has the variance with `1/K` instead of `K` (an input).

## Main results
- `integral_shell`: the variance `(K/2) log b`
- `average_cos_two_mul`: the Gaussian average gives the factor `b^{-K}`
- `rescaled_impurity`: `λ(b) = b^{1-K} λ`, `rescaled_weakLink`: `t(b) = b^{1-1/K} t`
- `tendsto_impurityStrength_atTop`, `tendsto_impurityStrength_zero`: growth for `K < 1`, decay for
  `K > 1`

## References
- C. L. Kane, M. P. A. Fisher, *Transport in a one-channel Luttinger liquid*, Phys. Rev. Lett.
  **68**, 1220 (1992)
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace PhysicsMath.CondensedMatter.LuttingerLiquid

variable {K Λ b lam φ : ℝ}

/-- The variance of the fluctuations with momenta in the shell `[Λ/b, Λ]` is `(K/2) log b`. -/
theorem integral_shell (K : ℝ) (hΛ : 0 < Λ) (hb : 0 < b) :
    ∫ k in Λ / b..Λ, K / (2 * k) = K / 2 * log b := by
  have e : (fun k : ℝ => K / (2 * k)) = fun k => K / 2 * k⁻¹ := by
    funext k
    ring
  rw [e, intervalIntegral.integral_const_mul, integral_inv_of_pos (div_pos hΛ hb) hΛ,
    div_div_cancel₀ hΛ.ne']

/-- The average of `cos 2(φ + η)` over a Gaussian `η` of variance `v` is `e^{-2v} cos 2φ`. -/
theorem integral_cos_two_mul_add (v : ℝ≥0) (φ : ℝ) :
    ∫ η, cos (2 * (φ + η)) ∂gaussianReal 0 v = exp (-(2 * v)) * cos (2 * φ) := by
  have h := charFun_gaussianReal (μ := 0) (v := v) 2
  rw [charFun_apply_real] at h
  have hi : Integrable (fun x : ℝ => Complex.exp ((2 : ℝ) * x * Complex.I))
      (gaussianReal 0 v) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h2 := congrArg (fun z => (Complex.exp ((2 * φ : ℝ) * Complex.I) * z).re) h
  have hre : ∫ η, cos (2 * (φ + η)) ∂gaussianReal 0 v
      = (∫ x : ℝ, Complex.exp ((2 * φ : ℝ) * Complex.I)
          * Complex.exp ((2 : ℝ) * x * Complex.I) ∂gaussianReal 0 v).re := by
    have h3 := integral_re (hi.const_mul (Complex.exp ((2 * φ : ℝ) * Complex.I)))
    simp only [RCLike.re_to_complex] at h3
    rw [← h3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← Complex.exp_add, ← Complex.ofReal_mul, ← add_mul, ← Complex.ofReal_add,
      Complex.exp_ofReal_mul_I_re, mul_add]
  rw [hre, integral_const_mul, h2]
  have e : Complex.exp ((2 * φ : ℝ) * Complex.I)
        * Complex.exp ((2 : ℝ) * (0 : ℝ) * Complex.I - (v : ℝ) * (2 : ℝ) ^ 2 / 2)
      = (exp (-(2 * v)) : ℝ) * Complex.exp ((2 * φ : ℝ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- **Averaging the fast modes multiplies `cos 2φ` by `b^{-K}`.** -/
theorem average_cos_two_mul (hK : 0 ≤ K) (hb : 1 ≤ b) (φ : ℝ) :
    ∫ η, cos (2 * (φ + η)) ∂gaussianReal 0 (K / 2 * log b).toNNReal
      = b ^ (-K) * cos (2 * φ) := by
  have h : 0 ≤ K / 2 * log b := mul_nonneg (by positivity) (log_nonneg hb)
  rw [integral_cos_two_mul_add, Real.coe_toNNReal _ h, rpow_def_of_pos (by linarith)]
  congr 2
  ring

/-- The strength `b^{1-K} λ` of the impurity at the scale `b`. -/
noncomputable def impurityStrength (K lam b : ℝ) : ℝ := b ^ (1 - K) * lam

/-- **The flow of a weak impurity**: average over the fast modes and rescale the time by `b`. -/
theorem rescaled_impurity (hK : 0 ≤ K) (hb : 1 ≤ b) (lam φ : ℝ) :
    b * ∫ η, lam * cos (2 * (φ + η)) ∂gaussianReal 0 (K / 2 * log b).toNNReal
      = impurityStrength K lam b * cos (2 * φ) := by
  rw [integral_const_mul, average_cos_two_mul hK hb, impurityStrength,
    sub_eq_add_neg, rpow_add (by linarith), rpow_one]
  ring

/-- **The flow of a weak link** between two halves: `t(b) = b^{1-1/K} t`. -/
theorem rescaled_weakLink (hK : 0 ≤ K) (hb : 1 ≤ b) (t θ : ℝ) :
    b * ∫ η, t * cos (2 * (θ + η)) ∂gaussianReal 0 (K⁻¹ / 2 * log b).toNNReal
      = impurityStrength K⁻¹ t b * cos (2 * θ) :=
  rescaled_impurity (inv_nonneg.2 hK) hb t θ

/-- For `K < 1` a weak impurity grows without bound. -/
theorem tendsto_impurityStrength_atTop (hK : K < 1) (hlam : 0 < lam) :
    Tendsto (impurityStrength K lam) atTop atTop :=
  (tendsto_rpow_atTop (sub_pos.2 hK)).atTop_mul_const hlam

/-- For `K > 1` it flows to zero. -/
theorem tendsto_impurityStrength_zero (hK : 1 < K) (lam : ℝ) :
    Tendsto (impurityStrength K lam) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.2 hK)).mul_const lam
  rw [zero_mul] at h
  refine h.congr fun b => ?_
  rw [impurityStrength, neg_sub]

/-- For repulsion (`0 < K < 1`) a weak link flows to zero: the wire is cut. -/
theorem tendsto_weakLink_zero (hK0 : 0 < K) (hK : K < 1) (t : ℝ) :
    Tendsto (impurityStrength K⁻¹ t) atTop (𝓝 0) :=
  tendsto_impurityStrength_zero ((one_lt_inv₀ hK0).2 hK) t

end PhysicsMath.CondensedMatter.LuttingerLiquid

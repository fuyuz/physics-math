module

public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Moments.Variance
public import PhysicsMath.Mathematics.HeatKernel
public import Mathlib.Probability.BrownianMotion.Basic

/-!
# From the random walk to diffusion

A walker makes independent steps with mean `0` and variance `a²`, one per time `τ`. After `n` steps
its mean square displacement is `a² n`. If `τ → 0` with `D = a²/(2τ)` fixed, its position at time
`t` converges in distribution to a Gaussian variable of variance `2Dt`, whose density is the heat
kernel. So the probability density obeys the diffusion equation `∂ₜp = D ∂ₓ²p`
(`Mathematics/HeatKernel.lean`, which also treats a general initial density).

The limit has no velocity: the mean square of `(W(t + h) - W(t))/h` is `1/h` for Brownian motion.

## Physical assumptions
None. The random walk is a model of its own, and the results are theorems of probability. The
equation of motion of a Brownian particle with mass is the postulate of `Postulates.lean`.

## Main definitions
- `walkPosition`: the position at time `t` of a walker whose steps have the size `√(2Dτ)`

## Main results
- `integral_sq_randomWalk`: `⟨x²⟩ = a² n`
- `tendstoInDistribution_walkPosition`: the diffusion limit
- `gaussianReal_eq_withDensity_heatKernel`: the limit has the density `heatKernel D t`
- `integral_sq_difference_quotient`: Brownian paths have no velocity in mean square

## References
- A. Einstein, *Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in
  ruhenden Flüssigkeiten suspendierten Teilchen*, Ann. Phys. **322**, 549 (1905)
- L. C. Evans, *Partial Differential Equations*, §2.3
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Filter Set PhysicsMath.Mathematics
open scoped NNReal Topology

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The mean square displacement of a random walk**: after `n` independent steps with mean `0`
and variance `a²` it is `n a²`. -/
theorem integral_sq_randomWalk {X : ℕ → Ω → ℝ} {a : ℝ} (hX : ∀ k, MemLp (X k) 2 P)
    (hind : iIndepFun X P) (hmean : ∀ k, P[X k] = 0) (hvar : ∀ k, Var[X k; P] = a ^ 2) (n : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range n, X k ω) ^ 2 ∂P = n * a ^ 2 := by
  have hsum : ∫ ω, ∑ k ∈ Finset.range n, X k ω ∂P = 0 := by
    rw [integral_finsetSum _ fun k _ => (hX k).integrable one_le_two]
    exact Finset.sum_eq_zero fun k _ => hmean k
  have hm : AEMeasurable (fun ω => ∑ k ∈ Finset.range n, X k ω) P :=
    Finset.aemeasurable_fun_sum _ fun k _ => (hX k).aestronglyMeasurable.aemeasurable
  rw [← variance_of_integral_eq_zero hm hsum]
  have h := IndepFun.variance_sum (μ := P) (X := X) (s := Finset.range n) (fun k _ => hX k)
    fun i _ j _ hij => hind.indepFun hij
  rw [show (fun ω => ∑ k ∈ Finset.range n, X k ω) = ∑ k ∈ Finset.range n, X k by
      funext ω; rw [Finset.sum_apply], h, Finset.sum_congr rfl fun k _ => hvar k,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The position at time `t` of a walker that takes a step `√(2Dτ) ξₖ` every time `τ`. For unit
variables `ξₖ`, the step has the variance `a² = 2Dτ`. -/
noncomputable def walkPosition (ξ : ℕ → Ω → ℝ) (D τ t : ℝ) (ω : Ω) : ℝ :=
  √(2 * D * τ) * ∑ k ∈ Finset.range ⌊t / τ⌋₊, ξ k ω

/-- **The diffusion limit**: if the steps are independent, identically distributed, with mean `0`
and variance `1`, then as `τ → 0` the position at time `t` converges in distribution to the Gaussian
variable of variance `2Dt`. -/
theorem tendstoInDistribution_walkPosition {ξ : ℕ → Ω → ℝ} (h0 : P[ξ 0] = 0)
    (h1 : P[ξ 0 ^ 2] = 1) (hind : iIndepFun ξ P) (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    {D t : ℝ} (hD : 0 ≤ D) (ht : 0 < t) :
    TendstoInDistribution (walkPosition ξ D · t) (𝓝[>] 0) id (fun _ => P)
      (gaussianReal 0 (2 * D * t).toNNReal) := by
  set n : ℝ → ℕ := fun τ => ⌊t / τ⌋₊ with hn
  have hn_top : Tendsto n (𝓝[>] 0) atTop := by
    exact tendsto_nat_floor_atTop.comp ((tendsto_inv_nhdsGT_zero.const_mul_atTop ht).congr
      fun τ => (div_eq_mul_inv t τ).symm)
  -- The central limit theorem for the normalized sum.
  have hY : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum hY h0 h1 hind hident
  have hX : TendstoInDistribution (fun τ ω => (√(n τ))⁻¹ * ∑ k ∈ Finset.range (n τ), ξ k ω)
      (𝓝[>] 0) id (fun _ => P) (gaussianReal 0 1) :=
    { forall_aemeasurable := fun τ => hclt.forall_aemeasurable (n τ)
      aemeasurable_limit := aemeasurable_id
      tendsto := hclt.tendsto.comp hn_top }
  -- The factor in front of it converges.
  set c : ℝ → ℝ := fun τ => √(2 * D * τ) * √(n τ) with hc
  have hτn : Tendsto (fun τ => τ * n τ) (𝓝[>] 0) (𝓝 t) := by
    have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) ht.le).comp
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    refine h.congr fun τ => ?_
    simp only [Function.comp_apply, hn, div_inv_eq_mul, ← div_eq_mul_inv]
    rw [mul_comm]
  have hclim : Tendsto c (𝓝[>] 0) (𝓝 √(2 * D * t)) := by
    have h := (hτn.const_mul (2 * D)).sqrt
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    simp only [hc]
    rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg zero_le_two hD) hτ.le)]
    ring_nf
  have hcm : TendstoInMeasure P (fun τ _ => c τ) (𝓝[>] 0) (fun _ => √(2 * D * t)) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.tendsto_nhds.1 hclim ε hε] with τ hτ
    rw [Real.dist_eq] at hτ
    have : {_ω : Ω | ε ≤ ‖c τ - √(2 * D * t)‖} = ∅ := by
      ext
      simpa using hτ
    rw [this, measure_empty]
  have h := hX.continuous_comp_prodMk_of_tendstoInMeasure_const (g := fun x : ℝ × ℝ => x.2 * x.1)
    (by fun_prop) hcm fun _ => aemeasurable_const
  have heq : ∀ᶠ τ in 𝓝[>] 0,
      (fun ω => c τ * ((√(n τ))⁻¹ * ∑ k ∈ Finset.range (n τ), ξ k ω)) = walkPosition ξ D τ t := by
    filter_upwards [hn_top.eventually_ge_atTop 1] with τ hτ
    have h0 : √(n τ : ℝ) ≠ 0 := sqrt_ne_zero'.2 (by exact_mod_cast hτ)
    funext ω
    simp only [walkPosition, hc, hn] at h0 ⊢
    field_simp
  have hmeas : ∀ τ, AEMeasurable (walkPosition ξ D τ t) P := fun τ =>
    (Finset.aemeasurable_fun_sum _ fun k _ => (hident k).aemeasurable_fst).const_mul _
  have hlaw : (gaussianReal 0 1).map (fun x => √(2 * D * t) * id x)
      = gaussianReal 0 (2 * D * t).toNNReal := by
    simp only [id]
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    refine NNReal.eq ?_
    rw [Real.coe_toNNReal _ (mul_nonneg (mul_nonneg zero_le_two hD) ht.le)]
    exact sq_sqrt (mul_nonneg (mul_nonneg zero_le_two hD) ht.le)
  refine ⟨hmeas, aemeasurable_id, ?_⟩
  have htarget : ((gaussianReal 0 1).map fun x => √(2 * D * t) * id x).toProbabilityMeasure
      = ((gaussianReal 0 (2 * D * t).toNNReal).map id).toProbabilityMeasure := by
    refine Subtype.ext ?_
    simp only [hlaw, Measure.map_id]
  rw [← htarget]
  refine h.tendsto.congr' ?_
  filter_upwards [heq] with τ hτ
  refine Subtype.ext ?_
  simp only [hτ]

/-- The Gaussian distribution of variance `2Dt` has the heat kernel as its density, which solves
the diffusion equation (`hasDerivAt_heatKernel_time`, `hasDerivAt_heatKernelDeriv`). -/
theorem gaussianReal_eq_withDensity_heatKernel {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    gaussianReal 0 (2 * D * t).toNNReal
      = volume.withDensity fun x => ENNReal.ofReal (heatKernel D t x) := by
  have hv : (2 * D * t).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    positivity
  rw [gaussianReal_of_var_ne_zero 0 hv]
  congr 1
  funext x
  rw [gaussianPDF, heatKernel_eq_gaussianPDFReal (mul_pos hD ht).le]

omit [IsProbabilityMeasure P] in
/-- **Brownian motion has no velocity**: the mean square of the difference quotient
`(W(t + h) - W(t)) / h` is `1/h`. -/
theorem integral_sq_difference_quotient {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (t : ℝ≥0) {h : ℝ≥0} (hh : h ≠ 0) :
    ∫ ω, ((W (t + h) ω - W t ω) / h) ^ 2 ∂P = (h : ℝ)⁻¹ := by
  have hlaw := hW.hasLaw_sub (t + h) t
  have hv : ((nnDist (t + h).val t.val : ℝ≥0) : ℝ) = h := by
    rw [coe_nnDist, Real.dist_eq]
    change |((t + h : ℝ≥0) : ℝ) - (t : ℝ)| = h
    rw [NNReal.coe_add, add_sub_cancel_left]
    exact abs_of_nonneg h.coe_nonneg
  have hsq : ∫ ω, (W (t + h) ω - W t ω) ^ 2 ∂P = h := by
    have h1 : ∫ ω, (W (t + h) - W t) ω ∂P = 0 := by
      rw [hlaw.integral_eq, integral_id_gaussianReal]
    have h2 := variance_of_integral_eq_zero hlaw.aemeasurable h1
    rw [hlaw.variance_eq, variance_id_gaussianReal, hv] at h2
    exact h2.symm
  have h0 : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  simp only [div_pow]
  rw [integral_div, hsq]
  field_simp

end PhysicsMath.StatisticalMechanics.BrownianMotion

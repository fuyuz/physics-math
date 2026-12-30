module

public import PhysicsMath.Mathematics.GaussianLength
public import PhysicsMath.Mathematics.RandomUnitVectors
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Porter and Thomas: the strengths of resonances fluctuate strongly

An eigenvector of the Hamiltonian of a complicated system is a random unit vector `ψ`. The width
of a resonance in a given decay channel `c` is proportional to `|⟪c, ψ⟫|²`. Without time reversal
symmetry (`ψ ∈ ℂ^N`) the probability that `|⟪c, ψ⟫|²` exceeds `x` is exactly `(1 - x)^{N-1}`, so
that `N |⟪c, ψ⟫|²` has in the limit the exponential distribution. With it (`ψ ∈ ℝ^N`)
`N ψ₁²` tends to the square of a standard Gaussian variable (**Porter and Thomas**): small widths
are very probable, and the widths scatter over orders of magnitude.

## Physical assumptions
That the eigenvectors of the Hamiltonian of a complicated system are distributed like random unit
vectors without preferred direction is a **statistical assumption**, an input (conjectured for
quantum systems whose classical motion is chaotic, not proved). Everything that follows from it is
exact. That a width is proportional to the square of an overlap is an input that describes the
decay.

A random real unit vector is defined here as a standard Gaussian vector divided by its length.

## Main results
- `probability_lt_sq_norm_inner`: `P (|⟪b i, ψ⟫|² > x) = (1 - x)^{N-1}`
- `tendsto_probability_porterThomas`: `P (N |ψ_i|² > x) → e^{-x}`
- `integral_comp_realUnitVector_orthogonal`: the real unit vector has no preferred direction
- `tendsto_integral_porterThomas_real`: `N ψ₁²` tends to the square of a Gaussian variable

## Not covered
The distribution of the sum of several channels; the correlation of the widths with the level
spacing.

## References
- C. E. Porter, R. G. Thomas, *Fluctuations of Nuclear Reaction Widths*, Phys. Rev. **104**, 483
  (1956)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Set Real WithLp PhysicsMath.Mathematics
open scoped Topology InnerProductSpace

namespace PhysicsMath.QuantumMechanics.QuantumChaos

/-! ### Without time reversal symmetry -/

/-- The length squared of a Gaussian vector in the plane is exponentially distributed. -/
private theorem integral_indicator_sq_add_sq {t : ℝ} (ht : 0 ≤ t) :
    ∫ g, (if t < ∑ i, g i ^ 2 then (1 : ℝ) else 0) ∂stdGaussianPi (Fin 2) = exp (-t / 2) := by
  have h : ∀ g : Fin 2 → ℝ, (if t < ∑ i, g i ^ 2 then (1 : ℝ) else 0)
      = (Ioi (√t)).indicator 1 (√(∑ i, g i ^ 2)) := fun g => by
    rw [indicator_apply]
    exact ite_cond_congr (propext (sqrt_lt_sqrt_iff ht).symm)
  simp only [h]
  rw [integral_length_two]
  have h' : ∀ r : ℝ, (r * exp (-r ^ 2 / 2)) • (Ioi (√t)).indicator (1 : ℝ → ℝ) r
      = (Ioi (√t)).indicator (fun r => r * exp (-r ^ 2 / 2)) r := fun r => by
    by_cases hr : r ∈ Ioi (√t) <;> simp [hr]
  simp only [h']
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right (sqrt_nonneg t)]
  have hd : ∀ r : ℝ, HasDerivAt (fun r => -exp (-r ^ 2 / 2)) (r * exp (-r ^ 2 / 2)) r := by
    intro r
    refine (((hasDerivAt_pow 2 r).neg.div_const 2).exp).neg.congr_deriv ?_
    simp only [Pi.neg_apply]
    push_cast
    ring
  have hlim : Tendsto (fun r : ℝ => -exp (-r ^ 2 / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => r ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
    have h2 := (tendsto_exp_neg_atTop_nhds_zero.comp h1).neg
    rw [neg_zero] at h2
    refine h2.congr fun r => ?_
    rw [Function.comp_apply, neg_div]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hd r)
    (fun r hr => mul_nonneg ((sqrt_nonneg t).trans (le_of_lt hr)) (exp_pos _).le) hlim,
    sq_sqrt ht]
  ring

private theorem integral_exp_neg_mul_sq_gaussianReal {c : ℝ} (hc : 0 ≤ c) :
    ∫ x, exp (-(c * x ^ 2) / 2) ∂gaussianReal 0 1 = (√(1 + c))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h : ∀ x : ℝ, gaussianPDFReal 0 1 x • exp (-(c * x ^ 2) / 2)
      = (√(2 * π))⁻¹ * exp (-((1 + c) / 2) * x ^ 2) := fun x => by
    rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 2
    ring
  simp only [h]
  have h1 : (0 : ℝ) < 1 + c := by linarith
  have e : π / ((1 + c) / 2) = 2 * π / (1 + c) := by field_simp
  rw [integral_const_mul, integral_gaussian, e, sqrt_div two_pi_pos.le]
  have h2 : √(2 * π) ≠ 0 := (sqrt_pos.2 two_pi_pos).ne'
  field_simp

/-- `P (|ψ_i|² > x) = (1 - x)^{N-1}` for a normalized complex Gaussian vector. -/
private theorem probability_lt_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x < 1) :
    (stdGaussianPi (ι × Fin 2)).real {g | x < ‖gaussianUnitVector g i‖ ^ 2}
      = (1 - x) ^ (Fintype.card ι - 1) := by
  have : Nonempty ι := ⟨i⟩
  set c : ℝ := x / (1 - x) with hc
  have h1x : 0 < 1 - x := by linarith
  have hc0 : 0 ≤ c := div_nonneg h0 h1x.le
  -- the two coordinates of the channel and all the others
  set Y : (ι × Fin 2 → ℝ) → ℝ :=
    fun g => ∑ j ∈ Finset.univ.erase i, (g (j, 0) ^ 2 + g (j, 1) ^ 2) with hY
  have hY0 : ∀ g, 0 ≤ Y g := fun g => Finset.sum_nonneg fun j _ => by positivity
  have hnorm : ∀ g : ι × Fin 2 → ℝ, ‖toLp 2 (complexVector g)‖ ^ 2
      = g (i, 0) ^ 2 + g (i, 1) ^ 2 + Y g ∧
      ‖complexVector g i‖ ^ 2 = g (i, 0) ^ 2 + g (i, 1) ^ 2 := by
    intro g
    have h : ∀ j, ‖complexVector g j‖ ^ 2 = g (j, 0) ^ 2 + g (j, 1) ^ 2 := fun j => by
      rw [complexVector, mul_comm, Complex.sq_norm, Complex.normSq_add_mul_I]
    refine ⟨?_, h i⟩
    rw [EuclideanSpace.norm_sq_eq]
    simp only [h]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hae : ∀ᵐ g ∂stdGaussianPi (ι × Fin 2),
      (x < ‖gaussianUnitVector g i‖ ^ 2 ↔ c * Y g < g (i, 0) ^ 2 + g (i, 1) ^ 2) := by
    filter_upwards [ae_toLp_complexVector_ne_zero (ι := ι)] with g hg
    have hpos : 0 < ‖toLp 2 (complexVector g)‖ ^ 2 := pow_pos (norm_pos_iff.2 hg) 2
    have e : ‖gaussianUnitVector g i‖ ^ 2
        = (g (i, 0) ^ 2 + g (i, 1) ^ 2) / ‖toLp 2 (complexVector g)‖ ^ 2 := by
      rw [gaussianUnitVector, PiLp.smul_apply, norm_smul, mul_pow, norm_inv, norm_norm, inv_pow,
        inv_mul_eq_div, ← (hnorm g).2]
    rw [e, lt_div_iff₀ hpos, (hnorm g).1, hc, div_mul_eq_mul_div, div_lt_iff₀ h1x]
    constructor <;> intro h <;> linarith
  set F : (ι × Fin 2 → ℝ) → ℝ :=
    fun g => if c * Y g < g (i, 0) ^ 2 + g (i, 1) ^ 2 then 1 else 0 with hF
  have hYm : Measurable Y := by
    rw [hY]
    fun_prop
  have hFm : Measurable F :=
    Measurable.ite (measurableSet_lt (hYm.const_mul c) (by fun_prop)) measurable_const
      measurable_const
  have hFi : Integrable F (stdGaussianPi (ι × Fin 2)) :=
    Integrable.of_bound hFm.aestronglyMeasurable 1 (.of_forall fun g => by
      simp only [hF]
      split_ifs <;> simp)
  have hreal : (stdGaussianPi (ι × Fin 2)).real {g | x < ‖gaussianUnitVector g i‖ ^ 2}
      = ∫ g, F g ∂stdGaussianPi (ι × Fin 2) := by
    have hm : MeasurableSet {g : ι × Fin 2 → ℝ | x < ‖gaussianUnitVector g i‖ ^ 2} := by
      refine measurableSet_lt measurable_const (Measurable.pow_const (Measurable.norm ?_) 2)
      exact ((PiLp.continuous_apply 2 _ i).measurable).comp measurable_gaussianUnitVector
    rw [← integral_indicator_one hm]
    refine integral_congr_ae ?_
    filter_upwards [hae] with g hg
    simp only [indicator_apply, mem_ofPred_eq, hg, Pi.one_apply, hF]
  -- integrate out the channel
  have hupd : ∀ (g : ι × Fin 2 → ℝ) (a b : ℝ),
      F (Function.update (Function.update g (i, 0) a) (i, 1) b)
        = if c * Y g < a ^ 2 + b ^ 2 then 1 else 0 := by
    intro g a b
    have hYu : Y (Function.update (Function.update g (i, 0) a) (i, 1) b) = Y g := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simp [Function.update_of_ne, hne]
    simp only [hF, hYu]
    rw [Function.update_of_ne (by simp), Function.update_self, Function.update_self]
  have hinner : ∀ g : ι × Fin 2 → ℝ, ∫ a, ∫ b,
      F (Function.update (Function.update g (i, 0) a) (i, 1) b) ∂gaussianReal 0 1
        ∂gaussianReal 0 1 = ∏ k : ι × Fin 2,
          if k.1 = i then 1 else exp (-(c * g k ^ 2) / 2) := by
    intro g
    have h2 : ∫ p : Fin 2 → ℝ, (if c * Y g < ∑ k, p k ^ 2 then (1 : ℝ) else 0)
          ∂stdGaussianPi (Fin 2)
        = ∫ a, ∫ b, (if c * Y g < a ^ 2 + b ^ 2 then (1 : ℝ) else 0) ∂gaussianReal 0 1
          ∂gaussianReal 0 1 := by
      have h := measurePreserving_finTwoArrow (gaussianReal 0 1)
      have hi : Integrable (fun q : ℝ × ℝ => if c * Y g < q.1 ^ 2 + q.2 ^ 2 then (1 : ℝ) else 0)
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
        refine Integrable.of_bound (Measurable.ite (measurableSet_lt measurable_const
          (by fun_prop)) measurable_const measurable_const).aestronglyMeasurable 1
          (.of_forall fun q => ?_)
        split_ifs <;> simp
      rw [integral_integral
        (f := fun a b => if c * Y g < a ^ 2 + b ^ 2 then (1 : ℝ) else 0) hi,
        ← h.integral_comp (MeasurableEquiv.finTwoArrow).measurableEmbedding]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [MeasurableEquiv.finTwoArrow_apply, Fin.sum_univ_two]
    have h3 : ∀ j : ι, (∏ s : Fin 2, if j = i then 1 else exp (-(c * g (j, s) ^ 2) / 2))
        = if j = i then 1 else exp (-(c * (g (j, 0) ^ 2 + g (j, 1) ^ 2)) / 2) := fun j => by
      rw [Fin.prod_univ_two]
      split_ifs
      · rw [mul_one]
      · rw [← exp_add]
        congr 1
        ring
    simp only [hupd]
    rw [← h2, integral_indicator_sq_add_sq (mul_nonneg hc0 (hY0 g)), Fintype.prod_prod_type]
    simp only [h3]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl, one_mul,
      Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj), ← exp_sum]
    congr 1
    rw [hY, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  have hstep : ∫ g, F g ∂stdGaussianPi (ι × Fin 2)
      = ∫ g, ∏ k : ι × Fin 2, (if k.1 = i then 1 else exp (-(c * g k ^ 2) / 2))
        ∂stdGaussianPi (ι × Fin 2) := by
    rw [integral_stdGaussianPi_eq_integral_update (i, 0) hFi]
    have hm0 := measurePreserving_update_stdGaussianPi (κ := ι × Fin 2) (i, 0)
    have hGi : Integrable (fun g => ∫ a, F (Function.update g (i, 0) a) ∂gaussianReal 0 1)
        (stdGaussianPi (ι × Fin 2)) :=
      (hm0.integrable_comp_of_integrable hFi).integral_prod_left
    rw [integral_stdGaussianPi_eq_integral_update (i, 1) hGi]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only
    have hpair : Integrable (fun q : ℝ × ℝ =>
        F (Function.update (Function.update g (i, 1) q.1) (i, 0) q.2))
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      refine Integrable.of_bound (hFm.comp ?_).aestronglyMeasurable 1 (.of_forall fun q => ?_)
      · exact measurable_update'.comp
          ((measurable_update'.comp (measurable_const.prodMk measurable_fst)).prodMk
            measurable_snd)
      · simp only [hF]
        split_ifs <;> simp
    rw [integral_integral_swap (f := fun b a =>
      F (Function.update (Function.update g (i, 1) b) (i, 0) a)) hpair, ← hinner g]
    refine integral_congr_ae (.of_forall fun a => integral_congr_ae (.of_forall fun b => ?_))
    exact congrArg F (Function.update_comm (by simp) _ _ _)
  rw [hreal, hstep, integral_fintype_prod_eq_prod
    (f := fun (k : ι × Fin 2) (y : ℝ) => if k.1 = i then (1 : ℝ) else exp (-(c * y ^ 2) / 2))]
  have hone : ∀ k : ι × Fin 2, ∫ y, (if k.1 = i then (1 : ℝ) else exp (-(c * y ^ 2) / 2))
      ∂gaussianReal 0 1 = if k.1 = i then 1 else (√(1 + c))⁻¹ := fun k => by
    split_ifs
    · simp
    · exact integral_exp_neg_mul_sq_gaussianReal hc0
  have h1c : (√(1 + c))⁻¹ * (√(1 + c))⁻¹ = 1 - x := by
    have e : 1 + c = (1 - x)⁻¹ := by
      rw [hc]
      field_simp
      ring
    rw [← mul_inv, mul_self_sqrt (by linarith), e, inv_inv]
  simp only [hone, Fintype.prod_prod_type, Fin.prod_univ_two]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl, mul_one,
    one_mul, Finset.prod_congr rfl (g := fun _ => 1 - x) fun j hj => by
      rw [ite_eq_right (Finset.ne_of_mem_erase hj), h1c], Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- **The distribution of one component of a random unit vector** of `ℂ^N`: the probability that
`|⟪b i, ψ⟫|²` exceeds `x` is `(1 - x)^{N-1}`. -/
theorem probability_lt_sq_norm_inner {K ι : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [MeasurableSpace K] [BorelSpace K]
    [Fintype ι] {μ : Measure K} (hμ : IsInvariantSphereMeasure μ) (b : OrthonormalBasis ι ℂ K)
    (i : ι) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    μ.real {ψ | x < ‖⟪b i, ψ⟫_ℂ‖ ^ 2} = (1 - x) ^ (Fintype.card ι - 1) := by
  classical
  have : Nonempty ι := ⟨i⟩
  have := hμ.isProbabilityMeasure
  have hm : Measurable b.repr := b.repr.continuous.measurable
  have hinv : IsInvariantSphereMeasure (μ.map b.repr) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 this, ?_, fun W =>
      ⟨W.continuous.measurable, ?_⟩⟩
    · have hS : MeasurableSet {x : EuclideanSpace ℂ ι | ‖x‖ = 1} :=
        (isClosed_eq continuous_norm continuous_const).measurableSet
      refine (ae_map_iff hm.aemeasurable hS).2 ?_
      filter_upwards [hμ.ae_norm_eq_one] with ψ hψ
      rw [b.repr.norm_map, hψ]
    · set V : K ≃ₗᵢ[ℂ] K := (b.repr.trans W).trans b.repr.symm with hV
      have e : W ∘ b.repr = b.repr ∘ V := by
        funext ψ
        simp [hV]
      rw [Measure.map_map W.continuous.measurable hm, e,
        ← Measure.map_map hm V.continuous.measurable, (hμ.measurePreserving V).map_eq]
  have hset : MeasurableSet {z : EuclideanSpace ℂ ι | x < ‖z i‖ ^ 2} :=
    measurableSet_lt measurable_const
      (((PiLp.continuous_apply 2 _ i).norm.pow 2).measurable)
  have h : μ.real {ψ | x < ‖⟪b i, ψ⟫_ℂ‖ ^ 2}
      = (μ.map b.repr).real {z | x < ‖z i‖ ^ 2} := by
    rw [map_measureReal_apply hm hset]
    congr 1
    ext ψ
    simp only [mem_ofPred_eq, preimage_ofPred_eq, b.repr_apply_apply]
  rw [h, hinv.unique isInvariantSphereMeasure_gaussianUnitVector,
    map_measureReal_apply measurable_gaussianUnitVector hset]
  exact probability_lt_gaussian i h0 h1

/-- **The Porter–Thomas distribution without time reversal symmetry**: `N |ψ_i|²` is in the limit
of large `N` exponentially distributed. -/
theorem tendsto_probability_porterThomas
    {μ : ∀ n : ℕ, Measure (EuclideanSpace ℂ (Fin (n + 1)))}
    (hμ : ∀ n, IsInvariantSphereMeasure (μ n)) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (μ n).real {ψ | x < ((n : ℝ) + 1) * ‖ψ 0‖ ^ 2}) atTop
      (𝓝 (exp (-x))) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => (1 + -x / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)) atTop
      (𝓝 (exp (-x))) :=
    (tendsto_one_add_div_pow_exp (-x)).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => 1 + -x / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (hcast.const_div_atTop (-x)).const_add 1
  have h3 := h1.div h2 one_ne_zero
  rw [div_one] at h3
  refine h3.congr' ?_
  filter_upwards [hcast.eventually_gt_atTop x] with n hn
  have hpos : (0 : ℝ) < n + 1 := by positivity
  have hlt : x / ((n : ℝ) + 1) < 1 := (div_lt_one hpos).2 hn
  have hne : 1 + -x / ((n : ℝ) + 1) ≠ 0 := by
    rw [neg_div]
    linarith
  have h := probability_lt_sq_norm_inner (hμ n) (EuclideanSpace.basisFun (Fin (n + 1)) ℂ) 0
    (div_nonneg hx hpos.le) hlt
  simp only [EuclideanSpace.basisFun_inner, Fintype.card_fin, Nat.add_sub_cancel] at h
  have hs : {ψ : EuclideanSpace ℂ (Fin (n + 1)) | x < ((n : ℝ) + 1) * ‖ψ 0‖ ^ 2}
      = {ψ | x / ((n : ℝ) + 1) < ‖ψ 0‖ ^ 2} := by
    ext ψ
    rw [mem_ofPred_eq, mem_ofPred_eq, div_lt_iff₀' hpos]
  rw [hs, h, Pi.div_apply]
  push_cast
  rw [pow_succ, mul_div_assoc, div_self hne, mul_one, neg_div, ← sub_eq_add_neg]

/-! ### With time reversal symmetry -/

/-- A random real unit vector: a Gaussian vector divided by its length. -/
noncomputable def realUnitVector {ι : Type*} [Fintype ι] (g : ι → ℝ) : ι → ℝ :=
  fun i => g i / √(∑ j, g j ^ 2)

/-- **The random real unit vector has no preferred direction.** -/
theorem integral_comp_realUnitVector_orthogonal {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Matrix ι ι ℝ} (hO : O ∈ orthogonalGroup ι ℝ)
    (f : (ι → ℝ) → E) :
    ∫ g, f (O *ᵥ realUnitVector g) ∂stdGaussianPi ι
      = ∫ g, f (realUnitVector g) ∂stdGaussianPi ι := by
  have hOO : O * Oᵀ = 1 := (mem_orthogonalGroup_iff ι ℝ).1 hO
  have hOO' : Oᵀ * O = 1 := mul_eq_one_comm.1 hOO
  rw [← integral_comp_mulVec_stdGaussianPi hOO fun g => f (realUnitVector g)]
  refine integral_congr_ae (.of_forall fun g => congrArg f ?_)
  have hn : ∑ j, (O *ᵥ g) j ^ 2 = ∑ j, g j ^ 2 := by
    have h : (O *ᵥ g) ⬝ᵥ (O *ᵥ g) = g ⬝ᵥ g := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hOO', one_mulVec]
    simpa only [dotProduct, sq] using h
  have e : ∀ h : ι → ℝ, realUnitVector h = (√(∑ j, h j ^ 2))⁻¹ • h := fun h => by
    funext i
    rw [realUnitVector, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
  rw [e, e, hn, mulVec_smul]

/-- **The Porter–Thomas distribution with time reversal symmetry**: `N ψ₁²` tends in distribution
to the square of a standard Gaussian variable. -/
theorem tendsto_integral_porterThomas_real (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ => ∫ g, f (((n : ℝ) + 1) * realUnitVector g 0 ^ 2)
        ∂stdGaussianPi (Fin (n + 1))) atTop
      (𝓝 (∫ x, f (x ^ 2) ∂gaussianReal 0 1)) := by
  set P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1 with hP
  set X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i ^ 2 with hX
  have heval : ∀ i, MeasurePreserving (fun ω : ℕ → ℝ => ω i) P (gaussianReal 0 1) := fun i =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ x => x)
      fun _ => measurable_id
  have hmem : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have h2 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h
    simpa using h
  have hint : Integrable (X 0) P := (heval 0).integrable_comp_of_integrable hmem
  have hlaw := strong_law_ae_real X hint
    (fun i j hij => (hind.indepFun hij).comp (measurable_id.pow_const 2)
      (measurable_id.pow_const 2))
    fun i => (IdentDistrib.mk (heval i).measurable.aemeasurable
      (heval 0).measurable.aemeasurable (by rw [(heval i).map_eq, (heval 0).map_eq])).comp
      (measurable_id.pow_const 2)
  have hEX : ∫ ω, X 0 ω ∂P = 1 := by
    rw [← h2, ← (heval 0).map_eq, integral_map (heval 0).measurable.aemeasurable
      (by fun_prop)]
  rw [hEX] at hlaw
  -- the finite-dimensional vectors are the first coordinates of the sequence
  have hfin : ∀ n : ℕ, ∫ g, f (((n : ℝ) + 1) * realUnitVector g 0 ^ 2)
      ∂stdGaussianPi (Fin (n + 1))
      = ∫ ω, f (ω 0 ^ 2 / ((∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℕ))) ∂P := by
    intro n
    have hm : Measurable fun (ω : ℕ → ℝ) (i : Fin (n + 1)) => ω i :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    have hmap : P.map (fun ω (i : Fin (n + 1)) => ω i) = stdGaussianPi (Fin (n + 1)) := by
      have h := (iIndepFun_iff_map_fun_eq_pi_map
        (f := fun (i : Fin (n + 1)) (ω : ℕ → ℝ) => ω i)
        (fun i => (heval i).measurable.aemeasurable)).1 (hind.precomp Fin.val_injective)
      rw [h]
      exact congrArg Measure.pi (funext fun i => (heval i).map_eq)
    have hfm : Measurable fun g : Fin (n + 1) → ℝ =>
        f (((n : ℝ) + 1) * realUnitVector g 0 ^ 2) := by
      unfold realUnitVector
      exact f.continuous.measurable.comp (by fun_prop)
    rw [← hmap, integral_map hm.aemeasurable hfm.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω => congrArg f ?_)
    rw [realUnitVector, div_pow, sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Fin.sum_univ_eq_sum_range (fun i => ω i ^ 2), Fin.val_zero]
    simp only [hX]
    push_cast
    rw [div_div_eq_mul_div, mul_div_assoc', mul_comm]
  simp only [hfin]
  have hlim : ∫ x, f (x ^ 2) ∂gaussianReal 0 1 = ∫ ω, f (ω 0 ^ 2) ∂P := by
    rw [← (heval 0).map_eq]
    exact integral_map (heval 0).measurable.aemeasurable
      (f.continuous.measurable.comp (measurable_id.pow_const 2)).aestronglyMeasurable
  rw [hlim]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => ?_)
    (integrable_const _) (fun n => .of_forall fun ω => f.norm_coe_le_norm _) ?_
  · refine (f.continuous.measurable.comp ?_).aestronglyMeasurable
    exact ((measurable_pi_apply 0).pow_const 2).div
      ((Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2).div_const _)
  · filter_upwards [hlaw] with ω hω
    have h := hω.comp (tendsto_add_atTop_nat 1)
    have h' := (tendsto_const_nhds (x := ω 0 ^ 2)).div h one_ne_zero
    rw [div_one] at h'
    exact (f.continuous.tendsto _).comp h'

end PhysicsMath.QuantumMechanics.QuantumChaos

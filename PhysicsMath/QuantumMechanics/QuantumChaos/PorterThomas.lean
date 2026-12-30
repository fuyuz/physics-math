module

public import PhysicsMath.Mathematics.EmpiricalMeasure
public import PhysicsMath.Mathematics.GaussianIntegrationByParts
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

/-- Two independent standard Gaussian variables: `P (a² + b² > t) = e^{-t/2}`. -/
private theorem integral_integral_indicator_sq_add_sq {t : ℝ} (ht : 0 ≤ t) :
    ∫ a, ∫ b, (if t < a ^ 2 + b ^ 2 then (1 : ℝ) else 0) ∂gaussianReal 0 1 ∂gaussianReal 0 1
      = exp (-t / 2) := by
  have h := measurePreserving_finTwoArrow (gaussianReal 0 1)
  have hi : Integrable (fun q : ℝ × ℝ => if t < q.1 ^ 2 + q.2 ^ 2 then (1 : ℝ) else 0)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine Integrable.of_bound (Measurable.ite (measurableSet_lt measurable_const
      (by fun_prop)) measurable_const measurable_const).aestronglyMeasurable 1
      (.of_forall fun q => ?_)
    split_ifs <;> simp
  rw [← integral_indicator_sq_add_sq ht,
    integral_integral (f := fun a b => if t < a ^ 2 + b ^ 2 then (1 : ℝ) else 0) hi,
    ← h.integral_comp (MeasurableEquiv.finTwoArrow).measurableEmbedding]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [MeasurableEquiv.finTwoArrow_apply, Fin.sum_univ_two]

/-- The sum of the squares of the coordinates of all channels but `i`. -/
private def otherChannels {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (g : ι × Fin 2 → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (g (j, 0) ^ 2 + g (j, 1) ^ 2)

/-- The share of one channel exceeds `x` if its length squared exceeds `x/(1 - x)` times that of
all the others. -/
private theorem lt_sq_norm_gaussianUnitVector_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i : ι} {x : ℝ} (h1 : x < 1) {g : ι × Fin 2 → ℝ} (hg : toLp 2 (complexVector g) ≠ 0) :
    x < ‖gaussianUnitVector g i‖ ^ 2
      ↔ x / (1 - x) * otherChannels i g < g (i, 0) ^ 2 + g (i, 1) ^ 2 := by
  have h : ∀ j, ‖complexVector g j‖ ^ 2 = g (j, 0) ^ 2 + g (j, 1) ^ 2 := fun j => by
    rw [complexVector, mul_comm, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hsum : ‖toLp 2 (complexVector g)‖ ^ 2
      = g (i, 0) ^ 2 + g (i, 1) ^ 2 + otherChannels i g := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [h]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hpos : 0 < ‖toLp 2 (complexVector g)‖ ^ 2 := pow_pos (norm_pos_iff.2 hg) 2
  have e : ‖gaussianUnitVector g i‖ ^ 2
      = (g (i, 0) ^ 2 + g (i, 1) ^ 2) / ‖toLp 2 (complexVector g)‖ ^ 2 := by
    rw [gaussianUnitVector, PiLp.smul_apply, norm_smul, mul_pow, norm_inv, norm_norm, inv_pow,
      inv_mul_eq_div, ← h]
  have h1x : 0 < 1 - x := by linarith
  rw [e, lt_div_iff₀ hpos, hsum, div_mul_eq_mul_div, div_lt_iff₀ h1x]
  constructor <;> intro h <;> linarith

/-- `E e^{-c Y/2} = (1 + c)^{-(N-1)}` for the sum `Y` of the squares of the other channels. -/
private theorem integral_exp_neg_mul_otherChannels {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {c : ℝ} (hc : 0 ≤ c) :
    ∫ g, exp (-(c * otherChannels i g) / 2) ∂stdGaussianPi (ι × Fin 2)
      = (1 + c)⁻¹ ^ (Fintype.card ι - 1) := by
  have hprod : ∀ g : ι × Fin 2 → ℝ, exp (-(c * otherChannels i g) / 2)
      = ∏ k : ι × Fin 2, if k.1 = i then 1 else exp (-(c * g k ^ 2) / 2) := fun g => by
    have h : ∀ j : ι, (∏ s : Fin 2, if j = i then 1 else exp (-(c * g (j, s) ^ 2) / 2))
        = if j = i then 1 else exp (-(c * (g (j, 0) ^ 2 + g (j, 1) ^ 2)) / 2) := fun j => by
      rw [Fin.prod_univ_two]
      split_ifs
      · rw [mul_one]
      · rw [← exp_add]
        congr 1
        ring
    rw [Fintype.prod_prod_type]
    simp only [h]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl, one_mul,
      Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj), ← exp_sum,
      otherChannels, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  have hone : ∀ k : ι × Fin 2, ∫ y, (if k.1 = i then (1 : ℝ) else exp (-(c * y ^ 2) / 2))
      ∂gaussianReal 0 1 = if k.1 = i then 1 else (√(1 + c))⁻¹ := fun k => by
    split_ifs
    · simp
    · exact integral_exp_neg_mul_sq_gaussianReal hc
  have h1c : (√(1 + c))⁻¹ * (√(1 + c))⁻¹ = (1 + c)⁻¹ := by
    rw [← mul_inv, mul_self_sqrt (by linarith)]
  simp only [hprod]
  rw [stdGaussianPi, integral_fintype_prod_eq_prod
    (f := fun (k : ι × Fin 2) (y : ℝ) => if k.1 = i then (1 : ℝ) else exp (-(c * y ^ 2) / 2))]
  simp only [hone, Fintype.prod_prod_type, Fin.prod_univ_two]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl, mul_one,
    one_mul, Finset.prod_congr rfl (g := fun _ => (1 + c)⁻¹) fun j hj => by
      rw [ite_eq_right (Finset.ne_of_mem_erase hj), h1c], Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- `P (|ψ_i|² > x) = (1 - x)^{N-1}` for a normalized complex Gaussian vector. -/
private theorem probability_lt_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x < 1) :
    (stdGaussianPi (ι × Fin 2)).real {g | x < ‖gaussianUnitVector g i‖ ^ 2}
      = (1 - x) ^ (Fintype.card ι - 1) := by
  have : Nonempty ι := ⟨i⟩
  set c : ℝ := x / (1 - x) with hc
  have h1x : 0 < 1 - x := by linarith
  have hc0 : 0 ≤ c := div_nonneg h0 h1x.le
  set F : (ι × Fin 2 → ℝ) → ℝ :=
    fun g => if c * otherChannels i g < g (i, 0) ^ 2 + g (i, 1) ^ 2 then 1 else 0 with hF
  have hYm : Measurable (otherChannels i) := by
    unfold otherChannels
    fun_prop
  have hFm : Measurable F :=
    Measurable.ite (measurableSet_lt (hYm.const_mul c) (by fun_prop)) measurable_const
      measurable_const
  have hFb : ∀ g, ‖F g‖ ≤ 1 := fun g => by
    simp only [hF]
    split_ifs <;> simp
  have hreal : (stdGaussianPi (ι × Fin 2)).real {g | x < ‖gaussianUnitVector g i‖ ^ 2}
      = ∫ g, F g ∂stdGaussianPi (ι × Fin 2) := by
    have hm : MeasurableSet {g : ι × Fin 2 → ℝ | x < ‖gaussianUnitVector g i‖ ^ 2} := by
      refine measurableSet_lt measurable_const (Measurable.pow_const (Measurable.norm ?_) 2)
      exact ((PiLp.continuous_apply 2 _ i).measurable).comp measurable_gaussianUnitVector
    rw [← integral_indicator_one hm]
    refine integral_congr_ae ?_
    filter_upwards [ae_toLp_complexVector_ne_zero (ι := ι)] with g hg
    simp only [indicator_apply, mem_ofPred_eq, lt_sq_norm_gaussianUnitVector_iff h1 hg,
      Pi.one_apply, hF, hc]
  -- integrate out the channel `i`
  have hupd : ∀ (g : ι × Fin 2 → ℝ) (a b : ℝ),
      F (Function.update (Function.update g (i, 0) a) (i, 1) b)
        = if c * otherChannels i g < a ^ 2 + b ^ 2 then 1 else 0 := by
    intro g a b
    have hYu : otherChannels i (Function.update (Function.update g (i, 0) a) (i, 1) b)
        = otherChannels i g := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simp [Function.update_of_ne, hne]
    simp only [hF, hYu]
    rw [Function.update_of_ne (by simp), Function.update_self, Function.update_self]
  have hinner : ∀ g : ι × Fin 2 → ℝ, ∫ a, ∫ b,
      F (Function.update (Function.update g (i, 0) a) (i, 1) b) ∂gaussianReal 0 1
        ∂gaussianReal 0 1 = exp (-(c * otherChannels i g) / 2) := by
    intro g
    simp only [hupd]
    exact integral_integral_indicator_sq_add_sq
      (mul_nonneg hc0 (Finset.sum_nonneg fun j _ => by positivity))
  have h1c : (1 + c)⁻¹ = 1 - x := by
    have e : 1 + c = (1 - x)⁻¹ := by
      rw [hc]
      field_simp
      ring
    rw [e, inv_inv]
  rw [hreal, integral_stdGaussianPi_eq_integral_update₂ (k := (i, (0 : Fin 2)))
    (l := (i, 1)) (by simp) hFm hFb]
  simp only [hinner]
  rw [integral_exp_neg_mul_otherChannels i hc0, h1c]

/-- **The distribution of one component of a random unit vector** of `ℂ^N`: the probability that
`|⟪b i, ψ⟫|²` exceeds `x` is `(1 - x)^{N-1}`. -/
theorem probability_lt_sq_norm_inner {K ι : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [MeasurableSpace K] [BorelSpace K]
    [Fintype ι] {μ : Measure K} (hμ : IsInvariantSphereMeasure μ) (b : OrthonormalBasis ι ℂ K)
    (i : ι) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    μ.real {ψ | x < ‖⟪b i, ψ⟫_ℂ‖ ^ 2} = (1 - x) ^ (Fintype.card ι - 1) := by
  classical
  have : Nonempty ι := ⟨i⟩
  have hm : Measurable b.repr := b.repr.continuous.measurable
  have hinv : IsInvariantSphereMeasure (μ.map b.repr) := hμ.map b.repr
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
  have heval : ∀ i, MeasurePreserving (fun ω : ℕ → ℝ => ω i) P (gaussianReal 0 1) := fun i =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ x => x)
      fun _ => measurable_id
  have h2 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h
    simpa using h
  have hlaw := ae_tendsto_average (gaussianReal 0 1) (f := fun x => x ^ 2)
    (measurable_id.pow_const 2) (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  rw [h2, ← hP] at hlaw
  -- the finite-dimensional vectors are the first coordinates of the sequence
  have hfin : ∀ n : ℕ, ∫ g, f (((n : ℝ) + 1) * realUnitVector g 0 ^ 2)
      ∂stdGaussianPi (Fin (n + 1))
      = ∫ ω, f (ω 0 ^ 2 / (((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (n + 1), ω i ^ 2)) ∂P := by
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
    rw [smul_eq_mul, inv_mul_eq_div, div_div_eq_mul_div, mul_div_assoc', mul_comm,
      Nat.cast_add_one]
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
      ((Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2).const_smul
        (((n + 1 : ℕ) : ℝ)⁻¹))
  · filter_upwards [hlaw] with ω hω
    have h := hω.comp (tendsto_add_atTop_nat 1)
    have h' := (tendsto_const_nhds (x := ω 0 ^ 2)).div h one_ne_zero
    rw [div_one] at h'
    exact (f.continuous.tendsto _).comp h'

end PhysicsMath.QuantumMechanics.QuantumChaos

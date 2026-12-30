module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.FactorialSeries
public import PhysicsMath.StatisticalMechanics.Fluids.Configurations

/-!
# The interacting gas at a given fugacity

The grand canonical state of particles with a stable pair interaction: the number `N` of particles
has the weight `z^N Q_N/N!`, where the **fugacity** is `z = exp (β μ)/λ^d`, and the positions have
the density `∏_{i<j} e(x i - x j)/Q_N`. The sum `Ξ = ∑ z^N Q_N/N!` converges for every `z`. All
relations here are exact.

## Physical assumptions
- The interaction is a stable pair interaction (see `Configurations.lean`).
- The weights `z^N Q_N/N!` of the particle numbers: the grand canonical distribution, which
  follows from the principle of maximum entropy and the reference measure `dq dp/(N! h^{dN})`
  after the momenta are integrated out. This step is not proved for the infinitely many particle
  numbers here.
- The pressure of a finite region is *defined* by `p V/T = log Ξ`. For a large homogeneous system
  it is `T ∂ log Ξ/∂V`.

## Main definitions
- `grandSum`: `Ξ_y(z)`, the sum in the presence of particles fixed at `y`
- `partitionSum`: `Ξ(z)`
- `correlationDensity`: `ρ_n(y) = z^n ∏_{i<j} e(y i - y j) Ξ_y/Ξ`
- `meanNumber`, `numberVariance`, `gasPressure`, `meanDensity`

## Main results
- `hasDerivAt_grandSum`: `∂Ξ_y/∂z` is an integral over one more fixed particle
- `meanNumber_eq_deriv`, `meanNumber_eq_integral`: `N̄ = z ∂ log Ξ/∂z = ∫ ρ`
- `hasDerivAt_meanNumber`: `z ∂N̄/∂z = Var N`
- `numberVariance_eq_integral`: `Var N = N̄ + ∫∫ (ρ₂ - ρ ρ)`
- `hasDerivAt_gasPressure`, `compressibility_equation`: `T ∂ρ̄/∂p = Var N/N̄`

## References
- J. E. Mayer, *The Statistical Mechanics of Condensing Systems. I*, J. Chem. Phys. **5**, 67
  (1937)
- D. Ruelle, *Correlation functions of classical gases*, Ann. Phys. **25**, 109 (1963)
-/

@[expose] public section

open MeasureTheory Finset Real PhysicsMath.Mathematics
open scoped Nat

namespace PhysicsMath.StatisticalMechanics.Fluids

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X] (μ : Measure X) {e : X → ℝ} {b z : ℝ}
  {n : ℕ}

/-- `Ξ_y(z) = ∑ z^N/N! ∫ ∏_{k,i} e(y k - x i) ∏_{i<j} e(x i - x j) dμ(x)`. -/
noncomputable def grandSum (e : X → ℝ) (z : ℝ) (y : Fin n → X) : ℝ :=
  ∑' N, z ^ N / N ! * insertion μ e N y

/-- The **grand partition function** `Ξ(z) = ∑ z^N Q_N/N!`. -/
noncomputable def partitionSum (e : X → ℝ) (z : ℝ) : ℝ :=
  ∑' N, z ^ N / N ! * configIntegral μ e N

/-- The mean of a function `f` of the particle number. -/
noncomputable def numberMean (e : X → ℝ) (z : ℝ) (f : ℕ → ℝ) : ℝ :=
  (∑' N, f N * (z ^ N / N ! * configIntegral μ e N)) / partitionSum μ e z

/-- The **mean number of particles** `N̄`. -/
noncomputable def meanNumber (e : X → ℝ) (z : ℝ) : ℝ :=
  numberMean μ e z fun N => N

/-- The variance `⟨N²⟩ - N̄²` of the particle number. -/
noncomputable def numberVariance (e : X → ℝ) (z : ℝ) : ℝ :=
  numberMean μ e z (fun N => (N : ℝ) ^ 2) - meanNumber μ e z ^ 2

/-- The **correlation functions** `ρ_n(y) = z^n ∏_{i<j} e(y i - y j) Ξ_y(z)/Ξ(z)`: the density
of finding particles at the positions `y`. -/
noncomputable def correlationDensity (e : X → ℝ) (z : ℝ) (y : Fin n → X) : ℝ :=
  z ^ n * boltzmannWeight e y * grandSum μ e z y / partitionSum μ e z

/-- The **pressure** `p = T log Ξ/V` of the gas in a region of volume `V`, at temperature `T`. -/
noncomputable def gasPressure (e : X → ℝ) (T V z : ℝ) : ℝ :=
  T * log (partitionSum μ e z) / V

/-- The mean density `ρ̄ = N̄/V`. -/
noncomputable def meanDensity (e : X → ℝ) (V z : ℝ) : ℝ :=
  meanNumber μ e z / V

variable {μ}

theorem grandSum_fin_zero (e : X → ℝ) (z : ℝ) (y : Fin 0 → X) :
    grandSum μ e z y = partitionSum μ e z := by
  simp only [grandSum, partitionSum, insertion_fin_zero]

theorem insertion_comp_perm (e : X → ℝ) (N : ℕ) (y : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    insertion μ e N (y ∘ σ) = insertion μ e N y := by
  unfold insertion insertionWeight
  exact integral_congr_ae (ae_of_all _ fun x => congrArg (· * _)
    (Equiv.prod_comp σ fun k => ∏ i, e (y k - x i)))

theorem grandSum_swap (e : X → ℝ) (z : ℝ) (t s : X) :
    grandSum μ e z ![s, t] = grandSum μ e z ![t, s] := by
  have h : ![s, t] = ![t, s] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext i; fin_cases i <;> simp
  simp only [grandSum, h, insertion_comp_perm]

variable [MeasurableSub₂ X] [IsFiniteMeasure μ]

theorem IsStableFactor.abs_insertion_le (h : IsStableFactor e b) (y : Fin n → X) (N : ℕ) :
    |insertion μ e N y| ≤ 1 * (exp (b * 2) ^ n * exp b * μ.real Set.univ) ^ N := by
  rw [abs_of_nonneg (insertion_nonneg h.nonneg _), one_mul]
  refine (h.insertion_le y).trans_eq ?_
  rw [mul_comm b (N : ℝ), exp_natCast_mul, pow_mul, mul_pow, mul_pow, mul_assoc]

theorem IsStableFactor.summable_grandSum (h : IsStableFactor e b) (y : Fin n → X) (z : ℝ) :
    Summable fun N => z ^ N / N ! * insertion μ e N y :=
  summable_pow_div_factorial_mul (h.abs_insertion_le y) z

theorem IsStableFactor.abs_configIntegral_le (h : IsStableFactor e b) (N : ℕ) :
    |configIntegral μ e N| ≤ 1 * (exp b * μ.real Set.univ) ^ N := by
  have := h.abs_insertion_le (μ := μ) (![] : Fin 0 → X) N
  rwa [insertion_fin_zero, pow_zero, one_mul (exp b)] at this

/-- **The grand partition function converges** for every fugacity. -/
theorem IsStableFactor.summable_partitionSum (h : IsStableFactor e b) (z : ℝ) :
    Summable fun N => z ^ N / N ! * configIntegral μ e N :=
  summable_pow_div_factorial_mul h.abs_configIntegral_le z

omit [MeasurableSub₂ X] [IsFiniteMeasure μ] in
theorem IsStableFactor.grandSum_nonneg (h : IsStableFactor e b) (hz : 0 ≤ z) (y : Fin n → X) :
    0 ≤ grandSum μ e z y :=
  tsum_nonneg fun _ => mul_nonneg (by positivity) (insertion_nonneg h.nonneg _)

/-- `Ξ ≥ 1`: the term without particles. -/
theorem IsStableFactor.one_le_partitionSum (h : IsStableFactor e b) (hz : 0 ≤ z) :
    1 ≤ partitionSum μ e z := by
  refine le_trans (le_of_eq ?_) ((h.summable_partitionSum z).le_tsum 0 fun N _ =>
    mul_nonneg (by positivity) (configIntegral_nonneg h.nonneg))
  simp [configIntegral_zero]

theorem IsStableFactor.partitionSum_pos (h : IsStableFactor e b) (hz : 0 ≤ z) :
    0 < partitionSum μ e z :=
  zero_lt_one.trans_le (h.one_le_partitionSum hz)

theorem IsStableFactor.measurable_grandSum (h : IsStableFactor e b) (z : ℝ) :
    Measurable fun y : Fin n → X => grandSum μ e z y :=
  measurable_of_tendsto_metrizable (fun N => Finset.measurable_sum (range N) fun k _ =>
      (h.measurable_insertion (μ := μ) (N := k)).const_mul (z ^ k / k !))
    (tendsto_pi_nhds.2 fun y => by
      unfold grandSum
      simpa only [Finset.sum_apply] using (h.summable_grandSum y z).hasSum.tendsto_sum_nat)

theorem IsStableFactor.abs_grandSum_le (h : IsStableFactor e b) (y : Fin n → X) (z : ℝ) :
    |grandSum μ e z y| ≤ exp (|z| * (exp (b * 2) ^ n * exp b * μ.real Set.univ)) := by
  set K := exp (b * 2) ^ n * exp b * μ.real Set.univ with hK
  have hs := Real.summable_pow_div_factorial (|z| * K)
  rw [exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine (norm_tsum_le_tsum_norm (h.summable_grandSum y z).norm).trans
    ((h.summable_grandSum y z).norm.tsum_le_tsum (fun N => ?_) hs)
  rw [norm_mul, norm_div, norm_pow, RCLike.norm_natCast, mul_pow, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  simpa [hK] using h.abs_insertion_le (μ := μ) y N

/-- The sum with one more particle may be integrated term by term. -/
private theorem tsum_insertion_succ (h : IsStableFactor e b) (y : Fin n → X) (z : ℝ) :
    ∑' N, z ^ N / N ! * insertion μ e (N + 1) y
      = ∫ t, (∏ k, e (y k - t)) * grandSum μ e z (Fin.cons t y : Fin (n + 1) → X) ∂μ := by
  have hm : ∀ N, Measurable fun t =>
      (∏ k, e (y k - t)) * insertion μ e N (Fin.cons t y : Fin (n + 1) → X) := fun N => by
    refine (Finset.measurable_prod _ fun k _ =>
      h.measurable.comp (measurable_const.sub measurable_id)).mul
        (h.measurable_insertion.comp (Measurable.of_eval fun i => ?_))
    induction i using Fin.cases with
    | zero => simpa using measurable_id'
    | succ i => simp
  have hbound : ∀ N t,
      |(∏ k, e (y k - t)) * insertion μ e N (Fin.cons t y : Fin (n + 1) → X)|
        ≤ exp (b * 2) ^ n * (exp (b * 2) ^ (n + 1) * exp b * μ.real Set.univ) ^ N := by
    intro N t
    rw [abs_mul, abs_of_nonneg (prod_nonneg fun k _ => h.nonneg _)]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · refine (prod_le_prod₀ (fun _ _ => h.nonneg _) fun _ _ => h.le_exp _).trans_eq ?_
      simp
    · simpa using h.abs_insertion_le (μ := μ) (Fin.cons t y : Fin (n + 1) → X) N
  have hsum : ∀ t, ∑' N, z ^ N / N ! * ((∏ k, e (y k - t))
        * insertion μ e N (Fin.cons t y : Fin (n + 1) → X))
      = (∏ k, e (y k - t)) * grandSum μ e z (Fin.cons t y : Fin (n + 1) → X) := fun t => by
    rw [grandSum, ← tsum_mul_left]
    exact tsum_congr fun N => by ring
  simp only [← hsum, h.insertion_succ]
  exact (integral_tsum_pow_div_factorial_mul (fun N => (hm N).aestronglyMeasurable) hbound z).symm

/-- **The derivative with respect to the fugacity** adds one particle:
`∂Ξ_y/∂z = ∫ ∏_k e(y k - t) Ξ_{t,y} dt`. -/
theorem hasDerivAt_grandSum (h : IsStableFactor e b) (y : Fin n → X) (z : ℝ) :
    HasDerivAt (fun x => grandSum μ e x y)
      (∫ t, (∏ k, e (y k - t)) * grandSum μ e z (Fin.cons t y : Fin (n + 1) → X) ∂μ) z := by
  rw [← tsum_insertion_succ h y z]
  exact hasDerivAt_tsum_pow_div_factorial_mul (h.abs_insertion_le y) z

/-- `∂Ξ/∂z = ∫ Ξ_t dt`. -/
theorem hasDerivAt_partitionSum (h : IsStableFactor e b) (z : ℝ) :
    HasDerivAt (partitionSum μ e) (∫ t, grandSum μ e z ![t] ∂μ) z := by
  have := hasDerivAt_grandSum (μ := μ) h (![] : Fin 0 → X) z
  simp only [grandSum_fin_zero, Fin.prod_univ_zero, one_mul] at this
  exact this

/-- **The series of the one-body sums**: `∑ z^N/N! ∫ ∑ g(x i) w(x) = z ∫ g(t) Ξ_t dt`. -/
theorem hasSum_sum_mul_weight (h : IsStableFactor e b) {g : X → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ t, |g t| ≤ M) (z : ℝ) :
    HasSum (fun N : ℕ => z ^ N / N ! * ∫ x, (∑ i, g (x i)) * boltzmannWeight e x
        ∂(Measure.pi fun _ : Fin N => μ))
      (z * ∫ t, g t * grandSum μ e z ![t] ∂μ) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set K := exp (b * 2) ^ 1 * exp b * μ.real Set.univ with hK
  have hm : ∀ N, Measurable fun t : X => g t * insertion μ e N ![t] := fun N =>
    hg.mul (h.measurable_insertion.comp (Measurable.of_eval fun i => by
      simpa [Fin.fin_one_eq_zero i] using measurable_id'))
  have hbound : ∀ N t, |g t * insertion μ e N ![t]| ≤ M * K ^ N := fun N t => by
    rw [abs_mul]
    exact mul_le_mul (hM t) ((h.abs_insertion_le _ _).trans_eq (one_mul _)) (abs_nonneg _) hM0
  have habs : ∀ N, |∫ t, g t * insertion μ e N ![t] ∂μ| ≤ M * μ.real Set.univ * K ^ N := by
    intro N
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun t =>
      (Real.norm_eq_abs _).le.trans (hbound N t))).trans_eq ?_
    ring
  have hs : HasSum (fun N : ℕ => z ^ N / N ! * ∫ t, g t * insertion μ e N ![t] ∂μ)
      (∫ t, g t * grandSum μ e z ![t] ∂μ) := by
    refine (summable_pow_div_factorial_mul habs z).hasSum_iff.2 ?_
    rw [← integral_tsum_pow_div_factorial_mul (f := fun N t => g t * insertion μ e N ![t])
      (fun N => (hm N).aestronglyMeasurable) hbound z]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [grandSum, ← tsum_mul_left]
    exact tsum_congr fun N => by ring
  have hterm : ∀ N : ℕ, z ^ (N + 1) / (N + 1)! * ∫ x, (∑ i, g (x i)) * boltzmannWeight e x
        ∂(Measure.pi fun _ : Fin (N + 1) => μ)
      = z * (z ^ N / N ! * ∫ t, g t * insertion μ e N ![t] ∂μ) := fun N => by
    rw [integral_sum_mul_weight h hg hM, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  have := hs.mul_left z
  simp only [← hterm] at this
  refine (hasSum_nat_add_iff' 1).1 ?_
  simpa using this

/-! ### Mean and variance of the particle number -/

private theorem tsum_number (h : IsStableFactor e b) (z : ℝ) :
    ∑' N : ℕ, (N : ℝ) * (z ^ N / N ! * configIntegral μ e N)
      = z * ∑' N, z ^ N / N ! * configIntegral μ e (N + 1) :=
  tsum_mul_pow_div_factorial_mul h.abs_configIntegral_le z

private theorem abs_configIntegral_succ_le (h : IsStableFactor e b) (N : ℕ) :
    |configIntegral μ e (N + 1)|
      ≤ exp b * μ.real Set.univ * (exp b * μ.real Set.univ) ^ N := by
  refine (h.abs_configIntegral_le _).trans_eq ?_
  rw [one_mul, pow_succ']

private theorem hasDerivAt_sum_shift (h : IsStableFactor e b) (z : ℝ) :
    HasDerivAt (fun x => ∑' N, x ^ N / N ! * configIntegral μ e (N + 1))
      (∑' N, z ^ N / N ! * configIntegral μ e (N + 2)) z :=
  hasDerivAt_tsum_pow_div_factorial_mul (abs_configIntegral_succ_le h) z

private theorem tsum_partition_deriv (h : IsStableFactor e b) (z : ℝ) :
    ∑' N, z ^ N / N ! * configIntegral μ e (N + 1) = ∫ t, grandSum μ e z ![t] ∂μ :=
  (hasDerivAt_tsum_pow_div_factorial_mul h.abs_configIntegral_le z).unique
    (hasDerivAt_partitionSum h z)

/-- `N̄ = z (∫ Ξ_t dt)/Ξ`. -/
private theorem meanNumber_eq (h : IsStableFactor e b) (z : ℝ) :
    meanNumber μ e z
      = z * (∑' N, z ^ N / N ! * configIntegral μ e (N + 1)) / partitionSum μ e z := by
  rw [meanNumber, numberMean, tsum_number h]

/-- **The mean number of particles** is `N̄ = z ∂ log Ξ/∂z`. -/
theorem meanNumber_eq_deriv (h : IsStableFactor e b) (hz : 0 ≤ z) :
    meanNumber μ e z = z * deriv (fun x => log (partitionSum μ e x)) z := by
  rw [((hasDerivAt_partitionSum h z).log (h.partitionSum_pos hz).ne').deriv, meanNumber_eq h,
    tsum_partition_deriv h, mul_div_assoc]

/-- **The mean number of particles is the integral of the density**: `N̄ = ∫ ρ`. -/
theorem meanNumber_eq_integral (h : IsStableFactor e b) (z : ℝ) :
    meanNumber μ e z = ∫ t, correlationDensity μ e z ![t] ∂μ := by
  rw [meanNumber_eq h, tsum_partition_deriv h, ← integral_const_mul, ← integral_div]
  simp [correlationDensity, boltzmannWeight]

/-- `⟨N²⟩ = N̄ + z² (∑ z^N Q_{N+2}/N!)/Ξ`. -/
private theorem numberMean_sq (h : IsStableFactor e b) (z : ℝ) :
    numberMean μ e z (fun N => (N : ℝ) ^ 2)
      = meanNumber μ e z
        + z ^ 2 * (∑' N, z ^ N / N ! * configIntegral μ e (N + 2)) / partitionSum μ e z := by
  have h1 : ∀ N : ℕ, |(N : ℝ) * configIntegral μ e N|
      ≤ 1 * (2 * (exp b * μ.real Set.univ)) ^ N := fun N => by
    rw [abs_mul, Nat.abs_cast, mul_pow, one_mul]
    refine mul_le_mul ?_ ((h.abs_configIntegral_le N).trans_eq (one_mul _)) (abs_nonneg _)
      (by positivity)
    exact_mod_cast Nat.lt_two_pow_self.le
  have h2 := tsum_mul_pow_div_factorial_mul h1 z
  have h3 := tsum_mul_pow_div_factorial_mul (abs_configIntegral_succ_le (μ := μ) h) z
  have hsplit : ∀ N : ℕ, z ^ N / N ! * (((N + 1 : ℕ) : ℝ) * configIntegral μ e (N + 1))
      = (N : ℝ) * (z ^ N / N ! * configIntegral μ e (N + 1))
        + z ^ N / N ! * configIntegral μ e (N + 1) := fun N => by push_cast; ring
  have hsq : ∀ N : ℕ, (N : ℝ) ^ 2 * (z ^ N / N ! * configIntegral μ e N)
      = (N : ℝ) * (z ^ N / N ! * ((N : ℝ) * configIntegral μ e N)) := fun N => by ring
  have hs1 := summable_pow_div_factorial_mul (abs_configIntegral_succ_le (μ := μ) h) z
  have hs2 : Summable fun N : ℕ => (N : ℝ) * (z ^ N / N ! * configIntegral μ e (N + 1)) := by
    have hb : ∀ N : ℕ, |(N : ℝ) * configIntegral μ e (N + 1)|
        ≤ exp b * μ.real Set.univ * (2 * (exp b * μ.real Set.univ)) ^ N := fun N => by
      rw [abs_mul, Nat.abs_cast, mul_pow, mul_left_comm]
      exact mul_le_mul (by exact_mod_cast Nat.lt_two_pow_self.le) (abs_configIntegral_succ_le h N)
        (abs_nonneg _) (by positivity)
    exact (summable_pow_div_factorial_mul hb z).congr fun N => by ring
  rw [meanNumber_eq h, numberMean, ← add_div]
  congr 1
  rw [tsum_congr hsq, h2, tsum_congr hsplit, hs2.tsum_add hs1, h3]
  ring

/-- **The fluctuation relation**: `z ∂N̄/∂z = Var N`. -/
theorem hasDerivAt_meanNumber (h : IsStableFactor e b) (hz : 0 < z) :
    HasDerivAt (meanNumber μ e) (numberVariance μ e z / z) z := by
  have hZ := (h.partitionSum_pos (μ := μ) hz.le).ne'
  have hfun : meanNumber μ e = fun x =>
      x * (∑' N, x ^ N / N ! * configIntegral μ e (N + 1)) / partitionSum μ e x :=
    funext (meanNumber_eq h)
  have hd : HasDerivAt (partitionSum μ e)
      (∑' N, z ^ N / N ! * configIntegral μ e (N + 1)) z :=
    hasDerivAt_tsum_pow_div_factorial_mul h.abs_configIntegral_le z
  rw [numberVariance, numberMean_sq h, hfun]
  refine (((hasDerivAt_id z).mul (hasDerivAt_sum_shift h z)).div hd hZ).congr_deriv ?_
  simp only [id, Pi.mul_apply]
  have := hz.ne'
  field_simp

/-! ### Pairs of particles and fluctuations -/

private theorem tsum_pair (h : IsStableFactor e b) (z : ℝ) :
    ∑' N, z ^ N / N ! * configIntegral μ e (N + 2)
      = ∫ t, ∫ s, e (t - s) * grandSum μ e z ![s, t] ∂μ ∂μ := by
  have hQ : ∀ N, configIntegral μ e (N + 2) = ∫ t, insertion μ e (N + 1) ![t] ∂μ :=
    fun N => h.configIntegral_succ
  have hinner : ∀ t : X, ∑' N, z ^ N / N ! * insertion μ e (N + 1) ![t]
      = ∫ s, e (t - s) * grandSum μ e z ![s, t] ∂μ := fun t => by
    rw [tsum_insertion_succ h]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
    rfl
  simp only [← hinner, hQ]
  have hm : ∀ N, Measurable fun t : X => insertion μ e (N + 1) ![t] := fun N =>
    h.measurable_insertion.comp (Measurable.of_eval fun i => by
      simpa [Fin.fin_one_eq_zero i] using measurable_id')
  have hbound : ∀ N (t : X), |insertion μ e (N + 1) ![t]|
      ≤ exp (b * 2) ^ 1 * exp b * μ.real Set.univ
        * (exp (b * 2) ^ 1 * exp b * μ.real Set.univ) ^ N := fun N t => by
    refine (h.abs_insertion_le _ _).trans_eq ?_
    rw [one_mul, pow_succ']
  exact (integral_tsum_pow_div_factorial_mul (fun N => (hm N).aestronglyMeasurable) hbound z).symm

/-- **The pairs**: `⟨N (N - 1)⟩ = ∫∫ ρ₂`. -/
theorem numberMean_pairs (h : IsStableFactor e b) (z : ℝ) :
    numberMean μ e z (fun N => (N : ℝ) ^ 2) - meanNumber μ e z
      = ∫ t, ∫ s, correlationDensity μ e z ![t, s] ∂μ ∂μ := by
  rw [numberMean_sq h, add_sub_cancel_left, tsum_pair h, ← integral_const_mul, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [← integral_const_mul, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [correlationDensity, boltzmannWeight, Fin.prod_univ_two,
    show Ioi (0 : Fin 2) = {1} by decide, show Ioi (1 : Fin 2) = ∅ by decide, prod_singleton,
    prod_empty, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, grandSum_swap e z t s]
  ring

theorem IsStableFactor.integrable_density_pair (h : IsStableFactor e b) (z : ℝ) (t : X) :
    Integrable (fun s => correlationDensity μ e z ![t, s]) μ := by
  have hm : Measurable fun s : X => (![t, s] : Fin 2 → X) :=
    Measurable.of_eval fun i => by
      fin_cases i
      · exact measurable_const
      · exact measurable_id
  unfold correlationDensity
  refine Integrable.div_const (.of_bound ((h.measurable_weight.comp hm).const_mul _
    |>.mul ((h.measurable_grandSum z).comp hm)).aestronglyMeasurable
    (‖z ^ 2‖ * exp (b * (2 : ℕ)) * exp (|z| * (exp (b * 2) ^ 2 * exp b * μ.real Set.univ)))
    (ae_of_all _ fun s => ?_)) _
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [norm_mul, norm_mul]
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (h.abs_grandSum_le _ _)
    (norm_nonneg _) (by positivity)
  rw [Real.norm_of_nonneg (boltzmannWeight_nonneg h.nonneg _)]
  exact h.weight_le _ _

theorem IsStableFactor.integrable_density (h : IsStableFactor e b) (z : ℝ) :
    Integrable (fun t => correlationDensity μ e z ![t]) μ := by
  have hm : Measurable fun t : X => (![t] : Fin 1 → X) :=
    Measurable.of_eval fun i => by simpa [Fin.fin_one_eq_zero i] using measurable_id'
  unfold correlationDensity
  refine Integrable.div_const (.of_bound ((h.measurable_weight.comp hm).const_mul _
    |>.mul ((h.measurable_grandSum z).comp hm)).aestronglyMeasurable
    (‖z ^ 1‖ * exp (b * (1 : ℕ)) * exp (|z| * (exp (b * 2) ^ 1 * exp b * μ.real Set.univ)))
    (ae_of_all _ fun s => ?_)) _
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [norm_mul, norm_mul]
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (h.abs_grandSum_le _ _)
    (norm_nonneg _) (by positivity)
  rw [Real.norm_of_nonneg (boltzmannWeight_nonneg h.nonneg _)]
  exact h.weight_le _ _

/-- **Fluctuations and correlations**: `Var N = N̄ + ∫∫ (ρ₂(t, s) - ρ(t) ρ(s))`. -/
theorem numberVariance_eq_integral (h : IsStableFactor e b) (z : ℝ) :
    numberVariance μ e z = meanNumber μ e z
      + ∫ t, ∫ s, (correlationDensity μ e z ![t, s]
          - correlationDensity μ e z ![t] * correlationDensity μ e z ![s]) ∂μ ∂μ := by
  have h1 : ∀ t, ∫ s, (correlationDensity μ e z ![t, s]
        - correlationDensity μ e z ![t] * correlationDensity μ e z ![s]) ∂μ
      = (∫ s, correlationDensity μ e z ![t, s] ∂μ)
        - correlationDensity μ e z ![t] * meanNumber μ e z := fun t => by
    rw [integral_sub (h.integrable_density_pair z t) ((h.integrable_density z).const_mul _),
      integral_const_mul, ← meanNumber_eq_integral h]
  have h2 : Integrable (fun t => ∫ s, correlationDensity μ e z ![t, s] ∂μ) μ := by
    have hm : Measurable fun p : X × X => (![p.1, p.2] : Fin 2 → X) :=
      Measurable.of_eval fun i => by
        fin_cases i
        · exact measurable_fst
        · exact measurable_snd
    have hmeas : StronglyMeasurable fun t => ∫ s, correlationDensity μ e z ![t, s] ∂μ := by
      refine StronglyMeasurable.integral_prod_right'
        (f := fun p : X × X => correlationDensity μ e z ![p.1, p.2]) ?_
      unfold correlationDensity
      exact (((h.measurable_weight.comp hm).const_mul _).mul
        ((h.measurable_grandSum z).comp hm) |>.div_const _).stronglyMeasurable
    set C := ‖z ^ 2‖ * exp (b * (2 : ℕ)) * exp (|z| * (exp (b * 2) ^ 2 * exp b * μ.real Set.univ))
      / ‖partitionSum μ e z‖ with hC
    refine .of_bound hmeas.aestronglyMeasurable (C * μ.real Set.univ) (ae_of_all _ fun t => ?_)
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun s => ?_)
    rw [correlationDensity, norm_div, norm_mul, norm_mul, hC]
    refine div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      (h.abs_grandSum_le _ _) (norm_nonneg _) (by positivity)) (norm_nonneg _)
    rw [Real.norm_of_nonneg (boltzmannWeight_nonneg h.nonneg _)]
    exact h.weight_le _ _
  simp only [h1]
  rw [integral_sub h2 ((h.integrable_density z).mul_const _), integral_mul_const,
    ← meanNumber_eq_integral h, ← numberMean_pairs h, numberVariance]
  ring

/-! ### The pressure and the compressibility -/

/-- `z ∂p/∂z = T ρ̄`. -/
theorem hasDerivAt_gasPressure (h : IsStableFactor e b) (hz : 0 < z) (T V : ℝ) :
    HasDerivAt (gasPressure μ e T V) (T * meanDensity μ e V z / z) z := by
  have hd := (hasDerivAt_partitionSum (μ := μ) h z).log (h.partitionSum_pos hz.le).ne'
  refine ((hd.const_mul T).div_const V).congr_deriv ?_
  rw [meanDensity, meanNumber_eq h, tsum_partition_deriv h]
  have := hz.ne'
  field_simp

/-- The mean number of particles is positive. -/
theorem meanNumber_pos (h : IsStableFactor e b) (hμ : μ ≠ 0) (hz : 0 < z) :
    0 < meanNumber μ e z := by
  have hs := summable_pow_div_factorial_mul (abs_configIntegral_succ_le (μ := μ) h) z
  have h1 : configIntegral μ e 1 = μ.real Set.univ := by
    simp [configIntegral, boltzmannWeight, Measure.real, Measure.pi_univ]
  have hV : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 hμ) (measure_ne_top _ _)
  rw [meanNumber_eq h]
  refine div_pos (mul_pos hz ?_) (h.partitionSum_pos hz.le)
  refine hs.tsum_pos (fun N => mul_nonneg (by positivity) (configIntegral_nonneg h.nonneg)) 0 ?_
  simpa [h1] using hV

/-- **The compressibility equation**: along the fugacity,
`T ∂ρ̄/∂z = (∂p/∂z) Var N/N̄`, that is, `T ∂ρ̄/∂p = Var N/N̄`. -/
theorem compressibility_equation (h : IsStableFactor e b) (hμ : μ ≠ 0) (hz : 0 < z) {T V : ℝ}
    (hT : T ≠ 0) (hV : V ≠ 0) :
    deriv (gasPressure μ e T V) z ≠ 0 ∧
      T * (deriv (meanDensity μ e V) z / deriv (gasPressure μ e T V) z)
        = numberVariance μ e z / meanNumber μ e z := by
  have hN := (meanNumber_pos h hμ hz).ne'
  have hd : HasDerivAt (meanDensity μ e V) (numberVariance μ e z / z / V) z :=
    (hasDerivAt_meanNumber h hz).div_const V
  rw [hd.deriv, (hasDerivAt_gasPressure h hz T V).deriv, meanDensity]
  have := hz.ne'
  refine ⟨div_ne_zero (mul_ne_zero hT (div_ne_zero hN hV)) this, ?_⟩
  field_simp

end PhysicsMath.StatisticalMechanics.Fluids

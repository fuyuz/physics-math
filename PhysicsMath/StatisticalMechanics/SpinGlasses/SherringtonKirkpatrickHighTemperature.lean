module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import PhysicsMath.Mathematics.GaussianPoincare
public import PhysicsMath.Mathematics.GaussianTail
public import PhysicsMath.StatisticalMechanics.SpinGlasses.SherringtonKirkpatrick

/-!
# The high temperature phase of the model of Sherrington and Kirkpatrick

Without a field and for `|β| < 1`, `p_N(β) → log 2 + β² / 4`: the average of the logarithm of the
partition function equals to leading order the logarithm of the average (Aizenman, Lebowitz and
Ruelle). The proof is the second moment method: `E Z² ≤ (E Z)² / √(1 - β²)`, so that
`Z ≥ E Z / 2` with a probability that does not tend to zero (Paley and Zygmund); and `log Z`
fluctuates only on the scale `√N` (Poincaré's inequality for Gaussian variables).

## Physical assumptions
No new postulate, see `SherringtonKirkpatrick.lean`.

## Not covered
The limit for `β = 1`, the Gaussian fluctuations of `log Z`, a magnetic field (where the region of
the replica-symmetric solution is bounded by the line of de Almeida and Thouless).

## Main results
- `integral_partitionFunction_sq_sk_le`: `E Z² ≤ (E Z)² / √(1 - β²)`
- `variance_log_partitionFunction_sk_le`: `Var(log Z) ≤ β² N / 2`
- `tendsto_skPressure_of_abs_lt_one`: `p_N(β, 0) → log 2 + β² / 4`

## References
- M. Aizenman, J. L. Lebowitz, D. Ruelle, *Some rigorous results on the Sherrington-Kirkpatrick
  spin glass model*, Commun. Math. Phys. **112**, 3 (1987)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset Filter PhysicsMath.Mathematics
  PhysicsMath.StatisticalMechanics.Canonical
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.SpinGlasses

variable {β : ℝ} {N : ℕ}

private theorem skWeight_zero (σ : Fin N → ℤˣ) : skWeight 0 σ = 1 := by
  rw [skWeight, zero_mul, exp_zero]

/-- The sum over two copies of `exp (β² S² / (2 N))`, where `S = N R` is their overlap. -/
private theorem sum_exp_overlapSum_sq_le (hN : 0 < N) (hβ : β ^ 2 < 1) :
    ∑ σ : Fin N → ℤˣ, ∑ τ : Fin N → ℤˣ, exp (β ^ 2 * overlapSum σ τ ^ 2 / (2 * N))
      ≤ 4 ^ N * (√(1 - β ^ 2))⁻¹ := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set a := β / √N with ha
  have ha2 : (N : ℝ) * a ^ 2 = β ^ 2 := by
    rw [ha, div_pow, sq_sqrt hN'.le, mul_div_cancel₀ _ hN'.ne']
  -- a Gaussian integral makes the exponent linear in the overlap
  have hmgf : ∀ t : ℝ, ∫ z, exp (t * z) ∂gaussianReal 0 1 = exp (t ^ 2 / 2) := fun t => by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
    simpa only [mgf, id_eq, NNReal.coe_one, one_mul, zero_mul, zero_add] using h
  have e : ∀ σ τ : Fin N → ℤˣ, exp (β ^ 2 * overlapSum σ τ ^ 2 / (2 * N))
      = ∫ z, exp (a * overlapSum σ τ * z) ∂gaussianReal 0 1 := fun σ τ => by
    rw [hmgf, ha, mul_pow, div_pow, sq_sqrt hN'.le]
    congr 1
    field_simp
  have hsum : ∀ z : ℝ, ∑ σ : Fin N → ℤˣ, ∑ τ : Fin N → ℤˣ, exp (a * overlapSum σ τ * z)
      = 4 ^ N * cosh (a * z) ^ N := by
    intro z
    have h1 : ∀ σ : Fin N → ℤˣ, ∑ τ : Fin N → ℤˣ, exp (a * overlapSum σ τ * z)
        = (2 * cosh (a * z)) ^ N := by
      intro σ
      have h := sum_exp_sum_signValue (V := Fin N) fun i => a * z * signValue (σ i)
      have hc : ∀ i, cosh (a * z * signValue (σ i)) = cosh (a * z) := fun i => by
        rcases signValue_eq_or (σ i) with h | h <;> simp [h]
      simp only [hc, prod_const, card_univ, Fintype.card_fin] at h
      rw [← h]
      refine sum_congr rfl fun τ _ => congrArg exp ?_
      rw [overlapSum, mul_sum, sum_mul]
      exact sum_congr rfl fun i _ => by ring
    simp only [h1, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_units_int, nsmul_eq_mul]
    rw [mul_pow, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow]
    norm_num
  have hi : ∀ t : ℝ, Integrable (fun z => exp (t * z)) (gaussianReal 0 1) := fun t =>
    integrable_exp_mul_gaussianReal t
  have hint : Integrable (fun z => 4 ^ N * cosh (a * z) ^ N) (gaussianReal 0 1) := by
    simp only [← hsum]
    exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => hi _
  have hsq : Integrable (fun z => exp (β ^ 2 * z ^ 2 / 2)) (gaussianReal 0 1) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_exp_mul_sq_gaussianReal hβ]
    exact inv_ne_zero (sqrt_pos.2 (sub_pos.2 hβ)).ne'
  have hle : ∀ z : ℝ, 4 ^ N * cosh (a * z) ^ N ≤ 4 ^ N * exp (β ^ 2 * z ^ 2 / 2) := by
    intro z
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) N).trans_eq ?_
    rw [← exp_natCast_mul, ← ha2]
    congr 1
    ring
  have h := integral_mono hint (hsq.const_mul _) hle
  rw [integral_const_mul (4 ^ N) fun z => exp (β ^ 2 * z ^ 2 / 2),
    integral_exp_mul_sq_gaussianReal hβ] at h
  refine le_trans (le_of_eq ?_) h
  simp only [e, ← hsum]
  rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => hi _]
  exact sum_congr rfl fun σ _ => (integral_finsetSum _ fun τ _ => hi _).symm

/-- The mean of the partition function, `E Z = 2^N e^{β² N / 4}`. -/
theorem integral_expSum_sk (N : ℕ) (β : ℝ) :
    ∫ g, expSum (skWeight (V := Fin N) 0) (skCoeff β) g ∂stdGaussianPi (Fin N × Fin N)
      = 2 ^ N * exp (β ^ 2 * N / 4) := by
  have h : ∀ σ : Fin N → ℤˣ,
      ∫ g, exp (∑ p, skCoeff β σ p * g p) ∂stdGaussianPi (Fin N × Fin N)
        = exp (β ^ 2 * N / 4) := fun σ => by
    have hc := gaussianCov_skCoeff_self β σ
    simp only [gaussianCov, ← sq, Fintype.card_fin] at hc
    rw [integral_exp_sum_mul_stdGaussianPi, hc]
    ring_nf
  simp only [expSum, skWeight_zero, one_mul]
  rw [integral_finsetSum _ fun σ _ => integrable_exp_sum_mul_stdGaussianPi _]
  simp only [h, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_units_int, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

private theorem expSum_sk_sq (g : Fin N × Fin N → ℝ) :
    expSum (skWeight (V := Fin N) 0) (skCoeff β) g ^ 2
      = ∑ σ : Fin N → ℤˣ, ∑ τ : Fin N → ℤˣ,
          exp (∑ p, (skCoeff β σ p + skCoeff β τ p) * g p) := by
  simp only [expSum, skWeight_zero, one_mul, sq, sum_mul_sum, ← exp_add, add_mul,
    sum_add_distrib]

private theorem integrable_expSum_sk_sq :
    Integrable (fun g => expSum (skWeight (V := Fin N) 0) (skCoeff β) g ^ 2)
      (stdGaussianPi (Fin N × Fin N)) := by
  simp only [expSum_sk_sq]
  exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ =>
    integrable_exp_sum_mul_stdGaussianPi _

/-- **The second moment**: without a field and for `|β| < 1`, `E Z² ≤ (E Z)² / √(1 - β²)`. -/
theorem integral_partitionFunction_sq_sk_le (hN : 0 < N) (hβ : β ^ 2 < 1) :
    ∫ g, expSum (skWeight (V := Fin N) 0) (skCoeff β) g ^ 2 ∂stdGaussianPi (Fin N × Fin N)
      ≤ (∫ g, expSum (skWeight (V := Fin N) 0) (skCoeff β) g
          ∂stdGaussianPi (Fin N × Fin N)) ^ 2 * (√(1 - β ^ 2))⁻¹ := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h : ∀ σ τ : Fin N → ℤˣ,
      ∫ g, exp (∑ p, (skCoeff β σ p + skCoeff β τ p) * g p) ∂stdGaussianPi (Fin N × Fin N)
        = exp (β ^ 2 * N / 2) * exp (β ^ 2 * overlapSum σ τ ^ 2 / (2 * N)) := by
    intro σ τ
    have e : ∑ p, (skCoeff β σ p + skCoeff β τ p) ^ 2
        = gaussianCov (skCoeff β) σ σ + gaussianCov (skCoeff β) τ τ
          + 2 * gaussianCov (skCoeff β) σ τ := by
      simp only [gaussianCov, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun p _ => by ring
    rw [integral_exp_sum_mul_stdGaussianPi, e, gaussianCov_skCoeff_self,
      gaussianCov_skCoeff_self, gaussianCov_skCoeff, Fintype.card_fin, ← exp_add]
    congr 1
    field_simp
    ring
  rw [integral_expSum_sk]
  simp only [expSum_sk_sq]
  rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ =>
    integrable_exp_sum_mul_stdGaussianPi _]
  simp only [integral_finsetSum _ fun τ _ => integrable_exp_sum_mul_stdGaussianPi _, h,
    ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_exp_overlapSum_sq_le hN hβ) (exp_pos _).le).trans_eq ?_
  have e1 : exp (β ^ 2 * N / 2) = exp (β ^ 2 * N / 4) ^ 2 := by
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have e2 : (4 : ℝ) ^ N = (2 ^ N) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [e1, e2]
  ring

/-- `log Z` fluctuates on the scale `√N`: `Var(log Z) ≤ β² N / 2`. -/
theorem variance_log_partitionFunction_sk_le (N : ℕ) (β h : ℝ) :
    ∫ g, log (expSum (skWeight (V := Fin N) h) (skCoeff β) g) ^ 2
          ∂stdGaussianPi (Fin N × Fin N)
        - gaussianLogSum (skWeight (V := Fin N) h) (skCoeff β) ^ 2 ≤ β ^ 2 * N / 2 :=
  variance_log_expSum_le (skWeight_pos h) fun σ => by
    rw [gaussianCov_skCoeff_self, Fintype.card_fin]

/-- The lower bound for one system, from Paley–Zygmund and Chebyshev. -/
private theorem le_skPressure (hN : 0 < N) (hβ : β ^ 2 < 1) :
    log 2 + β ^ 2 / 4
        - (log 2 + √((β ^ 2 * N + 2) / (√(1 - β ^ 2) / 4))) / N ≤ skPressure N β 0 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set μ := stdGaussianPi (Fin N × Fin N) with hμ
  set Z := expSum (skWeight (V := Fin N) 0) (skCoeff β) with hZ
  set F := fun g => log (Z g) with hF
  set m := ∫ g, Z g ∂μ with hm
  have hmv : m = 2 ^ N * exp (β ^ 2 * N / 4) := integral_expSum_sk N β
  have hm0 : 0 < m := hmv ▸ by positivity
  have hZpos : ∀ g, 0 < Z g := expSum_pos (skWeight_pos 0)
  have hZm : Measurable Z := measurable_expSum
  have hZ2 : Integrable (fun g => Z g ^ 2) μ := integrable_expSum_sk_sq
  have hZi : Integrable Z μ := by
    simp only [hZ]
    unfold expSum
    exact integrable_finsetSum _ fun σ _ =>
      (integrable_exp_sum_mul_stdGaussianPi _).const_mul _
  set ρ := √(1 - β ^ 2) / 4 with hρ
  have hs0 : 0 < √(1 - β ^ 2) := sqrt_pos.2 (sub_pos.2 hβ)
  have hρ0 : 0 < ρ := div_pos hs0 (by norm_num)
  -- Paley and Zygmund
  set A : Set (Fin N × Fin N → ℝ) := {g | m / 2 ≤ Z g} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const hZm
  have hPA : ρ ≤ μ.real A := by
    set V := ∫ g, Z g ^ 2 ∂μ with hV
    have hVle : V ≤ m ^ 2 * (√(1 - β ^ 2))⁻¹ := integral_partitionFunction_sq_sk_le hN hβ
    have hmV : m ^ 2 ≤ V := by
      have h : ∫ g, (2 * m * Z g - m ^ 2) ∂μ ≤ V :=
        integral_mono ((hZi.const_mul _).sub (integrable_const _)) hZ2 fun g => by
          nlinarith [sq_nonneg (Z g - m)]
      rw [integral_sub (hZi.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul, ← hm] at h
      linarith
    have hV0 : 0 < V := lt_of_lt_of_le (pow_pos hm0 2) hmV
    set t := m / (2 * V) with ht
    have ht0 : 0 < t := div_pos hm0 (by positivity)
    have hpt : ∀ g, Z g ≤ m / 2 + (t * Z g ^ 2 + A.indicator (fun _ => t⁻¹) g) / 2 := by
      intro g
      by_cases hg : g ∈ A
      · rw [Set.indicator_of_mem hg]
        have h1 : 0 ≤ t⁻¹ * (t * Z g - 1) ^ 2 :=
          mul_nonneg (inv_nonneg.2 ht0.le) (sq_nonneg _)
        have e : t⁻¹ * (t * Z g - 1) ^ 2 = t * Z g ^ 2 - 2 * Z g + t⁻¹ := by
          have := ht0.ne'
          field_simp
          ring
        linarith
      · rw [Set.indicator_of_notMem hg, add_zero]
        have h1 : Z g < m / 2 := not_le.1 hg
        have h2 : 0 ≤ t * Z g ^ 2 := mul_nonneg ht0.le (sq_nonneg _)
        linarith
    have hind : Integrable (A.indicator fun _ => t⁻¹) μ := (integrable_const _).indicator hAm
    have h2 : Integrable (fun g => (t * Z g ^ 2 + A.indicator (fun _ => t⁻¹) g) / 2) μ :=
      ((hZ2.const_mul t).add hind).div_const 2
    have h3 : Integrable (fun g => m / 2 + (t * Z g ^ 2 + A.indicator (fun _ => t⁻¹) g) / 2) μ :=
      (integrable_const _).add h2
    have h := integral_mono hZi h3 hpt
    rw [integral_add (integrable_const _) h2, integral_const, probReal_univ, one_smul,
      integral_div, integral_add (hZ2.const_mul t) hind, integral_const_mul,
      integral_indicator_const _ hAm, smul_eq_mul, ← hm, ← hV] at h
    have htV : t * V = m / 2 := by
      rw [ht]
      field_simp
    have h4 : m / 2 ≤ μ.real A * t⁻¹ := by linarith
    rw [← div_eq_mul_inv, le_div_iff₀ ht0] at h4
    have h5 : ρ ≤ m / 2 * t := by
      have e : m / 2 * t = m ^ 2 / (4 * V) := by
        rw [ht]
        ring
      rw [e, le_div_iff₀ (by positivity), hρ]
      have h6 := mul_le_mul_of_nonneg_left hVle hs0.le
      rw [mul_left_comm, mul_inv_cancel₀ hs0.ne', mul_one] at h6
      linarith
    exact h5.trans h4
  -- Chebyshev
  set L := β ^ 2 * N / 2 with hL
  have hL0 : 0 ≤ L := by positivity
  set s := √((β ^ 2 * N + 2) / ρ) with hs
  have hspos : 0 < s := sqrt_pos.2 (div_pos (by positivity) hρ0)
  have hs2 : s ^ 2 = (β ^ 2 * N + 2) / ρ := sq_sqrt (div_nonneg (by positivity) hρ0.le)
  have hFm : Measurable F := hZm.log
  have hFL : MemLp F 2 μ := by
    refine (memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).2 ?_
    have hM : ∀ (σ : Fin N → ℤˣ) p, |skCoeff β σ p| ≤ ∑ σ : Fin N → ℤˣ, ∑ p, |skCoeff β σ p| :=
      fun σ p => (single_le_sum (f := fun p => |skCoeff β σ p|) (fun _ _ => abs_nonneg _)
        (mem_univ p)).trans (single_le_sum (f := fun σ => ∑ p, |skCoeff β σ p|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ σ))
    have hg : HasExpGrowth F := .of_le_add_mul_sum (abs_nonneg _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (abs_log_expSum_le (skWeight_pos 0) hM)
    simp only [sq]
    exact (hg.mul hg).integrable (hFm.mul hFm).aestronglyMeasurable
  set EF := ∫ g, F g ∂μ with hEF
  have hvar : variance F μ ≤ L := by
    rw [variance_eq_sub hFL]
    exact variance_log_partitionFunction_sk_le N β 0
  set B : Set (Fin N × Fin N → ℝ) := {g | s ≤ |F g - EF|} with hB
  have hPB : μ.real B < ρ := by
    have h := meas_ge_le_variance_div_sq hFL hspos
    have h' := ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) h
    refine h'.trans_lt ?_
    rw [div_lt_iff₀ (pow_pos hspos 2), hs2, mul_div_cancel₀ _ hρ0.ne']
    exact hvar.trans_lt (by rw [hL]; linarith [mul_nonneg (sq_nonneg β) hN'.le])
  have hne : ¬A ⊆ B := fun h => absurd (measureReal_mono (μ := μ) h) (not_le.2 (hPB.trans_le hPA))
  obtain ⟨g, hgA, hgB⟩ := Set.not_subset.1 hne
  have h1 : log (m / 2) ≤ F g := log_le_log (by positivity) hgA
  have h2 : F g - EF < s := (abs_lt.1 (not_le.1 hgB)).2
  have h3 : log (m / 2) = N * log 2 + β ^ 2 * N / 4 - log 2 := by
    rw [hmv, log_div (by positivity) two_ne_zero, log_mul (by positivity) (exp_ne_zero _),
      log_exp, log_pow]
  have h4 : skPressure N β 0 = EF / N := rfl
  rw [h4, le_div_iff₀ hN', sub_mul, div_mul_cancel₀ _ hN'.ne']
  linarith only [h1, h2, h3]

/-- **The high temperature phase of the model of Sherrington and Kirkpatrick** (Aizenman,
Lebowitz, Ruelle): without a field and for `|β| < 1`, `p_N(β) → log 2 + β² / 4`. -/
theorem tendsto_skPressure_of_abs_lt_one (hβ : |β| < 1) :
    Tendsto (fun N => skPressure N β 0) atTop (𝓝 (log 2 + β ^ 2 / 4)) := by
  have hβ2 : β ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one β).2 hβ
  set ρ := √(1 - β ^ 2) / 4 with hρ
  have hsmall : Tendsto (fun N : ℕ => (log 2 + √((β ^ 2 * N + 2) / ρ)) / N) atTop (𝓝 0) := by
    have h1 := tendsto_const_div_atTop_nhds_zero_nat (log 2)
    have h2 : Tendsto (fun N : ℕ => √((β ^ 2 * (N : ℝ)⁻¹ + 2 * (N : ℝ)⁻¹ ^ 2) / ρ)) atTop
        (𝓝 (√((β ^ 2 * 0 + 2 * 0 ^ 2) / ρ))) :=
      (((tendsto_inv_atTop_nhds_zero_nat.const_mul _).add
        ((tendsto_inv_atTop_nhds_zero_nat.pow 2).const_mul _)).div_const _).sqrt
    have h0 : √((β ^ 2 * 0 + 2 * 0 ^ 2) / ρ) = 0 := by simp
    rw [h0] at h2
    have := h1.add h2
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    rw [add_div (log 2)]
    congr 1
    have e : (β ^ 2 * (N : ℝ)⁻¹ + 2 * (N : ℝ)⁻¹ ^ 2) / ρ
        = (β ^ 2 * N + 2) / ρ / (N : ℝ) ^ 2 := by
      field_simp
    rw [e, sqrt_div' _ (sq_nonneg _), sqrt_sq hN'.le]
  have hlow := hsmall.const_sub (log 2 + β ^ 2 / 4)
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (.of_forall fun N => ?_)
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact le_skPressure hN hβ2
  · simpa only [cosh_zero, log_one, add_zero] using skPressure_le N β 0

end PhysicsMath.StatisticalMechanics.SpinGlasses

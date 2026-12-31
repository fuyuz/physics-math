module

public import Mathlib.Probability.Moments.Variance
public import PhysicsMath.Mathematics.GaussianRealBounds
public import PhysicsMath.StatisticalMechanics.SpinGlasses.RandomEnergy

/-!
# The thermodynamic limit of the random energy model

Derrida's solution: with `β_c = 2 √(log 2)`, the pressure `p_N(β) = E[log Z_N(β)] / N` of
`RandomEnergy.lean` tends to `log 2 + β² / 4` for `0 ≤ β ≤ β_c` and to `β √(log 2)` for
`β ≥ β_c`.

Below `β_c` the proof counts the states with `-E σ ≥ β N / 2`. Their number is close to its mean
because the energies of different states are independent (Chebyshev). Above `β_c` it uses the
convexity of `p_N` and the bound `p_N' ≤ √(log 2)`.

## Physical assumptions
No new postulate, see `RandomEnergy.lean`.

## Not covered
Convergence of `log Z_N / N` for typical realizations of the disorder (only the mean), the size of
the fluctuations, negative `β`.

## Main definitions
- `remCriticalBeta`: `β_c = 2 √(log 2)`
- `remLimit`: the limit of `p_N`

## Main results
- `remPressure_le_mul_sqrt`: `p_N(β) ≤ β √(log 2)` for every `N` and `β ≥ β_c`
- `tendsto_remPressure_of_lt`: the high temperature phase
- `tendsto_remPressure_of_ge`: the frozen phase
- `tendsto_remPressure`: `p_N → remLimit` for all `β ≥ 0`

## References
- B. Derrida, *Random-energy model: limit of a family of disordered models*, Phys. Rev. Lett.
  **45**, 79 (1980)
- B. Derrida, *Random-energy model: an exactly solvable model of disordered systems*, Phys. Rev. B
  **24**, 2613 (1981)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset Filter PhysicsMath.Mathematics
  PhysicsMath.StatisticalMechanics.Canonical
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.SpinGlasses

/-- The inverse of the freezing temperature, `β_c = 2 √(log 2)`. -/
noncomputable def remCriticalBeta : ℝ := 2 * √(log 2)

/-- The limit of `p_N(β)`: `log 2 + β² / 4` up to `β_c`, and `β √(log 2)` beyond. -/
noncomputable def remLimit (β : ℝ) : ℝ :=
  if β ≤ remCriticalBeta then log 2 + β ^ 2 / 4 else β * √(log 2)

theorem remCriticalBeta_pos : 0 < remCriticalBeta :=
  mul_pos two_pos (sqrt_pos.2 (log_pos one_lt_two))

theorem remCriticalBeta_sq : remCriticalBeta ^ 2 = 4 * log 2 := by
  rw [remCriticalBeta, mul_pow, sq_sqrt (log_nonneg one_le_two)]
  ring

theorem remCriticalBeta_mul_sqrt : remCriticalBeta * √(log 2) = 2 * log 2 := by
  rw [remCriticalBeta, mul_assoc, mul_self_sqrt (log_nonneg one_le_two)]

/-- **In the frozen phase `p_N(β) ≤ β √(log 2)`**, already for every finite `N`. -/
theorem remPressure_le_mul_sqrt (N : ℕ) {β : ℝ} (hβ : remCriticalBeta ≤ β) :
    remPressure N β ≤ β * √(log 2) := by
  have hc : remPressure N remCriticalBeta ≤ remCriticalBeta * √(log 2) := by
    refine (remPressure_le N _).trans_eq ?_
    rw [remCriticalBeta_sq, remCriticalBeta_mul_sqrt]
    ring
  rcases hβ.eq_or_lt with rfl | hlt
  · exact hc
  have hd := hasDerivAt_remPressure N β
  have h := (convexOn_remPressure N).slope_le_of_hasDerivAt (Set.mem_univ remCriticalBeta)
    (Set.mem_univ β) hlt hd
  rw [← hd.deriv] at h
  replace h := h.trans (deriv_remPressure_le N β)
  rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at h
  linarith

private theorem sqrt_half_mul_sqrt_two_mul {x : ℝ} (hx : 0 ≤ x) :
    √(x / 2) * √(2 * x) = x := by
  rw [← sqrt_mul (by positivity), show x / 2 * (2 * x) = x ^ 2 by ring, sqrt_sq hx]

/-- The mean number of the states with `g σ ≥ a √(2N)` grows exponentially with `N`. -/
private theorem exp_le_half_mean_count {N : ℕ} (hN : 0 < N) {a r : ℝ} (ha : 0 ≤ a)
    (hr : r = log 2 - (a + (√(2 * N))⁻¹) ^ 2 - (log (√(2 * π)) + log 2) / N) :
    exp (N * r) ≤ (2 : ℝ) ^ N * (gaussianReal 0 1).real (Set.Ici (a * √(2 * N))) / 2 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set u := a * √(2 * N) with hu
  have hu0 : 0 ≤ u := mul_nonneg ha (sqrt_nonneg _)
  have hs : √(2 * N) * √(2 * N) = 2 * N := mul_self_sqrt (by positivity)
  have hs0 : √(2 * (N : ℝ)) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  have htail : exp (-(u + 1) ^ 2 / 2) / √(2 * π) ≤ (gaussianReal 0 1).real (Set.Ici u) :=
    exp_div_le_gaussianReal_Ici hu0
  have e : exp (N * r) = (2 : ℝ) ^ N * (exp (-(u + 1) ^ 2 / 2) / √(2 * π)) / 2 := by
    have h1 : (u + 1) ^ 2 / 2 = N * (a + (√(2 * N))⁻¹) ^ 2 := by
      have : u + 1 = √(2 * N) * (a + (√(2 * N))⁻¹) := by
        rw [hu, mul_add, mul_inv_cancel₀ hs0]
        ring
      rw [this, mul_pow, sq (√(2 * N)), hs]
      ring
    have h2 : (N : ℝ) * r = N * log 2 + -(u + 1) ^ 2 / 2 - log (√(2 * π)) - log 2 := by
      rw [neg_div, h1, hr]
      field_simp
      ring
    rw [h2, exp_sub, exp_sub, exp_add, exp_natCast_mul, exp_log two_pos,
      exp_log (by positivity)]
    ring
  rw [e]
  gcongr

/-- **Chebyshev for counting**: the number of independent standard Gaussians that fall in `A`
differs from its mean `m` by at least `m / 2` with a probability of at most `4 / m`. -/
private theorem measureReal_count_far_le {ι : Type*} [Fintype ι] {A : Set ℝ}
    (hA : MeasurableSet A) {m : ℝ} (hm : Fintype.card ι * (gaussianReal 0 1).real A = m)
    (hm0 : 0 < m) :
    (stdGaussianPi ι).real {g | m / 2 ≤ |(∑ i, A.indicator 1 (g i)) - m|} ≤ 2 * (m / 2)⁻¹ := by
  classical
  set X : ℝ → ℝ := A.indicator 1 with hX
  have hXm : Measurable X := measurable_one.indicator hA
  have hXL : MemLp X 2 (gaussianReal 0 1) := by
    refine MemLp.of_bound hXm.aestronglyMeasurable 1 (.of_forall fun x => ?_)
    simp only [hX, Set.indicator_apply, Pi.one_apply]
    split_ifs <;> simp
  have hXint : ∫ x, X x ∂gaussianReal 0 1 = (gaussianReal 0 1).real A := integral_indicator_one hA
  set n : (ι → ℝ) → ℝ := ∑ i, fun g => X (g i) with hn
  have hnapp : ∀ g, n g = ∑ i, X (g i) := fun g => Finset.sum_apply _ _ _
  have hXi : ∀ i : ι, MemLp (fun g : ι → ℝ => X (g i)) 2 (stdGaussianPi ι) := fun i =>
    hXL.comp_measurePreserving (measurePreserving_eval _ i)
  have hnL : MemLp n 2 (stdGaussianPi ι) := memLp_finsetSum' _ fun i _ => hXi i
  have hnmean : ∫ g, n g ∂stdGaussianPi ι = m := by
    simp only [hnapp]
    rw [integral_finsetSum _ fun i _ => (hXi i).integrable one_le_two]
    have : ∀ i : ι, ∫ g, X (g i) ∂stdGaussianPi ι = (gaussianReal 0 1).real A := fun i => by
      rw [integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
        hXm.aestronglyMeasurable, hXint]
    rw [sum_congr rfl fun i _ => this i, sum_const, card_univ, nsmul_eq_mul, hm]
  have hnvar : variance n (stdGaussianPi ι) ≤ m := by
    have h := variance_sum_pi (μ := fun _ : ι => gaussianReal 0 1) (X := fun _ => X) fun _ => hXL
    have h1 : variance X (gaussianReal 0 1) ≤ (gaussianReal 0 1).real A := by
      refine (variance_le_expectation_sq hXm.aestronglyMeasurable).trans_eq ?_
      rw [← hXint]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hX, Pi.pow_apply, Set.indicator_apply, Pi.one_apply]
      split_ifs <;> simp
    rw [hn, stdGaussianPi, h, sum_const, card_univ, nsmul_eq_mul, ← hm]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have h := meas_ge_le_variance_div_sq hnL (half_pos hm0)
  rw [hnmean] at h
  have h' := ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) h
  simp only [← hnapp]
  refine h'.trans ((div_le_div_of_nonneg_right hnvar (sq_nonneg _)).trans_eq ?_)
  field_simp

/-- A lower bound for `log Z` for every realization of the disorder: if at least `K` states have
`g σ ≥ u`, then `log Z ≥ β √(N/2) u + log K`; otherwise a single state is used. -/
private theorem sub_indicator_le_log_partitionFunction (N : ℕ) {β u K : ℝ} (hβ : 0 ≤ β)
    (hK : 0 < K) (σ₀ : RemState N) (B : Set (RemState N → ℝ))
    (hB : ∀ g ∉ B, K ≤ ∑ σ, (Set.Ici u).indicator 1 (g σ)) (g : RemState N → ℝ) :
    β * √(N / 2) * u + log K - B.indicator (fun _ => β * √(N / 2) * u + log K) g
        - β * √(N / 2) * |g σ₀|
      ≤ log (partitionFunction (remEnergy N g) β) := by
  have hterm : ∀ σ, exp (-β * remEnergy N g σ) = exp (β * √(N / 2) * g σ) := fun σ => by
    rw [remEnergy]
    ring_nf
  have hβs : 0 ≤ β * √(N / 2) := mul_nonneg hβ (sqrt_nonneg _)
  by_cases hg : g ∈ B
  · rw [Set.indicator_of_mem hg, sub_self, zero_sub,
      le_log_iff_exp_le (partitionFunction_pos _ _)]
    refine le_trans (exp_le_exp.2 ?_) (single_le_sum (f := fun σ => exp (-β * remEnergy N g σ))
      (fun _ _ => (exp_pos _).le) (mem_univ σ₀))
    have e : -β * remEnergy N g σ₀ = β * √(N / 2) * g σ₀ := by
      rw [remEnergy]
      ring
    rw [e, neg_le, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs (g σ₀)) hβs
  · rw [Set.indicator_of_notMem hg, sub_zero]
    refine le_trans (sub_le_self _ (mul_nonneg hβs (abs_nonneg _))) ?_
    have hZ : (∑ σ, (Set.Ici u).indicator 1 (g σ)) * exp (β * √(N / 2) * u)
        ≤ partitionFunction (remEnergy N g) β := by
      rw [sum_mul]
      refine sum_le_sum fun σ _ => ?_
      simp only [Set.indicator_apply, Set.mem_Ici, Pi.one_apply]
      split_ifs with h
      · rw [one_mul, hterm]
        exact exp_le_exp.2 (mul_le_mul_of_nonneg_left h hβs)
      · rw [zero_mul]
        exact (exp_pos _).le
    have h1 := log_le_log (mul_pos hK (exp_pos _))
      ((mul_le_mul_of_nonneg_right (hB g hg) (exp_pos _).le).trans hZ)
    rw [log_mul hK.ne' (exp_ne_zero _), log_exp] at h1
    linarith

/-- The lower bound from counting the states with `g σ ≥ a √(2N)`. -/
private theorem remPressure_ge {N : ℕ} (hN : 0 < N) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (hsmall : 2 * exp (-(N * (log 2 - (a + (√(2 * N))⁻¹) ^ 2
      - (log (√(2 * π)) + log 2) / N))) ≤ 1) :
    (β * a + (log 2 - (a + (√(2 * N))⁻¹) ^ 2 - (log (√(2 * π)) + log 2) / N))
        * (1 - 2 * exp (-(N * (log 2 - (a + (√(2 * N))⁻¹) ^ 2
          - (log (√(2 * π)) + log 2) / N))))
      - β * √(N / 2) / N ≤ remPressure N β
    ∨ β * a + (log 2 - (a + (√(2 * N))⁻¹) ^ 2 - (log (√(2 * π)) + log 2) / N) < 0 := by
  set r := log 2 - (a + (√(2 * N))⁻¹) ^ 2 - (log (√(2 * π)) + log 2) / N with hr
  rcases lt_or_ge (β * a + r) 0 with hneg | hpos
  · exact Or.inr hneg
  refine Or.inl ?_
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set u := a * √(2 * N) with hu
  set q := (gaussianReal 0 1).real (Set.Ici u) with hq
  set M : ℝ := (2 : ℝ) ^ N with hM
  have hMq : exp (N * r) ≤ M * q / 2 := exp_le_half_mean_count hN ha hr
  have hMq0 : 0 < M * q := by linarith [exp_pos (N * r)]
  have hcard : (Fintype.card (RemState N) : ℝ) = M := by
    rw [card_remState, hM, Nat.cast_pow, Nat.cast_ofNat]
  set B : Set (RemState N → ℝ) :=
    {g | M * q / 2 ≤ |(∑ σ, (Set.Ici u).indicator 1 (g σ)) - M * q|} with hB
  have hBm : MeasurableSet B := by
    have : Measurable fun g : RemState N → ℝ => ∑ σ, (Set.Ici u).indicator (1 : ℝ → ℝ) (g σ) :=
      Finset.measurable_sum _ fun σ _ =>
        (measurable_one.indicator measurableSet_Ici).comp (measurable_pi_apply σ)
    exact measurableSet_le measurable_const (this.sub_const _).norm
  have hPB : (stdGaussianPi (RemState N)).real B ≤ 2 * exp (-(N * r)) := by
    refine (measureReal_count_far_le (measurableSet_Ici (a := u))
      (by rw [hcard]) hMq0).trans ?_
    rw [exp_neg]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (exp_pos _) hMq) two_pos.le
  set L := β * √(N / 2) * u + log (M * q / 2) with hL
  have hLr : (β * a + r) * N ≤ L := by
    have h := log_le_log (exp_pos _) hMq
    rw [log_exp] at h
    have e : √(N / 2) * u = a * N := by
      rw [hu]
      linear_combination a * sqrt_half_mul_sqrt_two_mul hN'.le
    rw [hL, mul_assoc, e]
    linarith
  set σ0 : RemState N := 1
  have hpt : ∀ g : RemState N → ℝ,
      L - B.indicator (fun _ => L) g - β * √(N / 2) * |g σ0|
        ≤ log (partitionFunction (remEnergy N g) β) :=
    sub_indicator_le_log_partitionFunction N hβ (half_pos hMq0) σ0 B fun g hg => by
      rw [hB, Set.mem_ofPred_eq, not_le, abs_lt] at hg
      linarith [hg.1]
  have habs : Integrable (fun g : RemState N → ℝ => |g σ0|) (stdGaussianPi (RemState N)) :=
    ((HasExponentialGrowth.eval σ0).integrable (measurable_pi_apply σ0).aestronglyMeasurable).abs
  have habs1 : ∫ g : RemState N → ℝ, |g σ0| ∂stdGaussianPi (RemState N) ≤ 1 := by
    rw [integral_comp_eval (μ := fun _ : RemState N => gaussianReal 0 1) (i := σ0)
      (f := fun x => |x|) continuous_abs.aestronglyMeasurable]
    exact integral_abs_gaussianReal_le_one
  have hind : Integrable (B.indicator fun _ => L) (stdGaussianPi (RemState N)) :=
    (integrable_const L).indicator hBm
  have h1 : Integrable (fun g => L - B.indicator (fun _ => L) g) (stdGaussianPi (RemState N)) :=
    (integrable_const L).sub hind
  have h2 := habs.const_mul (β * √(N / 2))
  have h3 : Integrable (fun g => L - B.indicator (fun _ => L) g - β * √(N / 2) * |g σ0|)
      (stdGaussianPi (RemState N)) := h1.sub h2
  have hint := integral_mono h3 (integrable_log_partitionFunction_rem N β) hpt
  rw [integral_sub h1 h2, integral_sub (integrable_const L) hind, integral_const_mul,
    integral_indicator_const L hBm, integral_const, probReal_univ, one_smul, smul_eq_mul] at hint
  rw [remPressure, le_div_iff₀ hN', sub_mul, div_mul_cancel₀ _ hN'.ne']
  refine le_trans ?_ hint
  have hL0 : 0 ≤ L := le_trans (mul_nonneg hpos hN'.le) hLr
  have h4 : (β * a + r) * N * (1 - 2 * exp (-(N * r)))
      ≤ L * (1 - (stdGaussianPi (RemState N)).real B) :=
    mul_le_mul hLr (by linarith) (by linarith) hL0
  have h5 := mul_le_mul_of_nonneg_left habs1 (mul_nonneg hβ (sqrt_nonneg ((N : ℝ) / 2)))
  linear_combination h4 + h5

/-- **The high temperature phase of the random energy model**: for `0 ≤ β < β_c`,
`p_N(β) → log 2 + β² / 4`, the annealed value. -/
theorem tendsto_remPressure_of_lt {β : ℝ} (hβ : 0 ≤ β) (hc : β < remCriticalBeta) :
    Tendsto (fun N => remPressure N β) atTop (𝓝 (log 2 + β ^ 2 / 4)) := by
  set a := β / 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have hgap : 0 < log 2 - a ^ 2 := by
    have := pow_lt_pow_left₀ hc hβ two_ne_zero
    rw [remCriticalBeta_sq] at this
    rw [ha, div_pow]
    linarith
  set r : ℕ → ℝ := fun N =>
    log 2 - (a + (√(2 * N))⁻¹) ^ 2 - (log (√(2 * π)) + log 2) / N with hr
  have hrlim : Tendsto r atTop (𝓝 (log 2 - a ^ 2)) := by
    have h1 : Tendsto (fun N : ℕ => (√(2 * N))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
    have h2 := tendsto_const_div_atTop_nhds_zero_nat (log (√(2 * π)) + log 2)
    have := (((h1.const_add a).pow 2).const_sub (log 2)).sub h2
    rw [add_zero, sub_zero] at this
    exact this
  have hexp : Tendsto (fun N : ℕ => 2 * exp (-(N * r N))) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ => (N : ℝ) * r N) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_pos hgap hrlim
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul 2
  have hsqrt : Tendsto (fun N : ℕ => β * √(N / 2) / N) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ => β * (√(2 * N))⁻¹) atTop (𝓝 (β * 0)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))).const_mul β
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hs0 : √(2 * (N : ℝ)) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    rw [eq_div_iff hN'.ne', mul_assoc, inv_mul_eq_div, eq_comm, ← sub_eq_zero]
    have : √(N / 2) = N / √(2 * N) :=
      (eq_div_iff hs0).2 (sqrt_half_mul_sqrt_two_mul hN'.le)
    rw [this]
    ring
  have hlow : Tendsto (fun N : ℕ => (β * a + r N) * (1 - 2 * exp (-(N * r N)))
      - β * √(N / 2) / N) atTop (𝓝 (log 2 + β ^ 2 / 4)) := by
    have := (((hrlim.const_add (β * a)).mul (hexp.const_sub 1))).sub hsqrt
    have e : (β * a + (log 2 - a ^ 2)) * (1 - 0) - 0 = log 2 + β ^ 2 / 4 := by
      rw [ha]
      ring
    rwa [e] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (.of_forall fun N => remPressure_le N β)
  have hpos : 0 < β * a + (log 2 - a ^ 2) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hβ ha0) hgap
  filter_upwards [eventually_gt_atTop 0, hexp.eventually_le_const one_pos,
    (hrlim.const_add (β * a)).eventually_const_lt hpos] with N hN h1 h2
  exact (remPressure_ge hN ha0 hβ h1).resolve_right (not_lt.2 h2.le)

/-- **The frozen phase of the random energy model**: for `β ≥ β_c`, `p_N(β) → β √(log 2)`. -/
theorem tendsto_remPressure_of_ge {β : ℝ} (hβ : remCriticalBeta ≤ β) :
    Tendsto (fun N => remPressure N β) atTop (𝓝 (β * √(log 2))) := by
  refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => .of_forall fun N =>
    (remPressure_le_mul_sqrt N hβ).trans_lt hy⟩
  set bc := remCriticalBeta with hbc
  have hbc0 : 0 < bc := remCriticalBeta_pos
  -- the value of the bound from the chord between `β_c - 2 ε` and `β_c - ε`
  set h : ℝ → ℝ := fun ε =>
    log 2 + (bc - ε) ^ 2 / 4 + (β - (bc - ε)) * ((2 * bc - 3 * ε) / 4) with hh
  have h0 : h 0 = β * √(log 2) := by
    have h1 : bc ^ 2 = 4 * log 2 := remCriticalBeta_sq
    have h2 : bc = 2 * √(log 2) := rfl
    simp only [hh, sub_zero, mul_zero]
    linear_combination (-1 / 4 : ℝ) * h1 + β / 2 * h2
  have hcont : Continuous h := by fun_prop
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), y < h ε ∧ 2 * ε < bc ∧ 0 < ε := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ self_mem_nhdsWithin)
    · exact ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_const_lt (h0 ▸ hy)
    · have : Tendsto (fun ε : ℝ => 2 * ε) (𝓝 0) (𝓝 (2 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact (this.mono_left nhdsWithin_le_nhds).eventually_lt_const hbc0
  obtain ⟨ε, hy', h2ε, hε⟩ := hev.exists
  set b1 := bc - 2 * ε with hb1
  set b2 := bc - ε with hb2
  have h1 := tendsto_remPressure_of_lt (β := b1) (by rw [hb1]; linarith)
    (by rw [hb1, ← hbc]; linarith)
  have h2 := tendsto_remPressure_of_lt (β := b2) (by rw [hb2]; linarith)
    (by rw [hb2, ← hbc]; linarith)
  have hb12 : b1 < b2 := by rw [hb1, hb2]; linarith
  have hb2β : b2 < β := by rw [hb2]; linarith
  have hlim : Tendsto (fun N => remPressure N b2
      + (β - b2) * ((remPressure N b2 - remPressure N b1) / (b2 - b1))) atTop (𝓝 (h ε)) := by
    have := h2.add (((h2.sub h1).div_const (b2 - b1)).const_mul (β - b2))
    have e : (log 2 + b2 ^ 2 / 4 - (log 2 + b1 ^ 2 / 4)) / (b2 - b1) = (2 * bc - 3 * ε) / 4 := by
      rw [div_eq_iff (sub_pos.2 hb12).ne', hb1, hb2]
      ring
    rwa [e] at this
  filter_upwards [hlim.eventually_const_lt hy'] with N hN
  refine hN.trans_le ?_
  have hs := (convexOn_remPressure N).slope_mono_adjacent (Set.mem_univ b1) (Set.mem_univ β)
    hb12 hb2β
  rw [le_div_iff₀ (sub_pos.2 hb2β)] at hs
  linarith

/-- **The free energy of the random energy model**: `p_N(β) → remLimit β` for `β ≥ 0`. -/
theorem tendsto_remPressure {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun N => remPressure N β) atTop (𝓝 (remLimit β)) := by
  unfold remLimit
  split_ifs with h
  · rcases h.eq_or_lt with rfl | hlt
    · have e : log 2 + remCriticalBeta ^ 2 / 4 = remCriticalBeta * √(log 2) := by
        rw [remCriticalBeta_sq, remCriticalBeta_mul_sqrt]
        ring
      rw [e]
      exact tendsto_remPressure_of_ge le_rfl
    · exact tendsto_remPressure_of_lt hβ hlt
  · exact tendsto_remPressure_of_ge (not_le.1 h).le

end PhysicsMath.StatisticalMechanics.SpinGlasses

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.EntropyProduction

/-!
# The speed limit of Shiraishi, Funo and Saito

A distribution can change only so fast for a given entropy production and activity: with
`L = ∑ i, |p τ i - p 0 i|`, the total entropy production `Σ = ∫ σ` and the total activity
`B = ∫ ∑_{i<j} a i j` (that is, `τ` times the mean activity `A`),

`L² ≤ 2 Σ B`.

So a finite change in a short time needs much entropy production or many jumps.

## Physical assumptions
Those of `Postulates`: Markovian dynamics and reversibility of the jumps. Local detailed balance is
not needed.

## Main definitions
- `totalActivityRate`: `∑_{i<j} a i j`
- `meanActivity`: `A`

## Main results
- `sum_abs_masterRHS_le`: `∑ |p' i| ≤ l σ + a / (2 l)` for every `l > 0`
- `sq_sum_abs_sub_le`: **`L² ≤ 2 Σ A τ`**
- `intervalIntegrable_entropyProductionRate`: `σ` is integrable if no jump is switched on or off

## References
- N. Shiraishi, K. Funo, K. Saito, *Speed limit for classical stochastic processes*,
  Phys. Rev. Lett. **121**, 070601 (2018)
-/

@[expose] public section

open Real Set MeasureTheory intervalIntegral

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The total activity `∑_{i<j} a i j`: the mean number of jumps per unit time. -/
noncomputable def totalActivityRate (r : ι → ι → ℝ) (p : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, activity r p i j) / 2

/-- The mean activity `A = (1/τ) ∫ ∑_{i<j} a i j` between `0` and `τ`. -/
noncomputable def meanActivity (r : ℝ → ι → ι → ℝ) (p : ℝ → ι → ℝ) (τ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..τ, totalActivityRate (r t) (p t)) / τ

/-- **The rate of change of the distribution** is bounded by entropy production and activity:
`∑ i, |p' i| ≤ l σ + a / (2 l)` for every `l > 0`; the best `l` gives `√(2 σ a)`. -/
theorem sum_abs_masterRHS_le {r : ι → ι → ℝ} {p : ι → ℝ} (hr : IsRateMatrix r)
    (hrev : IsReversible r) (hp : ∀ i, 0 < p i) {l : ℝ} (hl : 0 < l) :
    ∑ i, |masterRHS r p i|
      ≤ l * entropyProductionRate r p + totalActivityRate r p / (2 * l) := by
  have hnn := flux_nonneg hr fun i => (hp i).le
  have hpair : ∀ i j, |current r p j i|
      ≤ l * (current r p i j ^ 2 / activity r p i j) + activity r p i j / (4 * l) := by
    intro i j
    have ha : 0 ≤ activity r p i j := add_nonneg (hnn i j) (hnn j i)
    rw [current_swap r p i j, abs_neg]
    rcases ha.eq_or_lt with h | h
    · have h1 : flux r p i j = 0 := by
        unfold activity at h
        linarith [hnn i j, hnn j i]
      have h2 : flux r p j i = 0 := by
        unfold activity at h
        linarith [hnn i j, hnn j i]
      simp [current, activity, h1, h2]
    · have key : l * (current r p i j ^ 2 / activity r p i j) + activity r p i j / (4 * l)
          - |current r p i j|
          = (2 * l * |current r p i j| - activity r p i j) ^ 2
            / (4 * l * activity r p i j) := by
        have h1 := h.ne'
        have h2 := hl.ne'
        rw [← sq_abs (current r p i j)]
        field_simp
        ring
      have : 0 ≤ (2 * l * |current r p i j| - activity r p i j) ^ 2
          / (4 * l * activity r p i j) := div_nonneg (sq_nonneg _) (by positivity)
      linarith
  have h1 : ∑ i, |masterRHS r p i| ≤ ∑ i, ∑ j,
      (l * (current r p i j ^ 2 / activity r p i j) + activity r p i j / (4 * l)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [masterRHS_eq_sum_current]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hpair i j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at h1
  refine h1.trans (add_le_add ?_ (le_of_eq ?_))
  · exact mul_le_mul_of_nonneg_left (sum_current_sq_div_activity_le hr hrev hp) hl.le
  · rw [totalActivityRate]
    have h2 := hl.ne'
    field_simp
    ring

private theorem sq_le_of_forall_le {L S B : ℝ} (hL : 0 ≤ L) (hS : 0 ≤ S) (hB : 0 ≤ B)
    (h : ∀ l > 0, L ≤ l * S + B / (2 * l)) : L ^ 2 ≤ 2 * S * B := by
  rcases hL.eq_or_lt with rfl | hL
  · rw [zero_pow two_ne_zero]
    positivity
  rcases hS.eq_or_lt with rfl | hS
  · have h1 := h ((B + 1) / L) (div_pos (by linarith) hL)
    have e : B / (2 * ((B + 1) / L)) = L * (B / (2 * (B + 1))) := by
      have h2 : B + 1 ≠ 0 := by linarith
      have h3 := hL.ne'
      field_simp
    have h4 : B / (2 * (B + 1)) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have h5 := mul_lt_mul_of_pos_left h4 hL
    rw [mul_zero, zero_add, e] at h1
    linarith
  · have h1 := h (L / (2 * S)) (div_pos hL (by linarith))
    have e1 : L / (2 * S) * S = L / 2 := by
      have := hS.ne'
      field_simp
    have e2 : B / (2 * (L / (2 * S))) = S * B / L := by
      have := hS.ne'
      have := hL.ne'
      field_simp
    rw [e1, e2] at h1
    have h2 : L / 2 ≤ S * B / L := by linarith
    rw [le_div_iff₀ hL] at h2
    linarith

variable {r : ℝ → ι → ι → ℝ} {p : ℝ → ι → ℝ} {τ : ℝ}

/-- **The speed limit** `L² ≤ 2 Σ A τ`, if every microstate has a positive probability at the start.
The entropy production is assumed to be integrable; see
`intervalIntegrable_entropyProductionRate`. -/
theorem sq_sum_abs_sub_le (hτ : 0 ≤ τ)
    (hrc : ∀ i j, ContinuousOn (fun t => r t i j) (Icc 0 τ))
    (hrate : ∀ t ∈ Icc 0 τ, IsRateMatrix (r t)) (hrev : ∀ t ∈ Icc 0 τ, IsReversible (r t))
    (h : SolvesMasterEquation r p (Icc 0 τ)) (hp0 : ∀ i, 0 < p 0 i)
    (hσ : IntervalIntegrable (fun t => entropyProductionRate (r t) (p t)) volume 0 τ) :
    (∑ i, |p τ i - p 0 i|) ^ 2
      ≤ 2 * (∫ t in (0 : ℝ)..τ, entropyProductionRate (r t) (p t))
        * (meanActivity r p τ * τ) := by
  rcases hτ.eq_or_lt with rfl | hτ
  · simp
  have hp := pos_of_solves hrc hrate h hp0
  have hpc : ∀ i, ContinuousOn (fun t => p t i) (Icc 0 τ) := fun i t ht =>
    (h t ht i).continuousWithinAt
  have hflux : ∀ i j, ContinuousOn (fun t => flux (r t) (p t) i j) (Icc 0 τ) := fun i j => by
    unfold flux
    split_ifs
    exacts [continuousOn_const, (hpc i).mul (hrc i j)]
  have hrhs : ∀ i, ContinuousOn (fun t => masterRHS (r t) (p t) i) (Icc 0 τ) := fun i =>
    continuousOn_finsetSum _ fun j _ => (hflux j i).sub (hflux i j)
  have hact : ContinuousOn (fun t => totalActivityRate (r t) (p t)) (Icc 0 τ) :=
    (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hflux i j).add (hflux j i)).div_const 2
  have hu : uIcc 0 τ = Icc 0 τ := uIcc_of_le hτ.le
  have hint : ∀ i, IntervalIntegrable (fun t => masterRHS (r t) (p t) i) volume 0 τ := fun i =>
    ContinuousOn.intervalIntegrable (by rw [hu]; exact hrhs i)
  have haint : IntervalIntegrable (fun t => totalActivityRate (r t) (p t)) volume 0 τ :=
    ContinuousOn.intervalIntegrable (by rw [hu]; exact hact)
  have hnn : ∀ t ∈ Icc 0 τ, 0 ≤ totalActivityRate (r t) (p t) := fun t ht => by
    have hf := flux_nonneg (hrate t ht) fun i => (hp t ht i).le
    exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      add_nonneg (hf i j) (hf j i)) zero_le_two
  have hsum : IntervalIntegrable (fun t => ∑ i, |masterRHS (r t) (p t) i|) volume 0 τ :=
    ContinuousOn.intervalIntegrable (by
      rw [hu]
      exact continuousOn_finsetSum _ fun i _ => (hrhs i).abs)
  have hL : ∑ i, |p τ i - p 0 i| ≤ ∫ t in (0 : ℝ)..τ, ∑ i, |masterRHS (r t) (p t) i| := by
    rw [intervalIntegral.integral_finsetSum fun i _ => (hint i).abs]
    refine Finset.sum_le_sum fun i _ => ?_
    have hftc : ∫ t in (0 : ℝ)..τ, masterRHS (r t) (p t) i = p τ i - p 0 i := by
      refine integral_eq_sub_of_hasDerivAt_of_le hτ.le (hpc i) (fun t ht => ?_) (hint i)
      exact (h t (Ioo_subset_Icc_self ht) i).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    rw [← hftc]
    exact abs_integral_le_integral_abs hτ.le
  have hA : meanActivity r p τ * τ = ∫ t in (0 : ℝ)..τ, totalActivityRate (r t) (p t) :=
    div_mul_cancel₀ _ hτ.ne'
  rw [hA]
  refine sq_le_of_forall_le (Finset.sum_nonneg fun i _ => abs_nonneg _)
    (integral_nonneg hτ.le fun t ht =>
      entropyProductionRate_nonneg (hrate t ht) (hrev t ht) (hp t ht))
    (integral_nonneg hτ.le hnn) fun l hl => ?_
  refine hL.trans ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_add (hσ.const_mul l) (haint.div_const _)]
  exact integral_mono_on hτ.le hsum ((hσ.const_mul l).add (haint.div_const _)) fun t ht =>
    sum_abs_masterRHS_le (hrate t ht) (hrev t ht) (hp t ht) hl

/-- The entropy production rate is integrable if every jump is possible either at all times or
never. -/
theorem intervalIntegrable_entropyProductionRate (hτ : 0 ≤ τ)
    (hrc : ∀ i j, ContinuousOn (fun t => r t i j) (Icc 0 τ))
    (hon : ∀ i j, i ≠ j → (∀ t ∈ Icc 0 τ, r t i j = 0 ∧ r t j i = 0) ∨
      ∀ t ∈ Icc 0 τ, 0 < r t i j ∧ 0 < r t j i)
    (hpc : ∀ i, ContinuousOn (fun t => p t i) (Icc 0 τ)) (hp : ∀ t ∈ Icc 0 τ, ∀ i, 0 < p t i) :
    IntervalIntegrable (fun t => entropyProductionRate (r t) (p t)) volume 0 τ := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hτ]
  refine (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_).div_const 2
  by_cases hij : i = j
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun t _ => ?_
    simp [current, hij]
  have e : ∀ t, flux (r t) (p t) i j = p t i * r t i j := fun t => ite_eq_right hij
  have e' : ∀ t, flux (r t) (p t) j i = p t j * r t j i := fun t => ite_eq_right (Ne.symm hij)
  simp only [current, e, e']
  rcases hon i j hij with h | h
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun t ht => ?_
    simp [(h t ht).1, (h t ht).2]
  have h1 : ContinuousOn (fun t => p t i * r t i j) (Icc 0 τ) := (hpc i).mul (hrc i j)
  have h2 : ContinuousOn (fun t => p t j * r t j i) (Icc 0 τ) := (hpc j).mul (hrc j i)
  refine (h1.sub h2).mul (ContinuousOn.log (h1.div h2 fun t ht => ?_) fun t ht => ?_)
  · exact (mul_pos (hp t ht j) (h t ht).2).ne'
  · exact (div_pos (mul_pos (hp t ht i) (h t ht).1) (mul_pos (hp t ht j) (h t ht).2)).ne'

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics

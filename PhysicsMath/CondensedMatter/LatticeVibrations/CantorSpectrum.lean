module

public import PhysicsMath.Mathematics.TwoLevelHeat
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.Instances.CantorSet

/-!
# The heat capacity of a fractal spectrum

A system whose energies are uniformly distributed on the middle-third Cantor set, as the limit of
the `2ⁿ` levels `∑_{i<n} bᵢ · 2/3^{i+1}`, `bᵢ ∈ {0, 1}`, all equally weighted (`k_B = 1`, the unit
of energy is the length of the interval that contains the set). Its partition function, normalized
to one at infinite temperature, is `Z(β) = ∏ᵢ (1 + e^{-β εᵢ})/2`, `εᵢ = 2/3^{i+1}`, and satisfies

`Z(β) = ½ (1 + e^{-2β/3}) Z(β/3)`.

So the heat capacity is a sum of heat capacities of two-level systems with gaps `εᵢ`. As `T → 0` it
does not tend to a limit: it approaches a function that is periodic in `log T` with period `log 3`,
is **not constant**, and has the mean `log 2/log 3`, the dimension of the set.

The spectrum is an input, a model of a fractal spectrum; no particular physical system, such as a
quasiperiodic chain, is claimed to have it.

## Physical assumptions
The canonical distribution (maximum entropy) over the `2ⁿ` levels, with equal weights, and the limit
`n → ∞`.

## Main results
- `levels_mem_cantorSet`, `tendsto_partitionFunction`
- `limitPartitionFunction_eq`: the functional equation
- `hasDerivAt_logPartitionFunction`, `hasDerivAt_cantorEnergy`: energy and heat capacity
- `tendsto_cantorHeatCapacity_sub`: the approach to the periodic function
- `integral_twoLevelPeriodic`, `not_const_twoLevelPeriodic` (`Mathematics/TwoLevelHeat.lean`)

## References
- C. Tsallis, L. R. da Silva, R. S. Mendes, R. O. Vallejos, A. M. Mariz, *Specific heat anomalies
  associated with Cantor-set energy spectra*, Phys. Rev. E 56 (1997) R4922
-/

@[expose] public section

open Real Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.LatticeVibrations

/-- The gap `εᵢ = 2/3^{i+1}` of the `i`-th step of the construction. -/
noncomputable def cantorGap (i : ℕ) : ℝ := 2 / 3 ^ (i + 1)

theorem cantorGap_pos (i : ℕ) : 0 < cantorGap i := by
  unfold cantorGap
  positivity

theorem summable_cantorGap : Summable cantorGap := by
  have h := (summable_geometric_of_lt_one (r := (1 : ℝ) / 3) (by norm_num) (by norm_num)).mul_left
    (2 / 3)
  refine h.congr fun i => ?_
  rw [cantorGap, div_pow, one_pow, pow_succ]
  field_simp

/-- The energy of the level `b` of the `n`-th approximation. -/
noncomputable def cantorLevel {n : ℕ} (b : Fin n → Bool) : ℝ :=
  ∑ i, if b i then cantorGap i else 0

/-- The levels are points of the Cantor set. -/
theorem levels_mem_cantorSet {n : ℕ} (b : Fin n → Bool) : cantorLevel b ∈ cantorSet := by
  induction n with
  | zero => simpa [cantorLevel] using zero_mem_cantorSet
  | succ n ih =>
    have e : cantorLevel b
        = ((if b 0 then 2 else 0) + cantorLevel (fun i => b i.succ)) / 3 := by
      rw [cantorLevel, Fin.sum_univ_succ, cantorLevel, add_div, Finset.sum_div]
      congr 1
      · simp [cantorGap, ite_div]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [ite_div, zero_div, cantorGap, cantorGap, Fin.val_succ, pow_succ _ (i.val + 1), div_div]
    rw [cantorSet_eq_union_halves, e]
    cases h : b 0
    · left
      exact ⟨_, ih fun i => b i.succ, by simp⟩
    · right
      exact ⟨_, ih fun i => b i.succ, by simp⟩

/-- The partition function of the `2ⁿ` levels with weights `2⁻ⁿ`. -/
noncomputable def cantorPartition (n : ℕ) (β : ℝ) : ℝ :=
  (∑ b : Fin n → Bool, rexp (-(β * cantorLevel b))) / 2 ^ n

theorem cantorPartition_eq_prod (n : ℕ) (β : ℝ) :
    cantorPartition n β = ∏ i ∈ Finset.range n, (1 + rexp (-(β * cantorGap i))) / 2 := by
  have h : ∑ b : Fin n → Bool, rexp (-(β * cantorLevel b))
      = ∏ i : Fin n, (1 + rexp (-(β * cantorGap i))) := by
    have e : ∀ i : Fin n, 1 + rexp (-(β * cantorGap i))
        = ∑ s : Bool, rexp (-(β * if s then cantorGap i else 0)) := fun i => by
      simp [add_comm]
    simp only [e]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Real.exp_sum, cantorLevel, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [cantorPartition, h, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
    Fin.prod_univ_eq_prod_range fun i => 1 + rexp (-(β * cantorGap i))]

/-- `log Z` of the limit. -/
noncomputable def cantorLogPartition (β : ℝ) : ℝ :=
  ∑' i, Real.log ((1 + rexp (-(β * cantorGap i))) / 2)

/-- The partition function of the limit. -/
noncomputable def limitPartitionFunction (β : ℝ) : ℝ := rexp (cantorLogPartition β)

private theorem hasDerivAt_logTerm (i : ℕ) (β : ℝ) :
    HasDerivAt (fun β => Real.log ((1 + rexp (-(β * cantorGap i))) / 2))
      (-(cantorGap i / (rexp (β * cantorGap i) + 1))) β := by
  have h := ((((((hasDerivAt_id' β).mul_const (cantorGap i)).neg).exp).const_add 1).div_const
    2).log (by positivity)
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply]
  rw [Real.exp_neg]
  have := (exp_pos (β * cantorGap i)).ne'
  have : 1 + rexp (β * cantorGap i) ≠ 0 := by positivity
  field_simp

private theorem norm_logTerm_deriv_le (i : ℕ) (β : ℝ) :
    ‖-(cantorGap i / (rexp (β * cantorGap i) + 1))‖ ≤ cantorGap i := by
  have h := cantorGap_pos i
  rw [norm_neg, Real.norm_of_nonneg (div_nonneg h.le (by positivity))]
  exact div_le_self h.le (le_add_of_nonneg_left (exp_pos _).le)

theorem summable_logPartition (β : ℝ) :
    Summable fun i => Real.log ((1 + rexp (-(β * cantorGap i))) / 2) := by
  refine summable_of_summable_hasDerivAt summable_cantorGap
    (fun i x => hasDerivAt_logTerm i x) (fun i x => norm_logTerm_deriv_le i x) (y₀ := 0) ?_ β
  have h : ∀ i, Real.log ((1 + rexp (-(0 * cantorGap i))) / 2) = 0 := fun i => by
    rw [zero_mul, neg_zero, Real.exp_zero, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.log_one]
  simp only [h]
  exact summable_zero

/-- **The partition functions of the finite spectra converge** to that of the limit. -/
theorem tendsto_partitionFunction (β : ℝ) :
    Tendsto (fun n => cantorPartition n β) atTop (𝓝 (limitPartitionFunction β)) := by
  have h := (Real.continuous_exp.tendsto _).comp (summable_logPartition β).hasSum.tendsto_sum_nat
  refine h.congr fun n => ?_
  rw [Function.comp_apply, Real.exp_sum, cantorPartition_eq_prod]
  exact Finset.prod_congr rfl fun i _ => Real.exp_log (by positivity)

/-- **The functional equation** `Z(β) = ½ (1 + e^{-2β/3}) Z(β/3)`. -/
theorem limitPartitionFunction_eq (β : ℝ) :
    limitPartitionFunction β
      = (1 + rexp (-(2 * β / 3))) / 2 * limitPartitionFunction (β / 3) := by
  have h0 : β * cantorGap 0 = 2 * β / 3 := by
    rw [cantorGap]
    ring
  have hs : ∀ i, β * cantorGap (i + 1) = β / 3 * cantorGap i := fun i => by
    rw [cantorGap, cantorGap, pow_succ _ (i + 1)]
    ring
  rw [limitPartitionFunction, limitPartitionFunction, cantorLogPartition,
    (summable_logPartition β).tsum_eq_zero_add]
  simp only [h0, hs]
  rw [Real.exp_add, Real.exp_log (by positivity)]
  rfl

/-- The mean energy `∑ εᵢ/(e^{β εᵢ} + 1)`. -/
noncomputable def cantorEnergy (β : ℝ) : ℝ := ∑' i, cantorGap i / (rexp (β * cantorGap i) + 1)

/-- `U = -∂ log Z/∂β`. -/
theorem hasDerivAt_logPartitionFunction (β : ℝ) :
    HasDerivAt cantorLogPartition (-cantorEnergy β) β := by
  rw [cantorEnergy, ← tsum_neg]
  exact hasDerivAt_tsum summable_cantorGap (fun i x => hasDerivAt_logTerm i x)
    (fun i x => norm_logTerm_deriv_le i x) (summable_logPartition β) β

/-- The heat capacity: a sum of heat capacities of two-level systems. -/
noncomputable def cantorHeatCapacity (T : ℝ) : ℝ := ∑' i, twoLevelHeat (cantorGap i / T)

/-- `C = ∂U/∂T`. -/
theorem hasDerivAt_cantorEnergy {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun T => cantorEnergy T⁻¹) (cantorHeatCapacity T) T := by
  have hd : ∀ (i : ℕ), ∀ S ∈ Set.Ioi (T / 2),
      HasDerivAt (fun S => cantorGap i / (rexp (S⁻¹ * cantorGap i) + 1))
        (twoLevelHeat (cantorGap i / S)) S := by
    intro i S hS
    have hS0 : S ≠ 0 := ((half_pos hT).trans hS).ne'
    have h := (hasDerivAt_const S (cantorGap i)).fun_div
      ((((hasDerivAt_inv hS0).mul_const (cantorGap i)).exp).add_const 1) (by positivity)
    refine h.congr_deriv ?_
    rw [twoLevelHeat, inv_mul_eq_div]
    ring
  have hbound : ∀ (i : ℕ), ∀ S ∈ Set.Ioi (T / 2),
      ‖twoLevelHeat (cantorGap i / S)‖ ≤ (cantorGap i / (T / 2)) ^ 2 / 4 := by
    intro i S hS
    rw [Real.norm_of_nonneg (twoLevelHeat_nonneg _)]
    refine (twoLevelHeat_le_sq _).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    have h0 : 0 < S := (half_pos hT).trans hS
    exact pow_le_pow_left₀ (div_nonneg (cantorGap_pos i).le h0.le)
      (div_le_div_of_nonneg_left (cantorGap_pos i).le (half_pos hT) (le_of_lt hS)) 2
  have hsum : Summable fun i => (cantorGap i / (T / 2)) ^ 2 / 4 := by
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
      (summable_cantorGap.mul_left (1 / (T / 2) ^ 2))
    have h1 : cantorGap i ≤ 1 := by
      rw [cantorGap, div_le_one (by positivity), pow_succ]
      have : (1 : ℝ) ≤ 3 ^ i := one_le_pow₀ (by norm_num)
      linarith
    have h2 : cantorGap i ^ 2 ≤ cantorGap i := by
      rw [sq]
      exact mul_le_of_le_one_left (cantorGap_pos i).le h1
    have h3 : cantorGap i ^ 2 / (T / 2) ^ 2 / 4 ≤ cantorGap i ^ 2 / (T / 2) ^ 2 :=
      div_le_self (by positivity) (by norm_num)
    rw [div_pow, one_div_mul_eq_div]
    exact h3.trans (div_le_div_of_nonneg_right h2 (sq_nonneg _))
  have hmem : T ∈ Set.Ioi (T / 2) := Set.mem_Ioi.2 (half_lt_self hT)
  have h0 : Summable fun i => cantorGap i / (rexp (T⁻¹ * cantorGap i) + 1) :=
    Summable.of_nonneg_of_le (fun i => div_nonneg (cantorGap_pos i).le (by positivity))
      (fun i => div_le_self (cantorGap_pos i).le (le_add_of_nonneg_left (exp_pos _).le))
      summable_cantorGap
  exact hasDerivAt_tsum_of_isPreconnected hsum isOpen_Ioi isPreconnected_Ioi hd hbound hmem h0 hmem

/-- `P(1/T)` is the heat capacity plus the sum of the terms with gaps larger than `εᵢ`. -/
theorem twoLevelPeriodic_eq_add {T : ℝ} (hT : 0 < T) :
    twoLevelPeriodic T⁻¹
      = cantorHeatCapacity T + ∑' n : ℕ, twoLevelHeat (2 * T⁻¹ * 3 ^ n) := by
  have hβ : 0 < T⁻¹ := inv_pos.2 hT
  have h := tsum_of_nat_of_neg_add_one (f := fun n : ℤ => twoLevelHeat (2 * T⁻¹ * 3 ^ n))
    (by simpa only [zpow_natCast] using summable_twoLevelHeat_up hβ)
    (summable_twoLevelHeat_down _)
  rw [twoLevelPeriodic, h, add_comm, cantorHeatCapacity]
  simp only [zpow_natCast]
  congr 1
  refine tsum_congr fun i => congrArg _ ?_
  rw [zpow_neg, ← Nat.cast_succ, zpow_natCast, cantorGap, Nat.succ_eq_add_one]
  field_simp

/-- **Log-periodic oscillations**: as `T → 0` the heat capacity approaches `P(1/T)`, which is
periodic in `log T` with period `log 3` (`twoLevelPeriodic_three_mul`), is not constant
(`not_const_twoLevelPeriodic`), and has the mean `log 2/log 3` (`integral_twoLevelPeriodic`). -/
theorem tendsto_cantorHeatCapacity_sub :
    Tendsto (fun T => cantorHeatCapacity T - twoLevelPeriodic T⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun T : ℝ => ∑' n : ℕ, twoLevelHeat (2 * T⁻¹ * 3 ^ n)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (g := fun T : ℝ => (∑' n : ℕ, 3 * ((1 : ℝ) / 3) ^ n) * T)
      (Eventually.of_forall fun T => tsum_nonneg fun n => twoLevelHeat_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
      rw [← tsum_mul_right]
      have hs := (summable_geometric_of_lt_one (r := (1 : ℝ) / 3) (by norm_num)
        (by norm_num)).mul_left 3
      refine (summable_twoLevelHeat_up (inv_pos.2 hT)).tsum_le_tsum (fun n => ?_)
        (hs.mul_right T)
      refine (twoLevelHeat_le_inv (by positivity)).trans_eq ?_
      rw [div_pow, one_pow]
      have := hT.ne'
      field_simp
      ring
    · have := (tendsto_id.const_mul (∑' n : ℕ, 3 * ((1 : ℝ) / 3) ^ n)
        : Tendsto _ (𝓝 (0 : ℝ)) _)
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
  have hn := h.neg
  rw [neg_zero] at hn
  refine hn.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  rw [twoLevelPeriodic_eq_add hT]
  ring

/-- The heat capacity has no limit as `T → 0`. -/
theorem not_tendsto_cantorHeatCapacity (l : ℝ) :
    ¬Tendsto cantorHeatCapacity (𝓝[>] 0) (𝓝 l) := by
  intro h
  have hP : Tendsto (fun T : ℝ => twoLevelPeriodic T⁻¹) (𝓝[>] 0) (𝓝 l) := by
    have := h.sub tendsto_cantorHeatCapacity_sub
    rw [sub_zero] at this
    exact this.congr fun T => sub_sub_cancel _ _
  have hP' : Tendsto twoLevelPeriodic atTop (𝓝 l) := by
    have := hP.comp (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
    simpa only [Function.comp_def, inv_inv] using this
  refine not_const_twoLevelPeriodic ⟨l, fun β hβ => ?_⟩
  have hper : ∀ n : ℕ, twoLevelPeriodic (3 ^ n * β) = twoLevelPeriodic β := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_mul]
    | succ n ih => rw [pow_succ', mul_assoc, twoLevelPeriodic_three_mul, ih]
  have h3 : Tendsto (fun n : ℕ => (3 : ℝ) ^ n * β) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hβ
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (hper n).symm) (hP'.comp h3)

end PhysicsMath.CondensedMatter.LatticeVibrations

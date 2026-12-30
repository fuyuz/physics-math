module

public import Mathlib.Analysis.SpecificLimits.Basic
public import PhysicsMath.Mathematics.CentralBinomialLimit
public import PhysicsMath.Mathematics.CoinAveraging
public import PhysicsMath.Mathematics.LazyWalkSurvival
public import PhysicsMath.StatisticalMechanics.Sandpiles.Avalanches
public import PhysicsMath.StatisticalMechanics.Sandpiles.Directed

/-!
# A power law with an exact exponent in the directed sandpile

In the stationary state the number of sites that topple in the successive rows is a lazy random
walk that stops at `0`. So the mean avalanche has `L / 2` topplings, and the probability that it
reaches the row `t` is `C(2 t + 2, t + 1) / 4 ^ (t + 1) ≈ 1 / √(π t)`: a power law `t ^ (-1/2)`
without a parameter that has to be tuned, and without a cutoff other than the size of the system.
Here "no characteristic size" means this power law for the number of rows an avalanche covers.

## Physical assumptions
The rule of toppling of `Toppling.lean`, the random addition of grains of `Stationary.lean` and the
assumption that an avalanche is over before the next grain is added. These are inputs that describe
a model; that real systems behave like it is not claimed.

## Main definitions
- `avalancheRow η t`: how many sites of the row `t` topple when a grain is added at the top
- `reachProbability L t`: the probability that this avalanche reaches the row `t`

## Main results
- `sum_uniformRecurrent_avalancheRow`: every row has `1 / 2` topplings on average
- `sum_uniformRecurrent_size`: the mean size of an avalanche is `L / 2`
- `reachProbability_eq`: **the probability to reach the row `t`** is
  `C(2 t + 2, t + 1) / 4 ^ (t + 1)`
- `tendsto_sqrt_mul_reachProbability`: `√(π t)` times this probability tends to `1`

## Not covered
The distribution of the number of topplings (size exponent `4 / 3`); only the number of rows is
treated.

## References
- D. Dhar, R. Ramaswamy, *Exactly solved model of self-organized critical phenomena*, Phys. Rev.
  Lett. **63**, 1659 (1989)
- D. Dhar, *Theoretical studies of self-organized criticality*, Physica A **369**, 29 (2006)
-/

@[expose] public section

open Finset Matrix Filter Real
open scoped Topology
open PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.Sandpiles

variable {L : ℕ}

/-! ### The walk of the number of toppling sites -/

theorem height_update_of_ne (b : TriangleSite L → Bool) {z : TriangleSite L} (c : Bool) {t : ℕ}
    (h : (z.1 : ℕ) ≠ t) (k : ℕ) : height (Function.update b z c) t k = height b t k := by
  unfold height
  split_ifs with h'
  · rw [Function.update_of_ne]
    exact fun e => h (congrArg (fun w : TriangleSite L => (w.1 : ℕ)) e).symm
  · rfl

/-- The rows up to `t` do not depend on the coins further down. -/
theorem fires_update_of_lt (b : TriangleSite L → Bool) {z : TriangleSite L} (c : Bool) {t : ℕ}
    (h : t < (z.1 : ℕ)) (k : ℕ) : fires (Function.update b z c) t k = fires b t k := by
  induction t generalizing k with
  | zero => rw [fires, fires, height_update_of_ne b c h.ne']
  | succ t ih =>
    rw [fires, fires, height_update_of_ne b c h.ne', ih (by omega), ih (by omega)]

/-- The first site of the row `t` that topples, and `0` if there is none. -/
noncomputable def rowStart (b : TriangleSite L → Bool) (t : ℕ) : ℕ :=
  sInf {k | fires b t k ≠ 0}

theorem fires_eq_ite_rowStart (b : TriangleSite L → Bool) (t k : ℕ) :
    fires b t k = if rowStart b t ≤ k ∧ k < rowStart b t + rowCount b t then 1 else 0 := by
  obtain ⟨lo, h⟩ := exists_fires_eq_ite b t
  rcases Nat.eq_zero_or_pos (rowCount b t) with h0 | hn
  · rw [h, h0, ite_eq_right (by omega), ite_eq_right (by omega)]
  have e : {k | fires b t k ≠ 0} = Set.Ico lo (lo + rowCount b t) := by
    ext j
    rw [Set.mem_ofPred_eq, h, Set.mem_Ico]
    split_ifs with hj <;> simp [hj]
  have hlo : rowStart b t = lo := by
    rw [rowStart, e]
    exact (isLeast_Ico (by omega)).csInf_eq
  rw [hlo, h]

theorem rowStart_add_rowCount_le (b : TriangleSite L → Bool) (t : ℕ) :
    rowStart b t + rowCount b t ≤ t + 1 := by
  rcases Nat.eq_zero_or_pos (rowCount b t) with h0 | hn
  · have h : {k | fires b t k ≠ 0} = ∅ := Set.eq_empty_of_forall_notMem fun k hk => hk (by
      rw [fires_eq_ite_rowStart, h0, ite_eq_right (by omega)])
    rw [rowStart, h, h0, Nat.sInf_empty]
    omega
  by_contra hc
  have h := fires_eq_ite_rowStart b t (rowStart b t + rowCount b t - 1)
  rw [ite_eq_left (by omega), fires_eq_zero_of_lt b (by omega)] at h
  exact zero_ne_one h

/-- **The number of toppling sites is a lazy random walk**: the mean of any function of the number
in the row `t + 1` is the mean of one step of the walk from the number in the row `t`. -/
theorem sum_rowCount_succ {t : ℕ} (ht : t + 1 < L) (g : ℕ → ℝ) :
    ∑ b : TriangleSite L → Bool, g (rowCount b (t + 1))
      = ∑ b : TriangleSite L → Bool, lazyStep g (rowCount b t) := by
  set site : ℕ → TriangleSite L := fun k =>
    ⟨⟨t + 1, ht⟩, ⟨min k (t + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩⟩ with hsite
  set x : (TriangleSite L → Bool) → TriangleSite L := fun b => site (rowStart b t) with hx
  set y : (TriangleSite L → Bool) → TriangleSite L :=
    fun b => site (rowStart b t + rowCount b t) with hy
  -- the two coins are chosen by the rows above
  have hrow : ∀ (b : TriangleSite L → Bool) k c,
      (fun j => fires (Function.update b (site k) c) t j) = fun j => fires b t j := fun b k c =>
    funext fun j => fires_update_of_lt b c (Nat.lt_succ_self t) j
  have hcount : ∀ (b : TriangleSite L → Bool) k c,
      rowCount (Function.update b (site k) c) t = rowCount b t := fun b k c =>
    sum_congr rfl fun j _ => congrFun (hrow b k c) j
  have hstart : ∀ (b : TriangleSite L → Bool) k c,
      rowStart (Function.update b (site k) c) t = rowStart b t := fun b k c => by
    unfold rowStart
    simp only [fun j => congrFun (hrow b k c) j]
  have hxx : ∀ (b : TriangleSite L → Bool) k c, x (Function.update b (site k) c) = x b :=
    fun b k c => by simp only [hx, hstart]
  have hyy : ∀ (b : TriangleSite L → Bool) k c, y (Function.update b (site k) c) = y b :=
    fun b k c => by simp only [hy, hstart, hcount]
  -- the mean over the two coins is one step of the walk
  have hmean : ∀ b : TriangleSite L → Bool,
      ∑ c, ∑ d, g (rowCount (Function.update (Function.update b (x b) c) (y b) d) (t + 1))
        = 4 * lazyStep g (rowCount b t) := fun b => by
    set B : Bool → Bool → TriangleSite L → Bool :=
      fun c d => Function.update (Function.update b (x b) c) (y b) d with hB
    have hc : ∀ c d, rowCount (B c d) t = rowCount b t := fun c d => by
      simp only [hB, hx, hy, hcount]
    have hs : ∀ c d, rowStart (B c d) t = rowStart b t := fun c d => by
      simp only [hB, hx, hy, hstart]
    have hfires : ∀ c d k, fires (B c d) t k
        = if rowStart b t ≤ k ∧ k < rowStart b t + rowCount (B c d) t then 1 else 0 :=
      fun c d k => by
        rw [fires_eq_ite_rowStart, hs]
    change ∑ c, ∑ d, g (rowCount (B c d) (t + 1)) = _
    rcases Nat.eq_zero_or_pos (rowCount b t) with h0 | hn
    · have hnext : ∀ c d, rowCount (B c d) (t + 1) = 0 := fun c d => by
        refine sum_eq_zero fun k _ => ?_
        have hzero : ∀ j, fires (B c d) t j = 0 := fun j => by
          rw [hfires, hc, h0, ite_eq_right (by omega)]
        have := height_le_one (B c d) (t + 1) k
        rw [fires, hzero, hzero, ite_eq_right (by split_ifs <;> omega)]
      simp only [hnext, sum_const, card_univ, Fintype.card_bool, lazyStep, h0, ite_true,
        nsmul_eq_mul, Nat.cast_ofNat]
      ring
    have hle := rowStart_add_rowCount_le b t
    have hxy : x b ≠ y b := fun e => by
      have := congrArg (fun w : TriangleSite L => (w.2 : ℕ)) e
      change min (rowStart b t) (t + 1) = min (rowStart b t + rowCount b t) (t + 1) at this
      omega
    have hnext : ∀ c d, rowCount (B c d) (t + 1) = rowCount b t - 1 + c.toNat + d.toNat :=
      fun c d => by
        have h := rowCount_succ (b := B c d) (t := t) (lo := rowStart b t)
          (by rwa [hc]) (hfires c d)
        have e1 : height (B c d) (t + 1) (rowStart b t) = c.toNat := by
          have hk : rowStart b t < t + 1 + 1 := by omega
          rw [height, dite_eq_left ⟨ht, hk⟩]
          have e : (⟨⟨t + 1, ht⟩, ⟨rowStart b t, hk⟩⟩ : TriangleSite L) = x b := by
            simp only [hx, hsite, min_eq_left (show rowStart b t ≤ t + 1 by omega)]
          rw [e]
          simp only [hB]
          rw [Function.update_of_ne hxy, Function.update_self]
        have e2 : height (B c d) (t + 1) (rowStart b t + rowCount b t) = d.toNat := by
          have hk : rowStart b t + rowCount b t < t + 1 + 1 := by omega
          rw [height, dite_eq_left ⟨ht, hk⟩]
          have e : (⟨⟨t + 1, ht⟩, ⟨_, hk⟩⟩ : TriangleSite L) = y b := by
            simp only [hy, hsite, min_eq_left hle]
          rw [e]
          simp only [hB, Function.update_self]
        rw [h, hc, e1, e2]
    simp only [hnext, Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, add_zero,
      lazyStep, ite_eq_right hn.ne', Nat.sub_add_cancel hn]
    ring
  have h1 := sum_sum_update_bool y (fun b d => hyy b _ d) fun b => g (rowCount b (t + 1))
  have h2 := sum_sum_update_bool x (fun b c => hxx b _ c)
    fun b => ∑ d, g (rowCount (Function.update b (y b) d) (t + 1))
  have h3 : ∀ (b : TriangleSite L → Bool) c, y (Function.update b (x b) c) = y b :=
    fun b c => hyy b _ c
  simp only [h3] at h2
  rw [h1, sum_congr rfl fun b _ => hmean b, ← mul_sum] at h2
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h2
  linarith

/-- The mean of a function of the number of toppling sites of the row `t`: the walk starts at `0`
or at `1` with equal probabilities. -/
theorem sum_rowCount {t : ℕ} (ht : t < L) (g : ℕ → ℝ) :
    ∑ b : TriangleSite L → Bool, g (rowCount b t)
      = Fintype.card (TriangleSite L → Bool) * ((lazyStep^[t] g 0 + lazyStep^[t] g 1) / 2) := by
  induction t generalizing g with
  | zero =>
    set z : TriangleSite L := topSite ht
    have h := sum_sum_update_bool (fun _ => z) (fun _ _ => rfl) fun b => g (rowCount b 0)
    have e : ∀ (b : TriangleSite L → Bool) c, rowCount (Function.update b z c) 0 = c.toNat :=
      fun b c => by
        rw [rowCount, sum_range_one, fires, ite_eq_left rfl, height,
          dite_eq_left ⟨ht, Nat.zero_lt_one⟩]
        exact congrArg Bool.toNat (Function.update_self z c b)
    simp only [e, Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, sum_const, card_univ,
      nsmul_eq_mul, Nat.cast_ofNat] at h
    simp only [Function.iterate_zero, id_eq]
    linear_combination -h / 2
  | succ t ih =>
    rw [sum_rowCount_succ ht g, ih (by omega) (lazyStep g)]
    simp only [Function.iterate_succ_apply]

/-! ### The avalanches in the stationary state -/

/-- One grain at the top. -/
def topGrain (L : ℕ) : TriangleSite L → ℕ := fun x => if (x.1 : ℕ) = 0 then 1 else 0

theorem topGrain_eq_single (hL : 0 < L) : topGrain L = Pi.single (topSite hL) 1 := by
  funext x
  obtain ⟨⟨t, ht⟩, ⟨k, hk⟩⟩ := x
  rw [topGrain, Pi.single_apply]
  refine ite_congr (propext ⟨fun h => ?_, fun h => ?_⟩) (fun _ => rfl) fun _ => rfl
  · change t = 0 at h
    subst h
    obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
    rfl
  · exact congrArg (fun w : TriangleSite L => (w.1 : ℕ)) h

/-- The number of sites of the row `t` that topple when a grain is added at the top of `η`. -/
noncomputable def avalancheRow (η : StableConfig (directedMatrix L)) (t : ℕ) : ℕ :=
  (univ.filter fun x : TriangleSite L =>
    (x.1 : ℕ) = t ∧ odometer (directedMatrix L) (η + grains (topGrain L)) x ≠ 0).card

/-- The probability, in the stationary state, that the avalanche of a grain added at the top
reaches the row `t`. -/
noncomputable def reachProbability (L t : ℕ) : ℝ :=
  ∑ η, uniformRecurrent (isTopplingMatrix_directed L) η
    * if avalancheRow η t ≠ 0 then 1 else 0

theorem avalancheRow_coinConfig {t : ℕ} (ht : t < L) (b : TriangleSite L → Bool) :
    avalancheRow (coinConfig b) t = rowCount b t := by
  have hL : 0 < L := by omega
  rw [avalancheRow, topGrain_eq_single hL]
  simp only [odometer_directed hL]
  have h : (univ.filter fun x : TriangleSite L => (x.1 : ℕ) = t ∧ (fires b x.1 x.2 : ℤ) ≠ 0).card
      = ((range (t + 1)).filter fun k => fires b t k ≠ 0).card := by
    refine card_bij (fun x _ => (x.2 : ℕ)) (fun x hx => ?_) (fun x hx y hy h => ?_) fun k hk => ?_
    · obtain ⟨-, rfl, h⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_range.2 x.2.isLt, by exact_mod_cast h⟩
    · have h1 := (mem_filter.1 hx).2.1
      have h2 := (mem_filter.1 hy).2.1
      obtain ⟨⟨s, hs⟩, ⟨j, hj⟩⟩ := x
      obtain ⟨⟨s', hs'⟩, ⟨j', hj'⟩⟩ := y
      simp only at h h1 h2
      obtain rfl : s = s' := by omega
      subst h
      rfl
    · rw [mem_filter, mem_range] at hk
      exact ⟨⟨⟨t, ht⟩, ⟨k, hk.1⟩⟩, mem_filter.2 ⟨mem_univ _, rfl, by exact_mod_cast hk.2⟩, rfl⟩
  rw [h, card_filter]
  refine sum_congr rfl fun k _ => ?_
  have := fires_le_one b t k
  split_ifs <;> omega

/-- A mean in the stationary state is an average over the outcomes of the coins. -/
theorem sum_uniformRecurrent_directed (f : StableConfig (directedMatrix L) → ℝ) :
    ∑ η, uniformRecurrent (isTopplingMatrix_directed L) η * f η
      = (∑ b, f (coinConfig b)) / Fintype.card (TriangleSite L → Bool) := by
  simp only [uniformRecurrent_directed, ← mul_sum]
  rw [← (coinConfig_bijective (L := L)).sum_comp f, Fintype.card_fun, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_two, div_eq_inv_mul]

private theorem sum_uniformRecurrent_rowCount {t : ℕ} (ht : t < L) (g : ℕ → ℝ) :
    ∑ η, uniformRecurrent (isTopplingMatrix_directed L) η * g (avalancheRow η t)
      = (lazyStep^[t] g 0 + lazyStep^[t] g 1) / 2 := by
  have h : (Fintype.card (TriangleSite L → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [sum_uniformRecurrent_directed]
  simp only [avalancheRow_coinConfig ht]
  rw [sum_rowCount ht, mul_div_cancel_left₀ _ h]

/-- **Every row has `1 / 2` topplings on average**: the number of toppling sites is a martingale
with this mean. -/
theorem sum_uniformRecurrent_avalancheRow {t : ℕ} (ht : t < L) :
    ∑ η, uniformRecurrent (isTopplingMatrix_directed L) η * (avalancheRow η t : ℝ) = 1 / 2 := by
  rw [sum_uniformRecurrent_rowCount ht fun n => (n : ℝ), iterate_lazyStep_natCast]
  norm_num

/-- **The mean size of an avalanche** that starts at the top is `L / 2`. -/
theorem sum_uniformRecurrent_size (L : ℕ) :
    ∑ η, uniformRecurrent (isTopplingMatrix_directed L) η
        * ∑ x, (odometer (directedMatrix L) (η + grains (topGrain L)) x : ℝ)
      = L / 2 := by
  have hsize : ∀ b : TriangleSite L → Bool,
      ∑ x, (odometer (directedMatrix L) (coinConfig b + grains (topGrain L)) x : ℝ)
        = ∑ t ∈ range L, (rowCount b t : ℝ) := fun b => by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp
    rw [topGrain_eq_single hL]
    simp only [odometer_directed hL, Int.cast_natCast]
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun t => (rowCount b t : ℝ)) L]
    refine sum_congr rfl fun t _ => ?_
    rw [rowCount, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun k => (fires b t k : ℝ))]
  have hrow : ∀ t ∈ range L, (∑ b : TriangleSite L → Bool, (rowCount b t : ℝ))
      / Fintype.card (TriangleSite L → Bool) = 1 / 2 := fun t ht => by
    rw [← sum_uniformRecurrent_avalancheRow (mem_range.1 ht), sum_uniformRecurrent_directed]
    simp only [avalancheRow_coinConfig (mem_range.1 ht)]
  rw [sum_uniformRecurrent_directed]
  simp only [hsize]
  rw [sum_comm, sum_div, sum_congr rfl hrow, sum_const, card_range, nsmul_eq_mul, mul_one_div]

/-- **The probability that the avalanche reaches the row `t`** is
`C(2 t + 2, t + 1) / 4 ^ (t + 1)`, whatever the size of the system. -/
theorem reachProbability_eq {t : ℕ} (ht : t < L) :
    reachProbability L t = ((t + 1).centralBinom : ℝ) / 4 ^ (t + 1) := by
  have e : ∀ n : ℕ, (if n ≠ 0 then (1 : ℝ) else 0) = if n = 0 then 0 else 1 := fun n =>
    ite_not _ _ _
  simp only [reachProbability, e]
  rw [sum_uniformRecurrent_rowCount ht fun n => if n = 0 then 0 else 1, iterate_lazyStep_zero,
    iterate_lazyStep_survival_one, ite_eq_left rfl]
  ring

/-- **A power law without a tuned parameter**: the probability that an avalanche covers more than
`t` rows behaves like `1 / √(π t)`, in any system that has more than `t` rows. -/
theorem tendsto_sqrt_mul_reachProbability {size : ℕ → ℕ} (h : ∀ t, t < size t) :
    Tendsto (fun t : ℕ => √(π * t) * reachProbability (size t) t) atTop (𝓝 1) := by
  have h1 := tendsto_sqrt_mul_centralBinom_div_four_pow.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun t : ℕ => √((t : ℝ) / (t + 1))) atTop (𝓝 1) := by
    simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).sqrt
  have h3 := h1.mul h2
  rw [mul_one] at h3
  refine h3.congr fun t => ?_
  have e : √(π * t) = √(π * (t + 1 : ℕ)) * √((t : ℝ) / (t + 1)) := by
    rw [← sqrt_mul (by positivity), Nat.cast_add_one]
    congr 1
    field_simp
  rw [reachProbability_eq (h t), Function.comp_apply, e]
  ring

end PhysicsMath.StatisticalMechanics.Sandpiles

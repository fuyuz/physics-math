module

public import PhysicsMath.StatisticalMechanics.EscapeRates.FirstPassage

/-!
# Kingman's coalescent

The ancestors of `n` individuals of a population, followed back in time: each pair of lineages
merges at the rate `1`, so `k` lineages become `k - 1` at the rate `k (k - 1)/2`. The mean time to
the common ancestor of all is **`2 (1 - 1/n)`**, less than twice the mean time `1` for the last two
lineages alone, and the mean total length of the branches of the tree is **`2 ∑_{k<n} 1/k`**, which
grows only as `log n`.

## Physical assumptions
The master equation for the number of lineages. The rates are an input that describes the genealogy
of a large population of constant size without selection, with the time measured in units of the
population size; they are not derived from `Moran.lean` here.

## Main definitions
- `coalescentRates n`, `coalescentTime k`

## Main results
- `integral_coalescent_survival`: **the mean time to the common ancestor**
- `integral_coalescent_lineages`: the mean time with `k` lineages is `2/(k (k - 1))`
- `integral_coalescent_length`: **the mean total length of the tree**

## References
- J. F. C. Kingman, *The coalescent*, Stoch. Process. Appl. **13**, 235 (1982),
  doi 10.1016/0304-4149(82)90011-4
-/

@[expose] public section

open Set Real Filter MeasureTheory
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.Evolution

open StochasticThermodynamics EscapeRates

variable {n : ℕ} {p : ℝ → Fin (n + 1) → ℝ}

/-- The rates of the number of lineages: from `k` to `k - 1` at the rate `k (k - 1)/2`, the number
of pairs. -/
noncomputable def coalescentRates (n : ℕ) (i j : Fin (n + 1)) : ℝ :=
  if (j : ℕ) + 1 = i then (i : ℕ) * ((i : ℕ) - 1) / 2 else 0

/-- At most one lineage is left. -/
private def merged (n : ℕ) : Finset (Fin (n + 1)) := {i | (i : ℕ) ≤ 1}

/-- The mean time `2 (1 - 1/k)` from `k` lineages to one. -/
noncomputable def coalescentTime (k : ℕ) : ℝ := if k = 0 then 0 else 2 * (1 - 1 / k)

private theorem isRateMatrix_coalescent (n : ℕ) :
    IsRateMatrix (absorbingRates (merged n) (coalescentRates n)) := by
  intro i j _
  unfold absorbingRates coalescentRates
  split_ifs with h1 h2
  · exact le_rfl
  · have h : (1 : ℝ) ≤ (i : ℕ) := by
      simp only [merged, Finset.mem_filter_univ, not_le] at h1
      exact_mod_cast h1.le
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 h)) zero_le_two
  · exact le_rfl

/-- The sum over the target of a jump keeps only the state with one lineage less. -/
private theorem sum_coalescentRates_mul {i : Fin (n + 1)} {k : ℕ} (hi : (i : ℕ) = k + 1)
    (g : Fin (n + 1) → ℝ) :
    ∑ j, coalescentRates n i j * g j = ((k : ℝ) + 1) * k / 2 * g ⟨k, by omega⟩ := by
  rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (n + 1))]
  · simp [coalescentRates, hi]
  · intro j _ hj
    have : ¬ (j : ℕ) + 1 = i := fun h => hj (Fin.ext (show (j : ℕ) = k by omega))
    rw [coalescentRates, ite_eq_right this, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem solvesBackwardEquation_coalescent (n : ℕ) :
    SolvesBackwardEquation (coalescentRates n) (merged n)
      fun i => coalescentTime (i : ℕ) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · simp only [merged, Finset.mem_filter_univ] at hi
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with h | h <;> simp [coalescentTime, h]
  simp only [merged, Finset.mem_filter_univ, not_le] at hi
  obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k + 1 := ⟨(i : ℕ) - 1, by omega⟩
  have hk0 : k ≠ 0 := by omega
  have h1 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk0
  have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [sum_coalescentRates_mul hk]
  simp only [coalescentTime, hk, ite_eq_right hk0, ite_eq_right k.succ_ne_zero, Nat.cast_add,
    Nat.cast_one]
  field_simp
  ring

private theorem start_nonneg (h0 : p 0 = Pi.single (Fin.last n) 1) (i : Fin (n + 1)) :
    0 ≤ p 0 i := by
  rw [h0]
  exact (Pi.single_nonneg.2 zero_le_one : (0 : Fin (n + 1) → ℝ) ≤ Pi.single (Fin.last n) 1) i

/-- **The mean time to the common ancestor** of `n` individuals is `2 (1 - 1/n)`. -/
theorem integral_coalescent_survival
    (hp : SolvesMasterEquation (fun _ => absorbingRates {i : Fin (n + 1) | (i : ℕ) ≤ 1}
      (coalescentRates n)) p (Ici 0))
    (h0 : p 0 = Pi.single (Fin.last n) 1) :
    IntegrableOn (survivalProbability {i : Fin (n + 1) | (i : ℕ) ≤ 1} p) (Ioi 0) ∧
      ∫ t in Ioi 0, survivalProbability {i : Fin (n + 1) | (i : ℕ) ≤ 1} p t
        = coalescentTime n := by
  have h := integral_survivalProbability (isRateMatrix_coalescent n) hp
    (solvesBackwardEquation_coalescent n) (start_nonneg h0)
  refine ⟨h.1, h.2.trans ?_⟩
  simp [h0, Pi.single_apply]

/-- In the end there are fewer than `k ≥ 2` lineages. -/
private theorem tendsto_fewer_lineages
    (hp : SolvesMasterEquation (fun _ => absorbingRates (merged n) (coalescentRates n)) p (Ici 0))
    (h0 : p 0 = Pi.single (Fin.last n) 1) {k : Fin (n + 1)} (hk : 2 ≤ (k : ℕ)) :
    Tendsto (fun t => ∑ i, p t i * if (i : ℕ) < k then 1 else 0) atTop (𝓝 1) := by
  have hr := isRateMatrix_coalescent n
  have hp0 := start_nonneg h0
  have hnn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ p t i := fun t ht i => nonneg_of_solves_Ici hr hp hp0 ht i
  have htot : ∀ t, 0 ≤ t → ∑ i, p t i = 1 := fun t ht => by
    have hd1 : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun u => ∑ i, p u i * 1) 0 (Ici 0) s := fun s hs => by
      simpa using hasDerivWithinAt_expectation hp hs fun _ => (1 : ℝ)
    have h := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun s hs => (hd1 s hs).differentiableWithinAt) (fun s hs => by
        rw [(hd1 s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]
        simp) ht self_mem_Ici
    simp only [mul_one] at h
    rw [h, h0]
    simp
  obtain ⟨C, κ, hκ, hexp⟩ :=
    exists_survivalProbability_le_exp (solvesBackwardEquation_coalescent n) hr
  have hS0 : Tendsto (survivalProbability (merged n) p) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun t => C * survivalProbability (merged n) p 0 * exp (-κ * t))
      ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact Finset.sum_nonneg fun i _ => hnn t ht i
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact hexp p hp hp0 t ht
    · have h := (tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hκ))).const_mul
          (C * survivalProbability (merged n) p 0)
      rwa [mul_zero] at h
  have hrest : Tendsto (fun t => ∑ i, p t i * (1 - if (i : ℕ) < k then 1 else 0)) atTop (𝓝 0) := by
    have h : ∀ i : Fin (n + 1),
        Tendsto (fun t => p t i * (1 - if (i : ℕ) < k then 1 else 0)) atTop (𝓝 0) := fun i => by
      by_cases hi : (i : ℕ) < k
      · simp only [ite_eq_left hi, sub_self, mul_zero, tendsto_const_nhds]
      have hiA : i ∈ (merged n)ᶜ := by
        simp only [merged, Finset.mem_compl, Finset.mem_filter_univ]; omega
      simp only [ite_eq_right hi, sub_zero, mul_one]
      refine squeeze_zero' ?_ ?_ hS0
      · filter_upwards [eventually_ge_atTop 0] with t ht using hnn t ht i
      · filter_upwards [eventually_ge_atTop 0] with t ht
        exact Finset.single_le_sum (fun j _ => hnn t ht j) hiA
    simpa using tendsto_finsetSum Finset.univ fun i _ => h i
  have h := hrest.const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, htot t ht, sub_sub_cancel]

/-- **The mean time with `k` lineages**, `2 ≤ k ≤ n`, is `2/(k (k - 1))`, the inverse of the rate
of the next merger. -/
theorem integral_coalescent_lineages
    (hp : SolvesMasterEquation (fun _ => absorbingRates {i : Fin (n + 1) | (i : ℕ) ≤ 1}
      (coalescentRates n)) p (Ici 0))
    (h0 : p 0 = Pi.single (Fin.last n) 1) {k : Fin (n + 1)} (hk : 2 ≤ (k : ℕ)) :
    IntegrableOn (fun t => p t k) (Ioi 0) ∧
      ∫ t in Ioi 0, p t k = 2 / ((k : ℕ) * ((k : ℕ) - 1)) := by
  set A : Finset (Fin (n + 1)) := {i | (i : ℕ) ≤ 1} with hA
  have hr : IsRateMatrix (absorbingRates A (coalescentRates n)) := isRateMatrix_coalescent n
  have hnn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ p t i := fun t ht i =>
    nonneg_of_solves_Ici hr hp (start_nonneg h0) ht i
  have hkA : k ∈ Aᶜ := by simp only [hA, Finset.mem_compl, Finset.mem_filter_univ]; omega
  have hle : ∀ t, 0 ≤ t → ∀ i ∈ Aᶜ, p t i ≤ survivalProbability A p t := fun t ht i hi =>
    Finset.single_le_sum (fun j _ => hnn t ht j) hi
  have hS := (integral_coalescent_survival hp h0).1
  have hpc : ContinuousOn (fun t => p t k) (Ici 0) := fun t ht =>
    (hp t ht k).continuousWithinAt
  have hint : IntegrableOn (fun t => p t k) (Ioi 0) := by
    refine hS.mono' ((hpc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (hnn t (le_of_lt ht) k)]
    exact hle t (le_of_lt ht) k hkA
  refine ⟨hint, ?_⟩
  -- the probability of fewer than `k` lineages grows by the mergers of `k` lineages
  set g : Fin (n + 1) → ℝ := fun i => if (i : ℕ) < k then 1 else 0 with hg
  set F : ℝ → ℝ := fun t => ∑ i, p t i * g i with hF
  set c : ℝ := (k : ℕ) * ((k : ℕ) - 1) / 2 with hc
  have hd : ∀ t, 0 ≤ t → HasDerivWithinAt F (c * p t k) (Ici 0) t := fun t ht => by
    refine (hasDerivWithinAt_expectation hp ht g).congr_deriv ?_
    obtain ⟨m, hm⟩ : ∃ m, (k : ℕ) = m + 1 := ⟨(k : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single k]
    · have : ∀ j, absorbingRates A (coalescentRates n) k j = coalescentRates n k j := fun j => by
        rw [absorbingRates, ite_eq_right (Finset.mem_compl.1 hkA)]
      simp only [this]
      rw [sum_coalescentRates_mul hm fun j => g j - g k]
      simp only [hg, hm, lt_add_one, lt_irrefl, ↓reduceIte, sub_zero, mul_one, hc, Nat.cast_add,
        Nat.cast_one, add_sub_cancel_right]
      ring
    · intro i _ hik
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
      unfold absorbingRates coalescentRates
      split_ifs with _ h
      · rw [zero_mul]
      · have h' : (i : ℕ) ≠ k := fun e => hik (Fin.ext e)
        have : (j : ℕ) < k ↔ (i : ℕ) < k := by omega
        simp only [hg, this, sub_self, mul_zero]
      · rw [zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  -- in the end there are fewer than `k` lineages
  have hlim : Tendsto F atTop (𝓝 1) := tendsto_fewer_lineages hp h0 hk
  have hF0 : F 0 = 0 := by
    have : ¬ n < (k : ℕ) := not_lt.2 (Nat.lt_succ_iff.1 k.2)
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases eq_or_ne i (Fin.last n) with rfl | hi
    · exact mul_eq_zero_of_right _ (ite_eq_right this)
    · rw [h0, Pi.single_eq_of_ne hi, zero_mul]
  have hint' : Tendsto (fun T => c * ∫ t in (0 : ℝ)..T, p t k) atTop (𝓝 1) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT (f := F)
      (f' := fun t => c * p t k)
      (fun t ht => (hd t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun t ht => (hd t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1))
      ((continuousOn_const.mul (hpc.mono (by
        rw [uIcc_of_le hT]
        exact Icc_subset_Ici_self))).intervalIntegrable)
    rw [intervalIntegral.integral_const_mul, hF0, sub_zero] at h
    exact h.symm
  have h := tendsto_nhds_unique
    ((intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).const_mul c) hint'
  have h2 : (2 : ℝ) ≤ (k : ℕ) := by exact_mod_cast hk
  have h3 : ((k : ℕ) : ℝ) ≠ 0 := (two_pos.trans_le h2).ne'
  have h4 : ((k : ℕ) : ℝ) - 1 ≠ 0 := (sub_pos.2 (one_lt_two.trans_le h2)).ne'
  rw [eq_div_iff (mul_ne_zero h3 h4)]
  rw [hc] at h
  linear_combination 2 * h

/-- `∑_{k ≤ n} k · 2/(k (k - 1)) = 2 ∑_{k<n} 1/k`. -/
private theorem sum_mean_length (n : ℕ) :
    ∑ k : Fin (n + 1), (if 2 ≤ (k : ℕ) then ((k : ℕ) : ℝ) * (2 / ((k : ℕ) * ((k : ℕ) - 1))) else 0)
      = 2 * ∑ j ∈ Finset.Ico 1 n, (1 : ℝ) / j := by
  rw [Fin.sum_univ_eq_sum_range fun k => if 2 ≤ k then (k : ℝ) * (2 / (k * ((k : ℝ) - 1))) else 0]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases n with - | n
    · simp
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), ite_eq_left (by omega)]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    rw [add_sub_cancel_right]
    field_simp

/-- **The mean total length of the tree**, the integral of the number of lineages while there are
at least two, is `2 ∑_{k<n} 1/k`. -/
theorem integral_coalescent_length
    (hp : SolvesMasterEquation (fun _ => absorbingRates {i : Fin (n + 1) | (i : ℕ) ≤ 1}
      (coalescentRates n)) p (Ici 0))
    (h0 : p 0 = Pi.single (Fin.last n) 1) :
    ∫ t in Ioi 0, ∑ k : Fin (n + 1), (if 2 ≤ (k : ℕ) then ((k : ℕ) : ℝ) * p t k else 0)
      = 2 * ∑ j ∈ Finset.Ico 1 n, (1 : ℝ) / j := by
  rw [integral_finsetSum, ← sum_mean_length]
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rw [integral_const_mul, (integral_coalescent_lineages hp h0 hk).2]
    · exact integral_zero _ _
  · intro k _
    split_ifs with hk
    · exact (integral_coalescent_lineages hp h0 hk).1.const_mul _
    · exact integrable_zero _ _ _

end PhysicsMath.StatisticalMechanics.Evolution

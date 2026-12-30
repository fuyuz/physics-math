module

public import PhysicsMath.StatisticalMechanics.ContactProcess.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The contact process on the complete graph: the time to extinction

If all sites are neighbours and each infected site infects each healthy one at rate `lam / N`,
the number `k` of infected sites is a birth and death process with the rates `lam k (N - k)/N`
and `k`. Its mean time to extinction from the state with all sites infected is
`T_N = ∑_{k=1}^N S_k`, where `S_k = 1/k + (lam (N - k)/N) S_{k+1}` is the mean time to go from
`k` to `k - 1` infected sites. For `lam < 1` it is at most of the order `log N`; for `lam > 1` it
grows exponentially (`ExtinctionTime.lean`).

## Physical assumptions
- The contact process (`ContactProcess/Basic.lean`) on the complete graph on `N` sites with the
  infection rate `lam / N` per pair.

## Main definitions
- `birthDeathRate`, `extinctionStep`, `meanExtinctionTime`

## Main results
- `solves_birthDeath_of_solves_contact`: the number of infected sites is a birth and death process
- `integral_survival_birthDeath`, `integral_survival_contact`: the mean time to extinction,
  `∫_0^∞ P(A_t ≠ ∅) dt`, is `T_N`
- `meanExtinctionTime_le_log`: `T_N ≤ (1 + log N)/(1 - lam)` for `lam < 1`

## References
- T. E. Harris, *Contact interactions on a lattice*, Ann. Probab. **2**, 969 (1974)
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.ContactProcess

variable {N : ℕ} {lam t : ℝ}

/-- The **rates of the number of infected sites** on the complete graph: from `k` to `k + 1` at
rate `lam k (N - k)/N`, from `k` to `k - 1` at rate `k`. -/
noncomputable def birthDeathRate (N : ℕ) (lam : ℝ) (i j : Fin (N + 1)) : ℝ :=
  if j.val = i.val + 1 then lam * i.val * (N - i.val) / N
  else if i.val = j.val + 1 then i.val else 0

theorem isRateMatrix_birthDeathRate (hlam : 0 ≤ lam) : IsRateMatrix (birthDeathRate N lam) :=
  fun i j _ => by
    unfold birthDeathRate
    have : (i.val : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
    split_ifs
    exacts [div_nonneg (mul_nonneg (mul_nonneg hlam (Nat.cast_nonneg _)) (sub_nonneg.2 this))
      (Nat.cast_nonneg _), Nat.cast_nonneg _, le_rfl]

/-- The mean increment of `H` per time: a step down and a step up. -/
theorem sum_birthDeathRate_mul (H : ℕ → ℝ) (i : Fin (N + 1)) :
    ∑ j, birthDeathRate N lam i j * (H j.val - H i.val)
      = i.val * (H (i.val - 1) - H i.val)
        + lam * i.val * (N - i.val) / N * (H (i.val + 1) - H i.val) := by
  have hsplit : ∀ j : Fin (N + 1), birthDeathRate N lam i j * (H j.val - H i.val)
      = (if j.val = i.val + 1 then lam * i.val * (N - i.val) / N * (H (i.val + 1) - H i.val)
          else 0)
        + if i.val = j.val + 1 then i.val * (H (i.val - 1) - H i.val) else 0 := fun j => by
    unfold birthDeathRate
    by_cases h1 : j.val = i.val + 1
    · have h2 : ¬i.val = j.val + 1 := by omega
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, add_zero, h1]
    by_cases h2 : i.val = j.val + 1
    · have h3 : j.val = i.val - 1 := by omega
      rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2, zero_add, h3]
    rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, zero_mul, add_zero]
  simp only [hsplit, sum_add_distrib]
  rw [add_comm]
  congr 1
  · rcases Nat.eq_zero_or_pos i.val with h0 | h0
    · simp [h0]
    have : ∀ j : Fin (N + 1), i.val = j.val + 1 ↔ j = ⟨i.val - 1, by omega⟩ := fun j => by
      rw [Fin.ext_iff]; change _ ↔ j.val = i.val - 1; omega
    simp only [this, sum_ite_eq', Finset.mem_univ, ite_true]
  · rcases (Nat.lt_succ_iff.1 i.isLt).eq_or_lt with h | h
    · have hz : ∀ j : Fin (N + 1), ¬j.val = i.val + 1 := fun j => by omega
      simp [h]
    have : ∀ j : Fin (N + 1), j.val = i.val + 1 ↔ j = ⟨i.val + 1, by omega⟩ := fun j => by
      rw [Fin.ext_iff]
    simp only [this, sum_ite_eq', Finset.mem_univ, ite_true]

/-! ### The number of infected sites -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of infected sites, as a state of the birth and death process. -/
def infectedNumber (A : Finset V) : Fin (Fintype.card V + 1) :=
  ⟨A.card, Nat.lt_succ_of_le A.card_le_univ⟩

/-- **On the complete graph the number of infected sites is a birth and death process**: its
distribution solves the master equation with the rates `birthDeathRate`. -/
theorem solves_birthDeath_of_solves_contact {p : ℝ → Finset V → ℝ} {s : Set ℝ}
    (h : SolvesMasterEquation
      (fun _ => contactRate (⊤ : SimpleGraph V) (lam / Fintype.card V)) p s) :
    SolvesMasterEquation (fun _ => birthDeathRate (Fintype.card V) lam)
      (fun t k => ∑ A with infectedNumber A = k, p t A) s := by
  refine solvesMasterEquation_map infectedNumber (fun A g => ?_) h
  obtain ⟨H, hg⟩ : ∃ H : ℕ → ℝ, ∀ k : Fin (Fintype.card V + 1), g k = H k.val :=
    ⟨fun m => if h : m < Fintype.card V + 1 then g ⟨m, h⟩ else 0,
      fun k => (dite_eq_left (t := fun h => g ⟨k.val, h⟩) k.isLt).symm⟩
  have hcard : ∀ B : Finset V, (infectedNumber B).val = B.card := fun _ => rfl
  simp only [hg]
  rw [sum_birthDeathRate_mul]
  simp only [hcard]
  rw [sum_contactRate_mul_eq (g := fun B => H B.card)]
  congr 1
  · rw [sum_congr rfl fun x hx => show H (A.erase x).card - H A.card
        = H (A.card - 1) - H A.card by rw [card_erase_of_mem hx], sum_const, nsmul_eq_mul]
  · have hnb : ∀ x ∈ Aᶜ, (⊤ : SimpleGraph V).neighborFinset x ∩ A = A := fun x hx => by
      rw [Finset.mem_compl] at hx
      refine inter_eq_right.2 fun y hy => ?_
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj]
      exact fun h => hx (h ▸ hy)
    rw [sum_congr rfl fun x hx => show
        lam / Fintype.card V * ((⊤ : SimpleGraph V).neighborFinset x ∩ A).card
          * (H (insert x A).card - H A.card) 
          = lam / Fintype.card V * A.card * (H (A.card + 1) - H A.card) by
        rw [hnb x hx, card_insert_of_notMem (Finset.mem_compl.1 hx)],
      sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub A.card_le_univ]
    ring

/-! ### The mean time to extinction -/

/-- The mean time `S_k` to go from `k` to `k - 1` infected sites,
`S_k = ∑_{j=k}^N (1/j) ∏_{i=k}^{j-1} lam (N - i)/N`. -/
noncomputable def extinctionStep (N : ℕ) (lam : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Ico k (N + 1), (j : ℝ)⁻¹ * ∏ i ∈ Ico k j, lam * (N - i) / N

/-- The **mean time to extinction** `T_N = ∑_{k=1}^N S_k` from the state with all infected. -/
noncomputable def meanExtinctionTime (N : ℕ) (lam : ℝ) : ℝ :=
  ∑ k ∈ Ico 1 (N + 1), extinctionStep N lam k

theorem extinctionStep_of_lt {k : ℕ} (hk : N < k) : extinctionStep N lam k = 0 := by
  rw [extinctionStep, Finset.Ico_eq_empty (by omega), sum_empty]

/-- **The recursion** `S_k = 1/k + (lam (N - k)/N) S_{k+1}`. -/
theorem extinctionStep_eq {k : ℕ} (hk : k ≤ N) :
    extinctionStep N lam k
      = (k : ℝ)⁻¹ + lam * (N - k) / N * extinctionStep N lam (k + 1) := by
  rw [extinctionStep, sum_eq_sum_Ico_succ_bot (by omega), Ico_self, prod_empty, mul_one,
    extinctionStep, mul_sum]
  refine congrArg _ (sum_congr rfl fun j hj => ?_)
  rw [mem_Ico] at hj
  rw [prod_eq_prod_Ico_succ_bot (by omega : k < j)]
  ring

private theorem factor_nonneg (hlam : 0 ≤ lam) {i : ℕ} (hi : i ≤ N) :
    0 ≤ lam * ((N : ℝ) - i) / N :=
  div_nonneg (mul_nonneg hlam (sub_nonneg.2 (by exact_mod_cast hi))) (Nat.cast_nonneg _)

theorem extinctionStep_nonneg (hlam : 0 ≤ lam) (k : ℕ) : 0 ≤ extinctionStep N lam k :=
  sum_nonneg fun j hj => by
    refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (prod_nonneg fun i hi => ?_)
    rw [mem_Ico] at hi hj
    exact factor_nonneg hlam (by omega)

/-- The mean time to extinction from `m` infected sites. -/
private noncomputable def timeFrom (N : ℕ) (lam : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Ico 1 (m + 1), extinctionStep N lam k

/-- It decreases at unit rate: `L h = -1` wherever some site is infected. -/
private theorem drift_timeFrom (i : Fin (N + 1)) :
    ∑ j, birthDeathRate N lam i j * (timeFrom N lam j.val - timeFrom N lam i.val)
      = if i = 0 then 0 else -1 := by
  rw [sum_birthDeathRate_mul]
  rcases eq_or_ne i 0 with h0 | h0
  · simp [h0]
  rw [ite_eq_right h0]
  have hk : 0 < i.val := Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
  have hkN : i.val ≤ N := Nat.lt_succ_iff.1 i.isLt
  obtain ⟨m, hm⟩ : ∃ m, i.val = m + 1 := ⟨i.val - 1, by omega⟩
  have h1 : timeFrom N lam i.val = timeFrom N lam m + extinctionStep N lam i.val := by
    rw [timeFrom, timeFrom, hm, sum_Ico_succ_top (by omega)]
  have h2 : timeFrom N lam (i.val + 1)
      = timeFrom N lam i.val + extinctionStep N lam (i.val + 1) := by
    rw [timeFrom, timeFrom, sum_Ico_succ_top (by omega)]
  have h3 : i.val - 1 = m := by omega
  have h4 := extinctionStep_eq (lam := lam) hkN
  have h5 : (i.val : ℝ) * (i.val : ℝ)⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast hk.ne')
  rw [h2, h3, h1]
  linear_combination (-(i.val : ℝ)) * h4 - h5

/-- **The mean time to extinction** of the birth and death process started with all `N` sites
infected: `∫_0^∞ P(k_t ≠ 0) dt = T_N`. -/
theorem integral_survival_birthDeath (hN : N ≠ 0) (hlam : 0 ≤ lam)
    {q : ℝ → Fin (N + 1) → ℝ}
    (h : SolvesMasterEquation (fun _ => birthDeathRate N lam) q (Set.Ici 0))
    (h0 : q 0 = Pi.single (Fin.last N) 1) :
    IntegrableOn (fun t => 1 - q t 0) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, (1 - q t 0) = meanExtinctionTime N lam := by
  have hr := isRateMatrix_birthDeathRate (N := N) hlam
  have hdist : IsDistribution (q 0) := by
    rw [h0]
    exact ⟨fun i => by
      rw [Pi.single_apply]
      split_ifs
      exacts [zero_le_one, le_rfl], by simp [Finset.sum_pi_single']⟩
  set g : Fin (N + 1) → ℝ := fun i => timeFrom N lam i.val with hg
  have hmono : ∀ m, timeFrom N lam m ≤ timeFrom N lam (m + 1) := fun m => by
    rw [timeFrom, timeFrom, sum_Ico_succ_top (b := m + 1) (by omega)]
    exact le_add_of_nonneg_right (extinctionStep_nonneg hlam _)
  have hg0 : ∀ i, 0 ≤ g i := fun i => sum_nonneg fun k _ => extinctionStep_nonneg hlam k
  have hgN : ∀ i, g i ≤ g (Fin.last N) := fun i =>
    monotone_nat_of_le_succ hmono (Nat.lt_succ_iff.1 i.isLt)
  -- `E h` decays to zero.
  have hpos : 0 < g (Fin.last N) := by
    have h1 : 0 < extinctionStep N lam 1 := by
      rw [extinctionStep_eq (Nat.one_le_iff_ne_zero.2 hN), Nat.cast_one, inv_one]
      have := factor_nonneg (N := N) hlam (Nat.one_le_iff_ne_zero.2 hN)
      rw [Nat.cast_one] at this
      exact add_pos_of_pos_of_nonneg one_pos
        (mul_nonneg this (extinctionStep_nonneg hlam _))
    exact h1.trans_le (single_le_sum (fun k _ => extinctionStep_nonneg hlam k)
      (Finset.mem_Ico.2 ⟨le_rfl, by simp; omega⟩))
  have hdecay : ∀ t, 0 ≤ t → ∑ i, q t i * g i
      ≤ Real.exp (-(g (Fin.last N))⁻¹ * t) * ∑ i, q 0 i * g i := by
    refine fun t ht => expectation_le_exp hr h hdist (fun i => ?_) ht
    rw [drift_timeFrom]
    split_ifs with hi
    · have : g i = 0 := by simp [hg, hi, timeFrom]
      rw [this, mul_zero]
    · rw [neg_mul, neg_le_neg_iff, inv_mul_eq_div, div_le_one hpos]
      exact hgN i
  have hlim : Tendsto (fun t => ∑ i, q t i * g i) atTop (𝓝 0) := by
    have he : Tendsto (fun t : ℝ => Real.exp (-(g (Fin.last N))⁻¹ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (inv_pos.2 hpos)))
    have := he.mul_const (∑ i, q 0 i * g i)
    rw [zero_mul] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      have hd := isDistribution_of_solves_Ici hr h hdist ht
      exact sum_nonneg fun i _ => mul_nonneg (hd.nonneg i) (hg0 i)
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact hdecay t ht
  -- `-E h` is a primitive of the survival probability.
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun u => -∑ i, q u i * g i)
      (1 - q t 0) (Set.Ici 0) t := fun t ht => by
    have hd := isDistribution_of_solves_Ici hr h hdist ht
    refine (hasDerivWithinAt_expectation h ht g).neg.congr_deriv ?_
    have : ∀ i, q t i * ∑ j, birthDeathRate N lam i j * (g j - g i)
        = (if i = 0 then q t i else 0) - q t i := fun i => by
      rw [drift_timeFrom]
      split_ifs <;> ring
    simp only [this, sum_sub_distrib, hd.sum_eq_one, sum_ite_eq', Finset.mem_univ, ite_true,
      neg_sub]
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ 1 - q t 0 := fun t ht => by
    have hd := isDistribution_of_solves_Ici hr h hdist (le_of_lt ht)
    exact sub_nonneg.2 ((single_le_sum (fun i _ => hd.nonneg i) (Finset.mem_univ 0)).trans_eq
      hd.sum_eq_one)
  have hcont : ContinuousWithinAt (fun u => -∑ i, q u i * g i) (Set.Ici 0) 0 :=
    (hderiv 0 Set.self_mem_Ici).continuousWithinAt
  have hat : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun u => -∑ i, q u i * g i) (1 - q t 0) t :=
    fun t ht => (hderiv t (Set.Ioi_subset_Ici_self ht)).hasDerivAt (Ici_mem_nhds ht)
  have hF : Tendsto (fun u => -∑ i, q u i * g i) atTop (𝓝 0) := by simpa using hlim.neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hat hnn hF, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hat hnn hF, zero_sub, neg_neg, h0]
  have : ∑ i, (Pi.single (Fin.last N) 1 : Fin (N + 1) → ℝ) i * g i = g (Fin.last N) := by
    simp [Pi.single_apply]
  rw [this]
  rfl

/-- **The mean time to extinction of the contact process** on the complete graph, started with all
sites infected: `∫_0^∞ P(A_t ≠ ∅) dt = T_N`. -/
theorem integral_survival_contact [Nonempty V] (hlam : 0 ≤ lam) {p : ℝ → Finset V → ℝ}
    (h : SolvesMasterEquation
      (fun _ => contactRate (⊤ : SimpleGraph V) (lam / Fintype.card V)) p (Set.Ici 0))
    (h0 : p 0 = Pi.single univ 1) :
    IntegrableOn (fun t => 1 - emptyProbability p t) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, (1 - emptyProbability p t) = meanExtinctionTime (Fintype.card V) lam := by
  have hq0 : ∀ t, ∑ A : Finset V with infectedNumber A = 0, p t A = emptyProbability p t :=
    fun t => by
      have : (univ.filter fun A : Finset V => infectedNumber A = 0) = {∅} := by
        ext A
        simp [infectedNumber, Fin.ext_iff]
      rw [this, sum_singleton]
  have key := integral_survival_birthDeath Fintype.card_ne_zero hlam
    (solves_birthDeath_of_solves_contact h) (by
      funext k
      rw [h0, Finset.sum_pi_single' (univ : Finset V) (1 : ℝ), Pi.single_apply]
      simp [infectedNumber, Fin.ext_iff, eq_comm, Fin.last])
  simpa only [hq0] using key

/-! ### Subcritical infection rates -/

/-- **For `lam < 1` the infection dies out quickly**: `T_N ≤ (1 + log N)/(1 - lam)`. -/
theorem meanExtinctionTime_le_log (hlam : 0 ≤ lam) (h1 : lam < 1) (N : ℕ) :
    meanExtinctionTime N lam ≤ (1 + Real.log N) / (1 - lam) := by
  have h1' : 0 < 1 - lam := sub_pos.2 h1
  have hS : ∀ k ∈ Ico 1 (N + 1), extinctionStep N lam k ≤ (k : ℝ)⁻¹ * (1 - lam)⁻¹ := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
    have hterm : ∀ j ∈ Ico k (N + 1), (j : ℝ)⁻¹ * ∏ i ∈ Ico k j, lam * (N - i) / N
        ≤ (k : ℝ)⁻¹ * lam ^ (j - k) := fun j hj => by
      rw [Finset.mem_Ico] at hj
      refine mul_le_mul (inv_anti₀ hk0 (by exact_mod_cast hj.1)) ?_
        (prod_nonneg fun i hi => factor_nonneg hlam (by rw [Finset.mem_Ico] at hi; omega))
        (inv_nonneg.2 hk0.le)
      refine (Finset.prod_le_prod₀ (s := Ico k j) (g := fun _ => lam)
        (fun i hi => factor_nonneg hlam
        (show i ≤ N by rw [Finset.mem_Ico] at hi; omega)) fun i _ => ?_).trans_eq (by simp)
      exact div_le_of_le_mul₀ (Nat.cast_nonneg _) hlam
        (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) hlam)
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum, sum_Ico_eq_sum_range]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hk0.le)
    simp only [add_tsub_cancel_left]
    exact sum_le_hasSum _ (fun _ _ => pow_nonneg hlam _) (hasSum_geometric_of_lt_one hlam h1)
  refine (sum_le_sum hS).trans ?_
  rw [← sum_mul, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 h1'.le)
  refine le_of_eq_of_le ?_ (harmonic_le_one_add_log N)
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  push_cast
  rfl

end PhysicsMath.StatisticalMechanics.ContactProcess

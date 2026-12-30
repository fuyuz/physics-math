module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.LinearODE
public import PhysicsMath.Mathematics.PositiveInvariance

/-!
# A chain of decays and the time until its end

The states `0, …, N` are passed one after the other: from `k < N` the chain jumps to `k + 1` at the
rate `w k > 0`, and `N` is final. The occupations obey `p_k' = w_{k-1} p_{k-1} - w_k p_k`. Started
in `0`, the mean time until the end is `∫₀^∞ (1 - p_N) dt = ∑_{k<N} 1/w_k`. Pure analysis; no
physical assumption is used.

## Main definitions
- `IsDecayChain w p`

## Main results
- `exists_isDecayChain`
- `IsDecayChain.nonneg`, `IsDecayChain.sum_eq`, `IsDecayChain.tendsto_zero`
- `IsDecayChain.integral_prob`: the mean time spent in each state is `1/w_k`
- `IsDecayChain.integral_one_sub_last`: the mean time until the end
-/

@[expose] public section

open Set Filter MeasureTheory Finset
open scoped Topology

namespace PhysicsMath.Mathematics

variable {N : ℕ}

/-- The right-hand side of the equations of the chain: what leaves the state before enters. -/
def decayChainField (w p : Fin (N + 1) → ℝ) (k : Fin (N + 1)) : ℝ :=
  (if h : (k : ℕ) = 0 then 0
    else w ⟨k - 1, by omega⟩ * p ⟨k - 1, by omega⟩) - w k * p k

/-- A solution of the equations of the chain for `t ≥ 0`, with the rates `w`; `w N = 0`. -/
structure IsDecayChain (w : Fin (N + 1) → ℝ) (p : ℝ → Fin (N + 1) → ℝ) : Prop where
  /-- All states but the last are left. -/
  rate_pos : ∀ k : Fin (N + 1), (k : ℕ) < N → 0 < w k
  /-- The last state is not left. -/
  rate_last : w (Fin.last N) = 0
  /-- The equations of the chain. -/
  deriv : ∀ t, 0 ≤ t → HasDerivWithinAt p (decayChainField w (p t)) (Ici 0) t

/-- The field as a linear map. -/
private def decayChainMap (w : Fin (N + 1) → ℝ) : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) where
  toFun := decayChainField w
  map_add' p q := by
    funext k
    simp only [decayChainField, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c p := by
    funext k
    simp only [decayChainField, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- A solution exists for every initial occupation. -/
theorem exists_isDecayChain {w : Fin (N + 1) → ℝ} (hw : ∀ k : Fin (N + 1), (k : ℕ) < N → 0 < w k)
    (hN : w (Fin.last N) = 0) (p₀ : Fin (N + 1) → ℝ) :
    ∃ p, p 0 = p₀ ∧ IsDecayChain w p := by
  obtain ⟨p, h0, hp⟩ := exists_hasDerivAt_linear
    (A := fun _ => (decayChainMap w).toContinuousLinearMap) (g := fun _ => 0)
    continuous_const continuous_const p₀
  exact ⟨p, h0, hw, hN, fun t _ => by simpa [decayChainMap] using (hp t).hasDerivWithinAt⟩

variable {w : Fin (N + 1) → ℝ} {p : ℝ → Fin (N + 1) → ℝ} {t : ℝ}

private theorem IsDecayChain.rate_nonneg (h : IsDecayChain w p) (k : Fin (N + 1)) : 0 ≤ w k := by
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 k.2) with hk | hk
  · exact (h.rate_pos k hk).le
  · rw [show k = Fin.last N from Fin.ext hk, h.rate_last]

/-- Occupations stay nonnegative. -/
theorem IsDecayChain.nonneg (h : IsDecayChain w p) (h0 : ∀ k, 0 ≤ p 0 k) (ht : 0 ≤ t)
    (k : Fin (N + 1)) : 0 ≤ p t k := by
  have hlip : LocallyLipschitz (decayChainField w) :=
    (decayChainMap w).toContinuousLinearMap.lipschitzWith.locallyLipschitz
  refine nonneg_of_quasipositive hlip (fun x hx k hk => ?_) h.deriv h0 ht k
  rw [decayChainField, hk, mul_zero, sub_zero]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (h.rate_nonneg _) (hx _)

/-- The occupation of the states up to `k`. -/
private def chainPartial (p : ℝ → Fin (N + 1) → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), if h : j < N + 1 then p t ⟨j, h⟩ else 0

/-- The occupation of the states up to `k` decreases at the rate of the jumps out of `k`. -/
private theorem IsDecayChain.hasDerivWithinAt_partial (h : IsDecayChain w p) (ht : 0 ≤ t) :
    ∀ k, (hk : k ≤ N) → HasDerivWithinAt (fun t => chainPartial p t k)
      (-(w ⟨k, Nat.lt_succ_of_le hk⟩ * p t ⟨k, Nat.lt_succ_of_le hk⟩)) (Ici 0) t := by
  have hd := hasDerivWithinAt_pi.1 (h.deriv t ht)
  intro k
  induction k with
  | zero =>
    intro _
    have := hd 0
    simp only [decayChainField, Fin.val_zero] at this
    simpa [chainPartial] using this
  | succ k ih =>
    intro hk
    have hk1 : k + 1 < N + 1 := Nat.lt_succ_of_le hk
    have e : (fun t => chainPartial p t (k + 1))
        = fun t => chainPartial p t k + p t ⟨k + 1, hk1⟩ := by
      funext s
      rw [chainPartial, sum_range_succ, dite_eq_left hk1, chainPartial]
    rw [e]
    refine ((ih (Nat.le_of_succ_le hk)).add (hd ⟨k + 1, hk1⟩)).congr_deriv ?_
    simp only [decayChainField, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false,
      Nat.add_sub_cancel]
    ring

private theorem chainPartial_last (p : ℝ → Fin (N + 1) → ℝ) (t : ℝ) :
    chainPartial p t N = ∑ k, p t k := by
  rw [chainPartial, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun k _ => dite_eq_left k.2

/-- **The occupations keep their sum.** -/
theorem IsDecayChain.sum_eq (h : IsDecayChain w p) (ht : 0 ≤ t) : ∑ k, p t k = ∑ k, p 0 k := by
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun t => chainPartial p t N) 0 (Ici 0) s := by
    intro s hs
    refine (h.hasDerivWithinAt_partial hs N le_rfl).congr_deriv ?_
    rw [show (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N from rfl, h.rate_last,
      zero_mul, neg_zero]
  rw [← chainPartial_last, ← chainPartial_last]
  exact constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.2 hs.1)) t ⟨ht, le_rfl⟩

private theorem IsDecayChain.partial_nonneg (h : IsDecayChain w p) (h0 : ∀ k, 0 ≤ p 0 k)
    (ht : 0 ≤ t) (k : ℕ) : 0 ≤ chainPartial p t k :=
  sum_nonneg fun j _ => by
    split_ifs
    · exact h.nonneg h0 ht _
    · exact le_rfl

private theorem IsDecayChain.exists_tendsto_partial (h : IsDecayChain w p) (h0 : ∀ k, 0 ≤ p 0 k)
    (k : ℕ) (hk : k ≤ N) : ∃ l, Tendsto (fun t => chainPartial p t k) atTop (𝓝 l) := by
  have hanti : AntitoneOn (fun t => chainPartial p t k) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (h.hasDerivWithinAt_partial ht k hk).continuousWithinAt)
      (f' := fun t => -(w ⟨k, Nat.lt_succ_of_le hk⟩ * p t ⟨k, Nat.lt_succ_of_le hk⟩))
      (fun t ht => (h.hasDerivWithinAt_partial (interior_subset ht) k hk).mono interior_subset)
      fun t ht => neg_nonpos.2 (mul_nonneg (h.rate_nonneg _)
        (h.nonneg h0 (interior_subset (s := Ici (0 : ℝ)) ht) _))
  have hanti' : Antitone fun t => chainPartial p (max t 0) k := fun a b hab =>
    hanti (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 hab)
  have hbdd : BddBelow (range fun t => chainPartial p (max t 0) k) :=
    ⟨0, by
      rintro _ ⟨t, rfl⟩
      exact h.partial_nonneg h0 (le_max_right _ _) k⟩
  refine ⟨_, (tendsto_atTop_ciInf hanti' hbdd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [max_eq_left ht]

/-- **Every state but the last is left in the end.** -/
theorem IsDecayChain.tendsto_zero (h : IsDecayChain w p) (h0 : ∀ k, 0 ≤ p 0 k)
    (k : Fin (N + 1)) (hk : (k : ℕ) < N) : Tendsto (fun t => p t k) atTop (𝓝 0) := by
  have hkN : (k : ℕ) ≤ N := hk.le
  obtain ⟨l, hl⟩ := h.exists_tendsto_partial h0 k hkN
  -- the occupation of `k` converges, as a difference of two such sums
  obtain ⟨m, hm⟩ : ∃ m, Tendsto (fun t => p t k) atTop (𝓝 m) := by
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (k : ℕ) = j := ⟨_, rfl⟩
    rcases j with _ | j
    · refine ⟨l, hl.congr fun t => ?_⟩
      rw [hj, chainPartial, zero_add, sum_range_one, dite_eq_left (Nat.succ_pos N)]
      exact congrArg (p t) (Fin.ext hj.symm)
    · obtain ⟨l', hl'⟩ := h.exists_tendsto_partial h0 j (by omega)
      refine ⟨l - l', (hl.sub hl').congr fun t => ?_⟩
      have hj1 : j + 1 < N + 1 := by omega
      rw [hj, chainPartial, sum_range_succ, dite_eq_left hj1, chainPartial, add_sub_cancel_left]
      exact congrArg (p t) (Fin.ext hj.symm)
  -- the derivative of the sum converges to `-w m`, so `m = 0`
  have hslope : ∀ t : ℝ, 0 ≤ t → ∃ s ∈ Ioo t (t + 1),
      -(w k * p s k) = chainPartial p (t + 1) k - chainPartial p t k := fun t ht => by
    have hsub : Icc t (t + 1) ⊆ Ici 0 := fun s hs => ht.trans hs.1
    obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope (fun t => chainPartial p t k)
      (fun s => -(w k * p s k)) (lt_add_one t)
      (fun s hs => (h.hasDerivWithinAt_partial (hsub hs) k hkN).continuousWithinAt.mono hsub)
      (fun s hs => (h.hasDerivWithinAt_partial (ht.trans hs.1.le) k hkN).hasDerivAt
        (Ici_mem_nhds (ht.trans_lt hs.1)))
    exact ⟨s, hs, by rw [hsl, add_sub_cancel_left, div_one]⟩
  choose! s hs hsl using hslope
  have hstop : Tendsto s atTop atTop := tendsto_atTop_mono' atTop
    (by filter_upwards [eventually_ge_atTop 0] with t ht using (hs t ht).1.le) tendsto_id
  have h1 : Tendsto (fun t => -(w k * p (s t) k)) atTop (𝓝 (-(w k * m))) :=
    ((hm.comp hstop).const_mul (w k)).neg
  have h2 : Tendsto (fun t => -(w k * p (s t) k)) atTop (𝓝 (l - l)) := by
    refine ((hl.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub hl).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht using (hsl t ht).symm
  have h3 := tendsto_nhds_unique h1 h2
  rw [sub_self, neg_eq_zero, mul_eq_zero] at h3
  rwa [h3.resolve_left (h.rate_pos k hk).ne'] at hm

/-- **The mean time spent in the state `k < N` is `1/w_k`**, for a chain that starts in `0`. -/
theorem IsDecayChain.integral_prob (h : IsDecayChain w p) (h0 : p 0 = Pi.single 0 1)
    (k : Fin (N + 1)) (hk : (k : ℕ) < N) :
    IntegrableOn (fun t => p t k) (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), p t k = (w k)⁻¹ := by
  have h0' : ∀ j, 0 ≤ p 0 j := fun j => by
    rw [h0, Pi.single_apply]
    split_ifs <;> norm_num
  have hkN : (k : ℕ) ≤ N := hk.le
  have hwk := h.rate_pos k hk
  have hstart : chainPartial p 0 k = 1 := by
    rw [chainPartial, sum_eq_single 0]
    · rw [dite_eq_left (Nat.succ_pos N), h0]
      exact Pi.single_eq_same (M := fun _ => ℝ) 0 1
    · intro j _ hj
      split_ifs with hj'
      · rw [h0, Pi.single_eq_of_ne]
        exact fun he => hj (congrArg Fin.val he)
      · rfl
    · simp
  have hlim : Tendsto (fun t => chainPartial p t k) atTop (𝓝 0) := by
    have := tendsto_finsetSum (range ((k : ℕ) + 1))
      (f := fun j t => if h : j < N + 1 then p t ⟨j, h⟩ else 0) (a := fun _ => (0 : ℝ))
      (x := atTop) fun j hj => by
        have hj' : j < N + 1 := by
          have := mem_range.1 hj
          omega
        simp only [dite_eq_left hj']
        exact h.tendsto_zero h0' ⟨j, hj'⟩ (by
          have := mem_range.1 hj
          change j < N
          omega)
    rwa [sum_const_zero] at this
  set g : ℝ → ℝ := fun t => -(chainPartial p t k) / w k with hg
  have hglim : Tendsto g atTop (𝓝 0) := by simpa [hg] using hlim.neg.div_const (w k)
  have hgd : ∀ t, 0 ≤ t → HasDerivWithinAt g (p t k) (Ici 0) t := fun t ht => by
    refine ((h.hasDerivWithinAt_partial ht k hkN).neg.div_const (w k)).congr_deriv ?_
    rw [neg_neg, mul_div_cancel_left₀ _ hwk.ne']
  have hcont := (hgd 0 le_rfl).continuousWithinAt
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (p t k) t := fun t ht =>
    (hgd t (le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ p t k := fun t ht => h.nonneg h0' (le_of_lt ht) k
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hd hpos hglim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hd hpos hglim]
  simp only [hg, hstart, zero_sub, neg_div, neg_neg, one_div]

/-- **The mean time until the end of the chain** is `∑_{k<N} 1/w_k`. -/
theorem IsDecayChain.integral_one_sub_last (h : IsDecayChain w p) (h0 : p 0 = Pi.single 0 1) :
    ∫ t in Ioi (0 : ℝ), (1 - p t (Fin.last N)) = ∑ k : Fin N, (w k.castSucc)⁻¹ := by
  have hsum : ∀ t ∈ Ioi (0 : ℝ), 1 - p t (Fin.last N) = ∑ k : Fin N, p t k.castSucc := by
    intro t ht
    have h1 := h.sum_eq (le_of_lt ht)
    rw [h0, Fintype.sum_pi_single', Fin.sum_univ_castSucc] at h1
    linarith
  rw [setIntegral_congr_fun measurableSet_Ioi hsum, integral_finsetSum
    (μ := volume.restrict (Ioi 0)) univ (f := fun (k : Fin N) t => p t k.castSucc)
    fun k _ => (h.integral_prob h0 k.castSucc k.2).1]
  exact sum_congr rfl fun k _ => (h.integral_prob h0 k.castSucc k.2).2

end PhysicsMath.Mathematics

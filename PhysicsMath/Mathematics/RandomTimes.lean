module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.Compact

/-!
# Sums over random finite sets of times

Let `S z` be a set of times that depends measurably on `z`, in the sense that the states `z` with
a time in a given interval form a measurable set. If there are finitely many times in every
bounded interval, then `z ↦ ∑_{s ∈ S z ∩ (a, b]} F (z, s)` is measurable. A continuous function
`f ≥ c` of the time reaches `c` in a compact interval if it comes close to `c` at rational times,
which gives the measurability of the times of contact. Pure mathematics; no physical assumption is
used.

## Main results
- `exists_eq_iff_forall_exists_lt`
- `measurable_tsum_times`
- `tsum_inter_Ioc_add`, `tsum_inter_Ioc_steps`, `tsum_inter_Ioi`: splitting a sum over times
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace PhysicsMath.Mathematics

variable {α : Type*} [MeasurableSpace α]

/-- A continuous function `f ≥ c` reaches `c` on the compact set `K` if and only if it comes
arbitrarily close to `c` on a dense subset. -/
theorem exists_eq_iff_forall_exists_lt {f : ℝ → ℝ} {K Q : Set ℝ} {c : ℝ} (hf : Continuous f)
    (hK : IsCompact K) (hQK : Q ⊆ K) (hKQ : K ⊆ closure Q) (hc : ∀ s ∈ K, c ≤ f s) :
    (∃ s ∈ K, f s = c) ↔ ∀ l : ℕ, ∃ q ∈ Q, f q < c + 1 / ((l : ℝ) + 1) := by
  constructor
  · rintro ⟨s, hs, hfs⟩ l
    have hpos : (0 : ℝ) < 1 / ((l : ℝ) + 1) := Nat.one_div_pos_of_nat
    have hopen : IsOpen {q | f q < c + 1 / ((l : ℝ) + 1)} := isOpen_lt hf continuous_const
    have hsm : s ∈ {q | f q < c + 1 / ((l : ℝ) + 1)} := by
      show f s < c + 1 / ((l : ℝ) + 1)
      rw [hfs]
      exact lt_add_of_pos_right c hpos
    obtain ⟨q, h1, h2⟩ := mem_closure_iff.1 (hKQ hs) _ hopen hsm
    exact ⟨q, h2, h1⟩
  · intro h
    obtain ⟨q, hq, -⟩ := h 0
    obtain ⟨s, hs, hmin⟩ := hK.exists_isMinOn ⟨q, hQK hq⟩ hf.continuousOn
    refine ⟨s, hs, le_antisymm ?_ (hc s hs)⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨l, hl⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    obtain ⟨q', hq', h'⟩ := h l
    have := isMinOn_iff.1 hmin q' (hQK hq')
    linarith

/-- The first time of the set in an interval depends measurably on `z`. -/
private theorem measurable_sInf_times {S : α → Set ℝ} (hfin : ∀ z a b, (S z ∩ Ioc a b).Finite)
    (hhit : ∀ a b, MeasurableSet {z | (S z ∩ Ioc a b).Nonempty}) (c d : ℝ) :
    Measurable fun z => sInf (S z ∩ Ioc c d) := by
  refine measurable_of_Iio fun e => ?_
  have h : (fun z => sInf (S z ∩ Ioc c d)) ⁻¹' Iio e
      = (⋃ m : ℕ, {z | (S z ∩ Ioc c (min d (e - 1 / ((m : ℝ) + 1)))).Nonempty})
        ∪ ({z | (S z ∩ Ioc c d).Nonempty}ᶜ ∩ {_z | (0 : ℝ) < e}) := by
    ext z
    by_cases hz : (S z ∩ Ioc c d).Nonempty
    swap
    · have h0 : S z ∩ Ioc c d = ∅ := not_nonempty_iff_eq_empty.1 hz
      have h1 : ∀ m : ℕ, ¬(S z ∩ Ioc c (min d (e - 1 / ((m : ℝ) + 1)))).Nonempty :=
        fun m ⟨s, hs⟩ => hz ⟨s, hs.1, hs.2.1, hs.2.2.trans (min_le_left _ _)⟩
      show sInf (S z ∩ Ioc c d) < e ↔ _
      rw [h0, Real.sInf_empty]
      constructor
      · exact fun h => Or.inr ⟨by rw [mem_compl_iff, mem_ofPred_eq, h0]; simp, h⟩
      · rintro (h | h)
        · obtain ⟨m, hm⟩ := mem_iUnion.1 h
          exact absurd hm (h1 m)
        · exact h.2
    have hmem := hz.csInf_mem (hfin z c d)
    simp only [mem_preimage, mem_Iio, mem_union, mem_iUnion, mem_ofPred_eq, mem_inter_iff,
      mem_compl_iff, hz, not_true, false_and, or_false]
    constructor
    · intro hlt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      exact ⟨m, _, hmem.1, hmem.2.1, le_min hmem.2.2 (by linarith)⟩
    · rintro ⟨m, s, hs, hcs, hsd⟩
      have h1 : sInf (S z ∩ Ioc c d) ≤ s :=
        csInf_le (hfin z c d).bddBelow ⟨hs, hcs, hsd.trans (min_le_left _ _)⟩
      have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
      have h3 := hsd.trans (min_le_right _ _)
      linarith
  rw [h]
  exact (MeasurableSet.iUnion fun m => hhit _ _).union ((hhit c d).compl.inter (.const _))

/-- **A sum over the times of a random set** that are in a bounded interval is measurable. -/
theorem measurable_tsum_times {S : α → Set ℝ} (hfin : ∀ z a b, (S z ∩ Ioc a b).Finite)
    (hhit : ∀ a b, MeasurableSet {z | (S z ∩ Ioc a b).Nonempty}) {F : α × ℝ → ℝ≥0∞}
    (hF : Measurable F) (a b : ℝ) :
    Measurable fun z => ∑' s : ↥(S z ∩ Ioc a b), F (z, s) := by
  classical
  -- the cells of the mesh `2⁻ⁿ`
  set l : ℕ → ℤ → ℝ := fun n k => max a ((k : ℝ) / 2 ^ n) with hl
  set r : ℕ → ℤ → ℝ := fun n k => min b (((k : ℝ) + 1) / 2 ^ n) with hr
  set G : ℕ → α → ℝ≥0∞ := fun n z => ∑' k : ℤ,
    {z | (S z ∩ Ioc (l n k) (r n k)).Nonempty}.indicator
      (fun z => F (z, sInf (S z ∩ Ioc (l n k) (r n k)))) z with hG
  have hGm : ∀ n, Measurable (G n) := fun n => by
    refine Measurable.tsum fun k => Measurable.indicator ?_ (hhit _ _)
    exact hF.comp (measurable_id.prodMk (measurable_sInf_times hfin hhit _ _))
  refine measurable_of_tendsto_metrizable hGm (tendsto_pi_nhds.2 fun z => ?_)
  refine tendsto_nhds_of_eventually_eq ?_
  set T := (hfin z a b).toFinset with hT
  have hmemT : ∀ s, s ∈ T ↔ s ∈ S z ∩ Ioc a b := fun s => Set.Finite.mem_toFinset _
  have hsum : ∑' s : ↥(S z ∩ Ioc a b), F (z, s) = ∑ s ∈ T, F (z, s) := by
    have e : S z ∩ Ioc a b = (T : Set ℝ) := (hfin z a b).coe_toFinset.symm
    rw [tsum_congr_set_coe (fun s => F (z, s)) e]
    exact Finset.tsum_subtype' T (fun s => F (z, s))
  rw [hsum]
  -- a mesh finer than the gaps between the times
  have hsep : ∀ᶠ n : ℕ in atTop, ∀ s ∈ T, ∀ t ∈ T, s ≠ t → (1 : ℝ) / 2 ^ n < |s - t| := by
    rw [eventually_all_finset]
    intro s _
    rw [eventually_all_finset]
    intro t _
    by_cases h : s = t
    · exact Eventually.of_forall fun n h' => absurd h h'
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / 2 ^ n) atTop (𝓝 0) := by
      simpa only [one_div, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    exact (h0.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 h))).mono fun n hn _ => hn
  refine hsep.mono fun n hn => ?_
  -- the cell of a time
  set κ : ℝ → ℤ := fun s => ⌈s * 2 ^ n⌉ - 1 with hκ
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hcell : ∀ (k : ℤ) (s : ℝ), s ∈ S z ∩ Ioc (l n k) (r n k) ↔ s ∈ T ∧ κ s = k := by
    intro k s
    have hk : κ s = k ↔ (k : ℝ) / 2 ^ n < s ∧ s ≤ ((k : ℝ) + 1) / 2 ^ n := by
      have e : κ s = k ↔ ⌈s * 2 ^ n⌉ = k + 1 := by
        simp only [hκ]
        omega
      rw [e, Int.ceil_eq_iff, div_lt_iff₀ h2, le_div_iff₀ h2]
      push_cast
      rw [add_sub_cancel_right]
    rw [hmemT, hk]
    simp only [hl, hr, mem_inter_iff, mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  have hinj : InjOn κ T := by
    intro s hs t ht h
    by_contra hne
    have h1 := ((hcell (κ s) s).2 ⟨hs, rfl⟩).2
    have h3 := ((hcell (κ s) t).2 ⟨ht, h.symm⟩).2
    have h4 : |s - t| ≤ 1 / 2 ^ n := by
      have e : ((κ s : ℝ) + 1) / 2 ^ n = (κ s : ℝ) / 2 ^ n + 1 / 2 ^ n := by ring
      have a1 : (κ s : ℝ) / 2 ^ n < s := (le_max_right _ _).trans_lt h1.1
      have a2 : s ≤ ((κ s : ℝ) + 1) / 2 ^ n := h1.2.trans (min_le_right _ _)
      have b1 : (κ s : ℝ) / 2 ^ n < t := (le_max_right _ _).trans_lt h3.1
      have b2 : t ≤ ((κ s : ℝ) + 1) / 2 ^ n := h3.2.trans (min_le_right _ _)
      rw [abs_le]
      constructor <;> linarith
    exact absurd (hn s hs t ht hne) (not_lt.2 h4)
  have hterm : ∀ s ∈ T, {z | (S z ∩ Ioc (l n (κ s)) (r n (κ s))).Nonempty}.indicator
      (fun z => F (z, sInf (S z ∩ Ioc (l n (κ s)) (r n (κ s))))) z = F (z, s) := by
    intro s hs
    have h1 : S z ∩ Ioc (l n (κ s)) (r n (κ s)) = {s} := by
      ext t
      rw [hcell, mem_singleton_iff]
      exact ⟨fun h => hinj h.1 hs h.2, fun h => by rw [h]; exact ⟨hs, rfl⟩⟩
    rw [indicator_of_mem (show z ∈ {z | (S z ∩ Ioc (l n (κ s)) (r n (κ s))).Nonempty} by
      simp [h1]), h1, csInf_singleton]
  have hGz : G n z = ∑ k ∈ T.image κ, {z | (S z ∩ Ioc (l n k) (r n k)).Nonempty}.indicator
      (fun z => F (z, sInf (S z ∩ Ioc (l n k) (r n k)))) z := by
    refine tsum_eq_sum fun k hk => indicator_of_notMem (fun h => hk ?_) _
    obtain ⟨s, hs⟩ := h
    rw [hcell] at hs
    exact Finset.mem_image.2 ⟨s, hs.1, hs.2⟩
  rw [hGz, Finset.sum_image hinj]
  exact Finset.sum_congr rfl hterm

/-! ## Splitting sums over times -/

variable {δ : ℝ}

/-- A sum over the times of an interval splits at every point. -/
theorem tsum_inter_Ioc_add (S : Set ℝ) (f : ℝ → ℝ≥0∞) {a b c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) :
    ∑' s : ↥(S ∩ Ioc a c), f s
      = (∑' s : ↥(S ∩ Ioc a b), f s) + ∑' s : ↥(S ∩ Ioc b c), f s := by
  have e : S ∩ Ioc a c = (S ∩ Ioc a b) ∪ (S ∩ Ioc b c) := by
    rw [← inter_union_distrib_left, Ioc_union_Ioc_eq_Ioc hab hbc]
  have hd : Disjoint (S ∩ Ioc a b) (S ∩ Ioc b c) :=
    (Ioc_disjoint_Ioc_of_le le_rfl).mono inter_subset_right inter_subset_right
  rw [tsum_congr_set_coe f e]
  exact tsum_union_of_disjoint hd

theorem tsum_inter_Ioc_steps (S : Set ℝ) (f : ℝ → ℝ≥0∞) (hδ : 0 ≤ δ) (n : ℕ) :
    ∑' s : ↥(S ∩ Ioc 0 (n * δ)), f s
      = ∑ k ∈ Finset.range n, ∑' s : ↥(S ∩ Ioc (k * δ) ((k + 1 : ℕ) * δ)), f s := by
  induction n with
  | zero =>
    have : S ∩ Ioc 0 (((0 : ℕ) : ℝ) * δ) = ∅ := by
      rw [Nat.cast_zero, zero_mul, Ioc_self, inter_empty]
    rw [tsum_congr_set_coe f this, tsum_empty, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    refine tsum_inter_Ioc_add S f (mul_nonneg n.cast_nonneg hδ) ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 n.le_succ) hδ

/-- A sum over at most one time. -/
theorem tsum_le_of_subsingleton {S : Set ℝ} {f : ℝ → ℝ≥0∞} {c : ℝ≥0∞}
    (h1 : ∀ s ∈ S, f s ≤ c) (h2 : S.Subsingleton) : ∑' s : S, f s ≤ c := by
  rcases S.eq_empty_or_nonempty with h | ⟨s, hs⟩
  · rw [tsum_congr_set_coe f h, tsum_empty]
    exact zero_le
  · rw [tsum_congr_set_coe f (h2.eq_singleton_of_mem hs), tsum_singleton]
    exact h1 s hs

/-- A sum over all positive times is a sum over unit intervals. -/
theorem tsum_inter_Ioi (S : Set ℝ) (f : ℝ → ℝ≥0∞) :
    ∑' s : ↥(S ∩ Ioi 0), f s = ∑' m : ℕ, ∑' s : ↥(S ∩ Ioc (m : ℝ) (m + 1)), f s := by
  have e : S ∩ Ioi 0 = ⋃ m : ℕ, S ∩ Ioc (m : ℝ) (m + 1) := by
    rw [← inter_iUnion]
    congr 1
    ext s
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro hs
      have h1 : 0 < ⌈s⌉₊ := Nat.ceil_pos.2 hs
      refine ⟨⌈s⌉₊ - 1, ?_, ?_⟩
      · exact Nat.lt_ceil.1 (by omega)
      · have e : ((⌈s⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈s⌉₊ : ℝ) := by
          rw [Nat.cast_sub h1]
          push_cast
          ring
        rw [e]
        exact Nat.le_ceil s
    · rintro ⟨m, h1, -⟩
      exact lt_of_le_of_lt m.cast_nonneg h1
  have hd : Pairwise (Function.onFun Disjoint fun m : ℕ => S ∩ Ioc (m : ℝ) (m + 1)) := by
    intro m n h
    have key : ∀ m n : ℕ, m < n → Disjoint (Ioc (m : ℝ) (m + 1)) (Ioc (n : ℝ) (n + 1)) :=
      fun m n h => Ioc_disjoint_Ioc_of_le (by exact_mod_cast Nat.succ_le_of_lt h)
    refine Disjoint.mono inter_subset_right inter_subset_right ?_
    exact h.lt_or_gt.elim (key m n) fun h => (key n m h).symm
  rw [tsum_congr_set_coe f e]
  exact tsum_iUnion_eq_tsum f (fun m : ℕ => S ∩ Ioc (m : ℝ) (m + 1)) hd

end PhysicsMath.Mathematics

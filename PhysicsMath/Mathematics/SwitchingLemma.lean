module

public import Mathlib.Algebra.Order.Sub.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Pi.Interval
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PhysicsMath.Mathematics.GriffithsInequalities

/-!
# Random currents and the switching lemma

A finite graph has vertices `V`, edges `E` with ends `ends : E → V × V` and couplings `J e ≥ 0`.
On its spins `σ : V → ℤˣ` consider the weight `exp (∑ e, J e σ_x σ_y)`. Expanding the exponential
of every edge gives the random current representation: a *current* `n : E → ℕ` has the weight
`∏ e, J e ^ n e / (n e)!`, its *sources* are the vertices of odd degree. The switching lemma moves
sources from one of two independent currents to the other.

This is combinatorics; no physical assumption is used. All sums over currents are taken in
`ℝ≥0∞`, so that they can be rearranged without conditions.

## Main definitions
- `edgeSet`, `sources`: the ends of an edge and the sources of a current
- `currentWeight`, `currentSum`, `pairSum`: weights and sums over one or two currents

## Main results
- `switching`: the switching lemma

## References
- M. Aizenman, *Geometric analysis of `φ⁴` fields and Ising models*, Commun. Math. Phys. **86**, 1
  (1982)
- H. Duminil-Copin, *Lectures on the Ising and Potts models on the hypercubic lattice*,
  arXiv:1707.00520
-/

@[expose] public section

open Finset Real
open scoped ENNReal NNReal symmDiff

namespace PhysicsMath.Mathematics

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (ends : E → V × V)

/-! ### Products of spins -/

theorem setChar_eq_prod_ite (A : Finset V) (σ : V → ℤˣ) :
    setChar A σ = ∏ v, if v ∈ A then σ v else 1 := by
  rw [setChar_apply, prod_ite_mem, univ_inter]

omit [Fintype V] in
theorem setChar_mul (A B : Finset V) : setChar A * setChar B = setChar (A ∆ B) := by
  refine MonoidHom.ext fun σ => ?_
  rw [MonoidHom.mul_apply, setChar_apply, setChar_apply, setChar_apply, ← prod_union_inter,
    ← prod_sdiff inter_subset_union, mul_assoc, Int.units_mul_self, mul_one,
    symmDiff_eq_sup_sdiff_inf]

/-- The sum of a product of spins over all configurations vanishes unless the product is empty. -/
theorem sum_signValue_setChar (A : Finset V) :
    ∑ σ : V → ℤˣ, signValue (setChar A σ)
      = if A = ∅ then (Fintype.card (V → ℤˣ) : ℝ) else 0 := by
  split_ifs with h
  · subst h
    simp [setChar]
  obtain ⟨v, hv⟩ := ne_empty_iff_nonempty.mp h
  have hflip : setChar A (Pi.mulSingle v (-1)) = -1 := by
    rw [setChar_apply, prod_eq_single_of_mem v hv fun w _ hw => Pi.mulSingle_eq_of_ne hw _,
      Pi.mulSingle_eq_same]
  have h' : ∑ σ : V → ℤˣ, signValue (setChar A σ)
      = -∑ σ : V → ℤˣ, signValue (setChar A σ) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft (Pi.mulSingle v (-1) : V → ℤˣ))]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun σ _ => ?_
    rw [Equiv.coe_mulLeft, map_mul, hflip, neg_one_mul, signValue_neg]
  linarith

/-! ### Currents and their sources -/

/-- The set of ends of an edge; it is empty for a loop. -/
def edgeSet (e : E) : Finset V := {(ends e).1} ∆ {(ends e).2}

/-- The **sources** of a current: the vertices of odd degree. -/
def sources (n : E → ℕ) : Finset V :=
  univ.filter fun v => Odd (∑ e, if v ∈ edgeSet ends e then n e else 0)

omit [DecidableEq E] [Fintype V] in
theorem mem_sources [Fintype V] {n : E → ℕ} {v : V} :
    v ∈ sources ends n ↔ Odd (∑ e, if v ∈ edgeSet ends e then n e else 0) := by
  simp [sources]

omit [DecidableEq E] in
@[simp] theorem sources_zero : sources ends (0 : E → ℕ) = ∅ := by
  ext v; simp [mem_sources]

omit [DecidableEq E] in
theorem sources_add (n m : E → ℕ) : sources ends (n + m) = sources ends n ∆ sources ends m := by
  ext v
  have h : (∑ e, if v ∈ edgeSet ends e then (n + m) e else 0)
      = (∑ e, if v ∈ edgeSet ends e then n e else 0)
        + ∑ e, if v ∈ edgeSet ends e then m e else 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun e _ => by split <;> simp
  rw [mem_symmDiff, mem_sources, mem_sources, mem_sources, h, Nat.odd_add,
    ← Nat.not_odd_iff_even]
  tauto

omit [DecidableEq E] in
/-- The product of the spins at the sources is the product over the edges, with multiplicity, of
the products of the spins at their ends. -/
theorem setChar_sources (n : E → ℕ) (σ : V → ℤˣ) :
    setChar (sources ends n) σ = ∏ e, setChar (edgeSet ends e) σ ^ n e := by
  have h : ∀ e, setChar (edgeSet ends e) σ ^ n e
      = ∏ v, σ v ^ (if v ∈ edgeSet ends e then n e else 0) := fun e => by
    rw [setChar_eq_prod_ite, ← prod_pow]
    exact prod_congr rfl fun v _ => by split <;> simp
  rw [prod_congr rfl fun e _ => h e, prod_comm, setChar_eq_prod_ite]
  refine prod_congr rfl fun v _ => ?_
  rw [prod_pow_eq_pow_sum]
  rcases Int.units_eq_one_or (σ v) with hv | hv
  · simp [hv]
  · rw [hv]
    split_ifs with hs
    · exact ((mem_sources ends).mp hs).neg_one_pow.symm
    · exact (Nat.not_odd_iff_even.mp (mt (mem_sources ends).mpr hs)).neg_one_pow.symm

/-! ### Weights and sums over currents -/

/-- The weight `∏ e, J e ^ n e / (n e)!` of the current `n`. -/
noncomputable def currentWeight (J : E → ℝ≥0) (n : E → ℕ) : ℝ≥0∞ :=
  ∏ e, (J e : ℝ≥0∞) ^ n e / (n e).factorial

/-- The sum `Z_A` of the weights of the currents with sources `A`. -/
noncomputable def currentSum (J : E → ℝ≥0) (A : Finset V) : ℝ≥0∞ :=
  ∑' n : E → ℕ, if sources ends n = A then currentWeight J n else 0

/-- The sum over pairs of currents with sources `A` and `B` of a function of their sum. -/
noncomputable def pairSum (J J' : E → ℝ≥0) (A B : Finset V) (G : (E → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' p : (E → ℕ) × (E → ℕ), if sources ends p.1 = A ∧ sources ends p.2 = B then
    currentWeight J p.1 * currentWeight J' p.2 * G (p.1 + p.2) else 0

omit [Fintype V] [DecidableEq V] in
/-- The couplings of the edges in `F`, and zero elsewhere. -/
def restrictCoupling (F : Finset E) (J : E → ℝ≥0) : E → ℝ≥0 := fun e => if e ∈ F then J e else 0

omit [DecidableEq E] in
theorem pairSum_one (J J' : E → ℝ≥0) (A B : Finset V) :
    pairSum ends J J' A B (fun _ => 1) = currentSum ends J A * currentSum ends J' B := by
  rw [currentSum, currentSum, ← ENNReal.tsum_mul_right, pairSum, tsum_prod']
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun m => ?_
  by_cases h1 : sources ends n = A <;> by_cases h2 : sources ends m = B <;> simp [h1, h2]

omit [DecidableEq E] in
theorem pairSum_mono (J J' : E → ℝ≥0) (A B : Finset V) {G H : (E → ℕ) → ℝ≥0∞}
    (h : ∀ N, sources ends N = A ∆ B → G N ≤ H N) :
    pairSum ends J J' A B G ≤ pairSum ends J J' A B H := by
  refine tsum_le_tsum fun p => ?_
  split_ifs with hp
  · exact mul_le_mul_right (h _ (by rw [sources_add, hp.1, hp.2])) _
  · exact le_rfl

omit [DecidableEq E] in
theorem pairSum_congr (J J' : E → ℝ≥0) (A B : Finset V) {G H : (E → ℕ) → ℝ≥0∞}
    (h : ∀ N, sources ends N = A ∆ B → G N = H N) :
    pairSum ends J J' A B G = pairSum ends J J' A B H :=
  le_antisymm (pairSum_mono ends J J' A B fun N hN => (h N hN).le)
    (pairSum_mono ends J J' A B fun N hN => (h N hN).ge)

omit [DecidableEq E] in
theorem pairSum_add (J J' : E → ℝ≥0) (A B : Finset V) (G H : (E → ℕ) → ℝ≥0∞) :
    pairSum ends J J' A B (fun N => G N + H N)
      = pairSum ends J J' A B G + pairSum ends J J' A B H := by
  rw [pairSum, pairSum, pairSum, ← tsum_add]
  refine tsum_congr fun p => ?_
  split <;> simp [mul_add]

omit [DecidableEq E] in
theorem pairSum_finsetSum {ι : Type*} (s : Finset ι) (J J' : E → ℝ≥0) (A B : Finset V)
    (G : ι → (E → ℕ) → ℝ≥0∞) :
    pairSum ends J J' A B (fun N => ∑ i ∈ s, G i N) = ∑ i ∈ s, pairSum ends J J' A B (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairSum]
  | insert a s ha ih => simp only [sum_insert ha, pairSum_add, ih]

/-! ### The switching lemma -/

/-- Some current below `N`, carried by the edges in `F`, has the sources `B`. -/
def Sourced (F : Finset E) (N : E → ℕ) (B : Finset V) : Prop :=
  ∃ m ≤ N, (∀ e, m e ≠ 0 → e ∈ F) ∧ sources ends m = B

/-- The labelled copies of the edges of the current `N` that belong to `F`. -/
private def copies (F : Finset E) (N : E → ℕ) : Finset (Σ _ : E, ℕ) :=
  F.sigma fun e => range (N e)

/-- The current formed by a set of labelled edges. -/
private def countCurrent (T : Finset (Σ _ : E, ℕ)) (e : E) : ℕ :=
  (T.filter fun p => p.1 = e).card

omit [Fintype E] in
private theorem countCurrent_symmDiff_parity (T U : Finset (Σ _ : E, ℕ)) (e : E) :
    countCurrent (T ∆ U) e + 2 * countCurrent (T ∩ U) e
      = countCurrent T e + countCurrent U e := by
  simp only [countCurrent]
  have h1 : (T ∆ U).filter (fun p => p.1 = e)
      = (T.filter fun p => p.1 = e) ∆ (U.filter fun p => p.1 = e) := by
    ext p; simp only [mem_filter, mem_symmDiff]; tauto
  have h2 : (T ∩ U).filter (fun p => p.1 = e)
      = (T.filter fun p => p.1 = e) ∩ (U.filter fun p => p.1 = e) := by
    ext p; simp only [mem_filter, mem_inter]; tauto
  rw [h1, h2]
  set a := T.filter fun p => p.1 = e
  set b := U.filter fun p => p.1 = e
  have h3 : (a ∆ b).card + (a ∩ b).card = (a ∪ b).card := by
    rw [← card_union_of_disjoint (disjoint_symmDiff_inf a b)]
    exact congrArg _ (symmDiff_sup_inf a b)
  have h4 := card_union_add_card_inter a b
  lia

omit [DecidableEq E] in
private theorem sources_countCurrent_symmDiff [DecidableEq E] (T U : Finset (Σ _ : E, ℕ)) :
    sources ends (countCurrent (T ∆ U))
      = sources ends (countCurrent T) ∆ sources ends (countCurrent U) := by
  rw [← sources_add]
  have h : countCurrent T + countCurrent U
      = countCurrent (T ∆ U) + (countCurrent (T ∩ U) + countCurrent (T ∩ U)) := by
    funext e
    have := countCurrent_symmDiff_parity T U e
    simp only [Pi.add_apply]; lia
  rw [h, sources_add, sources_add, symmDiff_self, symmDiff_bot]

/-- Summing over the currents below `N` with their binomial multiplicities is summing over the
sets of labelled edges. -/
private theorem sum_powerset_copies (F : Finset E) (N : E → ℕ) (f : (E → ℕ) → ℝ≥0∞) :
    ∑ T ∈ (copies F N).powerset, f (countCurrent T)
      = ∑ k ∈ Fintype.piFinset (fun e => range ((if e ∈ F then N e else 0) + 1)),
          (∏ e, ((if e ∈ F then N e else 0).choose (k e) : ℝ≥0∞)) * f k := by
  set t : E → Finset ℕ := fun e => range (if e ∈ F then N e else 0) with ht
  have hmem : ∀ T ∈ (copies F N).powerset, ∀ p ∈ T, p.2 ∈ t p.1 := fun T hT p hp => by
    have := mem_sigma.mp (mem_powerset.mp hT hp)
    simpa [ht, this.1] using this.2
  have h1 : ∑ T ∈ (copies F N).powerset, f (countCurrent T)
      = ∑ q ∈ Fintype.piFinset (fun e => (t e).powerset), f fun e => (q e).card := by
    refine sum_bij' (fun T _ e => (t e).filter fun i => (⟨e, i⟩ : Σ _ : E, ℕ) ∈ T)
      (fun q _ => univ.sigma q) (fun T _ => ?_) (fun q hq => ?_) (fun T hT => ?_)
      (fun q hq => ?_) (fun T hT => ?_)
    · exact Fintype.mem_piFinset.mpr fun e => mem_powerset.mpr (filter_subset _ _)
    · refine mem_powerset.mpr fun p hp => ?_
      have := mem_powerset.mp (Fintype.mem_piFinset.mp hq p.1) (mem_sigma.mp hp).2
      by_cases hF : p.1 ∈ F
      · exact mem_sigma.mpr ⟨hF, by simpa [ht, hF] using this⟩
      · simp [ht, hF] at this
    · ext ⟨e, i⟩
      simp only [mem_sigma, mem_univ, true_and, mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hmem T hT _ h, h⟩⟩
    · funext e
      ext i
      simp only [mem_filter, mem_sigma, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨mem_powerset.mp (Fintype.mem_piFinset.mp hq e) h, h⟩⟩
    · congr 1
      funext e
      refine card_nbij (fun p => p.2) (fun p hp => ?_) (fun p hp p' hp' h => ?_) fun i hi => ?_
      · rw [mem_coe, mem_filter] at hp
        obtain ⟨hp, rfl⟩ := hp
        exact mem_filter.mpr ⟨hmem T hT _ hp, hp⟩
      · rw [mem_coe, mem_filter] at hp hp'
        obtain ⟨a, i⟩ := p
        obtain ⟨a', i'⟩ := p'
        obtain rfl : a = a' := hp.2.trans hp'.2.symm
        obtain rfl : i = i' := h
        rfl
      · exact ⟨⟨e, i⟩, mem_filter.mpr ⟨(mem_filter.mp hi).2, rfl⟩, rfl⟩
  rw [h1, ← sum_fiberwise_of_maps_to
    (t := Fintype.piFinset fun e => range ((if e ∈ F then N e else 0) + 1))
    (g := fun q e => (q e).card)]
  · refine sum_congr rfl fun k _ => ?_
    have hfib : (Fintype.piFinset fun e => (t e).powerset).filter
          (fun q => (fun e => (q e).card) = k)
        = Fintype.piFinset fun e => (t e).powersetCard (k e) := by
      ext q
      simp only [mem_filter, Fintype.mem_piFinset, mem_powerset, mem_powersetCard,
        funext_iff, forall_and]
    rw [hfib, sum_congr rfl (g := fun _ => f k), sum_const, Fintype.card_piFinset, nsmul_eq_mul,
      Nat.cast_prod]
    · exact congrArg (· * f k) (prod_congr rfl fun e _ => by rw [card_powersetCard, ht, card_range])
    · intro q hq
      exact congrArg f (funext fun e => (mem_powersetCard.mp (Fintype.mem_piFinset.mp hq e)).2)
  · intro q hq
    refine Fintype.mem_piFinset.mpr fun e => mem_range.mpr (Nat.lt_succ_of_le ?_)
    refine (card_le_card (mem_powerset.mp (Fintype.mem_piFinset.mp hq e))).trans_eq ?_
    rw [ht, card_range]

private theorem sourced_iff_exists_copies (F : Finset E) (N : E → ℕ) (B : Finset V) :
    Sourced ends F N B ↔ ∃ T ⊆ copies F N, sources ends (countCurrent T) = B := by
  have hcount : ∀ m : E → ℕ, countCurrent (univ.sigma fun e => range (m e)) = m := fun m => by
    funext e
    rw [countCurrent]
    refine (card_nbij (t := range (m e)) (fun p => p.2) (fun p hp => ?_) (fun p hp p' hp' h => ?_)
      fun i hi => ?_).trans (card_range _)
    · rw [mem_coe, mem_filter, mem_sigma] at hp
      exact hp.2 ▸ hp.1.2
    · rw [mem_coe, mem_filter] at hp hp'
      obtain ⟨a, i⟩ := p
      obtain ⟨a', i'⟩ := p'
      obtain rfl : a = a' := hp.2.trans hp'.2.symm
      obtain rfl : i = i' := h
      rfl
    · exact ⟨⟨e, i⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_univ _, hi⟩, rfl⟩, rfl⟩
  constructor
  · rintro ⟨m, hm, hF, hs⟩
    refine ⟨univ.sigma fun e => range (m e), fun p hp => ?_, by rw [hcount, hs]⟩
    have hp' := mem_range.mp (mem_sigma.mp hp).2
    exact mem_sigma.mpr ⟨hF _ (by lia), mem_range.mpr (hp'.trans_le (hm _))⟩
  · rintro ⟨T, hT, hs⟩
    have hsub : ∀ e, (T.filter fun p => p.1 = e).image (fun p => p.2)
        ⊆ if e ∈ F then range (N e) else ∅ := fun e i hi => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
      rw [mem_filter] at hp
      obtain ⟨hp, rfl⟩ := hp
      have := mem_sigma.mp (hT hp)
      rw [ite_eq_left this.1]
      exact this.2
    have hcard : ∀ e, countCurrent T e
        = ((T.filter fun p => p.1 = e).image fun p => p.2).card := fun e => by
      refine (card_image_of_injOn fun p hp p' hp' h => ?_).symm
      rw [mem_coe, mem_filter] at hp hp'
      obtain ⟨a, i⟩ := p
      obtain ⟨a', i'⟩ := p'
      obtain rfl : a = a' := hp.2.trans hp'.2.symm
      obtain rfl : i = i' := h
      rfl
    refine ⟨countCurrent T, fun e => ?_, fun e he => ?_, hs⟩
    · rw [hcard]
      refine (card_le_card (hsub e)).trans ?_
      split <;> simp
    · by_contra hF
      refine he ?_
      have h := hsub e
      rw [ite_eq_right hF, subset_empty] at h
      rw [hcard, h, card_empty]

/-- Among the subsets of a set of labelled edges, those with sources `B` are as many as those
without sources, unless there is none. -/
private theorem sum_sources_eq (F : Finset E) (N : E → ℕ) (B : Finset V)
    [Decidable (Sourced ends F N B)] :
    ∑ T ∈ (copies F N).powerset,
        (if sources ends (countCurrent T) = B then (1 : ℝ≥0∞) else 0)
      = (if Sourced ends F N B then 1 else 0)
        * ∑ T ∈ (copies F N).powerset,
            (if sources ends (countCurrent T) = ∅ then (1 : ℝ≥0∞) else 0) := by
  split_ifs with h
  swap
  · rw [zero_mul]
    refine sum_eq_zero fun T hT => ite_eq_right fun hs => h ?_
    exact (sourced_iff_exists_copies ends F N B).mpr ⟨T, mem_powerset.mp hT, hs⟩
  rw [one_mul]
  obtain ⟨T₀, hT₀, hs₀⟩ := (sourced_iff_exists_copies ends F N B).mp h
  have hmem : ∀ T ∈ (copies F N).powerset, T ∆ T₀ ∈ (copies F N).powerset := fun T hT =>
    mem_powerset.mpr (symmDiff_le_sup.trans (sup_le (mem_powerset.mp hT) hT₀))
  refine sum_nbij' (· ∆ T₀) (· ∆ T₀) hmem hmem (fun T _ => symmDiff_symmDiff_cancel_right _ _)
    (fun T _ => symmDiff_symmDiff_cancel_right _ _) fun T _ => ?_
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  rw [sources_countCurrent_symmDiff, hs₀, ← bot_eq_empty, symmDiff_eq_bot]

private theorem currentWeight_mul (F : Finset E) (J : E → ℝ≥0) (N k : E → ℕ) (hk : k ≤ N) :
    currentWeight J (N - k) * currentWeight (restrictCoupling F J) k
      = currentWeight J N * ∏ e, ((if e ∈ F then N e else 0).choose (k e) : ℝ≥0∞) := by
  simp only [currentWeight, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  unfold restrictCoupling
  by_cases he : e ∈ F
  swap
  · rw [ite_eq_right he, ite_eq_right he]
    rcases eq_or_ne (k e) 0 with h | h
    · simp [h]
    · simp [h, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero h)]
  rw [ite_eq_left he, ite_eq_left he, Pi.sub_apply]
  have h := Nat.choose_mul_factorial_mul_factorial (hk e)
  have hfac : ∀ m : ℕ, (m.factorial : ℝ≥0∞) ≠ 0 := fun m => by
    exact_mod_cast m.factorial_ne_zero
  have htop : ∀ m : ℕ, (m.factorial : ℝ≥0∞) ≠ ⊤ := fun m => ENNReal.natCast_ne_top _
  have hN : ((N e).factorial : ℝ≥0∞)
      = (N e).choose (k e) * (k e).factorial * (N e - k e).factorial := by exact_mod_cast h.symm
  have hc : ((N e).choose (k e) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (hk e)).ne'
  have hpow : (J e : ℝ≥0∞) ^ N e = (J e : ℝ≥0∞) ^ (N e - k e) * (J e : ℝ≥0∞) ^ k e := by
    rw [← pow_add, Nat.sub_add_cancel (hk e)]
  rw [hN, hpow]
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (.inl (mul_ne_zero hc (hfac _))) (.inr (hfac _)),
    ENNReal.mul_inv (.inl hc) (.inr (hfac _))]
  have hcc : ((N e).choose (k e) : ℝ≥0∞)⁻¹ * (N e).choose (k e) = 1 :=
    ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _)
  calc _ = (J e : ℝ≥0∞) ^ (N e - k e) * (J e : ℝ≥0∞) ^ k e * ((k e).factorial : ℝ≥0∞)⁻¹
          * ((N e - k e).factorial : ℝ≥0∞)⁻¹ * 1 := by ring
    _ = _ := by rw [← hcc]; ring

/-- A sum over pairs of currents as a sum over their sum and the second one. -/
private theorem tsum_pairs (f : (E → ℕ) → (E → ℕ) → ℝ≥0∞) :
    ∑' p : (E → ℕ) × (E → ℕ), f p.1 p.2 = ∑' N : E → ℕ, ∑ k ∈ Iic N, f (N - k) k := by
  have h : ∀ N : E → ℕ, ∑ k ∈ Iic N, f (N - k) k
      = ∑' k : E → ℕ, if k ≤ N then f (N - k) k else 0 := fun N => by
    rw [tsum_eq_sum (s := Iic N) fun k hk => ite_eq_right (mt mem_Iic.mpr hk)]
    exact sum_congr rfl fun k hk => (ite_eq_left (mem_Iic.mp hk)).symm
  simp only [h]
  rw [tsum_comm, tsum_prod', tsum_comm]
  refine tsum_congr fun k => ?_
  have hinj : Function.Injective fun n : E → ℕ => n + k := add_left_injective k
  symm
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun n => ?_
    rw [ite_eq_left le_add_self, add_tsub_cancel_right]
  · intro N hN
    have hk : k ≤ N := by
      by_contra hk
      exact hN (ite_eq_right hk)
    exact ⟨N - k, tsub_add_cancel_of_le hk⟩

private theorem pairSum_restrict (F : Finset E) (J : E → ℝ≥0) (A B : Finset V)
    (G : (E → ℕ) → ℝ≥0∞) :
    pairSum ends J (restrictCoupling F J) A B G
      = ∑' N, (if sources ends N = A ∆ B then currentWeight J N * G N else 0)
          * ∑ T ∈ (copies F N).powerset,
              (if sources ends (countCurrent T) = B then 1 else 0) := by
  rw [pairSum, tsum_pairs fun n k => if sources ends n = A ∧ sources ends k = B then
    currentWeight J n * currentWeight (restrictCoupling F J) k * G (n + k) else 0]
  refine tsum_congr fun N => ?_
  rw [sum_powerset_copies F N fun k => if sources ends k = B then 1 else 0, mul_sum]
  have hsub : (Fintype.piFinset fun e => range ((if e ∈ F then N e else 0) + 1)) ⊆ Iic N := by
    intro k hk
    refine mem_Iic.mpr fun e => ?_
    have := mem_range.mp (Fintype.mem_piFinset.mp hk e)
    split at this <;> lia
  have hterm : ∀ k ∈ Iic N,
      (if sources ends (N - k) = A ∧ sources ends k = B then
        currentWeight J (N - k) * currentWeight (restrictCoupling F J) k * G (N - k + k) else 0)
        = (if sources ends N = A ∆ B then currentWeight J N * G N else 0)
          * ((∏ e, ((if e ∈ F then N e else 0).choose (k e) : ℝ≥0∞))
            * if sources ends k = B then 1 else 0) := by
    intro k hk
    have hk := mem_Iic.mp hk
    have hN : N - k + k = N := tsub_add_cancel_of_le hk
    have hs : sources ends N = sources ends (N - k) ∆ sources ends k := by
      rw [← sources_add, hN]
    have hiff : sources ends (N - k) = A ∧ sources ends k = B
        ↔ sources ends N = A ∆ B ∧ sources ends k = B := by
      refine and_congr_left fun h => ?_
      rw [hs, h]
      exact (symmDiff_left_inj).symm
    rw [currentWeight_mul F J N k hk, hN,
      ite_congr (propext hiff) (fun _ => rfl) fun _ => rfl]
    by_cases h1 : sources ends N = A ∆ B <;> by_cases h2 : sources ends k = B
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2]; ring
    · rw [ite_eq_right fun h => h2 h.2, ite_eq_right h2, mul_zero, mul_zero]
    · rw [ite_eq_right fun h => h1 h.1, ite_eq_right h1, zero_mul]
    · rw [ite_eq_right fun h => h1 h.1, ite_eq_right h1, zero_mul]
  rw [sum_congr rfl hterm]
  refine (sum_subset hsub fun k hk hk' => ?_).symm
  obtain ⟨e, he⟩ : ∃ e, (if e ∈ F then N e else 0) < k e := by
    by_contra h
    push Not at h
    exact hk' (Fintype.mem_piFinset.mpr fun e => mem_range.mpr (Nat.lt_succ_of_le (h e)))
  rw [prod_eq_zero (mem_univ e) (by rw [Nat.choose_eq_zero_of_lt he, Nat.cast_zero]), zero_mul,
    mul_zero]

open Classical in
/-- **The switching lemma.** The second current is carried by the edges in `F`. Its sources `B` can
be moved to the first current, at the price of requiring that the sum of the currents contains a
current with sources `B`, carried by `F`. -/
theorem switching (F : Finset E) (J : E → ℝ≥0) (A B : Finset V) (G : (E → ℕ) → ℝ≥0∞) :
    pairSum ends J (restrictCoupling F J) A B G
      = pairSum ends J (restrictCoupling F J) (A ∆ B) ∅
          (fun N => if Sourced ends F N B then G N else 0) := by
  rw [pairSum_restrict, pairSum_restrict]
  refine tsum_congr fun N => ?_
  rw [sum_sources_eq ends F N B, ← bot_eq_empty, symmDiff_bot]
  split_ifs <;> simp

end PhysicsMath.Mathematics

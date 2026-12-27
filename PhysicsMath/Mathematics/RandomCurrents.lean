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
`∏ e, J e ^ n e / (n e)!`, its *sources* are the vertices of odd degree, and the correlation
`⟨σ_A⟩` is the quotient of the sums of the weights of the currents with sources `A` and with no
sources. The switching lemma moves sources from one of two independent currents to the other.

This is combinatorics; no physical assumption is used. All sums over currents are taken in
`ℝ≥0∞`, so that they can be rearranged without conditions.

## Main definitions
- `edgeSet`, `sources`: the ends of an edge and the sources of a current
- `currentWeight`, `currentSum`, `pairSum`: weights and sums over one or two currents
- `Connected`: two vertices are joined by edges that carry current
- `currentCorr`: the correlation `⟨σ_A⟩`

## Main results
- `currentSum_eq_currentCorr`: `Z_A = ⟨σ_A⟩ Z_∅`
- `switching`: the switching lemma
- `sourced_iff_connected`: a subcurrent with sources `{a} ∆ {b}` exists iff `a` and `b` are
  connected
- `pairSum_cluster`: the sum over two currents with a given cluster factorizes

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

/-- The product `σ_A` of the spins in `A`, as a character of the spin configurations. -/
def setChar (A : Finset V) : (V → ℤˣ) →* ℤˣ :=
  ∏ v ∈ A, Pi.evalMonoidHom (fun _ : V => ℤˣ) v

omit [Fintype V] [DecidableEq V] in
theorem setChar_apply (A : Finset V) (σ : V → ℤˣ) : setChar A σ = ∏ v ∈ A, σ v := by
  simp [setChar, MonoidHom.finsetProd_apply]

omit [Fintype V] in
theorem setChar_eq_prod_ite [Fintype V] (A : Finset V) (σ : V → ℤˣ) :
    setChar A σ = ∏ v, if v ∈ A then σ v else 1 := by
  rw [setChar_apply, prod_ite_mem, univ_inter]

theorem setChar_mul (A B : Finset V) : setChar A * setChar B = setChar (A ∆ B) := by
  refine MonoidHom.ext fun σ => ?_
  simp only [MonoidHom.mul_apply, setChar_eq_prod_ite, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  by_cases hA : v ∈ A <;> by_cases hB : v ∈ B <;> simp [mem_symmDiff, hA, hB, Int.units_mul_self]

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

/-! ### Connectivity -/

/-- Some edge of `F` that carries current joins `u` and `v`. -/
def CurrentAdj (F : Finset E) (n : E → ℕ) (u v : V) : Prop :=
  ∃ e ∈ F, n e ≠ 0 ∧ (ends e = (u, v) ∨ ends e = (v, u))

/-- `u` and `v` are joined by edges of `F` that carry current. -/
def Connected (F : Finset E) (n : E → ℕ) : V → V → Prop :=
  Relation.ReflTransGen (CurrentAdj ends F n)

variable {ends}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem Connected.symm {F : Finset E} {n : E → ℕ} {u v : V} (h : Connected ends F n u v) :
    Connected ends F n v u :=
  Std.Symm.symm (r := Relation.ReflTransGen (CurrentAdj ends F n))
    (self := @Relation.ReflTransGen.stdSymm _ _ ⟨fun _ _ ⟨e, he, hn, h⟩ => ⟨e, he, hn, h.symm⟩⟩)
    _ _ h

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem Connected.trans {F : Finset E} {n : E → ℕ} {u v w : V} (h : Connected ends F n u v)
    (h' : Connected ends F n v w) : Connected ends F n u w :=
  Relation.ReflTransGen.trans h h'

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem Connected.mono {F F' : Finset E} {n n' : E → ℕ} (hF : F ⊆ F')
    (hn : ∀ e ∈ F, n e ≠ 0 → n' e ≠ 0) {u v : V} (h : Connected ends F n u v) :
    Connected ends F' n' u v :=
  Relation.ReflTransGen.mono
    (show CurrentAdj ends F n ≤ CurrentAdj ends F' n' from
      fun _ _ ⟨e, he, h0, h⟩ => ⟨e, hF he, hn e he h0, h⟩) _ _ h

omit [DecidableEq E] in
/-- A current has an even number of sources in every set of vertices that no current leaves. -/
theorem even_card_sources_inter {n : E → ℕ} {C : Finset V}
    (hC : ∀ e, n e ≠ 0 → ((ends e).1 ∈ C ↔ (ends e).2 ∈ C)) :
    Even (sources ends n ∩ C).card := by
  have heven : Even (∑ v ∈ C, ∑ e, if v ∈ edgeSet ends e then n e else 0) := by
    rw [sum_comm]
    refine even_sum _ fun e _ => ?_
    rw [sum_ite_mem, sum_const, smul_eq_mul]
    rcases eq_or_ne (n e) 0 with h0 | h0
    · simp [h0]
    refine Even.mul_right ?_ _
    have h := hC e h0
    by_cases hxy : (ends e).1 = (ends e).2
    · simp [edgeSet, hxy, symmDiff_self]
    have hset : edgeSet ends e = {(ends e).1, (ends e).2} := by
      ext v
      simp only [edgeSet, mem_symmDiff, mem_singleton, mem_insert]
      grind
    by_cases hx : (ends e).1 ∈ C
    · have : C ∩ edgeSet ends e = {(ends e).1, (ends e).2} := by
        rw [hset, inter_eq_right]
        simp [insert_subset_iff, hx, h.mp hx]
      rw [this, card_pair hxy]
      exact even_two
    · have : C ∩ edgeSet ends e = ∅ := by
        rw [hset]
        ext v
        simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
        rintro hv (rfl | rfl)
        exacts [hx hv, hx (h.mpr hv)]
      simp [this]
  rw [even_sum_iff_even_card_odd] at heven
  refine (congrArg Even (congrArg card ?_)).mp heven
  ext v
  simp only [mem_filter, mem_inter, mem_sources, and_comm]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem connected_of_adj_closed [Fintype V] (n : E → ℕ) (u : V)
    [DecidablePred (Connected ends univ n u)] (e : E) (h : n e ≠ 0) :
    (ends e).1 ∈ univ.filter (Connected ends univ n u)
      ↔ (ends e).2 ∈ univ.filter (Connected ends univ n u) := by
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun hu => hu.tail ⟨e, mem_univ _, h, .inl rfl⟩,
    fun hv => hv.tail ⟨e, mem_univ _, h, .inr rfl⟩⟩

omit [DecidableEq E] in
/-- A current has an even number of sources in the cluster of any vertex. -/
theorem even_card_sources_cluster (n : E → ℕ) (u : V) [DecidablePred (Connected ends univ n u)] :
    Even (sources ends n ∩ univ.filter (Connected ends univ n u)).card :=
  even_card_sources_inter (connected_of_adj_closed n u)

/-- **A current with sources `{a} ∆ {b}` lies below `N` iff `a` and `b` are connected.** -/
theorem sourced_iff_connected (F : Finset E) (N : E → ℕ) (a b : V) :
    Sourced ends F N ({a} ∆ {b}) ↔ Connected ends F N a b := by
  classical
  constructor
  · rintro ⟨m, hm, hF, hs⟩
    rcases eq_or_ne a b with rfl | hab
    · exact .refl
    suffices Connected ends univ m a b by
      have h' : Connected ends F m a b := by
        have hle : CurrentAdj ends univ m ≤ CurrentAdj ends F m :=
          fun _ _ ⟨e, _, h0, h⟩ => ⟨e, hF e h0, h0, h⟩
        exact Relation.ReflTransGen.mono hle _ _ this
      exact h'.mono subset_rfl fun e _ h0 => by have := hm e; lia
    by_contra hcon
    have h := even_card_sources_cluster (ends := ends) m a
    have : sources ends m ∩ univ.filter (Connected ends univ m a) = {a} := by
      rw [hs]
      ext v
      simp only [mem_inter, mem_symmDiff, mem_singleton, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨rfl, -⟩ | ⟨rfl, -⟩, hv⟩
        exacts [rfl, absurd hv hcon]
      · rintro rfl
        exact ⟨.inl ⟨rfl, hab⟩, .refl⟩
    rw [this, card_singleton] at h
    exact Nat.not_even_one h
  · intro h
    have key : ∃ m : E → ℕ, (∀ e, m e ≠ 0 → e ∈ F ∧ N e ≠ 0) ∧ sources ends m = {a} ∆ {b} := by
      induction h with
      | refl =>
        exact ⟨0, fun e h => (h rfl).elim, by rw [sources_zero, symmDiff_self, bot_eq_empty]⟩
      | @tail u v _ huv ih =>
        obtain ⟨m, hm, hs⟩ := ih
        obtain ⟨e, he, h0, hends⟩ := huv
        have hsingle : sources ends (Pi.single e 1) = {u} ∆ {v} := by
          have h1 : sources ends (Pi.single e 1) = edgeSet ends e := by
            ext w
            rw [mem_sources, sum_eq_single e (fun f _ hf => by simp [hf]) (by simp)]
            by_cases hw : w ∈ edgeSet ends e <;> simp [hw]
          rw [h1, edgeSet]
          rcases hends with h | h <;> rw [h]
          exact symmDiff_comm _ _
        refine ⟨m + Pi.single e 1, fun f hf => ?_, ?_⟩
        · by_cases hfe : f = e
          · exact hfe ▸ ⟨he, h0⟩
          · exact hm f (by simpa [hfe] using hf)
        · rw [sources_add, hs, hsingle, symmDiff_assoc, symmDiff_symmDiff_cancel_left]
    obtain ⟨m, hm, hs⟩ := key
    refine ⟨fun e => m e % 2, fun e => ?_, fun e he => (hm e (by grind)).1, ?_⟩
    · rcases eq_or_ne (m e) 0 with h | h
      · simp [h]
      · have := (hm e h).2; lia
    · rw [← hs]
      have h : m = (fun e => m e % 2) + ((fun e => m e / 2) + fun e => m e / 2) := by
        funext e; simp only [Pi.add_apply]; lia
      conv_rhs => rw [h]
      rw [sources_add, sources_add, symmDiff_self, symmDiff_bot]

/-! ### The correlations -/

variable (ends)

/-- The correlation `⟨σ_A⟩` in the state with the weight `exp (∑ e, J e σ_x σ_y)`. -/
noncomputable def currentCorr (J : E → ℝ≥0) (A : Finset V) : ℝ :=
  characterExpect (fun e => (J e : ℝ)) (fun e => setChar (edgeSet ends e))
    fun σ => signValue (setChar A σ)

/-- A sum over currents of a product factorizes. -/
private theorem hasSum_prod_fin (k : ℕ) (f : Fin k → ℕ → ℝ) (hf : ∀ i, Summable fun m => ‖f i m‖) :
    Summable (fun n : Fin k → ℕ => ‖∏ i, f i (n i)‖)
      ∧ HasSum (fun n : Fin k → ℕ => ∏ i, f i (n i)) (∏ i, ∑' m, f i m) := by
  induction k with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    have h := hasSum_fintype fun n : Fin 0 → ℕ => ∏ i, f i (n i)
    simp at h ⊢
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (fun i => f i.succ) fun i => hf i.succ
    have he : ∀ p : ℕ × (Fin k → ℕ), ∏ i, f i (Fin.consEquiv (fun _ : Fin (k + 1) => ℕ) p i)
        = f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i) := fun p => by
      rw [Fin.prod_univ_succ]
      simp [Fin.consEquiv]
    have hsn : Summable fun p : ℕ × (Fin k → ℕ) => ‖f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i)‖ :=
      Summable.mul_norm (f := f 0) (g := fun n : Fin k → ℕ => ∏ i : Fin k, f i.succ (n i)) (hf 0) h1
    have hs : HasSum (fun p : ℕ × (Fin k → ℕ) => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i))
        (∏ i, ∑' m, f i m) := by
      rw [Fin.prod_univ_succ, ← h2.tsum_eq,
        tsum_mul_tsum_of_summable_norm (g := fun n : Fin k → ℕ => ∏ i : Fin k, f i.succ (n i))
          (hf 0) h1]
      exact hsn.of_norm.hasSum
    refine ⟨?_, ?_⟩
    · rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ℕ).summable_iff]
      exact hsn.congr fun p => by rw [Function.comp_apply, he]
    · rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ℕ).hasSum_iff]
      exact hs.congr_fun fun p => he p

omit [DecidableEq E] in
private theorem hasSum_prod_current (f : E → ℕ → ℝ) (hf : ∀ e, Summable fun m => ‖f e m‖) :
    HasSum (fun n : E → ℕ => ∏ e, f e (n e)) (∏ e, ∑' m, f e m) := by
  set φ := (Fintype.equivFin E).symm
  have h := (hasSum_prod_fin (Fintype.card E) (fun i => f (φ i)) fun i => hf _).2
  rw [φ.prod_comp fun e => ∑' m, f e m] at h
  rw [← (φ.arrowCongr (Equiv.refl ℕ)).hasSum_iff]
  refine h.congr_fun fun n => ?_
  rw [Function.comp_apply, ← φ.prod_comp]
  simp [Equiv.arrowCongr_apply]

omit [DecidableEq E] in
/-- The expansion of the Boltzmann factor in currents. -/
private theorem hasSum_characterWeight (J : E → ℝ≥0) (σ : V → ℤˣ) :
    HasSum (fun n : E → ℕ => (∏ e, (J e : ℝ) ^ n e / (n e).factorial)
        * signValue (setChar (sources ends n) σ))
      (characterWeight (fun e => (J e : ℝ)) (fun e => setChar (edgeSet ends e)) σ) := by
  set s : E → ℝ := fun e => signValue (setChar (edgeSet ends e) σ) with hs
  have h := hasSum_prod_current (fun e m => ((J e : ℝ) * s e) ^ m / m.factorial)
    fun e => NormedSpace.norm_expSeries_div_summable _
  have hexp : ∀ x : ℝ, ∑' m : ℕ, x ^ m / m.factorial = Real.exp x := fun x => by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp only [hexp, ← Real.exp_sum] at h
  refine h.congr_fun fun n => ?_
  rw [setChar_sources, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  rw [map_pow, mul_pow, hs]
  ring

omit [DecidableEq E] in
private theorem currentWeight_eq_ofReal (J : E → ℝ≥0) (n : E → ℕ) :
    currentWeight J n = ENNReal.ofReal (∏ e, (J e : ℝ) ^ n e / (n e).factorial) := by
  rw [currentWeight, ENNReal.ofReal_prod_of_nonneg fun e _ => by positivity]
  refine prod_congr rfl fun e _ => ?_
  have h : (0 : ℝ) < (n e).factorial := by exact_mod_cast (n e).factorial_pos
  rw [ENNReal.ofReal_div_of_pos h, ENNReal.ofReal_pow (J e).coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_natCast]

omit [DecidableEq E] in
private theorem currentSum_eq (J : E → ℝ≥0) (A : Finset V) :
    currentSum ends J A = ENNReal.ofReal
      ((∑ σ, signValue (setChar A σ)
          * characterWeight (fun e => (J e : ℝ)) (fun e => setChar (edgeSet ends e)) σ)
        / Fintype.card (V → ℤˣ)) := by
  have hcard : (0 : ℝ) < Fintype.card (V → ℤˣ) := by exact_mod_cast Fintype.card_pos
  have h := hasSum_sum (s := univ) fun σ (_ : σ ∈ univ) =>
    (hasSum_characterWeight ends J σ).mul_left (signValue (setChar A σ))
  have hterm : ∀ n : E → ℕ,
      ∑ σ, signValue (setChar A σ) * ((∏ e, (J e : ℝ) ^ n e / (n e).factorial)
          * signValue (setChar (sources ends n) σ))
        = (Fintype.card (V → ℤˣ) : ℝ)
          * if sources ends n = A then ∏ e, (J e : ℝ) ^ n e / (n e).factorial else 0 := by
    intro n
    have h1 : ∀ σ : V → ℤˣ, signValue (setChar A σ) * signValue (setChar (sources ends n) σ)
        = signValue (setChar (A ∆ sources ends n) σ) := fun σ => by
      rw [← map_mul, ← setChar_mul, MonoidHom.mul_apply]
    simp only [mul_left_comm (signValue (setChar A _)), h1, ← mul_sum, sum_signValue_setChar,
      ← bot_eq_empty, symmDiff_eq_bot, eq_comm (a := A)]
    split_ifs <;> ring
  simp only [hterm] at h
  have h' := h.div_const (Fintype.card (V → ℤˣ) : ℝ)
  simp only [mul_div_cancel_left₀ _ hcard.ne'] at h'
  rw [← h'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg _ h'.summable, currentSum]
  · refine tsum_congr fun n => ?_
    split_ifs
    · exact currentWeight_eq_ofReal J n
    · exact ENNReal.ofReal_zero.symm
  · intro n
    split_ifs
    · positivity
    · exact le_rfl

omit [DecidableEq E] in
theorem currentSum_ne_top (J : E → ℝ≥0) (A : Finset V) : currentSum ends J A ≠ ⊤ := by
  rw [currentSum_eq]; exact ENNReal.ofReal_ne_top

omit [DecidableEq E] in
theorem currentSum_empty_ne_zero (J : E → ℝ≥0) : currentSum ends J ∅ ≠ 0 := by
  have h : currentWeight J (0 : E → ℕ) ≤ currentSum ends J ∅ :=
    (le_tsum _ (0 : E → ℕ)).trans_eq' (by rw [ite_eq_left (sources_zero ends)])
  intro h0
  rw [h0] at h
  simp [currentWeight] at h

omit [DecidableEq E] in
theorem currentCorr_nonneg (J : E → ℝ≥0) (A : Finset V) : 0 ≤ currentCorr ends J A :=
  characterExpect_nonneg (fun e => (J e).2) _

omit [DecidableEq E] in
theorem currentCorr_le_one (J : E → ℝ≥0) (A : Finset V) : currentCorr ends J A ≤ 1 := by
  refine (characterExpect_mono_fun (g := fun _ => 1) fun σ => ?_).trans_eq
    (characterExpect_const _)
  rcases signValue_eq_or (setChar A σ) with h | h <;> rw [h]
  norm_num

omit [DecidableEq E] in
@[simp] theorem currentCorr_empty (J : E → ℝ≥0) : currentCorr ends J ∅ = 1 := by
  simp [currentCorr, setChar]

omit [DecidableEq E] in
/-- Correlations increase with the couplings. -/
theorem currentCorr_mono {J J' : E → ℝ≥0} (h : ∀ e, J e ≤ J' e) (A : Finset V) :
    currentCorr ends J A ≤ currentCorr ends J' A :=
  characterExpect_mono (fun e => (J e).2) (fun e => by exact_mod_cast h e) _

omit [DecidableEq E] in
/-- **The random current representation**: `Z_A = ⟨σ_A⟩ Z_∅`. -/
theorem currentSum_eq_currentCorr (J : E → ℝ≥0) (A : Finset V) :
    currentSum ends J A = ENNReal.ofReal (currentCorr ends J A) * currentSum ends J ∅ := by
  rw [currentSum_eq, currentSum_eq, ← ENNReal.ofReal_mul (currentCorr_nonneg ends J A)]
  congr 1
  have h1 : (setChar (∅ : Finset V)) = 1 := by simp [setChar]
  simp only [currentCorr, characterExpect, h1, MonoidHom.one_apply, map_one, one_mul]
  have h := (sum_characterWeight_pos (K := fun e => (J e : ℝ))
    (χ := fun e => setChar (edgeSet ends e))).ne'
  field_simp

/-! ### Clusters -/

/-- The edges with both ends in `C`. -/
def innerEdges (C : Finset V) : Finset E :=
  univ.filter fun e => (ends e).1 ∈ C ∧ (ends e).2 ∈ C

/-- The couplings of the edges inside `C`. -/
def innerCoupling (C : Finset V) (J : E → ℝ≥0) : E → ℝ≥0 := restrictCoupling (innerEdges ends C) J

open Classical in
/-- The set of vertices connected to `z`. -/
noncomputable def cluster (n : E → ℕ) (z : V) : Finset V := univ.filter (Connected ends univ n z)

variable {ends}

omit [DecidableEq V] [DecidableEq E] in
theorem mem_cluster {n : E → ℕ} {z v : V} :
    v ∈ cluster ends n z ↔ Connected ends univ n z v := by simp [cluster]

omit [DecidableEq E] in
omit [Fintype V] in
private theorem mem_innerEdges {C : Finset V} {e : E} :
    e ∈ innerEdges ends C ↔ (ends e).1 ∈ C ∧ (ends e).2 ∈ C := by simp [innerEdges]

omit [DecidableEq E] in
private theorem sources_subset_of_inner {C : Finset V} {m : E → ℕ}
    (h : ∀ e, m e ≠ 0 → e ∈ innerEdges ends C) : sources ends m ⊆ C := by
  intro v hv
  by_contra hvC
  refine Nat.not_odd_zero ?_
  have h0 : (∑ e, if v ∈ edgeSet ends e then m e else 0) = 0 := by
    refine sum_eq_zero fun e _ => ?_
    split_ifs with he
    swap
    · rfl
    by_contra hm
    have hin := mem_innerEdges.mp (h e hm)
    rw [edgeSet, mem_symmDiff, mem_singleton, mem_singleton] at he
    rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hvC hin.1, hvC hin.2]
  rw [← h0]
  exact (mem_sources ends).mp hv

omit [Fintype V] in
private theorem currentWeight_inner_eq_zero {C : Finset V} {J : E → ℝ≥0} {m : E → ℕ}
    (h : currentWeight (innerCoupling ends C J) m ≠ 0) (e : E) (he : m e ≠ 0) :
    e ∈ innerEdges ends C := by
  by_contra hC
  exact h (prod_eq_zero (mem_univ e) (by
    simp [innerCoupling, restrictCoupling, hC, he]))

private theorem currentWeight_split {C : Finset V} (J : E → ℝ≥0) {m k : E → ℕ}
    (hm : ∀ e, m e ≠ 0 → e ∈ innerEdges ends C) (hk : ∀ e, k e ≠ 0 → e ∈ innerEdges ends Cᶜ) :
    currentWeight J (m + k)
      = currentWeight (innerCoupling ends C J) m * currentWeight (innerCoupling ends Cᶜ J) k := by
  simp only [currentWeight, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  have hdisj : e ∈ innerEdges ends C → e ∉ innerEdges ends Cᶜ := fun h h' =>
    mem_compl.mp (mem_innerEdges.mp h').1 (mem_innerEdges.mp h).1
  unfold innerCoupling restrictCoupling
  by_cases h1 : e ∈ innerEdges ends C
  · have h2 := hdisj h1
    have hk0 : k e = 0 := by_contra fun h => h2 (hk e h)
    simp [h1, hk0]
  have hm0 : m e = 0 := by_contra fun h => h1 (hm e h)
  by_cases h2 : e ∈ innerEdges ends Cᶜ
  · simp [h2, hm0]
  have hk0 : k e = 0 := by_contra fun h => h2 (hk e h)
  simp [hm0, hk0]

omit [DecidableEq E] in
/-- The sum of two currents has the cluster `C` at `z` iff no current leaves `C` and all of `C` is
connected to `z` inside `C`. -/
private theorem cluster_add_eq_iff {C : Finset V} {z : V} (hz : z ∈ C) {m k : E → ℕ}
    (hm : ∀ e, m e ≠ 0 → e ∈ innerEdges ends C) (hk : ∀ e, k e ≠ 0 → e ∈ innerEdges ends Cᶜ) :
    cluster ends (m + k) z = C ↔ ∀ v ∈ C, Connected ends univ m z v := by
  have hstay : ∀ v, Connected ends univ (m + k) z v → v ∈ C ∧ Connected ends univ m z v := by
    intro v hv
    induction hv with
    | refl => exact ⟨hz, .refl⟩
    | @tail u w _ huw ih =>
      obtain ⟨huC, hu⟩ := ih
      obtain ⟨e, -, h0, hends⟩ := huw
      have hk0 : k e = 0 := by
        by_contra hk0
        have := mem_innerEdges.mp (hk e hk0)
        rcases hends with h | h <;> rw [h] at this
        exacts [mem_compl.mp this.1 huC, mem_compl.mp this.2 huC]
      have hm0 : m e ≠ 0 := by simpa [hk0] using h0
      have := mem_innerEdges.mp (hm e hm0)
      refine ⟨?_, hu.tail ⟨e, mem_univ _, hm0, hends⟩⟩
      rcases hends with h | h <;> rw [h] at this
      exacts [this.2, this.1]
  constructor
  · intro h v hv
    rw [← h, mem_cluster] at hv
    exact (hstay v hv).2
  · intro h
    ext v
    rw [mem_cluster]
    refine ⟨fun hv => (hstay v hv).1, fun hv => ?_⟩
    exact (h v hv).mono subset_rfl fun e _ h0 => by rw [Pi.add_apply]; lia

open Classical in
/-- **The sum over two currents whose sum has a given cluster factorizes** into the currents inside
the cluster and those inside its complement. -/
theorem pairSum_cluster (J : E → ℝ≥0) (A B : Finset V) {C : Finset V} {z : V} (hz : z ∈ C) :
    pairSum ends J J A B (fun N => if cluster ends N z = C then 1 else 0)
      = pairSum ends (innerCoupling ends C J) (innerCoupling ends C J) (A ∩ C) (B ∩ C)
          (fun N => if ∀ v ∈ C, Connected ends univ N z v then 1 else 0)
        * (currentSum ends (innerCoupling ends Cᶜ J) (A \ C)
          * currentSum ends (innerCoupling ends Cᶜ J) (B \ C)) := by
  rw [← pairSum_one ends]
  unfold pairSum
  set f : (E → ℕ) × (E → ℕ) → ℝ≥0∞ := fun p =>
    if sources ends p.1 = A ∩ C ∧ sources ends p.2 = B ∩ C then
      currentWeight (innerCoupling ends C J) p.1 * currentWeight (innerCoupling ends C J) p.2
        * (if ∀ v ∈ C, Connected ends univ (p.1 + p.2) z v then 1 else 0) else 0 with hf
  set g : (E → ℕ) × (E → ℕ) → ℝ≥0∞ := fun p =>
    if sources ends p.1 = A \ C ∧ sources ends p.2 = B \ C then
      currentWeight (innerCoupling ends Cᶜ J) p.1 * currentWeight (innerCoupling ends Cᶜ J) p.2 * 1
    else 0 with hg
  have hmul : (∑' p, f p) * ∑' q, g q
      = ∑' r : ((E → ℕ) × (E → ℕ)) × ((E → ℕ) × (E → ℕ)), f r.1 * g r.2 := by
    rw [← ENNReal.tsum_mul_right]
    symm
    rw [tsum_prod']
    simp only [ENNReal.tsum_mul_left]
  rw [hmul]
  -- On the support of `f` and `g` the currents live on disjoint sets of edges.
  have hsupp : ∀ r : ((E → ℕ) × (E → ℕ)) × ((E → ℕ) × (E → ℕ)), f r.1 * g r.2 ≠ 0 →
      (∀ e, r.1.1 e ≠ 0 → e ∈ innerEdges ends C) ∧ (∀ e, r.1.2 e ≠ 0 → e ∈ innerEdges ends C)
      ∧ (∀ e, r.2.1 e ≠ 0 → e ∈ innerEdges ends Cᶜ)
      ∧ (∀ e, r.2.2 e ≠ 0 → e ∈ innerEdges ends Cᶜ) := by
    intro r hr
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hr
    simp only [hf, hg, ne_eq, ite_eq_right_iff, Classical.not_imp, mul_eq_zero, not_or] at h1 h2
    exact ⟨currentWeight_inner_eq_zero h1.2.1.1, currentWeight_inner_eq_zero h1.2.1.2,
      currentWeight_inner_eq_zero h2.2.1.1, currentWeight_inner_eq_zero h2.2.1.2⟩
  have hdisj : ∀ (m k : E → ℕ), (∀ e, m e ≠ 0 → e ∈ innerEdges ends C) →
      (∀ e, k e ≠ 0 → e ∈ innerEdges ends Cᶜ) →
      (fun e => if e ∈ innerEdges ends C then (m + k) e else 0) = m
      ∧ (fun e => if e ∈ innerEdges ends C then 0 else (m + k) e) = k := by
    intro m k hm hk
    have h : ∀ e, e ∈ innerEdges ends C → k e = 0 := fun e he => by_contra fun h =>
      mem_compl.mp (mem_innerEdges.mp (hk e h)).1 (mem_innerEdges.mp he).1
    constructor <;> funext e <;> by_cases he : e ∈ innerEdges ends C
    · simp [he, h e he]
    · simp only [he, ↓reduceIte]
      exact by_contra fun h' => he (hm e (Ne.symm h'))
    · simp [he, h e he]
    · have hm0 : m e = 0 := by_contra fun h' => he (hm e h')
      simp [he, hm0]
  -- The sources split between `C` and its complement.
  have hsplit : ∀ (m k : E → ℕ), (∀ e, m e ≠ 0 → e ∈ innerEdges ends C) →
      (∀ e, k e ≠ 0 → e ∈ innerEdges ends Cᶜ) → ∀ S : Finset V,
      sources ends (m + k) = S ↔ sources ends m = S ∩ C ∧ sources ends k = S \ C := by
    intro m k hm hk S
    have h1 := sources_subset_of_inner hm
    have h2 := sources_subset_of_inner hk
    rw [sources_add]
    constructor
    · rintro rfl
      constructor <;> ext v <;> have a := @h1 v <;> have b := @h2 v <;>
        simp only [mem_compl] at b <;> simp only [mem_inter, mem_sdiff, mem_symmDiff] <;> tauto
    · rintro ⟨ha, hb⟩
      rw [ha, hb]
      ext v
      simp only [mem_inter, mem_sdiff, mem_symmDiff]
      tauto
  refine tsum_eq_tsum_of_ne_zero_bij (fun r => (r.1.1.1 + r.1.2.1, r.1.1.2 + r.1.2.2)) ?_ ?_ ?_
  · rintro ⟨r, hr⟩ ⟨r', hr'⟩ h
    obtain ⟨a1, a2, a3, a4⟩ := hsupp r hr
    obtain ⟨b1, b2, b3, b4⟩ := hsupp r' hr'
    simp only [Prod.mk.injEq] at h
    have h11 := (hdisj _ _ a1 a3).1
    have h12 := (hdisj _ _ a1 a3).2
    have h21 := (hdisj _ _ a2 a4).1
    have h22 := (hdisj _ _ a2 a4).2
    rw [h.1] at h11 h12
    rw [h.2] at h21 h22
    refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
    · exact h11.symm.trans (hdisj _ _ b1 b3).1
    · exact h21.symm.trans (hdisj _ _ b2 b4).1
    · exact h12.symm.trans (hdisj _ _ b1 b3).2
    · exact h22.symm.trans (hdisj _ _ b2 b4).2
  · rintro ⟨n1, n2⟩ h
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
    obtain ⟨⟨hs1, hs2⟩, h⟩ := h
    have hcl : cluster ends (n1 + n2) z = C := by
      by_contra hc
      simp [hc] at h
    rw [ite_eq_left hcl, mul_one] at h
    have hcross : ∀ e, n1 e + n2 e ≠ 0 → e ∈ innerEdges ends C ∨ e ∈ innerEdges ends Cᶜ := by
      intro e he
      have hiff : (ends e).1 ∈ C ↔ (ends e).2 ∈ C := by
        rw [← hcl]
        simp only [mem_cluster]
        exact ⟨fun h => h.tail ⟨e, mem_univ _, he, .inl rfl⟩,
          fun h => h.tail ⟨e, mem_univ _, he, .inr rfl⟩⟩
      rw [mem_innerEdges, mem_innerEdges, mem_compl, mem_compl]
      tauto
    set p : (E → ℕ) → E → ℕ := fun n e => if e ∈ innerEdges ends C then n e else 0 with hp
    set q : (E → ℕ) → E → ℕ := fun n e => if e ∈ innerEdges ends C then 0 else n e with hq
    have hpq : ∀ n, p n + q n = n := fun n => by
      funext e; simp only [hp, hq, Pi.add_apply]; split <;> simp
    have hpin : ∀ n e, p n e ≠ 0 → e ∈ innerEdges ends C := fun n e he => by
      by_contra h'; exact he (ite_eq_right h')
    have hqout : ∀ n : E → ℕ, (∀ e, n e ≠ 0 → n1 e + n2 e ≠ 0) →
        ∀ e, q n e ≠ 0 → e ∈ innerEdges ends Cᶜ := fun n hn e he => by
      simp only [hq] at he
      split at he
      · exact absurd rfl he
      next h' => exact (hcross e (hn e he)).resolve_left h'
    have hq1 := hqout n1 fun e h => by lia
    have hq2 := hqout n2 fun e h => by lia
    obtain ⟨s11, s12⟩ := (hsplit _ _ (hpin n1) hq1 A).mp (by rw [hpq, hs1])
    obtain ⟨s21, s22⟩ := (hsplit _ _ (hpin n2) hq2 B).mp (by rw [hpq, hs2])
    have hconn : ∀ v ∈ C, Connected ends univ (p n1 + p n2) z v := by
      refine (cluster_add_eq_iff hz (k := q n1 + q n2) (fun e he => ?_) fun e he => ?_).mp ?_
      · by_contra h'
        exact he (by simp [hp, h'])
      · rcases Nat.eq_zero_or_pos (q n1 e) with h0 | h0
        · exact hq2 e (by simpa [h0] using he)
        · exact hq1 e h0.ne'
      · have h' : p n1 + p n2 + (q n1 + q n2) = n1 + n2 := by
          conv_rhs => rw [← hpq n1, ← hpq n2]
          abel
        rw [h', hcl]
    refine ⟨⟨((p n1, p n2), (q n1, q n2)), ?_⟩, ?_⟩
    · have hfg : f (p n1, p n2) * g (q n1, q n2)
          = currentWeight J n1 * currentWeight J n2 := by
        simp only [hf, hg]
        rw [ite_eq_left (And.intro s11 s21), ite_eq_left hconn, ite_eq_left (And.intro s12 s22),
          mul_one, mul_one]
        conv_rhs => rw [← hpq n1, ← hpq n2, currentWeight_split J (hpin n1) hq1,
          currentWeight_split J (hpin n2) hq2]
        ring
      change f (p n1, p n2) * g (q n1, q n2) ≠ 0
      rwa [hfg]
    · simp only [hpq]
  · rintro ⟨⟨⟨m1, m2⟩, ⟨k1, k2⟩⟩, hr⟩
    have hne : f (m1, m2) * g (k1, k2) ≠ 0 := hr
    obtain ⟨a1, a2, a3, a4⟩ := hsupp _ hr
    dsimp only at a1 a2 a3 a4 ⊢
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
    simp only [hf, hg, ne_eq, ite_eq_right_iff, Classical.not_imp] at h1 h2
    obtain ⟨⟨s11, s21⟩, h1⟩ := h1
    obtain ⟨⟨s12, s22⟩, -⟩ := h2
    have hconn : ∀ v ∈ C, Connected ends univ (m1 + m2) z v := by
      by_contra h
      simp [h] at h1
    have hcl : cluster ends (m1 + k1 + (m2 + k2)) z = C := by
      rw [add_add_add_comm]
      refine (cluster_add_eq_iff hz (fun e he => ?_) fun e he => ?_).mpr hconn
      · rcases Nat.eq_zero_or_pos (m1 e) with h0 | h0
        · exact a2 e (by simpa [h0] using he)
        · exact a1 e h0.ne'
      · rcases Nat.eq_zero_or_pos (k1 e) with h0 | h0
        · exact a4 e (by simpa [h0] using he)
        · exact a3 e h0.ne'
    simp only [hf, hg]
    rw [ite_eq_left ⟨(hsplit _ _ a1 a3 A).mpr ⟨s11, s12⟩, (hsplit _ _ a2 a4 B).mpr ⟨s21, s22⟩⟩,
      ite_eq_left hcl, ite_eq_left (And.intro s11 s21), ite_eq_left hconn,
      ite_eq_left (And.intro s12 s22),
      currentWeight_split J a1 a3, currentWeight_split J a2 a4]
    ring

end PhysicsMath.Mathematics

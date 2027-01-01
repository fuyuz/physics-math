module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-!
# Operator spreading in random circuits

An operator of a chain is a sum of strings of one-site basis operators, labelled by
`s : Fin N → β`, where `β` has `d²` elements and `0` labels the identity. Averaged over random
gates, the weights `|coefficient|²` of the strings form a Markov chain: a gate leaves a pair
`(0, 0)` alone and sends every other pair to each of the `d⁴ - 1` nontrivial pairs with equal
probability.

**This rule is the input of the model** (it is the average for gates drawn from the Haar measure,
or from a unitary 2-design). No other physical assumption is used.

The right edge of the string, its rightmost nontrivial site, then moves by itself: a gate that
touches it puts it on the right site of the gate with probability `p = d²/(d² + 1)` and on the left
site with probability `1 - p`. Away from the ends of the chain, after `n + 1` layers of a brickwork
circuit it stands at `z - n + 2 K + B`, where `z` is the left site of its first gate, `K` is
binomial `(n, p)` and `B` is Bernoulli `(p)`. So its mean moves with the speed
`v = 2 p - 1 = (d² - 1)/(d² + 1) < 1`, slower than the light cone, and its variance
`(4 n + 1) p (1 - p)` grows linearly: the front becomes wider, and `v → 1` for large `d`. In a
dual-unitary circuit the edge moves with the speed `1` (`not_isSupportedOn_brickwork`).

## Main definitions
- `gateMean`, `stringMean`: the mean of a function of the string after a gate, and after `n` layers
- `edge s`: the rightmost nontrivial site
- `edgeMean`: the Markov chain of the edge

## Main results
- `gateMean_one`, `gateMean_nonneg`: a gate acts by transition probabilities
- `gateMean_zero_string`, `sum_gateMean`: the identity stays, and the uniform weight on the
  nontrivial strings is stationary
- `stringMean_edge`: **the edge is itself a Markov chain**
- `edgeMean_eq_binomial`: its distribution
- `edgeMean_position`, `edgeMean_variance`: **speed and broadening of the front**
- `tendsto_edgeSpeed`: `v → 1` for large `d`

## Not covered
That the average over Haar-random gates or a 2-design has the transition probabilities above;
the growth of entanglement in random circuits (Nahum, Ruhman, Vijay, Haah 2017).

## References
- A. Nahum, S. Vijay, J. Haah, *Operator spreading in random unitary circuits*, Phys. Rev. X
  **8**, 021014 (2018)
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace PhysicsMath.QuantumMechanics.QuantumCircuits

variable {β : Type*} [Fintype β] [DecidableEq β] [Zero β] {N : ℕ}

/-- The nontrivial pairs of labels. -/
def nontrivialPairs (β : Type*) [Fintype β] [DecidableEq β] [Zero β] : Finset (β × β) :=
  univ.erase (0, 0)

/-- The string `s` with the labels `c` on the sites `z`, `z + 1`. -/
def setPair (z : ℕ) (h : z + 1 < N) (s : Fin N → β) (c : β × β) : Fin N → β :=
  Function.update (Function.update s ⟨z, by omega⟩ c.1) ⟨z + 1, h⟩ c.2

/-- The mean of `g` after a random gate on the sites `z`, `z + 1`, for the string `s` before the
gate: the **transition rule of the model**. -/
noncomputable def gateMean (z : ℕ) (g : (Fin N → β) → ℝ) (s : Fin N → β) : ℝ :=
  if h : z + 1 < N then
    if (s ⟨z, by omega⟩, s ⟨z + 1, h⟩) = (0, 0) then g s
    else ((nontrivialPairs β).card : ℝ)⁻¹ * ∑ c ∈ nontrivialPairs β, g (setPair z h s c)
  else g s

/-- The left sites of the gates of a layer of parity `π`. -/
def layerSites (N π : ℕ) : List ℕ := (List.range N).filter fun z => z % 2 = π % 2

/-- The mean of `g` after one layer of gates. -/
noncomputable def layerMean (π : ℕ) (g : (Fin N → β) → ℝ) : (Fin N → β) → ℝ :=
  (layerSites N π).foldr gateMean g

/-- The mean of `g` after `n` layers with the parities `π, π + 1, …`, for the initial string. -/
noncomputable def stringMean : ℕ → ℕ → ((Fin N → β) → ℝ) → (Fin N → β) → ℝ
  | _, 0, g => g
  | π, n + 1, g => layerMean π (stringMean (π + 1) n g)

/-- The rightmost nontrivial site of a string (`0` for the identity). -/
def edge (s : Fin N → β) : ℕ := ({x | s x ≠ 0} : Finset (Fin N)).sup Fin.val

/-! ### Properties of the transition rule -/

private theorem card_nontrivialPairs_ne_zero [Nontrivial β] :
    ((nontrivialPairs β).card : ℝ) ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : β)
  refine Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨(a, 0), mem_erase.2 ⟨?_, mem_univ _⟩⟩)
  exact fun h => ha (Prod.ext_iff.1 h).1

/-- The probabilities of a gate add up to one. -/
theorem gateMean_one [Nontrivial β] (z : ℕ) (s : Fin N → β) : gateMean z (fun _ => 1) s = 1 := by
  rw [gateMean]
  split_ifs
  · rfl
  · rw [sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ card_nontrivialPairs_ne_zero]
  · rfl

/-- The probabilities of a gate are not negative. -/
theorem gateMean_nonneg {g : (Fin N → β) → ℝ} (hg : ∀ s, 0 ≤ g s) (z : ℕ) (s : Fin N → β) :
    0 ≤ gateMean z g s := by
  rw [gateMean]
  split_ifs
  · exact hg s
  · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => hg _)
  · exact hg s

/-- The identity stays the identity. -/
theorem gateMean_zero_string (z : ℕ) (g : (Fin N → β) → ℝ) : gateMean z g 0 = g 0 := by
  rw [gateMean]
  split_ifs with h h0
  · rfl
  · exact absurd rfl h0
  · rfl

omit [Fintype β] [DecidableEq β] [Zero β] in
private theorem setPair_left {z : ℕ} (h : z + 1 < N) (s : Fin N → β) (c : β × β) :
    setPair z h s c ⟨z, by omega⟩ = c.1 := by
  rw [setPair, Function.update_of_ne (by simp [Fin.ext_iff]), Function.update_self]

omit [Fintype β] [DecidableEq β] [Zero β] in
private theorem setPair_right {z : ℕ} (h : z + 1 < N) (s : Fin N → β) (c : β × β) :
    setPair z h s c ⟨z + 1, h⟩ = c.2 := Function.update_self ..

omit [Fintype β] [DecidableEq β] [Zero β] in
private theorem setPair_of_ne {z : ℕ} (h : z + 1 < N) (s : Fin N → β) (c : β × β) {y : Fin N}
    (h1 : y.val ≠ z) (h2 : y.val ≠ z + 1) : setPair z h s c y = s y := by
  rw [setPair, Function.update_of_ne (fun e => h2 (congrArg Fin.val e)),
    Function.update_of_ne fun e => h1 (congrArg Fin.val e)]

omit [Fintype β] [DecidableEq β] [Zero β] in
private theorem setPair_setPair {z : ℕ} (h : z + 1 < N) (s : Fin N → β) (c : β × β) :
    setPair z h (setPair z h s c) (s ⟨z, by omega⟩, s ⟨z + 1, h⟩) = s := by
  funext y
  by_cases h1 : y = ⟨z, by omega⟩
  · rw [h1, setPair_left]
  by_cases h2 : y = ⟨z + 1, h⟩
  · rw [h2, setPair_right]
  rw [setPair_of_ne h _ _ (fun e => h1 (Fin.ext e)) (fun e => h2 (Fin.ext e)),
    setPair_of_ne h _ _ (fun e => h1 (Fin.ext e)) fun e => h2 (Fin.ext e)]

/-- A gate does not change the sum over all strings: **the uniform weight is stationary**, and so
is the uniform weight on the nontrivial strings, since the identity stays. -/
theorem sum_gateMean [Nontrivial β] (z : ℕ) (g : (Fin N → β) → ℝ) :
    ∑ s, gateMean z g s = ∑ s, g s := by
  by_cases h : z + 1 < N
  swap
  · exact sum_congr rfl fun s _ => dite_eq_right h
  set c := ((nontrivialPairs β).card : ℝ) with hc
  set block : (Fin N → β) → β × β := fun s => (s ⟨z, by omega⟩, s ⟨z + 1, h⟩) with hblock
  set A : Finset (Fin N → β) := {s | block s ≠ (0, 0)} with hA
  have hbs : ∀ s c', block (setPair z h s c') = c' := fun s c' =>
    Prod.ext (setPair_left h s c') (setPair_right h s c')
  have hmem : ∀ x : (Fin N → β) × β × β, x ∈ A ×ˢ nontrivialPairs β
      → (setPair z h x.1 x.2, block x.1) ∈ A ×ˢ nontrivialPairs β := by
    intro x hx
    simp only [hA, mem_product, mem_filter, mem_univ, true_and, nontrivialPairs, mem_erase,
      and_true, hbs] at hx ⊢
    exact ⟨hx.2, hx.1⟩
  have hinv : ∀ x : (Fin N → β) × β × β,
      (setPair z h (setPair z h x.1 x.2) (block x.1), block (setPair z h x.1 x.2)) = x :=
    fun x => Prod.ext (setPair_setPair h x.1 x.2) (hbs _ _)
  have hsum : ∑ s ∈ A, ∑ c' ∈ nontrivialPairs β, g (setPair z h s c') = c * ∑ s ∈ A, g s := by
    rw [← sum_product', mul_sum]
    have : ∑ x ∈ A ×ˢ nontrivialPairs β, g (setPair z h x.1 x.2)
        = ∑ x ∈ A ×ˢ nontrivialPairs β, g x.1 :=
      sum_nbij' (fun x => (setPair z h x.1 x.2, block x.1))
        (fun x => (setPair z h x.1 x.2, block x.1)) hmem hmem (fun x _ => hinv x)
        (fun x _ => hinv x) fun _ _ => rfl
    rw [this, sum_product]
    exact sum_congr rfl fun s _ => (sum_const (g s)).trans (nsmul_eq_mul _ _)
  have hg : ∀ s, gateMean z g s
      = if block s ≠ (0, 0) then c⁻¹ * ∑ c' ∈ nontrivialPairs β, g (setPair z h s c')
        else g s := fun s => by
    rw [gateMean, dite_eq_left h, ite_not]
  simp only [hg, sum_ite]
  rw [← mul_sum, ← hA, hsum, inv_mul_cancel_left₀ card_nontrivialPairs_ne_zero, hA,
    sum_filter_add_sum_filter_not]

/-! ### The edge -/

/-- The probability that a gate at the edge leaves it on its right site. -/
noncomputable def edgeProb (β : Type*) [Fintype β] : ℝ :=
  Fintype.card β / (Fintype.card β + 1)

/-- The action of a gate on a function of the position of the edge. -/
noncomputable def edgeGate (N : ℕ) (p : ℝ) (z : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  if z + 1 < N ∧ (x = z ∨ x = z + 1) then (1 - p) * f z + p * f (z + 1) else f x

/-- The mean of a function of the position of the edge after `n` layers. -/
noncomputable def edgeMean (N : ℕ) (p : ℝ) : ℕ → ℕ → (ℕ → ℝ) → ℕ → ℝ
  | _, 0, f => f
  | π, n + 1, f => (layerSites N π).foldr (edgeGate N p) (edgeMean N p (π + 1) n f)

omit [Fintype β] in
private theorem edge_eq {s : Fin N → β} {m : Fin N} (hm : s m ≠ 0)
    (h : ∀ y : Fin N, m.val < y.val → s y = 0) : edge s = m.val := by
  refine le_antisymm (Finset.sup_le fun y hy => ?_) (le_sup (f := Fin.val) (by simpa using hm))
  by_contra hlt
  exact (mem_filter.1 hy).2 (h y (not_le.1 hlt))

omit [Fintype β] in
private theorem exists_edge {s : Fin N → β} (hs : s ≠ 0) :
    ∃ m : Fin N, s m ≠ 0 ∧ (∀ y : Fin N, m.val < y.val → s y = 0) ∧ edge s = m.val := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hs
  have hne : ({x | s x ≠ 0} : Finset (Fin N)).Nonempty := ⟨x, by simpa using hx⟩
  obtain ⟨m, hm, he⟩ := exists_mem_eq_sup _ hne Fin.val
  have hm' : s m ≠ 0 := (mem_filter.1 hm).2
  refine ⟨m, hm', fun y hy => ?_, he⟩
  by_contra h
  have h1 : y.val ≤ edge s := le_sup (f := Fin.val) (by simpa using h)
  exact absurd (h1.trans_eq he) (not_le.2 hy)

/-- The number of nontrivial pairs, and the average over them of a function that depends only on
whether the right label is trivial. -/
private theorem average_edge [Nontrivial β] (x y : ℝ) :
    ((nontrivialPairs β).card : ℝ)⁻¹ * ∑ c ∈ nontrivialPairs β, (if c.2 = 0 then x else y)
      = (1 - edgeProb β) * x + edgeProb β * y := by
  set q := Fintype.card β with hq
  have h2 : 2 ≤ q := Fintype.one_lt_card
  have hcard : ((nontrivialPairs β).card : ℝ) = (q : ℝ) ^ 2 - 1 := by
    rw [nontrivialPairs, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_prod, ← hq,
      Nat.cast_sub (Nat.mul_pos (by omega) (by omega)), Nat.cast_mul, Nat.cast_one, sq]
  have hsum : ∑ c ∈ nontrivialPairs β, (if c.2 = 0 then x else y)
      = ((q : ℝ) - 1) * x + q * (q - 1) * y := by
    have h := sum_erase_add univ (fun c : β × β => if c.2 = 0 then x else y)
      (mem_univ ((0, 0) : β × β))
    have hin : ∀ a : β, ∑ b : β, (if b = 0 then x else y) = x + ((q : ℝ) - 1) * y := fun a => by
      rw [← sum_erase_add univ _ (mem_univ (0 : β)),
        sum_congr rfl fun b hb => ite_eq_right (ne_of_mem_erase hb), sum_const,
        card_erase_of_mem (mem_univ _), card_univ, ← hq, nsmul_eq_mul,
        Nat.cast_sub (by omega), Nat.cast_one, ite_eq_left rfl, add_comm]
    rw [Fintype.sum_prod_type, sum_congr rfl fun a _ => hin a, sum_const, card_univ, ← hq,
      nsmul_eq_mul, ite_eq_left rfl] at h
    rw [nontrivialPairs]
    linear_combination h
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast h2
  have hne1 : (q : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hne2 : (q : ℝ) + 1 ≠ 0 := by positivity
  rw [hcard, hsum, edgeProb, ← hq]
  field_simp
  ring

/-- **A gate moves the edge by a rule that does not depend on the rest of the string.** -/
theorem gateMean_edge [Nontrivial β] (z : ℕ) (f : ℕ → ℝ) {s : Fin N → β} (hs : s ≠ 0) :
    gateMean z (fun s => f (edge s)) s = edgeGate N (edgeProb β) z f (edge s) := by
  by_cases h : z + 1 < N
  swap
  · rw [gateMean, dite_eq_right h, edgeGate, ite_eq_right fun h' => h h'.1]
  obtain ⟨m, hm, habove, he⟩ := exists_edge hs
  rw [gateMean, dite_eq_left h, edgeGate, he]
  by_cases hout : m.val = z ∨ m.val = z + 1
  · have hpair : (s ⟨z, by omega⟩, s ⟨z + 1, h⟩) ≠ (0, 0) := by
      intro h0
      rw [Prod.mk.injEq] at h0
      rcases hout with e | e
      · exact hm ((show m = ⟨z, by omega⟩ from Fin.ext e) ▸ h0.1)
      · exact hm ((show m = ⟨z + 1, h⟩ from Fin.ext e) ▸ h0.2)
    rw [ite_eq_left (show z + 1 < N ∧ (m.val = z ∨ m.val = z + 1) from ⟨h, hout⟩),
      ite_eq_right hpair, ← average_edge]
    refine congrArg _ (sum_congr rfl fun c hc => ?_)
    have hzero : ∀ y : Fin N, z + 1 < y.val → setPair z h s c y = 0 := fun y hy => by
      rw [setPair_of_ne h _ _ (by omega) (by omega)]
      exact habove y (by omega)
    split_ifs with h2
    · have h1 : c.1 ≠ 0 := fun h1 => ne_of_mem_erase hc (Prod.ext h1 h2)
      rw [edge_eq (s := setPair z h s c) (m := ⟨z, by omega⟩) (by rwa [setPair_left])
        fun y hy => ?_]
      change z < y.val at hy
      by_cases e : y.val = z + 1
      · rw [show y = ⟨z + 1, h⟩ from Fin.ext e, setPair_right, h2]
      · exact hzero y (by omega)
    · rw [edge_eq (s := setPair z h s c) (m := ⟨z + 1, h⟩) (by rwa [setPair_right])
        fun y hy => hzero y hy]
  · rw [ite_eq_right (show ¬(z + 1 < N ∧ (m.val = z ∨ m.val = z + 1)) from fun h' => hout h'.2)]
    push Not at hout
    split_ifs with h0
    · rfl
    have hlt : z + 1 < m.val := by
      rcases lt_or_ge m.val z with hlt | hge
      · refine absurd ?_ h0
        rw [Prod.mk.injEq]
        exact ⟨habove _ hlt, habove _ (show m.val < z + 1 by omega)⟩
      · omega
    have hc : ∀ c, edge (setPair z h s c) = m.val := fun c => by
      refine edge_eq ?_ fun y hy => ?_
      · rwa [setPair_of_ne h _ _ (by omega) (by omega)]
      · rw [setPair_of_ne h _ _ (by omega) (by omega)]
        exact habove y hy
    simp only [hc, sum_const, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ card_nontrivialPairs_ne_zero]

private theorem gateMean_congr (z : ℕ) {g g' : (Fin N → β) → ℝ} (h : ∀ s, s ≠ 0 → g s = g' s)
    {s : Fin N → β} (hs : s ≠ 0) : gateMean z g s = gateMean z g' s := by
  rw [gateMean, gateMean]
  split_ifs with hz h0
  · exact h s hs
  · refine congrArg _ (sum_congr rfl fun c hc => h _ fun e => ne_of_mem_erase hc ?_)
    exact Prod.ext ((setPair_left hz s c).symm.trans (congrFun e _))
      ((setPair_right hz s c).symm.trans (congrFun e _))
  · exact h s hs

private theorem foldr_gateMean_edge [Nontrivial β] (l : List ℕ) {g : (Fin N → β) → ℝ}
    {f : ℕ → ℝ} (h : ∀ s, s ≠ 0 → g s = f (edge s)) :
    ∀ s : Fin N → β, s ≠ 0 →
      l.foldr gateMean g s = l.foldr (edgeGate N (edgeProb β)) f (edge s) := by
  induction l with
  | nil => exact h
  | cons z l ih =>
    intro s hs
    rw [List.foldr_cons, List.foldr_cons, gateMean_congr z
      (g' := fun s => l.foldr (edgeGate N (edgeProb β)) f (edge s)) ih hs, gateMean_edge z _ hs]

/-- **The edge is a Markov chain of its own**: the mean of a function of its position after `n`
layers depends only on its initial position. -/
theorem stringMean_edge [Nontrivial β] (π n : ℕ) (f : ℕ → ℝ) {s : Fin N → β} (hs : s ≠ 0) :
    stringMean π n (fun s => f (edge s)) s = edgeMean N (edgeProb β) π n f (edge s) := by
  induction n generalizing π s with
  | zero => rfl
  | succ n ih => exact foldr_gateMean_edge _ (fun s hs => ih (π + 1) hs) s hs

/-! ### The random walk -/

private theorem foldr_edgeGate_of_forall {p : ℝ} {l : List ℕ} {f : ℕ → ℝ} {x : ℕ}
    (h : ∀ z ∈ l, x ≠ z ∧ x ≠ z + 1) : l.foldr (edgeGate N p) f x = f x := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    have hz := h z List.mem_cons_self
    rw [List.foldr_cons, edgeGate, ite_eq_right fun h' => h'.2.elim hz.1 hz.2]
    exact ih fun z hz => h z (List.mem_cons_of_mem _ hz)

private theorem foldr_edgeGate_of_mem {p : ℝ} {l : List ℕ} {f : ℕ → ℝ} {x z π : ℕ}
    (hl : l.Nodup) (hπ : ∀ w ∈ l, w % 2 = π % 2) (hz : z ∈ l) (hN : z + 1 < N)
    (hx : x = z ∨ x = z + 1) :
    l.foldr (edgeGate N p) f x = (1 - p) * f z + p * f (z + 1) := by
  induction l with
  | nil => simp at hz
  | cons w l ih =>
    rw [List.nodup_cons] at hl
    have hw := hπ w List.mem_cons_self
    have hl' : ∀ v ∈ l, v % 2 = π % 2 := fun v hv => hπ v (List.mem_cons_of_mem _ hv)
    rw [List.foldr_cons, edgeGate]
    rcases List.mem_cons.1 hz with rfl | hz'
    · have hoff : ∀ y, y = z ∨ y = z + 1 → l.foldr (edgeGate N p) f y = f y := fun y hy => by
        refine foldr_edgeGate_of_forall fun v hv => ?_
        have := hl' v hv
        have : v ≠ z := fun e => hl.1 (e ▸ hv)
        omega
      rw [ite_eq_left ⟨hN, hx⟩, hoff z (Or.inl rfl), hoff (z + 1) (Or.inr rfl)]
    · have hzw : w ≠ z := fun e => hl.1 (e ▸ hz')
      have := hl' z hz'
      rw [ite_eq_right (by omega)]
      exact ih hl.2 hl' hz'

private theorem layer_edgeGate {p : ℝ} {f : ℕ → ℝ} {x z π : ℕ} (hz : z % 2 = π % 2)
    (hN : z + 1 < N) (hx : x = z ∨ x = z + 1) :
    (layerSites N π).foldr (edgeGate N p) f x = (1 - p) * f z + p * f (z + 1) :=
  foldr_edgeGate_of_mem (List.nodup_range.filter _)
    (fun w hw => by simpa using (List.mem_filter.1 hw).2)
    (List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simpa using hz⟩) hN hx

/-- The binomial mean of `g (z - n + 2 k)`. -/
private noncomputable def walk (p : ℝ) (g : ℕ → ℝ) (n z : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (p ^ k * (1 - p) ^ (n - k) * g (z - n + 2 * k))

private theorem walk_succ (p : ℝ) (g : ℕ → ℝ) (n z : ℕ) (hz : n + 1 ≤ z) :
    walk p g (n + 1) z = (1 - p) * walk p g n (z - 1) + p * walk p g n (z + 1) := by
  have h1 : z - 1 - n = z - (n + 1) := by omega
  have h2 : ∀ k, z + 1 - n + 2 * k = z - (n + 1) + 2 * (k + 1) := fun k => by omega
  simp only [walk, h1, h2, mul_sum]
  rw [sum_choose_succ_mul fun i j => p ^ i * (1 - p) ^ j * g (z - (n + 1) + 2 * i)]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    have e : n + 1 - k = n - k + 1 := by
      have := mem_range.1 hk
      omega
    rw [e, pow_succ]
    ring
  · refine sum_congr rfl fun k _ => ?_
    rw [pow_succ]
    ring

/-- **The distribution of the edge**: away from the ends of the chain it stands after `n + 1`
layers at `z - n + 2 K + B`, with `K` binomial `(n, p)` and `B` Bernoulli `(p)`; `z` is the left
site of its first gate. -/
theorem edgeMean_eq_binomial (p : ℝ) (f : ℕ → ℝ) {π n x z : ℕ} (hz : z % 2 = π % 2)
    (hx : x = z ∨ x = z + 1) (hn : n ≤ z) (hN : z + n + 1 < N) :
    edgeMean N p π (n + 1) f x
      = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (p ^ k * (1 - p) ^ (n - k)
          * ((1 - p) * f (z - n + 2 * k) + p * f (z - n + 2 * k + 1))) := by
  change _ = walk p (fun y => (1 - p) * f y + p * f (y + 1)) n z
  induction n generalizing π x z with
  | zero =>
    rw [edgeMean, edgeMean, layer_edgeGate hz (by omega) hx]
    simp [walk]
  | succ n ih =>
    rw [edgeMean, layer_edgeGate hz (by omega) hx,
      ih (π := π + 1) (x := z) (z := z - 1) (by omega) (by omega) (by omega) (by omega),
      ih (π := π + 1) (x := z + 1) (z := z + 1) (by omega) (Or.inl rfl) (by omega) (by omega),
      walk_succ p _ n z hn]

private theorem sum_binomial_moment (n : ℕ) (p a b c : ℝ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (p ^ k * (1 - p) ^ (n - k)
        * (a + b * k + c * (n * p - k) ^ 2))
      = a + b * (n * p) + c * (n * p * (1 - p)) := by
  have hB : ∀ k, (bernsteinPolynomial ℝ n k).eval p
      = n.choose k * (p ^ k * (1 - p) ^ (n - k)) := fun k => by
    simp [bernsteinPolynomial, mul_assoc]
  have h0 : ∑ k ∈ range (n + 1), (bernsteinPolynomial ℝ n k).eval p = 1 := by
    rw [← Polynomial.eval_finsetSum, bernsteinPolynomial.sum, Polynomial.eval_one]
  have h1 : ∑ k ∈ range (n + 1), (k : ℝ) * (bernsteinPolynomial ℝ n k).eval p = n * p := by
    have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_smul ℝ n)
    simpa only [Polynomial.eval_finsetSum, nsmul_eq_mul, Polynomial.eval_mul,
      Polynomial.eval_natCast, Polynomial.eval_X] using h
  have h2 : ∑ k ∈ range (n + 1), (n * p - k) ^ 2 * (bernsteinPolynomial ℝ n k).eval p
      = n * p * (1 - p) := by
    have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.variance ℝ n)
    simpa only [Polynomial.eval_finsetSum, nsmul_eq_mul, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_natCast, Polynomial.eval_X,
      Polynomial.eval_one] using h
  have hs : ∀ k : ℕ, (n.choose k : ℝ) * (p ^ k * (1 - p) ^ (n - k)
        * (a + b * k + c * (n * p - k) ^ 2))
      = a * (bernsteinPolynomial ℝ n k).eval p
        + b * (k * (bernsteinPolynomial ℝ n k).eval p)
        + c * ((n * p - k) ^ 2 * (bernsteinPolynomial ℝ n k).eval p) := fun k => by
    rw [hB]
    ring
  simp only [hs, sum_add_distrib, ← mul_sum, h0, h1, h2, mul_one]

/-- **The speed of the front**: the mean position of the edge is `z + n (2 p - 1) + p`. -/
theorem edgeMean_position (p : ℝ) {π n x z : ℕ} (hz : z % 2 = π % 2)
    (hx : x = z ∨ x = z + 1) (hn : n ≤ z) (hN : z + n + 1 < N) :
    edgeMean N p π (n + 1) (fun y => (y : ℝ)) x = z + n * (2 * p - 1) + p := by
  rw [edgeMean_eq_binomial p _ hz hx hn hN]
  have h : ∀ k : ℕ, (1 - p) * ((z - n + 2 * k : ℕ) : ℝ) + p * ((z - n + 2 * k + 1 : ℕ) : ℝ)
      = ((z : ℝ) - n + p) + 2 * k + 0 * (n * p - k) ^ 2 := fun k => by
    push_cast [Nat.cast_sub hn]
    ring
  simp only [h]
  rw [sum_binomial_moment]
  ring

/-- **The broadening of the front**: the variance of the position of the edge is
`(4 n + 1) p (1 - p)`. -/
theorem edgeMean_variance (p : ℝ) {π n x z : ℕ} (hz : z % 2 = π % 2)
    (hx : x = z ∨ x = z + 1) (hn : n ≤ z) (hN : z + n + 1 < N) :
    edgeMean N p π (n + 1) (fun y => ((y : ℝ) - (z + n * (2 * p - 1) + p)) ^ 2) x
      = (4 * n + 1) * (p * (1 - p)) := by
  rw [edgeMean_eq_binomial p _ hz hx hn hN]
  have h : ∀ k : ℕ, (1 - p) * (((z - n + 2 * k : ℕ) : ℝ) - (z + n * (2 * p - 1) + p)) ^ 2
        + p * (((z - n + 2 * k + 1 : ℕ) : ℝ) - (z + n * (2 * p - 1) + p)) ^ 2
      = p * (1 - p) + 0 * k + 4 * (n * p - k) ^ 2 := fun k => by
    push_cast [Nat.cast_sub hn]
    ring
  simp only [h]
  rw [sum_binomial_moment]
  ring

omit [DecidableEq β] [Zero β] in
/-- The speed `2 p - 1` for sites with `d` states, `|β| = d²`. -/
theorem two_mul_edgeProb_sub_one {d : ℕ} (hd : Fintype.card β = d ^ 2) :
    2 * edgeProb β - 1 = ((d : ℝ) ^ 2 - 1) / ((d : ℝ) ^ 2 + 1) := by
  have h : (d : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  rw [edgeProb, hd, Nat.cast_pow]
  field_simp
  ring

/-- **For large local dimension the front moves with the speed of the light cone.** -/
theorem tendsto_edgeSpeed :
    Tendsto (fun d : ℕ => ((d : ℝ) ^ 2 - 1) / ((d : ℝ) ^ 2 + 1)) atTop (𝓝 1) := by
  have h : Tendsto (fun d : ℕ => (d : ℝ) ^ 2 + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub (h.inv_tendsto_atTop.const_mul 2)
  rw [mul_zero, sub_zero] at h2
  refine h2.congr fun d => ?_
  have h' : (d : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  rw [Pi.inv_apply]
  field_simp
  ring

end PhysicsMath.QuantumMechanics.QuantumCircuits

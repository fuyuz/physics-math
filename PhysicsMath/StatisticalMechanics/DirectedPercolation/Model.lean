module

public import Mathlib.Data.Finset.Image
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence
public import PhysicsMath.Mathematics.BernoulliMean

/-!
# The model of Domany and Kinzel

Sites `x ∈ ℤ` are active or not, and time goes in steps. The parents of the site `y` at the time
`n + 1` are the sites `y - 1` and `y` at the time `n`. Given the active set at the time `n`, the
sites at the time `n + 1` become active independently: with probability `p₁` if exactly one parent
is active, with probability `p₂` if both are, and never if none is. The empty set is a state that
cannot be left. This is a Markov chain on the finite subsets of `ℤ`; its transition operator is
`dkStep p₁ p₂`. Bond percolation in one direction is the case `p₂ = 1 - (1 - p₁)²`
(`Bonds.lean`), compact directed percolation the case `p₂ = 1` (`Compact.lean`).

## Physical assumptions
The rule of motion of the chain described above. It is the description of the system.

## Main definitions
- `candidates A`, `activation p₁ p₂ A`: who can become active, and with which probability
- `dkStep p₁ p₂ f A`: the mean of `f` after one step from `A`
- `survivalUpTo p₁ p₂ n A`: the probability that somebody is active after `n` steps
- `survival p₁ p₂ A`: the limit, the probability of never dying out

## Main results
- `dkStep_mono`: **the monotone coupling** in the parameters and in the initial set
- `monotone_survivalUpTo`, `antitone_survivalUpTo`, `tendsto_survivalUpTo`
- `survival_mono`: survival grows with `p₁ ≤ p₂` and with the initial set
- `survivalUpTo_le_pow`: `P(active after n steps) ≤ |A| (max (2p₁) p₂) ^ n`

## Not covered
The critical exponents.

## References
- E. Domany, W. Kinzel, *Equivalence of Cellular Automata to Ising Models and Directed
  Percolation*, Phys. Rev. Lett. **53**, 311 (1984)
- H. Hinrichsen, *Non-equilibrium critical phenomena and phase transitions into absorbing states*,
  Adv. Phys. **49**, 815 (2000)
-/

@[expose] public section

open Finset Filter
open scoped Topology
open PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.DirectedPercolation

variable {p₁ p₂ q₁ q₂ : ℝ} {A A' : Finset ℤ} {f g : Finset ℤ → ℝ}

/-- The sites with at least one active parent: `A` and `A + 1`. -/
def candidates (A : Finset ℤ) : Finset ℤ := A ∪ A.image (· + 1)

theorem mem_candidates {y : ℤ} : y ∈ candidates A ↔ y ∈ A ∨ y - 1 ∈ A := by
  simp only [candidates, mem_union, mem_image]
  refine or_congr_right ⟨?_, fun h => ⟨y - 1, h, sub_add_cancel y 1⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [add_sub_cancel_right]

theorem candidates_mono (h : A ⊆ A') : candidates A ⊆ candidates A' :=
  union_subset_union h (image_subset_image h)

/-- The probability that the site `y` becomes active: `p₂` with two active parents, `p₁` with one,
and `0` with none. -/
def activation (p₁ p₂ : ℝ) (A : Finset ℤ) (y : ℤ) : ℝ :=
  if y ∈ A ∧ y - 1 ∈ A then p₂ else if y ∈ A ∨ y - 1 ∈ A then p₁ else 0

theorem activation_of_notMem {y : ℤ} (h : y ∉ candidates A) : activation p₁ p₂ A y = 0 := by
  rw [mem_candidates, not_or] at h
  simp [activation, h.1, h.2]

theorem activation_nonneg (h1 : 0 ≤ p₁) (h2 : 0 ≤ p₂) (y : ℤ) : 0 ≤ activation p₁ p₂ A y := by
  unfold activation
  split_ifs
  exacts [h2, h1, le_rfl]

theorem activation_le_one (h1 : p₁ ≤ 1) (h2 : p₂ ≤ 1) (y : ℤ) : activation p₁ p₂ A y ≤ 1 := by
  unfold activation
  split_ifs
  exacts [h2, h1, zero_le_one]

/-- The activation probability grows with the parameters and with the active set, if two parents
are at least as good as one. -/
theorem activation_mono (h0 : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (h1 : p₁ ≤ q₁) (h2 : p₂ ≤ q₂)
    (h : A ⊆ A') (y : ℤ) : activation p₁ p₂ A y ≤ activation q₁ q₂ A' y := by
  have hA : y ∈ A → y ∈ A' := fun c => h c
  have hA' : y - 1 ∈ A → y - 1 ∈ A' := fun c => h c
  unfold activation
  by_cases a : y ∈ A <;> by_cases b : y - 1 ∈ A <;> by_cases c : y ∈ A' <;>
    by_cases d : y - 1 ∈ A' <;> simp_all <;> linarith

/-- **One step of the chain**: the mean of `f` over the next active set. -/
def dkStep (p₁ p₂ : ℝ) (f : Finset ℤ → ℝ) (A : Finset ℤ) : ℝ :=
  bernoulliMean (candidates A) (activation p₁ p₂ A) f

/-- Nobody becomes active from the empty set. -/
@[simp]
theorem dkStep_empty (f : Finset ℤ → ℝ) : dkStep p₁ p₂ f ∅ = f ∅ := by
  simp [dkStep, candidates]

theorem dkStep_const (c : ℝ) : dkStep p₁ p₂ (fun _ => c) = fun _ => c :=
  funext fun _ => bernoulliMean_const _ _ c

theorem dkStep_le_of_le (h1 : 0 ≤ p₁) (h1' : p₁ ≤ 1) (h2 : 0 ≤ p₂) (h2' : p₂ ≤ 1) (h : f ≤ g) :
    dkStep p₁ p₂ f ≤ dkStep p₁ p₂ g := fun _ =>
  bernoulliMean_le_of_le (fun y _ => activation_nonneg h1 h2 y)
    (fun y _ => activation_le_one h1' h2' y) fun B _ => h B

/-- **The monotone coupling**: for `0 ≤ p₁ ≤ p₂ ≤ 1` the mean of an increasing function after one
step grows with both parameters and with the initial set. -/
theorem dkStep_mono (hf : Monotone f) (h0 : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (h1 : p₁ ≤ q₁) (h2 : p₂ ≤ q₂)
    (hq : q₁ ≤ q₂) (hq1 : q₂ ≤ 1) (h : A ⊆ A') : dkStep p₁ p₂ f A ≤ dkStep q₁ q₂ f A' := by
  unfold dkStep
  rw [← bernoulliMean_subset (candidates_mono h) (r := activation p₁ p₂ A)
    (fun y _ hy => activation_of_notMem hy)]
  exact bernoulliMean_mono hf (fun y _ => activation_nonneg h0 (h0.trans h12) y)
    (fun y _ => activation_le_one (hq.trans hq1) hq1 y)
    fun y _ => activation_mono h0 h12 h1 h2 h y

/-- The indicator of the event that somebody is active. -/
def alive (A : Finset ℤ) : ℝ := if A.Nonempty then 1 else 0

theorem monotone_alive : Monotone alive := fun A B h => by
  unfold alive
  split_ifs with h1 h2
  exacts [le_rfl, absurd (h1.mono h) h2, zero_le_one, le_rfl]

/-- The probability that somebody is active `n` steps after the set `A` was. -/
def survivalUpTo (p₁ p₂ : ℝ) (n : ℕ) (A : Finset ℤ) : ℝ := (dkStep p₁ p₂)^[n] alive A

@[simp]
theorem survivalUpTo_zero (A : Finset ℤ) : survivalUpTo p₁ p₂ 0 A = alive A := rfl

theorem survivalUpTo_succ (n : ℕ) :
    survivalUpTo p₁ p₂ (n + 1) = dkStep p₁ p₂ (survivalUpTo p₁ p₂ n) := by
  funext A
  rw [survivalUpTo, Function.iterate_succ_apply']
  rfl

@[simp]
theorem survivalUpTo_empty (n : ℕ) : survivalUpTo p₁ p₂ n ∅ = 0 := by
  induction n with
  | zero => simp [alive]
  | succ n ih => rw [survivalUpTo_succ, dkStep_empty, ih]

theorem survivalUpTo_mem_Icc (h1 : 0 ≤ p₁) (h1' : p₁ ≤ 1) (h2 : 0 ≤ p₂) (h2' : p₂ ≤ 1) (n : ℕ)
    (A : Finset ℤ) : survivalUpTo p₁ p₂ n A ∈ Set.Icc 0 1 := by
  induction n generalizing A with
  | zero =>
    rw [survivalUpTo_zero, alive]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [survivalUpTo_succ]
    constructor
    · refine le_trans (le_of_eq (congrFun (dkStep_const (p₁ := p₁) (p₂ := p₂) 0) A).symm) ?_
      exact dkStep_le_of_le h1 h1' h2 h2' (fun B => (ih B).1) A
    · refine le_trans ?_ (le_of_eq (congrFun (dkStep_const (p₁ := p₁) (p₂ := p₂) 1) A))
      exact dkStep_le_of_le h1 h1' h2 h2' (fun B => (ih B).2) A

/-- Survival for a longer time is less probable. -/
theorem antitone_survivalUpTo (h1 : 0 ≤ p₁) (h1' : p₁ ≤ 1) (h2 : 0 ≤ p₂) (h2' : p₂ ≤ 1)
    (A : Finset ℤ) : Antitone fun n => survivalUpTo p₁ p₂ n A := by
  refine antitone_nat_of_succ_le fun n => ?_
  induction n generalizing A with
  | zero =>
    rcases A.eq_empty_or_nonempty with rfl | h
    · simp
    · exact (survivalUpTo_mem_Icc h1 h1' h2 h2' _ A).2.trans_eq (by simp [alive, h])
  | succ n ih =>
    change survivalUpTo p₁ p₂ (n + 2) A ≤ survivalUpTo p₁ p₂ (n + 1) A
    rw [congrFun (survivalUpTo_succ (n + 1)) A, congrFun (survivalUpTo_succ n) A]
    exact dkStep_le_of_le h1 h1' h2 h2' (fun B => ih B) A

/-- The probability of **survival**: somebody is active at all times. -/
noncomputable def survival (p₁ p₂ : ℝ) (A : Finset ℤ) : ℝ := ⨅ n, survivalUpTo p₁ p₂ n A

theorem tendsto_survivalUpTo (h1 : 0 ≤ p₁) (h1' : p₁ ≤ 1) (h2 : 0 ≤ p₂) (h2' : p₂ ≤ 1)
    (A : Finset ℤ) :
    Tendsto (fun n => survivalUpTo p₁ p₂ n A) atTop (𝓝 (survival p₁ p₂ A)) :=
  tendsto_atTop_ciInf (antitone_survivalUpTo h1 h1' h2 h2' A)
    ⟨0, Set.forall_mem_range.2 fun n => (survivalUpTo_mem_Icc h1 h1' h2 h2' n A).1⟩

/-- A larger active set survives more probably. -/
theorem monotone_survivalUpTo (h0 : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (h2 : p₂ ≤ 1) (n : ℕ) :
    Monotone (survivalUpTo p₁ p₂ n) := by
  induction n with
  | zero => exact monotone_alive
  | succ n ih =>
    intro A A' h
    rw [survivalUpTo_succ]
    exact dkStep_mono ih h0 h12 le_rfl le_rfl h12 h2 h

/-- For `0 ≤ p₁ ≤ p₂ ≤ 1` survival up to a time grows with the parameters and the initial set. -/
theorem survivalUpTo_mono (h0 : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (h1 : p₁ ≤ q₁) (h2 : p₂ ≤ q₂)
    (hq : q₁ ≤ q₂) (hq1 : q₂ ≤ 1) (n : ℕ) (h : A ⊆ A') :
    survivalUpTo p₁ p₂ n A ≤ survivalUpTo q₁ q₂ n A' := by
  have hp1 : p₂ ≤ 1 := h2.trans hq1
  induction n generalizing A A' with
  | zero => exact monotone_alive h
  | succ n ih =>
    rw [survivalUpTo_succ, survivalUpTo_succ]
    exact (dkStep_le_of_le h0 (h12.trans hp1) (h0.trans h12) hp1 (fun B => ih subset_rfl) A).trans
      (dkStep_mono (monotone_survivalUpTo (h0.trans h1) hq hq1 n) h0 h12 h1 h2 hq hq1 h)

theorem survival_mono (h0 : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (h1 : p₁ ≤ q₁) (h2 : p₂ ≤ q₂) (hq : q₁ ≤ q₂)
    (hq1 : q₂ ≤ 1) (h : A ⊆ A') : survival p₁ p₂ A ≤ survival q₁ q₂ A' := by
  have hp2 : p₂ ≤ 1 := h2.trans hq1
  refine ciInf_mono ⟨0, Set.forall_mem_range.2 fun n => ?_⟩ fun n =>
    survivalUpTo_mono h0 h12 h1 h2 hq hq1 n h
  exact (survivalUpTo_mem_Icc h0 (h12.trans hp2) (h0.trans h12) hp2 n A).1

/-- With `r = max (2p₁) p₂` the mean number of active sites grows at most by the factor `r` in a
step, so survival up to the time `n` has at most the probability `|A| rⁿ`. -/
theorem survivalUpTo_le_pow (h1 : 0 ≤ p₁) (h1' : p₁ ≤ 1) (h2 : 0 ≤ p₂) (h2' : p₂ ≤ 1) (n : ℕ)
    (A : Finset ℤ) : survivalUpTo p₁ p₂ n A ≤ A.card * (max (2 * p₁) p₂) ^ n := by
  set r := max (2 * p₁) p₂ with hr
  have hr0 : 0 ≤ r := h2.trans (le_max_right _ _)
  induction n generalizing A with
  | zero =>
    rw [survivalUpTo_zero, pow_zero, mul_one, alive]
    split_ifs with h
    · exact_mod_cast h.card_pos
    · exact Nat.cast_nonneg _
  | succ n ih =>
    have hsum : ∑ y ∈ candidates A, activation p₁ p₂ A y ≤ r * A.card := by
      set I : ℤ → ℝ := fun y => if y ∈ A then 1 else 0 with hI
      have key : ∀ y ∈ candidates A, activation p₁ p₂ A y ≤ r / 2 * (I y + I (y - 1)) := by
        intro y _
        have e1 : p₁ ≤ r / 2 := by
          have := le_max_left (2 * p₁) p₂
          rw [← hr] at this
          linarith
        have e2 : p₂ ≤ r := le_max_right _ _
        unfold activation
        by_cases a : y ∈ A <;> by_cases b : y - 1 ∈ A <;> simp [hI, a, b] <;> linarith
      have c1 : ∑ y ∈ candidates A, I y = A.card := by
        rw [hI, sum_boole, filter_mem_eq_inter,
          inter_eq_right.2 (show A ⊆ candidates A from subset_union_left)]
      have c2 : ∑ y ∈ candidates A, I (y - 1) = A.card := by
        have h : (candidates A).filter (fun y => y - 1 ∈ A) = A.image (· + 1) := by
          ext y
          simp only [mem_filter, mem_candidates, mem_image]
          constructor
          · exact fun h => ⟨y - 1, h.2, sub_add_cancel y 1⟩
          · rintro ⟨x, hx, rfl⟩
            simp [hx]
        rw [hI, sum_boole, h, card_image_of_injective _ (add_left_injective 1)]
      refine (sum_le_sum key).trans_eq ?_
      rw [← mul_sum, sum_add_distrib, c1, c2]
      ring
    rw [survivalUpTo_succ]
    refine (dkStep_le_of_le h1 h1' h2 h2' (g := fun B => r ^ n * B.card)
      (fun B => (ih B).trans_eq (mul_comm _ _)) A).trans ?_
    rw [dkStep, bernoulliMean_const_mul, bernoulliMean_card, pow_succ, mul_comm (A.card : ℝ),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum (pow_nonneg hr0 n)

end PhysicsMath.StatisticalMechanics.DirectedPercolation

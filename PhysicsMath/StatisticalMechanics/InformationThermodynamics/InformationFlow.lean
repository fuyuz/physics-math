module

public import Mathlib.Algebra.BigOperators.Fin
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.Basic
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.ExponentialAverage

/-!
# Information flow between two interacting systems

Two systems `X` and `Y` with finitely many states evolve step by step. In step `k + 1` the system
`X` jumps with a probability that depends on its own state and on the history `y_0, …, y_k` of `Y`,
and `Y` jumps with a probability that depends on its own history and on the state `x_k`. Then the
entropy production `σ` of `X` together with its heat bath satisfies the integral fluctuation theorem
`⟨exp (-σ + Θ)⟩ = 1`, and hence `⟨σ⟩ ≥ ⟨Θ⟩`, where

`Θ = I(x_N : y_0 … y_N) - I(x_0 : y_0) - ∑ₖ i(x_k → y_{k+1} | y_0 … y_k)`

is the change of the mutual information minus the transfer entropy from `X` to `Y`. This is the
theorem of Ito and Sagawa for two systems.

## Physical assumptions
No postulate is added. The process is defined by its path probability `jointPathProb`: given the
past, the next states of `X` and `Y` are independent, and each depends on the other system only
through its past (the causal structure). The entropy of the bath of `X` in a jump `x → x'` is
`log (P x x' / P x' x)`, with the jump probabilities `P` for the same history of `Y`. This is its
physical meaning if the jumps satisfy detailed balance with respect to the energy that `X` has
during the step, as `IsDetailedBalance` of `FluctuationTheorems`; the theorems do not need it.

## Restriction
Discrete time, finitely many states, two systems (not a general causal network). The mutual
information at the end is with the whole history of `Y`, not only with its last state.

## Main definitions
- `jointPathProb`: the probability of a pair of trajectories
- `marginalProb f a`: the probability that `f` takes the value `a`
- `entropyProduction`, `transferEntropy`, `initialInformation`, `finalInformation`,
  `informationBalance` (`Θ`): the pointwise quantities

## Main results
- `marginalProb_step`: the jump probability of `Y` is its conditional probability
- `expect_exp_neg_entropyProduction_add_le_one`: `⟨exp (-σ + Θ)⟩ ≤ 1`
- `expect_exp_neg_entropyProduction_add`: `⟨exp (-σ + Θ)⟩ = 1` if all initial states and jumps of
  `Y` are possible and the jumps of `X` can be reversed
- `expect_informationBalance_le`: **`⟨Θ⟩ ≤ ⟨σ⟩`**

## References
- S. Ito, T. Sagawa, *Information thermodynamics on causal networks*, Phys. Rev. Lett. **111**,
  180603 (2013)
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.InformationThermodynamics

open Canonical FluctuationTheorems

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {N : ℕ}

/-- The history `y_0, …, y_k` of the trajectory `y` before step `k + 1`. -/
def history (y : Fin (N + 1) → κ) (k : Fin N) : Fin (k.val + 1) → κ :=
  fun j => y ⟨j.val, by omega⟩

/-- Jump probabilities of `X`: `P k h x x'` is the probability of `x → x'` in step `k + 1` if the
history of `Y` is `h`. -/
abbrev SystemKernel (ι κ : Type*) (N : ℕ) := (k : Fin N) → (Fin (k.val + 1) → κ) → ι → ι → ℝ

/-- Jump probabilities of `Y`: `Q k h x y'` is the probability that `y_{k+1} = y'` if the history of
`Y` is `h` and `X` is in the state `x`. -/
abbrev MemoryKernel (ι κ : Type*) (N : ℕ) := (k : Fin N) → (Fin (k.val + 1) → κ) → ι → κ → ℝ

/-- The probability of the trajectory `s.1` of `X` together with the trajectory `s.2` of `Y`, from
the initial joint distribution `p`. -/
def jointPathProb (p : ι → κ → ℝ) (P : SystemKernel ι κ N) (Q : MemoryKernel ι κ N)
    (s : (Fin (N + 1) → ι) × (Fin (N + 1) → κ)) : ℝ :=
  p (s.1 0) (s.2 0) * ∏ k : Fin N,
    (P k (history s.2 k) (s.1 k.castSucc) (s.1 k.succ)
      * Q k (history s.2 k) (s.1 k.castSucc) (s.2 k.succ))

/-- The hypotheses that make `jointPathProb` a probability distribution. -/
structure IsInteractingProcess (p : ι → κ → ℝ) (P : SystemKernel ι κ N)
    (Q : MemoryKernel ι κ N) : Prop where
  /-- The initial joint distribution is a probability distribution. -/
  initial : IsDistribution fun z : ι × κ => p z.1 z.2
  /-- The jumps of `X` are given by transition matrices. -/
  system : ∀ k h, IsTransitionMatrix (P k h)
  memory_nonneg : ∀ k h x y, 0 ≤ Q k h x y
  memory_sum : ∀ k h x, ∑ y, Q k h x y = 1

variable {p : ι → κ → ℝ} {P : SystemKernel ι κ N} {Q : MemoryKernel ι κ N}

omit [Fintype ι] [Fintype κ] in
/-- The path probabilities are nonnegative. -/
theorem jointPathProb_nonneg (hp : ∀ x y, 0 ≤ p x y) (hP : ∀ k h x x', 0 ≤ P k h x x')
    (hQ : ∀ k h x y, 0 ≤ Q k h x y) (s : (Fin (N + 1) → ι) × (Fin (N + 1) → κ)) :
    0 ≤ jointPathProb p P Q s :=
  mul_nonneg (hp _ _) (Finset.prod_nonneg fun _ _ => mul_nonneg (hP _ _ _ _) (hQ _ _ _ _))

/-! ### Removing the last step -/

/-- The sum over trajectories with `N + 2` states, split into the last state and the rest. -/
private theorem sum_snoc {α : Type*} [Fintype α] {M : ℕ} (f : (Fin (M + 1) → α) → ℝ) :
    ∑ x, f x = ∑ x : Fin M → α, ∑ a, f (Fin.snoc x a) := by
  rw [← (Fin.snocEquiv fun _ : Fin (M + 1) => α).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

section Step

variable {P : SystemKernel ι κ (N + 1)} {Q : MemoryKernel ι κ (N + 1)}

omit [Fintype ι] [Fintype κ] in
private theorem jointPathProb_snoc (x : Fin (N + 1) → ι) (a : ι) (y : Fin (N + 1) → κ) (b : κ) :
    jointPathProb p P Q (Fin.snoc x a, Fin.snoc y b)
      = jointPathProb p (fun k => P k.castSucc) (fun k => Q k.castSucc) (x, y)
        * (P (Fin.last N) y (x (Fin.last N)) a * Q (Fin.last N) y (x (Fin.last N)) b) := by
  have hy : ∀ k : Fin (N + 1), history (Fin.snoc (α := fun _ => κ) y b) k
      = fun j => y ⟨j.val, by omega⟩ := fun k => by
    funext j
    exact Fin.snoc_castSucc (α := fun _ => κ) b y ⟨j.val, by omega⟩
  have h0x : (Fin.snoc (α := fun _ => ι) x a) 0 = x 0 := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  have h0y : (Fin.snoc (α := fun _ => κ) y b) 0 = y 0 := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  simp only [jointPathProb, hy, h0x, h0y]
  rw [Fin.prod_univ_castSucc, mul_assoc]
  congr 2
  · refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
    rfl
  · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
    rfl

private theorem expect_snoc (g : (Fin (N + 2) → ι) × (Fin (N + 2) → κ) → ℝ) :
    expect (jointPathProb p P Q) g
      = ∑ x : Fin (N + 1) → ι, ∑ y : Fin (N + 1) → κ,
          jointPathProb p (fun k => P k.castSucc) (fun k => Q k.castSucc) (x, y)
          * ∑ a, ∑ b, P (Fin.last N) y (x (Fin.last N)) a * Q (Fin.last N) y (x (Fin.last N)) b
            * g (Fin.snoc x a, Fin.snoc y b) := by
  rw [expect, Fintype.sum_prod_type, sum_snoc]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ∀ a, ∑ y : Fin (N + 2) → κ,
        jointPathProb p P Q (Fin.snoc x a, y) * g (Fin.snoc x a, y)
      = ∑ y : Fin (N + 1) → κ, ∑ b,
        jointPathProb p P Q (Fin.snoc x a, Fin.snoc y b) * g (Fin.snoc x a, Fin.snoc y b) :=
    fun a => sum_snoc _
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [jointPathProb_snoc]
  ring

/-- An observable of the states before the last step and of the new state of `Y`. -/
private theorem expect_memory_last (hP : ∀ k h, IsTransitionMatrix (P k h))
    (g : (Fin (N + 1) → ι) → (Fin (N + 1) → κ) → κ → ℝ) :
    expect (jointPathProb p P Q)
        (fun s => g (Fin.init s.1) (Fin.init s.2) (s.2 (Fin.last (N + 1))))
      = expect (jointPathProb p (fun k => P k.castSucc) (fun k => Q k.castSucc))
          fun s => ∑ b, Q (Fin.last N) s.2 (s.1 (Fin.last N)) b * g s.1 s.2 b := by
  rw [expect_snoc, expect, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Fin.init_snoc, Fin.snoc_last, mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul, (hP _ _).sum_row, one_mul]

/-- An observable that does not depend on the last step. -/
private theorem expect_init (hP : ∀ k h, IsTransitionMatrix (P k h))
    (hQ : ∀ k h x, ∑ y, Q k h x y = 1) (g : (Fin (N + 1) → ι) → (Fin (N + 1) → κ) → ℝ) :
    expect (jointPathProb p P Q) (fun s => g (Fin.init s.1) (Fin.init s.2))
      = expect (jointPathProb p (fun k => P k.castSucc) (fun k => Q k.castSucc))
          fun s => g s.1 s.2 := by
  rw [expect_memory_last hP fun x y _ => g x y]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only
  rw [← Finset.sum_mul, hQ, one_mul]

end Step

/-- The initial states have the distribution `p`. -/
theorem expect_initial (hP : ∀ k h, IsTransitionMatrix (P k h))
    (hQ : ∀ k h x, ∑ y, Q k h x y = 1) (g : ι → κ → ℝ) :
    expect (jointPathProb p P Q) (fun s => g (s.1 0) (s.2 0)) = ∑ x, ∑ y, p x y * g x y := by
  induction N with
  | zero =>
    rw [expect, Fintype.sum_prod_type,
      ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← (Equiv.funUnique (Fin 1) κ).symm.sum_comp]
    exact Finset.sum_congr rfl fun b _ => by simp [jointPathProb]
  | succ N ih =>
    have h := expect_init (p := p) hP hQ fun x y => g (x 0) (y 0)
    -- `Fin.init z 0` is `z 0`
    exact h.trans (ih (fun k h => hP k.castSucc h) fun k h x => hQ k.castSucc h x)

/-- The path probabilities add up to one. -/
theorem isDistribution_jointPathProb (h : IsInteractingProcess p P Q) :
    IsDistribution (jointPathProb p P Q) := by
  refine ⟨jointPathProb_nonneg (fun x y => h.initial.nonneg (x, y))
    (fun k g => (h.system k g).nonneg) h.memory_nonneg, ?_⟩
  have h1 := expect_initial (p := p) h.system h.memory_sum fun _ _ => 1
  simp only [expect, mul_one] at h1
  rw [h1, ← h.initial.sum_eq_one, Fintype.sum_prod_type]

/-- **The new state of `Y` has the distribution given by its jump probabilities**, whatever
`X` and `Y` did before. -/
theorem expect_memory (hP : ∀ k h, IsTransitionMatrix (P k h))
    (hQ : ∀ k h x, ∑ y, Q k h x y = 1) (k : Fin N)
    (F : (Fin (k.val + 1) → κ) → ι → κ → ℝ) :
    expect (jointPathProb p P Q) (fun s => F (history s.2 k) (s.1 k.castSucc) (s.2 k.succ))
      = expect (jointPathProb p P Q) fun s => ∑ b,
          Q k (history s.2 k) (s.1 k.castSucc) b * F (history s.2 k) (s.1 k.castSucc) b := by
  induction N with
  | zero => exact k.elim0
  | succ N ih =>
    cases k using Fin.lastCases with
    | last =>
      have h1 := expect_memory_last (p := p) (Q := Q) hP
        fun x y b => F y (x (Fin.last N)) b
      have h2 := expect_init (p := p) hP hQ
        fun x y => ∑ b, Q (Fin.last N) y (x (Fin.last N)) b * F y (x (Fin.last N)) b
      exact h1.trans h2.symm
    | cast j =>
      have h1 := expect_init (p := p) hP hQ
        fun x y => F (history y j) (x j.castSucc) (y j.succ)
      have h2 := expect_init (p := p) hP hQ
        fun x y => ∑ b, Q j.castSucc (history y j) (x j.castSucc) b
          * F (history y j) (x j.castSucc) b
      have h3 := ih (P := fun k => P k.castSucc) (Q := fun k => Q k.castSucc)
        (fun k h => hP k.castSucc h) (fun k h x => hQ k.castSucc h x) j F
      exact h1.trans (h3.trans h2.symm)

/-! ### Probabilities of parts of the trajectories -/

section Marginal

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The probability that the quantity `f` of the trajectories takes the value `a`. -/
def marginalProb (p : ι → κ → ℝ) (P : SystemKernel ι κ N) (Q : MemoryKernel ι κ N)
    (f : (Fin (N + 1) → ι) × (Fin (N + 1) → κ) → α) (a : α) : ℝ :=
  expect (jointPathProb p P Q) fun s => if f s = a then 1 else 0

/-- Two descriptions of the same event have the same probability. -/
theorem marginalProb_congr {f : (Fin (N + 1) → ι) × (Fin (N + 1) → κ) → α}
    {g : (Fin (N + 1) → ι) × (Fin (N + 1) → κ) → β} {a : α} {b : β}
    (h : ∀ s, f s = a ↔ g s = b) : marginalProb p P Q f a = marginalProb p P Q g b := by
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [h s]

/-- The expectation value of a function of `f` in terms of the probabilities of `f`. -/
theorem expect_comp [Fintype α] (f : (Fin (N + 1) → ι) × (Fin (N + 1) → κ) → α) (g : α → ℝ) :
    expect (jointPathProb p P Q) (fun s => g (f s)) = ∑ a, marginalProb p P Q f a * g a := by
  simp only [marginalProb, expect, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [mul_ite, ite_mul]

/-- The probability of the value that a possible trajectory takes is positive. -/
theorem marginalProb_pos (h : ∀ s, 0 ≤ jointPathProb p P Q s)
    (f : (Fin (N + 1) → ι) × (Fin (N + 1) → κ) → α)
    {s : (Fin (N + 1) → ι) × (Fin (N + 1) → κ)} (hs : jointPathProb p P Q s ≠ 0) :
    0 < marginalProb p P Q f (f s) := by
  refine Finset.sum_pos' (fun t _ => mul_nonneg (h t) (ite_nonneg zero_le_one le_rfl))
    ⟨s, Finset.mem_univ _, ?_⟩
  dsimp only
  rw [ite_eq_left rfl, mul_one]
  exact (h s).lt_of_ne' hs

omit [DecidableEq α] in
/-- **The jump probability of `Y` is its conditional probability** given the whole past:
`p(y_0 … y_k, x_k, y_{k+1}) = p(y_0 … y_k, x_k) Q(y_{k+1} | y_0 … y_k, x_k)`. -/
theorem marginalProb_step [DecidableEq ι] [DecidableEq κ]
    (hP : ∀ k h, IsTransitionMatrix (P k h)) (hQ : ∀ k h x, ∑ y, Q k h x y = 1) (k : Fin N)
    (h : Fin (k.val + 1) → κ) (a : ι) (b : κ) :
    marginalProb p P Q (fun s => (history s.2 k, s.1 k.castSucc, s.2 k.succ)) (h, a, b)
      = marginalProb p P Q (fun s => (history s.2 k, s.1 k.castSucc)) (h, a) * Q k h a b := by
  have h1 := expect_memory (p := p) hP hQ k
    fun h' a' b' => if (h', a', b') = (h, a, b) then 1 else 0
  rw [marginalProb, h1, marginalProb, expect, expect, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_assoc]
  congr 1
  by_cases hs : (history s.2 k, s.1 k.castSucc) = (h, a)
  · obtain ⟨hh, ha⟩ := Prod.mk.inj hs
    simp [hh, ha]
  · have : ∀ b', (history s.2 k, s.1 k.castSucc, b') ≠ (h, a, b) := fun b' e => hs (by
      simp only [Prod.mk.injEq] at e ⊢
      exact ⟨e.1, e.2.1⟩)
    simp [hs, this]

end Marginal

/-! ### Entropy production and information -/

variable [DecidableEq ι] [DecidableEq κ]
variable (p P Q) (s : (Fin (N + 1) → ι) × (Fin (N + 1) → κ))

/-- The **entropy production** of `X` with its bath along a trajectory: the change of `-log p(x)`
plus the entropy `∑ log (P x x' / P x' x)` given to the bath. -/
noncomputable def entropyProduction : ℝ :=
  log (marginalProb p P Q (fun t => t.1 0) (s.1 0))
    - log (marginalProb p P Q (fun t => t.1 (Fin.last N)) (s.1 (Fin.last N)))
    + ∑ k : Fin N, log (P k (history s.2 k) (s.1 k.castSucc) (s.1 k.succ)
      / P k (history s.2 k) (s.1 k.succ) (s.1 k.castSucc))

/-- The pointwise **transfer entropy** from `X` to `Y` in step `k + 1`:
`log (p(y_{k+1} | x_k, y_0 … y_k) / p(y_{k+1} | y_0 … y_k))`. -/
noncomputable def transferEntropy (k : Fin N) : ℝ :=
  log (marginalProb p P Q (fun t => (history t.2 k, t.1 k.castSucc, t.2 k.succ))
        (history s.2 k, s.1 k.castSucc, s.2 k.succ)
      / marginalProb p P Q (fun t => (history t.2 k, t.1 k.castSucc))
        (history s.2 k, s.1 k.castSucc))
    - log (marginalProb p P Q (fun t => (history t.2 k, t.2 k.succ)) (history s.2 k, s.2 k.succ)
      / marginalProb p P Q (fun t => history t.2 k) (history s.2 k))

/-- The pointwise mutual information `log (p(x_0, y_0) / (p(x_0) p(y_0)))` at the start. -/
noncomputable def initialInformation : ℝ :=
  log (marginalProb p P Q (fun t => (t.1 0, t.2 0)) (s.1 0, s.2 0)
    / (marginalProb p P Q (fun t => t.1 0) (s.1 0)
      * marginalProb p P Q (fun t => t.2 0) (s.2 0)))

/-- The pointwise mutual information at the end between `x_N` and the history of `Y`. -/
noncomputable def finalInformation : ℝ :=
  log (marginalProb p P Q (fun t => (t.1 (Fin.last N), t.2)) (s.1 (Fin.last N), s.2)
    / (marginalProb p P Q (fun t => t.1 (Fin.last N)) (s.1 (Fin.last N))
      * marginalProb p P Q (fun t => t.2) s.2))

/-- `Θ`: the change of the mutual information minus the transfer entropy. -/
noncomputable def informationBalance : ℝ :=
  finalInformation p P Q s - initialInformation p P Q s - ∑ k, transferEntropy p P Q s k

variable {p P Q s}

/-- The history up to the step `k` as a function of the step: the event `y_0 … y_m`. -/
private noncomputable def historyProb (p : ι → κ → ℝ) (P : SystemKernel ι κ N)
    (Q : MemoryKernel ι κ N) (y : Fin (N + 1) → κ) (m : Fin (N + 1)) : ℝ :=
  marginalProb p P Q (fun t => fun j : Fin (m.val + 1) => t.2 ⟨j.val, by omega⟩)
    fun j => y ⟨j.val, by omega⟩

/-- **The total transfer entropy** along a possible trajectory:
`∑ₖ log Q(y_{k+1} | y_0 … y_k, x_k) - log p(y_0 … y_N) + log p(y_0)`. -/
theorem sum_transferEntropy (h : IsInteractingProcess p P Q) (hs : jointPathProb p P Q s ≠ 0) :
    ∑ k, transferEntropy p P Q s k
      = (∑ k : Fin N, log (Q k (history s.2 k) (s.1 k.castSucc) (s.2 k.succ)))
        - log (marginalProb p P Q (fun t => t.2) s.2)
        + log (marginalProb p P Q (fun t => t.2 0) (s.2 0)) := by
  have hnn := (isDistribution_jointPathProb h).nonneg
  have hQ : ∀ k : Fin N, 0 < Q k (history s.2 k) (s.1 k.castSucc) (s.2 k.succ) := fun k => by
    refine (h.memory_nonneg _ _ _ _).lt_of_ne' ?_
    have := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hs) k (Finset.mem_univ _)
    exact right_ne_zero_of_mul this
  have hk : ∀ k : Fin N, transferEntropy p P Q s k
      = log (Q k (history s.2 k) (s.1 k.castSucc) (s.2 k.succ))
        - (log (historyProb p P Q s.2 k.succ) - log (historyProb p P Q s.2 k.castSucc)) := by
    intro k
    have h1 : marginalProb p P Q (fun t => (history t.2 k, t.2 k.succ))
        (history s.2 k, s.2 k.succ) = historyProb p P Q s.2 k.succ := by
      refine marginalProb_congr fun t => ?_
      rw [Prod.mk.injEq, funext_iff, funext_iff]
      constructor
      · rintro ⟨h1, h2⟩ ⟨j, hj⟩
        rcases (Nat.lt_succ_iff_lt_or_eq.mp hj) with hj' | hj'
        · exact h1 ⟨j, by simpa using hj'⟩
        · subst hj'
          exact h2
      · intro h1
        exact ⟨fun j => h1 ⟨j.val, by simp only [Fin.val_succ]; omega⟩,
          h1 ⟨k.val + 1, by simp⟩⟩
    have h2 : marginalProb p P Q (fun t => history t.2 k) (history s.2 k)
        = historyProb p P Q s.2 k.castSucc := rfl
    have h3 := marginalProb_pos hnn (fun t => (history t.2 k, t.1 k.castSucc)) hs
    have h4 := marginalProb_pos hnn (fun t => (history t.2 k, t.2 k.succ)) hs
    have h5 := marginalProb_pos hnn (fun t => history t.2 k) hs
    rw [h1] at h4
    rw [h2] at h5
    rw [transferEntropy, marginalProb_step h.system h.memory_sum, h1, h2,
      mul_div_cancel_left₀ _ h3.ne', log_div h4.ne' h5.ne']
  have hlast : historyProb p P Q s.2 (Fin.last N) = marginalProb p P Q (fun t => t.2) s.2 := by
    refine marginalProb_congr fun t => ?_
    rw [funext_iff, funext_iff]
    exact ⟨fun h j => h ⟨j.val, by have := j.isLt; simp only [Fin.val_last]; omega⟩,
      fun h j => h ⟨j.val, by have := j.isLt; simp only [Fin.val_last]; omega⟩⟩
  have hfirst : historyProb p P Q s.2 0 = marginalProb p P Q (fun t => t.2 0) (s.2 0) := by
    refine marginalProb_congr fun t => ?_
    rw [funext_iff]
    refine ⟨fun h => h ⟨0, by simp⟩, fun h j => ?_⟩
    have hj : (⟨j.val, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by
      have := j.isLt
      simp only [Fin.val_zero] at this ⊢
      omega)
    rw [hj]
    exact h
  simp only [hk, Finset.sum_sub_distrib]
  rw [← Finset.sum_sub_distrib (fun k : Fin N => log (historyProb p P Q s.2 k.succ)),
    sum_succ_sub_castSucc fun m => log (historyProb p P Q s.2 m), hlast, hfirst]
  ring

/-- The probability of the backward process: the final state of `X` and the history of `Y` are
drawn from their joint distribution, and `X` jumps backwards. -/
private def backwardProb (p : ι → κ → ℝ) (P : SystemKernel ι κ N) (Q : MemoryKernel ι κ N)
    (s : (Fin (N + 1) → ι) × (Fin (N + 1) → κ)) : ℝ :=
  marginalProb p P Q (fun t => (t.1 (Fin.last N), t.2)) (s.1 (Fin.last N), s.2)
    * ∏ k : Fin N, P k (history s.2 k) (s.1 k.succ) (s.1 k.castSucc)

omit [DecidableEq ι] in
private theorem sum_backward_chain (M : Fin N → ι → ι → ℝ) (hM : ∀ k, IsTransitionMatrix (M k))
    (g : ι → ℝ) :
    ∑ x : Fin (N + 1) → ι, g (x (Fin.last N)) * ∏ k, M k (x k.succ) (x k.castSucc)
      = ∑ a, g a := by
  induction N with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp
  | succ N ih =>
    rw [← (Fin.consEquiv fun _ : Fin (N + 2) => ι).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm, ← ih (fun k => M k.succ) fun k => hM _]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h : ∀ a, g (Fin.cons (α := fun _ => ι) a x (Fin.last (N + 1)))
        * ∏ k : Fin (N + 1), M k (Fin.cons (α := fun _ => ι) a x k.succ)
          (Fin.cons (α := fun _ => ι) a x k.castSucc)
        = (g (x (Fin.last N)) * ∏ k : Fin N, M k.succ (x k.succ) (x k.castSucc))
          * M 0 (x 0) a := fun a => by
      rw [Fin.prod_univ_succ]
      simp only [← Fin.succ_last, Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero,
        ← Fin.succ_castSucc]
      ring
    simp only [Fin.consEquiv_apply, h]
    rw [← Finset.mul_sum, (hM 0).sum_row, mul_one]

private theorem sum_backwardProb (h : IsInteractingProcess p P Q) :
    ∑ s, backwardProb p P Q s = 1 := by
  have h1 : ∀ y : Fin (N + 1) → κ, ∑ x : Fin (N + 1) → ι, backwardProb p P Q (x, y)
      = ∑ a, marginalProb p P Q (fun t => (t.1 (Fin.last N), t.2)) (a, y) := fun y =>
    sum_backward_chain (fun k => P k (history y k)) (fun k => h.system _ _)
      fun a => marginalProb p P Q (fun t => (t.1 (Fin.last N), t.2)) (a, y)
  have h2 := expect_comp (p := p) (P := P) (Q := Q) (fun t => (t.1 (Fin.last N), t.2))
    fun _ => 1
  simp only [expect, mul_one] at h2
  rw [(isDistribution_jointPathProb h).sum_eq_one, Fintype.sum_prod_type] at h2
  rw [Fintype.sum_prod_type_right]
  simp only [h1]
  rw [Finset.sum_comm]
  exact h2.symm

/-- On every possible trajectory, `P exp (-σ + Θ)` is the probability of the backward process. -/
private theorem jointPathProb_mul_exp (h : IsInteractingProcess p P Q)
    (hrev : ∀ k g x x', 0 < P k g x x' → 0 < P k g x' x) (hs : jointPathProb p P Q s ≠ 0) :
    jointPathProb p P Q s * exp (-entropyProduction p P Q s + informationBalance p P Q s)
      = backwardProb p P Q s := by
  have hnn := (isDistribution_jointPathProb h).nonneg
  obtain ⟨h0, hprod⟩ := mul_ne_zero_iff.mp hs
  have hp0 : 0 < p (s.1 0) (s.2 0) := (h.initial.nonneg (s.1 0, s.2 0)).lt_of_ne' h0
  have hF : ∀ k : Fin N, 0 < P k (history s.2 k) (s.1 k.castSucc) (s.1 k.succ) := fun k =>
    ((h.system _ _).nonneg _ _).lt_of_ne'
      (left_ne_zero_of_mul (Finset.prod_ne_zero_iff.mp hprod k (Finset.mem_univ _)))
  have hQ : ∀ k : Fin N, 0 < Q k (history s.2 k) (s.1 k.castSucc) (s.2 k.succ) := fun k =>
    (h.memory_nonneg _ _ _ _).lt_of_ne'
      (right_ne_zero_of_mul (Finset.prod_ne_zero_iff.mp hprod k (Finset.mem_univ _)))
  have hR : ∀ k : Fin N, 0 < P k (history s.2 k) (s.1 k.succ) (s.1 k.castSucc) := fun k =>
    hrev _ _ _ _ (hF k)
  have hinit : marginalProb p P Q (fun t => (t.1 0, t.2 0)) (s.1 0, s.2 0) = p (s.1 0) (s.2 0) := by
    have h1 := expect_initial (p := p) h.system h.memory_sum
      fun a b => if (a, b) = (s.1 0, s.2 0) then 1 else 0
    rw [marginalProb, h1, ← Fintype.sum_prod_type' fun a b =>
      p a b * if (a, b) = (s.1 0, s.2 0) then (1 : ℝ) else 0]
    simp
  have hx0 := marginalProb_pos hnn (fun t => t.1 0) hs
  have hxN := marginalProb_pos hnn (fun t => t.1 (Fin.last N)) hs
  have hy0 := marginalProb_pos hnn (fun t => t.2 0) hs
  have hy := marginalProb_pos hnn (fun t => t.2) hs
  have hxy := marginalProb_pos hnn (fun t => (t.1 (Fin.last N), t.2)) hs
  have hlog : -entropyProduction p P Q s + informationBalance p P Q s
      = log (marginalProb p P Q (fun t => (t.1 (Fin.last N), t.2)) (s.1 (Fin.last N), s.2))
        - log (p (s.1 0) (s.2 0))
        + (∑ k : Fin N, log (P k (history s.2 k) (s.1 k.succ) (s.1 k.castSucc)))
        - (∑ k : Fin N, log (P k (history s.2 k) (s.1 k.castSucc) (s.1 k.succ)))
        - ∑ k : Fin N, log (Q k (history s.2 k) (s.1 k.castSucc) (s.2 k.succ)) := by
    have hdiv : ∀ k : Fin N, log (P k (history s.2 k) (s.1 k.castSucc) (s.1 k.succ)
          / P k (history s.2 k) (s.1 k.succ) (s.1 k.castSucc))
        = log (P k (history s.2 k) (s.1 k.castSucc) (s.1 k.succ))
          - log (P k (history s.2 k) (s.1 k.succ) (s.1 k.castSucc)) := fun k =>
      log_div (hF k).ne' (hR k).ne'
    rw [informationBalance, sum_transferEntropy h hs, entropyProduction, finalInformation,
      initialInformation, hinit, log_div hxy.ne' (mul_pos hxN hy).ne',
      log_mul hxN.ne' hy.ne', log_div hp0.ne' (mul_pos hx0 hy0).ne', log_mul hx0.ne' hy0.ne']
    simp only [hdiv, Finset.sum_sub_distrib]
    ring
  rw [hlog, exp_sub, exp_sub, exp_add, exp_sub, exp_log hxy, exp_log hp0, exp_sum, exp_sum,
    exp_sum, jointPathProb, backwardProb, Finset.prod_mul_distrib]
  simp only [exp_log (hR _), exp_log (hF _), exp_log (hQ _)]
  have h1 : ∏ k : Fin N, P k (history s.2 k) (s.1 k.castSucc) (s.1 k.succ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => (hF k).ne'
  have h2 : ∏ k : Fin N, Q k (history s.2 k) (s.1 k.castSucc) (s.2 k.succ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => (hQ k).ne'
  have h3 := hp0.ne'
  field_simp

/-! ### The fluctuation theorem and the second law -/

/-- `⟨exp (-σ + Θ)⟩ ≤ 1`, if every possible jump of `X` can also be reversed. -/
theorem expect_exp_neg_entropyProduction_add_le_one (h : IsInteractingProcess p P Q)
    (hrev : ∀ k g x x', 0 < P k g x x' → 0 < P k g x' x) :
    expect (jointPathProb p P Q)
      (fun s => exp (-entropyProduction p P Q s + informationBalance p P Q s)) ≤ 1 := by
  rw [← sum_backwardProb h, expect]
  refine Finset.sum_le_sum fun s _ => ?_
  rcases eq_or_ne (jointPathProb p P Q s) 0 with hs | hs
  · rw [hs, zero_mul]
    refine mul_nonneg (Finset.sum_nonneg fun t _ => mul_nonneg
      ((isDistribution_jointPathProb h).nonneg t) (ite_nonneg zero_le_one le_rfl))
      (Finset.prod_nonneg fun k _ => (h.system _ _).nonneg _ _)
  · exact (jointPathProb_mul_exp h hrev hs).le

/-- **Integral fluctuation theorem with information flow**: `⟨exp (-σ + Θ)⟩ = 1`, if every initial
state and every jump of `Y` is possible and every possible jump of `X` can be reversed. -/
theorem expect_exp_neg_entropyProduction_add (h : IsInteractingProcess p P Q)
    (hp : ∀ x y, 0 < p x y) (hrev : ∀ k g x x', 0 < P k g x x' → 0 < P k g x' x)
    (hQ : ∀ k g x y, 0 < Q k g x y) :
    expect (jointPathProb p P Q)
      (fun s => exp (-entropyProduction p P Q s + informationBalance p P Q s)) = 1 := by
  rw [← sum_backwardProb h, expect]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases eq_or_ne (jointPathProb p P Q s) 0 with hs | hs
  · -- a trajectory that is impossible forward is also impossible backward
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1
      ((mul_eq_zero.1 hs).resolve_left (hp _ _).ne')
    have hf := (mul_eq_zero.1 hk).resolve_right (hQ _ _ _ _).ne'
    have hb : P k (history s.2 k) (s.1 k.succ) (s.1 k.castSucc) = 0 :=
      (((h.system _ _).nonneg _ _).eq_or_lt.resolve_right fun h0 =>
        (hrev _ _ _ _ h0).ne' hf).symm
    rw [hs, zero_mul, backwardProb, Finset.prod_eq_zero (Finset.mem_univ k) hb, mul_zero]
  · exact jointPathProb_mul_exp h hrev hs

/-- **Second law with information flow** (Ito–Sagawa): `⟨Θ⟩ ≤ ⟨σ⟩`. -/
theorem expect_informationBalance_le (h : IsInteractingProcess p P Q)
    (hrev : ∀ k g x x', 0 < P k g x x' → 0 < P k g x' x) :
    expect (jointPathProb p P Q) (informationBalance p P Q)
      ≤ expect (jointPathProb p P Q) (entropyProduction p P Q) := by
  have e : ∀ s, -(entropyProduction p P Q s - informationBalance p P Q s)
      = -entropyProduction p P Q s + informationBalance p P Q s := fun s => by ring
  have h1 := expect_nonneg_of_expect_exp_neg_le_one (isDistribution_jointPathProb h)
    (Y := fun s => entropyProduction p P Q s - informationBalance p P Q s)
    (by simp only [e]; exact expect_exp_neg_entropyProduction_add_le_one h hrev)
  simp only [expect, mul_sub, Finset.sum_sub_distrib, sub_nonneg] at h1
  exact h1

end PhysicsMath.StatisticalMechanics.InformationThermodynamics

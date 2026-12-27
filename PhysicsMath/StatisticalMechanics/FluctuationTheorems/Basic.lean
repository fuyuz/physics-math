module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import PhysicsMath.StatisticalMechanics.Canonical.Basic

/-!
# Trajectories of a driven system with discrete time

A system has finitely many microstates, the elements of a finite type `ι`. Time is discrete. The
energy functions `E k : ι → ℝ`, `k = 0, …, N`, are changed from outside (the *protocol*). Step
`k + 1` consists of two parts:

1. the energy function changes from `E k` to `E (k+1)` at a fixed microstate `x`, which costs the
   *work* `E (k+1) x - E k x`;
2. the microstate jumps from `x` to `y` with the transition matrix `M k` (the matrix written
   `M (k+1)` if one counts steps from one). The change of energy `E (k+1) y - E (k+1) x` is the
   *heat* absorbed from the bath.

A *trajectory* is `x : Fin (N+1) → ι`.

## Physical assumptions
This file contains definitions and their mathematical properties only. The Markov property is part
of the definition of `pathProb`: the probability of a jump depends only on the present microstate
(and on the step), not on the earlier history.

Not covered anywhere in this theory: continuous time, continuous state spaces, strong coupling to
the bath (the energy of the system is well defined on its own, and the energy exchanged in a jump is
heat), and quantum systems.

## Main definitions
- `IsTransitionMatrix`: nonnegative entries, rows adding up to one
- `evolve`: the distribution after each step
- `pathProb`: the probability of a trajectory
- `work`, `heat`
- `expect`, `prob`: expectation values and probabilities on a finite sample space

## Main results
- `work_add_heat`: the first law along every trajectory
- `isDistribution_pathProb`: trajectory probabilities are a probability distribution
- `sum_pathProb_mul_last`, `sum_pathProb_mul_step`: marginals of the trajectory distribution
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.FluctuationTheorems

open Canonical

variable {ι : Type*} [Fintype ι] {N : ℕ}

/-! ### Expectation values -/

/-- The expectation value `∑ P x * f x` of the observable `f` for the probabilities `P`. -/
def expect {α : Type*} [Fintype α] (P f : α → ℝ) : ℝ :=
  ∑ x, P x * f x

/-- The probability of the event `s` for the probabilities `P`. -/
def prob {α : Type*} [Fintype α] (P : α → ℝ) (s : α → Prop) [DecidablePred s] : ℝ :=
  ∑ x with s x, P x

/-! ### Markov steps -/

/-- A matrix of jump probabilities: `M x y` is the probability to jump from `x` to `y`. -/
structure IsTransitionMatrix (M : ι → ι → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ M x y
  sum_row : ∀ x, ∑ y, M x y = 1

/-- The distribution after one jump, `p'(y) = ∑ p x * M x y`. -/
def push (p : ι → ℝ) (M : ι → ι → ℝ) (y : ι) : ℝ :=
  ∑ x, p x * M x y

/-- A jump does not change the total probability. -/
theorem sum_push {M : ι → ι → ℝ} (hM : IsTransitionMatrix M) (p : ι → ℝ) :
    ∑ y, push p M y = ∑ x, p x := by
  simp only [push]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hM.sum_row, mul_one]

/-- A jump maps probability distributions to probability distributions. -/
theorem IsTransitionMatrix.isDistribution_push {M : ι → ι → ℝ} (hM : IsTransitionMatrix M)
    {p : ι → ℝ} (hp : IsDistribution p) : IsDistribution (push p M) :=
  ⟨fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hp.nonneg x) (hM.nonneg x y),
    (sum_push hM p).trans hp.sum_eq_one⟩

/-- The distribution after `k` steps with the matrices `M`, starting from `p`. The matrices need not
be stochastic in this definition. -/
def evolve (p : ι → ℝ) (M : Fin N → ι → ι → ℝ) : Fin (N + 1) → ι → ℝ :=
  Fin.induction p fun k q => push q (M k)

@[simp]
theorem evolve_zero (p : ι → ℝ) (M : Fin N → ι → ι → ℝ) : evolve p M 0 = p :=
  rfl

theorem evolve_succ (p : ι → ℝ) (M : Fin N → ι → ι → ℝ) (k : Fin N) :
    evolve p M k.succ = push (evolve p M k.castSucc) (M k) :=
  Fin.induction_succ ..

/-- Evolving for `k + 1` steps is one step followed by `k` steps. -/
theorem evolve_succ_eq_evolve_push (p : ι → ℝ) (M : Fin (N + 1) → ι → ι → ℝ) (k : Fin (N + 1)) :
    evolve p M k.succ = evolve (push p (M 0)) (fun j => M j.succ) k := by
  induction k using Fin.induction with
  | zero => rw [evolve_succ, Fin.castSucc_zero, evolve_zero, evolve_zero]
  | succ j ih => rw [evolve_succ, ← Fin.succ_castSucc, ih, evolve_succ (N := N)]

/-- Every distribution `evolve p M k` is a probability distribution. -/
theorem isDistribution_evolve {p : ι → ℝ} (hp : IsDistribution p) {M : Fin N → ι → ι → ℝ}
    (hM : ∀ k, IsTransitionMatrix (M k)) (k : Fin (N + 1)) : IsDistribution (evolve p M k) := by
  induction k using Fin.induction with
  | zero => exact hp
  | succ j ih =>
    rw [evolve_succ]
    exact (hM j).isDistribution_push ih

/-! ### Trajectories -/

/-- The probability `p (x 0) * ∏ M k (x k) (x (k+1))` of the trajectory `x`. The product form is the
Markov property. -/
def pathProb (p : ι → ℝ) (M : Fin N → ι → ι → ℝ) (x : Fin (N + 1) → ι) : ℝ :=
  p (x 0) * ∏ k, M k (x k.castSucc) (x k.succ)

omit [Fintype ι] in
theorem pathProb_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {M : Fin N → ι → ι → ℝ}
    (hM : ∀ k x y, 0 ≤ M k x y) (x : Fin (N + 1) → ι) : 0 ≤ pathProb p M x :=
  mul_nonneg (hp _) (Finset.prod_nonneg fun _ _ => hM _ _ _)

/-- If the observable does not depend on the first microstate, the first step can be carried out
before summing over trajectories. -/
theorem sum_pathProb_mul_tail (p : ι → ℝ) (M : Fin (N + 1) → ι → ι → ℝ)
    (f : ι → (Fin (N + 1) → ι) → ℝ) :
    ∑ x, pathProb p M x * f (x 0) (Fin.tail x)
      = ∑ y : Fin (N + 1) → ι,
          (∑ a, p a * M 0 a (y 0) * f a y) * ∏ k : Fin N, M k.succ (y k.castSucc) (y k.succ) := by
  rw [← (Fin.consEquiv fun _ : Fin (N + 2) => ι).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.consEquiv_apply, pathProb, Fin.prod_univ_succ (n := N), Fin.castSucc_zero,
    Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc, Fin.tail_cons]
  ring

/-- The distribution of the last microstate is `evolve p M (Fin.last N)`. -/
theorem sum_pathProb_mul_last (p : ι → ℝ) (M : Fin N → ι → ι → ℝ) (g : ι → ℝ) :
    ∑ x, pathProb p M x * g (x (Fin.last N)) = ∑ y, evolve p M (Fin.last N) y * g y := by
  induction N generalizing p with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp [pathProb, evolve]
  | succ N ih =>
    have h := sum_pathProb_mul_tail p M fun _ y => g (y (Fin.last N))
    simp only [Fin.tail, Fin.succ_last] at h
    rw [h, ← Fin.succ_last, evolve_succ_eq_evolve_push, ← ih]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [pathProb, push, ← Finset.sum_mul]
    ring

/-- Trajectory probabilities add up to the total initial probability. -/
theorem sum_pathProb {M : Fin N → ι → ι → ℝ} (hM : ∀ k, IsTransitionMatrix (M k)) (p : ι → ℝ) :
    ∑ x, pathProb p M x = ∑ i, p i := by
  have h := sum_pathProb_mul_last p M fun _ => 1
  simp only [mul_one] at h
  rw [h]
  suffices ∀ k, ∑ y, evolve p M k y = ∑ i, p i from this _
  intro k
  induction k using Fin.induction with
  | zero => rfl
  | succ j ih => rw [evolve_succ, sum_push (hM j), ih]

/-- Trajectory probabilities are nonnegative and add up to one. -/
theorem isDistribution_pathProb {p : ι → ℝ} (hp : IsDistribution p) {M : Fin N → ι → ι → ℝ}
    (hM : ∀ k, IsTransitionMatrix (M k)) : IsDistribution (pathProb p M) :=
  ⟨pathProb_nonneg hp.nonneg fun k => (hM k).nonneg, (sum_pathProb hM p).trans hp.sum_eq_one⟩

/-- The joint distribution of the two microstates before and after the jump of step `k + 1`. -/
theorem sum_pathProb_mul_step {M : Fin N → ι → ι → ℝ} (hM : ∀ k, IsTransitionMatrix (M k))
    (p : ι → ℝ) (k : Fin N) (g : ι → ι → ℝ) :
    ∑ x, pathProb p M x * g (x k.castSucc) (x k.succ)
      = ∑ a, ∑ b, evolve p M k.castSucc a * M k a b * g a b := by
  induction N generalizing p with
  | zero => exact k.elim0
  | succ N ih =>
    cases k using Fin.cases with
    | zero =>
      have h := sum_pathProb_mul_tail p M fun a y => g a (y 0)
      simp only [Fin.tail, Fin.succ_zero_eq_one] at h
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, evolve_zero]
      rw [h, Finset.sum_comm]
      exact sum_pathProb (fun k => hM k.succ) fun b => ∑ a, p a * M 0 a b * g a b
    | succ j =>
      have h := sum_pathProb_mul_tail p M fun _ y => g (y j.castSucc) (y j.succ)
      simp only [Fin.tail] at h
      simp only [← Fin.succ_castSucc]
      rw [h, evolve_succ_eq_evolve_push, ← ih (fun k => hM k.succ)]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [pathProb, push, ← Finset.sum_mul]
      ring

/-! ### Work and heat -/

/-- The work done on the system along the trajectory `x`: the changes of the energy function at a
fixed microstate. -/
def work (E : Fin (N + 1) → ι → ℝ) (x : Fin (N + 1) → ι) : ℝ :=
  ∑ k : Fin N, (E k.succ (x k.castSucc) - E k.castSucc (x k.castSucc))

/-- The heat absorbed from the bath along the trajectory `x`: the changes of the energy in the
jumps. -/
def heat (E : Fin (N + 1) → ι → ℝ) (x : Fin (N + 1) → ι) : ℝ :=
  ∑ k : Fin N, (E k.succ (x k.succ) - E k.succ (x k.castSucc))

/-- A telescoping sum over `Fin N`. -/
theorem sum_succ_sub_castSucc (f : Fin (N + 1) → ℝ) :
    ∑ k : Fin N, (f k.succ - f k.castSucc) = f (Fin.last N) - f 0 := by
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [Finset.sum_sub_distrib]
  linarith

omit [Fintype ι] in
/-- **First law** along every trajectory: work plus heat is the change of the energy. -/
theorem work_add_heat (E : Fin (N + 1) → ι → ℝ) (x : Fin (N + 1) → ι) :
    work E x + heat E x = E (Fin.last N) (x (Fin.last N)) - E 0 (x 0) := by
  rw [work, heat, ← Finset.sum_add_distrib, ← sum_succ_sub_castSucc fun k => E k (x k)]
  exact Finset.sum_congr rfl fun k _ => by ring

end PhysicsMath.StatisticalMechanics.FluctuationTheorems

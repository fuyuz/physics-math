module

public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.HeatBaths

/-!
# Example: the Metropolis algorithm

A jump from `x` to `y` is proposed with probability `T x y = T y x` and accepted with probability
`min 1 (exp (-β (E y - E x)))`; otherwise the system stays. These jump probabilities satisfy
detailed balance, hence the postulates are satisfiable, also with several heat baths.

## Main results
- `isTransitionMatrix`, `isDetailedBalance`
- `isBathStep`: baths that are chosen at random, each with Metropolis jumps

## References
- N. Metropolis, A. W. Rosenbluth, M. N. Rosenbluth, A. H. Teller, E. Teller, J. Chem. Phys. **21**,
  1087 (1953)
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.FluctuationTheorems.Examples.Metropolis

open Canonical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability that a jump from `x` to `y` is proposed and accepted. -/
noncomputable def accepted (T : ι → ι → ℝ) (E : ι → ℝ) (β : ℝ) (x y : ι) : ℝ :=
  T x y * min 1 (exp (-β * (E y - E x)))

/-- The Metropolis jump matrix: accepted proposals, plus staying if the proposal is rejected. -/
noncomputable def matrix (T : ι → ι → ℝ) (E : ι → ℝ) (β : ℝ) (x y : ι) : ℝ :=
  accepted T E β x y + if x = y then 1 - ∑ z, accepted T E β x z else 0

/-- The Metropolis matrix is a transition matrix if the proposal matrix is one. -/
theorem isTransitionMatrix {T : ι → ι → ℝ} (hT : IsTransitionMatrix T) (E : ι → ℝ) (β : ℝ) :
    IsTransitionMatrix (matrix T E β) := by
  have h₀ : ∀ x y, 0 ≤ accepted T E β x y := fun x y =>
    mul_nonneg (hT.nonneg x y) (le_min zero_le_one (exp_pos _).le)
  have h₁ : ∀ x, ∑ z, accepted T E β x z ≤ 1 := fun x =>
    (Finset.sum_le_sum fun z _ => mul_le_of_le_one_right (hT.nonneg x z) (min_le_left _ _)).trans_eq
      (hT.sum_row x)
  refine ⟨fun x y => add_nonneg (h₀ x y) ?_, fun x => ?_⟩
  · split
    · exact sub_nonneg.mpr (h₁ x)
    · exact le_rfl
  · simp [matrix, Finset.sum_add_distrib]

/-- The Metropolis matrix satisfies detailed balance if the proposal matrix is symmetric. -/
theorem isDetailedBalance {T : ι → ι → ℝ} (hT : ∀ x y, T x y = T y x) (E : ι → ℝ) (β : ℝ) :
    IsDetailedBalance E β (matrix T E β) := by
  intro x y
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  have hmin : ∀ a b : ι, exp (-β * E a) * min 1 (exp (-β * (E b - E a)))
      = min (exp (-β * E a)) (exp (-β * E b)) := fun a b => by
    rw [mul_min_of_nonneg _ _ (exp_pos _).le, mul_one, ← exp_add]
    ring_nf
  have key : exp (-β * E x) * accepted T E β x y = exp (-β * E y) * accepted T E β y x := by
    rw [accepted, accepted, hT y x, mul_left_comm, hmin, mul_left_comm (exp (-β * E y)), hmin,
      min_comm]
  simp only [matrix, hxy, hxy.symm, ↓reduceIte, add_zero, canonical, div_mul_eq_mul_div, key]

/-- Several baths, bath `r` being chosen with probability `w r`. -/
theorem isBathStep {κ : Type*} [Fintype κ] {T : ι → ι → ℝ} (hT : IsTransitionMatrix T)
    (E : ι → ℝ) (β : κ → ℝ) {w : κ → ℝ} (hw : IsDistribution w) :
    IsBathStep fun r x y => w r * matrix T E (β r) x y := by
  have h := fun r => isTransitionMatrix hT E (β r)
  refine ⟨fun r x y => mul_nonneg (hw.nonneg r) ((h r).nonneg x y), ⟨fun x y => ?_, fun x => ?_⟩⟩
  · exact Finset.sum_nonneg fun r _ => mul_nonneg (hw.nonneg r) ((h r).nonneg x y)
  · simp only [totalMatrix]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (h _).sum_row, mul_one, hw.sum_eq_one]

/-- Each bath of `isBathStep` satisfies detailed balance at its own temperature. -/
theorem isDetailedBalance_bath {κ : Type*} {T : ι → ι → ℝ} (hT : ∀ x y, T x y = T y x)
    (E : ι → ℝ) (β w : κ → ℝ) (r : κ) :
    IsDetailedBalance E (β r) fun x y => w r * matrix T E (β r) x y := fun x y => by
  rw [mul_left_comm, isDetailedBalance hT E (β r) x y, mul_left_comm]

end PhysicsMath.StatisticalMechanics.FluctuationTheorems.Examples.Metropolis

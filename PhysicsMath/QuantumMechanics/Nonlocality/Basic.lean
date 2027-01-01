module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# The vocabulary of two-party experiments

Two parties each choose a setting (`x : X`, `y : Y`) and obtain an outcome (`a : A`, `b : B`).
Such an experiment is described by the conditional probabilities `p a b x y` of the outcomes for
the settings. This file contains only definitions; which physical assumptions restrict `p` is
stated in `PhysicsMath.QuantumMechanics.Nonlocality.Postulates`.

## Main definitions
- `Behaviour A B X Y`: a table `p a b x y`
- `IsBehaviour p`: for every pair of settings, `p` is a probability distribution over the outcomes
- `marginalFst p a x y`, `marginalSnd p b x y`: the distribution of one party's outcome
- `deterministic f g`: the behaviour in which the outcomes are the functions `f x`, `g y`
- `sign`, `correlator p x y`: outcomes `±1` and the expectation `E(x, y)` of their product
- `chsh p`: `E(0,0) + E(0,1) + E(1,0) - E(1,1)`
- `chshAt p x y`: the same combination with the minus sign at the settings `(x, y)`

## References
- J. F. Clauser, M. A. Horne, A. Shimony, R. A. Holt, *Proposed experiment to test local
  hidden-variable theories*, Phys. Rev. Lett. 23, 880 (1969)
- N. Brunner, D. Cavalcanti, S. Pironio, V. Scarani, S. Wehner, *Bell nonlocality*, Rev. Mod. Phys.
  86, 419 (2014)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.Nonlocality

/-- A table of conditional probabilities `p a b x y` of the outcomes `a`, `b` for the settings
`x`, `y`. -/
abbrev Behaviour (A B X Y : Type*) := A → B → X → Y → ℝ

variable {A B X Y : Type*}

section

variable [Fintype A] [Fintype B]

/-- For every pair of settings, `p` is a probability distribution over the pairs of outcomes. -/
structure IsBehaviour (p : Behaviour A B X Y) : Prop where
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ a b x y, 0 ≤ p a b x y
  /-- Some pair of outcomes occurs. -/
  sum_eq_one : ∀ x y, ∑ a, ∑ b, p a b x y = 1

/-- The probability of the outcome `a` of the first party, for the settings `x`, `y`. -/
def marginalFst (p : Behaviour A B X Y) (a : A) (x : X) (y : Y) : ℝ := ∑ b, p a b x y

/-- The probability of the outcome `b` of the second party, for the settings `x`, `y`. -/
def marginalSnd (p : Behaviour A B X Y) (b : B) (x : X) (y : Y) : ℝ := ∑ a, p a b x y

end

/-- A deterministic strategy: the first party answers `f x` to the setting `x`, the second answers
`g y` to the setting `y`. -/
def deterministic [DecidableEq A] [DecidableEq B] (f : X → A) (g : Y → B) : Behaviour A B X Y :=
  fun a b x y => (if f x = a then 1 else 0) * (if g y = b then 1 else 0)

/-- The values `+1` and `-1` of a two-valued outcome: outcome `0` counts as `+1`, outcome `1` as
`-1`. -/
def sign (a : Fin 2) : ℝ := if a = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := rfl

@[simp] theorem sign_one : sign 1 = -1 := rfl

/-- The two values of `sign` square to one. -/
theorem sign_mul_self (a : Fin 2) : sign a * sign a = 1 := by
  fin_cases a <;> simp

/-- The correlator `E(x, y)`: the expectation value of the product of the two outcomes `±1`. -/
def correlator (p : Behaviour (Fin 2) (Fin 2) X Y) (x : X) (y : Y) : ℝ :=
  ∑ a, ∑ b, sign a * sign b * p a b x y

/-- The CHSH combination `E(0,0) + E(0,1) + E(1,0) - E(1,1)`. -/
def chsh (p : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2)) : ℝ :=
  correlator p 0 0 + correlator p 0 1 + correlator p 1 0 - correlator p 1 1

/-- The CHSH combination with the minus sign at the pair of settings `(x', y')`. Together with the
negatives, these are the eight CHSH expressions of two settings and two outcomes. -/
def chshAt (p : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2)) (x' y' : Fin 2) : ℝ :=
  ∑ x, ∑ y, (if x = x' ∧ y = y' then -1 else 1) * correlator p x y

/-- `chsh` is the combination with the minus sign at `(1, 1)`. -/
theorem chshAt_one_one (p : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2)) :
    chshAt p 1 1 = chsh p := by
  simp [chshAt, chsh, Fin.sum_univ_two]
  ring

end PhysicsMath.QuantumMechanics.Nonlocality

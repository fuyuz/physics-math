module

public import PhysicsMath.QuantumMechanics.Nonlocality.CHSH

/-!
# The Popescu–Rohrlich box

The outcomes are random, but always `a + b = x y (mod 2)`. Neither party can send a message with
it, yet `CHSH = 4`, beyond Tsirelson's bound. So no-signalling alone does not give the quantum
limit.

## Main results
- `isNoSignalling_prBox`, `chsh_prBox`
- `not_isQuantum_prBox`

## References
- S. Popescu, D. Rohrlich, *Quantum nonlocality as an axiom*, Found. Phys. 24, 379 (1994)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.Nonlocality

/-- The Popescu–Rohrlich box. -/
noncomputable def prBox : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2) := fun a b x y =>
  if a + b = x * y then 1 / 2 else 0

/-- The PR box consists of probability distributions. -/
theorem isBehaviour_prBox : IsBehaviour prBox where
  nonneg a b x y := by
    unfold prBox
    split <;> norm_num
  sum_eq_one x y := by
    fin_cases x <;> fin_cases y <;> simp [prBox, Fin.sum_univ_two] <;> norm_num

/-- **The PR box satisfies no-signalling**: each outcome alone is uniformly random. -/
theorem isNoSignalling_prBox : IsNoSignalling prBox := by
  have h1 : ∀ a x y, marginalFst prBox a x y = 1 / 2 := fun a x y => by
    fin_cases a <;> fin_cases x <;> fin_cases y <;>
      simp [marginalFst, prBox, Fin.sum_univ_two]
  have h2 : ∀ b x y, marginalSnd prBox b x y = 1 / 2 := fun b x y => by
    fin_cases b <;> fin_cases x <;> fin_cases y <;>
      simp [marginalSnd, prBox, Fin.sum_univ_two]
  exact ⟨fun a x y y' => by rw [h1, h1], fun b x x' y => by rw [h2, h2]⟩

/-- **The PR box reaches the algebraic maximum** `CHSH = 4`. -/
theorem chsh_prBox : chsh prBox = 4 := by
  simp [chsh, correlator, prBox, Fin.sum_univ_two]
  norm_num

/-- The PR box is not a quantum behaviour: it violates Tsirelson's bound. -/
theorem not_isQuantum_prBox : ¬ IsQuantum prBox := by
  intro h
  have h1 := h.abs_chshAt_le_tsirelson 1 1
  rw [chshAt_one_one, chsh_prBox, abs_of_nonneg (by norm_num)] at h1
  have h2 : √2 < 2 := by
    rw [Real.sqrt_lt' two_pos]
    norm_num
  linarith

end PhysicsMath.QuantumMechanics.Nonlocality

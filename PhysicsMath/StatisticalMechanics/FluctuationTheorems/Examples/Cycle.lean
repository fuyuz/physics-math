module

public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.Crooks

/-!
# Example: stationarity without detailed balance

Three microstates of equal energy. The system jumps around the cycle `0 → 1 → 2 → 0`. The canonical
(uniform) distribution is invariant, so Jarzynski's equality holds for this dynamics, but detailed
balance is violated and Crooks' identity fails. Hence the two assumptions are different.

## Main results
- `isStationary`, `not_isDetailedBalance`
- `not_crooks`
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.FluctuationTheorems.Examples.Cycle

open Canonical

/-- Equal energies. -/
def energy : Fin 3 → ℝ :=
  fun _ => 0

/-- The deterministic jump `x → x + 1` (modulo three). -/
def cycle (x y : Fin 3) : ℝ :=
  if y = x + 1 then 1 else 0

/-- The cycle is a transition matrix. -/
theorem isTransitionMatrix : IsTransitionMatrix cycle :=
  ⟨fun x y => by rw [cycle]; split <;> norm_num, fun x => by simp [cycle]⟩

private theorem canonical_energy (β : ℝ) (x : Fin 3) : canonical energy β x = 1 / 3 := by
  simp [canonical, partitionFunction, energy]

/-- The canonical distribution is invariant under the cycle. -/
theorem isStationary (β : ℝ) : IsStationary energy β cycle := fun y => by
  have h : ∀ x : Fin 3, (y = x + 1) ↔ (x = y - 1) := fun x => by
    rw [eq_sub_iff_add_eq, eq_comm]
  simp [canonical_energy, cycle, h]

/-- The cycle violates detailed balance: it jumps from `0` to `1` but never back. -/
theorem not_isDetailedBalance (β : ℝ) : ¬IsDetailedBalance energy β cycle := fun h => by
  have h' := h 0 1
  simp [canonical_energy, cycle] at h'

/-- Crooks' identity fails for one step of the cycle: the trajectory `0 → 1` is possible, but the
reversed trajectory `1 → 0` is not. -/
theorem not_crooks (β : ℝ) :
    pathProb (canonical energy β) (fun _ : Fin 1 => cycle) ![0, 1] = 1 / 3 ∧
      pathProb (canonical energy β) (fun _ : Fin 1 => cycle) (![0, 1] ∘ Fin.rev) = 0 := by
  constructor <;> simp [pathProb, canonical_energy, cycle]

end PhysicsMath.StatisticalMechanics.FluctuationTheorems.Examples.Cycle

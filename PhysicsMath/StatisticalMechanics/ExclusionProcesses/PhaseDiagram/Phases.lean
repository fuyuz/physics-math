module

public import Mathlib.Topology.Order.OrderClosed
public import PhysicsMath.StatisticalMechanics.ExclusionProcesses.PhaseDiagram.Current

/-!
# The phase diagram of the exclusion process with open ends

The current `J = m (1 - m)`, `m = min(α, β, 1/2)`, of a long chain has three phases:

- **low density** (`α < β`, `α < 1/2`): `J = α (1 - α)`, set by the entry;
- **high density** (`β < α`, `β < 1/2`): `J = β (1 - β)`, set by the exit;
- **maximal current** (`α, β > 1/2`): `J = 1/4`, set by neither end.

With the densities `ρ_a = α` and `ρ_b = 1 - β` of the two reservoirs this is the **extremal current
principle**: `J` is the maximum of `ρ (1 - ρ)` over `[ρ_b, ρ_a]` if `ρ_b ≤ ρ_a` and its minimum
over `[ρ_a, ρ_b]` if `ρ_a ≤ ρ_b`.

## Physical assumptions
Those of `MatrixAnsatz.lean`. That `α` and `1 - β` are densities of reservoirs is an
interpretation for `α, β ≤ 1`; the identities hold for all `α` and `β`.

## Main results
- `limitCurrent_of_low`, `limitCurrent_of_high`, `limitCurrent_of_max`
- `limitCurrent_le`, `continuous_limitCurrent`
- `isGreatest_limitCurrent`, `isLeast_limitCurrent`: **the extremal current principle**

## References
- G. Schütz, E. Domany, *Phase transitions in an exactly soluble one-dimensional exclusion
  process*, J. Stat. Phys. **72**, 277 (1993)
- J. Krug, *Boundary-induced phase transitions in driven diffusive systems*, Phys. Rev. Lett.
  **67**, 1882 (1991)
- A. B. Kolomeisky, G. M. Schütz, E. B. Kolomeisky, J. P. Straley, *Phase diagram of
  one-dimensional driven lattice gases with open boundaries*, J. Phys. A **31**, 6911 (1998)
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.ExclusionProcesses

variable {α β : ℝ}

/-- The current in the low density phase and on its borders. -/
theorem limitCurrent_of_low (h : α ≤ β) (hα : α ≤ 1 / 2) : limitCurrent α β = α * (1 - α) := by
  rw [limitCurrent, min_eq_left h, min_eq_left hα]

/-- The current in the high density phase and on its borders. -/
theorem limitCurrent_of_high (h : β ≤ α) (hβ : β ≤ 1 / 2) : limitCurrent α β = β * (1 - β) := by
  rw [limitCurrent, min_eq_right h, min_eq_left hβ]

/-- The current in the phase of maximal current and on its borders. -/
theorem limitCurrent_of_max (hα : 1 / 2 ≤ α) (hβ : 1 / 2 ≤ β) : limitCurrent α β = 1 / 4 := by
  rw [limitCurrent, min_eq_right (le_min hα hβ)]
  norm_num

theorem limitCurrent_le (α β : ℝ) : limitCurrent α β ≤ 1 / 4 := by
  rw [limitCurrent]
  nlinarith [sq_nonneg (min (min α β) (1 / 2) - 1 / 2)]

theorem continuous_limitCurrent : Continuous fun q : ℝ × ℝ => limitCurrent q.1 q.2 := by
  unfold limitCurrent
  fun_prop

/-- **The maximal current principle**: if the density `α` at the entry is not smaller than the
density `1 - β` at the exit, the current is the largest one of the densities in between. -/
theorem isGreatest_limitCurrent (h : 1 - β ≤ α) :
    IsGreatest ((fun ρ => ρ * (1 - ρ)) '' Icc (1 - β) α) (limitCurrent α β) := by
  have hcases : α ≤ β ∧ α ≤ 1 / 2 ∨ β ≤ α ∧ β ≤ 1 / 2 ∨ 1 / 2 ≤ α ∧ 1 / 2 ≤ β := by
    rcases le_total α β with h1 | h1 <;> rcases le_total α (1 / 2) with h2 | h2 <;>
      rcases le_total β (1 / 2) with h3 | h3 <;> grind
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [limitCurrent_of_low h1 h2]
    refine ⟨⟨α, ⟨h, le_rfl⟩, rfl⟩, forall_mem_image.2 fun ρ hρ => ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.2 hρ.2) (show 0 ≤ 1 - α - ρ by linarith [hρ.2])]
  · rw [limitCurrent_of_high h1 h2]
    refine ⟨⟨1 - β, ⟨le_rfl, h⟩, by ring⟩, forall_mem_image.2 fun ρ hρ => ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.2 hρ.1) (show 0 ≤ ρ - β by linarith [hρ.1])]
  · rw [limitCurrent_of_max h1 h2]
    refine ⟨⟨1 / 2, ⟨by linarith, h1⟩, by norm_num⟩, forall_mem_image.2 fun ρ _ => ?_⟩
    nlinarith [sq_nonneg (ρ - 1 / 2)]

/-- **The minimal current principle**: if the density `α` at the entry is not larger than the
density `1 - β` at the exit, the current is the smallest one of the densities in between. -/
theorem isLeast_limitCurrent (h : α ≤ 1 - β) :
    IsLeast ((fun ρ => ρ * (1 - ρ)) '' Icc α (1 - β)) (limitCurrent α β) := by
  rcases le_total α β with h1 | h1
  · rw [limitCurrent_of_low h1 (by linarith)]
    refine ⟨⟨α, ⟨le_rfl, h⟩, rfl⟩, forall_mem_image.2 fun ρ hρ => ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.2 hρ.1) (show 0 ≤ 1 - α - ρ by linarith [hρ.2])]
  · rw [limitCurrent_of_high h1 (by linarith)]
    refine ⟨⟨1 - β, ⟨h, le_rfl⟩, by ring⟩, forall_mem_image.2 fun ρ hρ => ?_⟩
    nlinarith [mul_nonneg (show 0 ≤ ρ - β by linarith [hρ.1]) (show 0 ≤ 1 - β - ρ by
      linarith [hρ.2])]

/-! ### Examples -/

/-- Slow entry, `α = 1/4`, and free exit: the current tends to `3/16`. -/
example : limitCurrent (1 / 4) 1 = 3 / 16 := by
  rw [limitCurrent_of_low (by norm_num) (by norm_num)]
  norm_num

/-- For `α = β = 1` the current of the exact Catalan solution is the maximal one. -/
example : limitCurrent 1 1 = 1 / 4 ∧
    Tendsto (fun n => (bidiagonalAnsatz 1 1).partition n
      / (bidiagonalAnsatz 1 1).partition (n + 1)) atTop (𝓝 (limitCurrent 1 1)) := by
  have h : limitCurrent 1 1 = 1 / 4 := limitCurrent_of_max (by norm_num) (by norm_num)
  exact ⟨h, h ▸ tendsto_current_one_one⟩

end PhysicsMath.StatisticalMechanics.ExclusionProcesses

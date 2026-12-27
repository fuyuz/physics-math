module

public import PhysicsMath.Electromagnetism.Maxwell.ThreeVector
public import PhysicsMath.Optics.Interfaces.Postulates

/-!
# The vacuum is the medium with `ε = μ = 1`

The fields of a potential that solves the vacuum Maxwell equations of
`Electromagnetism/Maxwell/` satisfy the equations of the medium with `ε = μ = 1`.

## Physical assumptions
- The vacuum field equations `SolvesMaxwell 0 A`, which follow from stationary action.

## Main results
- `maxwellAt_vacuum`: the vacuum theory satisfies `MaxwellAt vacuum`
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski PhysicsMath.Electromagnetism
open scoped ContDiff

namespace PhysicsMath.Optics.Interfaces

/-- The vacuum, `ε = μ = 1`. -/
def vacuum : Medium := ⟨1, 1, one_pos, one_pos⟩

/-- The electric and magnetic fields of a solution of the vacuum Maxwell equations satisfy the
equations of the medium `ε = μ = 1`. -/
theorem maxwellAt_vacuum {A : Maxwell.Potential} (h : Maxwell.SolvesMaxwell 0 A)
    (x : FourVector) :
    MaxwellAt vacuum (Maxwell.electricField A) (Maxwell.magneticField A) x := by
  refine ⟨?_, fun i => ?_, ?_, fun i => ?_⟩
  · have hg := h.gauss x
    simp only [vacuum, one_smul]
    exact hg
  · have ha := h.ampere x i
    simp only [vacuum, inv_one, one_smul]
    exact sub_eq_zero.1 ha
  · exact Maxwell.gauss_magnetism h.contDiff x
  · exact eq_neg_of_add_eq_zero_left (Maxwell.faraday h.contDiff x i)

end PhysicsMath.Optics.Interfaces

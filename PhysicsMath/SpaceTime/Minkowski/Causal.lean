module

public import PhysicsMath.SpaceTime.Minkowski.Basic

/-!
# Causal character of four-vectors

Timelike, lightlike and spacelike four-vectors, and future-directed four-vectors. These are
definitions; nothing is assumed about nature.

## Conventions
With the signature `(+, -, -, -)`, a timelike vector has `v · v > 0`. The zero vector is none of
timelike, lightlike and spacelike.

## Main definitions
- `IsTimelike`, `IsLightlike`, `IsSpacelike`
- `IsFutureDirected`: positive time component

## Main results
- `causal_trichotomy`: a nonzero vector is timelike, lightlike or spacelike
- `IsTimelike.time_ne_zero`: the time component of a timelike vector does not vanish

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §2
-/

@[expose] public section

namespace PhysicsMath.SpaceTime.Minkowski

/-- A timelike vector, `v · v > 0`: a separation that a body slower than light can travel. -/
def IsTimelike (v : FourVector) : Prop := 0 < minkowski v v

/-- A lightlike (null) vector, `v ≠ 0` and `v · v = 0`: a separation travelled by light. -/
def IsLightlike (v : FourVector) : Prop := v ≠ 0 ∧ minkowski v v = 0

/-- A spacelike vector, `v · v < 0`: a separation that no signal can travel. -/
def IsSpacelike (v : FourVector) : Prop := minkowski v v < 0

/-- A vector pointing towards the future: its time component is positive. This is meant for
timelike and lightlike vectors, where the sign does not depend on the choice among frames related
without time reversal. -/
def IsFutureDirected (v : FourVector) : Prop := 0 < v 0

/-- A nonzero four-vector is timelike, lightlike or spacelike. -/
theorem causal_trichotomy {v : FourVector} (hv : v ≠ 0) :
    IsTimelike v ∨ IsLightlike v ∨ IsSpacelike v := by
  rcases lt_trichotomy (minkowski v v) 0 with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl ⟨hv, h⟩)
  · exact Or.inl h

/-- The time component of a timelike vector does not vanish. -/
theorem IsTimelike.time_ne_zero {v : FourVector} (hv : IsTimelike v) : v 0 ≠ 0 := by
  intro h
  unfold IsTimelike at hv
  rw [minkowski_apply, h] at hv
  nlinarith [mul_self_nonneg (v 1), mul_self_nonneg (v 2), mul_self_nonneg (v 3)]

end PhysicsMath.SpaceTime.Minkowski

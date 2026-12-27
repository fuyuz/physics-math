module

public import Mathlib.LinearAlgebra.CrossProduct
public import PhysicsMath.ClassicalMechanics.Hamiltonian.Symmetry

/-!
# Example: momentum and angular momentum of a particle in space

On `E = ℝ³` the momentum components `p(a)` generate translations and `L(a) = p(a × q)`, the
component `a · (q × p)` of the angular momentum, generates rotations about `a`. Their brackets are
`{L(a), L(b)} = L(a × b)`, that is `{L_i, L_j} = ε_ijk L_k`, `{L(a), p(b)} = p(a × b)`, and
`{p(a), p(b)} = 0`.

## Main results
- `angularMomentum_eq_cross`: `L_z = q_x p_y - q_y p_x` and its cyclic permutations
- `poissonBracket_angularMomentum`
- `poissonBracket_angularMomentum_momentum`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §42
-/

@[expose] public section

open scoped Matrix

namespace PhysicsMath.ClassicalMechanics

/-- The infinitesimal rotation `q ↦ a × q` about the axis `a`. -/
noncomputable def crossCLM (a : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap (crossProduct a)

/-- The component `L(a) = p(a × q)` of the angular momentum along `a`. -/
noncomputable def angularMomentum (a : Fin 3 → ℝ) : Phase (Fin 3 → ℝ) → ℝ :=
  linearGenerator (crossCLM a)

/-- The `i`-th basis vector of `ℝ³`. -/
def axis (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

/-- The components of `L = q × p`, with `p_i = p(e_i)`. -/
theorem angularMomentum_eq_cross (x : Phase (Fin 3 → ℝ)) (i : Fin 3) :
    angularMomentum (axis i) x
      = (x.1 ⨯₃ fun j => x.2 (axis j)) i := by
  have expand : ∀ v : Fin 3 → ℝ, x.2 v = ∑ j, v j * x.2 (axis j) := fun v => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [axis, map_sum]
  change x.2 (axis i ⨯₃ x.1) = _
  rw [expand]
  fin_cases i <;> simp [axis, cross_apply, Fin.sum_univ_three] <;> ring

/-- `{L(a), L(b)} = L(a × b)`, that is `{L_i, L_j} = ε_ijk L_k`. -/
theorem poissonBracket_angularMomentum (a b : Fin 3 → ℝ) :
    poissonBracket (angularMomentum a) (angularMomentum b) = angularMomentum (a ⨯₃ b) := by
  have h : (crossCLM a).comp (crossCLM b) - (crossCLM b).comp (crossCLM a)
      = crossCLM (a ⨯₃ b) := by
    ext v i
    change (a ⨯₃ (b ⨯₃ v) - b ⨯₃ (a ⨯₃ v)) _ = ((a ⨯₃ b) ⨯₃ v) _
    rw [cross_cross a b v]
  rw [angularMomentum, angularMomentum, poissonBracket_linearGenerator, h]
  rfl

/-- The three brackets `{L_x, L_y} = L_z`, `{L_y, L_z} = L_x`, `{L_z, L_x} = L_y`. -/
theorem poissonBracket_angularMomentum_axes :
    poissonBracket (angularMomentum (axis 0)) (angularMomentum (axis 1))
        = angularMomentum (axis 2) ∧
      poissonBracket (angularMomentum (axis 1)) (angularMomentum (axis 2))
        = angularMomentum (axis 0) ∧
      poissonBracket (angularMomentum (axis 2)) (angularMomentum (axis 0))
        = angularMomentum (axis 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [poissonBracket_angularMomentum]
    congr 1
    ext i
    fin_cases i <;> simp [axis, cross_apply]

/-- `{L(a), p(b)} = p(a × b)`: the momentum is a vector. -/
theorem poissonBracket_angularMomentum_momentum (a b : Fin 3 → ℝ) :
    poissonBracket (angularMomentum a) (momentumFn b) = momentumFn (a ⨯₃ b) :=
  poissonBracket_linearGenerator_momentumFn _ _

end PhysicsMath.ClassicalMechanics

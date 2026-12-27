module

public import PhysicsMath.CondensedMatter.LatticeVibrations.Basic
public import PhysicsMath.Mathematics.FormCounting

/-!
# The number of modes below a frequency

For any basis of normal modes of an oscillating system, the number of modes with squared frequency
`μᵢ ≤ a` is the largest dimension of a subspace of displacements on which
`K(q, q) ≤ a M(q, q)` (the min–max principle). Hence it does not depend on the basis, and it can be
compared between two systems by comparing their energies.

## Physical assumptions
The model of an oscillating system (`ClassicalMechanics/Oscillations/`).

## Main results
- `formCount_eq_modes`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §23
- R. Courant, D. Hilbert, *Methods of Mathematical Physics*, vol. I, ch. VI
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ClassicalMechanics.Oscillations

namespace PhysicsMath.CondensedMatter.LatticeVibrations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : OscillatingSystem E}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (N : NormalModes S ι)

/-- In normal coordinates `M(v, v) = ∑ᵢ vᵢ²`. -/
theorem mass_self_eq_sum (v : E) : S.mass v v = ∑ i, N.basis.repr v i ^ 2 := by
  conv_lhs => arg 2; rw [← N.basis.sum_repr v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, S.mass_symm, N.mass_apply_eq_repr, sq]

/-- In normal coordinates `K(v, v) = ∑ᵢ μᵢ vᵢ²`. -/
theorem stiffness_self_eq_sum (v : E) :
    S.stiffness v v = ∑ i, N.eigenvalue i * N.basis.repr v i ^ 2 := by
  conv_lhs => arg 2; rw [← N.basis.sum_repr v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, N.stiffness_apply, N.mass_apply_eq_repr]
  ring

/-- **The number of modes with `μᵢ ≤ a`** is the largest dimension of a subspace on which
`K(q, q) ≤ a M(q, q)`. -/
theorem formCount_eq_modes (a : ℝ) :
    formCount (fun q => S.mass q q) (fun q => S.stiffness q q) a
      = Nat.card {i // N.eigenvalue i ≤ a} :=
  formCount_eq_card N.basis N.eigenvalue (mass_self_eq_sum N) (stiffness_self_eq_sum N) a

end PhysicsMath.CondensedMatter.LatticeVibrations

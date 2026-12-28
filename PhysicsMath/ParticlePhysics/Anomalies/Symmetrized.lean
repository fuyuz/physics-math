module

public import PhysicsMath.Mathematics.AnomalyTraces
public import PhysicsMath.ParticlePhysics.Anomalies.Postulates

/-!
# The symmetrized trace

The anomaly coefficient of three gauge fields is usually written as the symmetrized trace
`tr T_a {T_b, T_c}` of the generators. By polarization it vanishes for all generators exactly if
`tr ρ(X)³` vanishes for every `X`, which is the form of the postulate.

## Main results
- `cubic_iff_symmetrized`: the two forms of the gauge anomaly condition are equivalent

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §19.4, §20.2
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics

namespace PhysicsMath.ParticlePhysics.Anomalies

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]

/-- `tr ρ(X)³ = 0` for every `X` exactly if `tr ρ(X) {ρ(Y), ρ(Z)} = 0` for all `X`, `Y`, `Z`. -/
theorem cubic_iff_symmetrized (ρ : V →ₗ[ℝ] Matrix ι ι ℂ) :
    (∀ X, trace (ρ X ^ 3) = 0) ↔
      ∀ X Y Z, trace (ρ X * (ρ Y * ρ Z + ρ Z * ρ Y)) = 0 := by
  constructor
  · intro h X Y Z
    have key := trace_cube_polarization (ρ X) (ρ Y) (ρ Z)
    simp only [← map_add, h, sub_zero, add_zero] at key
    exact (mul_eq_zero.1 key.symm).resolve_left three_ne_zero
  · intro h X
    have key := h X X X
    rw [Matrix.mul_add, trace_add, ← two_mul] at key
    rw [pow_succ', pow_two]
    exact (mul_eq_zero.1 key).resolve_left two_ne_zero

end PhysicsMath.ParticlePhysics.Anomalies

module

public import PhysicsMath.ParticlePhysics.Anomalies.Postulates

/-!
# The two conditions of the postulate are independent

For a single `u(1)` with charges `q_i` the conditions are `∑ q_i³ = 0` and `∑ q_i = 0`. The
charges `(1, 1, -2)` violate only the first, and `(1, …, 1, -2)` with eight ones only the second.

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §20.2
-/

@[expose] public section

open Matrix Complex

namespace PhysicsMath.ParticlePhysics.Anomalies.Examples

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The representation of `u(1)` with the charges `q`. -/
noncomputable def chargeRep (q : ι → ℝ) : ℝ →ₗ[ℝ] Matrix ι ι ℂ where
  toFun t := diagonal fun i => I * q i * t
  map_add' s t := by
    rw [diagonal_add]
    exact congrArg diagonal (funext fun i => by push_cast; ring)
  map_smul' c t := by
    rw [RingHom.id_apply, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    rw [Pi.smul_apply, real_smul, smul_eq_mul, ofReal_mul]
    ring

theorem trace_chargeRep (q : ι → ℝ) (t : ℝ) :
    trace (chargeRep q t) = I * t * ∑ i, (q i : ℂ) := by
  rw [chargeRep, LinearMap.coe_mk, AddHom.coe_mk, trace_diagonal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem trace_chargeRep_pow_three (q : ι → ℝ) (t : ℝ) :
    trace (chargeRep q t ^ 3) = (I * t) ^ 3 * ∑ i, (q i : ℂ) ^ 3 := by
  rw [chargeRep, LinearMap.coe_mk, AddHom.coe_mk, diagonal_pow, trace_diagonal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.pow_apply]; ring

/-- Without gravitational anomaly but with gauge anomaly. -/
theorem not_cubic_of_traceless :
    (∀ t, trace (chargeRep ![1, 1, -2] t) = 0) ∧
      ¬∀ t, trace (chargeRep ![1, 1, -2] t ^ 3) = 0 := by
  constructor
  · intro t
    rw [trace_chargeRep, Fin.sum_univ_three]
    norm_num
  · intro h
    have h1 := h 1
    rw [trace_chargeRep_pow_three, Fin.sum_univ_three, ofReal_one, mul_one] at h1
    norm_num [I_ne_zero] at h1

/-- Without gauge anomaly but with gravitational anomaly. -/
theorem not_gravitational_of_cubic :
    (∀ t, trace (chargeRep ![1, 1, 1, 1, 1, 1, 1, 1, -2] t ^ 3) = 0) ∧
      ¬∀ t, trace (chargeRep ![1, 1, 1, 1, 1, 1, 1, 1, -2] t) = 0 := by
  constructor
  · intro t
    rw [trace_chargeRep_pow_three]
    norm_num [Fin.sum_univ_succ]
  · intro h
    have h1 := h 1
    rw [trace_chargeRep, ofReal_one, mul_one] at h1
    norm_num [Fin.sum_univ_succ, I_ne_zero] at h1

end PhysicsMath.ParticlePhysics.Anomalies.Examples

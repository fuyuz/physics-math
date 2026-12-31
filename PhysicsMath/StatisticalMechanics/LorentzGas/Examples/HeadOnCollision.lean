module

public import PhysicsMath.StatisticalMechanics.LorentzGas.Path

/-!
# A head-on collision

The postulates of `Postulates.lean` can be satisfied: a particle starts at the origin with the
velocity `(1, 0, 0)`, hits the sphere of radius `1` around `(2, 0, 0)` at the time `1`, and goes
back.

## Physical assumptions
Those of `Postulates.lean` (`IsBilliardMotion`).

## Main results
- `headOn_isBilliardMotion`
- `headOn_velocity`: the velocity is reversed by the collision
-/

@[expose] public section

open Set PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.LorentzGas.Examples

/-- One collision, at the time `1`, at the point of the sphere facing the particle. -/
def headOn : Collisions 1 := fun _ => (1, ![-1, 0, 0])

theorem headOn_reflect : reflect ![-1, 0, 0] ![1, 0, 0] = ![-1, 0, 0] := by
  ext i
  fin_cases i <;> simp [reflect, dotProduct, Fin.sum_univ_three]
  norm_num

theorem headOn_isClearPath :
    IsClearPath 1 {![2, 0, 0]} 1 headOn 0 ![1, 0, 0] 2 := by
  have hc : (0 : Space3) + (1 : ℝ) • ![1, 0, 0] - (1 : ℝ) • ![-1, 0, 0] = ![2, 0, 0] := by
    ext i
    fin_cases i <;> simp
    norm_num
  refine ⟨one_pos, one_lt_two, ?_, ?_, hc, ?_, fun c hcC hne => absurd ?_ hne, ?_⟩
  · simp [headOn, dotProduct, Fin.sum_univ_three]
  · simp [headOn, dotProduct, Fin.sum_univ_three]
  · rintro t ⟨-, ht⟩ c rfl
    simp only [headOn] at ht
    simp only [radiusSq, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, Matrix.cons_val, smul_eq_mul]
    nlinarith
  · rw [mem_singleton_iff.1 hcC]
    exact hc.symm
  · intro t ht c hcC
    rw [mem_singleton_iff.1 hcC]
    have htpos := ht.1
    simp only [headOn, headOn_reflect, radiusSq, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, Matrix.cons_val, smul_eq_mul]
    nlinarith

/-- The path is a motion in the sense of `IsBilliardMotion`. -/
theorem headOn_isBilliardMotion :
    IsBilliardMotion 1 {![2, 0, 0]} 2 (fun t => (pathState 1 headOn 0 ![1, 0, 0] t).1)
      (fun t => (pathState 1 headOn 0 ![1, 0, 0] t).2) := by
  refine headOn_isClearPath.isBilliardMotion one_pos zero_le_two fun c hc => ?_
  rw [mem_singleton_iff.1 hc]
  simp only [radiusSq, Fin.sum_univ_three, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val]
  norm_num

/-- The collision turns the velocity around. -/
theorem headOn_velocity :
    (pathState 1 headOn 0 ![1, 0, 0] 2).2 = ![-1, 0, 0] := by
  have h : ¬((2 : ℝ) < 1) := by norm_num
  simp [pathState, headOn, h, headOn_reflect]

end PhysicsMath.StatisticalMechanics.LorentzGas.Examples

module

public import PhysicsMath.Relativity.Special.Boost

/-!
# Relativistic addition of velocities

Velocities along the first axis.

## Main definitions
- `addVelocity`: `(u + v)/(1 + uv/c²)`

## Main results
- `abs_addVelocity_lt`: the sum of two speeds below `c` is below `c`
- `velocity_of_moving_body`: a body with velocity `u` in `S'` has velocity `addVelocity c u v` in
  `S`
- `boostFrame_boostFrame`: two successive boosts are the boost with the added velocity

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §5
-/

@[expose] public section

namespace PhysicsMath.Relativity.Special

open PhysicsMath.SpaceTime.Minkowski

/-- The relativistic sum `(u + v)/(1 + uv/c²)` of two velocities along the same axis. -/
noncomputable def addVelocity (c u v : ℝ) : ℝ := (u + v) / (1 + u * v / c ^ 2)

/-- The denominator of the addition formula is positive for speeds below `c`. -/
theorem addVelocity_den_pos {c u v : ℝ} (hu : |u| < c) (hv : |v| < c) :
    0 < 1 + u * v / c ^ 2 := by
  have hc : 0 < c := (abs_nonneg _).trans_lt hu
  have h : |u * v| < c ^ 2 := by
    rw [abs_mul, sq]
    exact mul_lt_mul'' hu hv (abs_nonneg _) (abs_nonneg _)
  have h' := (abs_lt.1 h).1
  rw [one_add_div (by positivity : c ^ 2 ≠ 0)]
  exact div_pos (by linarith) (by positivity)

/-- **The sum of two speeds below that of light is below that of light.** -/
theorem abs_addVelocity_lt {c u v : ℝ} (hu : |u| < c) (hv : |v| < c) :
    |addVelocity c u v| < c := by
  have hc : 0 < c := (abs_nonneg _).trans_lt hv
  have hden := addVelocity_den_pos hu hv
  obtain ⟨hu₁, hu₂⟩ := abs_lt.1 hu
  obtain ⟨hv₁, hv₂⟩ := abs_lt.1 hv
  have hc' : c * (1 + u * v / c ^ 2) = c + u * v / c := by field_simp
  rw [addVelocity, abs_div, abs_of_pos hden, div_lt_iff₀ hden, hc', abs_lt]
  have h₁ : 0 < (c - u) * (c - v) / c := div_pos (mul_pos (by linarith) (by linarith)) hc
  have h₂ : 0 < (c + u) * (c + v) / c := div_pos (mul_pos (by linarith) (by linarith)) hc
  have e₁ : (c - u) * (c - v) / c = c + u * v / c - (u + v) := by field_simp; ring
  have e₂ : (c + u) * (c + v) / c = c + u * v / c + (u + v) := by field_simp; ring
  constructor <;> linarith

/-- The dimensionless form of the addition formula. -/
theorem addVelocity_div (c u v : ℝ) :
    addVelocity c u v / c = (u / c + v / c) / (1 + u / c * (v / c)) := by
  have h : u / c * (v / c) = u * v / c ^ 2 := by rw [div_mul_div_comm, sq]
  rw [addVelocity, h, ← add_div, div_right_comm]

/-- **Addition of velocities**. A body moves with velocity `u` along the first axis of the frame
`S'`, which moves with velocity `v` relative to `S`: between the events `x` and `y` of its worldline
`Δx' = (u/c) c Δt'`. Then in `S` it moves with the velocity `addVelocity c u v`. -/
theorem velocity_of_moving_body {c u v : ℝ} (hu : |u| < c) (hv : |v| < c)
    {x y : FourVector}
    (motion : boostFrame c v y 1 - boostFrame c v x 1
      = u / c * (boostFrame c v y 0 - boostFrame c v x 0)) :
    y 1 - x 1 = addVelocity c u v / c * (y 0 - x 0) := by
  have hγ := (lorentzFactor_pos (abs_div_lt_one hv)).ne'
  have hden : 1 + u / c * (v / c) ≠ 0 := by
    rw [div_mul_div_comm, ← sq]
    exact (addVelocity_den_pos hu hv).ne'
  simp only [boostFrame_apply hv, Matrix.cons_val] at motion
  have h : y 1 - x 1 - v / c * (y 0 - x 0) = u / c * (y 0 - x 0 - v / c * (y 1 - x 1)) :=
    mul_left_cancel₀ hγ (by linear_combination motion)
  rw [addVelocity_div c, div_mul_eq_mul_div, eq_div_iff hden]
  linear_combination h

/-- **Composition of boosts** along the same axis: passing to the frame moving with velocity `v` and
then to the frame moving with velocity `u` relative to that one is the boost with the relativistic
sum of the velocities. -/
theorem boostFrame_boostFrame {c u v : ℝ} (hu : |u| < c) (hv : |v| < c)
    (x : FourVector) :
    boostFrame c u (boostFrame c v x) = boostFrame c (addVelocity c u v) x := by
  have h := boostVelocity_mul (abs_div_lt_one hu) (abs_div_lt_one hv)
  rw [← addVelocity_div c] at h
  exact congrArg (fun Λ : lorentzGroup => Λ.1 x) h

end PhysicsMath.Relativity.Special

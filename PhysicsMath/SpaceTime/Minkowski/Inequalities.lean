module

public import Mathlib.Analysis.Real.Sqrt
public import PhysicsMath.SpaceTime.Minkowski.Causal

/-!
# Reversed Cauchy–Schwarz and triangle inequalities

For timelike vectors the inequalities of Euclidean geometry point the other way. Pure mathematics;
nothing is assumed about nature.

## Main results
- `eq_zero_of_orthogonal_timelike`: a vector `w` orthogonal to a timelike vector with `w · w ≥ 0`
  vanishes
- `IsTimelike.mul_self_le_sq`: reversed Cauchy–Schwarz, `(u · u)(v · v) ≤ (u · v)²`
- `IsTimelike.mul_self_eq_sq_iff`: equality holds exactly for parallel vectors
- `IsTimelike.add`: a sum of future-directed timelike vectors is again one
- `sqrt_add_sqrt_le`, `sqrt_add_sqrt_lt`: reversed triangle inequality

## References
- G. L. Naber, *The Geometry of Minkowski Spacetime*, §1.4
-/

@[expose] public section

namespace PhysicsMath.SpaceTime.Minkowski

/-- A vector `w` that is orthogonal to a timelike vector and satisfies `w · w ≥ 0` is zero. In
other words, the orthogonal complement of a timelike vector is spacelike. -/
theorem eq_zero_of_orthogonal_timelike {u w : FourVector} (hu : IsTimelike u)
    (huw : minkowski u w = 0) (hw : 0 ≤ minkowski w w) : w = 0 := by
  have hu0 := hu.time_ne_zero
  unfold IsTimelike at hu
  rw [minkowski_apply] at hu huw hw
  -- Cauchy–Schwarz for the spatial components.
  have cs : (u 1 * w 1 + u 2 * w 2 + u 3 * w 3) ^ 2
      ≤ (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) := by
    nlinarith [sq_nonneg (u 1 * w 2 - u 2 * w 1), sq_nonneg (u 1 * w 3 - u 3 * w 1),
      sq_nonneg (u 2 * w 3 - u 3 * w 2)]
  have htime : u 1 * w 1 + u 2 * w 2 + u 3 * w 3 = u 0 * w 0 := by linarith
  rw [htime] at cs
  have hS : w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 0 := by
    have h0 : 0 ≤ w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by positivity
    have h1 : u 0 ^ 2 * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) ≤ (u 0 * w 0) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    have h2 : (u 0 ^ 2 - (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2)) * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) ≤ 0 := by
      nlinarith
    have h3 : 0 < u 0 ^ 2 - (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by nlinarith
    exact le_antisymm (nonpos_of_mul_nonpos_right h2 h3) h0
  have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
  have h2 : w 2 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
  have h3 : w 3 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
  have h00 : w 0 = 0 := by
    rw [h1, h2, h3] at huw
    simpa [hu0] using huw
  funext μ
  fin_cases μ <;> assumption

/-- The part of `v` orthogonal to `u`, scaled by `u · u`, and its square. -/
private theorem rejection (u v : FourVector) :
    minkowski u (minkowski u u • v - minkowski u v • u) = 0 ∧
      minkowski (minkowski u u • v - minkowski u v • u)
          (minkowski u u • v - minkowski u v • u)
        = minkowski u u * (minkowski u u * minkowski v v - minkowski u v ^ 2) := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    minkowski_comm v u]
  constructor <;> ring

/-- **Reversed Cauchy–Schwarz inequality**: if `u` is timelike, then
`(u · u)(v · v) ≤ (u · v)²` for every `v`. -/
theorem IsTimelike.mul_self_le_sq {u : FourVector} (hu : IsTimelike u) (v : FourVector) :
    minkowski u u * minkowski v v ≤ minkowski u v ^ 2 := by
  by_contra h
  rw [not_le] at h
  obtain ⟨horth, hsq⟩ := rejection u v
  have hw := eq_zero_of_orthogonal_timelike hu horth
    (by rw [hsq]; exact mul_nonneg (le_of_lt hu) (by linarith))
  rw [hw] at hsq
  simp only [map_zero] at hsq
  exact (mul_pos (show 0 < minkowski u u from hu) (sub_pos.2 h)).ne hsq

/-- Equality in the reversed Cauchy–Schwarz inequality holds exactly when `v` is parallel to the
timelike vector `u`. -/
theorem IsTimelike.mul_self_eq_sq_iff {u : FourVector} (hu : IsTimelike u) (v : FourVector) :
    minkowski u u * minkowski v v = minkowski u v ^ 2 ↔ ∃ r : ℝ, v = r • u := by
  have hu' : minkowski u u ≠ 0 := ne_of_gt hu
  constructor
  · intro h
    obtain ⟨horth, hsq⟩ := rejection u v
    have hw := eq_zero_of_orthogonal_timelike hu horth (by rw [hsq, h, sub_self, mul_zero])
    rw [sub_eq_zero] at hw
    refine ⟨(minkowski u u)⁻¹ * minkowski u v, ?_⟩
    rw [mul_smul, ← hw, inv_smul_smul₀ hu']
  · rintro ⟨r, rfl⟩
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

/-- Two future-directed timelike vectors have a positive inner product. -/
theorem minkowski_pos {u v : FourVector} (hu : IsTimelike u) (hv : IsTimelike v)
    (hu0 : IsFutureDirected u) (hv0 : IsFutureDirected v) : 0 < minkowski u v := by
  unfold IsTimelike at hu hv
  unfold IsFutureDirected at hu0 hv0
  rw [minkowski_apply] at hu hv ⊢
  have cs : (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2
      ≤ (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    nlinarith [sq_nonneg (u 1 * v 2 - u 2 * v 1), sq_nonneg (u 1 * v 3 - u 3 * v 1),
      sq_nonneg (u 2 * v 3 - u 3 * v 2)]
  have hlt : (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)
      < (u 0 * v 0) ^ 2 := by
    rw [mul_pow]
    exact mul_lt_mul'' (by nlinarith) (by nlinarith) (by positivity) (by positivity)
  have habs := abs_lt_of_sq_lt_sq (lt_of_le_of_lt cs hlt) (mul_pos hu0 hv0).le
  linarith [le_abs_self (u 1 * v 1 + u 2 * v 2 + u 3 * v 3)]

/-- The sum of two future-directed timelike vectors is timelike. -/
theorem IsTimelike.add {u v : FourVector} (hu : IsTimelike u) (hv : IsTimelike v)
    (hu0 : IsFutureDirected u) (hv0 : IsFutureDirected v) : IsTimelike (u + v) := by
  have h := minkowski_pos hu hv hu0 hv0
  unfold IsTimelike at hu hv ⊢
  simp only [map_add, LinearMap.add_apply, minkowski_comm v u]
  linarith

/-- The sum of two future-directed vectors is future-directed. -/
theorem IsFutureDirected.add {u v : FourVector} (hu : IsFutureDirected u)
    (hv : IsFutureDirected v) : IsFutureDirected (u + v) :=
  add_pos (α := ℝ) hu hv

/-- **Reversed triangle inequality**: for future-directed timelike vectors,
`√(u · u) + √(v · v) ≤ √((u + v) · (u + v))`. -/
theorem sqrt_add_sqrt_le {u v : FourVector} (hu : IsTimelike u) (hv : IsTimelike v)
    (hu0 : IsFutureDirected u) (hv0 : IsFutureDirected v) :
    √(minkowski u u) + √(minkowski v v) ≤ √(minkowski (u + v) (u + v)) := by
  have hpos := minkowski_pos hu hv hu0 hv0
  have hcs := hu.mul_self_le_sq v
  have huu : 0 ≤ minkowski u u := le_of_lt hu
  have hvv : 0 ≤ minkowski v v := le_of_lt hv
  have hmid : √(minkowski u u) * √(minkowski v v) ≤ minkowski u v := by
    rw [← Real.sqrt_mul huu]
    exact (Real.sqrt_le_left hpos.le).2 hcs
  apply Real.le_sqrt_of_sq_le
  simp only [map_add, LinearMap.add_apply, minkowski_comm v u]
  nlinarith [Real.sq_sqrt huu, Real.sq_sqrt hvv]

/-- The reversed triangle inequality is strict if the two vectors are not parallel. -/
theorem sqrt_add_sqrt_lt {u v : FourVector} (hu : IsTimelike u) (hv : IsTimelike v)
    (hu0 : IsFutureDirected u) (hv0 : IsFutureDirected v) (h : ∀ r : ℝ, v ≠ r • u) :
    √(minkowski u u) + √(minkowski v v) < √(minkowski (u + v) (u + v)) := by
  have hpos := minkowski_pos hu hv hu0 hv0
  have hcs : minkowski u u * minkowski v v < minkowski u v ^ 2 := by
    refine lt_of_le_of_ne (hu.mul_self_le_sq v) fun heq => ?_
    obtain ⟨r, hr⟩ := (hu.mul_self_eq_sq_iff v).1 heq
    exact h r hr
  have huu : 0 ≤ minkowski u u := le_of_lt hu
  have hvv : 0 ≤ minkowski v v := le_of_lt hv
  have hmid : √(minkowski u u) * √(minkowski v v) < minkowski u v := by
    rw [← Real.sqrt_mul huu]
    exact (Real.sqrt_lt' hpos).2 hcs
  apply Real.lt_sqrt_of_sq_lt
  simp only [map_add, LinearMap.add_apply, minkowski_comm v u]
  nlinarith [Real.sq_sqrt huu, Real.sq_sqrt hvv]

end PhysicsMath.SpaceTime.Minkowski

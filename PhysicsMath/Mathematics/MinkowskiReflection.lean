module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.LinearCombination
public import PhysicsMath.SpaceTime.Minkowski.Lorentz

/-!
# Reflections of Minkowski space

The reflection `u ↦ u - 2 (n·u)/(n·n) n` in a four-vector `n` that is not null is a Lorentz
transformation. It fixes the vectors orthogonal to `n` and reverses `n`. Pure linear algebra;
nothing is assumed about nature.

## Main definitions
- `minkowskiReflection n h`: the reflection as an element of the Lorentz group

## Main results
- `minkowskiReflection_of_orthogonal`, `minkowskiReflection_self`, `minkowskiReflection_swap`
- `exists_ne_zero_orthogonal`: some nonzero four-vector is orthogonal to two given ones
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open PhysicsMath.SpaceTime.Minkowski

variable {n u : FourVector}

/-- The linear map `u ↦ u - 2 (n·u)/(n·n) n`. -/
noncomputable def minkowskiReflectionMap (n : FourVector) : FourVector →ₗ[ℝ] FourVector :=
  LinearMap.id - (2 / minkowski n n) • (minkowski n).smulRight n

theorem minkowskiReflectionMap_apply (n u : FourVector) :
    minkowskiReflectionMap n u = u - (2 * minkowski n u / minkowski n n) • n := by
  simp only [minkowskiReflectionMap, LinearMap.sub_apply, LinearMap.id_coe, id_eq,
    LinearMap.smul_apply, LinearMap.smulRight_apply, smul_smul]
  congr 2
  ring

theorem minkowski_reflectionMap (h : minkowski n n ≠ 0) (u v : FourVector) :
    minkowski (minkowskiReflectionMap n u) (minkowskiReflectionMap n v) = minkowski u v := by
  simp only [minkowskiReflectionMap_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, minkowski_comm u n]
  field_simp
  ring

/-- **The reflection in a four-vector that is not null**, a Lorentz transformation. -/
noncomputable def minkowskiReflection (n : FourVector) (h : minkowski n n ≠ 0) : lorentzGroup :=
  lorentzGroup.ofLinearMap (minkowskiReflectionMap n) (minkowski_reflectionMap h)

theorem minkowskiReflection_apply (h : minkowski n n ≠ 0) (u : FourVector) :
    (minkowskiReflection n h).1 u = u - (2 * minkowski n u / minkowski n n) • n :=
  minkowskiReflectionMap_apply n u

theorem minkowskiReflection_of_orthogonal (h : minkowski n n ≠ 0) (hu : minkowski n u = 0) :
    (minkowskiReflection n h).1 u = u := by
  rw [minkowskiReflection_apply, hu, mul_zero, zero_div, zero_smul, sub_zero]

theorem minkowskiReflection_self (h : minkowski n n ≠ 0) :
    (minkowskiReflection n h).1 n = -n := by
  rw [minkowskiReflection_apply, mul_div_cancel_right₀ _ h, two_smul]
  abel

/-- Two vectors of the same square are exchanged by the reflection in their difference. -/
theorem minkowskiReflection_swap {a b : FourVector} (hab : minkowski a a = minkowski b b)
    (h : minkowski (a - b) (a - b) ≠ 0) : (minkowskiReflection (a - b) h).1 a = b := by
  have e : 2 * minkowski (a - b) a = minkowski (a - b) (a - b) := by
    simp only [map_sub, LinearMap.sub_apply, minkowski_comm b a]
    linear_combination hab
  rw [minkowskiReflection_apply, e, div_self h, one_smul, sub_sub_cancel]

/-- Some nonzero four-vector is orthogonal to two given ones. -/
theorem exists_ne_zero_orthogonal (p q : FourVector) :
    ∃ n : FourVector, n ≠ 0 ∧ minkowski n p = 0 ∧ minkowski n q = 0 := by
  have h : LinearMap.ker ((minkowski p).prod (minkowski q)) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff _).1 h
  rw [LinearMap.mem_ker] at hn
  exact ⟨n, hn0, (minkowski_comm _ _).trans (congrArg Prod.fst hn),
    (minkowski_comm _ _).trans (congrArg Prod.snd hn)⟩

end PhysicsMath.Mathematics

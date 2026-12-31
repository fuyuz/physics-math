module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FinCases

/-!
# An affine function that vanishes on a sheet of a hyperboloid

An affine function on `ℝ⁴` that vanishes at all points of the sheet
`q₀ = √(q₁² + q₂² + q₃² + m²)`, `m > 0`, of a hyperboloid vanishes everywhere. So an identity
between affine functions of a momentum that holds on the mass shell, for positive energy, holds
for every momentum.

## Main results
- `affine_eq_zero_of_hyperboloid`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- **An affine function `q ↦ L q + c` that vanishes on the upper sheet of the hyperboloid**
`q₀² = q₁² + q₂² + q₃² + m²`, `m > 0`, vanishes identically. -/
theorem affine_eq_zero_of_hyperboloid {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : (Fin 4 → ℝ) →ₗ[ℝ] E) (c : E) {m : ℝ} (hm : 0 < m)
    (h : ∀ q : Fin 4 → ℝ, 0 < q 0 → q 0 ^ 2 = q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 + m ^ 2 →
      L q + c = 0) : L = 0 ∧ c = 0 := by
  set E₁ : ℝ := √(1 + m ^ 2) with hE₁
  have hE0 : 0 < E₁ := Real.sqrt_pos.2 (by positivity)
  have hE2 : E₁ ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
  set e : Fin 4 → (Fin 4 → ℝ) := fun i => Pi.single i 1 with he
  have hpt : ∀ (i : Fin 4), i ≠ 0 → ∀ s : ℝ, s ^ 2 = 1 → L (E₁ • e 0 + s • e i) + c = 0 := by
    intro i hi s hs
    refine h _ ?_ ?_
    · simp [he, hi.symm, hE0]
    · fin_cases i
      · exact absurd rfl hi
      all_goals simp [he, hE2, hs]
  have hsp : ∀ i : Fin 4, i ≠ 0 → L (e i) = 0 := by
    intro i hi
    have h1 := hpt i hi 1 (by norm_num)
    have h2 := hpt i hi (-1) (by norm_num)
    rw [map_add, map_smul, map_smul] at h1 h2
    have h3 : (2 : ℝ) • L (e i) = 0 := by
      have h4 := congrArg₂ (· - ·) h1 h2
      simp only [sub_zero] at h4
      rw [← h4]
      module
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have h0 : m • L (e 0) + c = 0 := by
    rw [← map_smul]
    refine h _ ?_ ?_
    · simp [he, hm]
    · simp [he]
  have h1 : E₁ • L (e 0) + c = 0 := by
    have h2 := hpt 1 one_ne_zero 1 (by norm_num)
    rwa [map_add, map_smul, map_smul, hsp 1 one_ne_zero, smul_zero, add_zero] at h2
  have hmE : m < E₁ := by
    refine (pow_lt_pow_iff_left₀ hm.le hE0.le two_ne_zero).1 ?_
    rw [hE2]
    linarith
  have h2 : (E₁ - m) • L (e 0) = 0 := by
    have h4 := congrArg₂ (· - ·) h1 h0
    simp only [sub_zero] at h4
    rw [← h4]
    module
  have he0 : L (e 0) = 0 := (smul_eq_zero.1 h2).resolve_left (sub_pos.2 hmE).ne'
  have hL : L = 0 := by
    refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
    rw [LinearMap.comp_apply, LinearMap.zero_comp, LinearMap.zero_apply,
      LinearMap.coe_single]
    by_cases hi : i = 0
    · rw [hi]
      exact he0
    · exact hsp i hi
  refine ⟨hL, ?_⟩
  rwa [he0, smul_zero, zero_add] at h0

end PhysicsMath.Mathematics

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Real quadratic forms evaluated on vectors

A bound `∑ T_{xy} u_x u_y ≤ c ∑ u_x²` for real numbers `u` implies the same bound for vectors of a
complex inner product space, with `Re ⟨ψ_x, ψ_y⟩` in place of `u_x u_y`. Pure mathematics; no
physical assumption is used.

## Main results
- `re_sum_inner_le_of_quadratic_le`
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.Mathematics

/-- A bound for a real quadratic form holds for vectors as well. -/
theorem re_sum_inner_le_of_quadratic_le {Λ E : Type*} [Fintype Λ] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {T : Λ → Λ → ℝ} {c : ℝ}
    (h : ∀ u : Λ → ℝ, ∑ x, ∑ y, u x * T x y * u y ≤ c * ∑ x, u x ^ 2) (ψ : Λ → E) :
    ∑ x, ∑ y, T x y * (⟪ψ x, ψ y⟫_ℂ).re ≤ c * ∑ x, ‖ψ x‖ ^ 2 := by
  set V := Submodule.span ℂ (Set.range ψ) with hV
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range ψ)
  set φ : Λ → V := fun x => ⟨ψ x, Submodule.subset_span (Set.mem_range_self x)⟩ with hφ
  set b := stdOrthonormalBasis ℂ V
  set w : Λ → Fin (Module.finrank ℂ V) → ℂ := fun x i => ⟪b i, φ x⟫_ℂ with hw
  have hin : ∀ x y, (⟪ψ x, ψ y⟫_ℂ).re
      = ∑ i, ((w x i).re * (w y i).re + (w x i).im * (w y i).im) := by
    intro x y
    have e : ⟪ψ x, ψ y⟫_ℂ = ⟪φ x, φ y⟫_ℂ := rfl
    rw [e, ← b.sum_inner_mul_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_conj_symm (φ x), Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hn : ∀ x, ‖ψ x‖ ^ 2 = ∑ i, ((w x i).re ^ 2 + (w x i).im ^ 2) := by
    intro x
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, hin]
    exact Finset.sum_congr rfl fun i _ => by ring
  have key : ∀ u : Fin (Module.finrank ℂ V) → Λ → ℝ,
      ∑ x, ∑ y, T x y * ∑ i, u i x * u i y ≤ c * ∑ x, ∑ i, u i x ^ 2 := by
    intro u
    have e1 : ∑ x, ∑ y, T x y * ∑ i, u i x * u i y
        = ∑ i, ∑ x, ∑ y, u i x * T x y * u i y := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) =>
        Finset.sum_comm (f := fun y i => T x y * (u i x * u i y)), Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => by ring
    rw [e1, Finset.sum_comm (f := fun x i => u i x ^ 2), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => h (u i)
  have h1 := key fun i x => (w x i).re
  have h2 := key fun i x => (w x i).im
  simp only [hin, hn, Finset.sum_add_distrib, mul_add]
  linarith

end PhysicsMath.Mathematics

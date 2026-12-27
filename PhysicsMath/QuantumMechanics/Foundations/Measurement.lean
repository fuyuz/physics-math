module

public import Mathlib.Algebra.Star.StarProjection
public import PhysicsMath.QuantumMechanics.Foundations.Basic

/-!
# Projective measurements

A measurement with finitely many outcomes, described by a family of orthogonal projections that
sum to the identity. This file contains only definitions and their algebraic properties; the
probabilities of the outcomes are given by the Born rule in
`PhysicsMath.QuantumMechanics.Foundations.Postulates`.

## Main definitions
- `ProjectiveMeasurement H ι`: orthogonal projections `P i`, `i : ι`, with `∑ i, P i = 1`
- `ProjectiveMeasurement.observable`: the observable `∑ i, a i • P i`

## Main results
- `ProjectiveMeasurement.sum_norm_sq`: `∑ i, ‖P i v‖² = ‖v‖²`
- `ProjectiveMeasurement.proj_apply_proj_of_ne`: different projections are mutually orthogonal

## References
- J. von Neumann, *Mathematical Foundations of Quantum Mechanics*, Ch. III
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Foundations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι]

/-- A projective measurement with outcomes labelled by the finite type `ι`. -/
structure ProjectiveMeasurement (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ι : Type*) [Fintype ι] where
  /-- The projection onto the states for which the outcome `i` is certain. -/
  proj : ι → H →L[ℂ] H
  /-- Each `proj i` is an orthogonal projection: idempotent and self-adjoint. -/
  isStarProjection : ∀ i, IsStarProjection (proj i)
  /-- The outcomes are exhaustive. -/
  sum_proj : ∑ i, proj i = 1

namespace ProjectiveMeasurement

variable (M : ProjectiveMeasurement H ι)

/-- `‖P v‖² = ⟨P⟩` for the projection `P` of an outcome. -/
theorem norm_sq_proj (i : ι) (v : H) : ‖M.proj i v‖ ^ 2 = expectation (M.proj i) v := by
  have hsymm := (M.isStarProjection i).isSelfAdjoint.isSymmetric
  have hidem : M.proj i (M.proj i v) = M.proj i v := by
    rw [← mul_apply_eq_comp, (M.isStarProjection i).isIdempotentElem.eq]
  have h : ⟪M.proj i v, M.proj i v⟫_ℂ = ⟪v, M.proj i v⟫_ℂ := by
    have := hsymm v (M.proj i v)
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [this, hidem]
  rw [expectation, ← h]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

/-- The projections of the outcomes applied to `v` add up to `v`. -/
theorem sum_proj_apply (v : H) : ∑ i, M.proj i v = v := by
  have h := DFunLike.congr_fun M.sum_proj v
  simpa using h

/-- `∑ i, ‖P i v‖² = ‖v‖²`. -/
theorem sum_norm_sq (v : H) : ∑ i, ‖M.proj i v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp only [norm_sq_proj, expectation]
  rw [← Complex.re_sum, ← inner_sum, M.sum_proj_apply]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) v

/-- The projections of different outcomes are mutually orthogonal. -/
theorem proj_apply_proj_of_ne {i j : ι} (hij : i ≠ j) (v : H) : M.proj i (M.proj j v) = 0 := by
  classical
  have hidem : M.proj j (M.proj j v) = M.proj j v := by
    rw [← mul_apply_eq_comp, (M.isStarProjection j).isIdempotentElem.eq]
  have hsum := M.sum_norm_sq (M.proj j v)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hidem, add_eq_right,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)] at hsum
  have h := hsum i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)

/-- The observable that takes the value `a i` when the outcome is `i`, namely `∑ i, a i • P i`. -/
noncomputable def observable (a : ι → ℝ) : Observable H :=
  ∑ i, a i • (⟨M.proj i, (M.isStarProjection i).isSelfAdjoint⟩ : Observable H)

/-- The action of `M.observable a` on a vector. -/
theorem observable_apply (a : ι → ℝ) (v : H) :
    (M.observable a : H →L[ℂ] H) v = ∑ i, (a i : ℂ) • M.proj i v := by
  simp [observable, Complex.coe_smul]

end ProjectiveMeasurement

end PhysicsMath.QuantumMechanics.Foundations

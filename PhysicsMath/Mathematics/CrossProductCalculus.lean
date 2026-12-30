module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Tactic.LinearCombination
public import PhysicsMath.Mathematics.PartialDeriv
public import PhysicsMath.Mathematics.PathSpeed

/-!
# Derivatives of the vector product and identities for unit vectors

Derivatives of `⬝ᵥ` and `⨯₃` along paths and in the coordinate directions, and the identities of
the vector product for a unit vector and vectors orthogonal to it. Pure mathematics; no physical
assumption is used.

## Main results
- `HasDerivAt.crossProduct`, `partialDeriv_dotProduct`, `partialDeriv_crossProduct`
- `cross_cross_of_orthogonal`: `m × (m × v) = -v` for a unit vector `m` and `v ⊥ m`
- `eq_add_smul_cross_iff`: the equation `v = F + α m × v` solved for `v`
-/

@[expose] public section

open Matrix
open scoped ContDiff

namespace PhysicsMath.Mathematics

/-- The derivative of a vector product along a path. -/
theorem _root_.HasDerivAt.crossProduct {f g : ℝ → Fin 3 → ℝ} {f' g' : Fin 3 → ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun s => f s ⨯₃ g s) (f' ⨯₃ g s + f s ⨯₃ g') s := by
  have h : ∀ i j : Fin 3, HasDerivAt (fun s => f s i * g s j) (f' i * g s j + f s i * g' j) s :=
    fun i j => (hasDerivAt_pi.1 hf i).fun_mul (hasDerivAt_pi.1 hg j)
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i <;>
    simp only [cross_apply, Fin.reduceFinMk, cons_val, Pi.add_apply]
  · exact ((h 1 2).fun_sub (h 2 1)).congr_deriv (by ring)
  · exact ((h 2 0).fun_sub (h 0 2)).congr_deriv (by ring)
  · exact ((h 0 1).fun_sub (h 1 0)).congr_deriv (by ring)

/-- A vector product of continuous functions is continuous. -/
theorem _root_.Continuous.crossProduct {X : Type*} [TopologicalSpace X] {f g : X → Fin 3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => f x ⨯₃ g x := by
  refine continuous_pi fun l => ?_
  fin_cases l <;> simp only [cross_apply, Fin.reduceFinMk, cons_val] <;> fun_prop

/-- The `i`-th component of `A q` in the basis dual to the columns of `A`: the triple product of
`A q` with the columns `i + 1` and `i + 2` is `det A · qᵢ`. -/
theorem mulVec_dotProduct_cross_col (A : Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℝ) (i : Fin 3) :
    (A *ᵥ q) ⬝ᵥ ((fun a => A a (i + 1)) ⨯₃ (fun a => A a (i + 2))) = A.det * q i := by
  rw [det_fin_three]
  simp only [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    cons_val]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, zero_add] <;> ring

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
  {f g : E → Fin 3 → ℝ}

theorem _root_.ContDiff.dotProduct_three (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun x => f x ⬝ᵥ g x :=
  ContDiff.sum fun i _ => (contDiff_pi.1 hf i).mul (contDiff_pi.1 hg i)

theorem _root_.ContDiff.crossProduct (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun x => f x ⨯₃ g x := by
  have h : ∀ i j : Fin 3, ContDiff ℝ n fun x => f x i * g x j :=
    fun i j => (contDiff_pi.1 hf i).mul (contDiff_pi.1 hg j)
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp only [cross_apply, Fin.reduceFinMk, cons_val]
  exacts [(h 1 2).sub (h 2 1), (h 2 0).sub (h 0 2), (h 0 1).sub (h 1 0)]

end Smooth

section Partial

variable {d : ℕ} {f g : (Fin d → ℝ) → Fin 3 → ℝ} {x : Fin d → ℝ}

private theorem hasDerivAt_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin d → ℝ) → E} (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    HasDerivAt (fun s : ℝ => f (x + s • Pi.single i 1)) (partialDeriv i f x) 0 :=
  hf.hasFDerivAt.hasLineDerivAt (Pi.single i 1)

/-- The `i`-th component of a partial derivative is the partial derivative of the component. -/
theorem partialDeriv_apply_coord (hf : DifferentiableAt ℝ f x) (i : Fin d) (j : Fin 3) :
    partialDeriv i f x j = partialDeriv i (fun y => f y j) x :=
  (hasDerivAt_pi.1 (hasDerivAt_partial hf i) j).unique
    (hasDerivAt_partial (differentiableAt_pi.1 hf j) i)

theorem partialDeriv_dotProduct (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin d) :
    partialDeriv i (fun y => f y ⬝ᵥ g y) x
      = partialDeriv i f x ⬝ᵥ g x + f x ⬝ᵥ partialDeriv i g x := by
  have h : DifferentiableAt ℝ (fun y => f y ⬝ᵥ g y) x :=
    DifferentiableAt.fun_sum fun j _ =>
      (differentiableAt_pi.1 hf j).mul (differentiableAt_pi.1 hg j)
  have h' := (hasDerivAt_partial hf i).dotProduct_fin (hasDerivAt_partial hg i)
  simp only [zero_smul, add_zero] at h'
  exact (hasDerivAt_partial h i).unique h'

theorem partialDeriv_crossProduct (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin d) :
    partialDeriv i (fun y => f y ⨯₃ g y) x
      = partialDeriv i f x ⨯₃ g x + f x ⨯₃ partialDeriv i g x := by
  have h : DifferentiableAt ℝ (fun y => f y ⨯₃ g y) x := by
    have h : ∀ j k : Fin 3, DifferentiableAt ℝ (fun y => f y j * g y k) x := fun j k =>
      (differentiableAt_pi.1 hf j).mul (differentiableAt_pi.1 hg k)
    refine differentiableAt_pi.2 fun j => ?_
    fin_cases j <;> simp only [cross_apply, Fin.reduceFinMk, cons_val]
    exacts [(h 1 2).sub (h 2 1), (h 2 0).sub (h 0 2), (h 0 1).sub (h 1 0)]
  have h' := (hasDerivAt_partial hf i).crossProduct (hasDerivAt_partial hg i)
  simp only [zero_smul, add_zero] at h'
  exact (hasDerivAt_partial h i).unique h'

/-- The derivative of a field of unit vectors is orthogonal to the field. -/
theorem dotProduct_partialDeriv_eq_zero (hf : DifferentiableAt ℝ f x)
    (h1 : ∀ y, f y ⬝ᵥ f y = 1) (i : Fin d) : f x ⬝ᵥ partialDeriv i f x = 0 := by
  have h := partialDeriv_dotProduct hf hf i
  simp only [h1, partialDeriv_const, dotProduct_comm (partialDeriv i f x)] at h
  linarith

end Partial

/-- A path of unit vectors has a derivative orthogonal to it. -/
theorem dotProduct_eq_zero_of_hasDerivAt_unit {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) (h1 : ∀ t, f t ⬝ᵥ f t = 1) : f s ⬝ᵥ f' = 0 := by
  have h := hf.dotProduct_fin hf
  simp only [h1] at h
  have h0 := h.unique (hasDerivAt_const s 1)
  rw [dotProduct_comm f'] at h0
  linarith

/-! ### Unit vectors and vectors orthogonal to them -/

variable {m a b v F : Fin 3 → ℝ}

/-- `m × (m × v) = -v` for a unit vector `m` and `v ⊥ m`. -/
theorem cross_cross_of_orthogonal (hm : m ⬝ᵥ m = 1) (hv : m ⬝ᵥ v = 0) :
    m ⨯₃ (m ⨯₃ v) = -v := by
  rw [cross_cross_eq_smul_sub_smul', hm, hv, zero_smul, one_smul, zero_sub]

/-- `(m × a) · (m × b) = a · b` for a unit vector `m` and `a ⊥ m`. -/
theorem cross_dot_cross_of_orthogonal (hm : m ⬝ᵥ m = 1) (ha : m ⬝ᵥ a = 0) (b : Fin 3 → ℝ) :
    (m ⨯₃ a) ⬝ᵥ (m ⨯₃ b) = a ⬝ᵥ b := by
  rw [cross_dot_cross, hm, dotProduct_comm a m, ha]
  ring

/-- `|a ± m × b|² = |a|² + |b|² ∓ 2 m · (a × b)` for a unit vector `m` and `b ⊥ m`. -/
theorem dotProduct_self_add_smul_cross (hm : m ⬝ᵥ m = 1) (hb : m ⬝ᵥ b = 0) {s : ℝ}
    (hs : s ^ 2 = 1) (a : Fin 3 → ℝ) :
    (a + s • (m ⨯₃ b)) ⬝ᵥ (a + s • (m ⨯₃ b))
      = a ⬝ᵥ a + b ⬝ᵥ b - 2 * s * (m ⬝ᵥ (a ⨯₃ b)) := by
  have h1 : a ⬝ᵥ (m ⨯₃ b) = -(m ⬝ᵥ (a ⨯₃ b)) := by
    rw [triple_product_permutation, ← cross_anticomm a b, dotProduct_neg, dotProduct_comm]
  have h2 := cross_dot_cross_of_orthogonal hm hb b
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (m ⨯₃ b) a, h1, h2]
  linear_combination (b ⬝ᵥ b) * hs

/-- **The equation `v = F + α m × v` solved for `v`**: for a unit vector `m` and `F ⊥ m` it says
`(1 + α²) v = F + α m × F`. -/
theorem eq_add_smul_cross_iff (hm : m ⬝ᵥ m = 1) (hF : m ⬝ᵥ F = 0) (α : ℝ) :
    v = F + α • (m ⨯₃ v) ↔ (1 + α ^ 2) • v = F + α • (m ⨯₃ F) := by
  have hmF := cross_cross_of_orthogonal hm hF
  constructor
  · intro h
    have hv : m ⬝ᵥ v = 0 := by
      rw [h, dotProduct_add, hF, dotProduct_smul, dot_self_cross, smul_zero, add_zero]
    have h2 : m ⨯₃ v = m ⨯₃ F - α • v := by
      conv_lhs => rw [h]
      rw [map_add, map_smul, cross_cross_of_orthogonal hm hv, smul_neg, sub_eq_add_neg]
    rw [h2] at h
    linear_combination (norm := module) h
  · intro h
    have h1 : (1 + α ^ 2 : ℝ) ≠ 0 := by positivity
    have h2 : (1 + α ^ 2) • (m ⨯₃ v) = m ⨯₃ F - α • F := by
      rw [← map_smul, h, map_add, map_smul, hmF, smul_neg, sub_eq_add_neg]
    refine smul_right_injective (Fin 3 → ℝ) h1 ?_
    simp only [smul_add, smul_comm (1 + α ^ 2) α, h2, h]
    module

end PhysicsMath.Mathematics

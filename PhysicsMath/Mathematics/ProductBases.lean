module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Product vectors over finitely many two-valued coordinates

Functions on the configurations `ι → Fin 2` of the product form `a ↦ ∏ i, f i (a i)`, and
products of orthonormal vectors. Pure mathematics; no physical assumption is used.

## Main definitions
- `piProductVector f`: the vector `a ↦ ∏ i, f i (a i)`
- `complementBasis v`: `v` and a vector orthogonal to it

## Main results
- `inner_piProductVector`: the scalar product of product vectors factorizes
- `orthonormal_piProductVector`: products of orthonormal vectors are orthonormal
- `sum_prod_mul_eq_zero`: a product whose factor at one coordinate sums to zero, times a function
  that does not depend on that coordinate, sums to zero
- `orthonormal_complementBasis`: `complementBasis v` is orthonormal if `v` is a unit vector
-/

@[expose] public section

open Finset
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product vector `a ↦ ∏ i, f i (a i)`. -/
noncomputable def piProductVector (f : ι → Fin 2 → ℂ) : EuclideanSpace ℂ (ι → Fin 2) :=
  WithLp.toLp 2 fun a => ∏ i, f i (a i)

omit [DecidableEq ι] in
@[simp] theorem piProductVector_apply (f : ι → Fin 2 → ℂ) (a : ι → Fin 2) :
    piProductVector f a = ∏ i, f i (a i) := rfl

/-- The scalar product of product vectors is the product of the scalar products. -/
theorem inner_piProductVector (f g : ι → Fin 2 → ℂ) :
    ⟪piProductVector f, piProductVector g⟫_ℂ = ∏ i, ∑ q, conj (f i q) * g i q := by
  rw [PiLp.inner_apply, Fintype.prod_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [piProductVector_apply, piProductVector_apply, RCLike.inner_apply, map_prod,
    ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => mul_comm _ _

/-- A product vector of unit vectors is a unit vector. -/
theorem norm_piProductVector {f : ι → Fin 2 → ℂ} (hf : ∀ i, ∑ q, ‖f i q‖ ^ 2 = 1) :
    ‖piProductVector f‖ = 1 := by
  have h : ⟪piProductVector f, piProductVector f⟫_ℂ = 1 := by
    rw [inner_piProductVector]
    refine prod_eq_one fun i _ => ?_
    simp only [Complex.conj_mul']
    exact_mod_cast hf i
  rw [inner_self_eq_norm_sq_to_K] at h
  have h' : ‖piProductVector f‖ ^ 2 = 1 := 
    Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h'

/-- Products of orthonormal vectors are orthonormal. -/
theorem orthonormal_piProductVector {f : ι → Fin 2 → Fin 2 → ℂ}
    (hf : ∀ i q q', ∑ x, conj (f i q x) * f i q' x = if q = q' then 1 else 0) :
    Orthonormal ℂ fun k : ι → Fin 2 => piProductVector fun i => f i (k i) := by
  rw [orthonormal_iff_ite]
  intro k k'
  rw [inner_piProductVector]
  simp only [hf]
  split_ifs with h
  · exact prod_eq_one fun i _ => ite_eq_left (congrFun h i)
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- If the factor at the coordinate `i₀` sums to zero and `w` does not depend on this coordinate,
the sum over all configurations vanishes. -/
theorem sum_prod_mul_eq_zero {R : Type*} [CommRing R] (g : ι → Fin 2 → R) (w : (ι → Fin 2) → R)
    (i₀ : ι) (hg : ∑ q, g i₀ q = 0) (hw : ∀ a q, w (Function.update a i₀ q) = w a) :
    ∑ a, (∏ i, g i (a i)) * w a = 0 := by
  let e := (Equiv.funSplitAt i₀ (Fin 2)).symm
  have he₀ : ∀ q c, e (q, c) i₀ = q := fun q c => by simp [e]
  have he : ∀ q q' c, e (q, c) = Function.update (e (q', c)) i₀ q := by
    intro q q' c
    funext j
    by_cases hj : j = i₀
    · subst hj
      rw [Function.update_self, he₀]
    · simp [e, hj]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  refine sum_eq_zero fun c _ => ?_
  have h : ∀ q, (∏ i, g i (e (q, c) i)) * w (e (q, c))
      = g i₀ q * ((∏ i ∈ univ.erase i₀, g i (e (0, c) i)) * w (e (0, c))) := by
    intro q
    rw [← mul_prod_erase univ _ (mem_univ i₀), he₀, mul_assoc]
    congr 2
    · refine prod_congr rfl fun j hj => ?_
      rw [he q 0 c, Function.update_of_ne (ne_of_mem_erase hj)]
    · rw [he q 0 c, hw]
  simp only [h, ← sum_mul, hg, zero_mul]

/-- A basis vector that differs from the product of the states `f i 0` at the site `i₀` stays
orthogonal to it after a multiplication by factors that do not depend on this site. -/
theorem inner_piProductVector_mul_eq_zero {f : ι → Fin 2 → Fin 2 → ℂ}
    (hf : ∀ i q q', ∑ x, conj (f i q x) * f i q' x = if q = q' then 1 else 0)
    (k : ι → Fin 2) {i₀ : ι} (hk : k i₀ ≠ 0) (w : (ι → Fin 2) → ℂ)
    (hw : ∀ a q, w (Function.update a i₀ q) = w a) :
    ⟪piProductVector fun i => f i (k i),
      (WithLp.toLp 2 fun a => w a * piProductVector (fun i => f i 0) a :
        EuclideanSpace ℂ (ι → Fin 2))⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  have h : ∀ a, ⟪piProductVector (fun i => f i (k i)) a,
      w a * piProductVector (fun i => f i 0) a⟫_ℂ
        = (∏ i, conj (f i (k i) (a i)) * f i 0 (a i)) * w a := fun a => by
    simp only [RCLike.inner_apply, piProductVector_apply, map_prod, prod_mul_distrib]
    ring
  simp only [h]
  refine sum_prod_mul_eq_zero (fun i q => conj (f i (k i) q) * f i 0 q) _ i₀ ?_ hw
  rw [hf i₀ (k i₀) 0, ite_eq_right hk]

/-- The unit vector `v` together with a unit vector orthogonal to it. -/
noncomputable def complementBasis (v : Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  ![v, ![-conj (v 1), conj (v 0)]]

@[simp] theorem complementBasis_zero (v : Fin 2 → ℂ) : complementBasis v 0 = v := rfl

theorem orthonormal_complementBasis {v : Fin 2 → ℂ} (hv : ∑ q, ‖v q‖ ^ 2 = 1) (q q' : Fin 2) :
    ∑ x, conj (complementBasis v q x) * complementBasis v q' x = if q = q' then 1 else 0 := by
  have h : conj (v 0) * v 0 + conj (v 1) * v 1 = 1 := by
    rw [Fin.sum_univ_two] at hv
    rw [Complex.conj_mul', Complex.conj_mul']
    exact_mod_cast hv
  fin_cases q <;> fin_cases q' <;> simp [complementBasis, Fin.sum_univ_two]
  · linear_combination h
  · ring
  · ring
  · linear_combination h

end PhysicsMath.Mathematics

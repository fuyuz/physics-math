module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The rank of a real matrix over the complex numbers

## Main results
- `rank_map_ofReal`: a real matrix has the same rank as a complex matrix
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Complex

variable {ι : Type*} [Fintype ι]

/-- A real matrix has the same rank over `ℂ` as over `ℝ`. -/
theorem rank_map_ofReal (A : Matrix ι ι ℝ) : (A.map Complex.ofReal).rank = A.rank := by
  set B := A.map Complex.ofReal with hB
  have hre : ∀ (v : ι → ℂ) a, ((B *ᵥ v) a).re = (A *ᵥ fun b => (v b).re) a := by
    intro v a
    simp only [hB, mulVec, dotProduct, map_apply, re_sum, re_ofReal_mul]
  have him : ∀ (v : ι → ℂ) a, ((B *ᵥ v) a).im = (A *ᵥ fun b => (v b).im) a := by
    intro v a
    simp only [hB, mulVec, dotProduct, map_apply, im_sum, im_ofReal_mul]
  -- the kernel over `ℂ` consists of the pairs of real and imaginary parts in the kernel over `ℝ`
  have hker : ∀ v : ι → ℂ, B *ᵥ v = 0
      ↔ (A *ᵥ fun b => (v b).re) = 0 ∧ (A *ᵥ fun b => (v b).im) = 0 := by
    intro v
    simp only [funext_iff, Pi.zero_apply, Complex.ext_iff, hre, him, zero_re, zero_im, forall_and]
  let e : (LinearMap.ker B.mulVecLin) ≃ₗ[ℝ]
      (LinearMap.ker A.mulVecLin) × (LinearMap.ker A.mulVecLin) :=
    { toFun := fun v => (⟨fun b => (v.1 b).re, ((hker v.1).1 v.2).1⟩,
        ⟨fun b => (v.1 b).im, ((hker v.1).1 v.2).2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun c v => by
        ext b <;> simp
      invFun := fun p => ⟨fun b => ⟨p.1.1 b, p.2.1 b⟩, (hker _).2 ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 := e.finrank_eq
  rw [Module.finrank_prod, finrank_real_of_complex] at h1
  have h2 := B.mulVecLin.finrank_range_add_finrank_ker
  have h3 := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at h2 h3
  rw [finrank_range_mulVecLin] at h2 h3
  omega

end PhysicsMath.Mathematics

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Operators on a tensor power of a finite-dimensional space

The `N`-th tensor power of `ℂ^ι` is `ℂ^(Fin N → ι)`: functions of `N` arguments. This file defines
the operators that act on one factor, the multiplication by a function of the `N` arguments, the
permutations of the factors and the product vectors, and proves how they are related. Pure linear
algebra; no physical assumption is used.

## Main definitions
- `PowerSpace ι N`: the space `ℂ^(Fin N → ι)`
- `atFactor j`: the star algebra homomorphism that lets a matrix act on the factor `j`
- `coordMul f`: multiplication by the real function `f`
- `permFactors σ`: the unitary that permutes the factors
- `IsSymmetricVector ψ`: `ψ` is invariant under all permutations
- `productVector v`: the vector `v 0 ⊗ v 1 ⊗ ...`
- `rankOneMatrix φ`: the matrix `|φ⟩⟨φ|`
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Matrix
open Matrix

namespace PhysicsMath.Mathematics

/-- The `N`-th tensor power of `ℂ^ι`, as the functions of `N` arguments in `ι`. -/
abbrev PowerSpace (ι : Type*) (N : ℕ) := EuclideanSpace ℂ (Fin N → ι)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-! ### Operators on one factor -/

/-- The matrix of `1 ⊗ .. ⊗ B ⊗ .. ⊗ 1` with `B` in the factor `j`. -/
def atFactorMatrix (j : Fin N) (B : Matrix ι ι ℂ) : Matrix (Fin N → ι) (Fin N → ι) ℂ :=
  Matrix.of fun x y => if y = Function.update x j (y j) then B (x j) (y j) else 0

theorem atFactorMatrix_mulVec (j : Fin N) (B : Matrix ι ι ℂ) (ψ : (Fin N → ι) → ℂ)
    (x : Fin N → ι) :
    (atFactorMatrix j B *ᵥ ψ) x = ∑ a, B (x j) a * ψ (Function.update x j a) := by
  simp only [mulVec, dotProduct, atFactorMatrix, of_apply, ite_mul, zero_mul]
  symm
  refine Fintype.sum_of_injective (fun a => Function.update x j a)
    (Function.update_injective x j) _ _ (fun y hy => ?_) (fun a => ?_)
  · exact ite_eq_right_iff.2 fun h => absurd ⟨y j, h.symm⟩ hy
  · simp

omit [Fintype ι] [DecidableEq ι] in
private theorem eq_iff_eq_update (j : Fin N) (x y : Fin N → ι) :
    x = y ↔ y = Function.update x j (y j) ∧ x j = y j := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h, h'⟩
    rw [h, ← h', Function.update_eq_self]

/-- The operator `B` acting on the factor `j`. It is a homomorphism of star algebras: it keeps sums,
products, the unit and adjoints. -/
noncomputable def atFactor (j : Fin N) :
    Matrix ι ι ℂ →⋆ₐ[ℂ] (PowerSpace ι N →L[ℂ] PowerSpace ι N) :=
  (toEuclideanCLM (𝕜 := ℂ)).toStarAlgHom.comp
    { toFun := atFactorMatrix j
      map_one' := by
        refine Matrix.ext fun x y => ?_
        simp only [atFactorMatrix, of_apply, Matrix.one_apply, eq_iff_eq_update j x y, ite_and]
      map_mul' := fun B C => by
        refine Matrix.mulVec_injective (funext fun ψ => funext fun x => ?_)
        rw [← mulVec_mulVec]
        simp only [atFactorMatrix_mulVec, Function.update_self, Function.update_idem,
          Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      map_zero' := by
        refine Matrix.ext fun x y => ?_
        simp [atFactorMatrix]
      map_add' := fun B C => by
        refine Matrix.ext fun x y => ?_
        simp only [atFactorMatrix, of_apply, Matrix.add_apply]
        split_ifs <;> simp
      commutes' := fun c => by
        refine Matrix.ext fun x y => ?_
        simp only [atFactorMatrix, of_apply, Matrix.algebraMap_matrix_apply,
          eq_iff_eq_update j x y, ite_and]
      map_star' := fun B => by
        refine Matrix.ext fun x y => ?_
        have h : x = Function.update y j (x j) ↔ y = Function.update x j (y j) := by
          constructor <;> intro h <;> funext k <;> by_cases hk : k = j
          all_goals first
            | (subst hk; rw [Function.update_self])
            | (rw [Function.update_of_ne hk, congrFun h k, Function.update_of_ne hk])
        simp only [atFactorMatrix, star_eq_conjTranspose, conjTranspose_apply, of_apply, h]
        split_ifs <;> simp }

theorem atFactor_apply (j : Fin N) (B : Matrix ι ι ℂ) (ψ : PowerSpace ι N) (x : Fin N → ι) :
    atFactor j B ψ x = ∑ a, B (x j) a * ψ (Function.update x j a) :=
  atFactorMatrix_mulVec j B ψ.ofLp x

/-- Operators on different factors commute. -/
theorem commute_atFactor {i j : Fin N} (hij : i ≠ j) (B C : Matrix ι ι ℂ) :
    Commute (atFactor i B) (atFactor j C) := by
  refine ContinuousLinearMap.ext fun ψ => PiLp.ext fun x => ?_
  simp only [mul_apply_eq_comp, atFactor_apply, Function.update_of_ne hij,
    Function.update_of_ne hij.symm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Function.update_comm hij.symm]
  ring

/-- An operator on one factor has at most the norm of the operator on `ℂ^ι`. -/
theorem norm_atFactor_apply_le (j : Fin N) (B : Matrix ι ι ℂ) (ψ : PowerSpace ι N) :
    ‖atFactor j B ψ‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) B‖ * ‖ψ‖ := by
  refine (atFactor j B).le_of_opNorm_le ?_ ψ
  have h := NonUnitalStarAlgHom.norm_apply_le
    ((atFactor (ι := ι) j).comp (toEuclideanCLM (𝕜 := ℂ)).symm.toStarAlgHom)
    (toEuclideanCLM (𝕜 := ℂ) B)
  simpa using h

/-! ### Multiplication by a function -/

/-- Multiplication by the real function `f` of the `N` arguments. -/
noncomputable def coordMul (f : (Fin N → ι) → ℝ) : PowerSpace ι N →L[ℂ] PowerSpace ι N :=
  toEuclideanCLM (𝕜 := ℂ) (diagonal fun x => (f x : ℂ))

@[simp]
theorem coordMul_apply (f : (Fin N → ι) → ℝ) (ψ : PowerSpace ι N) (x : Fin N → ι) :
    coordMul f ψ x = f x * ψ x := by
  rw [coordMul]
  exact mulVec_diagonal _ _ x

theorem isSelfAdjoint_coordMul (f : (Fin N → ι) → ℝ) : IsSelfAdjoint (coordMul f) := by
  rw [coordMul, IsSelfAdjoint, ← map_star, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 2
  funext x
  simp

theorem norm_coordMul_apply_le {f : (Fin N → ι) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C)
    (ψ : PowerSpace ι N) : ‖coordMul f ψ‖ ≤ C * ‖ψ‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [coordMul_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hf x) 2) (sq_nonneg _)

theorem commute_coordMul (f g : (Fin N → ι) → ℝ) : Commute (coordMul f) (coordMul g) := by
  refine ContinuousLinearMap.ext fun ψ => PiLp.ext fun x => ?_
  simp only [mul_apply_eq_comp, coordMul_apply]
  ring

/-- A function that does not depend on the argument `j` commutes with the operators on the factor
`j`. -/
theorem commute_coordMul_atFactor {f : (Fin N → ι) → ℝ} {j : Fin N}
    (hf : ∀ x a, f (Function.update x j a) = f x) (B : Matrix ι ι ℂ) :
    Commute (coordMul f) (atFactor j B) := by
  refine ContinuousLinearMap.ext fun ψ => PiLp.ext fun x => ?_
  simp only [mul_apply_eq_comp, coordMul_apply, atFactor_apply, hf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- A diagonal matrix on the factor `j` is the multiplication by a function of the argument `j`. -/
theorem atFactor_diagonal (j : Fin N) (g : ι → ℝ) :
    atFactor j (diagonal fun a => (g a : ℂ)) = coordMul fun x => g (x j) := by
  refine ContinuousLinearMap.ext fun ψ => PiLp.ext fun x => ?_
  rw [atFactor_apply, coordMul_apply, Finset.sum_eq_single (x j)]
  · rw [diagonal_apply_eq, Function.update_eq_self]
  · intro a _ ha
    rw [diagonal_apply_ne _ (Ne.symm ha), zero_mul]
  · simp

/-! ### Permutations of the factors -/

/-- The unitary that permutes the factors: `(U ψ) x = ψ (x ∘ σ)`. -/
noncomputable def permFactors (σ : Equiv.Perm (Fin N)) : PowerSpace ι N ≃ₗᵢ[ℂ] PowerSpace ι N :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr σ (Equiv.refl ι))

omit [DecidableEq ι] in
@[simp]
theorem permFactors_apply (σ : Equiv.Perm (Fin N)) (ψ : PowerSpace ι N) (x : Fin N → ι) :
    permFactors σ ψ x = ψ (x ∘ σ) := rfl

theorem permFactors_atFactor (σ : Equiv.Perm (Fin N)) (j : Fin N) (B : Matrix ι ι ℂ)
    (ψ : PowerSpace ι N) :
    permFactors σ (atFactor j B ψ) = atFactor (σ j) B (permFactors σ ψ) := by
  refine PiLp.ext fun x => ?_
  simp only [permFactors_apply, atFactor_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Function.update_comp_eq_of_injective x σ.injective]

theorem permFactors_coordMul (σ : Equiv.Perm (Fin N)) (f : (Fin N → ι) → ℝ)
    (ψ : PowerSpace ι N) :
    permFactors σ (coordMul f ψ) = coordMul (fun x => f (x ∘ σ)) (permFactors σ ψ) := by
  refine PiLp.ext fun x => ?_
  simp only [permFactors_apply, coordMul_apply]

/-- A vector that does not change if the factors are permuted. -/
def IsSymmetricVector (ψ : PowerSpace ι N) : Prop := ∀ σ : Equiv.Perm (Fin N), permFactors σ ψ = ψ

/-- In a symmetric vector it does not matter on which factor an operator acts. -/
theorem IsSymmetricVector.norm_atFactor_eq {ψ : PowerSpace ι N} (hψ : IsSymmetricVector ψ)
    (B : Matrix ι ι ℂ) (i j : Fin N) : ‖atFactor i B ψ‖ = ‖atFactor j B ψ‖ := by
  have h := permFactors_atFactor (Equiv.swap i j) i B ψ
  rw [Equiv.swap_apply_left, hψ] at h
  rw [← h, LinearIsometryEquiv.norm_map]

/-- The expectation value of an operator on one factor of a symmetric vector does not depend on the
factor. -/
theorem IsSymmetricVector.inner_atFactor_eq {ψ : PowerSpace ι N} (hψ : IsSymmetricVector ψ)
    (B : Matrix ι ι ℂ) (i j : Fin N) : ⟪ψ, atFactor i B ψ⟫_ℂ = ⟪ψ, atFactor j B ψ⟫_ℂ := by
  have h := permFactors_atFactor (Equiv.swap i j) i B ψ
  rw [Equiv.swap_apply_left, hψ] at h
  have h2 := (permFactors (ι := ι) (Equiv.swap i j)).inner_map_map ψ (atFactor i B ψ)
  rw [hψ, h] at h2
  exact h2.symm

/-! ### Product vectors -/

/-- The product vector `v 0 ⊗ .. ⊗ v (N-1)`, that is, `x ↦ ∏ i, v i (x i)`. -/
noncomputable def productVector (v : Fin N → EuclideanSpace ℂ ι) : PowerSpace ι N :=
  WithLp.toLp 2 fun x => ∏ i, v i (x i)

omit [Fintype ι] [DecidableEq ι] in
theorem productVector_apply (v : Fin N → EuclideanSpace ℂ ι) (x : Fin N → ι) :
    productVector v x = ∏ i, v i (x i) := rfl

omit [DecidableEq ι] in
theorem inner_productVector (u v : Fin N → EuclideanSpace ℂ ι) :
    ⟪productVector u, productVector v⟫_ℂ = ∏ i, ⟪u i, v i⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, productVector_apply, map_prod,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i a => v i a * conj (u i a)).symm

theorem atFactor_productVector (j : Fin N) (B : Matrix ι ι ℂ) (v : Fin N → EuclideanSpace ℂ ι) :
    atFactor j B (productVector v)
      = productVector (Function.update v j (toEuclideanCLM (𝕜 := ℂ) B (v j))) := by
  refine PiLp.ext fun x => ?_
  have h : ∀ a, ∏ i, v i (Function.update x j a i)
      = v j a * ∏ i ∈ Finset.univ.erase j, v i (x i) := by
    intro a
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have h' : ∏ i, Function.update v j (toEuclideanCLM (𝕜 := ℂ) B (v j)) i (x i)
      = toEuclideanCLM (𝕜 := ℂ) B (v j) (x j) * ∏ i ∈ Finset.univ.erase j, v i (x i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hB : toEuclideanCLM (𝕜 := ℂ) B (v j) (x j) = ∑ a, B (x j) a * v j a := rfl
  simp only [atFactor_apply, productVector_apply, h, h', hB, Finset.sum_mul, mul_assoc]

/-! ### The projection onto a unit vector -/

/-- The matrix `|φ⟩⟨φ|`. -/
def rankOneMatrix (φ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ := vecMulVec φ (star φ.ofLp)

theorem toEuclideanCLM_rankOneMatrix (φ χ : EuclideanSpace ℂ ι) :
    toEuclideanCLM (𝕜 := ℂ) (rankOneMatrix φ) χ = ⟪φ, χ⟫_ℂ • φ := by
  refine PiLp.ext fun a => ?_
  change ∑ b, φ a * conj (φ b) * χ b = ⟪φ, χ⟫_ℂ * φ a
  rw [PiLp.inner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by rw [RCLike.inner_apply]; ring

omit [DecidableEq ι] in
theorem isStarProjection_rankOneMatrix {φ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1) :
    IsStarProjection (rankOneMatrix φ) := by
  have h : star φ.ofLp ⬝ᵥ φ.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      hφ]
    simp
  constructor
  · change rankOneMatrix φ * rankOneMatrix φ = rankOneMatrix φ
    rw [rankOneMatrix, vecMulVec_mul_vecMulVec, h, one_smul]
  · change (rankOneMatrix φ)ᴴ = rankOneMatrix φ
    rw [rankOneMatrix, conjTranspose_vecMulVec, star_star]

/-- `|φ⟩⟨φ| B |φ⟩⟨φ| = ⟨φ, B φ⟩ |φ⟩⟨φ|`. -/
theorem rankOne_mul_mul_rankOne (f : EuclideanSpace ℂ ι) (B : Matrix ι ι ℂ) :
    rankOneMatrix f * B * rankOneMatrix f
      = ⟪f, toEuclideanCLM (𝕜 := ℂ) B f⟫_ℂ • rankOneMatrix f := by
  have h : star f.ofLp ᵥ* B ⬝ᵥ f.ofLp = ⟪f, toEuclideanCLM (𝕜 := ℂ) B f⟫_ℂ := by
    rw [← dotProduct_mulVec, dotProduct_comm, EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  rw [rankOneMatrix, vecMulVec_mul, vecMulVec_mul_vecMulVec, h, vecMulVec_smul]

theorem atFactor_rankOneMatrix_apply (j : Fin N) (φ : EuclideanSpace ℂ ι) (ψ : PowerSpace ι N)
    (x : Fin N → ι) :
    atFactor j (rankOneMatrix φ) ψ x
      = φ (x j) * ∑ a, conj (φ a) * ψ (Function.update x j a) := by
  simp only [atFactor_apply, rankOneMatrix, vecMulVec_apply, Pi.star_apply, RCLike.star_def,
    Finset.mul_sum, mul_assoc]

end PhysicsMath.Mathematics

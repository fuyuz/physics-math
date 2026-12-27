module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhysicsMath.QuantumMechanics.AngularMomentum.Spectrum

/-!
# A system with angular momentum `j` for every `j = n/2`

For every natural number `n` an explicit angular momentum on `ℂ^(2j+1)`, `j = n/2`, so that the
results of `Spectrum` are not vacuous. The basis vector number `k = 0, …, 2j` is the state with
`J₃ = ħ(j - k)`, and `J₊` has the matrix elements `ħ √((k+1)(2j-k))` from the state `k+1` to the
state `k`.

## Main definitions
- `Triple.ofRaising`: an angular momentum from `J₃` and a raising operator
- `spinRep ħ n hħ`: the angular momentum `j = n/2` on `ℂ^(n+1)`

## Main results
- `spinRep_sq`: `J² = ħ² j(j+1)` on the whole space
- `spinRep_third_single`: the basis vectors are the eigenvectors of `J₃`
- `exists_multiplet_spinRep`: the eigenvalue `ħ² j(j+1)` of `J²` occurs

## Not covered
That every system with `J² = ħ² j(j+1)` is a direct sum of copies of this one is not proved.

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §3.5
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.AngularMomentum

open Foundations Matrix

section ofRaising

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An angular momentum built from the third component `T` and the raising operator `P`, with
`[T, P] = ħP` and `[P, P†] = 2ħT`: the other components are `(P + P†)/2` and `(P - P†)/(2i)`. -/
noncomputable def Triple.ofRaising {ħ : ℝ} (hħ : 0 < ħ) (T : Observable H) (P : H →L[ℂ] H)
    (hTP : ⁅(T : H →L[ℂ] H), P⁆ = (ħ : ℂ) • P)
    (hPP : ⁅P, star P⁆ = (2 * ħ : ℂ) • (T : H →L[ℂ] H)) : Triple ħ H where
  obs := ![⟨(2⁻¹ : ℂ) • (P + star P), by
      rw [selfAdjoint.mem_iff, star_smul, star_add, star_star, add_comm, star_inv₀, star_ofNat]⟩,
    ⟨(-(Complex.I / 2)) • (P - star P), by
      have h : star (-(Complex.I / 2)) = Complex.I / 2 := by
        rw [Complex.star_def, map_neg, map_div₀, Complex.conj_I, map_ofNat, neg_div, neg_neg]
      rw [selfAdjoint.mem_iff, star_smul, star_sub, star_star, h, neg_smul, ← smul_neg,
        neg_sub]⟩, T]
  hbar_pos := hħ
  comm₁₂ := by
    change ⁅(2⁻¹ : ℂ) • (P + star P), (-(Complex.I / 2)) • (P - star P)⁆
      = (Complex.I * ħ) • (T : H →L[ℂ] H)
    have h : ⁅(2⁻¹ : ℂ) • (P + star P), (-(Complex.I / 2)) • (P - star P)⁆
        = (Complex.I / 2) • ⁅P, star P⁆ := by
      simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub]
      module
    rw [h, hPP, smul_smul]
    congr 1
    ring
  comm₂₃ := by
    change ⁅(-(Complex.I / 2)) • (P - star P), (T : H →L[ℂ] H)⁆
      = (Complex.I * ħ) • ((2⁻¹ : ℂ) • (P + star P))
    have hTQ : ⁅(T : H →L[ℂ] H), star P⁆ = -((ħ : ℂ) • star P) := by
      have := congrArg star hTP
      rw [Ring.lie_def, star_sub, star_mul, star_mul, selfAdjoint.star_val_eq, star_smul,
        Complex.star_def, Complex.conj_ofReal] at this
      rw [← this, Ring.lie_def, neg_sub]
    have h : ⁅(-(Complex.I / 2)) • (P - star P), (T : H →L[ℂ] H)⁆
        = (Complex.I / 2) • (⁅(T : H →L[ℂ] H), P⁆ - ⁅(T : H →L[ℂ] H), star P⁆) := by
      simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul]
      module
    rw [h, hTP, hTQ]
    module
  comm₃₁ := by
    change ⁅(T : H →L[ℂ] H), (2⁻¹ : ℂ) • (P + star P)⁆
      = (Complex.I * ħ) • ((-(Complex.I / 2)) • (P - star P))
    have hTQ : ⁅(T : H →L[ℂ] H), star P⁆ = -((ħ : ℂ) • star P) := by
      have := congrArg star hTP
      rw [Ring.lie_def, star_sub, star_mul, star_mul, selfAdjoint.star_val_eq, star_smul,
        Complex.star_def, Complex.conj_ofReal] at this
      rw [← this, Ring.lie_def, neg_sub]
    have h : ⁅(T : H →L[ℂ] H), (2⁻¹ : ℂ) • (P + star P)⁆
        = (2⁻¹ : ℂ) • (⁅(T : H →L[ℂ] H), P⁆ + ⁅(T : H →L[ℂ] H), star P⁆) := by
      simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, mul_add, add_mul]
      module
    have hI : (Complex.I * ħ) * -(Complex.I / 2) = ħ / 2 := by
      linear_combination (-(ħ : ℂ) / 2) * Complex.I_sq
    rw [h, hTP, hTQ, smul_smul, hI]
    module

variable {ħ : ℝ} {hħ : 0 < ħ} {T : Observable H} {P : H →L[ℂ] H}
  {hTP : ⁅(T : H →L[ℂ] H), P⁆ = (ħ : ℂ) • P}
  {hPP : ⁅P, star P⁆ = (2 * ħ : ℂ) • (T : H →L[ℂ] H)}

/-- The raising operator of `ofRaising` is `P`. -/
theorem Triple.raise_ofRaising : (Triple.ofRaising hħ T P hTP hPP).raise = P := by
  change (2⁻¹ : ℂ) • (P + star P) + Complex.I • ((-(Complex.I / 2)) • (P - star P)) = P
  have h : Complex.I * -(Complex.I / 2) = 2⁻¹ := by
    linear_combination (-(1 : ℂ) / 2) * Complex.I_sq
  rw [smul_smul, h]
  module

/-- The lowering operator of `ofRaising` is `P†`. -/
theorem Triple.lower_ofRaising : (Triple.ofRaising hħ T P hTP hPP).lower = star P := by
  change (2⁻¹ : ℂ) • (P + star P) - Complex.I • ((-(Complex.I / 2)) • (P - star P)) = star P
  have h : Complex.I * -(Complex.I / 2) = 2⁻¹ := by
    linear_combination (-(1 : ℂ) / 2) * Complex.I_sq
  rw [smul_smul, h]
  module

end ofRaising

variable (ħ : ℝ) (n : ℕ)

/-- The matrix of `J₃`: diagonal with the entries `ħ(j - k)`, `j = n/2`. -/
noncomputable def thirdMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  diagonal fun k => ((ħ * (n / 2 - (k : ℕ)) : ℝ) : ℂ)

/-- The matrix of `J₊`: it takes the state `l` to the state `l - 1` with the factor
`ħ √(l (n + 1 - l))`. -/
noncomputable def raiseMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun k l => if (k : ℕ) + 1 = l then ((ħ * √((l : ℕ) * (n + 1 - (l : ℕ))) : ℝ) : ℂ) else 0

/-- `[J₃, J₊] = ħ J₊` for the matrices. -/
theorem lie_thirdMatrix_raiseMatrix :
    thirdMatrix ħ n * raiseMatrix ħ n - raiseMatrix ħ n * thirdMatrix ħ n
      = (ħ : ℂ) • raiseMatrix ħ n := by
  ext k l
  rw [thirdMatrix, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases h : (k : ℕ) + 1 = l
  · rw [← h]
    push_cast
    ring
  · simp [raiseMatrix, h]

/-- The squared absolute value of the matrix element of `J₊` from the state `l` to `l - 1`. -/
private theorem raiseMatrix_normSq (l : Fin (n + 1)) :
    ((ħ * √((l : ℕ) * (n + 1 - (l : ℕ))) : ℝ) : ℂ) * ((ħ * √((l : ℕ) * (n + 1 - (l : ℕ))) : ℝ) : ℂ)
      = ((ħ ^ 2 * ((l : ℕ) * (n + 1 - (l : ℕ))) : ℝ) : ℂ) := by
  have hl : ((l : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast l.2.le
  have h : (0 : ℝ) ≤ (l : ℕ) * (n + 1 - (l : ℕ)) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  rw [← Complex.ofReal_mul, mul_mul_mul_comm, Real.mul_self_sqrt h, ← sq]

/-- `J₊ J₊†` is diagonal. -/
theorem raiseMatrix_mul_conjTranspose :
    raiseMatrix ħ n * (raiseMatrix ħ n)ᴴ
      = diagonal fun k : Fin (n + 1) =>
        ((ħ ^ 2 * ((((k : ℕ) : ℝ) + 1) * (n - ((k : ℕ) : ℝ))) : ℝ) : ℂ) := by
  ext k m
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply]
  by_cases hk : (k : ℕ) + 1 < n + 1
  · rw [Finset.sum_eq_single (⟨k + 1, hk⟩ : Fin (n + 1))]
    · by_cases hkm : k = m
      · subst hkm
        have h := raiseMatrix_normSq ħ n ⟨k + 1, hk⟩
        rw [diagonal_apply_eq]
        simp only [raiseMatrix, ite_true, Complex.star_def, Complex.conj_ofReal]
        rw [h]
        push_cast
        ring
      · have : (m : ℕ) ≠ k := fun h => hkm (Fin.ext h.symm)
        simp [raiseMatrix, this, diagonal_apply_ne _ hkm]
    · intro l _ hl
      have : (k : ℕ) + 1 ≠ l := fun h => hl (Fin.ext h.symm)
      simp [raiseMatrix, this]
    · simp
  · have hkn : (k : ℕ) = n := by omega
    rw [Finset.sum_eq_zero]
    · by_cases hkm : k = m
      · subst hkm
        simp [hkn]
      · rw [diagonal_apply_ne _ hkm]
    · intro l _
      have : (k : ℕ) + 1 ≠ l := by omega
      simp [raiseMatrix, this]

/-- `J₊† J₊` is diagonal. -/
theorem conjTranspose_mul_raiseMatrix :
    (raiseMatrix ħ n)ᴴ * raiseMatrix ħ n
      = diagonal fun k : Fin (n + 1) =>
        ((ħ ^ 2 * (((k : ℕ) : ℝ) * (n + 1 - ((k : ℕ) : ℝ))) : ℝ) : ℂ) := by
  ext k m
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply]
  by_cases hk : (k : ℕ) = 0
  · rw [Finset.sum_eq_zero]
    · by_cases hkm : k = m
      · subst hkm
        simp [hk]
      · rw [diagonal_apply_ne _ hkm]
    · intro l _
      have : (l : ℕ) + 1 ≠ k := by omega
      simp [raiseMatrix, this]
  · have hk' : (k : ℕ) - 1 < n + 1 := by omega
    have hk1 : (k : ℕ) - 1 + 1 = k := by omega
    rw [Finset.sum_eq_single (⟨k - 1, hk'⟩ : Fin (n + 1))]
    · by_cases hkm : k = m
      · subst hkm
        rw [diagonal_apply_eq]
        simp only [raiseMatrix, hk1, ite_true, Complex.star_def, Complex.conj_ofReal]
        exact raiseMatrix_normSq ħ n k
      · have : (k : ℕ) ≠ m := fun h => hkm (Fin.ext h)
        simp [raiseMatrix, hk1, this, diagonal_apply_ne _ hkm]
    · intro l _ hl
      have : (l : ℕ) + 1 ≠ k := fun h => hl (Fin.ext (by simp; omega))
      simp [raiseMatrix, this]
    · simp

/-- `[J₊, J₊†] = 2ħ J₃` for the matrices. -/
theorem lie_raiseMatrix_conjTranspose :
    raiseMatrix ħ n * (raiseMatrix ħ n)ᴴ - (raiseMatrix ħ n)ᴴ * raiseMatrix ħ n
      = (2 * ħ : ℂ) • thirdMatrix ħ n := by
  rw [raiseMatrix_mul_conjTranspose, conjTranspose_mul_raiseMatrix, thirdMatrix, diagonal_sub,
    ← diagonal_smul]
  congr 1
  funext k
  rw [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The operator on `ℂ^(n+1)` of a matrix. -/
noncomputable abbrev matrixOp {m : ℕ} :
    Matrix (Fin m) (Fin m) ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) :=
  Matrix.toEuclideanCLM

/-- The third component of `spinRep`. -/
noncomputable def spinThird : Observable (EuclideanSpace ℂ (Fin (n + 1))) :=
  ⟨matrixOp (thirdMatrix ħ n), by
    have h : IsSelfAdjoint (thirdMatrix ħ n) := by
      change (thirdMatrix ħ n)ᴴ = thirdMatrix ħ n
      rw [thirdMatrix, diagonal_conjTranspose]
      congr 1
      funext k
      rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    exact h.map matrixOp⟩

/-- **The angular momentum `j = n/2`** on the space `ℂ^(2j+1)`. -/
noncomputable def spinRep (hħ : 0 < ħ) : Triple ħ (EuclideanSpace ℂ (Fin (n + 1))) :=
  Triple.ofRaising hħ (spinThird ħ n) (matrixOp (raiseMatrix ħ n))
    (by
      change ⁅matrixOp (thirdMatrix ħ n), matrixOp (raiseMatrix ħ n)⁆ = _
      rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, lie_thirdMatrix_raiseMatrix, map_smul])
    (by
      change ⁅matrixOp (raiseMatrix ħ n), star (matrixOp (raiseMatrix ħ n))⁆
        = (2 * ħ : ℂ) • matrixOp (thirdMatrix ħ n)
      rw [Ring.lie_def, ← map_star, ← map_mul, ← map_mul, ← map_sub, ← map_smul,
        star_eq_conjTranspose, lie_raiseMatrix_conjTranspose])

variable (hħ : 0 < ħ)

/-- **`J² = ħ² j(j+1)`** on the whole space of `spinRep`: the representation has one value of the
total angular momentum. -/
theorem spinRep_sq : (spinRep ħ n hħ).sq = casimir ħ n • 1 := by
  have h := (spinRep ħ n hħ).lower_mul_raise
  have hsq : (spinRep ħ n hħ).sq
      = (spinRep ħ n hħ).lower * (spinRep ħ n hħ).raise
        + (spinRep ħ n hħ).J 2 * (spinRep ħ n hħ).J 2 + (ħ : ℂ) • (spinRep ħ n hħ).J 2 := by
    rw [h]
    abel
  have hr : (spinRep ħ n hħ).raise = matrixOp (raiseMatrix ħ n) := Triple.raise_ofRaising
  have hl : (spinRep ħ n hħ).lower = star (matrixOp (raiseMatrix ħ n)) := Triple.lower_ofRaising
  have h3 : (spinRep ħ n hħ).J 2 = matrixOp (thirdMatrix ħ n) := rfl
  rw [hsq, hr, hl, h3, ← map_star, ← map_mul, ← map_mul, ← map_smul, ← map_add, ← map_add,
    ← map_one (matrixOp (m := n + 1)), ← map_smul]
  congr 1
  rw [star_eq_conjTranspose, conjTranspose_mul_raiseMatrix, thirdMatrix, diagonal_mul_diagonal,
    ← diagonal_smul, diagonal_add, diagonal_add, ← diagonal_one, ← diagonal_smul]
  congr 1
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, casimir]
  push_cast
  ring

/-- The basis vector number `k` is an eigenvector of `J₃` with the eigenvalue `ħ(j - k)`. -/
theorem spinRep_third_single (k : Fin (n + 1)) :
    (spinRep ħ n hħ).J 2 (EuclideanSpace.single k 1)
      = ((ħ * (n / 2 - (k : ℕ)) : ℝ) : ℂ) • EuclideanSpace.single k 1 := by
  change matrixOp (thirdMatrix ħ n) (EuclideanSpace.single k 1) = _
  ext i
  change (thirdMatrix ħ n *ᵥ Pi.single k 1) i
    = ((ħ * (n / 2 - (k : ℕ)) : ℝ) : ℂ) * (Pi.single k 1 : Fin (n + 1) → ℂ) i
  rw [thirdMatrix, mulVec_diagonal]
  by_cases h : i = k
  · rw [h]
  · simp [h]

/-- **The quantum number `j = n/2` occurs** for every `n`: there is a nonzero eigenvector of `J²`
with the eigenvalue `ħ² j(j+1)`. -/
theorem exists_multiplet_spinRep :
    ∃ v : EuclideanSpace ℂ (Fin (n + 1)), v ≠ 0 ∧ (spinRep ħ n hħ).sq v = casimir ħ n • v := by
  refine ⟨EuclideanSpace.single 0 1, fun h => ?_, ?_⟩
  · simpa using congrArg norm h
  · rw [spinRep_sq]
    rfl

end PhysicsMath.QuantumMechanics.AngularMomentum

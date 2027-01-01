module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PhysicsMath.Mathematics.SigmaDot

/-!
# The chiral group `SU(2) × SU(2)` and the four fields `(σ, π)`

The fields of the sigma model are `φ = (σ, π₁, π₂, π₃)`, collected in the matrix
`Σ = σ 1 + i π·τ`, where `τ` are the Pauli matrices. Its determinant is `|φ|²`. The chiral group
`SU(2) × SU(2)` acts by `Σ ↦ L Σ R†`; in the fields this is a rotation of `ℝ⁴`. The component `σ`
is invariant exactly under the diagonal subgroup `L = R` (isospin), which is also the group that
leaves the point `(1, 0, 0, 0)` fixed: the three other directions are broken.

## Physical assumptions
None. Everything in this file is algebra.

## Main definitions
- `sigmaMatrix φ`: the matrix `Σ`
- `chiralAction L R φ`: the fields of `L Σ R†`
- `chiralRotation L R`: the `4 × 4` matrix of this action
- `chiralGenerator β α`: the infinitesimal isospin rotation `β` and axial transformation `α`

## Main results
- `det_sigmaMatrix`: `det Σ = |φ|²`, and `sigmaMatrix_mem_specialUnitaryGroup`: `Σ ∈ SU(2)` for
  `|φ| = 1`
- `sigmaMatrix_chiralAction`: the action preserves the form `σ 1 + i π·τ`
- `chiralRotation_transpose_mul_self`, `det_chiralRotation`: it acts by rotations
- `chiralAction_sigma_vacuum_iff`, `forall_chiralAction_sigma_iff`, `chiralAction_vacuum_iff`:
  `σ` is invariant, and `(1,0,0,0)` is fixed, exactly for `L = R`
- `sigmaMatrix_chiralGenerator`, `range_chiralOrbit`, `finrank_range_chiralOrbit`: the generators,
  and the three broken directions

## References
- M. Gell-Mann, M. Lévy, *The axial vector current in beta decay*, Nuovo Cimento 16, 705 (1960)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ChiralSymmetry

open Matrix Complex PhysicsMath.Mathematics
open scoped ComplexConjugate

/-- The squared length `σ² + π²` of the four fields. -/
def fieldSq (φ : Fin 4 → ℝ) : ℝ := ∑ i, φ i ^ 2

/-- The three pion fields `π` among the four fields. -/
def pionPart (φ : Fin 4 → ℝ) : Fin 3 → ℝ := fun a => φ a.succ

theorem fieldSq_eq (φ : Fin 4 → ℝ) : fieldSq φ = φ 0 ^ 2 + φ 1 ^ 2 + φ 2 ^ 2 + φ 3 ^ 2 := by
  rw [fieldSq, Fin.sum_univ_four]

/-- **The matrix** `Σ = σ 1 + i π·τ` of the four fields. -/
noncomputable def sigmaMatrix (φ : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (φ 0 : ℂ) • 1 + I • sigmaDot (pionPart φ)

theorem sigmaMatrix_eq (φ : Fin 4 → ℝ) : sigmaMatrix φ
    = !![(φ 0 : ℂ) + I * φ 3, (φ 2 : ℂ) + I * φ 1;
        -(φ 2 : ℂ) + I * φ 1, (φ 0 : ℂ) - I * φ 3] := by
  have h1 : (Fin.succ (1 : Fin 3)) = (2 : Fin 4) := rfl
  have h2 : (Fin.succ (2 : Fin 3)) = (3 : Fin 4) := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaMatrix, sigmaDot, pionPart, pauliSigma, Fin.sum_univ_three, h1, h2,
      Matrix.add_apply] <;>
    ring_nf <;> simp only [I_sq] <;> ring

/-- The fields read off a matrix of the form `σ 1 + i π·τ`. -/
def fieldOfMatrix (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![(M 0 0).re, (M 0 1).im, (M 0 1).re, (M 0 0).im]

theorem fieldOfMatrix_sigmaMatrix (φ : Fin 4 → ℝ) : fieldOfMatrix (sigmaMatrix φ) = φ := by
  funext i
  fin_cases i <;> simp [fieldOfMatrix, sigmaMatrix_eq]

/-- A matrix whose adjugate is its adjoint has the form `σ 1 + i π·τ`. -/
theorem sigmaMatrix_fieldOfMatrix {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M.adjugate = Mᴴ) :
    sigmaMatrix (fieldOfMatrix M) = M := by
  rw [adjugate_fin_two] at h
  have h11 : M 1 1 = conj (M 0 0) := congrFun (congrFun h 0) 0
  have h10 : -M 1 0 = conj (M 0 1) := congrFun (congrFun h 1) 0
  rw [sigmaMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fieldOfMatrix, h11, neg_eq_iff_eq_neg.1 h10, Complex.ext_iff]

theorem adjugate_sigmaMatrix (φ : Fin 4 → ℝ) : (sigmaMatrix φ).adjugate = (sigmaMatrix φ)ᴴ := by
  rw [adjugate_fin_two, sigmaMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

/-- **The determinant is the squared length**: `det Σ = σ² + π²`. -/
theorem det_sigmaMatrix (φ : Fin 4 → ℝ) : (sigmaMatrix φ).det = fieldSq φ := by
  rw [det_fin_two, sigmaMatrix_eq, fieldSq_eq]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  push_cast
  ring_nf
  simp only [I_sq]
  ring

/-- For `σ² + π² = 1` the matrix `Σ` is in `SU(2)`. -/
theorem sigmaMatrix_mem_specialUnitaryGroup {a : Fin 4 → ℝ} (ha : a ⬝ᵥ a = 1) :
    sigmaMatrix a ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have h : (sigmaMatrix a).det = 1 := by
    have ha' : fieldSq a = 1 := by simpa only [fieldSq, dotProduct, ← sq] using ha
    rw [det_sigmaMatrix, ha', ofReal_one]
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 ?_, h⟩
  rw [star_eq_conjTranspose, ← adjugate_sigmaMatrix, adjugate_mul, h, one_smul]

theorem sigmaMatrix_add (φ ψ : Fin 4 → ℝ) :
    sigmaMatrix (φ + ψ) = sigmaMatrix φ + sigmaMatrix ψ := by
  have h : pionPart (φ + ψ) = pionPart φ + pionPart ψ := rfl
  rw [sigmaMatrix, sigmaMatrix, sigmaMatrix, h, sigmaDot_add, Pi.add_apply, ofReal_add]
  module

theorem sigmaMatrix_smul (c : ℝ) (φ : Fin 4 → ℝ) :
    sigmaMatrix (c • φ) = (c : ℂ) • sigmaMatrix φ := by
  have h : pionPart (c • φ) = c • pionPart φ := rfl
  rw [sigmaMatrix, sigmaMatrix, h, sigmaDot_smul, Pi.smul_apply, smul_eq_mul, ofReal_mul]
  module

/-- The point `(1, 0, 0, 0)`, at which `Σ = 1`. -/
theorem sigmaMatrix_single_zero : sigmaMatrix (Pi.single 0 1) = 1 := by
  have h : pionPart (Pi.single 0 1) = 0 := by
    funext a
    exact Pi.single_eq_of_ne (Fin.succ_ne_zero a) _
  simp [sigmaMatrix, h, sigmaDot]

/-! ### The action of `SU(2) × SU(2)` -/

section Action

variable {L R : Matrix (Fin 2) (Fin 2) ℂ}

/-- **The chiral transformation** `Σ ↦ L Σ R†`, in the four fields. -/
noncomputable def chiralAction (L R : Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fieldOfMatrix (L * sigmaMatrix φ * Rᴴ)

theorem adjugate_of_mem_specialUnitaryGroup (hL : L ∈ specialUnitaryGroup (Fin 2) ℂ) :
    L.adjugate = Lᴴ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff] at hL
  have h := congrArg (L.adjugate * ·) hL.1
  simp only [← Matrix.mul_assoc, adjugate_mul, hL.2, one_smul, Matrix.one_mul,
    Matrix.mul_one] at h
  exact h.symm

/-- **The action preserves the form** `σ 1 + i π·τ`: the fields `chiralAction L R φ` have exactly
the matrix `L Σ R†`. -/
theorem sigmaMatrix_chiralAction (hL : L ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hR : R ∈ specialUnitaryGroup (Fin 2) ℂ) (φ : Fin 4 → ℝ) :
    sigmaMatrix (chiralAction L R φ) = L * sigmaMatrix φ * Rᴴ := by
  refine sigmaMatrix_fieldOfMatrix ?_
  have hR' : Rᴴ.adjugate = R := by
    rw [← adjugate_conjTranspose, adjugate_of_mem_specialUnitaryGroup hR,
      conjTranspose_conjTranspose]
  rw [adjugate_mul_distrib, adjugate_mul_distrib, hR', adjugate_sigmaMatrix,
    adjugate_of_mem_specialUnitaryGroup hL, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose]

/-- The action preserves `σ² + π²`. -/
theorem fieldSq_chiralAction (hL : L ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hR : R ∈ specialUnitaryGroup (Fin 2) ℂ) (φ : Fin 4 → ℝ) :
    fieldSq (chiralAction L R φ) = fieldSq φ := by
  have h := det_sigmaMatrix (chiralAction L R φ)
  rw [sigmaMatrix_chiralAction hL hR, det_mul, det_mul, det_conjTranspose,
    (mem_specialUnitaryGroup_iff.1 hL).2, (mem_specialUnitaryGroup_iff.1 hR).2, star_one, one_mul,
    mul_one, det_sigmaMatrix] at h
  exact_mod_cast h.symm

/-- The matrix of the action on the four fields. -/
noncomputable def chiralRotation (L R : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => chiralAction L R (Pi.single j 1) i

theorem chiralRotation_mulVec (L R : Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin 4 → ℝ) :
    chiralRotation L R *ᵥ φ = chiralAction L R φ := by
  let A : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := chiralAction L R
      map_add' := fun φ ψ => by
        funext i
        simp only [chiralAction, sigmaMatrix_add, Matrix.mul_add, Matrix.add_mul, Pi.add_apply]
        fin_cases i <;> simp [fieldOfMatrix]
      map_smul' := fun c φ => by
        funext i
        simp only [chiralAction, sigmaMatrix_smul, Matrix.mul_smul, Matrix.smul_mul,
          RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        fin_cases i <;> simp [fieldOfMatrix] }
  have h : LinearMap.toMatrix' A = chiralRotation L R := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change chiralAction L R _ i = chiralAction L R _ i
    congr 2
  rw [← h, LinearMap.toMatrix'_mulVec]
  rfl

/-- **The chiral group acts by orthogonal matrices.** -/
theorem chiralRotation_transpose_mul_self (hL : L ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hR : R ∈ specialUnitaryGroup (Fin 2) ℂ) :
    (chiralRotation L R)ᵀ * chiralRotation L R = 1 := by
  set O := chiralRotation L R with hO
  have hq : ∀ φ : Fin 4 → ℝ, (O *ᵥ φ) ⬝ᵥ (O *ᵥ φ) = φ ⬝ᵥ φ := by
    intro φ
    have h := fieldSq_chiralAction hL hR φ
    rw [← chiralRotation_mulVec, ← hO] at h
    simpa only [dotProduct, ← pow_two, fieldSq] using h
  have hb : ∀ φ ψ : Fin 4 → ℝ, (O *ᵥ φ) ⬝ᵥ (O *ᵥ ψ) = φ ⬝ᵥ ψ := by
    intro φ ψ
    have h := hq (φ + ψ)
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, add_dotProduct,
      dotProduct_add, dotProduct_add, hq, hq, dotProduct_comm (O *ᵥ ψ) (O *ᵥ φ),
      dotProduct_comm ψ φ] at h
    linarith
  refine Matrix.ext fun i j => ?_
  have h := hb (Pi.single i 1) (Pi.single j 1)
  rw [mulVec_single_one, mulVec_single_one, single_one_dotProduct, Pi.single_apply] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact h

/-- The matrix of the multiplication by a quaternion, from the left or the right. -/
private theorem det_quaternion (a b c d s : ℝ) :
    (!![a, -b, -c, -d; b, a, -s * d, s * c; c, s * d, a, -s * b; d, -s * c, s * b, a]
      : Matrix (Fin 4) (Fin 4) ℝ).det
      = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (a ^ 2 + s ^ 2 * (b ^ 2 + c ^ 2 + d ^ 2)) := by
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

private theorem det_chiralRotation_one (hL : L ∈ specialUnitaryGroup (Fin 2) ℂ) :
    (chiralRotation L 1).det = 1 ∧ (chiralRotation 1 L).det = 1 := by
  obtain ⟨u, rfl⟩ : ∃ u, L = sigmaMatrix u :=
    ⟨_, (sigmaMatrix_fieldOfMatrix (adjugate_of_mem_specialUnitaryGroup hL)).symm⟩
  have hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1 := by
    have h := det_sigmaMatrix u
    rw [(mem_specialUnitaryGroup_iff.1 hL).2, fieldSq_eq] at h
    exact_mod_cast h.symm
  have hl : chiralRotation (sigmaMatrix u) 1 = !![u 0, -u 1, -u 2, -u 3;
      u 1, u 0, -(-1) * u 3, -1 * u 2; u 2, -1 * u 3, u 0, -(-1) * u 1;
      u 3, -(-1) * u 2, -1 * u 1, u 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [chiralRotation, chiralAction, fieldOfMatrix, sigmaMatrix_eq, Pi.single_apply]
  have hr : chiralRotation 1 (sigmaMatrix u) = !![u 0, -(-u 1), -(-u 2), -(-u 3);
      -u 1, u 0, -1 * -u 3, 1 * -u 2; -u 2, 1 * -u 3, u 0, -1 * -u 1;
      -u 3, -1 * -u 2, 1 * -u 1, u 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [chiralRotation, chiralAction, fieldOfMatrix, sigmaMatrix_eq, Fin.sum_univ_two,
        Pi.single_apply, vecMul, dotProduct]
  refine ⟨?_, ?_⟩
  · rw [hl, det_quaternion, neg_one_sq, one_mul, ← add_assoc, ← add_assoc, hu, one_mul]
  · rw [hr, det_quaternion, one_pow, one_mul, neg_sq, neg_sq, neg_sq, ← add_assoc,
      ← add_assoc, hu, one_mul]

/-- **The chiral group acts by rotations**: the determinant is `1`. -/
theorem det_chiralRotation (hL : L ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hR : R ∈ specialUnitaryGroup (Fin 2) ℂ) : (chiralRotation L R).det = 1 := by
  have h : chiralRotation L R = chiralRotation L 1 * chiralRotation 1 R := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← mulVec_mulVec, chiralRotation_mulVec, chiralRotation_mulVec, chiralRotation_mulVec,
      chiralAction, chiralAction, sigmaMatrix_chiralAction (one_mem _) hR, Matrix.one_mul,
      conjTranspose_one, Matrix.mul_one, Matrix.mul_assoc]
  rw [h, det_mul, (det_chiralRotation_one hL).1, (det_chiralRotation_one hR).2, one_mul]

/-- **The vacuum direction is fixed exactly by the diagonal subgroup** `L = R`. -/
theorem chiralAction_vacuum_iff (hL : L ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hR : R ∈ specialUnitaryGroup (Fin 2) ℂ) :
    chiralAction L R (Pi.single 0 1) = Pi.single 0 1 ↔ L = R := by
  have hRu : Rᴴ * R = 1 := mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 hR).1
  have hRu' : R * Rᴴ = 1 := mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 hR).1
  have key : sigmaMatrix (chiralAction L R (Pi.single 0 1)) = L * Rᴴ := by
    rw [sigmaMatrix_chiralAction hL hR, sigmaMatrix_single_zero, Matrix.mul_one]
  constructor
  · intro h
    rw [h, sigmaMatrix_single_zero] at key
    have h' := congrArg (· * R) key
    simp only [Matrix.one_mul, Matrix.mul_assoc, hRu, Matrix.mul_one] at h'
    exact h'.symm
  · rintro rfl
    rw [hRu', ← sigmaMatrix_single_zero] at key
    have h := congrArg fieldOfMatrix key
    rwa [fieldOfMatrix_sigmaMatrix, fieldOfMatrix_sigmaMatrix] at h

/-- `σ` of the transformed vacuum direction is `1` only for `L = R`. -/
theorem chiralAction_sigma_vacuum_iff (hL : L ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hR : R ∈ specialUnitaryGroup (Fin 2) ℂ) :
    chiralAction L R (Pi.single 0 1) 0 = 1 ↔ L = R := by
  rw [← chiralAction_vacuum_iff hL hR]
  refine ⟨fun h => ?_, fun h => by rw [h, Pi.single_eq_same]⟩
  have hn := fieldSq_chiralAction hL hR (Pi.single 0 1)
  set ψ := chiralAction L R (Pi.single 0 1) with hψ
  have h1 : fieldSq (Pi.single 0 1) = 1 := by simp [fieldSq_eq]
  rw [h1, fieldSq_eq, h] at hn
  have hz : ψ 1 = 0 ∧ ψ 2 = 0 ∧ ψ 3 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> refine pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_
      (sq_nonneg _)) <;> nlinarith [sq_nonneg (ψ 1), sq_nonneg (ψ 2), sq_nonneg (ψ 3)]
  funext i
  fin_cases i <;> simp [h, hz]

/-- **The term `c σ` breaks the symmetry down to isospin**: `σ` is unchanged for every `φ`, so for
every `Σ`, exactly for `L = R`. -/
theorem forall_chiralAction_sigma_iff (hL : L ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hR : R ∈ specialUnitaryGroup (Fin 2) ℂ) :
    (∀ φ, chiralAction L R φ 0 = φ 0) ↔ L = R := by
  refine ⟨fun h => (chiralAction_sigma_vacuum_iff hL hR).1 (by rw [h, Pi.single_eq_same]), ?_⟩
  rintro rfl φ
  have hRu : Lᴴ * L = 1 := mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 hL).1
  have h := congrArg trace (sigmaMatrix_chiralAction hL hL φ)
  rw [trace_mul_cycle, hRu, Matrix.one_mul, sigmaMatrix_eq, sigmaMatrix_eq, trace_fin_two,
    trace_fin_two] at h
  have h' := congrArg Complex.re h
  simp at h'
  linarith

end Action

/-! ### The generators -/

/-- The infinitesimal transformation with isospin rotation `β` and axial transformation `α`:
`δσ = -α·π`, `δπ = σ α - β × π`. -/
def chiralGeneratorMap (β α : Fin 3 → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun φ := ![-(α 0 * φ 1 + α 1 * φ 2 + α 2 * φ 3),
    φ 0 * α 0 - (β 1 * φ 3 - β 2 * φ 2), φ 0 * α 1 - (β 2 * φ 1 - β 0 * φ 3),
    φ 0 * α 2 - (β 0 * φ 2 - β 1 * φ 1)]
  map_add' φ ψ := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c φ := by
    funext i
    fin_cases i <;> simp <;> ring

/-- The generator as a continuous linear map. -/
noncomputable def chiralGenerator (β α : Fin 3 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap (chiralGeneratorMap β α)

theorem chiralGenerator_apply (β α : Fin 3 → ℝ) (φ : Fin 4 → ℝ) :
    chiralGenerator β α φ = ![-(α 0 * φ 1 + α 1 * φ 2 + α 2 * φ 3),
      φ 0 * α 0 - (β 1 * φ 3 - β 2 * φ 2), φ 0 * α 1 - (β 2 * φ 1 - β 0 * φ 3),
      φ 0 * α 2 - (β 0 * φ 2 - β 1 * φ 1)] := rfl

/-- **The generators are those of `Σ ↦ L Σ R†`**: `δΣ = (i/2) a·τ Σ - Σ (i/2) b·τ` with
`a = β + α` and `b = β - α`. -/
theorem sigmaMatrix_chiralGenerator (β α : Fin 3 → ℝ) (φ : Fin 4 → ℝ) :
    sigmaMatrix (chiralGenerator β α φ)
      = (I / 2) • sigmaDot (β + α) * sigmaMatrix φ
        - sigmaMatrix φ * (I / 2) • sigmaDot (β - α) := by
  have hdot : ∀ y : Fin 3 → ℝ, sigmaDot y
      = !![(y 2 : ℂ), y 0 - I * y 1; y 0 + I * y 1, -(y 2 : ℂ)] := by
    intro y
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigmaDot, pauliSigma, Fin.sum_univ_three, mul_comm, sub_eq_add_neg]
  rw [sigmaMatrix_eq, sigmaMatrix_eq, hdot, hdot, chiralGenerator_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;>
    simp only [I_sq, show I ^ 3 = -I by rw [pow_succ, I_sq, neg_one_mul]] <;> ring

/-- The direction into which the generators `(β, α)` move the vacuum `(f, 0, 0, 0)`. -/
noncomputable def chiralOrbit (f : ℝ) : (Fin 3 → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun g := chiralGenerator g.1 g.2 (Pi.single 0 f)
  map_add' g h := by
    funext i
    fin_cases i <;> simp [chiralGenerator_apply, mul_add]
  map_smul' c g := by
    funext i
    fin_cases i <;> simp [chiralGenerator_apply, mul_left_comm]

/-- At the vacuum only the axial generators act: they move the vacuum by `(0, f α)`. -/
theorem chiralOrbit_apply (f : ℝ) (g : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    chiralOrbit f g = Fin.cons 0 (f • g.2) := by
  have h : chiralOrbit f g = ![0, f * g.2 0, f * g.2 1, f * g.2 2] := by
    change chiralGenerator g.1 g.2 (Pi.single 0 f) = _
    rw [chiralGenerator_apply]
    funext i
    fin_cases i <;> simp
  rw [h]
  funext i
  fin_cases i <;> rfl

/-- **The broken directions** are the three pion directions. -/
theorem range_chiralOrbit {f : ℝ} (hf : f ≠ 0) :
    LinearMap.range (chiralOrbit f)
      = LinearMap.ker (LinearMap.proj 0 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) := by
  ext φ
  rw [LinearMap.mem_ker, LinearMap.proj_apply]
  constructor
  · rintro ⟨g, rfl⟩
    rw [chiralOrbit_apply, Fin.cons_zero]
  · intro h
    refine ⟨(0, f⁻¹ • pionPart φ), ?_⟩
    rw [chiralOrbit_apply]
    funext i
    refine Fin.cases ?_ (fun a => ?_) i
    · rw [Fin.cons_zero, h]
    · simp [pionPart, mul_inv_cancel_left₀ hf]

/-- **Three broken directions.** -/
theorem finrank_range_chiralOrbit {f : ℝ} (hf : f ≠ 0) :
    Module.finrank ℝ (LinearMap.range (chiralOrbit f)) = 3 := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.proj 0 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)
  have hs : Function.Surjective (LinearMap.proj 0 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) :=
    fun x => ⟨fun _ => x, rfl⟩
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at h
  rw [range_chiralOrbit hf]
  omega

end PhysicsMath.ParticlePhysics.ChiralSymmetry

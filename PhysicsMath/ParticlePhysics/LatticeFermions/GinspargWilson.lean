module

public import PhysicsMath.Mathematics.ProjectionIndex
public import PhysicsMath.Mathematics.SpectralProjection
public import Mathlib.Analysis.Matrix.PosDef

/-!
# The Ginsparg–Wilson relation, the overlap operator and the index

A lattice Dirac operator `D` on a finite dimensional space (`a = 1`) with `γ₅`-Hermiticity
`D† = γ₅ D γ₅` satisfies the **Ginsparg–Wilson relation** `γ₅ D + D γ₅ = D γ₅ D` exactly if
`D = 1 + γ₅ ε` with a Hermitian `ε`, `ε² = 1`. Neuberger's overlap operator takes for `ε` the sign
of a Hermitian matrix. Then `1 - D` is unitary, so the eigenvalues lie on the circle `|λ - 1| = 1`,
and there is an exact chiral symmetry with `γ̂₅ = γ₅ (1 - D)` (Lüscher). The zero modes of `D`
have a definite chirality and

`n₊ - n₋ = tr γ₅ (1 - D/2) = (tr γ₅ - tr ε)/2`

(Hasenfratz, Laliena and Niedermayer): the index theorem on the lattice.

## Physical assumptions
The lattice action is an input: an operator with `γ₅`-Hermiticity and the Ginsparg–Wilson
relation on a finite lattice. Gauge fields enter only through the matrix `ε`.

## Main definitions
- `IsChirality Γ`
- `IsGinspargWilson Γ D`
- `signMatrix H`, `overlapDirac Γ H`

## Main results
- `isGinspargWilson_iff`
- `isGinspargWilson_overlapDirac`
- `IsGinspargWilson.norm_eigenvalue_sub_one`
- `IsGinspargWilson.luscher_mul_self`, `luscher_relation`
- `IsGinspargWilson.mulVec_zeroMode`
- `IsGinspargWilson.trace_eq_index`, `trace_eq_sub_trace`: **the index**

## Not covered
Locality of the overlap operator, the continuum limit of the index and its relation to the
topological charge of the gauge field.

## References
- P. H. Ginsparg, K. G. Wilson, *A remnant of chiral symmetry on the lattice*, Phys. Rev. D **25**,
  2649 (1982)
- H. Neuberger, *Exactly massless quarks on the lattice*, Phys. Lett. B **417**, 141 (1998)
- P. Hasenfratz, V. Laliena, F. Niedermayer, *The index theorem in QCD with a finite cut-off*,
  Phys. Lett. B **427**, 125 (1998)
- M. Lüscher, *Exact chiral symmetry on the lattice and the Ginsparg–Wilson relation*, Phys.
  Lett. B **428**, 342 (1998)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.LatticeFermions

open Matrix Module PhysicsMath.Mathematics
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n] {Γ D ε H : Matrix n n ℂ}

/-- A chirality matrix, such as `γ₅` on all sites of the lattice: Hermitian with square `1`. -/
structure IsChirality (Γ : Matrix n n ℂ) : Prop where
  /-- `γ₅† = γ₅`. -/
  isHermitian : Γ.IsHermitian
  /-- `γ₅² = 1`. -/
  mul_self : Γ * Γ = 1

/-- **The Ginsparg–Wilson relation** together with `γ₅`-Hermiticity. -/
structure IsGinspargWilson (Γ D : Matrix n n ℂ) : Prop where
  /-- `D† = γ₅ D γ₅`. -/
  conjTranspose_eq : Dᴴ = Γ * D * Γ
  /-- `γ₅ D + D γ₅ = D γ₅ D`. -/
  relation : Γ * D + D * Γ = D * Γ * D

private theorem cancel (hΓ : IsChirality Γ) (X : Matrix n n ℂ) : Γ * (Γ * X) = X := by
  rw [← Matrix.mul_assoc, hΓ.mul_self, Matrix.one_mul]

theorem isGinspargWilson_one_add (hΓ : IsChirality Γ) (hε : ε.IsHermitian) (h2 : ε * ε = 1) :
    IsGinspargWilson Γ (1 + Γ * ε) := by
  constructor
  · rw [conjTranspose_add, conjTranspose_one, conjTranspose_mul, hε.eq, hΓ.isHermitian.eq,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hΓ.mul_self, cancel hΓ]
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
      cancel hΓ, h2]
    abel

/-- The Hermitian involution `ε = γ₅ (D - 1)` of a Ginsparg–Wilson operator. -/
theorem IsGinspargWilson.sign_part (hΓ : IsChirality Γ) (h : IsGinspargWilson Γ D) :
    (Γ * (D - 1)).IsHermitian ∧ Γ * (D - 1) * (Γ * (D - 1)) = 1 ∧ D = 1 + Γ * (Γ * (D - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [IsHermitian, conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
      h.conjTranspose_eq, hΓ.isHermitian.eq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      hΓ.mul_self, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one]
  · have key : Γ * (D * (Γ * D)) = D + Γ * (D * Γ) := by
      rw [← Matrix.mul_assoc D, ← h.relation, Matrix.mul_add, cancel hΓ]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, key, hΓ.mul_self,
      cancel hΓ]
    abel
  · rw [cancel hΓ, add_sub_cancel]

/-- **`D` obeys the Ginsparg–Wilson relation exactly if `D = 1 + γ₅ ε`** with `ε† = ε`,
`ε² = 1`. -/
theorem isGinspargWilson_iff (hΓ : IsChirality Γ) :
    IsGinspargWilson Γ D ↔ ∃ ε : Matrix n n ℂ, ε.IsHermitian ∧ ε * ε = 1 ∧ D = 1 + Γ * ε := by
  constructor
  · exact fun h => ⟨_, h.sign_part hΓ⟩
  · rintro ⟨ε, hε, h2, rfl⟩
    exact isGinspargWilson_one_add hΓ hε h2

/-! ### The overlap operator -/

/-- The **sign** of a Hermitian matrix: `-1` on the eigenvectors of negative eigenvalues, `1` on the
others. -/
noncomputable def signMatrix (H : Matrix n n ℂ) (hH : H.IsHermitian) : Matrix n n ℂ :=
  eigenbasisDiagonal hH fun i => if hH.eigenvalues i < 0 then -1 else 1

theorem isHermitian_signMatrix (hH : H.IsHermitian) : (signMatrix H hH).IsHermitian :=
  isHermitian_eigenbasisDiagonal hH _

theorem signMatrix_mul_self (hH : H.IsHermitian) : signMatrix H hH * signMatrix H hH = 1 := by
  rw [signMatrix, eigenbasisDiagonal_mul, ← eigenbasisDiagonal_one hH]
  congr 1
  funext i
  simp only [Pi.mul_apply, Pi.one_apply]
  split_ifs <;> simp

/-- `H sign H = |H|`, a positive operator: `signMatrix` is the sign. -/
theorem posSemidef_mul_signMatrix (hH : H.IsHermitian) : (H * signMatrix H hH).PosSemidef := by
  have e : H * signMatrix H hH = eigenbasisDiagonal hH fun i => |hH.eigenvalues i| := by
    conv_lhs => arg 1; rw [← eigenbasisDiagonal_eigenvalues hH]
    rw [signMatrix, eigenbasisDiagonal_mul]
    congr 1
    funext i
    simp only [Pi.mul_apply]
    split_ifs with h
    · rw [mul_neg_one, abs_of_neg h]
    · rw [mul_one, abs_of_nonneg (not_lt.1 h)]
  rw [e, eigenbasisDiagonal]
  refine (PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same _
  exact Complex.zero_le_real.2 (abs_nonneg _)

/-- **Neuberger's overlap operator** `1 + γ₅ sign H`. -/
noncomputable def overlapDirac (Γ H : Matrix n n ℂ) (hH : H.IsHermitian) : Matrix n n ℂ :=
  1 + Γ * signMatrix H hH

theorem isGinspargWilson_overlapDirac (hΓ : IsChirality Γ) (hH : H.IsHermitian) :
    IsGinspargWilson Γ (overlapDirac Γ H hH) :=
  isGinspargWilson_one_add hΓ (isHermitian_signMatrix hH) (signMatrix_mul_self hH)

/-! ### Spectrum and exact chiral symmetry -/

namespace IsGinspargWilson

variable (hΓ : IsChirality Γ) (h : IsGinspargWilson Γ D)
include hΓ h

/-- `1 - D` is unitary. -/
theorem conjTranspose_one_sub_mul : (1 - D)ᴴ * (1 - D) = 1 := by
  obtain ⟨hε, h2, hD⟩ := h.sign_part hΓ
  have e : 1 - D = -(Γ * (Γ * (D - 1))) := by rw [cancel hΓ, neg_sub]
  rw [e, conjTranspose_neg, conjTranspose_mul, hε.eq, hΓ.isHermitian.eq, neg_mul_neg,
    Matrix.mul_assoc, cancel hΓ, h2]

/-- **The eigenvalues lie on the circle `|λ - 1| = 1`.** -/
theorem norm_eigenvalue_sub_one {l : ℂ} {x : n → ℂ} (hx : x ≠ 0) (hl : D *ᵥ x = l • x) :
    ‖l - 1‖ = 1 := by
  have hV : (1 - D) *ᵥ x = (1 - l) • x := by
    rw [sub_mulVec, one_mulVec, hl, sub_smul, one_smul]
  have e : star ((1 - D) *ᵥ x) ⬝ᵥ ((1 - D) *ᵥ x) = star x ⬝ᵥ x := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h.conjTranspose_one_sub_mul hΓ,
      one_mulVec]
  rw [hV, star_smul, smul_dotProduct, dotProduct_smul, smul_smul] at e
  have h1 : star (1 - l) * (1 - l) = 1 := by
    refine mul_right_cancel₀ (mt dotProduct_star_self_eq_zero.1 hx) ?_
    rw [one_mul]
    exact e
  rw [RCLike.star_def, Complex.conj_mul'] at h1
  have h2 : ‖1 - l‖ ^ 2 = 1 := by exact_mod_cast h1
  rw [norm_sub_rev]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- `γ̂₅ = γ₅ (1 - D)` has square `1`. -/
theorem luscher_mul_self : Γ * (1 - D) * (Γ * (1 - D)) = 1 := by
  obtain ⟨-, h2, -⟩ := h.sign_part hΓ
  have e : Γ * (1 - D) = -(Γ * (D - 1)) := by rw [← Matrix.mul_neg, neg_sub]
  rw [e, neg_mul_neg, h2]

omit hΓ in
/-- **Lüscher's relation** `D γ̂₅ = -γ₅ D`. -/
theorem luscher_relation : D * (Γ * (1 - D)) = -(Γ * D) := by
  rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc D Γ D, ← h.relation]
  abel

/-! ### Zero modes and the index -/

omit [DecidableEq n] hΓ in
/-- `γ₅` maps zero modes to zero modes. -/
theorem mulVec_zeroMode {x : n → ℂ} (hx : D *ᵥ x = 0) : D *ᵥ (Γ *ᵥ x) = 0 := by
  have e := congrArg (· *ᵥ x) h.relation
  simp only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, zero_add] at e
  exact e

omit hΓ h in
/-- `tr γ₅ (1 - D/2) = (tr γ₅ - tr ε)/2`. -/
theorem trace_eq_sub_trace :
    (Γ * (1 - (1 / 2 : ℂ) • D)).trace = (Γ.trace - (Γ * (D - 1)).trace) / 2 := by
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul]
  ring

/-- **The index theorem on the lattice**: `tr γ₅ (1 - D/2)` is the number of zero modes of positive
chirality minus the number of those of negative chirality. -/
theorem trace_eq_index :
    (Γ * (1 - (1 / 2 : ℂ) • D)).trace
      = (finrank ℂ (LinearMap.ker D.mulVecLin ⊓ LinearMap.ker (Γ - 1).mulVecLin :
          Submodule ℂ (n → ℂ)) : ℂ)
        - finrank ℂ (LinearMap.ker D.mulVecLin ⊓ LinearMap.ker (Γ + 1).mulVecLin :
          Submodule ℂ (n → ℂ)) := by
  obtain ⟨hε, h2, hD⟩ := h.sign_part hΓ
  rw [trace_eq_sub_trace]
  set ε := Γ * (D - 1) with hεd
  -- the projections `(1 + γ₅)/2` and `(1 + ε)/2`
  have half : ∀ S : Matrix n n ℂ, S.IsHermitian → S * S = 1 →
      ((1 / 2 : ℂ) • (1 + S)).IsHermitian
        ∧ (1 / 2 : ℂ) • (1 + S) * ((1 / 2 : ℂ) • (1 + S)) = (1 / 2 : ℂ) • (1 + S)
        ∧ (∀ x, x ∈ LinearMap.range ((1 / 2 : ℂ) • (1 + S)).mulVecLin ↔ S *ᵥ x = x)
        ∧ (∀ x, x ∈ LinearMap.ker ((1 / 2 : ℂ) • (1 + S)).mulVecLin ↔ S *ᵥ x = -x) := by
    intro S hS hS2
    have hi : (1 / 2 : ℂ) • (1 + S) * ((1 / 2 : ℂ) • (1 + S)) = (1 / 2 : ℂ) • (1 + S) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, hS2]
      module
    have happ : ∀ x, ((1 / 2 : ℂ) • (1 + S)) *ᵥ x = (1 / 2 : ℂ) • (x + S *ᵥ x) := fun x => by
      rw [smul_mulVec, add_mulVec, one_mulVec]
    refine ⟨?_, hi, fun x => ?_, fun x => ?_⟩
    · rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_one, hS.eq]
      simp
    · constructor
      · rintro ⟨y, rfl⟩
        have e : S * ((1 / 2 : ℂ) • (1 + S)) = (1 / 2 : ℂ) • (1 + S) := by
          rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hS2, add_comm]
        rw [mulVecLin_apply, mulVec_mulVec, e]
      · intro hx
        refine ⟨x, ?_⟩
        rw [mulVecLin_apply, happ, hx]
        module
    · rw [LinearMap.mem_ker, mulVecLin_apply, happ, smul_eq_zero, or_iff_right (by norm_num),
        add_comm, add_eq_zero_iff_eq_neg]
  obtain ⟨hP, hP2, hPr, hPk⟩ := half Γ hΓ.isHermitian hΓ.mul_self
  obtain ⟨hQ, hQ2, hQr, hQk⟩ := half ε hε h2
  have hDx : ∀ x, D *ᵥ x = x + Γ *ᵥ (ε *ᵥ x) := fun x => by
    conv_lhs => rw [hD]
    rw [add_mulVec, one_mulVec, mulVec_mulVec]
  have hΓΓ : ∀ x, Γ *ᵥ (Γ *ᵥ x) = x := fun x => by rw [mulVec_mulVec, hΓ.mul_self, one_mulVec]
  have hker : ∀ x, D *ᵥ x = 0 ↔ ε *ᵥ x = -(Γ *ᵥ x) := by
    intro x
    rw [hDx, add_comm, add_eq_zero_iff_eq_neg]
    constructor
    · intro e
      rw [← hΓΓ (ε *ᵥ x), e, mulVec_neg]
    · intro e
      rw [e, mulVec_neg, hΓΓ]
  have hp : (LinearMap.ker D.mulVecLin ⊓ LinearMap.ker (Γ - 1).mulVecLin : Submodule ℂ (n → ℂ))
      = LinearMap.range ((1 / 2 : ℂ) • (1 + Γ)).mulVecLin
        ⊓ LinearMap.ker ((1 / 2 : ℂ) • (1 + ε)).mulVecLin := by
    ext x
    simp only [Submodule.mem_inf, hPr, hQk, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec,
      one_mulVec, sub_eq_zero, hker]
    constructor
    · rintro ⟨e, hx⟩
      exact ⟨hx, by rw [e, hx]⟩
    · rintro ⟨hx, e⟩
      exact ⟨by rw [e, hx], hx⟩
  have hm : (LinearMap.ker D.mulVecLin ⊓ LinearMap.ker (Γ + 1).mulVecLin : Submodule ℂ (n → ℂ))
      = LinearMap.range ((1 / 2 : ℂ) • (1 + ε)).mulVecLin
        ⊓ LinearMap.ker ((1 / 2 : ℂ) • (1 + Γ)).mulVecLin := by
    ext x
    simp only [Submodule.mem_inf, hQr, hPk, LinearMap.mem_ker, mulVecLin_apply, add_mulVec,
      one_mulVec, add_eq_zero_iff_eq_neg, hker]
    constructor
    · rintro ⟨e, hx⟩
      exact ⟨by rw [e, hx, neg_neg], hx⟩
    · rintro ⟨e, hx⟩
      exact ⟨by rw [e, hx, neg_neg], hx⟩
  rw [hp, hm, finrank_inf_ker_sub_finrank_inf_ker hP hP2 hQ hQ2]
  simp only [trace_smul, trace_add, smul_eq_mul]
  ring

end IsGinspargWilson

end PhysicsMath.ParticlePhysics.LatticeFermions

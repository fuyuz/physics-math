module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import PhysicsMath.Mathematics.AdjointSU

/-!
# The equivariant maps `8 ⊗ 8 → 8` of `SU(3)`

A bilinear map of traceless `3 × 3` matrices that commutes with `X ↦ g X g†` is a combination of
the commutator and of the traceless part of the anticommutator. The proof differentiates the
equivariance along rotations and then uses the matrix units. Pure mathematics; no physical
assumption is used.

## Main definitions
- `adjointSU g`: `X ↦ g X g†` on the traceless matrices
- `IsAdjointEquivariant L`: `L` commutes with `SU(3)`
- `octetF`, `octetD`: `(T, B) ↦ [T, B]` and `(T, B) ↦ {T, B} - (2/3) tr (T B)`

## Main results
- `isAdjointEquivariant_octetF`, `isAdjointEquivariant_octetD`
- `IsAdjointEquivariant.exists_eq_octetF_add_octetD`: there are no others
- `exists_eq_smul_id_of_adjointSU_comm`: Schur's lemma for the adjoint representation

## References
- S. Okubo, *Note on unitary symmetry in strong interactions*, Prog. Theor. Phys. 27, 949 (1962)
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Complex
open scoped ComplexConjugate Matrix.Norms.Operator

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℂ
local notation "sl₃" => tracelessMatrices (Fin 3)

/-- The adjoint action `X ↦ g X g†` of `SU(3)` on the traceless matrices. -/
def adjointSU (g : M₃) (hg : g ∈ specialUnitaryGroup (Fin 3) ℂ) (X : sl₃) : sl₃ :=
  ⟨g * X * gᴴ, isConjInvariant_tracelessMatrices g hg _ X.2⟩

/-- The bilinear map `L` of the traceless matrices commutes with `SU(3)`. -/
def IsAdjointEquivariant (L : sl₃ →ₗ[ℂ] sl₃ →ₗ[ℂ] sl₃) : Prop :=
  ∀ (g : M₃) (hg : g ∈ specialUnitaryGroup (Fin 3) ℂ) (T B : sl₃),
    L (adjointSU g hg T) (adjointSU g hg B) = adjointSU g hg (L T B)

/-- The traceless part of a matrix. -/
noncomputable def tracelessPart : M₃ →ₗ[ℂ] sl₃ :=
  (LinearMap.id - (3 : ℂ)⁻¹ • (traceLinearMap (Fin 3) ℂ ℂ).smulRight (1 : M₃)).codRestrict _
    fun X => by
    simp [mem_tracelessMatrices, trace_sub, trace_smul]
    ring

theorem coe_tracelessPart (X : M₃) : (tracelessPart X : M₃) = X - (3 : ℂ)⁻¹ • trace X • 1 := rfl

theorem tracelessPart_coe (X : sl₃) : tracelessPart (X : M₃) = X := by
  refine Subtype.ext ?_
  rw [coe_tracelessPart, mem_tracelessMatrices.1 X.2, zero_smul, smul_zero, sub_zero]

/-- **Schur's lemma for the octet**: a linear map of the traceless matrices that commutes with
`SU(3)` is a multiple of the identity. -/
theorem exists_eq_smul_id_of_adjointSU_comm {M : sl₃ →ₗ[ℂ] sl₃}
    (hM : ∀ (g : M₃) (hg : g ∈ specialUnitaryGroup (Fin 3) ℂ) (B : sl₃),
      M (adjointSU g hg B) = adjointSU g hg (M B)) : ∃ c : ℂ, M = c • LinearMap.id := by
  have hne : Nontrivial sl₃ := by
    refine Module.nontrivial_of_finrank_pos (R := ℂ) ?_
    rw [finrank_tracelessMatrices]
    decide
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (K := ℂ) M
  set W : Submodule ℂ M₃ := (Module.End.eigenspace M c).map (Submodule.subtype _) with hW
  have hWle : W ≤ sl₃ := Submodule.map_subtype_le _ _
  have hinv : IsConjInvariant W := by
    rintro g hg _ ⟨B, hB, rfl⟩
    refine ⟨adjointSU g hg B, ?_, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hB ⊢
    rw [hM, hB]
    refine Subtype.ext ?_
    change g * (c • (B : M₃)) * gᴴ = c • (g * (B : M₃) * gᴴ)
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have h0 : W ≠ ⊥ := by
    obtain ⟨B, hB, hB0⟩ := hc.exists_hasEigenvector
    refine (Submodule.ne_bot_iff _).2 ⟨B, ⟨B, hB, rfl⟩, fun h => hB0 (Subtype.ext h)⟩
  have htop := eq_tracelessMatrices_of_le hWle hinv h0
  refine ⟨c, LinearMap.ext fun B => ?_⟩
  have hB : (B : M₃) ∈ W := by
    rw [htop]
    exact B.2
  obtain ⟨B', hB', e⟩ := hB
  obtain rfl : B' = B := Subtype.ext e
  exact Module.End.mem_eigenspace_iff.1 hB'

/-- The commutator `[T, B]`. -/
noncomputable def octetF : sl₃ →ₗ[ℂ] sl₃ →ₗ[ℂ] sl₃ :=
  LinearMap.mk₂ ℂ (fun T B => ⟨(T : M₃) * B - (B : M₃) * T, by
      rw [mem_tracelessMatrices, trace_sub, trace_mul_comm, sub_self]⟩)
    (fun _ _ _ => Subtype.ext (by
      simp only [Submodule.coe_add, Matrix.add_mul, Matrix.mul_add]; abel))
    (fun _ _ _ => Subtype.ext (by
      simp only [SetLike.val_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]))
    (fun _ _ _ => Subtype.ext (by
      simp only [Submodule.coe_add, Matrix.add_mul, Matrix.mul_add]; abel))
    fun _ _ _ => Subtype.ext (by
      simp only [SetLike.val_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])

/-- The traceless part of the anticommutator `{T, B}`. -/
noncomputable def octetD : sl₃ →ₗ[ℂ] sl₃ →ₗ[ℂ] sl₃ :=
  LinearMap.mk₂ ℂ (fun T B => tracelessPart ((T : M₃) * (B : M₃) + (B : M₃) * (T : M₃)))
    (fun _ _ _ => by
      rw [← map_add]; congr 1
      simp only [Submodule.coe_add, Matrix.add_mul, Matrix.mul_add]; abel)
    (fun _ _ _ => by
      rw [← map_smul]; congr 1
      simp only [SetLike.val_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add])
    (fun _ _ _ => by
      rw [← map_add]; congr 1
      simp only [Submodule.coe_add, Matrix.add_mul, Matrix.mul_add]; abel)
    fun _ _ _ => by
      rw [← map_smul]; congr 1
      simp only [SetLike.val_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add]

theorem coe_octetF (T B : sl₃) : (octetF T B : M₃) = (T : M₃) * B - (B : M₃) * T := rfl

theorem coe_octetD (T B : sl₃) :
    (octetD T B : M₃) = (T : M₃) * (B : M₃) + (B : M₃) * (T : M₃)
      - (2 / 3 : ℂ) • trace ((T : M₃) * (B : M₃)) • (1 : M₃) := by
  change (tracelessPart ((T : M₃) * (B : M₃) + (B : M₃) * (T : M₃)) : M₃) = _
  rw [coe_tracelessPart, trace_add, trace_mul_comm (B : M₃), smul_smul, smul_smul]
  congr 2
  ring

private theorem conj_mul_conj {g : M₃} (hg : g ∈ specialUnitaryGroup (Fin 3) ℂ) (X Y : M₃) :
    g * X * gᴴ * (g * Y * gᴴ) = g * (X * Y) * gᴴ := by
  have h : gᴴ * g = 1 := mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 hg).1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc gᴴ g, h, Matrix.one_mul]

private theorem tracelessPart_conj {g : M₃} (hg : g ∈ specialUnitaryGroup (Fin 3) ℂ) (X : M₃) :
    tracelessPart (g * X * gᴴ) = adjointSU g hg (tracelessPart X) := by
  refine Subtype.ext ?_
  change _ = g * (tracelessPart X : M₃) * gᴴ
  rw [coe_tracelessPart, coe_tracelessPart, trace_conj_specialUnitary hg, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    conj_one_specialUnitary' hg]
where
  conj_one_specialUnitary' {g : M₃} (hg : g ∈ specialUnitaryGroup (Fin 3) ℂ) :
      g * 1 * gᴴ = 1 := by
    rw [Matrix.mul_one, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 hg).1]

theorem isAdjointEquivariant_octetF : IsAdjointEquivariant octetF := by
  intro g hg T B
  refine Subtype.ext ?_
  change g * (T : M₃) * gᴴ * (g * (B : M₃) * gᴴ) - g * (B : M₃) * gᴴ * (g * (T : M₃) * gᴴ)
    = g * ((T : M₃) * B - (B : M₃) * T) * gᴴ
  rw [conj_mul_conj hg, conj_mul_conj hg, Matrix.mul_sub, Matrix.sub_mul]

theorem isAdjointEquivariant_octetD : IsAdjointEquivariant octetD := by
  intro g hg T B
  change tracelessPart (g * (T : M₃) * gᴴ * (g * (B : M₃) * gᴴ)
      + g * (B : M₃) * gᴴ * (g * (T : M₃) * gᴴ))
    = adjointSU g hg (tracelessPart ((T : M₃) * (B : M₃) + (B : M₃) * (T : M₃)))
  rw [conj_mul_conj hg, conj_mul_conj hg, ← tracelessPart_conj hg, Matrix.mul_add,
    Matrix.add_mul]

/-! ### The infinitesimal form of equivariance -/

/-- `X` acts on the bilinear map `Φ` as a derivation. -/
private def IsDerivation (Φ : M₃ →ₗ[ℂ] M₃ →ₗ[ℂ] M₃) (X : M₃) : Prop :=
  ∀ T B, Φ (X * T - T * X) B + Φ T (X * B - B * X) = X * Φ T B - Φ T B * X

private theorem isDerivation_of_rotations {Φ : M₃ →ₗ[ℂ] M₃ →ₗ[ℂ] M₃}
    (hΦ : ∀ g ∈ specialUnitaryGroup (Fin 3) ℂ, ∀ T B,
      Φ (g * T * gᴴ) (g * B * gᴴ) = g * Φ T B * gᴴ)
    {a b : Fin 3} (hab : a ≠ b) {w : ℂ} (hw : w * conj w = 1) :
    IsDerivation Φ (single a b w - single b a (conj w)) := by
  intro T B
  set J : M₃ := single a b w - single b a (conj w) with hJ
  set R : ℝ → M₃ := planeRotation a b w with hR
  have hR' : HasDerivAt R J 0 := by
    have hcos : HasDerivAt (fun θ : ℝ => (Real.cos θ : ℂ) - 1) 0 0 := by
      simpa using ((Real.hasDerivAt_cos 0).ofReal_comp).sub_const 1
    have hsin : HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ)) 1 0 := by
      simpa using (Real.hasDerivAt_sin 0).ofReal_comp
    have h := ((hasDerivAt_const (0 : ℝ) (1 : M₃)).add
      (hcos.smul_const (single a a (1 : ℂ) + single b b 1))).add (hsin.smul_const J)
    rw [zero_smul, add_zero, one_smul, zero_add] at h
    exact h
  have hRn : HasDerivAt (fun θ => R (-θ)) (-J) 0 := by
    have h : HasDerivAt R J (-0) := by rwa [neg_zero]
    exact (h.scomp (0 : ℝ) (hasDerivAt_neg 0)).congr_deriv (neg_one_smul ℝ J)
  have h0 : R 0 = 1 := planeRotation_zero a b w
  have hconj : ∀ X : M₃, HasDerivAt (fun θ => R θ * X * R (-θ)) (J * X - X * J) 0 := by
    intro X
    refine ((hR'.mul_const X).mul hRn).congr_deriv ?_
    rw [neg_zero, h0, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, ← sub_eq_add_neg]
  set Ψ : M₃ →L[ℝ] M₃ →L[ℝ] M₃ := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Φ.restrictScalars₁₂ ℝ ℝ)
  have hL : HasDerivAt (fun θ => Φ (R θ * T * R (-θ)) (R θ * B * R (-θ)))
      (Φ (J * T - T * J) B + Φ T (J * B - B * J)) 0 := by
    refine (Ψ.hasDerivAt_of_bilinear (fun _ => hconj T) fun _ => hconj B).congr_deriv ?_
    change Φ (R 0 * T * R (-0)) (J * B - B * J) + Φ (J * T - T * J) (R 0 * B * R (-0)) = _
    rw [neg_zero, h0, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, add_comm]
  have heq : (fun θ => Φ (R θ * T * R (-θ)) (R θ * B * R (-θ)))
      = fun θ => R θ * Φ T B * R (-θ) := by
    funext θ
    have h := hΦ _ (planeRotation_mem_specialUnitaryGroup hab hw θ) T B
    rwa [conjTranspose_planeRotation] at h
  rw [heq] at hL
  exact hL.unique (hconj _)

private theorem isDerivation_single {Φ : M₃ →ₗ[ℂ] M₃ →ₗ[ℂ] M₃}
    (hΦ : ∀ g ∈ specialUnitaryGroup (Fin 3) ℂ, ∀ T B,
      Φ (g * T * gᴴ) (g * B * gᴴ) = g * Φ T B * gᴴ)
    {a b : Fin 3} (hab : a ≠ b) : IsDerivation Φ (single a b 1) := by
  intro T B
  have h1 := isDerivation_of_rotations hΦ hab (w := 1) (by simp) T B
  have h2 := isDerivation_of_rotations hΦ hab (w := I) (by simp [conj_I]) T B
  have hE : (single a b 1 : M₃) = (2 : ℂ)⁻¹ • ((single a b 1 - single b a (conj 1))
      - I • (single a b I - single b a (conj I))) := by
    have e1 : (single a b I : M₃) = I • single a b 1 := by rw [smul_single, smul_eq_mul, mul_one]
    have e2 : (single b a (conj I) : M₃) = -(I • single b a 1) := by
      rw [smul_single, smul_eq_mul, mul_one, conj_I, single_neg]
    rw [map_one, e1, e2]
    simp only [sub_neg_eq_add, smul_add, smul_sub, smul_neg, smul_smul, I_mul_I, neg_smul,
      one_smul]
    module
  rw [hE]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, ← smul_sub,
    map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply] at h1 h2 ⊢
  linear_combination (norm := module) (2 : ℂ)⁻¹ • h1 - ((2 : ℂ)⁻¹ * I) • h2

private theorem IsDerivation.commutator {Φ : M₃ →ₗ[ℂ] M₃ →ₗ[ℂ] M₃} {X Y : M₃}
    (hX : IsDerivation Φ X) (hY : IsDerivation Φ Y) : IsDerivation Φ (X * Y - Y * X) := by
  intro T B
  have hd : ∀ Z : M₃, (X * Y - Y * X) * Z - Z * (X * Y - Y * X)
      = (X * (Y * Z - Z * Y) - (Y * Z - Z * Y) * X)
        - (Y * (X * Z - Z * X) - (X * Z - Z * X) * Y) := by
    intro Z
    noncomm_ring
  rw [hd T, hd B, hd (Φ T B), ← hY T B, ← hX T B]
  have e : ∀ U V W : M₃, U * (V + W) - (V + W) * U = (U * V - V * U) + (U * W - W * U) := by
    intro U V W
    noncomm_ring
  rw [e X, e Y, ← hX, ← hX, ← hY, ← hY]
  simp only [map_sub, LinearMap.sub_apply]
  abel

/-! ### The weights of the images of `E₀₂` -/

/-- The diagonal matrices are derivations, so `Φ (E₀₂, E_cd)` has the weight of `E₀₂ E_cd`. -/
private theorem apply_eq_zero_of_weight {Φ : M₃ →ₗ[ℂ] M₃ →ₗ[ℂ] M₃} {B : M₃} (h : Fin 3 → ℂ)
    (hH : IsDerivation Φ (diagonal h)) (w : ℂ)
    (hB : diagonal h * B - B * diagonal h = w • B) {i j : Fin 3}
    (hij : h i - h j ≠ h 0 - h 2 + w) : Φ (single 0 2 (1 : ℂ)) B i j = 0 := by
  have hE : diagonal h * single 0 2 (1 : ℂ) - single 0 2 (1 : ℂ) * diagonal h
      = (h 0 - h 2) • single 0 2 (1 : ℂ) := by
    ext a b
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, single_apply]
    split_ifs with e
    · rw [← e.1, ← e.2, smul_eq_mul]
      ring
    · simp
  have key := congrFun (congrFun (hH (single 0 2 (1 : ℂ)) B) i) j
  rw [hE, hB, map_smul, map_smul, LinearMap.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, smul_eq_mul,
    smul_eq_mul] at key
  have h0 : (h i - h j - (h 0 - h 2 + w)) * Φ (single 0 2 (1 : ℂ)) B i j = 0 := by
    linear_combination -key
  exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hij)

private theorem diagonal_commutator_single (h : Fin 3 → ℂ) (c d : Fin 3) :
    diagonal h * single c d (1 : ℂ) - single c d 1 * diagonal h
      = (h c - h d) • single c d 1 := by
  ext a b
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, single_apply]
  split_ifs with e
  · rw [← e.1, ← e.2, smul_eq_mul]
    ring
  · simp

/-- A traceless matrix in terms of the matrix units and two diagonal matrices. -/
private theorem eq_sum_basis {X : M₃} (hX : trace X = 0) :
    X = X 0 1 • single 0 1 (1 : ℂ) + X 0 2 • single 0 2 (1 : ℂ) + X 1 0 • single 1 0 (1 : ℂ)
      + X 1 2 • single 1 2 (1 : ℂ) + X 2 0 • single 2 0 (1 : ℂ) + X 2 1 • single 2 1 (1 : ℂ)
      + X 0 0 • (single 0 0 (1 : ℂ) - single 1 1 (1 : ℂ))
      + (-X 2 2) • (single 1 1 (1 : ℂ) - single 2 2 (1 : ℂ)) := by
  rw [trace_fin_three] at hX
  have h1 : X 1 1 = -X 0 0 - X 2 2 := by linear_combination hX
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1, sub_eq_add_neg, add_comm]

private theorem eq_zero_of_forall_basis {f : M₃ →ₗ[ℂ] M₃} (h01 : f (single 0 1 (1 : ℂ)) = 0)
    (h02 : f (single 0 2 (1 : ℂ)) = 0) (h10 : f (single 1 0 (1 : ℂ)) = 0)
    (h12 : f (single 1 2 (1 : ℂ)) = 0)
    (h20 : f (single 2 0 (1 : ℂ)) = 0) (h21 : f (single 2 1 (1 : ℂ)) = 0)
    (ha : f (single 0 0 (1 : ℂ) - single 1 1 (1 : ℂ)) = 0)
    (hb : f (single 1 1 (1 : ℂ) - single 2 2 (1 : ℂ)) = 0)
    {X : M₃} (hX : trace X = 0) : f X = 0 := by
  rw [eq_sum_basis hX]
  simp only [map_add, map_smul, h01, h02, h10, h12, h20, h21, ha, hb, smul_zero, add_zero]

/-- A bilinear map that commutes with `SU(3)`, has traceless values and kills `1` in both
arguments is determined by two numbers on `E₀₂`, and a map for which both vanish is zero. -/
private theorem eq_zero_of_apply_single {Ψ : M₃ →ₗ[ℂ] M₃ →ₗ[ℂ] M₃}
    (hD : ∀ a b : Fin 3, a ≠ b → IsDerivation Ψ (single a b 1))
    (h0 : ∀ B, trace B = 0 → Ψ (single 0 2 (1 : ℂ)) B = 0) {T B : M₃} (hT : trace T = 0)
    (hB : trace B = 0) : Ψ T B = 0 := by
  set Good : M₃ → Prop := fun T => ∀ B, trace B = 0 → Ψ T B = 0 with hGood
  have hstep : ∀ a b : Fin 3, a ≠ b → ∀ T, Good T →
      Good (single a b 1 * T - T * single a b 1) := by
    intro a b hab T hT B hB
    have h := hD a b hab T B
    have htr : trace (single a b 1 * B - B * single a b (1 : ℂ)) = 0 := by
      rw [trace_sub, trace_mul_comm, sub_self]
    rwa [hT B hB, hT _ htr, add_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at h
  have hadd : ∀ S T, Good S → Good T → Good (S + T) := fun S T hS hT B hB => by
    rw [map_add, LinearMap.add_apply, hS B hB, hT B hB, add_zero]
  have hsmul : ∀ (c : ℂ) T, Good T → Good (c • T) := fun c T hT B hB => by
    rw [map_smul, LinearMap.smul_apply, hT B hB, smul_zero]
  have hneg : ∀ T, Good (-T) → Good T := fun T h => by
    simpa using hsmul (-1) _ h
  have g02 : Good (single 0 2 (1 : ℂ)) := h0
  have g12 : Good (single 1 2 (1 : ℂ)) := by
    simpa using hstep 1 0 (by decide) _ g02
  have g01 : Good (single 0 1 (1 : ℂ)) := hneg _ (by
    simpa using hstep 2 1 (by decide) _ g02)
  have ga : Good (single 0 0 (1 : ℂ) - single 1 1 (1 : ℂ)) := hneg _ (by
    simpa using hstep 1 0 (by decide) _ g01)
  have gb : Good (single 1 1 (1 : ℂ) - single 2 2 (1 : ℂ)) := hneg _ (by
    simpa using hstep 2 1 (by decide) _ g12)
  have g10 : Good (single 1 0 (1 : ℂ)) := by
    have h := hstep 1 0 (by decide) _ ga
    have e : (single 1 0 1 : M₃) * (single 0 0 1 - single 1 1 1)
        - (single 0 0 1 - single 1 1 1) * single 1 0 1
        = (2 : ℂ) • single 1 0 1 := by
      simp [Matrix.mul_sub, Matrix.sub_mul, two_smul]
    rw [e] at h
    simpa using hsmul (2 : ℂ)⁻¹ _ h
  have g21 : Good (single 2 1 (1 : ℂ)) := by
    have h := hstep 2 1 (by decide) _ gb
    have e : (single 2 1 1 : M₃) * (single 1 1 1 - single 2 2 1)
        - (single 1 1 1 - single 2 2 1) * single 2 1 1
        = (2 : ℂ) • single 2 1 1 := by
      simp [Matrix.mul_sub, Matrix.sub_mul, two_smul]
    rw [e] at h
    simpa using hsmul (2 : ℂ)⁻¹ _ h
  have g20 : Good (single 2 0 (1 : ℂ)) := by
    simpa using hstep 2 1 (by decide) _ g10
  have hgood : Good T := by
    rw [eq_sum_basis hT]
    exact hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _
      (hsmul _ _ g01) (hsmul _ _ g02)) (hsmul _ _ g10)) (hsmul _ _ g12)) (hsmul _ _ g20))
      (hsmul _ _ g21)) (hsmul _ _ ga)) (hsmul _ _ gb)
  exact hgood B hB

/-! ### The classification -/

/-- The values on `E₀₂` of a bilinear map that commutes with `SU(3)` are those of a combination of
the commutator and the anticommutator. -/
private theorem exists_apply_single_eq {Φ : M₃ →ₗ[ℂ] M₃ →ₗ[ℂ] M₃}
    (hD : ∀ a b : Fin 3, a ≠ b → IsDerivation Φ (single a b 1))
    (htr : ∀ T B, trace (Φ T B) = 0) :
    ∃ α β : ℂ, ∀ B, trace B = 0 → Φ (single 0 2 (1 : ℂ)) B
      = α • (single 0 2 (1 : ℂ) * B - B * single 0 2 (1 : ℂ))
        + β • (single 0 2 (1 : ℂ) * B + B * single 0 2 (1 : ℂ)
          - (2 / 3 : ℂ) • trace (single 0 2 (1 : ℂ) * B) • 1) := by
  have hdiag : ∀ a b : Fin 3, a ≠ b →
      IsDerivation Φ (diagonal (Pi.single a 1 - Pi.single b 1)) := by
    intro a b hab
    have h := (hD a b hab).commutator (hD b a hab.symm)
    have e : single a b (1 : ℂ) * single b a 1 - single b a 1 * single a b 1
        = diagonal (Pi.single a 1 - Pi.single b 1) := by
      rw [single_mul_single_same, single_mul_single_same, mul_one, ← diagonal_single,
        ← diagonal_single, diagonal_sub]
      rfl
    rwa [e] at h
  have h1 := hdiag 0 1 (by decide)
  have h2 := hdiag 1 2 (by decide)
  have hw : ∀ c d i j : Fin 3,
      (∃ h ∈ ([Pi.single 0 1 - Pi.single 1 1, Pi.single 1 1 - Pi.single 2 1] :
          List (Fin 3 → ℂ)), h i - h j ≠ h 0 - h 2 + (h c - h d)) →
        Φ (single 0 2 (1 : ℂ)) (single c d (1 : ℂ)) i j = 0 := by
    rintro c d i j ⟨h, hmem, hij⟩
    have hH : IsDerivation Φ (diagonal h) := by
      rcases List.mem_pair.1 hmem with rfl | rfl
      exacts [h1, h2]
    exact apply_eq_zero_of_weight h hH _ (diagonal_commutator_single h c d) hij
  -- the weights: which entries of the images can be different from zero
  have z20 : ∀ i j : Fin 3, i ≠ j → Φ (single 0 2 (1 : ℂ)) (single 2 0 (1 : ℂ)) i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact hw _ _ _ _ (by norm_num [Pi.single_apply, Fin.ext_iff, List.mem_cons])
  have z21 : ∀ i j : Fin 3, ¬(i = 0 ∧ j = 1) →
      Φ (single 0 2 (1 : ℂ)) (single 2 1 (1 : ℂ)) i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd ⟨rfl, rfl⟩ hij
      | exact hw _ _ _ _ (by norm_num [Pi.single_apply, Fin.ext_iff, List.mem_cons])
  have z10 : ∀ i j : Fin 3, ¬(i = 1 ∧ j = 2) →
      Φ (single 0 2 (1 : ℂ)) (single 1 0 (1 : ℂ)) i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd ⟨rfl, rfl⟩ hij
      | exact hw _ _ _ _ (by norm_num [Pi.single_apply, Fin.ext_iff, List.mem_cons])
  have z01 : Φ (single 0 2 (1 : ℂ)) (single 0 1 (1 : ℂ)) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> first
      | exact hw _ _ _ _ (by norm_num [Pi.single_apply, Fin.ext_iff, List.mem_cons])
  have z02 : Φ (single 0 2 (1 : ℂ)) (single 0 2 (1 : ℂ)) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> first
      | exact hw _ _ _ _ (by norm_num [Pi.single_apply, Fin.ext_iff, List.mem_cons])
  have z12 : Φ (single 0 2 (1 : ℂ)) (single 1 2 (1 : ℂ)) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> first
      | exact hw _ _ _ _ (by norm_num [Pi.single_apply, Fin.ext_iff, List.mem_cons])
  set p := Φ (single 0 2 (1 : ℂ)) (single 2 0 (1 : ℂ)) 0 0 with hp
  set q := Φ (single 0 2 (1 : ℂ)) (single 2 0 (1 : ℂ)) 1 1 with hq
  set c := Φ (single 0 2 (1 : ℂ)) (single 2 1 (1 : ℂ)) 0 1 with hc
  set e := Φ (single 0 2 (1 : ℂ)) (single 1 0 (1 : ℂ)) 1 2 with he
  have m21 : Φ (single 0 2 (1 : ℂ)) (single 2 1 (1 : ℂ)) = c • single 0 1 (1 : ℂ) := by
    ext i j
    rw [Matrix.smul_apply, single_apply]
    split_ifs with h
    · rw [← h.1, ← h.2, smul_eq_mul, mul_one]
    · rw [smul_zero, z21 i j fun x => h ⟨x.1.symm, x.2.symm⟩]
  have m10 : Φ (single 0 2 (1 : ℂ)) (single 1 0 (1 : ℂ)) = e • single 1 2 (1 : ℂ) := by
    ext i j
    rw [Matrix.smul_apply, single_apply]
    split_ifs with h
    · rw [← h.1, ← h.2, smul_eq_mul, mul_one]
    · rw [smul_zero, z10 i j fun x => h ⟨x.1.symm, x.2.symm⟩]
  have m20 : Φ (single 0 2 (1 : ℂ)) (single 2 0 (1 : ℂ)) = diagonal ![p, q, -p - q] := by
    have h22 : Φ (single 0 2 (1 : ℂ)) (single 2 0 (1 : ℂ)) 2 2 = -p - q := by
      have h := htr (single 0 2 (1 : ℂ)) (single 2 0 (1 : ℂ))
      rw [trace_fin_three] at h
      linear_combination h
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rw [diagonal_apply_eq]
      fin_cases i
      exacts [rfl, rfl, h22]
    · rw [diagonal_apply_ne _ hij, z20 i j hij]
  -- the raising operators `E₀₁` and `E₁₂` annihilate `E₀₂`
  have hraise : ∀ a b : Fin 3, a ≠ b → b ≠ 0 → a ≠ 2 → ∀ B,
      Φ (single 0 2 (1 : ℂ)) (single a b 1 * B - B * single a b 1)
        = single a b 1 * Φ (single 0 2 (1 : ℂ)) B - Φ (single 0 2 (1 : ℂ)) B * single a b 1 := by
    intro a b hab hb ha B
    have h := hD a b hab (single 0 2 (1 : ℂ)) B
    have e0 : single a b (1 : ℂ) * single 0 2 (1 : ℂ) - single 0 2 (1 : ℂ) * single a b 1 = 0 := by
      rw [single_mul_single_of_ne (h := hb), single_mul_single_of_ne (h := ha.symm), sub_zero]
    rwa [e0, map_zero, LinearMap.zero_apply, zero_add] at h
  have ma : Φ (single 0 2 (1 : ℂ)) (single 0 0 (1 : ℂ) - single 1 1 (1 : ℂ))
      = e • single 0 2 (1 : ℂ) := by
    have h := hraise 0 1 (by decide) (by decide) (by decide) (single 1 0 (1 : ℂ))
    rw [m10] at h
    simpa using h
  have mb : Φ (single 0 2 (1 : ℂ)) (single 1 1 (1 : ℂ) - single 2 2 (1 : ℂ))
      = -c • single 0 2 (1 : ℂ) := by
    have h := hraise 1 2 (by decide) (by decide) (by decide) (single 2 1 (1 : ℂ))
    rw [m21] at h
    simpa using h
  have hc' : c = p - q := by
    have h := congrFun (congrFun
      (hraise 0 1 (by decide) (by decide) (by decide) (single 2 0 (1 : ℂ))) 0) 1
    rw [m20] at h
    simp [m21] at h
    linear_combination -h
  have he' : e = -p - 2 * q := by
    have h := congrFun (congrFun
      (hraise 1 2 (by decide) (by decide) (by decide) (single 2 0 (1 : ℂ))) 1) 2
    rw [m20] at h
    simp [m10] at h
    linear_combination h
  have hp' : p = (2 * c - e) / 3 := by
    rw [hc', he']
    ring
  have hq' : q = -(c + e) / 3 := by
    rw [hc', he']
    ring
  refine ⟨(c - e) / 2, (c + e) / 2, fun B hB => ?_⟩
  set F : M₃ →ₗ[ℂ] M₃ := Φ (single 0 2 (1 : ℂ))
    - (((c - e) / 2) • (LinearMap.mulLeft ℂ (single 0 2 (1 : ℂ))
          - LinearMap.mulRight ℂ (single 0 2 (1 : ℂ)))
      + ((c + e) / 2) • (LinearMap.mulLeft ℂ (single 0 2 (1 : ℂ))
          + LinearMap.mulRight ℂ (single 0 2 (1 : ℂ))
          - (2 / 3 : ℂ) • ((traceLinearMap (Fin 3) ℂ ℂ)
              ∘ₗ LinearMap.mulLeft ℂ (single 0 2 (1 : ℂ))).smulRight 1)) with hF
  have hFapp : ∀ B, F B = Φ (single 0 2 (1 : ℂ)) B
      - (((c - e) / 2) • (single 0 2 (1 : ℂ) * B - B * single 0 2 (1 : ℂ))
        + ((c + e) / 2) • (single 0 2 (1 : ℂ) * B + B * single 0 2 (1 : ℂ)
          - (2 / 3 : ℂ) • trace (single 0 2 (1 : ℂ) * B) • 1)) := fun _ => rfl
  rw [← sub_eq_zero, ← hFapp]
  refine eq_zero_of_forall_basis ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hB
  all_goals
    rw [hFapp]
    simp only [z01, z02, z12, m21, m10, m20, ma, mb]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_sub, Matrix.sub_mul, trace_single_eq_of_ne, trace_single_eq_same,
        hp', hq'] <;> ring

/-- **There are exactly two equivariant couplings of two octets to an octet**: every bilinear map
of the traceless matrices that commutes with `SU(3)` is a combination of the commutator and of the
traceless part of the anticommutator. -/
theorem IsAdjointEquivariant.exists_eq_octetF_add_octetD {L : sl₃ →ₗ[ℂ] sl₃ →ₗ[ℂ] sl₃}
    (hL : IsAdjointEquivariant L) : ∃ α β : ℂ, L = α • octetF + β • octetD := by
  set extend : (sl₃ →ₗ[ℂ] sl₃ →ₗ[ℂ] sl₃) → M₃ →ₗ[ℂ] M₃ →ₗ[ℂ] M₃ := fun L =>
    (L.compl₁₂ tracelessPart tracelessPart).compr₂ (Submodule.subtype _) with hext
  have happ : ∀ L T B, extend L T B = (L (tracelessPart T) (tracelessPart B) : M₃) :=
    fun _ _ _ => rfl
  have hequiv : ∀ L, IsAdjointEquivariant L → ∀ g ∈ specialUnitaryGroup (Fin 3) ℂ, ∀ T B,
      extend L (g * T * gᴴ) (g * B * gᴴ) = g * extend L T B * gᴴ := by
    intro L hL g hg T B
    rw [happ, happ, tracelessPart_conj hg, tracelessPart_conj hg, hL]
    rfl
  have hD : ∀ L, IsAdjointEquivariant L → ∀ a b : Fin 3, a ≠ b →
      IsDerivation (extend L) (single a b 1) :=
    fun L hL a b hab => isDerivation_single (hequiv L hL) hab
  obtain ⟨α, β, h⟩ := exists_apply_single_eq (hD L hL)
    fun T B => mem_tracelessMatrices.1 (L _ _).2
  refine ⟨α, β, LinearMap.ext₂ fun T B => ?_⟩
  have hK : IsAdjointEquivariant (α • octetF + β • octetD) := by
    intro g hg T B
    refine Subtype.ext ?_
    have hF := congrArg Subtype.val (isAdjointEquivariant_octetF g hg T B)
    have hG := congrArg Subtype.val (isAdjointEquivariant_octetD g hg T B)
    change α • (octetF (adjointSU g hg T) (adjointSU g hg B) : M₃)
        + β • (octetD (adjointSU g hg T) (adjointSU g hg B) : M₃)
      = g * (α • (octetF T B : M₃) + β • (octetD T B : M₃)) * gᴴ
    rw [hF, hG, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul]
    rfl
  have key := eq_zero_of_apply_single (Ψ := extend L - extend (α • octetF + β • octetD))
    (fun a b hab T B => by
      have h1 := hD L hL a b hab T B
      have h2 := hD _ hK a b hab T B
      simp only [LinearMap.sub_apply, Matrix.mul_sub, Matrix.sub_mul]
      linear_combination (norm := abel) h1 - h2)
    (fun B hB => by
      have hE : trace (single 0 2 (1 : ℂ) : M₃) = 0 := trace_single_eq_of_ne _ _ _ (by decide)
      have e1 := tracelessPart_coe ⟨_, mem_tracelessMatrices.2 hE⟩
      have e2 := tracelessPart_coe ⟨_, mem_tracelessMatrices.2 hB⟩
      rw [LinearMap.sub_apply, LinearMap.sub_apply, happ (α • octetF + β • octetD), e1, e2,
        sub_eq_zero, h B hB, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_add,
        SetLike.val_smul, SetLike.val_smul, coe_octetF, coe_octetD])
    (mem_tracelessMatrices.1 T.2) (mem_tracelessMatrices.1 B.2)
  rw [LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_zero, happ, happ, tracelessPart_coe,
    tracelessPart_coe] at key
  exact Subtype.ext key

end PhysicsMath.Mathematics

module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import PhysicsMath.Mathematics.PartialDeriv
public import PhysicsMath.Mathematics.PauliMatrices
public import PhysicsMath.Mathematics.Radius

/-!
# Spinor harmonics: homogeneous solutions of `σ·∇ Φ = 0`

Pairs `Φ` of homogeneous polynomials of degree `l` in three variables with `σ·∇ Φ = 0`, where `σ`
are the Pauli matrices. Their components are harmonic, `σ·∇ ((σ·x) Φ) = (2l + 3) Φ`, and
`σ·L Φ = l Φ` with `L = -i x × ∇`: they carry the total angular momentum `j = l + 1/2` of a spin
`1/2`, with no need for spherical coordinates. Their space has at least the dimension
`2 (l + 1) = 2j + 1` (in fact exactly that, which is not proved here). Pure mathematics; no
physical assumption is used.

## Main definitions
- `sigmaGradPoly`, `sigmaMulPoly`, `sigmaAngularPoly`: `σ·∇`, `σ·x`, `σ·L` on pairs of polynomials
- `IsSpinorHarmonic l p`, `spinorHarmonics l`
- `spinorEval p y`: the value at a point; `sigmaDot y`: the matrix `σ·y`

## Main results
- `IsSpinorHarmonic.laplacian_eq_zero`: the components are harmonic
- `IsSpinorHarmonic.sigmaGradPoly_sigmaMulPoly`: `σ·∇ ((σ·x) Φ) = (2l + 3) Φ`
- `IsSpinorHarmonic.sigmaAngularPoly_eq`: `σ·L Φ = l Φ`
- `two_mul_add_one_le_finrank_spinorHarmonics`
- `partialDeriv_spinorEval`, `spinorEval_smul_point`, `eq_zero_of_spinorEval_sphere`

## References
- E. M. Stein, G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Ch. IV
-/

@[expose] public section

open MvPolynomial Module Matrix Complex

namespace PhysicsMath.Mathematics

/-- Pairs of polynomials in three variables. -/
abbrev SpinorPoly := Fin 2 → MvPolynomial (Fin 3) ℂ

/-- `σ·∇` on pairs of polynomials. -/
noncomputable def sigmaGradPoly : SpinorPoly →ₗ[ℂ] SpinorPoly where
  toFun p := ![pderiv 0 (p 1) - C I * pderiv 1 (p 1) + pderiv 2 (p 0),
    pderiv 0 (p 0) + C I * pderiv 1 (p 0) - pderiv 2 (p 1)]
  map_add' p q := by
    funext a
    fin_cases a <;> simp <;> ring
  map_smul' c p := by
    funext a
    fin_cases a <;> simp [smul_eq_C_mul] <;> ring

/-- Multiplication by `σ·x`. -/
noncomputable def sigmaMulPoly : SpinorPoly →ₗ[ℂ] SpinorPoly where
  toFun p := ![X 0 * p 1 - C I * (X 1 * p 1) + X 2 * p 0,
    X 0 * p 0 + C I * (X 1 * p 0) - X 2 * p 1]
  map_add' p q := by
    funext a
    fin_cases a <;> simp <;> ring
  map_smul' c p := by
    funext a
    fin_cases a <;> simp [smul_eq_C_mul] <;> ring

/-- The component `L_i = -i (x_j ∂_k - x_k ∂_j)` of the angular momentum, `(i, j, k)` cyclic. -/
noncomputable def angularPoly (i : Fin 3) (q : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  -C I * (X (i + 1) * pderiv (i + 2) q - X (i + 2) * pderiv (i + 1) q)

/-- `σ·L` on pairs of polynomials. -/
noncomputable def sigmaAngularPoly (p : SpinorPoly) : SpinorPoly :=
  ![angularPoly 0 (p 1) - C I * angularPoly 1 (p 1) + angularPoly 2 (p 0),
    angularPoly 0 (p 0) + C I * angularPoly 1 (p 0) - angularPoly 2 (p 1)]

private theorem C_I_mul_C_I : (C I * C I : MvPolynomial (Fin 3) ℂ) = -1 := by
  rw [← map_mul, I_mul_I, map_neg, map_one]

/-- `(σ·∇)² = Δ`. -/
theorem sigmaGradPoly_sigmaGradPoly (p : SpinorPoly) (a : Fin 2) :
    sigmaGradPoly (sigmaGradPoly p) a = ∑ i, pderiv i (pderiv i (p a)) := by
  fin_cases a <;>
  · simp only [sigmaGradPoly, LinearMap.coe_mk, AddHom.coe_mk, Fin.zero_eta, Fin.mk_one,
      cons_val_zero, cons_val_one, map_add, map_sub, pderiv_C_mul,
      Fin.sum_univ_three]
    simp only [pderiv_comm (1 : Fin 3) 0, pderiv_comm (2 : Fin 3) 0,
      pderiv_comm (2 : Fin 3) 1]
    linear_combination (norm := ring_nf) (-(pderiv 1 (pderiv 1 (p _)))) * C_I_mul_C_I

/-- `σ·∇ (σ·x) = 3 + 2 x·∇ - (σ·x) σ·∇`. -/
theorem sigmaGradPoly_sigmaMulPoly (p : SpinorPoly) (a : Fin 2) :
    sigmaGradPoly (sigmaMulPoly p) a
      = 3 * p a + 2 * (∑ i, X i * pderiv i (p a)) - sigmaMulPoly (sigmaGradPoly p) a := by
  fin_cases a <;>
  · simp only [sigmaGradPoly, sigmaMulPoly, LinearMap.coe_mk, AddHom.coe_mk, Fin.zero_eta,
      Fin.mk_one, cons_val_zero, cons_val_one, map_add, map_sub,
      pderiv_mul, pderiv_C, Fin.sum_univ_three, pderiv_X_self,
      pderiv_X_of_ne (show (0 : Fin 3) ≠ 1 by decide),
      pderiv_X_of_ne (show (0 : Fin 3) ≠ 2 by decide),
      pderiv_X_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      pderiv_X_of_ne (show (1 : Fin 3) ≠ 2 by decide),
      pderiv_X_of_ne (show (2 : Fin 3) ≠ 0 by decide),
      pderiv_X_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
    ring_nf
    simp only [pow_two, C_I_mul_C_I]
    ring

/-- `(σ·x) σ·∇ = x·∇ - σ·L`. -/
theorem sigmaMulPoly_sigmaGradPoly (p : SpinorPoly) (a : Fin 2) :
    sigmaMulPoly (sigmaGradPoly p) a
      = (∑ i, X i * pderiv i (p a)) - sigmaAngularPoly p a := by
  have h1 : (1 : Fin 3) + 1 = 2 := rfl
  have h2 : (1 : Fin 3) + 2 = 0 := rfl
  have h3 : (2 : Fin 3) + 1 = 0 := rfl
  have h4 : (2 : Fin 3) + 2 = 1 := rfl
  fin_cases a <;>
  · simp only [sigmaGradPoly, sigmaMulPoly, sigmaAngularPoly, angularPoly, LinearMap.coe_mk,
      AddHom.coe_mk, Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one, zero_add,
      h1, h2, h3, h4, Fin.sum_univ_three]
    ring_nf
    simp only [pow_two, C_I_mul_C_I]
    ring

/-- A **spinor harmonic** of degree `l`: a pair of homogeneous polynomials of degree `l` with
`σ·∇ Φ = 0`. -/
structure IsSpinorHarmonic (l : ℕ) (p : SpinorPoly) : Prop where
  /-- Both components are homogeneous of degree `l`. -/
  isHomogeneous : ∀ a, (p a).IsHomogeneous l
  /-- `σ·∇ Φ = 0`. -/
  sigmaGrad_eq_zero : sigmaGradPoly p = 0

namespace IsSpinorHarmonic

variable {l : ℕ} {p : SpinorPoly}

/-- The components of a spinor harmonic are harmonic. -/
theorem laplacian_eq_zero (h : IsSpinorHarmonic l p) (a : Fin 2) :
    ∑ i, pderiv i (pderiv i (p a)) = 0 := by
  rw [← sigmaGradPoly_sigmaGradPoly, h.sigmaGrad_eq_zero, map_zero, Pi.zero_apply]

private theorem euler (h : IsSpinorHarmonic l p) (a : Fin 2) :
    ∑ i, X i * pderiv i (p a) = (l : MvPolynomial (Fin 3) ℂ) * p a := by
  rw [(h.isHomogeneous a).sum_X_mul_pderiv, nsmul_eq_mul]

/-- **`σ·∇ ((σ·x) Φ) = (2l + 3) Φ`**. -/
theorem sigmaGradPoly_sigmaMulPoly (h : IsSpinorHarmonic l p) :
    sigmaGradPoly (sigmaMulPoly p) = (2 * l + 3 : ℂ) • p := by
  funext a
  rw [Mathematics.sigmaGradPoly_sigmaMulPoly, h.sigmaGrad_eq_zero, map_zero, Pi.zero_apply,
    sub_zero, h.euler, Pi.smul_apply, smul_eq_C_mul, map_add, map_mul, map_natCast, map_ofNat,
    map_ofNat]
  ring

/-- **`σ·L Φ = l Φ`**: the total angular momentum is `j = l + 1/2`. -/
theorem sigmaAngularPoly_eq (h : IsSpinorHarmonic l p) :
    sigmaAngularPoly p = (l : ℂ) • p := by
  funext a
  have h1 := sigmaMulPoly_sigmaGradPoly p a
  rw [h.sigmaGrad_eq_zero, map_zero, Pi.zero_apply, h.euler, eq_comm, sub_eq_zero] at h1
  rw [← h1, Pi.smul_apply, smul_eq_C_mul, map_natCast]

/-- `(σ·x) Φ` is homogeneous of degree `l + 1`. -/
theorem isHomogeneous_sigmaMulPoly (h : IsSpinorHarmonic l p) (a : Fin 2) :
    (sigmaMulPoly p a).IsHomogeneous (l + 1) := by
  have hX : ∀ (i : Fin 3) (b : Fin 2), (X i * p b).IsHomogeneous (l + 1) := fun i b => by
    rw [add_comm]
    exact (isHomogeneous_X ℂ i).mul (h.isHomogeneous b)
  fin_cases a
  · exact ((hX 0 1).sub ((hX 1 1).C_mul I)).add (hX 2 0)
  · exact ((hX 0 0).add ((hX 1 0).C_mul I)).sub (hX 2 1)

end IsSpinorHarmonic

/-! ### The dimension -/

/-- The space of spinor harmonics of degree `l`. -/
noncomputable def spinorHarmonics (l : ℕ) : Submodule ℂ SpinorPoly :=
  Submodule.pi Set.univ (fun _ => homogeneousSubmodule (Fin 3) ℂ l) ⊓
    LinearMap.ker sigmaGradPoly

theorem mem_spinorHarmonics {l : ℕ} {p : SpinorPoly} :
    p ∈ spinorHarmonics l ↔ IsSpinorHarmonic l p := by
  simp only [spinorHarmonics, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ, true_implies,
    mem_homogeneousSubmodule, LinearMap.mem_ker]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

private theorem finrank_homogeneousSubmodule_three (l : ℕ) :
    finrank ℂ (homogeneousSubmodule (Fin 3) ℂ l) = (l + 2).choose 2 := by
  have hs : {d : Fin 3 →₀ ℕ | d.degree = l}
      = ((Finset.univ : Finset (Fin 3)).finsuppAntidiag l : Set (Fin 3 →₀ ℕ)) := by
    ext d
    simp [Finsupp.degree_eq_sum]
  have h : homogeneousSubmodule (Fin 3) ℂ l
      = restrictSupport ℂ ((Finset.univ : Finset (Fin 3)).finsuppAntidiag l
        : Set (Fin 3 →₀ ℕ)) := by
    rw [homogeneousSubmodule_eq_finsupp_supported, hs]
    rfl
  rw [h, finrank_eq_nat_card_basis (basisRestrictSupport ℂ _), Nat.card_coe_set_eq,
    Set.ncard_coe_finset, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ,
    Fintype.card_fin, show 3 + l - 1 = l + 2 by omega,
    ← Nat.choose_symm (Nat.le_add_left 2 l), Nat.add_sub_cancel]

private instance (l : ℕ) : Module.Finite ℂ (homogeneousSubmodule (Fin 3) ℂ l) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 3) ℂ l)

/-- Pairs of homogeneous polynomials of degree `l`. -/
private noncomputable def pairEquiv (l : ℕ) :
    (Fin 2 → homogeneousSubmodule (Fin 3) ℂ l) ≃ₗ[ℂ]
      Submodule.pi Set.univ (fun _ : Fin 2 => homogeneousSubmodule (Fin 3) ℂ l) where
  toFun p := ⟨fun a => (p a).1, fun a _ => (p a).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := fun a => ⟨p.1 a, p.2 a trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem finrank_pairs (l : ℕ) :
    finrank ℂ (Fin 2 → homogeneousSubmodule (Fin 3) ℂ l) = 2 * (l + 2).choose 2 := by
  rw [finrank_pi_fintype]
  simp [finrank_homogeneousSubmodule_three]

private theorem isHomogeneous_sigmaGradPoly {l : ℕ} {p : SpinorPoly}
    (hp : ∀ a, (p a).IsHomogeneous l) (a : Fin 2) :
    (sigmaGradPoly p a).IsHomogeneous (l - 1) := by
  have h : ∀ (i : Fin 3) (b : Fin 2), (pderiv i (p b)).IsHomogeneous (l - 1) := fun i b =>
    (hp b).pderiv
  fin_cases a
  · exact ((h 0 1).sub ((h 1 1).C_mul I)).add (h 2 0)
  · exact ((h 0 0).add ((h 1 0).C_mul I)).sub (h 2 1)

instance (l : ℕ) : Module.Finite ℂ (spinorHarmonics l) := by
  have : Module.Finite ℂ
      (Submodule.pi Set.univ (fun _ : Fin 2 => homogeneousSubmodule (Fin 3) ℂ l)) :=
    Module.Finite.equiv (pairEquiv l)
  exact Submodule.finiteDimensional_of_le
    (S₂ := Submodule.pi Set.univ (fun _ : Fin 2 => homogeneousSubmodule (Fin 3) ℂ l))
    inf_le_left

/-- **There are at least `2 (l + 1) = 2j + 1` independent spinor harmonics of degree `l`**:
`σ·∇` maps the pairs of homogeneous polynomials of degree `l`, of dimension `(l + 2)(l + 1)`, to
those of degree `l - 1`, of dimension `(l + 1) l`. -/
theorem two_mul_add_one_le_finrank_spinorHarmonics (l : ℕ) :
    2 * (l + 1) ≤ finrank ℂ (spinorHarmonics l) := by
  set f : (Fin 2 → homogeneousSubmodule (Fin 3) ℂ l)
      →ₗ[ℂ] (Fin 2 → homogeneousSubmodule (Fin 3) ℂ (l - 1)) :=
    LinearMap.pi fun a => LinearMap.codRestrict _
      (LinearMap.proj a ∘ₗ sigmaGradPoly ∘ₗ
        (LinearMap.pi fun b => (homogeneousSubmodule (Fin 3) ℂ l).subtype ∘ₗ LinearMap.proj b))
      fun p => (mem_homogeneousSubmodule _ _).2
        (isHomogeneous_sigmaGradPoly (fun b => (p b).2) a) with hf
  have hval : ∀ p a, ((f p a : homogeneousSubmodule (Fin 3) ℂ (l - 1)) :
      MvPolynomial (Fin 3) ℂ) = sigmaGradPoly (fun b => (p b).1) a := fun _ _ => rfl
  have hker : finrank ℂ (LinearMap.ker f) = finrank ℂ (spinorHarmonics l) := by
    have hk : ∀ p, p ∈ LinearMap.ker f ↔ sigmaGradPoly (fun b => (p b).1) = 0 := by
      intro p
      rw [LinearMap.mem_ker]
      constructor
      · intro h
        funext a
        rw [← hval, h]
        rfl
      · intro h
        funext a
        exact Subtype.ext (by rw [hval, h]; rfl)
    refine LinearEquiv.finrank_eq
      { toFun := fun p => ⟨fun a => (p.1 a).1,
          mem_spinorHarmonics.2 ⟨fun a => (p.1 a).2, (hk _).1 p.2⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun p => ⟨fun a => ⟨p.1 a, (mem_spinorHarmonics.1 p.2).isHomogeneous a⟩,
          (hk _).2 (mem_spinorHarmonics.1 p.2).sigmaGrad_eq_zero⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hrn := f.finrank_range_add_finrank_ker
  rw [hker, finrank_pairs] at hrn
  have hr : finrank ℂ (LinearMap.range f) ≤ 2 * (l + 1).choose 2 := by
    rcases Nat.eq_zero_or_pos l with hl | hl
    · have h0 : f = 0 := by
        refine LinearMap.ext fun p => funext fun a => Subtype.ext ?_
        have h1 : ∀ (i : Fin 3) (b : Fin 2), pderiv i (p b).1 = 0 := fun i b => by
          have h2 : (p b).1.IsHomogeneous 0 := hl ▸ (p b).2
          rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h2
          rw [h2, pderiv_C]
        rw [hval]
        change sigmaGradPoly _ a = 0
        fin_cases a <;> simp [sigmaGradPoly, h1]
      rw [h0, LinearMap.range_zero, finrank_bot]
      exact Nat.zero_le _
    · refine (Submodule.finrank_le _).trans_eq ?_
      rw [finrank_pairs]
      congr 2
      omega
  have hc : (l + 2).choose 2 = (l + 1).choose 2 + (l + 1) := by
    rw [Nat.choose_succ_succ' (l + 1) 1, Nat.choose_one_right, add_comm]
  omega

/-! ### Values at points -/

variable {l : ℕ} {p : SpinorPoly}

/-- The values of a pair of polynomials at the point `y`. -/
noncomputable def spinorEval (p : SpinorPoly) (y : Fin 3 → ℝ) : Fin 2 → ℂ :=
  fun a => eval (fun j => (y j : ℂ)) (p a)

/-- The matrix `σ·y`. -/
noncomputable def sigmaDot (y : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ i, (y i : ℂ) • pauliSigma i

theorem sigmaDot_mulVec (y : Fin 3 → ℝ) (v : Fin 2 → ℂ) :
    sigmaDot y *ᵥ v = ![(y 0 : ℂ) * v 1 - I * ((y 1 : ℂ) * v 1) + (y 2 : ℂ) * v 0,
      (y 0 : ℂ) * v 0 + I * ((y 1 : ℂ) * v 0) - (y 2 : ℂ) * v 1] := by
  funext a
  fin_cases a <;>
    simp [sigmaDot, pauliSigma, Matrix.mulVec, dotProduct, Matrix.sum_apply,
      Fin.sum_univ_three, Fin.sum_univ_two] <;> ring

theorem spinorEval_sigmaMulPoly (p : SpinorPoly) (y : Fin 3 → ℝ) :
    spinorEval (sigmaMulPoly p) y = sigmaDot y *ᵥ spinorEval p y := by
  rw [sigmaDot_mulVec]
  funext a
  fin_cases a <;> simp [spinorEval, sigmaMulPoly]

/-- `(σ·y)² = |y|²`. -/
theorem sigmaDot_mulVec_sigmaDot (y : Fin 3 → ℝ) (v : Fin 2 → ℂ) :
    sigmaDot y *ᵥ (sigmaDot y *ᵥ v) = (radiusSq y : ℂ) • v := by
  rw [sigmaDot_mulVec, sigmaDot_mulVec, radiusSq, Fin.sum_univ_three]
  funext a
  fin_cases a <;> simp <;> ring_nf <;> simp only [I_sq] <;> ring

/-- `|(σ·y) v|² = |y|² |v|²`. -/
theorem sum_normSq_sigmaDot_mulVec (y : Fin 3 → ℝ) (v : Fin 2 → ℂ) :
    ∑ a, normSq ((sigmaDot y *ᵥ v) a) = radiusSq y * ∑ a, normSq (v a) := by
  rw [sigmaDot_mulVec, radiusSq, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one, normSq_apply, add_re, add_im,
    sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, zero_mul, one_mul,
    sub_zero, add_zero, zero_sub, zero_add]
  ring

private theorem hasFDerivAt_eval (q : MvPolynomial (Fin 3) ℂ) (y : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ => eval (fun j => (y j : ℂ)) q)
      (∑ i, eval (fun j => (y j : ℂ)) (pderiv i q) • Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)) y := by
  have hcoord : ∀ j : Fin 3, HasFDerivAt (fun y : Fin 3 → ℝ => (y j : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j))
      y := fun j =>
    (Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)).hasFDerivAt
  induction q using MvPolynomial.induction_on with
  | C a =>
    have hf : (fun y : Fin 3 → ℝ => eval (fun j => (y j : ℂ)) (C a)) = fun _ => a :=
      funext fun _ => eval_C _
    rw [hf]
    refine (hasFDerivAt_const a y).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
  | add p q hp hq =>
    simp only [map_add]
    refine (hp.fun_add hq).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, eval_X]
    refine (hp.fun_mul (hcoord j)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have h1 : ∀ i, eval (fun j => (y j : ℂ)) (pderiv i (p * X j))
        = (y j : ℂ) * eval (fun j => (y j : ℂ)) (pderiv i p)
          + if i = j then eval (fun j => (y j : ℂ)) p else 0 := by
      intro i
      rw [pderiv_mul, map_add, map_mul, map_mul, eval_X, pderiv_X, Pi.single_apply, mul_comm]
      congr 1
      rcases eq_or_ne i j with rfl | h
      · rw [ite_eq_left rfl, ite_eq_left rfl, map_one, mul_one]
      · rw [ite_eq_right h.symm, ite_eq_right h, map_zero, mul_zero]
    simp only [h1, _root_.add_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      mul_assoc, ← Finset.mul_sum]
    exact add_comm _ _

theorem differentiable_spinorEval (p : SpinorPoly) : Differentiable ℝ (spinorEval p) :=
  differentiable_pi.2 fun a y => (hasFDerivAt_eval (p a) y).differentiableAt

/-- The partial derivatives of the values are the values of the partial derivatives. -/
theorem partialDeriv_spinorEval (p : SpinorPoly) (i : Fin 3) (y : Fin 3 → ℝ) :
    partialDeriv i (spinorEval p) y = spinorEval (fun a => pderiv i (p a)) y := by
  have h : HasFDerivAt (spinorEval p) (ContinuousLinearMap.pi fun a =>
      ∑ i, eval (fun j => (y j : ℂ)) (pderiv i (p a)) • Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)) y :=
    hasFDerivAt_pi.2 fun a => hasFDerivAt_eval (p a) y
  rw [partialDeriv, h.fderiv]
  funext a
  simp [spinorEval, Pi.single_apply, apply_ite]

/-- `σ·∇` on the values. -/
theorem sum_pauliSigma_mulVec_partialDeriv_spinorEval (p : SpinorPoly) (y : Fin 3 → ℝ) :
    ∑ i, pauliSigma i *ᵥ partialDeriv i (spinorEval p) y = spinorEval (sigmaGradPoly p) y := by
  funext a
  fin_cases a <;>
    simp [partialDeriv_spinorEval, spinorEval, sigmaGradPoly, pauliSigma, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Fin.sum_univ_two] <;> ring

private theorem eval_smul_of_isHomogeneous {q : MvPolynomial (Fin 3) ℂ} {l : ℕ}
    (hq : q.IsHomogeneous l) (t : ℂ) (v : Fin 3 → ℂ) :
    eval (fun j => t * v j) q = t ^ l * eval v q := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ j, d j = l := by
    have h := hq (mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
    simpa using h
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- Spinor values of homogeneous polynomials of degree `l` are homogeneous of degree `l`. -/
theorem spinorEval_smul_point (hp : ∀ a, (p a).IsHomogeneous l) (t : ℝ) (y : Fin 3 → ℝ) :
    spinorEval p (t • y) = (t : ℂ) ^ l • spinorEval p y := by
  funext a
  rw [spinorEval, Pi.smul_apply, smul_eq_mul, spinorEval, ← eval_smul_of_isHomogeneous (hp a)]
  simp only [Pi.smul_apply, smul_eq_mul, ofReal_mul]

/-- A pair of homogeneous polynomials that vanishes on a sphere around the origin is zero. -/
theorem eq_zero_of_spinorEval_sphere (hp : ∀ a, (p a).IsHomogeneous l) {r : ℝ} (hr : 0 < r)
    (h : ∀ y : Fin 3 → ℝ, radius y = r → spinorEval p y = 0) : p = 0 := by
  have hne : ∀ y : Fin 3 → ℝ, y ≠ 0 → spinorEval p y = 0 := by
    intro y hy
    have hy' := radius_pos hy
    have h1 := h ((r / radius y) • y) (by
      rw [radius_smul, abs_of_pos (div_pos hr hy'), div_mul_cancel₀ _ hy'.ne'])
    rw [spinorEval_smul_point hp, smul_eq_zero] at h1
    exact h1.resolve_left (pow_ne_zero _ (ofReal_ne_zero.2 (div_pos hr hy').ne'))
  funext a
  refine MvPolynomial.funext_set (fun _ => Set.range fun t : ℕ => ((t + 1 : ℕ) : ℂ))
    (fun _ => Set.infinite_range_of_injective fun m n hmn => by simpa using hmn) fun x hx => ?_
  choose t ht using fun j => hx j (Set.mem_univ j)
  have hy : (fun j => ((t j + 1 : ℕ) : ℝ)) ≠ 0 := fun h0 => by
    have h1 := congrFun h0 0
    rw [Pi.zero_apply, Nat.cast_eq_zero] at h1
    omega
  have h1 := congrFun (hne _ hy) a
  have h2 : (fun j => (((t j + 1 : ℕ) : ℝ) : ℂ)) = x := funext fun j => by
    rw [ofReal_natCast]
    exact ht j
  rw [spinorEval, h2] at h1
  rw [Pi.zero_apply, map_zero]
  exact h1

end PhysicsMath.Mathematics

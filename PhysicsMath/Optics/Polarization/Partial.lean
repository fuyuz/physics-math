module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PhysicsMath.Optics.Polarization.Stokes

/-!
# Partially polarized light

A beam whose Jones vector fluctuates is described by the coherency matrix `J`, the mean of
`ψ ψ†`: a Hermitian matrix with `J ≥ 0`. It is in exactly one way the sum of unpolarized light
`a·1` and a completely polarized part of rank at most one. The degree of polarization is
`|S|/S₀ = √(1 - 4 det J/(tr J)²)`.

## Physical assumptions
Those of `Polarization/Stokes.lean`. That a fluctuating beam is **described by its coherency
matrix**, a positive semidefinite Hermitian matrix, is an input: the statistics of the
fluctuations is not modelled. An ideal polarizer for the state `χ` transmits the intensity
`χ† J χ`.

Not covered: the statistics of the fluctuating field and the relation to its time averages.

## Main results
- `posSemidef_iff`: `J ≥ 0` exactly if `|S| ≤ S₀`
- `existsUnique_decomposition`: unpolarized plus completely polarized light
- `degreeOfPolarization_eq_sqrt`
- `transmitted_half_iff`: every polarizer transmits one half of unpolarized light, and only of it
- `transmitted_linear_of_circular`: linear polarizers alone do not show this

## References
- M. Born, E. Wolf, *Principles of Optics*, 7th ed., Cambridge University Press (1999)
-/

@[expose] public section

open Complex
open scoped Matrix ComplexConjugate ComplexOrder

namespace PhysicsMath.Optics.Polarization

/-- The **coherency matrix** `ψ ψ†` of completely polarized light. -/
noncomputable def coherency (ψ : Jones) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec ψ (star ψ)

/-- The Hermitian matrix with Stokes' parameters `s₀` and `S`. -/
noncomputable def stokesMatrix (s₀ : ℝ) (S : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((s₀ + S 0) / 2 : ℝ) : ℂ), ((S 1 : ℂ) - I * S 2) / 2;
    ((S 1 : ℂ) + I * S 2) / 2, (((s₀ - S 0) / 2 : ℝ) : ℂ)]

/-- The intensity `S₀ = tr J`. -/
noncomputable def matrixIntensity (J : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (J 0 0 + J 1 1).re

/-- Stokes' parameters `(S₁, S₂, S₃)` of a coherency matrix. -/
noncomputable def matrixStokes (J : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  ![(J 0 0 - J 1 1).re, 2 * (J 1 0).re, 2 * (J 1 0).im]

theorem matrixIntensity_stokesMatrix (s₀ : ℝ) (S : Fin 3 → ℝ) :
    matrixIntensity (stokesMatrix s₀ S) = s₀ := by
  simp [matrixIntensity, stokesMatrix]
  ring

theorem matrixStokes_stokesMatrix (s₀ : ℝ) (S : Fin 3 → ℝ) :
    matrixStokes (stokesMatrix s₀ S) = S := by
  funext i
  fin_cases i <;> simp [matrixStokes, stokesMatrix] <;> ring

theorem isHermitian_stokesMatrix (s₀ : ℝ) (S : Fin 3 → ℝ) : (stokesMatrix s₀ S).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [stokesMatrix, sub_eq_add_neg]

/-- A Hermitian matrix is determined by its Stokes parameters. -/
theorem eq_stokesMatrix {J : Matrix (Fin 2) (Fin 2) ℂ} (hJ : J.IsHermitian) :
    J = stokesMatrix (matrixIntensity J) (matrixStokes J) := by
  have h00 : conj (J 0 0) = J 0 0 := hJ.apply 0 0
  have h11 : conj (J 1 1) = J 1 1 := hJ.apply 1 1
  have h01 : J 0 1 = conj (J 1 0) := (hJ.apply 0 1).symm
  have r0 := conj_eq_iff_re.1 h00
  have r1 := conj_eq_iff_re.1 h11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [stokesMatrix, matrixIntensity, matrixStokes, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_fin_one]
  · rw [show ((J 0 0 + J 1 1).re + (J 0 0 - J 1 1).re) / 2 = (J 0 0).re by
      rw [add_re, sub_re]
      ring, r0]
  · rw [h01]
    refine Complex.ext ?_ ?_ <;> simp
    ring
  · refine Complex.ext ?_ ?_ <;> simp
  · rw [show ((J 0 0 + J 1 1).re - (J 0 0 - J 1 1).re) / 2 = (J 1 1).re by
      rw [add_re, sub_re]
      ring, r1]

/-- The coherency matrix of a Jones vector has its Stokes parameters. -/
theorem coherency_eq_stokesMatrix (ψ : Jones) :
    coherency ψ = stokesMatrix (intensity ψ) (stokes ψ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    refine Complex.ext ?_ ?_ <;>
    simp [coherency, stokesMatrix, Matrix.vecMulVec_apply, intensity, stokes, normSq_apply] <;>
    ring

/-- The intensity `χ† J χ` behind a polarizer for the state `χ`. -/
theorem quadraticForm_stokesMatrix (s₀ : ℝ) (S : Fin 3 → ℝ) (χ : Jones) :
    star χ ⬝ᵥ (stokesMatrix s₀ S *ᵥ χ)
      = (((s₀ * intensity χ + S ⬝ᵥ stokes χ) / 2 : ℝ) : ℂ) := by
  refine Complex.ext ?_ ?_ <;>
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_three, stokesMatrix,
      intensity, stokes, normSq_apply] <;>
    ring

/-- **`J ≥ 0` exactly if `|S| ≤ S₀`.** -/
theorem posSemidef_iff (s₀ : ℝ) (S : Fin 3 → ℝ) :
    (stokesMatrix s₀ S).PosSemidef ↔ √(S ⬝ᵥ S) ≤ s₀ := by
  have hS : 0 ≤ S ⬝ᵥ S := Finset.sum_nonneg fun i _ => mul_self_nonneg (S i)
  have hq : (stokesMatrix s₀ S).PosSemidef
      ↔ ∀ χ : Jones, 0 ≤ (s₀ * intensity χ + S ⬝ᵥ stokes χ) / 2 := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    simp only [quadraticForm_stokesMatrix, zero_le_real]
    exact ⟨fun h => h.2, fun h => ⟨isHermitian_stokesMatrix s₀ S, h⟩⟩
  rw [hq]
  constructor
  · intro h
    by_cases h0 : S = 0
    · have := h ![1, 0]
      simp [h0, intensity] at this ⊢
      linarith
    obtain ⟨χ, hχ, hI⟩ := exists_stokes_eq (-S)
    rw [neg_dotProduct_neg] at hI
    have hpos : 0 < √(S ⬝ᵥ S) :=
      Real.sqrt_pos.2 (lt_of_le_of_ne hS fun e => h0 (dotProduct_self_eq_zero.1 e.symm))
    have := h χ
    rw [hχ, hI, dotProduct_neg] at this
    have h2 := Real.sq_sqrt hS
    nlinarith
  · intro h χ
    have hc : (S ⬝ᵥ stokes χ) ^ 2 ≤ (S ⬝ᵥ S) * intensity χ ^ 2 := by
      rw [← stokes_dotProduct_self]
      simpa only [dotProduct, sq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ S (stokes χ)
    rw [← Real.sq_sqrt hS, ← mul_pow] at hc
    have := abs_le_of_sq_le_sq hc (mul_nonneg (Real.sqrt_nonneg _) (intensity_nonneg χ))
    have h2 := mul_le_mul_of_nonneg_right h (intensity_nonneg χ)
    linarith [(abs_le.1 this).1]

theorem det_stokesMatrix (s₀ : ℝ) (S : Fin 3 → ℝ) :
    (stokesMatrix s₀ S).det = (((s₀ ^ 2 - S ⬝ᵥ S) / 4 : ℝ) : ℂ) := by
  simp only [Matrix.det_fin_two, stokesMatrix, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  linear_combination ((S 2 : ℂ) ^ 2 / 4) * I_sq

private theorem smul_one_add_stokesMatrix (a s₀ : ℝ) (S : Fin 3 → ℝ) :
    (a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + stokesMatrix s₀ S = stokesMatrix (2 * a + s₀) S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stokesMatrix] <;> ring

/-- **Partially polarized light** is in exactly one way the sum of unpolarized light `a·1` with
`a ≥ 0` and completely polarized light `P ≥ 0` with `det P = 0`. -/
theorem existsUnique_decomposition {J : Matrix (Fin 2) (Fin 2) ℂ} (hJ : J.PosSemidef) :
    ∃! p : ℝ × Matrix (Fin 2) (Fin 2) ℂ,
      0 ≤ p.1 ∧ p.2.PosSemidef ∧ p.2.det = 0 ∧ J = (p.1 : ℂ) • 1 + p.2 := by
  have hJ' := eq_stokesMatrix hJ.1
  set s := matrixIntensity J
  set S := matrixStokes J
  have hS : 0 ≤ S ⬝ᵥ S := Finset.sum_nonneg fun i _ => mul_self_nonneg (S i)
  have hle : √(S ⬝ᵥ S) ≤ s := (posSemidef_iff s S).1 (hJ' ▸ hJ)
  refine ⟨((s - √(S ⬝ᵥ S)) / 2, stokesMatrix (√(S ⬝ᵥ S)) S),
    ⟨by linarith, (posSemidef_iff _ _).2 le_rfl, ?_, ?_⟩, ?_⟩
  · rw [det_stokesMatrix, Real.sq_sqrt hS, sub_self, zero_div, ofReal_zero]
  · rw [smul_one_add_stokesMatrix, hJ']
    congr 1
    ring
  · rintro ⟨a, P⟩ ⟨-, hP, hdet, he⟩
    change P.PosSemidef at hP
    have hP' := eq_stokesMatrix hP.1
    set t := matrixIntensity P
    set T := matrixStokes P
    change J = (a : ℂ) • 1 + P at he
    change P.det = 0 at hdet
    rw [hP', smul_one_add_stokesMatrix] at he
    have e0 : s = 2 * a + t := by
      have := congrArg matrixIntensity he
      rwa [matrixIntensity_stokesMatrix] at this
    have e1 : S = T := by
      have := congrArg matrixStokes he
      rwa [matrixStokes_stokesMatrix] at this
    have ht : √(T ⬝ᵥ T) ≤ t := (posSemidef_iff t T).1 (hP' ▸ hP)
    have ht2 : t ^ 2 = T ⬝ᵥ T := by
      rw [hP', det_stokesMatrix, ofReal_eq_zero] at hdet
      linarith
    have htS : t = √(S ⬝ᵥ S) := by
      rw [e1, ← ht2, Real.sqrt_sq (le_trans (Real.sqrt_nonneg _) ht)]
    rw [Prod.mk.injEq]
    refine ⟨by linarith, ?_⟩
    rw [hP', ← e1, htS]

/-- The **degree of polarization** `|S|/S₀`. -/
noncomputable def degreeOfPolarization (J : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  √(matrixStokes J ⬝ᵥ matrixStokes J) / matrixIntensity J

/-- The degree of polarization is `√(1 - 4 det J/(tr J)²)`. -/
theorem degreeOfPolarization_eq_sqrt {J : Matrix (Fin 2) (Fin 2) ℂ} (hJ : J.IsHermitian)
    (h0 : 0 < matrixIntensity J) :
    degreeOfPolarization J = √(1 - 4 * J.det.re / matrixIntensity J ^ 2) := by
  have hd : J.det.re = (matrixIntensity J ^ 2 - matrixStokes J ⬝ᵥ matrixStokes J) / 4 := by
    conv_lhs => rw [eq_stokesMatrix hJ, det_stokesMatrix, ofReal_re]
  have h : 1 - 4 * J.det.re / matrixIntensity J ^ 2
      = matrixStokes J ⬝ᵥ matrixStokes J / matrixIntensity J ^ 2 := by
    rw [hd]
    field_simp
    ring
  rw [h, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq h0.le, degreeOfPolarization]

/-- **Every polarizer transmits one half** of the light exactly if it is unpolarized, that is if
`J` is a multiple of `1`. -/
theorem transmitted_half_iff {J : Matrix (Fin 2) (Fin 2) ℂ} (hJ : J.IsHermitian) :
    (∀ χ : Jones, intensity χ = 1 → star χ ⬝ᵥ (J *ᵥ χ) = ((matrixIntensity J / 2 : ℝ) : ℂ))
      ↔ J = ((matrixIntensity J / 2 : ℝ) : ℂ) • 1 := by
  have hJ' := eq_stokesMatrix hJ
  set s := matrixIntensity J
  set S := matrixStokes J
  have h0 : ((s / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = stokesMatrix s 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [stokesMatrix]
  rw [h0, hJ']
  constructor
  · intro h
    suffices S = 0 by rw [this]
    by_contra hne
    have hS : 0 ≤ S ⬝ᵥ S := Finset.sum_nonneg fun i _ => mul_self_nonneg (S i)
    have hpos : 0 < √(S ⬝ᵥ S) :=
      Real.sqrt_pos.2 (lt_of_le_of_ne hS fun e => hne (dotProduct_self_eq_zero.1 e.symm))
    obtain ⟨χ, hχ, hI⟩ := exists_stokes_eq ((√(S ⬝ᵥ S))⁻¹ • S)
    have h1 : intensity χ = 1 := by
      rw [hI, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← mul_inv, ← sq,
        Real.sq_sqrt hS, inv_mul_cancel₀ (Real.sqrt_pos.1 hpos).ne', Real.sqrt_one]
    have := h χ h1
    rw [quadraticForm_stokesMatrix, ofReal_inj, h1, hχ, dotProduct_smul, smul_eq_mul] at this
    have h2 : (√(S ⬝ᵥ S))⁻¹ * (S ⬝ᵥ S) = 0 := by linarith
    rw [mul_eq_zero, inv_eq_zero] at h2
    exact h2.elim hpos.ne' (Real.sqrt_pos.1 hpos).ne'
  · intro h χ hχ
    rw [h, quadraticForm_stokesMatrix, hχ, zero_dotProduct, mul_one, add_zero]

/-- Every linear polarizer transmits one half of circularly polarized light: linear polarizers
alone cannot tell it from unpolarized light. -/
theorem transmitted_linear_of_circular {ψ : Jones} (h : IsCircular ψ) (α : ℝ) :
    star (linearJones α) ⬝ᵥ (coherency ψ *ᵥ linearJones α) = ((intensity ψ / 2 : ℝ) : ℂ) := by
  obtain ⟨h0, h1⟩ := (isCircular_iff ψ).1 h
  rw [coherency_eq_stokesMatrix, quadraticForm_stokesMatrix, intensity_linearJones,
    stokes_linearJones]
  simp [dotProduct, Fin.sum_univ_three, h0, h1]

end PhysicsMath.Optics.Polarization

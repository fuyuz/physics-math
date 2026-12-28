module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.QuantumMechanics.Foundations.Postulates

/-!
# Time evolution in terms of eigenvectors of the Hamiltonian

Along an eigenvector of the Hamiltonian the Schrödinger equation only changes a phase: the
component of the state along an eigenvector with energy `E` is multiplied by `e^{-i E t/ħ}`, and a
sum of eigenvectors with these phases is a solution. The Hilbert space may have any dimension.

## Physical assumptions
The Schrödinger equation (`IsSchrodingerEvolution`).

## Main results
- `IsSchrodingerEvolution.inner_eigenvector`: `⟪v, ψ t⟫ = e^{-i E t/ħ} ⟪v, ψ 0⟫`
- `isSchrodingerEvolution_sum_eigenvectors`: `∑_i c_i e^{-i E_i t/ħ} v_i` is a solution

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §2.1
-/

@[expose] public section

open Complex
open scoped ComplexConjugate InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Foundations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ħ : ℝ} {Ham : Observable H}

/-- **The component along an eigenvector only changes its phase**:
`⟪v, ψ t⟫ = e^{-i E t/ħ} ⟪v, ψ 0⟫`. -/
theorem IsSchrodingerEvolution.inner_eigenvector {ψ : ℝ → H}
    (h : IsSchrodingerEvolution ħ Ham ψ) {v : H} {E : ℝ}
    (hE : (Ham : H →L[ℂ] H) v = (E : ℂ) • v) (t : ℝ) :
    ⟪v, ψ t⟫_ℂ = exp (-(I * (E * t / ħ : ℝ))) * ⟪v, ψ 0⟫_ℂ := by
  have hħ : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 h.hbar_pos.ne'
  set f : ℝ → ℂ := fun s => exp (I * (E / ħ : ℝ) * s) * ⟪v, ψ s⟫_ℂ with hf
  have hd : ∀ s, HasDerivAt f 0 s := by
    intro s
    have hc : HasDerivAt (fun r => ⟪v, ψ r⟫_ℂ) ⟪v, deriv ψ s⟫_ℂ s := by
      simpa only [inner_zero_left, add_zero] using
        (hasDerivAt_const s v).inner ℂ (h.differentiable s).hasDerivAt
    have hs : (I * ħ) * ⟪v, deriv ψ s⟫_ℂ = E * ⟪v, ψ s⟫_ℂ := by
      have hsymm : ⟪v, (Ham : H →L[ℂ] H) (ψ s)⟫_ℂ = ⟪(Ham : H →L[ℂ] H) v, ψ s⟫_ℂ :=
        (Ham.2.isSymmetric v (ψ s)).symm
      rw [← inner_smul_right, h.schrodinger s, hsymm, hE, inner_smul_left, conj_ofReal]
    have he : HasDerivAt (fun r : ℝ => exp (I * (E / ħ : ℝ) * r))
        (exp (I * (E / ħ : ℝ) * s) * (I * (E / ħ : ℝ))) s := by
      have hlin := ((hasDerivAt_id s).ofReal_comp).const_mul (I * (E / ħ : ℝ))
      simpa only [id_eq, ofReal_one, mul_one] using hlin.cexp
    refine (he.mul hc).congr_deriv ?_
    have hz : I * (E / ħ : ℝ) * ⟪v, ψ s⟫_ℂ + ⟪v, deriv ψ s⟫_ℂ = 0 := by
      rw [ofReal_div]
      field_simp
      linear_combination (-I) * hs + (ħ : ℂ) * ⟪v, deriv ψ s⟫_ℂ * I_sq
    linear_combination exp (I * (E / ħ : ℝ) * s) * hz
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [hf, ofReal_zero, mul_zero, exp_zero, one_mul] at hconst
  rw [← hconst, ← mul_assoc, ← exp_add]
  have hzero : -(I * (E * t / ħ : ℝ)) + I * (E / ħ : ℝ) * t = 0 := by
    push_cast
    ring
  rw [hzero, exp_zero, one_mul]

/-- **A superposition of eigenvectors with the phases `e^{-i E_i t/ħ}` solves the Schrödinger
equation.** The eigenvectors need not be orthogonal or normalized. -/
theorem isSchrodingerEvolution_sum_eigenvectors {ι : Type*} [Fintype ι] (hħ : 0 < ħ)
    {v : ι → H} {E : ι → ℝ} (hE : ∀ i, (Ham : H →L[ℂ] H) (v i) = (E i : ℂ) • v i)
    (c : ι → ℂ) :
    IsSchrodingerEvolution ħ Ham
      (fun t => ∑ i, (exp (-(I * (E i * t / ħ : ℝ))) * c i) • v i) := by
  have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
  have hd : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => ∑ i, (exp (-(I * (E i * t / ħ : ℝ))) * c i) • v i)
      (∑ i, (exp (-(I * (E i * t / ħ : ℝ))) * -(I * (E i / ħ : ℝ)) * c i) • v i) t := by
    intro t
    refine HasDerivAt.fun_sum fun i _ => (HasDerivAt.mul_const ?_ _).smul_const _
    have hfun : (fun s : ℝ => exp (-(I * (E i * s / ħ : ℝ))))
        = fun s : ℝ => exp (-(I * (E i / ħ : ℝ)) * s) := by
      funext s
      congr 1
      push_cast
      ring
    have he : -(I * (E i * t / ħ : ℝ)) = -(I * (E i / ħ : ℝ)) * t := by
      push_cast
      ring
    rw [hfun, he]
    have hlin := ((hasDerivAt_id t).ofReal_comp).const_mul (-(I * (E i / ħ : ℝ)))
    simpa only [id_eq, ofReal_one, mul_one] using hlin.cexp
  refine ⟨hħ, fun t => (hd t).differentiableAt, fun t => ?_⟩
  rw [(hd t).deriv, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hE, smul_smul, smul_smul]
  congr 1
  have hI : I * ħ * -(I * (E i / ħ : ℝ)) = E i := by
    rw [ofReal_div]
    field_simp
    rw [I_sq, neg_one_mul, neg_neg]
  linear_combination (exp (-(I * (E i * t / ħ : ℝ))) * c i) * hI

end PhysicsMath.QuantumMechanics.Foundations

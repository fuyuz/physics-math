module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import PhysicsMath.QuantumMechanics.Channels.Dilation
public import PhysicsMath.QuantumMechanics.Foundations.Postulates

/-!
# Every unitary operator is a Schrödinger evolution

On a finite-dimensional space, every unitary operator `U` is the time evolution over a given time
`τ > 0` by the Schrödinger equation with a suitable time-independent Hamiltonian. With
`Dilation`, every physical operation on a system is therefore obtained by letting the system and an
environment evolve by the Schrödinger equation and then ignoring the environment.

## Main results
- `exists_selfAdjoint_exp_eq`: `U = exp (i A)` with a self-adjoint `A`
- `exists_hamiltonian`: **`U` is the Schrödinger evolution over the time `τ`**

## Not covered
The Hamiltonian is not unique, and nothing says which interactions are available in nature.

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §2.1
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.Channels

open Foundations NormedSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]

/-- A unitary operator on a finite-dimensional space is the exponential of `i` times a self-adjoint
operator. -/
theorem exists_selfAdjoint_exp_eq (U : unitary (Op H)) :
    ∃ A : Observable H, exp (Complex.I • (A : Op H)) = (U : Op H) := by
  set u : Op H := (U : Op H) with hu
  have hnormal : IsStarNormal u := by
    refine ⟨?_⟩
    exact (Unitary.star_mul_self_of_mem U.2).trans (Unitary.mul_star_self_of_mem U.2).symm
  have hfin : (spectrum ℂ u).Finite := by
    rw [ContinuousLinearMap.spectrum_eq]
    exact Module.End.finite_spectrum _
  have hcont : ∀ f : ℂ → ℂ, ContinuousOn f (spectrum ℂ u) := fun f => hfin.continuousOn f
  set θ : ℂ → ℂ := fun z => (Complex.arg z : ℂ) with hθ
  have hA : IsSelfAdjoint (cfc θ u) := by
    rw [isSelfAdjoint_iff, ← cfc_star]
    refine cfc_congr fun z _ => ?_
    simp [hθ]
  refine ⟨⟨cfc θ u, hA⟩, ?_⟩
  change exp (Complex.I • cfc θ u) = u
  have h1 : Complex.I • cfc θ u = cfc (fun z => Complex.I * θ z) u := by
    exact (cfc_const_mul Complex.I θ u (hcont _)).symm
  have hcont' : ContinuousOn (fun z => Complex.I * θ z) (spectrum ℂ u) := hfin.continuousOn _
  have hnormal' : IsStarNormal (cfc (fun z => Complex.I * θ z) u) := cfc_predicate _ _
  rw [h1, ← CFC.complex_exp_eq_normedSpace_exp,
    ← cfc_comp' Complex.exp (fun z => Complex.I * θ z) u
      ((hfin.image _).continuousOn _) hcont']
  conv_rhs => rw [← cfc_id' ℂ u]
  refine cfc_congr fun z hz => ?_
  have hz1 : ‖z‖ = 1 := by
    simpa using spectrum.subset_circle_of_unitary U.2 hz
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz1, Complex.ofReal_one, one_mul, mul_comm] at h
  exact h

/-- **Every unitary operator is a Schrödinger evolution**: for every `ħ > 0` and every time `τ > 0`
there is a Hamiltonian such that every solution of the Schrödinger equation with a given initial
state `ψ₀` exists and is at `U ψ₀` at the time `τ`. -/
theorem exists_hamiltonian (U : unitary (Op H)) {ħ τ : ℝ} (hħ : 0 < ħ) (hτ : 0 < τ) :
    ∃ Ham : Observable H, ∀ ψ₀ : H, ∃ ψ : ℝ → H,
      IsSchrodingerEvolution ħ Ham ψ ∧ ψ 0 = ψ₀ ∧ ψ τ = (U : Op H) ψ₀ := by
  obtain ⟨A, hA⟩ := exists_selfAdjoint_exp_eq U
  set Ham : Observable H := (-(ħ / τ)) • A with hHam
  set B : Op H := (τ⁻¹ : ℝ) • (Complex.I • (A : Op H)) with hB
  refine ⟨Ham, fun ψ₀ => ⟨fun s => exp (s • B) ψ₀, ?_, ?_, ?_⟩⟩
  · have hd : ∀ s : ℝ, HasDerivAt (fun s => exp (s • B) ψ₀) (B (exp (s • B) ψ₀)) s := fun s => by
      have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) B s
      exact (ContinuousLinearMap.apply ℂ H ψ₀ |>.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
        s h
    refine ⟨hħ, fun s => (hd s).differentiableAt, fun s => ?_⟩
    have hcoe : (Ham : Op H) = (-(ħ / τ) : ℝ) • (A : Op H) := rfl
    rw [(hd s).deriv, hcoe, hB]
    simp only [_root_.smul_apply]
    rw [← Complex.coe_smul (τ⁻¹), ← Complex.coe_smul (-(ħ / τ)), smul_smul, smul_smul]
    congr 1
    push_cast
    linear_combination (ħ : ℂ) * (τ : ℂ)⁻¹ * Complex.I_mul_I
  · simp
  · have h : τ • B = Complex.I • (A : Op H) := by
      rw [hB, smul_inv_smul₀ hτ.ne']
    change exp (τ • B) ψ₀ = _
    rw [h, hA]

end PhysicsMath.QuantumMechanics.Channels

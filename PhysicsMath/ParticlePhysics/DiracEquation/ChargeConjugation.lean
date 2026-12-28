module

public import PhysicsMath.ParticlePhysics.DiracEquation.PlaneWaves

/-!
# Charge conjugation

A matrix `C` with `C (γ^μ)* = -γ^μ C` turns a solution `ψ` for the charge `q` into the solution
`C ψ*` for the charge `-q`, with the same mass. On plane waves it exchanges the signs of energy and
momentum: a solution of negative energy of a particle corresponds to a solution of positive energy
of a particle of the opposite charge.

## Physical assumptions
The Dirac equation `SolvesDirac`.

## Conventions
`C ψ*` here is often written `C ψ̄ᵀ = C γ⁰ᵀ ψ*` with a different matrix `C`. The statement is about
the c-number field; for the quantized field charge conjugation is a unitary operator.

## Main definitions
- `IsChargeConjugation γ C`: `C (γ^μ)* = -γ^μ C` and `C C* = 1`
- `chargeConj C ψ = C ψ*`

## Main results
- `SolvesDirac.chargeConj`: the charge changes sign
- `chargeConj_chargeConj`: it is an involution
- `chargeConj_planeWave`: `u e^{-ip·x} ↦ C u* e^{ip·x}`
- `isChargeConjugation_diracGamma`, `isChargeConjugation_weylGamma`: `C = i γ²` in both
  representations

## What is not covered
The existence of `C` in an arbitrary representation (it follows from Pauli's theorem).

## References
- J. D. Bjorken, S. D. Drell, *Relativistic Quantum Mechanics*, Ch. 5
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §3.6
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell
open scoped ComplexConjugate

variable {m : Type*} [Fintype m] [DecidableEq m] {γ : Fin 4 → Matrix m m ℂ} {C : Matrix m m ℂ}
  {M q : ℝ} {A : Potential} {ψ : SpinorField m}

/-- A matrix of charge conjugation for the gamma matrices `γ`. -/
structure IsChargeConjugation (γ : Fin 4 → Matrix m m ℂ) (C : Matrix m m ℂ) : Prop where
  /-- `C (γ^μ)* = -γ^μ C`. -/
  mul_map_conj : ∀ μ, C * (γ μ).map conj = -(γ μ * C)
  /-- `C C* = 1`. -/
  mul_map_conj_self : C * C.map conj = 1

/-- The charge conjugate field `C ψ*`. -/
def chargeConj (C : Matrix m m ℂ) (ψ : SpinorField m) : SpinorField m :=
  fun x => C *ᵥ star (ψ x)

omit [DecidableEq m] in
private theorem star_mulVec_map (N : Matrix m m ℂ) (v : m → ℂ) :
    star (N *ᵥ v) = N.map conj *ᵥ star v := by
  funext a
  simp only [Pi.star_apply, mulVec, dotProduct, star_sum, star_mul', map_apply,
    starRingEnd_apply]

/-- Charge conjugation is an involution. -/
theorem chargeConj_chargeConj (h : IsChargeConjugation γ C) (ψ : SpinorField m) :
    chargeConj C (chargeConj C ψ) = ψ := by
  funext x
  rw [chargeConj, chargeConj, star_mulVec_map, star_star, mulVec_mulVec, h.mul_map_conj_self,
    one_mulVec]

/-- **Charge conjugation**: if `ψ` solves the Dirac equation for the charge `q`, then `C ψ*`
solves it for the charge `-q` in the same potential and with the same mass. -/
theorem SolvesDirac.chargeConj (h : SolvesDirac γ M q A ψ) (hC : IsChargeConjugation γ C) :
    SolvesDirac γ M (-q) A (chargeConj C ψ) := by
  set K : (m → ℂ) →L[ℝ] (m → ℂ) := (mulVecCLM C).comp
    (starL' ℝ : (m → ℂ) ≃L[ℝ] (m → ℂ)).toContinuousLinearMap with hK
  have hKv : ∀ v, K v = C *ᵥ star v := fun v => by
    rw [hK, ContinuousLinearMap.comp_apply, mulVecCLM_apply, ContinuousLinearEquiv.coe_coe,
      starL'_apply]
  have hd : ∀ x, HasFDerivAt (DiracEquation.chargeConj C ψ) (K.comp (fderiv ℝ ψ x)) x := by
    intro x
    have he : DiracEquation.chargeConj C ψ = K ∘ ψ := by
      funext y
      rw [Function.comp_apply, hKv, DiracEquation.chargeConj]
    rw [he]
    exact K.hasFDerivAt.comp x (h.differentiable x).hasFDerivAt
  refine ⟨fun x => (hd x).differentiableAt, fun x => ?_⟩
  have hD : ∀ μ, covD (-q) A (DiracEquation.chargeConj C ψ) x μ
      = C *ᵥ star (covD q A ψ x μ) := by
    intro μ
    have h1 : partialDeriv μ (DiracEquation.chargeConj C ψ) x
        = C *ᵥ star (partialDeriv μ ψ x) := by
      rw [partialDeriv, (hd x).fderiv, ContinuousLinearMap.comp_apply, hKv, partialDeriv]
    have h2 : conj (I * (q * A x μ : ℝ)) = I * (((-q) * A x μ : ℝ) : ℂ) := by
      rw [map_mul, conj_I, conj_ofReal, neg_mul (q), ofReal_neg, neg_mul, mul_neg]
    rw [covD, covD, h1, star_add, star_smul, mulVec_add, mulVec_smul, Complex.star_def, h2,
      DiracEquation.chargeConj]
  have hres : diracResidual γ M (-q) A (DiracEquation.chargeConj C ψ) x
      = C *ᵥ star (diracResidual γ M q A ψ x) := by
    have hγ : ∀ μ, γ μ *ᵥ (C *ᵥ star (covD q A ψ x μ))
        = -(C *ᵥ star (γ μ *ᵥ covD q A ψ x μ)) := by
      intro μ
      rw [star_mulVec_map, mulVec_mulVec, mulVec_mulVec, hC.mul_map_conj, neg_mulVec, neg_neg]
    simp only [diracResidual, hD, hγ, Finset.sum_neg_distrib]
    rw [star_sub, star_smul, star_smul, star_sum, mulVec_sub, mulVec_smul, mulVec_smul,
      mulVec_sum, Complex.star_def, conj_I, conj_ofReal,
      DiracEquation.chargeConj]
    module
  rw [hres, h.equation, star_zero, mulVec_zero]

omit [DecidableEq m] in
/-- **Charge conjugation of a plane wave** reverses the four-momentum. -/
theorem chargeConj_planeWave (p : FourVector) (u : m → ℂ) :
    chargeConj C (planeWave p u) = planeWave (-p) (C *ᵥ star u) := by
  funext x
  have h : star (Complex.exp (-(I * (minkowski p x : ℝ))))
      = Complex.exp (-(I * (minkowski (-p) x : ℝ))) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_neg, map_mul, conj_I, conj_ofReal,
      map_neg minkowski, LinearMap.neg_apply, ofReal_neg, neg_mul, mul_neg]
  rw [chargeConj, planeWave, planeWave, star_smul, mulVec_smul, h]

private theorem map_conj_spatialGamma (i : Fin 3) :
    (spatialGamma i).map conj = if i = 1 then -spatialGamma i else spatialGamma i := by
  have hneg : ∀ N : Matrix (Fin 2) (Fin 2) ℂ, (-N).map conj = -(N.map conj) := fun N => by
    ext a b
    simp
  rw [spatialGamma, fromBlocks_map, hneg, map_conj_pauliSigma,
    Matrix.map_zero _ (map_zero _)]
  split_ifs
  · rw [fromBlocks_neg, neg_zero]
  · rfl

/-- The criterion used for both representations, `C = i γ²`. -/
private theorem isChargeConjugation_of_real {γ : Fin 4 → Matrix SpinorIndex SpinorIndex ℂ}
    (h : IsClifford γ) (hreal : ∀ μ, (γ μ).map conj = if μ = 2 then -γ μ else γ μ) :
    IsChargeConjugation γ (I • γ 2) := by
  have h22 : γ 2 * γ 2 = -1 := by
    rw [h.mul_self]
    simp [metricSign]
  have hC : (I • γ 2).map conj = I • γ 2 := by
    have h1 : (I • γ 2).map conj = -I • (γ 2).map conj := by
      ext a b
      simp
    rw [h1, hreal, ite_eq_left rfl, neg_smul_neg]
  refine ⟨fun μ => ?_, ?_⟩
  · rw [hreal, Matrix.smul_mul, Matrix.mul_smul, ← smul_neg]
    congr 1
    split_ifs with hμ
    · rw [hμ, Matrix.mul_neg]
    · exact h.mul_eq_neg (Ne.symm hμ)
  · rw [hC, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h22, I_mul_I, neg_smul_neg, one_smul]

private theorem map_conj_cons {B : Matrix SpinorIndex SpinorIndex ℂ} (hB : B.map conj = B)
    (μ : Fin 4) :
    ((Fin.cons B spatialGamma : Fin 4 → Matrix SpinorIndex SpinorIndex ℂ) μ).map conj
      = if μ = 2 then -(Fin.cons B spatialGamma : Fin 4 → _) μ
        else (Fin.cons B spatialGamma : Fin 4 → _) μ := by
  cases μ using Fin.cases with
  | zero => rw [ite_eq_right (by decide), Fin.cons_zero, hB]
  | succ i =>
    have h : i.succ = 2 ↔ i = 1 := by
      rw [← Fin.succ_one_eq_two, Fin.succ_inj]
    simp only [Fin.cons_succ, map_conj_spatialGamma, h]

/-- `C = i γ²` is a charge conjugation in the standard representation. -/
theorem isChargeConjugation_diracGamma :
    IsChargeConjugation diracGamma (I • diracGamma 2) := by
  refine isChargeConjugation_of_real isGammaFamily_diracGamma.toIsClifford fun μ => ?_
  refine map_conj_cons ?_ μ
  rw [fromBlocks_map]
  congr 1 <;> ext a b <;> simp [Matrix.one_apply, apply_ite conj]

/-- `C = i γ²` is a charge conjugation in the chiral representation. -/
theorem isChargeConjugation_weylGamma :
    IsChargeConjugation weylGamma (I • weylGamma 2) := by
  refine isChargeConjugation_of_real isGammaFamily_weylGamma.toIsClifford fun μ => ?_
  refine map_conj_cons ?_ μ
  rw [fromBlocks_map]
  congr 1 <;> ext a b <;> simp [Matrix.one_apply, apply_ite conj]

end PhysicsMath.ParticlePhysics.DiracEquation

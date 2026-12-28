module

public import PhysicsMath.ParticlePhysics.DiracEquation.Current
public import PhysicsMath.ParticlePhysics.DiracEquation.Representations

/-!
# Chirality

The right-handed part `ψ_R = (1 + γ⁵)/2 ψ` and the left-handed part `ψ_L = (1 - γ⁵)/2 ψ`. The mass
couples the two: `i γ^μ D_μ ψ_L = M ψ_R` and `i γ^μ D_μ ψ_R = M ψ_L`. For `M = 0` each part solves
the equation by itself, and in the chiral representation these are the two Weyl equations for
two-component fields. The axial current is conserved exactly up to the mass term.

## Physical assumptions
The Dirac equation `SolvesDirac`.

## Main results
- `SolvesDirac.residual_chiralMinus`, `residual_chiralPlus`: the mass couples the chiralities
- `solvesDirac_zero_iff_chiral`: the massless equation splits
- `solvesDirac_weylGamma_iff`: in the chiral representation,
  `i (∂_0 + iqA_0 - σ·D) ψ_L = M ψ_R` and `i (D_0 + σ·D) ψ_R = M ψ_L`
- `SolvesDirac.axialCurrent_divergence`: `∂_μ (ψ̄ γ^μ γ⁵ ψ) = 2 i M ψ̄ γ⁵ ψ`

## What is not covered
The anomaly of the axial current of the quantized field: the identity here is for a classical
field.

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §3.2, §3.4
- H. Weyl, *Elektron und Gravitation*, Z. Phys. 56, 330 (1929)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell

variable {m : Type*} [Fintype m] [DecidableEq m] {γ : Fin 4 → Matrix m m ℂ} {M q : ℝ}
  {A : Potential} {ψ : SpinorField m} {x : FourVector}

/-- `γ^μ (1 - γ⁵) = (1 + γ⁵) γ^μ`. -/
theorem IsClifford.gamma_mul_chiralMinus (h : IsClifford γ) (μ : Fin 4) :
    γ μ * chiralMinus γ = chiralPlus γ * γ μ := by
  rw [chiralMinus, chiralPlus, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, h.gamma_mul_gamma5, sub_neg_eq_add]

/-- `γ^μ (1 + γ⁵) = (1 - γ⁵) γ^μ`. -/
theorem IsClifford.gamma_mul_chiralPlus (h : IsClifford γ) (μ : Fin 4) :
    γ μ * chiralPlus γ = chiralMinus γ * γ μ := by
  rw [chiralMinus, chiralPlus, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, h.gamma_mul_gamma5, ← sub_eq_add_neg]

omit [DecidableEq m] in
/-- The covariant derivative commutes with constant matrices. -/
theorem covD_mulVec (N : Matrix m m ℂ) (hψ : DifferentiableAt ℝ ψ x) (μ : Fin 4) :
    covD q A (fun y => N *ᵥ ψ y) x μ = N *ᵥ covD q A ψ x μ := by
  rw [covD, covD, partialDeriv_mulVec_const N hψ, mulVec_add, mulVec_smul]

omit [DecidableEq m] in
/-- If `γ^μ P = Q γ^μ`, then `i γ^μ D_μ (P ψ) = Q (i γ^μ D_μ ψ)`. -/
private theorem residual_zero_mulVec {P Q : Matrix m m ℂ} (hPQ : ∀ μ, γ μ * P = Q * γ μ)
    (hψ : Differentiable ℝ ψ) (x : FourVector) :
    diracResidual γ 0 q A (fun y => P *ᵥ ψ y) x = Q *ᵥ diracResidual γ 0 q A ψ x := by
  simp only [diracResidual, ofReal_zero, zero_smul, sub_zero, covD_mulVec P (hψ x),
    mulVec_mulVec, hPQ, mulVec_smul, mulVec_sum]

omit [DecidableEq m] in
private theorem residual_zero_eq (h : SolvesDirac γ M q A ψ) (x : FourVector) :
    diracResidual γ 0 q A ψ x = (M : ℂ) • ψ x := by
  have h1 := h.equation x
  rw [diracResidual, sub_eq_zero] at h1
  rw [diracResidual, ofReal_zero, zero_smul, sub_zero, h1]

/-- **The mass couples the chiralities**: `i γ^μ D_μ ψ_L = M ψ_R`. -/
theorem SolvesDirac.residual_chiralMinus (h : SolvesDirac γ M q A ψ) (hγ : IsClifford γ)
    (x : FourVector) :
    diracResidual γ 0 q A (fun y => chiralMinus γ *ᵥ ψ y) x
      = (M : ℂ) • (chiralPlus γ *ᵥ ψ x) := by
  rw [residual_zero_mulVec hγ.gamma_mul_chiralMinus h.differentiable, residual_zero_eq h,
    mulVec_smul]

/-- `i γ^μ D_μ ψ_R = M ψ_L`. -/
theorem SolvesDirac.residual_chiralPlus (h : SolvesDirac γ M q A ψ) (hγ : IsClifford γ)
    (x : FourVector) :
    diracResidual γ 0 q A (fun y => chiralPlus γ *ᵥ ψ y) x
      = (M : ℂ) • (chiralMinus γ *ᵥ ψ x) := by
  rw [residual_zero_mulVec hγ.gamma_mul_chiralPlus h.differentiable, residual_zero_eq h,
    mulVec_smul]

/-- **The massless equation splits**: a differentiable field solves it exactly if its two chiral
parts do. -/
theorem solvesDirac_zero_iff_chiral (hγ : IsClifford γ) (hψ : Differentiable ℝ ψ) :
    SolvesDirac γ 0 q A ψ ↔ SolvesDirac γ 0 q A (fun y => chiralPlus γ *ᵥ ψ y)
      ∧ SolvesDirac γ 0 q A (fun y => chiralMinus γ *ᵥ ψ y) := by
  have hsum : ∀ v : m → ℂ, chiralMinus γ *ᵥ v + chiralPlus γ *ᵥ v = v := by
    intro v
    have h1 : chiralMinus γ + chiralPlus γ = 1 := by
      rw [chiralMinus, chiralPlus]
      module
    rw [← add_mulVec, h1, one_mulVec]
  constructor
  · intro h
    refine ⟨⟨fun x => differentiableAt_mulVec_const _ (hψ x), fun x => ?_⟩,
      ⟨fun x => differentiableAt_mulVec_const _ (hψ x), fun x => ?_⟩⟩
    · rw [h.residual_chiralPlus hγ, ofReal_zero, zero_smul]
    · rw [h.residual_chiralMinus hγ, ofReal_zero, zero_smul]
  · rintro ⟨hp, hm⟩
    refine ⟨hψ, fun x => ?_⟩
    have h1 := hp.equation x
    have h2 := hm.equation x
    rw [residual_zero_mulVec hγ.gamma_mul_chiralPlus hψ] at h1
    rw [residual_zero_mulVec hγ.gamma_mul_chiralMinus hψ] at h2
    rw [← hsum (diracResidual γ 0 q A ψ x), h1, h2, add_zero]

/-- **The Weyl equations**: in the chiral representation the Dirac equation is the pair
`i (D_0 - σ·D) ψ_L = M ψ_R`, `i (D_0 + σ·D) ψ_R = M ψ_L`, where `ψ_L` are the upper and `ψ_R` the
lower two components. For `M = 0` they are independent. -/
theorem solvesDirac_weylGamma_iff {ψ : SpinorField SpinorIndex} :
    SolvesDirac weylGamma M q A ψ ↔ Differentiable ℝ ψ ∧ ∀ x,
      I • (covD q A ψ x 0 ∘ Sum.inl - ∑ i, pauliSigma i *ᵥ (covD q A ψ x i.succ ∘ Sum.inl))
          = (M : ℂ) • (ψ x ∘ Sum.inr)
      ∧ I • (covD q A ψ x 0 ∘ Sum.inr + ∑ i, pauliSigma i *ᵥ (covD q A ψ x i.succ ∘ Sum.inr))
          = (M : ℂ) • (ψ x ∘ Sum.inl) := by
  have key : ∀ x, diracResidual weylGamma M q A ψ x
      = Sum.elim
        (I • (covD q A ψ x 0 ∘ Sum.inr + ∑ i, pauliSigma i *ᵥ (covD q A ψ x i.succ ∘ Sum.inr))
          - (M : ℂ) • (ψ x ∘ Sum.inl))
        (I • (covD q A ψ x 0 ∘ Sum.inl - ∑ i, pauliSigma i *ᵥ (covD q A ψ x i.succ ∘ Sum.inl))
          - (M : ℂ) • (ψ x ∘ Sum.inr)) := by
    intro x
    funext a
    rw [diracResidual, Fin.sum_univ_succ]
    simp only [weylGamma_zero, weylGamma_succ, spatialGamma, fromBlocks_mulVec, zero_mulVec,
      one_mulVec, zero_add, add_zero, neg_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      Finset.sum_apply]
    rcases a with a | a <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        Pi.neg_apply, Finset.sum_apply, Function.comp_apply, Finset.sum_neg_distrib,
        ← sub_eq_add_neg]
  constructor
  · intro h
    refine ⟨h.differentiable, fun x => ?_⟩
    have h1 := h.equation x
    rw [key] at h1
    exact ⟨sub_eq_zero.1 (funext fun a => congrFun h1 (Sum.inr a)),
      sub_eq_zero.1 (funext fun a => congrFun h1 (Sum.inl a))⟩
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun x => ?_⟩
    rw [key, (h x).1, (h x).2, sub_self, sub_self]
    funext a
    rcases a with a | a <;> simp

/-! ### The axial current -/

/-- The axial current `j₅^μ = ψ† γ⁰ γ^μ γ⁵ ψ`. -/
def axialCurrent (γ : Fin 4 → Matrix m m ℂ) (ψ : SpinorField m) (x : FourVector) : FourVector :=
  fun μ => (star (ψ x) ⬝ᵥ ((γ 0 * γ μ * gamma5 γ) *ᵥ ψ x)).re

/-- The pseudoscalar density `ψ̄ γ⁵ ψ = ψ† γ⁰ γ⁵ ψ`. It is purely imaginary. -/
def pseudoscalar (γ : Fin 4 → Matrix m m ℂ) (ψ : SpinorField m) (x : FourVector) : ℂ :=
  star (ψ x) ⬝ᵥ ((γ 0 * gamma5 γ) *ᵥ ψ x)

private theorem conjTranspose_zero_mul_gamma5 (h : IsGammaFamily γ) (μ : Fin 4) :
    (γ 0 * γ μ * gamma5 γ)ᴴ = γ 0 * γ μ * gamma5 γ := by
  rw [conjTranspose_mul, h.conjTranspose_zero_mul, h.conjTranspose_gamma5, ← Matrix.mul_assoc,
    show gamma5 γ * γ 0 = -(γ 0 * gamma5 γ) by rw [h.gamma_mul_gamma5, neg_neg],
    Matrix.neg_mul, Matrix.mul_assoc, show gamma5 γ * γ μ = -(γ μ * gamma5 γ) by
      rw [h.gamma_mul_gamma5, neg_neg], Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- `ψ̄ γ⁵ ψ` is purely imaginary. -/
theorem pseudoscalar_re (h : IsGammaFamily γ) (ψ : SpinorField m) (x : FourVector) :
    (pseudoscalar γ ψ x).re = 0 := by
  have hN : (γ 0 * gamma5 γ)ᴴ = -(γ 0 * gamma5 γ) := by
    rw [conjTranspose_mul, h.conjTranspose_gamma5, h.conjTranspose_gamma_zero,
      h.gamma_mul_gamma5, neg_neg]
  have h1 := re_star_dotProduct_mulVec_comm (γ 0 * gamma5 γ) (ψ x) (ψ x)
  rw [hN, neg_mulVec, dotProduct_neg, Complex.neg_re] at h1
  rw [pseudoscalar]
  linear_combination h1 / 2

/-- **The divergence of the axial current**: `∂_μ j₅^μ = 2 i M ψ̄ γ⁵ ψ`. It is conserved for a
massless field. -/
theorem SolvesDirac.axialCurrent_divergence (h : SolvesDirac γ M q A ψ) (hγ : IsGammaFamily γ)
    (x : FourVector) :
    ((∑ μ, partialDeriv μ (fun y => axialCurrent γ ψ y μ) x : ℝ) : ℂ)
      = 2 * I * M * pseudoscalar γ ψ x := by
  have h1 : ∀ μ, partialDeriv μ (fun y => axialCurrent γ ψ y μ) x
      = 2 * (star (ψ x) ⬝ᵥ ((γ 0 * γ μ * gamma5 γ) *ᵥ partialDeriv μ ψ x)).re := fun μ =>
    partialDeriv_re_bilinear (conjTranspose_zero_mul_gamma5 hγ μ) (h.differentiable x) μ
  have h2 : ∑ μ, γ μ *ᵥ partialDeriv μ ψ x
      = (-(I * M)) • ψ x - ∑ μ, (I * (q * A x μ : ℝ)) • (γ μ *ᵥ ψ x) := by
    rw [eq_sub_iff_add_eq, ← h.sum_gamma_covD x, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => by rw [covD, mulVec_add, mulVec_smul]
  have hanti : ∀ μ, γ 0 * γ μ * gamma5 γ = -(γ 0 * gamma5 γ * γ μ) := fun μ => by
    rw [Matrix.mul_assoc, hγ.gamma_mul_gamma5, Matrix.mul_neg, Matrix.mul_assoc]
  have h3 : ∑ μ, (γ 0 * γ μ * gamma5 γ) *ᵥ partialDeriv μ ψ x
      = (I * M) • ((γ 0 * gamma5 γ) *ᵥ ψ x)
        - ∑ μ, (I * (q * A x μ : ℝ)) • ((γ 0 * γ μ * gamma5 γ) *ᵥ ψ x) := by
    have := congrArg (fun v => -((γ 0 * gamma5 γ) *ᵥ v)) h2
    simp only [mulVec_sum, mulVec_sub, mulVec_smul, mulVec_mulVec] at this
    simp only [hanti, neg_mulVec, smul_neg, Finset.sum_neg_distrib]
    rw [this, neg_smul]
    abel
  have hreal : ∀ μ, ((I * (q * A x μ : ℝ))
      * (star (ψ x) ⬝ᵥ ((γ 0 * γ μ * gamma5 γ) *ᵥ ψ x))).re = 0 := by
    intro μ
    rw [Complex.mul_re,
      im_star_dotProduct_mulVec_of_isHermitian (conjTranspose_zero_mul_gamma5 hγ μ)]
    simp
  have hsum : ∑ μ, partialDeriv μ (fun y => axialCurrent γ ψ y μ) x
      = 2 * ((I * M) * pseudoscalar γ ψ x).re := by
    rw [Finset.sum_congr rfl fun μ _ => h1 μ, ← Finset.mul_sum, ← Complex.re_sum,
      ← dotProduct_sum, h3, dotProduct_sub, dotProduct_smul, dotProduct_sum, Complex.sub_re,
      Complex.re_sum]
    simp only [dotProduct_smul, smul_eq_mul, hreal, Finset.sum_const_zero, sub_zero,
      pseudoscalar]
  have hreal' : (((I * M) * pseudoscalar γ ψ x).re : ℂ) = (I * M) * pseudoscalar γ ψ x := by
    refine Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 ?_)
    simp [Complex.mul_im, pseudoscalar_re hγ]
  rw [hsum, ofReal_mul, ofReal_ofNat, hreal']
  ring

end PhysicsMath.ParticlePhysics.DiracEquation

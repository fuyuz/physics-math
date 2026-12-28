module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.Mathematics.IntegrationByParts
public import PhysicsMath.ParticlePhysics.DiracEquation.Postulates

/-!
# Stationary action is equivalent to the Dirac equation

## Physical assumptions
- The principle of stationary action, `IsStationary` (from `Postulates.lean`).

## Main results
- `IsStationary.solvesDirac`: a stationary field satisfies `i γ^μ D_μ ψ = M ψ`
- `SolvesDirac.isStationary`: a continuously differentiable solution is stationary
- `isStationary_iff_solvesDirac`: the two conditions are equivalent

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §3.2
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Matrix Complex MeasureTheory PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell
open scoped ContDiff ComplexConjugate

variable {m : Type*} [Fintype m] {γ : Fin 4 → Matrix m m ℂ} {M q : ℝ} {A : Potential}
  {ψ η : SpinorField m}

/-- The residual of the equation is linear in the field. -/
theorem diracResidual_add_smul (hψ : Differentiable ℝ ψ) (hη : Differentiable ℝ η) (ε : ℝ)
    (x : FourVector) :
    diracResidual γ M q A (ψ + ε • η) x
      = diracResidual γ M q A ψ x + ε • diracResidual γ M q A η x := by
  have hD : ∀ μ, covD q A (ψ + ε • η) x μ = covD q A ψ x μ + ε • covD q A η x μ := by
    intro μ
    have hd : partialDeriv μ (ψ + ε • η) x = partialDeriv μ ψ x + ε • partialDeriv μ η x := by
      rw [partialDeriv, fderiv_add (hψ x) ((hη x).const_smul ε), fderiv_const_smul (hη x),
        _root_.add_apply, _root_.smul_apply, partialDeriv, partialDeriv]
    rw [covD, covD, covD, hd, Pi.add_apply, Pi.smul_apply]
    module
  simp only [diracResidual, hD, mulVec_add, mulVec_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum, Pi.add_apply, Pi.smul_apply]
  module

theorem continuous_diracResidual (hψ : ContDiff ℝ 1 ψ) (hA : Continuous A) :
    Continuous fun x => diracResidual γ M q A ψ x := by
  have hD : ∀ μ, Continuous fun x => covD q A ψ x μ := by
    intro μ
    have hAμ : Continuous fun x => A x μ := (continuous_apply μ).comp hA
    exact (continuous_partialDeriv hψ).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul hAμ))).smul
        hψ.continuous)
  exact ((continuous_finsetSum _ fun μ _ =>
    continuous_const.matrix_mulVec (hD μ)).const_smul I).sub
    ((continuous_const_smul (M : ℂ)).comp hψ.continuous)

private theorem hasCompactSupport_diracResidual (hη : HasCompactSupport η) :
    HasCompactSupport fun x => diracResidual γ M q A η x := by
  refine HasCompactSupport.intro hη.isCompact fun x hx => ?_
  have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hd : ∀ μ, partialDeriv μ η x = 0 := by
    intro μ
    rw [partialDeriv, fderiv_of_notMem_tsupport ℝ hx, _root_.zero_apply]
  simp [diracResidual, covD, hd, h0]

/-- `Re (u† γ⁰ v)`, the pairing that enters the Lagrangian density. -/
private noncomputable def pairing (γ : Fin 4 → Matrix m m ℂ) (u v : m → ℂ) : ℝ :=
  (star u ⬝ᵥ (γ 0 *ᵥ v)).re

private theorem continuous_pairing {u v : SpinorField m} (hu : Continuous u)
    (hv : Continuous v) : Continuous fun x => pairing γ (u x) (v x) :=
  Complex.continuous_re.comp (hu.star.dotProduct (continuous_const.matrix_mulVec hv))

private theorem lagrangianDensity_add_smul (hψ : Differentiable ℝ ψ) (hη : Differentiable ℝ η)
    (ε : ℝ) (x : FourVector) :
    lagrangianDensity γ M q A (ψ + ε • η) x - lagrangianDensity γ M q A ψ x
      = ε * (pairing γ (η x) (diracResidual γ M q A ψ x)
          + pairing γ (ψ x) (diracResidual γ M q A η x))
        + ε ^ 2 * pairing γ (η x) (diracResidual γ M q A η x) := by
  simp only [lagrangianDensity, pairing, diracResidual_add_smul hψ hη, Pi.add_apply,
    Pi.smul_apply, star_add, star_smul, star_trivial, mulVec_add, mulVec_smul, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, Complex.add_re, Complex.smul_re,
    smul_eq_mul]
  ring

/-- The first variation of the action is the integral of the terms linear in `η`. -/
private theorem hasDerivAt_action (hψ : ContDiff ℝ 1 ψ) (hA : Continuous A)
    (hη : ContDiff ℝ 1 η) (hηs : HasCompactSupport η) :
    HasDerivAt (fun ε : ℝ => ∫ x, (lagrangianDensity γ M q A (ψ + ε • η) x
        - lagrangianDensity γ M q A ψ x))
      (∫ x, (pairing γ (η x) (diracResidual γ M q A ψ x)
        + pairing γ (ψ x) (diracResidual γ M q A η x))) 0 := by
  set L1 := fun x => pairing γ (η x) (diracResidual γ M q A ψ x)
    + pairing γ (ψ x) (diracResidual γ M q A η x) with hL1
  set L2 := fun x => pairing γ (η x) (diracResidual γ M q A η x) with hL2
  have hRψ := continuous_diracResidual (γ := γ) (M := M) (q := q) hψ hA
  have hRη := continuous_diracResidual (γ := γ) (M := M) (q := q) hη hA
  have hRηs := hasCompactSupport_diracResidual (γ := γ) (M := M) (q := q) (A := A) hηs
  have h1 : Integrable L1 := by
    refine ((continuous_pairing hη.continuous hRψ).add
      (continuous_pairing hψ.continuous hRη)).integrable_of_hasCompactSupport
      (HasCompactSupport.add ?_ ?_)
    · refine HasCompactSupport.intro hηs.isCompact fun x hx => ?_
      simp [pairing, image_eq_zero_of_notMem_tsupport hx]
    · refine HasCompactSupport.intro hRηs.isCompact fun x hx => ?_
      simp [pairing, image_eq_zero_of_notMem_tsupport
        (f := fun x => diracResidual γ M q A η x) hx]
  have h2 : Integrable L2 := by
    refine (continuous_pairing hη.continuous hRη).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro hηs.isCompact fun x hx => ?_
    simp [pairing, image_eq_zero_of_notMem_tsupport hx]
  have he : (fun ε : ℝ => ∫ x, (lagrangianDensity γ M q A (ψ + ε • η) x
      - lagrangianDensity γ M q A ψ x)) = fun ε => ε * (∫ x, L1 x) + ε ^ 2 * (∫ x, L2 x) := by
    funext ε
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (h1.const_mul _) (h2.const_mul _)]
    exact integral_congr_ae (.of_forall fun x => lagrangianDensity_add_smul
      (hψ.differentiable one_ne_zero) (hη.differentiable one_ne_zero) ε x)
  rw [he]
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const (∫ x, L1 x)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ x, L2 x))
  refine h.congr_deriv ?_
  simp

variable [DecidableEq m]

/-- The two linear terms differ by a total derivative. -/
private theorem pairing_residual_swap (hγ : IsGammaFamily γ) (hψ : Differentiable ℝ ψ)
    (hη : Differentiable ℝ η) (x : FourVector) :
    pairing γ (ψ x) (diracResidual γ M q A η x)
      = pairing γ (η x) (diracResidual γ M q A ψ x)
        + ∑ μ, partialDeriv μ (fun y => (I * (star (ψ y) ⬝ᵥ ((γ 0 * γ μ) *ᵥ η y))).re) x := by
  have expand : ∀ (u : m → ℂ) (χ : SpinorField m),
      pairing γ u (diracResidual γ M q A χ x)
        = ∑ μ, ((I * (star u ⬝ᵥ ((γ 0 * γ μ) *ᵥ partialDeriv μ χ x))).re
            - q * A x μ * (star u ⬝ᵥ ((γ 0 * γ μ) *ᵥ χ x)).re)
          - M * (star u ⬝ᵥ (γ 0 *ᵥ χ x)).re := by
    intro u χ
    simp only [pairing, diracResidual, covD, mulVec_sub, mulVec_smul, mulVec_sum, mulVec_add,
      mulVec_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_sum, dotProduct_add,
      smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, Finset.mul_sum, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [mul_add, Complex.add_re, sub_eq_add_neg]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have htot : ∀ μ,
      partialDeriv μ (fun y => (I * (star (ψ y) ⬝ᵥ ((γ 0 * γ μ) *ᵥ η y))).re) x
        = (I * (star (ψ x) ⬝ᵥ ((γ 0 * γ μ) *ᵥ partialDeriv μ η x))).re
          - (I * (star (η x) ⬝ᵥ ((γ 0 * γ μ) *ᵥ partialDeriv μ ψ x))).re := by
    intro μ
    have hMη := differentiableAt_mulVec_const (γ 0 * γ μ) (hη x)
    have hd := differentiableAt_star_dotProduct (hψ x) hMη
    have hsw : (star (partialDeriv μ ψ x) ⬝ᵥ ((γ 0 * γ μ) *ᵥ η x))
        = conj (star (η x) ⬝ᵥ ((γ 0 * γ μ) *ᵥ partialDeriv μ ψ x)) := by
      rw [← Complex.star_def, star_star_dotProduct_mulVec, hγ.conjTranspose_zero_mul]
    have hI : partialDeriv μ (fun y => I * (star (ψ y) ⬝ᵥ ((γ 0 * γ μ) *ᵥ η y))) x
        = I * partialDeriv μ (fun y => star (ψ y) ⬝ᵥ ((γ 0 * γ μ) *ᵥ η y)) x := by
      rw [partialDeriv, fderiv_const_mul hd, _root_.smul_apply, smul_eq_mul, partialDeriv]
    rw [partialDeriv_re (hd.const_mul I), hI,
      partialDeriv_star_dotProduct (hψ x) hMη, partialDeriv_mulVec_const _ (hη x), hsw]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_im, Complex.conj_im]
    ring
  have hsym : ∀ N : Matrix m m ℂ, Nᴴ = N →
      (star (ψ x) ⬝ᵥ (N *ᵥ η x)).re = (star (η x) ⬝ᵥ (N *ᵥ ψ x)).re := fun N hN => by
    rw [re_star_dotProduct_mulVec_comm, hN]
  rw [expand, expand]
  simp only [htot, hsym _ (hγ.conjTranspose_zero_mul _), hsym _ hγ.conjTranspose_gamma_zero,
    Finset.sum_sub_distrib]
  ring

/-- The first variation after integration by parts: `2 ∫ Re (η† γ⁰ (i γ^μ D_μ - M) ψ)`. -/
private theorem integral_variation (hγ : IsGammaFamily γ) (hψ : ContDiff ℝ 1 ψ)
    (hA : Continuous A) (hη : ContDiff ℝ 1 η) (hηs : HasCompactSupport η) :
    ∫ x, (pairing γ (η x) (diracResidual γ M q A ψ x)
        + pairing γ (ψ x) (diracResidual γ M q A η x))
      = ∫ x, 2 * pairing γ (η x) (diracResidual γ M q A ψ x) := by
  set h : Fin 4 → FourVector → ℝ :=
    fun μ y => (I * (star (ψ y) ⬝ᵥ ((γ 0 * γ μ) *ᵥ η y))).re with hh
  have hC : ∀ μ, ContDiff ℝ 1 (h μ) := fun μ =>
    Complex.reCLM.contDiff.comp (contDiff_const.mul
      (contDiff_star_dotProduct hψ (contDiff_mulVec_const _ hη)))
  have hS : ∀ μ, HasCompactSupport (h μ) := fun μ => by
    refine HasCompactSupport.intro hηs.isCompact fun x hx => ?_
    simp [hh, image_eq_zero_of_notMem_tsupport hx]
  have hI : ∀ μ, Integrable (partialDeriv μ (h μ)) := fun μ =>
    (continuous_partialDeriv (hC μ)).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv (hS μ))
  have h2 : Integrable fun x => 2 * pairing γ (η x) (diracResidual γ M q A ψ x) := by
    refine (continuous_const.mul (continuous_pairing hη.continuous
      (continuous_diracResidual hψ hA))).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro hηs.isCompact fun x hx => ?_
    simp [pairing, image_eq_zero_of_notMem_tsupport hx]
  have he : (fun x => pairing γ (η x) (diracResidual γ M q A ψ x)
        + pairing γ (ψ x) (diracResidual γ M q A η x))
      = fun x => 2 * pairing γ (η x) (diracResidual γ M q A ψ x)
        + ∑ μ, partialDeriv μ (h μ) x := by
    funext x
    rw [pairing_residual_swap hγ (hψ.differentiable one_ne_zero)
      (hη.differentiable one_ne_zero), hh]
    ring
  rw [he, integral_add h2 (integrable_finsetSum _ fun μ _ => hI μ),
    integral_finsetSum _ fun μ _ => hI μ,
    Finset.sum_eq_zero fun μ _ => integral_partialDeriv_eq_zero (hC μ) (hS μ) μ, add_zero]

/-- **The Dirac equation from stationary action.** -/
theorem IsStationary.solvesDirac (h : IsStationary γ M q A ψ)
    (hγ : IsGammaFamily γ) : SolvesDirac γ M q A ψ := by
  refine ⟨h.contDiff.differentiable one_ne_zero, fun x₀ => ?_⟩
  set v := γ 0 *ᵥ diracResidual γ M q A ψ x₀ with hv
  have hcont := continuous_diracResidual (γ := γ) (M := M) (q := q) h.contDiff
    h.continuous_potential
  have hzero : ∀ x, 2 * pairing γ v (diracResidual γ M q A ψ x) = 0 := by
    refine eq_zero_of_integral_mul_eq_zero
      (continuous_const.mul (continuous_pairing continuous_const hcont)) fun φ hφ hφs => ?_
    have hη : ContDiff ℝ ∞ fun y => φ y • v := hφ.smul contDiff_const
    have hηs : HasCompactSupport fun y => φ y • v := hφs.smul_right
    have h1 := hasDerivAt_action (γ := γ) (M := M) (q := q) h.contDiff h.continuous_potential
      (hη.of_le (by exact_mod_cast le_top)) hηs
    have h2 := h1.unique (h.stationary _ hη hηs)
    rw [integral_variation hγ h.contDiff h.continuous_potential
      (hη.of_le (by exact_mod_cast le_top)) hηs] at h2
    rw [← h2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [pairing, star_smul, star_trivial, smul_dotProduct, Complex.smul_re, smul_eq_mul]
    ring
  have h0 := (mul_eq_zero.1 (hzero x₀)).resolve_left two_ne_zero
  rw [pairing, ← hv] at h0
  have hv0 : v = 0 := by
    have hsum : ∑ a, normSq (v a) = 0 := by
      rw [← h0, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.star_apply, Complex.star_def, ← normSq_eq_conj_mul_self, ofReal_re]
    funext a
    exact normSq_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => normSq_nonneg _).1 hsum a
        (Finset.mem_univ a))
  have h3 := congrArg (fun u => γ 0 *ᵥ u) hv0
  simp only [hv, mulVec_mulVec, hγ.gamma_zero_mul_self, one_mulVec, mulVec_zero] at h3
  exact h3

/-- A continuously differentiable solution of the Dirac equation makes the action stationary. -/
theorem SolvesDirac.isStationary (h : SolvesDirac γ M q A ψ) (hγ : IsGammaFamily γ)
    (hψ : ContDiff ℝ 1 ψ) (hA : Continuous A) : IsStationary γ M q A ψ := by
  refine ⟨hψ, hA, fun η hη hηs => ?_⟩
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
  refine (hasDerivAt_action hψ hA hη1 hηs).congr_deriv ?_
  rw [integral_variation hγ hψ hA hη1 hηs]
  have h0 : ∀ x, 2 * pairing γ (η x) (diracResidual γ M q A ψ x) = 0 := fun x => by
    simp [pairing, h.equation x]
  simp only [h0, integral_zero]

/-- **Stationary action is equivalent to the Dirac equation**, for a continuously differentiable
field in a continuous potential. -/
theorem isStationary_iff_solvesDirac (hγ : IsGammaFamily γ) (hψ : ContDiff ℝ 1 ψ)
    (hA : Continuous A) : IsStationary γ M q A ψ ↔ SolvesDirac γ M q A ψ :=
  ⟨fun h => h.solvesDirac hγ, fun h => h.isStationary hγ hψ hA⟩

end PhysicsMath.ParticlePhysics.DiracEquation

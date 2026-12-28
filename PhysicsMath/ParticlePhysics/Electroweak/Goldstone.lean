module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Goldstone's theorem and the gauge boson masses

Scalar fields take values in a real space `E`; the potential `V` is invariant under a symmetry with
infinitesimal generator `T`. At a critical point `φ₀` the direction `T φ₀` along the symmetry
costs no energy to second order: it is in the kernel of the Hessian (Goldstone's theorem at the
classical level). If the symmetry is gauged, with generators `ρ S`, the gauge bosons get the mass
form `(S, T) ↦ ⟪ρ S φ₀, ρ T φ₀⟫` from the term `|D_μ φ|²`. It is positive semidefinite, and it
vanishes exactly on the generators that leave `φ₀` invariant.

## Physical assumptions
None. The potential is an input; the results are statements of calculus and linear algebra.

## Main definitions
- `orbitMap ρ φ₀`: `S ↦ ρ S φ₀`, whose range is the tangent space of the orbit of `φ₀`
- `gaugeMassForm ρ φ₀`: the mass form of the gauge bosons, up to the normalization of the fields

## Main results
- `fderiv_apply_eq_zero_of_invariant`: invariance under `exp (t T)` in infinitesimal form
- `goldstone`: `T φ₀` is in the kernel of the Hessian at a critical point
- `gaugeMassForm_self_eq_zero_iff`, `ker_gaugeMassForm`: massless gauge bosons are the unbroken
  generators
- `exp_apply_eq_iff`: these are the generators that leave `φ₀` invariant
- `finrank_range_gaugeMassForm`: the number of massive gauge bosons is the dimension of the orbit

## What is not covered
The quantum theory: Goldstone's theorem for a quantum field and the exact effective potential.

## References
- J. Goldstone, *Field theories with « superconductor » solutions*, Nuovo Cimento 19, 154 (1961)
- P. W. Higgs, *Broken symmetries and the masses of gauge bosons*, Phys. Rev. Lett. 13, 508 (1964)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §11.1, §20.1
-/

@[expose] public section

open NormedSpace
open scoped InnerProductSpace ContDiff

namespace PhysicsMath.ParticlePhysics.Electroweak

section Goldstone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Exponential

variable [CompleteSpace E]

/-- The derivative of `t ↦ exp (t T) φ`. -/
theorem hasDerivAt_exp_apply (T : E →L[ℝ] E) (φ : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • T) φ) (exp (t • T) (T φ)) t :=
  ((ContinuousLinearMap.apply ℝ E φ).hasFDerivAt).comp_hasDerivAt t
    (hasDerivAt_exp_smul_const T t)

/-- **Invariance in infinitesimal form**: if `V (exp (t T) φ) = V φ`, the derivative of `V` in the
direction `T φ` vanishes. -/
theorem fderiv_apply_eq_zero_of_invariant {V : E → ℝ} (hV : Differentiable ℝ V) (T : E →L[ℝ] E)
    (hinv : ∀ (t : ℝ) φ, V (exp (t • T) φ) = V φ) (φ : E) : fderiv ℝ V φ (T φ) = 0 := by
  have h0 : exp ((0 : ℝ) • T) = (1 : E →L[ℝ] E) := by rw [zero_smul, exp_zero]
  have h1 := (hV (exp ((0 : ℝ) • T) φ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_exp_apply T φ 0)
  have h2 : HasDerivAt (fun s : ℝ => V (exp (s • T) φ)) 0 0 := by
    simpa only [hinv] using hasDerivAt_const (0 : ℝ) (V φ)
  have h3 := h1.unique h2
  rwa [h0, one_apply_eq_self, one_apply_eq_self] at h3

/-- A generator leaves `φ` invariant exactly if it annihilates it. -/
theorem exp_apply_eq_iff (T : E →L[ℝ] E) (φ : E) :
    (∀ t : ℝ, exp (t • T) φ = φ) ↔ T φ = 0 := by
  constructor
  · intro h
    have h1 := hasDerivAt_exp_apply T φ 0
    have h2 : HasDerivAt (fun s : ℝ => exp (s • T) φ) 0 0 := by
      simpa only [h] using hasDerivAt_const (0 : ℝ) φ
    have h3 := h1.unique h2
    rwa [zero_smul, exp_zero, one_apply_eq_self] at h3
  · intro h t
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => exp (s • T) φ) 0 s := fun s => by
      simpa only [h, map_zero] using hasDerivAt_exp_apply T φ s
    have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    rwa [zero_smul, exp_zero, one_apply_eq_self] at hc

end Exponential

/-- **Goldstone's theorem** at the classical level: at a critical point `φ₀` of an invariant
potential, the direction `T φ₀` of the symmetry is in the kernel of the Hessian. -/
theorem goldstone {V : E → ℝ} (hV : ContDiff ℝ 2 V) (T : E →L[ℝ] E)
    (hinv : ∀ φ, fderiv ℝ V φ (T φ) = 0) {φ₀ : E} (hcrit : fderiv ℝ V φ₀ = 0) :
    fderiv ℝ (fderiv ℝ V) φ₀ (T φ₀) = 0 := by
  have hdV : DifferentiableAt ℝ (fderiv ℝ V) φ₀ :=
    (hV.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero φ₀
  have h1 := hdV.hasFDerivAt.clm_apply (T.hasFDerivAt (x := φ₀))
  have h2 : HasFDerivAt (fun φ => fderiv ℝ V φ (T φ)) (0 : E →L[ℝ] ℝ) φ₀ := by
    simpa only [hinv] using hasFDerivAt_const (0 : ℝ) φ₀
  have h3 := h1.unique h2
  rw [hcrit, ContinuousLinearMap.zero_comp, zero_add] at h3
  ext w
  have hsymm := (hV.contDiffAt (x := φ₀)).isSymmSndFDerivAt (by simp)
  rw [hsymm (T φ₀) w, zero_apply]
  exact DFunLike.congr_fun h3 w

end Goldstone

section MassForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤] (ρ : 𝔤 →ₗ[ℝ] E →L[ℝ] E) (φ₀ : E)

/-- The map `S ↦ ρ S φ₀` of a generator to the direction in which it moves `φ₀`. Its range is the
tangent space of the orbit of `φ₀`, its kernel consists of the unbroken generators. -/
noncomputable def orbitMap : 𝔤 →ₗ[ℝ] E :=
  (ContinuousLinearMap.apply ℝ E φ₀).toLinearMap ∘ₗ ρ

/-- The **mass form** of the gauge bosons: `(S, T) ↦ ⟪ρ S φ₀, ρ T φ₀⟫`, the term of `|D_μ φ|²`
that is quadratic in the gauge potential at the vacuum. -/
noncomputable def gaugeMassForm : LinearMap.BilinForm ℝ 𝔤 :=
  LinearMap.BilinForm.comp (innerₗ E) (orbitMap ρ φ₀) (orbitMap ρ φ₀)

theorem orbitMap_apply (S : 𝔤) : orbitMap ρ φ₀ S = ρ S φ₀ := rfl

theorem gaugeMassForm_apply (S T : 𝔤) : gaugeMassForm ρ φ₀ S T = ⟪ρ S φ₀, ρ T φ₀⟫_ℝ := rfl

/-- The mass form is positive semidefinite: no gauge boson has a negative mass squared. -/
theorem gaugeMassForm_self_nonneg (S : 𝔤) : 0 ≤ gaugeMassForm ρ φ₀ S S := by
  rw [gaugeMassForm_apply]
  exact real_inner_self_nonneg

/-- A gauge boson is massless exactly if its generator annihilates the vacuum. -/
theorem gaugeMassForm_self_eq_zero_iff (S : 𝔤) : gaugeMassForm ρ φ₀ S S = 0 ↔ ρ S φ₀ = 0 := by
  rw [gaugeMassForm_apply, inner_self_eq_zero]

theorem ker_gaugeMassForm : LinearMap.ker (gaugeMassForm ρ φ₀) = LinearMap.ker (orbitMap ρ φ₀) := by
  ext S
  rw [LinearMap.mem_ker, LinearMap.mem_ker, orbitMap_apply]
  constructor
  · intro h
    rw [← gaugeMassForm_self_eq_zero_iff, h, LinearMap.zero_apply]
  · intro h
    ext T
    rw [gaugeMassForm_apply, h, inner_zero_left, LinearMap.zero_apply]

/-- **The number of massive gauge bosons**, the rank of the mass form, is the dimension of the
tangent space of the orbit of the vacuum. -/
theorem finrank_range_gaugeMassForm [FiniteDimensional ℝ 𝔤] :
    Module.finrank ℝ (LinearMap.range (gaugeMassForm ρ φ₀))
      = Module.finrank ℝ (LinearMap.range (orbitMap ρ φ₀)) := by
  have h1 := (gaugeMassForm ρ φ₀).finrank_range_add_finrank_ker
  have h2 := (orbitMap ρ φ₀).finrank_range_add_finrank_ker
  rw [ker_gaugeMassForm] at h1
  exact Nat.add_right_cancel (h1.trans h2.symm)

/-- Every broken generator gives a direction without energy cost: the tangent space of the orbit is
contained in the kernel of the Hessian. So the massive gauge bosons are at most as many as the
Goldstone directions. -/
theorem range_orbitMap_le_ker_hessian {V : E → ℝ} (hV : ContDiff ℝ 2 V)
    (hinv : ∀ S φ, fderiv ℝ V φ (ρ S φ) = 0) (hcrit : fderiv ℝ V φ₀ = 0) :
    LinearMap.range (orbitMap ρ φ₀)
      ≤ LinearMap.ker (fderiv ℝ (fderiv ℝ V) φ₀).toLinearMap := by
  rintro _ ⟨S, rfl⟩
  exact goldstone hV (ρ S) (hinv S) hcrit

end MassForm

end PhysicsMath.ParticlePhysics.Electroweak

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.ProductRule
public import PhysicsMath.Mathematics.VectorLaplacian

/-!
# Short waves: the eikonal and the transport equation

For the field `U = A e^{ikS}` with a real phase `S` the wave operator is
`(Δ + k²n²)U = e^{ikS}(k²(n² - |∇S|²)A + ik(2∇S·∇A + AΔS) + ΔA)`. If `S` solves the eikonal
equation `|∇S| = n` and `A` the transport equation `2∇S·∇A + AΔS = 0`, the error is `ΔA e^{ikS}`
and does not grow with `k`. The transport equation says that the current `|A|²∇S` has no
divergence: the intensity follows the rays.

## Physical assumptions
A monochromatic scalar wave in a medium with the index `n`, `(Δ + k²n²)U = 0` (an input that
describes the system; for light it neglects the coupling of the polarizations).

## Main results
- `wave_operator_mul_phase`: the identity
- `norm_wave_operator_of_eikonal_transport`: the error for solutions of both equations
- `sum_partialDeriv_normSq_mul`: the transport equation as the conservation of `|A|²∇S`

## References
- M. Born, E. Wolf, *Principles of Optics*, 7th ed., Cambridge University Press (1999)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics
open scoped Topology ComplexConjugate

namespace PhysicsMath.Optics.Rays

variable {d : ℕ} {A : (Fin d → ℝ) → ℂ} {S : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}

/-- The left side of the **transport equation** `2∇S·∇A + AΔS = 0`. -/
noncomputable def transport (S : (Fin d → ℝ) → ℝ) (A : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  2 * ∑ i, ((partialDeriv i S x : ℝ) : ℂ) * partialDeriv i A x + A x * ((vecLaplacian S x : ℝ) : ℂ)

private theorem partialDeriv_ofReal {f : (Fin d → ℝ) → ℝ} (hf : DifferentiableAt ℝ f x)
    (i : Fin d) : partialDeriv i (fun y => ((f y : ℝ) : ℂ)) x = ((partialDeriv i f x : ℝ) : ℂ) :=
  partialDeriv_clm_comp ofRealCLM hf i

private theorem partialDeriv_phaseFactor (k : ℝ) (hS : DifferentiableAt ℝ S x) (i : Fin d) :
    partialDeriv i (fun y => exp (I * k * S y)) x
      = exp (I * k * S x) * (I * k * ((partialDeriv i S x : ℝ) : ℂ)) := by
  have h := ((ofRealCLM.hasFDerivAt.comp x hS.hasFDerivAt).const_mul (I * k)).cexp
  refine (congrArg (· (Pi.single i 1)) h.fderiv).trans ?_
  simp [partialDeriv, mul_assoc]

/-- The second derivative of `A e^{ikS}`. -/
private theorem partialDeriv_partialDeriv_mul_phase (k : ℝ) (hA : ContDiffAt ℝ 2 A x)
    (hS : ContDiffAt ℝ 2 S x) (i : Fin d) :
    partialDeriv i (partialDeriv i fun y => A y * exp (I * k * S y)) x
      = exp (I * k * S x) * (partialDeriv i (partialDeriv i A) x
        + 2 * (I * k * ((partialDeriv i S x : ℝ) : ℂ)) * partialDeriv i A x
        + I * k * ((partialDeriv i (partialDeriv i S) x : ℝ) : ℂ) * A x
        + (I * k * ((partialDeriv i S x : ℝ) : ℂ)) ^ 2 * A x) := by
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 A y ∧ ContDiffAt ℝ 2 S y :=
    (hA.eventually (by simp)).and (hS.eventually (by simp))
  have hdA : DifferentiableAt ℝ (partialDeriv i A) x :=
    differentiableAt_partialDeriv_of_contDiffAt hA i
  have hdS : DifferentiableAt ℝ (partialDeriv i S) x :=
    differentiableAt_partialDeriv_of_contDiffAt hS i
  have hA1 : DifferentiableAt ℝ A x := hA.differentiableAt two_ne_zero
  have hS1 : DifferentiableAt ℝ S x := hS.differentiableAt two_ne_zero
  have hw : DifferentiableAt ℝ (fun y => exp (I * k * S y)) x :=
    (((ofRealCLM.differentiableAt).comp x hS1).const_mul (I * k)).cexp
  have hc : DifferentiableAt ℝ (fun y => ((partialDeriv i S y : ℝ) : ℂ)) x :=
    ofRealCLM.differentiableAt.comp x hdS
  have h1 : partialDeriv i (fun y => A y * exp (I * k * S y))
      =ᶠ[𝓝 x] fun y => (partialDeriv i A y + I * k * ((partialDeriv i S y : ℝ) : ℂ) * A y)
        * exp (I * k * S y) := by
    filter_upwards [hev] with y hy
    have a := hy.1.differentiableAt two_ne_zero
    have b := hy.2.differentiableAt two_ne_zero
    have w : DifferentiableAt ℝ (fun z => exp (I * k * S z)) y :=
      (((ofRealCLM.differentiableAt).comp y b).const_mul (I * k)).cexp
    rw [partialDeriv_mul a w, partialDeriv_phaseFactor k b]
    ring
  have hm : DifferentiableAt ℝ (fun y => I * k * ((partialDeriv i S y : ℝ) : ℂ) * A y) x :=
    (hc.const_mul (I * k)).mul hA1
  rw [partialDeriv_congr_of_eventuallyEq h1,
    partialDeriv_mul
      (f := fun y => partialDeriv i A y + I * k * ((partialDeriv i S y : ℝ) : ℂ) * A y)
      (hdA.add hm) hw, partialDeriv_phaseFactor k hS1, partialDeriv_add hdA hm,
    partialDeriv_mul (f := fun y => I * k * ((partialDeriv i S y : ℝ) : ℂ))
      (hc.const_mul (I * k)) hA1]
  have h2 : partialDeriv i (fun y => I * k * ((partialDeriv i S y : ℝ) : ℂ)) x
      = I * k * ((partialDeriv i (partialDeriv i S) x : ℝ) : ℂ) := by
    have h := (ofRealCLM.hasFDerivAt.comp x hdS.hasFDerivAt).const_mul (I * k)
    refine (congrArg (· (Pi.single i 1)) h.fderiv).trans ?_
    simp [partialDeriv]
  rw [h2]
  ring

/-- **The wave operator on `A e^{ikS}`**:
`(Δ + k²n²)(A e^{ikS}) = e^{ikS}(k²(n² - |∇S|²)A + ik(2∇S·∇A + AΔS) + ΔA)`. -/
theorem wave_operator_mul_phase (k n : ℝ) (hA : ContDiffAt ℝ 2 A x) (hS : ContDiffAt ℝ 2 S x) :
    vecLaplacian (fun y => A y * exp (I * k * S y)) x
        + (k : ℂ) ^ 2 * ((n : ℝ) : ℂ) ^ 2 * (A x * exp (I * k * S x))
      = exp (I * k * S x) * ((k : ℂ) ^ 2 * ((n ^ 2 - ∑ i, partialDeriv i S x ^ 2 : ℝ) : ℂ) * A x
        + I * k * transport S A x + vecLaplacian A x) := by
  have h : ∀ i, partialDeriv i (partialDeriv i fun y => A y * exp (I * k * S y)) x
      = exp (I * k * S x) * partialDeriv i (partialDeriv i A) x
        + exp (I * k * S x) * (2 * I * k) * (((partialDeriv i S x : ℝ) : ℂ) * partialDeriv i A x)
        + exp (I * k * S x) * (I * k * A x) * ((partialDeriv i (partialDeriv i S) x : ℝ) : ℂ)
        - exp (I * k * S x) * ((k : ℂ) ^ 2 * A x) * (((partialDeriv i S x : ℝ) : ℂ)) ^ 2 := by
    intro i
    rw [partialDeriv_partialDeriv_mul_phase k hA hS]
    linear_combination (exp (I * k * S x) * (k : ℂ) ^ 2 * ((partialDeriv i S x : ℝ) : ℂ) ^ 2 * A x)
      * I_sq
  simp only [transport, vecLaplacian, h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  push_cast
  ring

/-- **For solutions of the eikonal and the transport equation the error does not grow with `k`**:
`‖(Δ + k²n²)(A e^{ikS})‖ = ‖ΔA‖`. -/
theorem norm_wave_operator_of_eikonal_transport (k : ℝ) {n : ℝ} (hA : ContDiffAt ℝ 2 A x)
    (hS : ContDiffAt ℝ 2 S x) (he : ∑ i, partialDeriv i S x ^ 2 = n ^ 2)
    (ht : transport S A x = 0) :
    ‖vecLaplacian (fun y => A y * exp (I * k * S y)) x
        + (k : ℂ) ^ 2 * ((n : ℝ) : ℂ) ^ 2 * (A x * exp (I * k * S x))‖ = ‖vecLaplacian A x‖ := by
  rw [wave_operator_mul_phase k n hA hS, he, sub_self, ht]
  simp [norm_exp]

/-- `∇·(|A|²∇S) = Re(Ā (2∇S·∇A + AΔS))`: the transport equation is the conservation of the current
`|A|²∇S`. -/
theorem sum_partialDeriv_normSq_mul (hA : DifferentiableAt ℝ A x) (hS : ContDiffAt ℝ 2 S x) :
    ∑ i, partialDeriv i (fun y => normSq (A y) * partialDeriv i S y) x
      = (conj (A x) * transport S A x).re := by
  have h : ∀ i, partialDeriv i (fun y => normSq (A y) * partialDeriv i S y) x
      = 2 * ((A x).re * (partialDeriv i A x).re + (A x).im * (partialDeriv i A x).im)
          * partialDeriv i S x + normSq (A x) * partialDeriv i (partialDeriv i S) x := by
    intro i
    have hre := reCLM.hasFDerivAt.comp x hA.hasFDerivAt
    have him := imCLM.hasFDerivAt.comp x hA.hasFDerivAt
    have hdS := (differentiableAt_partialDeriv_of_contDiffAt hS i).hasFDerivAt
    have h := ((hre.mul hre).add (him.mul him)).mul hdS
    have e : (fun y => normSq (A y) * partialDeriv i S y)
        =ᶠ[𝓝 x] ((reCLM ∘ A) * (reCLM ∘ A) + (imCLM ∘ A) * (imCLM ∘ A)) * partialDeriv i S :=
      Filter.Eventually.of_forall fun y => by simp [normSq_apply]
    rw [partialDeriv_congr_of_eventuallyEq e]
    refine (congrArg (· (Pi.single i 1)) h.fderiv).trans ?_
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, reCLM_apply, imCLM_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      partialDeriv, normSq_apply]
    ring
  simp only [h, transport, vecLaplacian, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [mul_add, add_re, ← mul_assoc, ← mul_assoc, ← normSq_eq_conj_mul_self, re_ofReal_mul,
    ofReal_re, Finset.mul_sum (a := conj (A x) * 2), re_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat]
  ring

end PhysicsMath.Optics.Rays

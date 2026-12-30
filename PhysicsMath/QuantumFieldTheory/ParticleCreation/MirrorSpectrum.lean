module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import PhysicsMath.Mathematics.GammaModulus
public import PhysicsMath.QuantumFieldTheory.ParticleCreation.MovingMirror

/-!
# The thermal spectrum of an accelerating mirror

For the trajectory `p(u) = v₀ - A e^(-κu)` the outgoing modes `e^(-iω'p(u))/√(4πω')` are
superpositions of the plane waves `e^(∓iωu)/√(4πω)`. The coefficients are, up to the factor
`√(ω/ω')/(2π)`, the integrals `∫ e^(iωu) e^(∓iω'p(u)) du`, which do not converge absolutely. Here
they are **defined** as the limit `δ, ε → 0⁺` of the integrals with the damping
`e^(-δu - ε e^(-κu))`, which acts at both ends. The values are Gamma functions, and

`|β_(ωω')|² = e^(-2πω/κ) |α_(ωω')|² = (1/(2πκω')) / (e^(2πω/κ) - 1)`:

the Planck spectrum at the temperature `T = κ/(2π)`.

## Physical assumptions
As in `MovingMirror.lean`: a free massless field in two dimensions, a given trajectory of the
mirror, and the state without incoming particles. The exponential trajectory is taken for all `u`.
Units `ħ = c = 1`.

## Main definitions
- `dampedMirrorIntegral`, `mirrorAlpha`, `mirrorBeta`

## Main results
- `integrable_dampedMirrorIntegral`, `dampedMirrorIntegral_eq`
- `tendsto_mirrorAlpha`, `tendsto_mirrorBeta`
- `norm_sq_mirrorBeta`, `norm_sq_mirrorBeta_eq_mul_alpha`, `norm_sq_mirrorAlpha_sub_beta`

## Not covered
Wave packets and the number of particles in one of them (the factor `1/(κω')` is the density of
the continuum, its integral over `ω'` diverges like the time for which the mirror radiates), and
trajectories that are exponential only at late times.

## References
- P. C. W. Davies, S. A. Fulling, *Radiation from moving mirrors and from black holes*,
  Proc. R. Soc. Lond. A 356, 237 (1977)
- S. W. Hawking, *Particle creation by black holes*, Commun. Math. Phys. 43, 199 (1975)
-/

@[expose] public section

open Complex Filter Set MeasureTheory PhysicsMath.Mathematics
open scoped ComplexConjugate Topology

namespace PhysicsMath.QuantumFieldTheory.ParticleCreation

/-- `∫ e^(iωu - ik p(u)) e^(-δu - ε e^(-κu)) du` for the exponential trajectory `p`. -/
noncomputable def dampedMirrorIntegral (κ A v₀ k ω δ ε : ℝ) : ℂ :=
  ∫ u : ℝ, cexp (I * ω * u - I * k * exponentialTrajectory κ A v₀ u)
    * Real.exp (-(δ * u) - ε * Real.exp (-(κ * u)))

/-- The value `e^(-ikv₀) A^(-s) Γ(s) w^(-s)/κ` of the damped integral. -/
private noncomputable def dampedValue (κ A v₀ k : ℝ) (s w : ℂ) : ℂ :=
  cexp (-(I * k * v₀)) * (A : ℂ) ^ (-s) / κ * (Gamma s * w ^ (-s))

private theorem dampedMirrorIntegral_spec {κ A δ ε : ℝ} (hκ : 0 < κ) (hA : 0 < A) (hδ : 0 < δ)
    (hε : 0 < ε) (v₀ k ω : ℝ) :
    dampedMirrorIntegral κ A v₀ k ω δ ε
      = dampedValue κ A v₀ k ((δ - I * ω) / κ) (ε / A - I * k) ∧
    Integrable fun u : ℝ => cexp (I * ω * u - I * k * exponentialTrajectory κ A v₀ u)
      * Real.exp (-(δ * u) - ε * Real.exp (-(κ * u))) := by
  set s : ℂ := (δ - I * ω) / κ with hs
  set w : ℂ := ε / A - I * k with hw
  have hsre : 0 < s.re := by
    rw [hs, div_ofReal_re]
    simpa using div_pos hδ hκ
  have hwre : 0 < w.re := by
    rw [hw, sub_re, div_ofReal_re]
    simpa using div_pos hε hA
  set f : ℝ → ℝ := fun u => A * Real.exp (-(κ * u)) with hf
  have hfpos : ∀ u, 0 < f u := fun u => mul_pos hA (Real.exp_pos _)
  have hfd : ∀ u ∈ univ, HasDerivWithinAt f (-(κ * f u)) univ u := fun u _ => by
    refine ((((hasDerivAt_id u).const_mul κ).fun_neg.exp.const_mul A).congr_deriv ?_
      ).hasDerivWithinAt
    simp only [hf, id_eq]
    ring
  have hinj : InjOn f univ := fun a _ b _ h => by
    have h1 := Real.exp_injective (mul_left_cancel₀ hA.ne' h)
    exact mul_left_cancel₀ hκ.ne' (neg_injective h1)
  have himg : f '' univ = Ioi 0 := by
    rw [image_univ]
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact hfpos u
    · intro (hx : 0 < x)
      refine ⟨-(Real.log (x / A) / κ), ?_⟩
      have e : -(κ * -(Real.log (x / A) / κ)) = Real.log (x / A) := by
        field_simp
      simp only [hf, e]
      rw [Real.exp_log (div_pos hx hA), mul_div_cancel₀ _ hA.ne']
  set g : ℝ → ℂ := fun x => (x : ℂ) ^ (s - 1) * cexp (-(w * x)) with hg
  set C : ℂ := cexp (-(I * k * v₀)) * (A : ℂ) ^ (-s) / κ with hC
  have hpoint : ∀ u : ℝ, cexp (I * ω * u - I * k * exponentialTrajectory κ A v₀ u)
      * Real.exp (-(δ * u) - ε * Real.exp (-(κ * u)))
      = C * (|-(κ * f u)| • g (f u)) := by
    intro u
    have habs : |-(κ * f u)| = κ * f u := by
      rw [abs_neg, abs_of_pos (mul_pos hκ (hfpos u))]
    have hfC : (f u : ℂ) ≠ 0 := ofReal_ne_zero.2 (hfpos u).ne'
    have hAC : (A : ℂ) ≠ 0 := ofReal_ne_zero.2 hA.ne'
    have hpow : (A : ℂ) ^ (-s) * (f u : ℂ) ^ s = cexp (-(s * (κ * u))) := by
      have hlog : Real.log (f u) = Real.log A + -(κ * u) := by
        rw [hf]
        simp only
        rw [Real.log_mul hA.ne' (Real.exp_ne_zero _), Real.log_exp]
      rw [cpow_def_of_ne_zero hAC, cpow_def_of_ne_zero hfC, ← Complex.exp_add,
        ← ofReal_log hA.le, ← ofReal_log (hfpos u).le, hlog]
      push_cast
      ring_nf
    have hsplit : (f u : ℂ) ^ (s - 1) = (f u : ℂ) ^ s / f u := by
      rw [cpow_sub _ _ hfC, cpow_one]
    have hR : C * (|-(κ * f u)| • g (f u))
        = cexp (-(I * k * v₀)) * ((A : ℂ) ^ (-s) * (f u : ℂ) ^ s) * cexp (-(w * f u)) := by
      have hκC : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
      rw [habs, hC, hg, real_smul]
      simp only [hsplit]
      push_cast
      field_simp
    rw [hR, hpow, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hκC : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
    have hAC' : (A : ℂ) ≠ 0 := hAC
    have e1 : s * (κ * u) = (δ - I * ω) * u := by
      rw [hs]
      field_simp
    have e2 : w * f u = ε * Real.exp (-(κ * u)) - I * k * (A * Real.exp (-(κ * u))) := by
      rw [hw, hf]
      push_cast
      field_simp
    rw [e1, e2, exponentialTrajectory]
    push_cast
    ring
  have hgint : ∫ x in Ioi (0 : ℝ), g x = Gamma s * w ^ (-s) :=
    integral_cpow_mul_exp_neg_complex hsre hwre
  have hw0 : w ≠ 0 := fun h => by
    rw [h, zero_re] at hwre
    exact hwre.false
  have hgi : IntegrableOn g (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hgint]
    refine mul_ne_zero (Gamma_ne_zero_of_re_pos hsre) ?_
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => hw0 h.1
  have hcomp : IntegrableOn (fun u => |-(κ * f u)| • g (f u)) univ := by
    rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hfd hinj, himg]
    exact hgi
  rw [integrableOn_univ] at hcomp
  constructor
  · rw [dampedMirrorIntegral, integral_congr_ae (Eventually.of_forall hpoint), integral_const_mul,
      dampedValue, ← hC, ← hgint, ← himg,
      integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hfd hinj, setIntegral_univ]
  · exact (hcomp.const_mul C).congr (Eventually.of_forall fun u => (hpoint u).symm)

/-- With damping the integral converges absolutely. -/
theorem integrable_dampedMirrorIntegral {κ A δ ε : ℝ} (hκ : 0 < κ) (hA : 0 < A) (hδ : 0 < δ)
    (hε : 0 < ε) (v₀ k ω : ℝ) :
    Integrable fun u : ℝ => cexp (I * ω * u - I * k * exponentialTrajectory κ A v₀ u)
      * Real.exp (-(δ * u) - ε * Real.exp (-(κ * u))) :=
  (dampedMirrorIntegral_spec hκ hA hδ hε v₀ k ω).2

/-- **The damped integral** is `e^(-ikv₀) A^(-s) Γ(s) (ε/A - ik)^(-s)/κ` with `s = (δ - iω)/κ`. -/
theorem dampedMirrorIntegral_eq {κ A δ ε : ℝ} (hκ : 0 < κ) (hA : 0 < A) (hδ : 0 < δ)
    (hε : 0 < ε) (v₀ k ω : ℝ) :
    dampedMirrorIntegral κ A v₀ k ω δ ε
      = cexp (-(I * k * v₀)) * (A : ℂ) ^ (-((δ - I * ω) / κ)) / κ
        * (Gamma ((δ - I * ω) / κ) * (ε / A - I * k) ^ (-((δ - I * ω) / κ))) :=
  (dampedMirrorIntegral_spec hκ hA hδ hε v₀ k ω).1

/-- The limit of the damped integrals. -/
private theorem tendsto_dampedMirrorIntegral {κ A k ω : ℝ} (hκ : 0 < κ) (hA : 0 < A)
    (hk : k ≠ 0) (hω : ω ≠ 0) (v₀ : ℝ) :
    Tendsto (fun d : ℝ × ℝ => dampedMirrorIntegral κ A v₀ k ω d.1 d.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 (dampedValue κ A v₀ k (-(I * ω) / κ) (-(I * k)))) := by
  set s : ℝ × ℝ → ℂ := fun d => (d.1 - I * ω) / κ with hs
  set w : ℝ × ℝ → ℂ := fun d => d.2 / A - I * k with hw
  have hs0 : s 0 = -(I * ω) / κ := by simp [hs]
  have hw0 : w 0 = -(I * k) := by simp [hw]
  have hsc : Continuous s := by
    rw [hs]
    fun_prop
  have hwc : Continuous w := by
    rw [hw]
    fun_prop
  have hΓ : ContinuousAt (fun d => Gamma (s d)) 0 := by
    refine ContinuousAt.comp (g := Gamma) ?_ hsc.continuousAt
    refine (differentiableAt_Gamma _ fun n h => ?_).continuousAt
    have him := congrArg im h
    rw [hs0, div_ofReal_im] at him
    simp only [neg_im, mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add,
      natCast_im, neg_zero, div_eq_zero_iff, neg_eq_zero] at him
    exact him.elim hω hκ.ne'
  have hApow : ContinuousAt (fun d => (A : ℂ) ^ (-s d)) 0 :=
    (hsc.neg.const_cpow (Or.inl (ofReal_ne_zero.2 hA.ne'))).continuousAt
  have hwpow : ContinuousAt (fun d => w d ^ (-s d)) 0 := by
    refine hwc.continuousAt.cpow hsc.neg.continuousAt (mem_slitPlane_iff.2 (Or.inr ?_))
    simpa [hw0] using hk
  have h : ContinuousAt (fun d => dampedValue κ A v₀ k (s d) (w d)) 0 :=
    ((continuousAt_const.mul hApow).div_const _).mul (hΓ.mul hwpow)
  have h2 := h.tendsto
  rw [hs0, hw0] at h2
  have hle : 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ × ℝ) := by
    rw [← Prod.mk_zero_zero, nhds_prod_eq]
    exact prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
  refine (h2.mono_left hle).congr' ?_
  filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with d hd
  exact (dampedMirrorIntegral_spec hκ hA hd.1 hd.2 v₀ k ω).1.symm

/-- `|Γ(-iy)|² = π/(y sinh(πy))`. -/
private theorem norm_Gamma_neg_I_mul_sq {y : ℝ} (hy : y ≠ 0) :
    ‖Gamma (-(y * I))‖ ^ 2 = Real.pi / (y * Real.sinh (Real.pi * y)) := by
  have hyI : -((y : ℂ) * I) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (ofReal_ne_zero.2 hy) I_ne_zero)
  have h := norm_Gamma_one_add_mul_I_sq (neg_ne_zero.2 hy)
  rw [ofReal_neg, neg_mul, add_comm, Gamma_add_one _ hyI, norm_mul, norm_neg, norm_mul, norm_I,
    mul_one, norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_neg, Real.sinh_neg,
    neg_div_neg_eq] at h
  have hsinh : Real.sinh (Real.pi * y) ≠ 0 := by
    rw [Real.sinh_ne_zero]
    exact mul_ne_zero Real.pi_ne_zero hy
  refine mul_left_cancel₀ (pow_ne_zero 2 hy) (h.trans ?_)
  field_simp

/-- The square of the modulus of the limit. -/
private theorem norm_sq_dampedValue {κ A k ω : ℝ} (hκ : 0 < κ) (hA : 0 < A) (hω : ω ≠ 0)
    (v₀ : ℝ) :
    ‖dampedValue κ A v₀ k (-(I * ω) / κ) (-(I * k))‖ ^ 2
      = Real.exp (-(2 * (ω / κ) * arg (-(I * k)))) * (Real.pi / (ω / κ
        * Real.sinh (Real.pi * (ω / κ)))) / κ ^ 2 ∨ k = 0 := by
  by_cases hk : k = 0
  · exact Or.inr hk
  left
  have es : -(I * ω) / κ = -(((ω / κ : ℝ) : ℂ) * I) := by
    push_cast
    ring
  have hz : -(I * k) ≠ 0 := neg_ne_zero.2 (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hk))
  have h1 : ‖cexp (-(I * k * v₀))‖ = 1 := by
    have e : -(I * k * v₀) = ((-(k * v₀) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [e, norm_exp_ofReal_mul_I]
  have h2 : ‖(A : ℂ) ^ (-(-(((ω / κ : ℝ) : ℂ) * I)))‖ = 1 := by
    rw [neg_neg, norm_cpow_eq_rpow_re_of_pos hA, re_ofReal_mul, I_re, mul_zero, Real.rpow_zero]
  have h3 : ‖(-(I * k)) ^ (-(-(((ω / κ : ℝ) : ℂ) * I)))‖
      = Real.exp (-(ω / κ * arg (-(I * k)))) := by
    rw [neg_neg, cpow_def_of_ne_zero hz, norm_exp]
    congr 1
    rw [mul_re, log_re, log_im, mul_re, mul_im]
    simp only [ofReal_re, ofReal_im, I_re, I_im]
    ring
  have h4 : Real.exp (-(ω / κ * arg (-(I * k)))) ^ 2
      = Real.exp (-(2 * (ω / κ) * arg (-(I * k)))) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [dampedValue, es, norm_mul, norm_div, norm_mul, norm_mul, h1, h2, h3, norm_real,
    Real.norm_of_nonneg hκ.le, mul_pow, mul_pow, div_pow,
    norm_Gamma_neg_I_mul_sq (div_ne_zero hω hκ.ne'), h4]
  ring

/-- The coefficient `α_(ωω')`: `√(ω/ω')/(2π)` times `∫ e^(iωu) e^(-iω'p(u)) du`, as the limit of
the damped integrals. -/
noncomputable def mirrorAlpha (κ A v₀ ω ω' : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) fun d =>
    (√(ω / ω') / (2 * Real.pi) : ℝ) * dampedMirrorIntegral κ A v₀ ω' ω d.1 d.2

/-- The coefficient `β_(ωω')`: `√(ω/ω')/(2π)` times `∫ e^(iωu) e^(iω'p(u)) du`, as the limit of
the damped integrals. -/
noncomputable def mirrorBeta (κ A v₀ ω ω' : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) fun d =>
    (√(ω / ω') / (2 * Real.pi) : ℝ) * dampedMirrorIntegral κ A v₀ (-ω') ω d.1 d.2

variable {κ A ω ω' : ℝ}

private theorem coefficient_spec (hκ : 0 < κ) (hA : 0 < A) (hω : 0 < ω) (hω' : 0 < ω')
    (v₀ : ℝ) {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun d : ℝ × ℝ => ((√(ω / ω') / (2 * Real.pi) : ℝ) : ℂ)
        * dampedMirrorIntegral κ A v₀ k ω d.1 d.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 ((√(ω / ω') / (2 * Real.pi) : ℝ)
        * dampedValue κ A v₀ k (-(I * ω) / κ) (-(I * k)))) ∧
    ‖((√(ω / ω') / (2 * Real.pi) : ℝ) : ℂ) * dampedValue κ A v₀ k (-(I * ω) / κ) (-(I * k))‖ ^ 2
      = Real.exp (-(2 * (ω / κ) * arg (-(I * k))))
        / (4 * Real.pi * κ * ω' * Real.sinh (Real.pi * (ω / κ))) := by
  refine ⟨(tendsto_dampedMirrorIntegral hκ hA hk hω.ne' v₀).const_mul _, ?_⟩
  have h := (norm_sq_dampedValue (k := k) hκ hA hω.ne' v₀).resolve_right hk
  rw [norm_mul, mul_pow, h, norm_real, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (div_nonneg hω.le hω'.le)]
  have hsinh : Real.sinh (Real.pi * (ω / κ)) ≠ 0 := by
    rw [Real.sinh_ne_zero]
    exact mul_ne_zero Real.pi_ne_zero (div_ne_zero hω.ne' hκ.ne')
  have := Real.pi_ne_zero
  have := hκ.ne'
  have := hω.ne'
  have := hω'.ne'
  generalize Real.sinh (Real.pi * (ω / κ)) = S at hsinh ⊢
  generalize Real.exp (-(2 * (ω / κ) * arg (-(I * k)))) = E
  field_simp
  ring

/-- The damped integrals converge to `α`. -/
theorem tendsto_mirrorAlpha (hκ : 0 < κ) (hA : 0 < A) (hω : 0 < ω) (hω' : 0 < ω') (v₀ : ℝ) :
    Tendsto (fun d : ℝ × ℝ => ((√(ω / ω') / (2 * Real.pi) : ℝ) : ℂ)
        * dampedMirrorIntegral κ A v₀ ω' ω d.1 d.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 (mirrorAlpha κ A v₀ ω ω')) :=
  tendsto_nhds_limUnder ⟨_, (coefficient_spec hκ hA hω hω' v₀ hω'.ne').1⟩

/-- The damped integrals converge to `β`. -/
theorem tendsto_mirrorBeta (hκ : 0 < κ) (hA : 0 < A) (hω : 0 < ω) (hω' : 0 < ω') (v₀ : ℝ) :
    Tendsto (fun d : ℝ × ℝ => ((√(ω / ω') / (2 * Real.pi) : ℝ) : ℂ)
        * dampedMirrorIntegral κ A v₀ (-ω') ω d.1 d.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 (mirrorBeta κ A v₀ ω ω')) :=
  tendsto_nhds_limUnder ⟨_, (coefficient_spec hκ hA hω hω' v₀ (neg_ne_zero.2 hω'.ne')).1⟩

private theorem norm_sq_mirrorAlpha (hκ : 0 < κ) (hA : 0 < A) (hω : 0 < ω) (hω' : 0 < ω')
    (v₀ : ℝ) :
    ‖mirrorAlpha κ A v₀ ω ω'‖ ^ 2 = Real.exp (Real.pi * (ω / κ))
      / (4 * Real.pi * κ * ω' * Real.sinh (Real.pi * (ω / κ))) := by
  have h := coefficient_spec hκ hA hω hω' v₀ hω'.ne'
  have harg : arg (-(I * ω')) = -(Real.pi / 2) := by
    rw [arg_eq_neg_pi_div_two_iff]
    simpa using hω'
  rw [tendsto_nhds_unique (tendsto_mirrorAlpha hκ hA hω hω' v₀) h.1, h.2, harg]
  congr 2
  ring

/-- **The spectrum**: `|β_(ωω')|² = (1/(2πκω')) / (e^(2πω/κ) - 1)`, the Planck distribution at the
temperature `κ/(2π)`. -/
theorem norm_sq_mirrorBeta (hκ : 0 < κ) (hA : 0 < A) (hω : 0 < ω) (hω' : 0 < ω') (v₀ : ℝ) :
    ‖mirrorBeta κ A v₀ ω ω'‖ ^ 2
      = (2 * Real.pi * κ * ω')⁻¹ * (Real.exp (ω / (κ / (2 * Real.pi))) - 1)⁻¹ := by
  have h := coefficient_spec hκ hA hω hω' v₀ (neg_ne_zero.2 hω'.ne')
  have harg : arg (-(I * (-ω' : ℝ))) = Real.pi / 2 := by
    rw [arg_eq_pi_div_two_iff]
    simpa using hω'
  rw [tendsto_nhds_unique (tendsto_mirrorBeta hκ hA hω hω' v₀) h.1, h.2, harg]
  set y := Real.pi * (ω / κ) with hy
  have hy0 : 0 < y := mul_pos Real.pi_pos (div_pos hω hκ)
  have e1 : -(2 * (ω / κ) * (Real.pi / 2)) = -y := by
    rw [hy]
    ring
  have e2 : ω / (κ / (2 * Real.pi)) = y + y := by
    rw [hy]
    field_simp
    ring
  rw [e1, e2, Real.exp_add, Real.sinh_eq, Real.exp_neg]
  have h1 : 1 < Real.exp y := Real.one_lt_exp_iff.2 hy0
  have h2 : Real.exp y * Real.exp y - 1 ≠ 0 := (sub_pos.2 (one_lt_mul h1.le h1)).ne'
  have h3 : Real.exp y ≠ 0 := Real.exp_ne_zero y
  generalize Real.exp y = E at h1 h2 h3 ⊢
  have := Real.pi_ne_zero
  have := hκ.ne'
  have := hω'.ne'
  field_simp
  ring

/-- `|β/α|² = e^(-2πω/κ)`. -/
theorem norm_sq_mirrorBeta_eq_mul_alpha (hκ : 0 < κ) (hA : 0 < A) (hω : 0 < ω) (hω' : 0 < ω')
    (v₀ : ℝ) :
    ‖mirrorBeta κ A v₀ ω ω'‖ ^ 2
      = Real.exp (-(2 * Real.pi * ω / κ)) * ‖mirrorAlpha κ A v₀ ω ω'‖ ^ 2 := by
  have h := coefficient_spec hκ hA hω hω' v₀ (neg_ne_zero.2 hω'.ne')
  have harg : arg (-(I * (-ω' : ℝ))) = Real.pi / 2 := by
    rw [arg_eq_pi_div_two_iff]
    simpa using hω'
  rw [tendsto_nhds_unique (tendsto_mirrorBeta hκ hA hω hω' v₀) h.1, h.2, harg,
    norm_sq_mirrorAlpha hκ hA hω hω' v₀, mul_div_assoc' (Real.exp _), ← Real.exp_add]
  congr 2
  ring

/-- `|α_(ωω')|² - |β_(ωω')|² = 1/(2πκω')`. -/
theorem norm_sq_mirrorAlpha_sub_beta (hκ : 0 < κ) (hA : 0 < A) (hω : 0 < ω) (hω' : 0 < ω')
    (v₀ : ℝ) :
    ‖mirrorAlpha κ A v₀ ω ω'‖ ^ 2 - ‖mirrorBeta κ A v₀ ω ω'‖ ^ 2
      = (2 * Real.pi * κ * ω')⁻¹ := by
  have h := norm_sq_mirrorBeta_eq_mul_alpha hκ hA hω hω' v₀
  have hb := norm_sq_mirrorBeta hκ hA hω hω' v₀
  have e : ω / (κ / (2 * Real.pi)) = 2 * Real.pi * ω / κ := by
    field_simp
  rw [e] at hb
  have h1 : 1 < Real.exp (2 * Real.pi * ω / κ) :=
    Real.one_lt_exp_iff.2 (div_pos (mul_pos Real.two_pi_pos hω) hκ)
  have h2 := (sub_pos.2 h1).ne'
  have h3 := Real.exp_ne_zero (2 * Real.pi * ω / κ)
  rw [Real.exp_neg] at h
  have ha : ‖mirrorAlpha κ A v₀ ω ω'‖ ^ 2
      = Real.exp (2 * Real.pi * ω / κ) * ‖mirrorBeta κ A v₀ ω ω'‖ ^ 2 := by
    rw [h, mul_inv_cancel_left₀ h3]
  rw [ha, hb]
  generalize Real.exp (2 * Real.pi * ω / κ) = E at h2 ⊢
  have := Real.pi_ne_zero
  have := hκ.ne'
  have := hω'.ne'
  field_simp

end PhysicsMath.QuantumFieldTheory.ParticleCreation

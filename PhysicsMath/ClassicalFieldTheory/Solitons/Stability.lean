module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import PhysicsMath.ClassicalFieldTheory.Solitons.ScalarField
public import PhysicsMath.Mathematics.CompactParametricDeriv

/-!
# Stability of kinks

The energy of a static field changes under `φ₀ → φ₀ + s f`, with `f` of compact support, in second
order by the **second variation** `∫ (f'² + U''(φ₀) f²)`. For a kink with `φ₀' = W'(φ₀)` and the
potential `U = W'²/2` one has `U''(φ₀) = w² + w'` with `w = W''(φ₀)`, so the second variation is
`∫ (f' - w f)²`: the kink is stable. The derivative `φ₀'` is a solution of the linearized equation
`-f'' + U''(φ₀) f = 0`: the kink can be moved without energy.

## Physical assumptions
The field equation and the energy of `ScalarField.lean` are inputs that describe the system.

## Main definitions
- `secondVariation U φ₀ f`
- `energyChange U φ₀ f s`: the change of the energy under `φ₀ → φ₀ + s f`

## Main results
- `IsStaticSolution.hasDerivAt_energyChange`, `hasDerivAt_deriv_energyChange`: a static solution is
  stationary, and `secondVariation` is the second derivative of the energy
- `secondVariation_eq_integral_sq`, `secondVariation_nonneg`: stability
- `IsStaticSolution.zeroMode`: translations cost no energy

## Not covered
Stability under perturbations that do not have compact support, and the nonlinear (orbital)
stability of the kink.

## References
- R. F. Dashen, B. Hasslacher, A. Neveu, *Nonperturbative methods and extended-hadron models in
  field theory. II. Two-dimensional models and extended hadrons*, Phys. Rev. D **10**, 4130 (1974)
-/

@[expose] public section

open Real Set Filter MeasureTheory PhysicsMath.Mathematics
open scoped Topology ContDiff

namespace PhysicsMath.ClassicalFieldTheory.Solitons

variable {U W φ₀ f : ℝ → ℝ}

/-- The **second variation** `∫ (f'² + U''(φ₀) f²)` of the energy at `φ₀`. -/
noncomputable def secondVariation (U φ₀ f : ℝ → ℝ) : ℝ :=
  ∫ x, (deriv f x ^ 2 + deriv (deriv U) (φ₀ x) * f x ^ 2)

/-- The change of the energy of the field at rest under `φ₀ → φ₀ + s f`. -/
noncomputable def energyChange (U φ₀ f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x, (energyDensity U (fun y => φ₀ y + s * f y) 0 x - energyDensity U φ₀ 0 x)

private theorem integrable_of_eq_zero_off {g : ℝ → ℝ} (hf : HasCompactSupport f)
    (hg : Continuous g) (h : ∀ x ∉ tsupport f, g x = 0) : Integrable g :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.intro hf h)

private theorem deriv_eq_zero_off {x : ℝ} (hx : x ∉ tsupport f) : deriv f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_deriv_subset h)

/-- The first derivative of the energy under `φ₀ → φ₀ + s f`, for all `s`. -/
private theorem hasDerivAt_energyChange_aux (hU : ContDiff ℝ 2 U) (hφ : ContDiff ℝ 1 φ₀)
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (s : ℝ) :
    HasDerivAt (energyChange U φ₀ f)
      ((∫ x, deriv φ₀ x * deriv f x) + s * (∫ x, deriv f x ^ 2)
        + ∫ x, deriv U (φ₀ x + s * f x) * f x) s := by
  have hcf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hcφ' : Continuous (deriv φ₀) := hφ.continuous_deriv le_rfl
  have hcf := hf.continuous
  have hcφ := hφ.continuous
  have hU' : ContDiff ℝ 1 (deriv U) := hU.deriv'
  set F : ℝ × ℝ → ℝ := fun p => U (φ₀ p.2 + p.1 * f p.2) - U (φ₀ p.2) with hF
  have hFc : ContDiff ℝ 1 F :=
    ((hU.of_le one_le_two).comp ((hφ.comp contDiff_snd).add
      (contDiff_fst.mul (hf.comp contDiff_snd)))).sub
      ((hU.of_le one_le_two).comp (hφ.comp contDiff_snd))
  have hF0 : ∀ r : ℝ, ∀ x ∉ tsupport f, F (r, x) = 0 := fun r x hx => by
    simp [hF, image_eq_zero_of_notMem_tsupport hx]
  have hd : ∀ x, fderiv ℝ F (s, x) (1, 0) = deriv U (φ₀ x + s * f x) * f x := by
    intro x
    have h1 : HasDerivAt (fun r => F (r, x)) (fderiv ℝ F (s, x) (1, 0)) s :=
      (hFc.differentiable one_ne_zero (s, x)).hasFDerivAt.comp_hasDerivAt
        (f := fun r => (r, x)) s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
    have h2 : HasDerivAt (fun r => F (r, x)) (deriv U (φ₀ x + s * f x) * f x) s := by
      have h3 : HasDerivAt (fun r => φ₀ x + r * f x) (f x) s := by
        simpa using ((hasDerivAt_id s).mul_const (f x)).const_add (φ₀ x)
      simp only [hF]
      exact ((hU.differentiable two_ne_zero _).hasDerivAt.comp s h3).sub_const (U (φ₀ x))
    exact h1.unique h2
  have hI := hasDerivAt_integral_prod (μ := volume) hFc hs.isCompact (t := s) (δ := 1)
    one_pos fun r _ x hx => hF0 r x hx
  simp only [hd] at hI
  have i1 : Integrable fun x => deriv φ₀ x * deriv f x :=
    integrable_of_eq_zero_off hs (hcφ'.mul hcf') fun x hx => by
      rw [deriv_eq_zero_off hx, mul_zero]
  have i2 : Integrable fun x => deriv f x ^ 2 :=
    integrable_of_eq_zero_off hs (hcf'.pow 2) fun x hx => by
      rw [deriv_eq_zero_off hx, zero_pow two_ne_zero]
  have i3 : ∀ r : ℝ, Integrable fun x => F (r, x) := fun r =>
    integrable_of_eq_zero_off hs (hFc.continuous.comp (continuous_const.prodMk continuous_id))
      (hF0 r)
  have heq : energyChange U φ₀ f = fun r => r * (∫ x, deriv φ₀ x * deriv f x)
      + r ^ 2 / 2 * (∫ x, deriv f x ^ 2) + ∫ x, F (r, x) := by
    funext r
    have hpt : ∀ x, energyDensity U (fun y => φ₀ y + r * f y) 0 x - energyDensity U φ₀ 0 x
        = r * (deriv φ₀ x * deriv f x) + r ^ 2 / 2 * deriv f x ^ 2 + F (r, x) := by
      intro x
      have h1 : deriv (fun y => φ₀ y + r * f y) x = deriv φ₀ x + r * deriv f x :=
        ((hφ.differentiable one_ne_zero x).hasDerivAt.add
          ((hf.differentiable one_ne_zero x).hasDerivAt.const_mul r)).deriv
      simp only [energyDensity, h1, hF, Pi.zero_apply]
      ring
    have j1 := i1.const_mul r
    have j2 := i2.const_mul (r ^ 2 / 2)
    have j3 : Integrable fun x => r * (deriv φ₀ x * deriv f x) + r ^ 2 / 2 * deriv f x ^ 2 :=
      j1.add j2
    simp only [energyChange, hpt]
    rw [integral_add j3 (i3 r), integral_add j1 j2, integral_const_mul, integral_const_mul]
  rw [heq]
  refine ((((hasDerivAt_id s).mul_const _).add
    (((hasDerivAt_pow 2 s).div_const 2).mul_const _)).add hI).congr_deriv ?_
  push_cast
  ring

/-- **A static solution is a stationary point of the energy**. -/
theorem IsStaticSolution.hasDerivAt_energyChange (h : IsStaticSolution U φ₀)
    (hU : ContDiff ℝ 2 U) (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    HasDerivAt (energyChange U φ₀ f) 0 0 := by
  have hφ : ContDiff ℝ 1 φ₀ := h.contDiff.of_le one_le_two
  refine (hasDerivAt_energyChange_aux hU hφ hf hs 0).congr_deriv ?_
  simp only [zero_mul, add_zero]
  have hcf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hcφ' : ContDiff ℝ 1 (deriv φ₀) := h.contDiff.deriv'
  have hcU : Continuous (deriv U) := hU.continuous_deriv one_le_two
  have i1 : Integrable fun x => deriv φ₀ x * deriv f x :=
    integrable_of_eq_zero_off hs (hcφ'.continuous.mul hcf') fun x hx => by
      rw [deriv_eq_zero_off hx, mul_zero]
  have i2 : Integrable fun x => deriv U (φ₀ x) * f x :=
    integrable_of_eq_zero_off hs ((hcU.comp hφ.continuous).mul hf.continuous) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hd : ∀ x, HasDerivAt (fun y => deriv φ₀ y * f y)
      (deriv φ₀ x * deriv f x + deriv U (φ₀ x) * f x) x := fun x => by
    refine ((hcφ'.differentiable one_ne_zero x).hasDerivAt.mul
      (hf.differentiable one_ne_zero x).hasDerivAt).congr_deriv ?_
    rw [h.eq]
    ring
  have j : Integrable fun x => deriv φ₀ x * deriv f x + deriv U (φ₀ x) * f x := i1.add i2
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hd j
    (integrable_of_eq_zero_off hs (hcφ'.continuous.mul hf.continuous) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero])
  rwa [integral_add i1 i2] at hz

/-- **The second variation is the second derivative of the energy**. -/
theorem hasDerivAt_deriv_energyChange (hU : ContDiff ℝ 2 U) (hφ : ContDiff ℝ 1 φ₀)
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    HasDerivAt (deriv (energyChange U φ₀ f)) (secondVariation U φ₀ f) 0 := by
  have hcf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hcf := hf.continuous
  have hcφ := hφ.continuous
  have hU' : ContDiff ℝ 1 (deriv U) := hU.deriv'
  have hcU'' : Continuous (deriv (deriv U)) := hU'.continuous_deriv le_rfl
  set G : ℝ × ℝ → ℝ := fun p => deriv U (φ₀ p.2 + p.1 * f p.2) * f p.2 with hG
  have hGc : ContDiff ℝ 1 G :=
    (hU'.comp ((hφ.comp contDiff_snd).add (contDiff_fst.mul (hf.comp contDiff_snd)))).mul
      (hf.comp contDiff_snd)
  have hd : ∀ x, fderiv ℝ G (0, x) (1, 0) = deriv (deriv U) (φ₀ x) * f x ^ 2 := by
    intro x
    have h1 : HasDerivAt (fun r => G (r, x)) (fderiv ℝ G (0, x) (1, 0)) 0 :=
      (hGc.differentiable one_ne_zero (0, x)).hasFDerivAt.comp_hasDerivAt
        (f := fun r => (r, x)) 0 ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 x))
    have h2 : HasDerivAt (fun r => G (r, x)) (deriv (deriv U) (φ₀ x) * f x ^ 2) 0 := by
      have h3 : HasDerivAt (fun r => φ₀ x + r * f x) (f x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (f x)).const_add (φ₀ x)
      have h4 : HasDerivAt (deriv U) (deriv (deriv U) (φ₀ x)) (φ₀ x + 0 * f x) := by
        rw [zero_mul, add_zero]
        exact (hU'.differentiable one_ne_zero _).hasDerivAt
      refine ((h4.comp 0 h3).mul_const (f x)).congr_deriv ?_
      ring
    exact h1.unique h2
  have hI := hasDerivAt_integral_prod (μ := volume) hGc hs.isCompact (t := 0) (δ := 1) one_pos
    fun r _ x hx => by simp [hG, image_eq_zero_of_notMem_tsupport hx]
  simp only [hd] at hI
  have i2 : Integrable fun x => deriv f x ^ 2 :=
    integrable_of_eq_zero_off hs (hcf'.pow 2) fun x hx => by
      rw [deriv_eq_zero_off hx, zero_pow two_ne_zero]
  have i4 : Integrable fun x => deriv (deriv U) (φ₀ x) * f x ^ 2 :=
    integrable_of_eq_zero_off hs ((hcU''.comp hcφ).mul (hcf.pow 2)) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_pow two_ne_zero, mul_zero]
  have heq : deriv (energyChange U φ₀ f) = fun r => (∫ x, deriv φ₀ x * deriv f x)
      + r * (∫ x, deriv f x ^ 2) + ∫ x, G (r, x) :=
    funext fun r => (hasDerivAt_energyChange_aux hU hφ hf hs r).deriv
  rw [heq, secondVariation, integral_add i2 i4]
  refine ((((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).add hI).congr_deriv ?_
  rw [one_mul]

/-! ### Kinks of the first-order equation -/

/-- `U''(φ₀) = w² + w'` for the potential `W'²/2` and `w = W''(φ₀)`, along a solution of
`φ₀' = W'(φ₀)`. -/
theorem deriv_deriv_potential_of_firstOrder (hW : ContDiff ℝ 3 W) (hφ : Differentiable ℝ φ₀)
    (h : ∀ x, deriv φ₀ x = deriv W (φ₀ x)) (x : ℝ) :
    deriv (deriv fun y => deriv W y ^ 2 / 2) (φ₀ x)
      = deriv (deriv W) (φ₀ x) ^ 2 + deriv (fun y => deriv (deriv W) (φ₀ y)) x := by
  have h1 : ContDiff ℝ 2 (deriv W) := hW.deriv'
  have h2 : ContDiff ℝ 1 (deriv (deriv W)) := h1.deriv'
  have d1 : ∀ y, HasDerivAt (deriv W) (deriv (deriv W) y) y := fun y =>
    (h1.differentiable two_ne_zero y).hasDerivAt
  have d2 : ∀ y, HasDerivAt (deriv (deriv W)) (deriv (deriv (deriv W)) y) y := fun y =>
    (h2.differentiable one_ne_zero y).hasDerivAt
  have hU : deriv (fun y => deriv W y ^ 2 / 2) = fun y => deriv W y * deriv (deriv W) y := by
    funext y
    refine ((((d1 y).fun_pow 2).div_const 2).congr_deriv ?_).deriv
    ring
  have hw : deriv (fun y => deriv (deriv W) (φ₀ y)) x
      = deriv (deriv (deriv W)) (φ₀ x) * deriv φ₀ x :=
    ((d2 _).comp x (hφ x).hasDerivAt).deriv
  rw [hU, ((d1 _).fun_mul (d2 _)).deriv, hw, h]
  ring

/-- **The second variation at a kink is a square**: `∫ (f' - w f)²`. -/
theorem secondVariation_eq_integral_sq (hW : ContDiff ℝ 3 W) (hφ : ContDiff ℝ 1 φ₀)
    (h : ∀ x, deriv φ₀ x = deriv W (φ₀ x)) (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    secondVariation (fun y => deriv W y ^ 2 / 2) φ₀ f
      = ∫ x, (deriv f x - deriv (deriv W) (φ₀ x) * f x) ^ 2 := by
  set w := fun y => deriv (deriv W) (φ₀ y) with hw
  have h2 : ContDiff ℝ 1 (deriv (deriv W)) := (hW.deriv' (n := 2)).deriv'
  have hwc : ContDiff ℝ 1 w := h2.comp hφ
  have hcf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hcf := hf.continuous
  have hcw := hwc.continuous
  have hcw' : Continuous (deriv w) := hwc.continuous_deriv le_rfl
  have i1 : Integrable fun x => (deriv f x - w x * f x) ^ 2 :=
    integrable_of_eq_zero_off hs ((hcf'.sub (hcw.mul hcf)).pow 2) fun x hx => by
      simp [deriv_eq_zero_off hx, image_eq_zero_of_notMem_tsupport hx]
  have i2 : Integrable fun x => deriv w x * f x ^ 2 + w x * (2 * f x * deriv f x) :=
    integrable_of_eq_zero_off hs
      ((hcw'.mul (hcf.pow 2)).add (hcw.mul ((continuous_const.mul hcf).mul hcf')))
      fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  have hd : ∀ x, HasDerivAt (fun y => w y * f y ^ 2)
      (deriv w x * f x ^ 2 + w x * (2 * f x * deriv f x)) x := fun x => by
    refine ((hwc.differentiable one_ne_zero x).hasDerivAt.mul
      ((hf.differentiable one_ne_zero x).hasDerivAt.fun_pow 2)).congr_deriv ?_
    ring
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hd i2
    (integrable_of_eq_zero_off hs (hcw.mul (hcf.pow 2)) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx])
  have hpt : ∀ x, deriv f x ^ 2 + deriv (deriv fun y => deriv W y ^ 2 / 2) (φ₀ x) * f x ^ 2
      = (deriv f x - w x * f x) ^ 2
        + (deriv w x * f x ^ 2 + w x * (2 * f x * deriv f x)) := fun x => by
    rw [deriv_deriv_potential_of_firstOrder hW (hφ.differentiable one_ne_zero) h]
    ring
  simp only [secondVariation, hpt]
  rw [integral_add i1 i2, hz, add_zero]

/-- **A kink is stable**: the second variation is not negative. -/
theorem secondVariation_nonneg (hW : ContDiff ℝ 3 W) (hφ : ContDiff ℝ 1 φ₀)
    (h : ∀ x, deriv φ₀ x = deriv W (φ₀ x)) (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    0 ≤ secondVariation (fun y => deriv W y ^ 2 / 2) φ₀ f := by
  rw [secondVariation_eq_integral_sq hW hφ h hf hs]
  exact integral_nonneg fun x => sq_nonneg _

/-- **The zero mode**: the derivative of a static solution solves the linearized equation
`-f'' + U''(φ₀) f = 0`. -/
theorem IsStaticSolution.zeroMode (h : IsStaticSolution U φ₀) (hU : ContDiff ℝ 2 U) (x : ℝ) :
    -deriv (deriv (deriv φ₀)) x + deriv (deriv U) (φ₀ x) * deriv φ₀ x = 0 := by
  have h1 : deriv (deriv φ₀) = fun y => deriv U (φ₀ y) := funext h.eq
  have h2 : HasDerivAt (fun y => deriv U (φ₀ y)) (deriv (deriv U) (φ₀ x) * deriv φ₀ x) x :=
    ((hU.deriv' (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp x
      (h.contDiff.differentiable two_ne_zero x).hasDerivAt
  rw [h1, h2.deriv, neg_add_cancel]

end PhysicsMath.ClassicalFieldTheory.Solitons

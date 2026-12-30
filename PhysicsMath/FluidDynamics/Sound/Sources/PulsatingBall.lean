module

public import PhysicsMath.FluidDynamics.Sound.Sources.Power
public import PhysicsMath.FluidDynamics.Sound.Spherical

/-!
# A pulsating ball

The surface of a ball of radius `a` moves with the radial velocity `Re (U e^{-iωt})`. The complex
amplitude `Φ(r)` of the velocity potential, `φ = Re (Φ e^{-iωt})`, obeys the radial equation of
Helmholtz outside the ball, has `Φ'(a) = U` and is outgoing (condition of Sommerfeld). There is
exactly one such function of the radius, `Φ = A e^{ikr}/r`. Its mean power is
`2πa²ρ₀c|U|² (ka)²/(1 + (ka)²)`.

## Physical assumptions
- The linear equations of sound (`Acoustics.lean`), an **approximation** for small disturbances.
- The motion of the surface is imposed at the radius `a` at rest (the boundary condition is taken
  to first order, an approximation for small amplitudes).
- **Radiation condition**: no wave comes in from infinity (an input that selects the solution).

## Main definitions
- `IsRadiating k a U Φ Φ'`, `pulsatingAmplitude`

## Main results
- `isRadiating_pulsating`, `IsRadiating.eqOn`: existence and uniqueness
- `solvesAcousticsOn_pulsating`: the fields solve the equations of sound, with
  `v_r = Re (Φ' e^{-iωt})` and `p = Re (iωρ₀Φ e^{-iωt})`
- `meanPower_pulsating`

## Not covered
Uniqueness among fields that depend on the direction.

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §69, §74
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open Complex (I)
open scoped Topology ComplexConjugate ContDiff

namespace PhysicsMath.FluidDynamics.Sound

/-- An **outgoing solution outside a ball**: `Φ'' + (2/r)Φ' + k²Φ = 0` for `r ≥ a`, the velocity
`Φ'(a) = U` at the surface, and `r (Φ' - ikΦ) → 0`. -/
structure IsRadiating (k a : ℝ) (U : ℂ) (Φ Φ' : ℝ → ℂ) : Prop where
  deriv_amplitude : ∀ r, a ≤ r → HasDerivAt Φ (Φ' r) r
  /-- The radial equation of Helmholtz. -/
  helmholtz : ∀ r, a ≤ r → HasDerivAt Φ' (-(k : ℂ) ^ 2 * Φ r - 2 / r * Φ' r) r
  /-- The velocity of the surface. -/
  surface : Φ' a = U
  /-- The condition of Sommerfeld: the wave is outgoing. -/
  radiation : Tendsto (fun r : ℝ => (r : ℂ) * (Φ' r - I * k * Φ r)) atTop (𝓝 0)

/-- The constant `A = U a² e^{-ika}/(ika - 1)` of the outgoing wave `A e^{ikr}/r`. -/
noncomputable def pulsatingAmplitude (k a : ℝ) (U : ℂ) : ℂ :=
  U * a ^ 2 * Complex.exp (-(I * k * a)) / (I * k * a - 1)

private theorem ik_sub_one_ne_zero (k a : ℝ) : I * k * a - 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

private theorem hasDerivAt_cexp (k r : ℝ) :
    HasDerivAt (fun r : ℝ => Complex.exp (I * k * r)) (I * k * Complex.exp (I * k * r)) r := by
  have h := (((hasDerivAt_id' r).ofReal_comp).const_mul (I * (k : ℂ))).cexp
  refine h.congr_deriv ?_
  push_cast
  ring

private theorem hasDerivAt_wave (A : ℂ) (k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ => A * Complex.exp (I * k * r) / r)
      (A * Complex.exp (I * k * r) * (I * k * r - 1) / r ^ 2) r := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  refine (((hasDerivAt_cexp k r).const_mul A).div (hasDerivAt_id' r).ofReal_comp
    hr').congr_deriv ?_
  push_cast
  ring

/-- **The outgoing spherical wave** `A e^{ikr}/r` is an outgoing solution. -/
theorem isRadiating_pulsating (k : ℝ) {a : ℝ} (ha : 0 < a) (U : ℂ) :
    IsRadiating k a U (fun r => pulsatingAmplitude k a U * Complex.exp (I * k * r) / r)
      (fun r => pulsatingAmplitude k a U * Complex.exp (I * k * r) * (I * k * r - 1) / r ^ 2) := by
  set A := pulsatingAmplitude k a U with hA
  refine ⟨fun r hr => hasDerivAt_wave A k (ha.trans_le hr).ne', fun r hr => ?_, ?_, ?_⟩
  · have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ha.trans_le hr).ne'
    have h1 : HasDerivAt (fun r : ℝ => I * k * r - 1) (I * k) r := by
      simpa using (((hasDerivAt_id' r).ofReal_comp).const_mul (I * (k : ℂ))).sub_const 1
    have h2 : HasDerivAt (fun r : ℝ => (r : ℂ) ^ 2) (2 * r) r := by
      simpa using ((hasDerivAt_id' r).ofReal_comp).fun_pow 2
    refine ((((hasDerivAt_cexp k r).const_mul A).mul h1).div h2
      (pow_ne_zero 2 hr0)).congr_deriv ?_
    simp only [Pi.mul_apply]
    field_simp
    linear_combination (r : ℂ) ^ 2 * (k : ℂ) ^ 2 * A * Complex.I_sq
  · have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    have h := ik_sub_one_ne_zero k a
    have he : Complex.exp (-(I * k * a)) * Complex.exp (I * k * a) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have ha2 : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 ha0
    rw [hA, pulsatingAmplitude, show U * a ^ 2 * Complex.exp (-(I * k * a)) / (I * k * a - 1)
          * Complex.exp (I * k * a) * (I * k * a - 1) / a ^ 2
        = U * (Complex.exp (-(I * k * a)) * Complex.exp (I * k * a))
          * ((I * k * a - 1) / (I * k * a - 1)) * ((a : ℂ) ^ 2 / (a : ℂ) ^ 2) by ring,
      he, div_self h, div_self ha2, mul_one, mul_one, mul_one]
  · have e : ∀ᶠ r : ℝ in atTop, (r : ℂ) * (A * Complex.exp (I * k * r) * (I * k * r - 1) / r ^ 2
        - I * k * (A * Complex.exp (I * k * r) / r))
          = -(A * Complex.exp (I * k * r)) * ((r⁻¹ : ℝ) : ℂ) := by
      filter_upwards [eventually_ne_atTop 0] with r hr
      have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
      push_cast
      field_simp
      ring
    refine Tendsto.congr' (EventuallyEq.symm e) ?_
    refine squeeze_zero_norm' (a := fun r => ‖A‖ * r⁻¹) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with r h0
      have h1 : ‖Complex.exp (I * k * r)‖ = 1 := by
        rw [show I * k * r = ((k * r : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_neg, norm_mul, h1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 h0)]
    · simpa using tendsto_inv_atTop_zero.const_mul ‖A‖

/-- A function with the derivative zero on `[a, ∞)` is constant there. -/
private theorem eq_of_deriv_zero {f : ℝ → ℂ} {a r : ℝ} (hf : ∀ s, a ≤ s → HasDerivAt f 0 s)
    (hr : a ≤ r) : f r = f a :=
  constant_of_has_deriv_right_zero (fun s hs => (hf s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hf s hs.1).hasDerivWithinAt) r (right_mem_Icc.2 hr)

/-- **Uniqueness**: there is only one outgoing solution with a given velocity of the surface. -/
theorem IsRadiating.eqOn {k a : ℝ} {U : ℂ} {Φ Φ' : ℝ → ℂ} (h : IsRadiating k a U Φ Φ')
    (hk : 0 < k) (ha : 0 < a) :
    EqOn Φ (fun r => pulsatingAmplitude k a U * Complex.exp (I * k * r) / r) (Ici a) := by
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  -- `w = rΦ` obeys `w'' = -k² w`
  set w : ℝ → ℂ := fun r => r * Φ r with hw
  set w' : ℝ → ℂ := fun r => Φ r + r * Φ' r with hw'
  have dw : ∀ r, a ≤ r → HasDerivAt w (w' r) r := fun r hr => by
    refine ((hasDerivAt_id' r).ofReal_comp.mul (h.deriv_amplitude r hr)).congr_deriv ?_
    simp only [hw', Complex.ofReal_one, one_mul]
  have dw' : ∀ r, a ≤ r → HasDerivAt w' (-(k : ℂ) ^ 2 * w r) r := fun r hr => by
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ha.trans_le hr).ne'
    refine ((h.deriv_amplitude r hr).add ((hasDerivAt_id' r).ofReal_comp.mul
      (h.helmholtz r hr))).congr_deriv ?_
    simp only [hw, Complex.ofReal_one, one_mul]
    field_simp
    ring
  -- the incoming part `g = w' - ikw` is a multiple of `e^{-ikr}`
  set g : ℝ → ℂ := fun r => w' r - I * k * w r with hg
  have dg : ∀ r, a ≤ r → HasDerivAt (fun r => g r * Complex.exp (I * k * r)) 0 r := fun r hr => by
    refine (((dw' r hr).sub ((dw r hr).const_mul (I * k))).mul
      (hasDerivAt_cexp k r)).congr_deriv ?_
    simp only [Pi.sub_apply]
    linear_combination (-(k : ℂ) ^ 2 * w r * Complex.exp (I * k * r)) * Complex.I_sq
  set C := g a * Complex.exp (I * k * a) with hC
  have hgC : ∀ r, a ≤ r → g r = C * Complex.exp (-(I * k * r)) := fun r hr => by
    have h1 : g r * Complex.exp (I * k * r) = C := eq_of_deriv_zero dg hr
    rw [← h1, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hnorm : ∀ t : ℝ, ‖Complex.exp (I * k * t)‖ = 1 ∧ ‖Complex.exp (-(I * k * t))‖ = 1 :=
      fun t => by
    constructor
    · rw [show I * k * t = ((k * t : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    · rw [show -(I * k * t) = ((-(k * t) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  -- hence `w e^{-ikr} = D - C e^{-2ikr}/(2ik)` is bounded
  set F : ℝ → ℂ := fun r => w r * Complex.exp (-(I * k * r))
    + C / (2 * I * k) * (Complex.exp (-(I * k * r)) * Complex.exp (-(I * k * r))) with hF
  have dF : ∀ r, a ≤ r → HasDerivAt F 0 r := fun r hr => by
    have de : HasDerivAt (fun r : ℝ => Complex.exp (-(I * k * r)))
        (-(I * k) * Complex.exp (-(I * k * r))) r := by
      have := hasDerivAt_cexp (-k) r
      simpa [mul_neg, neg_mul] using this
    refine (((dw r hr).mul de).add ((de.mul de).const_mul _)).congr_deriv ?_
    have h1 : w' r = C * Complex.exp (-(I * k * r)) + I * k * w r := by
      rw [← hgC r hr]
      simp only [hg]
      ring
    rw [h1]
    have := Complex.I_ne_zero
    field_simp
    ring
  have hbound : ∀ r, a ≤ r → ‖w r‖ ≤ ‖F a‖ + ‖C / (2 * I * k)‖ := fun r hr => by
    have h1 : F r = F a := eq_of_deriv_zero dF hr
    have h2 : w r * Complex.exp (-(I * k * r))
        = F a - C / (2 * I * k) * (Complex.exp (-(I * k * r)) * Complex.exp (-(I * k * r))) := by
      rw [← h1]
      simp only [hF]
      ring
    have h3 := congrArg norm h2
    rw [norm_mul, (hnorm r).2, mul_one] at h3
    rw [h3]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_mul _ (_ * _), norm_mul (Complex.exp _), (hnorm r).2, mul_one, mul_one]
  have hΦ : Tendsto Φ atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r => (‖F a‖ + ‖C / (2 * I * k)‖) * r⁻¹) ?_
      (by simpa using tendsto_inv_atTop_zero.const_mul (‖F a‖ + ‖C / (2 * I * k)‖))
    filter_upwards [eventually_ge_atTop a] with r hr
    have hr0 : 0 < r := ha.trans_le hr
    have h1 := hbound r hr
    simp only [hw] at h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, mul_comm] at h1
    rw [← div_eq_mul_inv, le_div_iff₀ hr0]
    exact h1
  -- the radiation condition makes `C = 0`
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have h1 := h.radiation.add hΦ
    rw [add_zero] at h1
    refine h1.congr fun r => ?_
    simp only [hg, hw, hw']
    ring
  have hC0 : C = 0 := by
    have h1 : Tendsto (fun _ : ℝ => ‖C‖) atTop (𝓝 0) := by
      have h2 := hg0.norm
      rw [norm_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop a] with r hr
      rw [hgC r hr, norm_mul, (hnorm r).2, mul_one]
    exact norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h1)
  -- so `w = D e^{ikr}`, and the velocity of the surface fixes `D`
  set D := F a with hD
  have hwD : ∀ r, a ≤ r → w r = D * Complex.exp (I * k * r) := fun r hr => by
    have h1 : F r = D := eq_of_deriv_zero dF hr
    simp only [hF, hC0, zero_div, zero_mul, add_zero] at h1
    rw [← h1, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hΦD : ∀ r, a ≤ r → Φ r = D * Complex.exp (I * k * r) / r := fun r hr => by
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ha.trans_le hr).ne'
    rw [eq_div_iff hr0, mul_comm]
    exact hwD r hr
  have hDA : D = pulsatingAmplitude k a U := by
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    have h1 : w' a = I * k * w a := by
      have h2 := hgC a le_rfl
      rw [hC0, zero_mul] at h2
      exact sub_eq_zero.1 h2
    have h2 : w a = a * Φ a := rfl
    simp only [hw'] at h1
    rw [h.surface, h2] at h1
    have h3 := hwD a le_rfl
    rw [h2] at h3
    have he : Complex.exp (-(I * k * a)) * Complex.exp (I * k * a) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have h4 := ik_sub_one_ne_zero k a
    rw [pulsatingAmplitude, eq_div_iff h4]
    refine mul_right_cancel₀ (Complex.exp_ne_zero (I * k * a)) ?_
    linear_combination (-(I * k * a - 1)) * h3 - (a : ℂ) * h1 - U * a ^ 2 * he
  intro r hr
  change Φ r = pulsatingAmplitude k a U * Complex.exp (I * k * r) / r
  rw [hΦD r hr, hDA]

/-! ### The fields -/

/-- The form `F(s) = Re (A e^{-iks})` of a harmonic spherical wave. -/
noncomputable def harmonicForm (k : ℝ) (A : ℂ) (s : ℝ) : ℝ := (A * Complex.exp (-(I * k * s))).re

theorem contDiff_harmonicForm (k : ℝ) (A : ℂ) {n : ℕ∞ω} : ContDiff ℝ n (harmonicForm k A) := by
  unfold harmonicForm
  refine Complex.reCLM.contDiff.comp (contDiff_const.mul (ContDiff.cexp ?_))
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).neg

theorem hasDerivAt_harmonicForm (k : ℝ) (A : ℂ) (s : ℝ) :
    HasDerivAt (harmonicForm k A) (-(I * k) * A * Complex.exp (-(I * k * s))).re s := by
  have h := (((((hasDerivAt_id' s).ofReal_comp).const_mul (I * (k : ℂ))).neg).cexp).const_mul A
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
  refine h2.congr_deriv ?_
  simp only [Complex.reCLM_apply, Pi.neg_apply, Complex.ofReal_one, mul_one]
  congr 1
  ring

/-- The wave `F(ct - r)` of the form `F(s) = Re (A e^{-iks})` is `Re (A e^{ikr} e^{-iωt})`,
`ω = kc`. -/
theorem harmonicForm_retarded (k c : ℝ) (A : ℂ) (t r : ℝ) :
    harmonicForm k A (c * t - r)
      = (A * Complex.exp (I * k * r) * Complex.exp (-(I * ((k * c : ℝ) : ℂ) * t))).re := by
  rw [harmonicForm, mul_assoc A, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- **The fields of the pulsating ball** solve the equations of sound outside the centre. Their
pressure is `Re (iωρ₀Φ e^{-iωt})` and their radial velocity `Re (Φ' e^{-iωt})`, with
`Φ = A e^{ikr}/r` and `ω = kc`. -/
theorem solvesAcousticsOn_pulsating (ρ₀ c k a : ℝ) (U : ℂ) :
    let F := harmonicForm k (pulsatingAmplitude k a U)
    SolvesAcousticsOn ρ₀ c offCentre (sphericalPressure ρ₀ c F) (sphericalVelocity c F) ∧
      ∀ x ∈ offCentre,
        let r := radius (Fin.tail x : Fin 3 → ℝ)
        let Φ := pulsatingAmplitude k a U * Complex.exp (I * k * r) / r
        let Φ' := pulsatingAmplitude k a U * Complex.exp (I * k * r) * (I * k * r - 1) / r ^ 2
        sphericalPressure ρ₀ c F x
            = (I * ((k * c : ℝ) : ℂ) * ρ₀ * Φ * Complex.exp (-(I * ((k * c : ℝ) : ℂ) * x 0))).re ∧
          ∑ i : Fin 3, x i.succ / r * sphericalVelocity c F x i
            = (Φ' * Complex.exp (-(I * ((k * c : ℝ) : ℂ) * x 0))).re := by
  intro F
  have hF : ContDiff ℝ 2 F := contDiff_harmonicForm _ _
  refine ⟨solvesAcousticsOn_spherical ρ₀ c hF, fun x hx => ?_⟩
  intro r Φ Φ'
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (radius_pos hx).ne'
  set A := pulsatingAmplitude k a U with hA
  set E := Complex.exp (-(I * ((k * c : ℝ) : ℂ) * x 0)) with hE
  have hval : F (c * x 0 - r) = (A * Complex.exp (I * k * r) * E).re := harmonicForm_retarded ..
  have hder : deriv F (c * x 0 - r) = (-(I * k) * (A * Complex.exp (I * k * r) * E)).re := by
    rw [(hasDerivAt_harmonicForm _ _ _).deriv]
    have h1 : Complex.exp (-(I * k * ((c * x 0 - r : ℝ) : ℂ))) = Complex.exp (I * k * r) * E := by
      rw [hE, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, ← hA]
    ring_nf
  constructor
  · rw [sphericalPressure_eq ρ₀ c (hF.of_le one_le_two) hx]
    change -ρ₀ * c * deriv F (c * x 0 - r) / r = _
    rw [hder, div_eq_inv_mul, show -ρ₀ * c * (-(I * k) * (A * Complex.exp (I * k * r) * E)).re
        = (((-ρ₀ * c : ℝ) : ℂ) * (-(I * k) * (A * Complex.exp (I * k * r) * E))).re from
      (Complex.re_ofReal_mul _ _).symm, ← Complex.re_ofReal_mul]
    congr 1
    simp only [Φ, ← hA]
    push_cast
    field_simp
  · rw [radialVelocity_spherical c (hF.of_le one_le_two) hx]
    change -(deriv F (c * x 0 - r) / r + F (c * x 0 - r) / r ^ 2) = _
    have e : Φ' * E = (((r⁻¹ : ℝ)) : ℂ) * ((I * k) * (A * Complex.exp (I * k * r) * E))
        - (((r ^ 2)⁻¹ : ℝ) : ℂ) * (A * Complex.exp (I * k * r) * E) := by
      simp only [Φ', ← hA]
      push_cast
      field_simp
    rw [hval, hder, e, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      neg_mul, Complex.neg_re]
    ring

/-- **The mean power of the pulsating ball**, through every sphere around it:
`2πa²ρ₀c|U|² (ka)²/(1 + (ka)²)`. -/
theorem meanPower_pulsating {ρ₀ c k a r : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) (hr : 0 < r) (U : ℂ) :
    let F := harmonicForm k (pulsatingAmplitude k a U)
    meanPower (k * c) (sphericalPressure ρ₀ c F) (sphericalVelocity c F) r
      = 2 * π * a ^ 2 * ρ₀ * c * ‖U‖ ^ 2 * ((k * a) ^ 2 / (1 + (k * a) ^ 2)) := by
  intro F
  set A := pulsatingAmplitude k a U with hA
  set Φ := A * Complex.exp (I * k * r) / r with hΦ
  set Φ' := A * Complex.exp (I * k * r) * (I * k * r - 1) / r ^ 2 with hΦ'
  have hrad : ∀ θ : ℝ, radius (onSphere r θ) = r := fun θ => by
    have h : radiusSq (onSphere r θ) = r ^ 2 := by
      simp only [radiusSq, onSphere, Fin.sum_univ_three, Matrix.cons_val]
      linear_combination r ^ 2 * sin_sq_add_cos_sq θ
    rw [radius, h, sqrt_sq hr.le]
  have htail : ∀ (t θ : ℝ), (Fin.tail (event t (onSphere r θ)) : Fin 3 → ℝ) = onSphere r θ :=
    fun t θ => rfl
  have hmem : ∀ t θ, event t (onSphere r θ) ∈ offCentre := fun t θ h => by
    have h1 := hrad θ
    rw [htail] at h
    rw [h, radius_zero] at h1
    exact hr.ne h1
  have havg : ∀ θ, cycleAverage (k * c)
      (fun t => sphericalPressure ρ₀ c F (event t (onSphere r θ))
        * radialFlow (sphericalVelocity c F) r θ t)
      = (I * ((k * c : ℝ) : ℂ) * ρ₀ * Φ * conj Φ').re / 2 := by
    intro θ
    rw [← cycleAverage_re_mul_re (mul_ne_zero hk hc)]
    congr 1
    funext t
    have h := (solvesAcousticsOn_pulsating ρ₀ c k a U).2 _ (hmem t θ)
    dsimp only at h
    simp only [htail, hrad, event_zero, event_succ] at h
    rw [radialFlow]
    rw [h.1, h.2]
  have hval : (I * ((k * c : ℝ) : ℂ) * ρ₀ * Φ * conj Φ').re
      = ρ₀ * c * k ^ 2 * ‖A‖ ^ 2 / r ^ 2 := by
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have he : Complex.exp (I * k * r) * conj (Complex.exp (I * k * r)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      simp [Complex.conj_ofReal]
    have hAA : A * conj A = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have prod : I * ((k * c : ℝ) : ℂ) * ρ₀ * Φ * conj Φ'
        = I * k * c * ρ₀ * (-(I * k * r) - 1) / r ^ 3 * (A * conj A)
          * (Complex.exp (I * k * r) * conj (Complex.exp (I * k * r))) := by
      simp only [hΦ, hΦ', map_div₀, map_mul, map_sub, map_pow, map_one, Complex.conj_I,
        Complex.conj_ofReal]
      push_cast
      ring
    have e : I * ((k * c : ℝ) : ℂ) * ρ₀ * Φ * conj Φ'
        = ((ρ₀ * c * k ^ 2 * ‖A‖ ^ 2 / r ^ 2 : ℝ) : ℂ)
          + ((-(ρ₀ * c * k * ‖A‖ ^ 2 / r ^ 3) : ℝ) : ℂ) * I := by
      rw [prod, hAA, he, mul_one]
      push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  have hAn : ‖A‖ ^ 2 = ‖U‖ ^ 2 * a ^ 4 / (1 + (k * a) ^ 2) := by
    have h1 : ‖Complex.exp (-(I * k * a))‖ = 1 := by
      rw [show -(I * k * a) = ((-(k * a) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖I * k * a - 1‖ ^ 2 = 1 + (k * a) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    rw [hA, pulsatingAmplitude, norm_div, norm_mul, norm_mul, h1, mul_one, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, div_pow, h2, mul_pow, ← pow_mul,
      show 2 * 2 = 4 by norm_num, (by decide : Even 4).pow_abs]
  simp only [meanPower, havg, hval]
  rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi, hAn]
  have hr0 := hr.ne'
  have h1 : (1 + (k * a) ^ 2) ≠ 0 := by positivity
  field_simp
  ring

end PhysicsMath.FluidDynamics.Sound

module

public import PhysicsMath.FluidDynamics.Sound.Sources.PulsatingBall

/-!
# An oscillating ball, and why a small source that only moves back and forth hardly radiates

A rigid ball of radius `a` that oscillates along the third axis has the radial surface velocity
`U cos θ e^{-iωt}`. The field is the derivative of a spherical wave along the axis, with the
potential `A cos θ ∂_r (e^{ikr}/r)`, and the mean power is
`(2π/3) ρ₀c a²|U|² (ka)⁴/(4 + (ka)⁴)`. Compared with a pulsating ball of the same size and speed
it is smaller by `(ka)²/12` for a small ball: a tuning fork, or a loudspeaker without a box.

## Physical assumptions
As for the pulsating ball (`PulsatingBall.lean`): the linear equations of sound, the velocity
imposed at the radius `a` at rest, and no incoming wave.

## Main definitions
- `dipoleAmplitude`, `dipoleWave`, `dipoleWaveDeriv`, `dipolePotential`

## Main results
- `hasDerivAt_dipoleWave`, `dipoleWaveDeriv_surface`, `tendsto_dipoleWave_radiation`
- `solvesAcousticsOn_oscillating`: the fields solve the equations of sound
- `meanPower_oscillating`, `tendsto_power_ratio`

## Not covered
Uniqueness of this solution of the boundary problem, the force on the ball.

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §69, §74
-/

@[expose] public section

open Set Filter PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open Complex (I)
open scoped Real Topology ComplexConjugate ContDiff

namespace PhysicsMath.FluidDynamics.Sound

/-- The constant `A = U a³ e^{-ika}/(2 - 2ika - (ka)²)` of the oscillating ball. -/
noncomputable def dipoleAmplitude (k a : ℝ) (U : ℂ) : ℂ :=
  U * a ^ 3 * Complex.exp (-(I * k * a)) / (2 - 2 * I * k * a - (k * a) ^ 2)

/-- The radial part `A ∂_r (e^{ikr}/r)` of the potential. -/
noncomputable def dipoleWave (k : ℝ) (A : ℂ) (r : ℝ) : ℂ :=
  A * Complex.exp (I * k * r) * (I * k * r - 1) / r ^ 2

/-- Its derivative `A ∂_r² (e^{ikr}/r)`. -/
noncomputable def dipoleWaveDeriv (k : ℝ) (A : ℂ) (r : ℝ) : ℂ :=
  A * Complex.exp (I * k * r) * (2 - 2 * I * k * r - (k * r) ^ 2) / r ^ 3

theorem hasDerivAt_dipoleWave (k : ℝ) (A : ℂ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (dipoleWave k A) (dipoleWaveDeriv k A r) r := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  have h0 := (hasDerivAt_id' r).ofReal_comp
  have he : HasDerivAt (fun r : ℝ => A * Complex.exp (I * k * r))
      (A * (I * k * Complex.exp (I * k * r))) r := by
    refine ((h0.const_mul (I * (k : ℂ))).cexp.const_mul A).congr_deriv ?_
    push_cast
    ring
  have h1 : HasDerivAt (fun r : ℝ => I * k * r - 1) (I * k) r := by
    simpa using (h0.const_mul (I * (k : ℂ))).sub_const 1
  have h2 : HasDerivAt (fun r : ℝ => (r : ℂ) ^ 2) (2 * r) r := by simpa using h0.fun_pow 2
  refine ((he.mul h1).div h2 (pow_ne_zero 2 hr0)).congr_deriv ?_
  simp only [Pi.mul_apply, dipoleWaveDeriv]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem denominator_ne_zero (k a : ℝ) :
    (2 - 2 * I * k * a - (k * a) ^ 2 : ℂ) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  have e : (2 - 2 * I * k * a - (k * a) ^ 2 : ℂ)
      = ((2 - (k * a) ^ 2 : ℝ) : ℂ) + ((-(2 * (k * a)) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [e] at h1 h2
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im, mul_zero, add_zero, zero_add, mul_one] at h1 h2
  have h3 : k * a = 0 := by linarith
  rw [h3] at h1
  norm_num at h1

/-- **The velocity of the surface** of the oscillating ball is `U`, times `cos θ`. -/
theorem dipoleWaveDeriv_surface (k : ℝ) {a : ℝ} (ha : a ≠ 0) (U : ℂ) :
    dipoleWaveDeriv k (dipoleAmplitude k a U) a = U := by
  have ha3 : (a : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Complex.ofReal_ne_zero.2 ha)
  have h := denominator_ne_zero k a
  have he : Complex.exp (-(I * k * a)) * Complex.exp (I * k * a) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [dipoleWaveDeriv, dipoleAmplitude, show U * a ^ 3 * Complex.exp (-(I * k * a))
        / (2 - 2 * I * k * a - (k * a) ^ 2) * Complex.exp (I * k * a)
        * (2 - 2 * I * k * a - (k * a) ^ 2) / a ^ 3
      = U * (Complex.exp (-(I * k * a)) * Complex.exp (I * k * a))
        * ((2 - 2 * I * k * a - (k * a) ^ 2) / (2 - 2 * I * k * a - (k * a) ^ 2))
        * ((a : ℂ) ^ 3 / (a : ℂ) ^ 3) by ring,
    he, div_self h, div_self ha3, mul_one, mul_one, mul_one]

/-- The wave is outgoing: `r (Φ' - ikΦ) → 0`. -/
theorem tendsto_dipoleWave_radiation (k : ℝ) (A : ℂ) :
    Tendsto (fun r : ℝ => (r : ℂ) * (dipoleWaveDeriv k A r - I * k * dipoleWave k A r))
      atTop (𝓝 0) := by
  have e : ∀ᶠ r : ℝ in atTop,
      (r : ℂ) * (dipoleWaveDeriv k A r - I * k * dipoleWave k A r)
        = A * Complex.exp (I * k * r) * ((r⁻¹ : ℝ) : ℂ) * (2 * ((r⁻¹ : ℝ) : ℂ) - I * k) := by
    filter_upwards [eventually_ne_atTop 0] with r hr
    have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
    simp only [dipoleWaveDeriv, dipoleWave]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  refine Tendsto.congr' (EventuallyEq.symm e) ?_
  refine squeeze_zero_norm' (a := fun r => ‖A‖ * r⁻¹ * (2 * r⁻¹ + |k|)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with r h0
    have h1 : ‖Complex.exp (I * k * r)‖ = 1 := by
      rw [show I * k * r = ((k * r : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖((r⁻¹ : ℝ) : ℂ)‖ = r⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 h0)]
    rw [norm_mul, norm_mul, norm_mul, h1, h2, mul_one]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq ?_)
      (mul_nonneg (norm_nonneg _) (inv_nonneg.2 h0))
    rw [norm_mul, norm_mul, h2, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
  · have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul ‖A‖).mul
      (((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2).add_const |k|)
    rwa [mul_zero, zero_mul] at h

/-- The velocity potential of the oscillating ball: the derivative of a spherical wave along the
axis of the motion. -/
noncomputable def dipolePotential (c : ℝ) (F : ℝ → ℝ) : ScalarField :=
  partialDeriv 3 (sphericalPotential c F)

private theorem dipolePotential_eq {k c : ℝ} (A : ℂ) {x : Event} (hx : x ∈ offCentre) :
    let r := radius (Fin.tail x : Fin 3 → ℝ)
    dipolePotential c (harmonicForm k A) x
      = x 3 / r * (dipoleWave k A r
          * Complex.exp (-(I * ((k * c : ℝ) : ℂ) * x 0))).re := by
  intro r
  have hr : r ≠ 0 := (radius_pos hx).ne'
  have hF : ContDiff ℝ 1 (harmonicForm k A) := contDiff_harmonicForm _ _
  set E := Complex.exp (-(I * ((k * c : ℝ) : ℂ) * x 0)) with hE
  have h3 : dipolePotential c (harmonicForm k A) x
      = sphericalVelocity c (harmonicForm k A) x 2 := rfl
  have hval : harmonicForm k A (c * x 0 - r) = (A * Complex.exp (I * k * r) * E).re :=
    harmonicForm_retarded ..
  have hder : deriv (harmonicForm k A) (c * x 0 - r)
      = (-(I * k) * (A * Complex.exp (I * k * r) * E)).re := by
    rw [(hasDerivAt_harmonicForm _ _ _).deriv]
    have h1 : Complex.exp (-(I * k * ((c * x 0 - r : ℝ) : ℂ))) = Complex.exp (I * k * r) * E := by
      rw [hE, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1]
    ring_nf
  have e : dipoleWave k A r * E
      = -((((r⁻¹ : ℝ)) : ℂ) * (-(I * k) * (A * Complex.exp (I * k * r) * E))
        + (((r ^ 2)⁻¹ : ℝ) : ℂ) * (A * Complex.exp (I * k * r) * E)) := by
    have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
    simp only [dipoleWave]
    push_cast
    field_simp
    ring
  rw [h3, sphericalVelocity_eq c hF hx]
  change -(x 3 * (deriv (harmonicForm k A) (c * x 0 - r) / r ^ 2
    + harmonicForm k A (c * x 0 - r) / r ^ 3)) = _
  rw [hval, hder, e, Complex.neg_re, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  field_simp

/-- **The fields of the oscillating ball** solve the equations of sound outside the centre. With
`Φ = A ∂_r (e^{ikr}/r)`, `ω = kc` and `cos θ = x₃/r`, the pressure is
`cos θ Re (iωρ₀Φ e^{-iωt})` and the radial velocity `cos θ Re (Φ' e^{-iωt})`. -/
theorem solvesAcousticsOn_oscillating (ρ₀ c k : ℝ) (A : ℂ) :
    let φ := dipolePotential c (harmonicForm k A)
    let p : ScalarField := fun x => -ρ₀ * partialDeriv 0 φ x
    let v : VectorField := fun x i => partialDeriv i.succ φ x
    SolvesAcousticsOn ρ₀ c offCentre p v ∧
      ∀ x ∈ offCentre,
        let r := radius (Fin.tail x : Fin 3 → ℝ)
        let E := Complex.exp (-(I * ((k * c : ℝ) : ℂ) * x 0))
        p x = x 3 / r * (I * ((k * c : ℝ) : ℂ) * ρ₀ * dipoleWave k A r * E).re ∧
          ∑ i : Fin 3, x i.succ / r * v x i = x 3 / r * (dipoleWaveDeriv k A r * E).re := by
  intro φ p v
  have hF : ∀ n : ℕ∞ω, ContDiff ℝ n (harmonicForm k A) := fun _ => contDiff_harmonicForm _ _
  have h4 : ContDiffOn ℝ 3 (sphericalPotential c (harmonicForm k A)) offCentre :=
    contDiffOn_sphericalPotential (hF _)
  have hφ : ContDiffOn ℝ 2 φ offCentre :=
    (h4.fderiv_of_isOpen isOpen_offCentre (by norm_num)).clm_apply contDiffOn_const
  have hsol : SolvesAcousticsOn ρ₀ c offCentre p v :=
    solvesAcousticsOn_of_potential ρ₀ isOpen_offCentre hφ fun x hx =>
      wave_partialDeriv isOpen_offCentre h4
        (fun y hy => wave_sphericalPotential (hF 2) hy) 3 hx
  refine ⟨hsol, fun x hx => ?_⟩
  intro r E
  have hr : r ≠ 0 := (radius_pos hx).ne'
  have hr0 : 0 < r := radius_pos hx
  have hd : DifferentiableAt ℝ φ x :=
    (hφ.contDiffAt (isOpen_offCentre.mem_nhds hx)).differentiableAt two_ne_zero
  -- derivatives of `φ` along a line through `x`
  have hline : ∀ (w : Event) (D : ℝ), HasDerivAt (fun s : ℝ => φ (x + s • w)) D 0 →
      ∑ κ, w κ * partialDeriv κ φ x = D := by
    intro w D h
    have h1 : HasDerivAt (fun s : ℝ => φ (x + s • w)) (fderiv ℝ φ x w) 0 :=
      hd.hasFDerivAt.hasLineDerivAt w
    rw [h.unique h1, fderiv_apply_eq_sum]
    rfl
  have hmem : ∀ w : Event, ∀ᶠ s : ℝ in 𝓝 0, x + s • w ∈ offCentre := fun w => by
    have hc : Continuous fun s : ℝ => x + s • w := by fun_prop
    exact (hc.tendsto' 0 x (by simp)).eventually (isOpen_offCentre.mem_nhds hx)
  constructor
  · have htime : HasDerivAt (fun s : ℝ => φ (x + s • Pi.single 0 1))
        (x 3 / r * (-(I * ((k * c : ℝ) : ℂ)) * (dipoleWave k A r * E)).re) 0 := by
      have he : HasDerivAt
          (fun s : ℝ => Complex.exp (-(I * ((k * c : ℝ) : ℂ) * ((x 0 + s : ℝ) : ℂ))))
          (-(I * ((k * c : ℝ) : ℂ)) * E) 0 := by
        have h := ((((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).ofReal_comp.const_mul
          (I * ((k * c : ℝ) : ℂ))).neg).cexp
        refine h.congr_deriv ?_
        simp only [Pi.neg_apply, add_zero, Complex.ofReal_one, mul_one, E]
        ring
      have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (he.const_mul (dipoleWave k A r))).const_mul (x 3 / r)
      have h' : HasDerivAt (fun s : ℝ => x 3 / r * (dipoleWave k A r
          * Complex.exp (-(I * ((k * c : ℝ) : ℂ) * ((x 0 + s : ℝ) : ℂ)))).re)
          (x 3 / r * (-(I * ((k * c : ℝ) : ℂ)) * (dipoleWave k A r * E)).re) 0 := by
        refine h.congr_deriv ?_
        rw [Complex.reCLM_apply]
        ring_nf
      refine h'.congr_of_eventuallyEq ((hmem (Pi.single 0 1)).mono fun s hs => ?_)
      have h3 : (x + s • (Pi.single 0 1 : Event)) 3 = x 3 := by
        simp [show (3 : Fin 4) ≠ 0 by decide]
      simp only [φ]
      rw [dipolePotential_eq A hs, tail_line_zero, line_zero_apply_zero, h3]
    have h0 := hline _ _ htime
    rw [Finset.sum_eq_single (0 : Fin 4) (fun κ _ hκ => by simp [hκ]) (by simp),
      Pi.single_eq_same, one_mul] at h0
    have e : (I * ((k * c : ℝ) : ℂ) * ρ₀ * dipoleWave k A r * E)
        = ((-ρ₀ : ℝ) : ℂ) * (-(I * ((k * c : ℝ) : ℂ)) * (dipoleWave k A r * E)) := by
      push_cast
      ring
    simp only [p]
    rw [h0, e, Complex.re_ofReal_mul]
    ring
  · set w : Event := Fin.cons 0 fun i => x i.succ / r with hw
    have hray : HasDerivAt (fun s : ℝ => φ (x + s • w))
        (x 3 / r * (dipoleWaveDeriv k A r * E).re) 0 := by
      have hr1 : HasDerivAt (fun s : ℝ => r + s) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add r
      have h1 : HasDerivAt (dipoleWave k A) (dipoleWaveDeriv k A r) (r + 0) := by
        rw [add_zero]
        exact hasDerivAt_dipoleWave k A hr
      have h2 := h1.scomp (0 : ℝ) hr1
      rw [one_smul] at h2
      have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (h2.mul_const E)).const_mul (x 3 / r)
      refine h.congr_of_eventuallyEq ?_
      have hpos : ∀ᶠ s : ℝ in 𝓝 0, 0 < r + s :=
        (continuousAt_const.add continuousAt_id).eventually_const_lt (by simpa using hr0)
      filter_upwards [hmem w, hpos] with s hs hs0
      have ht : (Fin.tail (x + s • w) : Fin 3 → ℝ)
          = (1 + s / r) • (Fin.tail x : Fin 3 → ℝ) := by
        funext i
        simp only [Fin.tail, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw, Fin.cons_succ]
        ring
      have h0 : (x + s • w) 0 = x 0 := by simp [hw]
      have h3 : (x + s • w) 3 = x 3 / r * (r + s) := by
        have e3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
        rw [e3, Pi.add_apply, Pi.smul_apply, hw, Fin.cons_succ, smul_eq_mul]
        field_simp
      have hrs : radius (Fin.tail (x + s • w) : Fin 3 → ℝ) = r + s := by
        have h1 : 0 ≤ 1 + s / r := by
          rw [one_add_div hr]
          exact (div_pos hs0 hr0).le
        have h2 : radiusSq (Fin.tail (x + s • w) : Fin 3 → ℝ) = (r + s) ^ 2 := by
          have h3 : radiusSq (Fin.tail x : Fin 3 → ℝ) = r ^ 2 := (radius_sq _).symm
          rw [ht]
          have h4 : radiusSq ((1 + s / r) • (Fin.tail x : Fin 3 → ℝ))
              = (1 + s / r) ^ 2 * radiusSq (Fin.tail x : Fin 3 → ℝ) := by
            simp only [radiusSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
          rw [h4, h3]
          field_simp
        rw [radius, h2, Real.sqrt_sq hs0.le]
      simp only [φ]
      rw [dipolePotential_eq A hs, hrs, h0, h3]
      simp only [Function.comp_apply, Complex.reCLM_apply, E]
      rw [mul_div_cancel_right₀ _ hs0.ne']
    have h0 := hline _ _ hray
    rw [Fin.sum_univ_succ] at h0
    simp only [hw, Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ] at h0
    exact h0

/-- **The mean power of the oscillating ball**, through every sphere around it:
`(2π/3) ρ₀c a²|U|² (ka)⁴/(4 + (ka)⁴)`. -/
theorem meanPower_oscillating {ρ₀ c k a r : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) (hr : 0 < r) (U : ℂ) :
    let φ := dipolePotential c (harmonicForm k (dipoleAmplitude k a U))
    meanPower (k * c) (fun x => -ρ₀ * partialDeriv 0 φ x)
        (fun x i => partialDeriv i.succ φ x) r
      = 2 * π / 3 * ρ₀ * c * a ^ 2 * ‖U‖ ^ 2 * ((k * a) ^ 4 / (4 + (k * a) ^ 4)) := by
  intro φ
  set A := dipoleAmplitude k a U with hA
  set Φ := dipoleWave k A r with hΦ
  set Φ' := dipoleWaveDeriv k A r with hΦ'
  have hrad : ∀ θ : ℝ, radius (onSphere r θ) = r := fun θ => by
    have h : radiusSq (onSphere r θ) = r ^ 2 := by
      simp only [radiusSq, onSphere, Fin.sum_univ_three, Matrix.cons_val]
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [radius, h, Real.sqrt_sq hr.le]
  have hmem : ∀ t θ, event t (onSphere r θ) ∈ offCentre := fun t θ h => by
    have h1 := hrad θ
    change (onSphere r θ) = 0 at h
    rw [h, radius_zero] at h1
    exact hr.ne h1
  have havg : ∀ θ, cycleAverage (k * c)
      (fun t => -ρ₀ * partialDeriv 0 φ (event t (onSphere r θ))
        * radialFlow (fun x i => partialDeriv i.succ φ x) r θ t)
      = Real.cos θ ^ 2 * ((I * ((k * c : ℝ) : ℂ) * ρ₀ * Φ * conj Φ').re / 2) := by
    intro θ
    rw [← cycleAverage_re_mul_re (mul_ne_zero hk hc)]
    have e : (fun t => -ρ₀ * partialDeriv 0 φ (event t (onSphere r θ))
          * radialFlow (fun x i => partialDeriv i.succ φ x) r θ t)
        = fun t : ℝ => Real.cos θ ^ 2
          * ((I * ((k * c : ℝ) : ℂ) * ρ₀ * Φ
              * Complex.exp (-(I * ((k * c : ℝ) : ℂ) * (t : ℂ)))).re
            * (Φ' * Complex.exp (-(I * ((k * c : ℝ) : ℂ) * (t : ℂ)))).re) := by
      funext t
      have h := (solvesAcousticsOn_oscillating ρ₀ c k A).2 _ (hmem t θ)
      dsimp only at h
      have h3 : event t (onSphere r θ) 3 = r * Real.cos θ := rfl
      have htail : (Fin.tail (event t (onSphere r θ)) : Fin 3 → ℝ) = onSphere r θ := rfl
      rw [htail, hrad, h3, event_zero, mul_div_cancel_left₀ _ hr.ne'] at h
      rw [radialFlow]
      simp only [event_succ] at h ⊢
      simp only [φ]
      rw [h.1, h.2]
      ring
    rw [e]
    simp only [cycleAverage, intervalIntegral.integral_const_mul]
    ring
  have hval : (I * ((k * c : ℝ) : ℂ) * ρ₀ * Φ * conj Φ').re
      = ρ₀ * c * k ^ 4 * ‖A‖ ^ 2 / r ^ 2 := by
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have he : Complex.exp (I * k * r) * conj (Complex.exp (I * k * r)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      simp [Complex.conj_ofReal]
    have hAA : A * conj A = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have prod : I * ((k * c : ℝ) : ℂ) * ρ₀ * Φ * conj Φ'
        = I * k * c * ρ₀ * ((I * k * r - 1) * (2 + 2 * I * k * r - (k * r) ^ 2)) / r ^ 5
          * (A * conj A) * (Complex.exp (I * k * r) * conj (Complex.exp (I * k * r))) := by
      have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
      simp only [hΦ, hΦ', dipoleWave, dipoleWaveDeriv, map_div₀, map_mul, map_sub, map_pow,
        Complex.conj_I, Complex.conj_ofReal, h2]
      push_cast
      ring
    have e : I * ((k * c : ℝ) : ℂ) * ρ₀ * Φ * conj Φ'
        = ((ρ₀ * c * k ^ 4 * ‖A‖ ^ 2 / r ^ 2 : ℝ) : ℂ)
          + ((-(ρ₀ * c * k * (2 + (k * r) ^ 2) * ‖A‖ ^ 2 / r ^ 5) : ℝ) : ℂ) * I := by
      have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
      rw [prod, hAA, he, mul_one]
      push_cast
      field_simp
      ring_nf
      rw [hI3, Complex.I_sq]
      ring
    rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  have hAn : ‖A‖ ^ 2 = ‖U‖ ^ 2 * a ^ 6 / (4 + (k * a) ^ 4) := by
    have h1 : ‖Complex.exp (-(I * k * a))‖ = 1 := by
      rw [show -(I * k * a) = ((-(k * a) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖(2 - 2 * I * k * a - (k * a) ^ 2 : ℂ)‖ ^ 2 = 4 + (k * a) ^ 4 := by
      have e : (2 - 2 * I * k * a - (k * a) ^ 2 : ℂ)
          = ((2 - (k * a) ^ 2 : ℝ) : ℂ) + ((-(2 * (k * a)) : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [e, Complex.sq_norm, Complex.normSq_add_mul_I]
      ring
    rw [hA, dipoleAmplitude, norm_div, norm_mul, norm_mul, h1, mul_one, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, div_pow, h2, mul_pow, ← pow_mul,
      show 3 * 2 = 6 by norm_num, (by decide : Even 6).pow_abs]
  have hint : ∫ θ in (0 : ℝ)..π, Real.cos θ ^ 2 * Real.sin θ = 2 / 3 := by
    have hd : ∀ θ, HasDerivAt (fun θ => -(Real.cos θ ^ 3 / 3)) (Real.cos θ ^ 2 * Real.sin θ) θ := by
      intro θ
      refine (((Real.hasDerivAt_cos θ).fun_pow 3).div_const 3).neg.congr_deriv ?_
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      ((by fun_prop : Continuous fun θ => Real.cos θ ^ 2 * Real.sin θ).intervalIntegrable _ _),
      Real.cos_pi, Real.cos_zero]
    norm_num
  have e : ∀ θ : ℝ, Real.cos θ ^ 2 * (ρ₀ * c * k ^ 4 * ‖A‖ ^ 2 / r ^ 2 / 2) * Real.sin θ
      = ρ₀ * c * k ^ 4 * ‖A‖ ^ 2 / r ^ 2 / 2 * (Real.cos θ ^ 2 * Real.sin θ) := fun θ => by ring
  simp only [meanPower, havg, hval, e]
  rw [intervalIntegral.integral_const_mul, hint, hAn]
  have hr0 := hr.ne'
  have h1 : (4 + (k * a) ^ 4) ≠ 0 := by positivity
  field_simp

/-- **A small ball that only moves back and forth hardly radiates**: the ratio of its power to that
of a pulsating ball of the same radius and speed, divided by `(ka)²`, tends to `1/12`. Here
`x = ka`. -/
theorem tendsto_power_ratio {ρ₀ c a : ℝ} (hρ : ρ₀ ≠ 0) (hc : c ≠ 0) (ha : a ≠ 0) {U : ℂ}
    (hU : U ≠ 0) :
    Tendsto (fun x : ℝ => (2 * π / 3 * ρ₀ * c * a ^ 2 * ‖U‖ ^ 2 * (x ^ 4 / (4 + x ^ 4)))
        / (2 * π * a ^ 2 * ρ₀ * c * ‖U‖ ^ 2 * (x ^ 2 / (1 + x ^ 2))) / x ^ 2)
      (𝓝[≠] 0) (𝓝 (1 / 12)) := by
  have h : Tendsto (fun x : ℝ => (1 + x ^ 2) / (3 * (4 + x ^ 4))) (𝓝[≠] 0) (𝓝 (1 / 12)) := by
    have hc : Continuous fun x : ℝ => (1 + x ^ 2) / (3 * (4 + x ^ 4)) :=
      Continuous.div₀ (by fun_prop) (by fun_prop) fun x => by positivity
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    norm_num at h0 ⊢
    exact h0
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  have h1 : (4 + x ^ 4) ≠ 0 := by positivity
  have h2 : (1 + x ^ 2) ≠ 0 := by positivity
  have h3 : ‖U‖ ≠ 0 := norm_ne_zero_iff.2 hU
  have h4 := Real.pi_ne_zero
  field_simp

end PhysicsMath.FluidDynamics.Sound

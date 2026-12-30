module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhysicsMath.StatisticalMechanics.BrownianMotion.Diffusion

/-!
# Gaussian frequency fluctuations: the line becomes narrow (Kubo)

The frequency of a spin fluctuates as a stationary Gaussian process with the correlation
`Δ² e^{-|t|/τ}`, for instance like the velocity of a Langevin particle in equilibrium, whose
displacement is then the phase of the spin. The mean signal is

`φ(t) = exp(-Δ²τ² (e^{-t/τ} - 1 + t/τ))`.

For slow fluctuations, `Δτ → ∞`, the line has the shape of the distribution of the frequencies, a
Gaussian of the width `Δ`; for fast ones, `Δτ → 0`, it is a Lorentzian of the width `Δ²τ`, much
smaller than `Δ`: motional narrowing.

## Physical assumptions
The Langevin equation (`BrownianMotion/Postulates.lean`), for the realization of the fluctuating
frequency.

## Inputs
The fluctuating frequency is a model of the surroundings; it is here the velocity of a Brownian
particle in equilibrium, `Δ² = T/m` and `τ = m/γ`. Relaxation of the spin itself is left out.

## Main definitions
- `kuboSignal Δ τ t`, `kuboLine Δ τ ω`

## Main results
- `integral_exp_displacement`: **the mean phase factor is `kuboSignal`**
- `exp_le_kuboSignal`, `exp_mul_le_kuboSignal`, `kuboSignal_le`: bounds
- `tendsto_kuboSignal_slow`, `tendsto_kuboSignal_fast`: the two limits of the signal
- `tendsto_kuboLine_slow`, `tendsto_kuboLine_fast`: **the line is a Gaussian or a narrow
  Lorentzian**

## References
- R. Kubo, *Note on the Stochastic Theory of Resonance Absorption*, J. Phys. Soc. Jpn. **9**, 935
  (1954)
- P. W. Anderson, *A Mathematical Model for the Narrowing of Spectral Lines by Exchange or Motion*,
  J. Phys. Soc. Jpn. **9**, 316 (1954)
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Filter Set PhysicsMath.Mathematics
open scoped NNReal Topology

namespace PhysicsMath.QuantumMechanics.MagneticResonance

open PhysicsMath.StatisticalMechanics.BrownianMotion

/-- **The mean signal** of a spin whose frequency is Gaussian with the correlation
`Δ² e^{-|t|/τ}`. -/
noncomputable def kuboSignal (Δ τ t : ℝ) : ℝ :=
  exp (-((Δ * τ) ^ 2 * (exp (-t / τ) - 1 + t / τ)))

variable {Δ τ t : ℝ}

@[simp]
theorem kuboSignal_zero (Δ τ : ℝ) : kuboSignal Δ τ 0 = 1 := by simp [kuboSignal]

theorem continuous_kuboSignal (Δ τ : ℝ) : Continuous (kuboSignal Δ τ) := by
  unfold kuboSignal
  fun_prop

/-! ### The phase of a Brownian particle -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The displacement of a free Brownian particle in equilibrium is a Gaussian variable. -/
theorem hasLaw_displacement (E : Ensemble P) (S : Particle) {T : ℝ} (hT : 0 ≤ T)
    (hσ : S.noise ^ 2 = 2 * S.friction * T)
    (h₀ : HasLaw E.initialVelocity (maxwell T S.mass) P) (ht : 0 ≤ t) :
    HasLaw (fun ω => E.position S 0 t ω - E.position S 0 0 ω)
      (gaussianReal 0 (meanSquareDisplacement S T t).toNNReal) P := by
  have := E.isProbabilityMeasure
  have hκ := S.rate_pos.ne'
  have hm := S.mass_pos.ne'
  have hγ := S.friction_pos.ne'
  set κ := S.rate with hk
  set f : ℝ → ℝ := fun s => 1 - exp (-κ * (t - s)) with hf
  set f' : ℝ → ℝ := fun s => -(κ * exp (-κ * (t - s))) with hf'
  have hfd : ∀ s, HasDerivAt f (f' s) s := fun s => by
    have h := (((hasDerivAt_id s).const_sub t).const_mul (-κ)).exp.const_sub 1
    refine h.congr_deriv ?_
    simp only [hf', id]
    ring
  obtain ⟨hlaw, hind⟩ := E.hasLaw_wienerIntegral_and_indepFun hfd (by fun_prop) ht
  set N : Ω → ℝ := fun ω => wienerIntegral f f' (path E.force ω) t with hN
  set c₁ : ℝ := (1 - exp (-κ * t)) / κ with hc₁
  set c₂ : ℝ := S.noise / S.friction with hc₂
  have hsplit : (fun ω => E.position S 0 t ω - E.position S 0 0 ω)
      = fun ω => c₁ * E.initialVelocity ω + c₂ * N ω := by
    funext ω
    have h := (E.isLangevinMotion S (F := 0) continuous_zero ω).sub_position_zero S ht
    have h0 : E.velocity S 0 0 ω = E.initialVelocity ω := velocity_zero S _ (E.path_zero ω)
    have hn : N ω = path E.force ω t - noiseIntegral κ (path E.force ω) t := by
      have h1 : ∫ s in 0..t, f' s * path E.force ω s
          = -∫ s in 0..t, κ * exp (-κ * (t - s)) * path E.force ω s := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [hf', neg_mul]
      simp only [hN, noiseIntegral, wienerIntegral, h1, hf, sub_self, mul_zero, exp_zero]
      ring
    rw [h, h0, E.velocity_zero_force, ← hk, hn, hc₁, hc₂]
    simp only [Pi.zero_apply, intervalIntegral.integral_zero, add_zero]
    rw [hk, Particle.rate]
    field_simp
    ring
  have h1 := gaussianReal_const_mul (h₀ : HasLaw E.initialVelocity
    (gaussianReal 0 (T / S.mass).toNNReal) P) c₁
  have h2 := gaussianReal_const_mul hlaw c₂
  have h3 := gaussianReal_add_gaussianReal_of_indepFun
    (hind.comp (measurable_const_mul c₁) (measurable_const_mul c₂)) h1 h2
  rw [mul_zero, mul_zero, add_zero] at h3
  set v : ℝ≥0 := .mk (c₁ ^ 2) (sq_nonneg _) * (T / S.mass).toNNReal
    + .mk (c₂ ^ 2) (sq_nonneg _) * (∫ s in 0..t, f s ^ 2).toNNReal with hv
  have h4 : HasLaw (fun ω => E.position S 0 t ω - E.position S 0 0 ω) (gaussianReal 0 v) P := by
    rw [hsplit]
    exact ⟨h1.aemeasurable.add h2.aemeasurable, h3⟩
  have h5 : meanSquareDisplacement S T t = v := by
    rw [← E.integral_sq_displacement S hT hσ h₀ ht]
    refine (moments_of_hasLaw_gaussian (NNReal.coe_nonneg v) ?_).2.2
    rwa [Real.toNNReal_coe]
  rwa [h5, Real.toNNReal_coe]

/-- **The mean phase factor** of a spin whose frequency is the velocity of a Brownian particle in
equilibrium is `kuboSignal` with `Δ² = T/m` and `τ = m/γ`. -/
theorem integral_exp_displacement (E : Ensemble P) (S : Particle) {T : ℝ} (hT : 0 ≤ T)
    (hσ : S.noise ^ 2 = 2 * S.friction * T)
    (h₀ : HasLaw E.initialVelocity (maxwell T S.mass) P) (ht : 0 ≤ t) :
    ∫ ω, Complex.exp ((E.position S 0 t ω - E.position S 0 0 ω : ℝ) * Complex.I) ∂P
      = kuboSignal (√(T / S.mass)) (S.mass / S.friction) t := by
  have hlaw := hasLaw_displacement E S hT hσ h₀ ht
  have h0 : 0 ≤ meanSquareDisplacement S T t := by
    rw [← E.integral_sq_displacement S hT hσ h₀ ht]
    exact integral_nonneg fun _ => sq_nonneg _
  have h1 : charFun (P.map fun ω => E.position S 0 t ω - E.position S 0 0 ω) 1
      = ∫ ω, Complex.exp ((E.position S 0 t ω - E.position S 0 0 ω : ℝ) * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map hlaw.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    simp only [Complex.ofReal_one, one_mul]
  rw [← h1, hlaw.map_eq, charFun_gaussianReal, Real.coe_toNNReal _ h0, kuboSignal,
    Complex.ofReal_exp]
  congr 1
  have hm := S.mass_pos.ne'
  have hγ := S.friction_pos.ne'
  have e : (√(T / S.mass) * (S.mass / S.friction)) ^ 2
      * (exp (-t / (S.mass / S.friction)) - 1 + t / (S.mass / S.friction))
      = meanSquareDisplacement S T t / 2 := by
    have h2 : -t / (S.mass / S.friction) = -S.rate * t := by
      rw [Particle.rate]
      field_simp
    rw [mul_pow, sq_sqrt (div_nonneg hT S.mass_pos.le), h2, meanSquareDisplacement,
      Particle.rate]
    field_simp
    ring
  rw [e]
  push_cast
  ring

/-! ### Bounds -/

private theorem exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := quadratic_le_exp_of_nonneg hx
  have h2 : 0 < 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos x)]
  have h3 := mul_le_mul_of_nonneg_left h1 h2.le
  nlinarith [pow_nonneg hx 4]

private theorem sq_div_le_exp_neg_sub {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / (2 + 2 * x) ≤ exp (-x) - 1 + x := by
  have hmono : MonotoneOn (fun x => exp (-x) * (2 + 2 * x) - 2 + x ^ 2) (Ici 0) := by
    have hd : ∀ x : ℝ, HasDerivAt (fun x => exp (-x) * (2 + 2 * x) - 2 + x ^ 2)
        (2 * x * (1 - exp (-x))) x := fun x => by
      refine ((((hasDerivAt_neg x).exp.mul (((hasDerivAt_id x).const_mul 2).const_add 2)).sub_const
        2).add (hasDerivAt_pow 2 x)).congr_deriv ?_
      simp only [id]
      push_cast
      ring
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 2 * x * (1 - exp (-x)))
      (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have h1 : exp (-x) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt hx))
    exact mul_nonneg (mul_nonneg zero_le_two (le_of_lt hx)) (by linarith)
  have h := hmono self_mem_Ici hx hx
  simp only [neg_zero, exp_zero] at h
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- At short times the signal is at least the Gaussian `e^{-Δ²t²/2}`. -/
theorem exp_le_kuboSignal (hτ : 0 < τ) (ht : 0 ≤ t) :
    exp (-(Δ ^ 2 * t ^ 2 / 2)) ≤ kuboSignal Δ τ t := by
  refine exp_le_exp.2 (neg_le_neg ?_)
  have h := exp_neg_le_quadratic (div_nonneg ht hτ.le)
  rw [← neg_div] at h
  have h2 : exp (-t / τ) - 1 + t / τ ≤ (t / τ) ^ 2 / 2 := by linarith
  refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_
  have := hτ.ne'
  field_simp

/-- The signal is at least `e^{-Δ²τt}`. -/
theorem exp_mul_le_kuboSignal (hτ : 0 < τ) (ht : 0 ≤ t) :
    exp (-(Δ ^ 2 * τ * t)) ≤ kuboSignal Δ τ t := by
  refine exp_le_exp.2 (neg_le_neg ?_)
  have h : exp (-t / τ) ≤ 1 := by
    rw [neg_div]
    exact exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg ht hτ.le))
  have h2 : exp (-t / τ) - 1 + t / τ ≤ t / τ := by linarith
  refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_
  have := hτ.ne'
  field_simp

/-- The signal is at most `e^{Δ²τ²} e^{-Δ²τt}`. -/
theorem kuboSignal_le (hτ : 0 < τ) (Δ t : ℝ) :
    kuboSignal Δ τ t ≤ exp ((Δ * τ) ^ 2) * exp (-(Δ ^ 2 * τ * t)) := by
  rw [kuboSignal, ← exp_add]
  refine exp_le_exp.2 ?_
  have h := mul_nonneg (sq_nonneg (Δ * τ)) (exp_pos (-t / τ)).le
  have e : (Δ * τ) ^ 2 * (t / τ) = Δ ^ 2 * τ * t := by
    have := hτ.ne'
    field_simp
  nlinarith

/-! ### The two limits -/

/-- **Slow fluctuations**, `a = Δτ → ∞`: on the time scale `1/Δ` the signal is the Gaussian
`e^{-s²/2}`. -/
theorem tendsto_kuboSignal_slow {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun a => kuboSignal 1 a s) atTop (𝓝 (exp (-(s ^ 2 / 2)))) := by
  unfold kuboSignal
  refine (Tendsto.neg ?_).rexp
  have hlow : Tendsto (fun a : ℝ => s ^ 2 / (2 + 2 * (s / a))) atTop (𝓝 (s ^ 2 / 2)) := by
    have h := ((tendsto_const_nhds (x := s)).div_atTop tendsto_id).const_mul 2 |>.const_add 2
    rw [mul_zero, add_zero] at h
    exact (tendsto_const_nhds (x := s ^ 2)).div h two_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with a ha
  · have h := mul_le_mul_of_nonneg_left (sq_div_le_exp_neg_sub (div_nonneg hs ha.le))
      (sq_nonneg (1 * a))
    rw [← neg_div] at h
    refine le_of_eq_of_le ?_ h
    have := ha.ne'
    field_simp
  · have h := exp_neg_le_quadratic (div_nonneg hs ha.le)
    rw [← neg_div] at h
    have h2 : exp (-s / a) - 1 + s / a ≤ (s / a) ^ 2 / 2 := by linarith
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_
    have := ha.ne'
    field_simp

private theorem kuboSignal_fast_bounds {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    exp (-s) ≤ kuboSignal a 1 (s / a ^ 2) ∧ kuboSignal a 1 (s / a ^ 2) ≤ exp (-s + a ^ 2) := by
  have e : a ^ 2 * (s / a ^ 2) = s := mul_div_cancel₀ _ (pow_ne_zero _ ha.ne')
  have hx : 0 ≤ s / a ^ 2 := by positivity
  have h1 : exp (-(s / a ^ 2)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 hx)
  have h2 := exp_pos (-(s / a ^ 2))
  unfold kuboSignal
  simp only [mul_one, div_one]
  constructor <;> refine exp_le_exp.2 ?_ <;>
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg a), mul_nonneg (sq_nonneg a) h2.le]

/-- **Fast fluctuations**, `a = Δτ → 0`: on the long time scale `1/(Δ²τ)` the signal is `e^{-s}`. -/
theorem tendsto_kuboSignal_fast {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun a => kuboSignal a 1 (s / a ^ 2)) (𝓝[>] 0) (𝓝 (exp (-s))) := by
  have h : Tendsto (fun a : ℝ => exp (-s + a ^ 2)) (𝓝[>] 0) (𝓝 (exp (-s))) := by
    have hc : Continuous fun a : ℝ => exp (-s + a ^ 2) := by fun_prop
    have h := hc.tendsto 0
    rw [zero_pow two_ne_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with a ha
  · exact (kuboSignal_fast_bounds ha hs).1
  · exact (kuboSignal_fast_bounds ha hs).2

/-! ### The line shape -/

/-- **The line shape** `I(ω) = (1/π) ∫₀^∞ φ(t) cos ωt dt`. -/
noncomputable def kuboLine (Δ τ ω : ℝ) : ℝ :=
  π⁻¹ * ∫ t in Ioi 0, kuboSignal Δ τ t * cos (ω * t)

/-- The integral of the line shape converges absolutely. -/
theorem integrableOn_kuboSignal_mul_cos (hΔ : Δ ≠ 0) (hτ : 0 < τ) (ω : ℝ) :
    IntegrableOn (fun t => kuboSignal Δ τ t * cos (ω * t)) (Ioi 0) := by
  have h0 : 0 < Δ ^ 2 * τ := mul_pos (pow_two_pos_of_ne_zero hΔ) hτ
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 h0).const_mul (exp ((Δ * τ) ^ 2)))
    ((continuous_kuboSignal Δ τ).mul (by fun_prop : Continuous fun t : ℝ => cos (ω * t))
      |>.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (show 0 < kuboSignal Δ τ t from exp_pos _), neg_mul]
  exact (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans (kuboSignal_le hτ Δ t)

/-- On the frequency scale `Δ` the line depends only on `Δτ`. -/
theorem mul_kuboLine_slow (hΔ : 0 < Δ) (τ x : ℝ) :
    Δ * kuboLine Δ τ (Δ * x) = kuboLine 1 (Δ * τ) x := by
  have h := integral_comp_mul_left_Ioi (fun s => kuboSignal 1 (Δ * τ) s * cos (x * s)) 0 hΔ
  rw [mul_zero, smul_eq_mul] at h
  have e : (fun t => kuboSignal Δ τ t * cos (Δ * x * t))
      = fun t => kuboSignal 1 (Δ * τ) (Δ * t) * cos (x * (Δ * t)) := by
    funext t
    have h1 : kuboSignal 1 (Δ * τ) (Δ * t) = kuboSignal Δ τ t := by
      unfold kuboSignal
      rw [one_mul, neg_div, neg_div, mul_div_mul_left _ _ hΔ.ne']
    rw [h1, mul_comm Δ x, mul_assoc]
  rw [kuboLine, kuboLine, e, h, mul_left_comm, mul_inv_cancel_left₀ hΔ.ne']

/-- On the frequency scale `Δ²τ` the line depends only on `Δτ`. -/
theorem mul_kuboLine_fast (hΔ : 0 < Δ) (hτ : 0 < τ) (x : ℝ) :
    Δ ^ 2 * τ * kuboLine Δ τ (Δ ^ 2 * τ * x)
      = π⁻¹ * ∫ s in Ioi 0, kuboSignal (Δ * τ) 1 (s / (Δ * τ) ^ 2) * cos (x * s) := by
  have h0 : 0 < Δ ^ 2 * τ := mul_pos (pow_pos hΔ 2) hτ
  have h := integral_comp_mul_left_Ioi
    (fun s => kuboSignal (Δ * τ) 1 (s / (Δ * τ) ^ 2) * cos (x * s)) 0 h0
  rw [mul_zero, smul_eq_mul] at h
  have e : (fun t => kuboSignal Δ τ t * cos (Δ ^ 2 * τ * x * t))
      = fun t => kuboSignal (Δ * τ) 1 (Δ ^ 2 * τ * t / (Δ * τ) ^ 2)
          * cos (x * (Δ ^ 2 * τ * t)) := by
    funext t
    have h1 : Δ ^ 2 * τ * t / (Δ * τ) ^ 2 = t / τ := by
      have := hΔ.ne'
      have := hτ.ne'
      field_simp
    have h2 : kuboSignal (Δ * τ) 1 (t / τ) = kuboSignal Δ τ t := by
      simp only [kuboSignal, mul_one, neg_div, div_one]
    rw [h1, h2]
    ring_nf
  rw [kuboLine, e, h, mul_left_comm, mul_inv_cancel_left₀ h0.ne']

private theorem integral_gaussian_mul_cos (x : ℝ) :
    ∫ s in Ioi (0 : ℝ), exp (-(s ^ 2 / 2)) * cos (x * s)
      = √(2 * π) / 2 * exp (-(x ^ 2 / 2)) := by
  have heven : ∫ s : ℝ, exp (-(s ^ 2 / 2)) * cos (x * s)
      = 2 * ∫ s in Ioi (0 : ℝ), exp (-(s ^ 2 / 2)) * cos (x * s) := by
    rw [← integral_comp_abs (f := fun s => exp (-(s ^ 2 / 2)) * cos (x * s))]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    rcases abs_cases s with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hF := fourierIntegral_gaussian (b := (1 / 2 : ℂ)) (by norm_num) (x : ℂ)
  have hi : Integrable fun s : ℝ =>
      Complex.exp (Complex.I * x * s) * Complex.exp (-(1 / 2) * (s : ℂ) ^ 2) := by
    refine (integrable_cexp_neg_mul_sq (b := (1 / 2 : ℂ)) (by norm_num)).bdd_mul (c := 1)
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun s => ?_)
    rw [mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]
  have hre : ∫ s : ℝ, exp (-(s ^ 2 / 2)) * cos (x * s)
      = (∫ s : ℝ, Complex.exp (Complex.I * x * s)
          * Complex.exp (-(1 / 2) * (s : ℂ) ^ 2)).re := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hi]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    have e : Complex.exp (Complex.I * x * s) * Complex.exp (-(1 / 2) * (s : ℂ) ^ 2)
        = (exp (-(s ^ 2 / 2)) : ℝ) * Complex.exp ((x * s : ℝ) * Complex.I) := by
      rw [Complex.ofReal_exp, mul_comm]
      push_cast
      ring_nf
    simp only [e, RCLike.re_eq_complex_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hv : ((π : ℂ) / (1 / 2)) ^ (1 / 2 : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / (4 * (1 / 2)))
      = (√(2 * π) * exp (-(x ^ 2 / 2)) : ℝ) := by
    have h1 : (π : ℂ) / (1 / 2) = ((2 * π : ℝ) : ℂ) := by
      push_cast
      ring
    have h2 : ((2 * π : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (√(2 * π) : ℝ) := by
      rw [sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      push_cast
      ring_nf
    rw [h1, h2, Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hF, hv, Complex.ofReal_re, heven] at hre
  linarith

private theorem integral_exp_neg_mul_cos (x : ℝ) :
    ∫ s in Ioi (0 : ℝ), exp (-s) * cos (x * s) = (1 + x ^ 2)⁻¹ := by
  set z : ℂ := -1 + x * Complex.I with hz
  have hzr : z.re < 0 := by simp [hz]
  have hi := integrableOn_exp_mul_complex_Ioi hzr 0
  have h := integral_exp_mul_complex_Ioi hzr 0
  have e : ∀ s : ℝ, (Complex.exp (z * s)).re = exp (-s) * cos (x * s) := fun s => by
    rw [Complex.exp_re]
    simp [hz]
  simp only [← e]
  rw [← show ∫ s in Ioi (0 : ℝ), RCLike.re (Complex.exp (z * s))
    = ∫ s in Ioi (0 : ℝ), (Complex.exp (z * s)).re from rfl, integral_re hi, h]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, RCLike.re_eq_complex_re, hz,
    Complex.div_re, Complex.neg_re, Complex.one_re, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.neg_im, Complex.one_im]
  ring

/-- **A slowly fluctuating frequency**: the line is the Gaussian distribution of the
frequencies. -/
theorem tendsto_kuboLine_slow (x : ℝ) :
    Tendsto (fun a => kuboLine 1 a x) atTop (𝓝 (exp (-(x ^ 2 / 2)) / √(2 * π))) := by
  have h : Tendsto (fun a => ∫ s in Ioi 0, kuboSignal 1 a s * cos (x * s)) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), exp (-(s ^ 2 / 2)) * cos (x * s))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => exp (1 / 2) * exp (-(1 / 2) * s)) (Eventually.of_forall fun a =>
        ((continuous_kuboSignal 1 a).mul (by fun_prop : Continuous fun s : ℝ => cos (x * s))
          |>.aestronglyMeasurable)) ?_
      ((exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _) ?_
    · filter_upwards [eventually_ge_atTop 1] with a ha
      refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
      have hs0 : 0 ≤ s := le_of_lt hs
      have ha0 : 0 < a := one_pos.trans_le ha
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (show 0 < kuboSignal 1 a s from exp_pos _), ← exp_add]
      refine (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans
        (exp_le_exp.2 ?_)
      have h1 := mul_le_mul_of_nonneg_left (sq_div_le_exp_neg_sub (div_nonneg hs0 ha0.le))
        (sq_nonneg (1 * a))
      rw [← neg_div] at h1
      have h2 : (s - 1) / 2 ≤ (1 * a) ^ 2 * ((s / a) ^ 2 / (2 + 2 * (s / a))) := by
        have e : (1 * a) ^ 2 * ((s / a) ^ 2 / (2 + 2 * (s / a))) = s ^ 2 / (2 + 2 * (s / a)) := by
          have := ha0.ne'
          field_simp
        have h3 : s / a ≤ s := div_le_self hs0 ha
        have h4 : 0 ≤ s / a := div_nonneg hs0 ha0.le
        rw [e, le_div_iff₀ (by positivity)]
        rcases le_total s 1 with h5 | h5
        · nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h5) h4, sq_nonneg s]
        · nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h5)]
      linarith
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
      exact (tendsto_kuboSignal_slow (le_of_lt hs)).mul_const _
  have h2 := h.const_mul π⁻¹
  rw [integral_gaussian_mul_cos] at h2
  have e : π⁻¹ * (√(2 * π) / 2 * exp (-(x ^ 2 / 2))) = exp (-(x ^ 2 / 2)) / √(2 * π) := by
    have h4 : √(2 * π) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    have := pi_ne_zero
    field_simp
    rw [sq_sqrt (by positivity)]
  rwa [e] at h2

/-- **A rapidly fluctuating frequency**: on the scale `Δ²τ`, much smaller than `Δ`, the line tends
to a Lorentzian. -/
theorem tendsto_kuboLine_fast (x : ℝ) :
    Tendsto (fun a => π⁻¹ * ∫ s in Ioi 0, kuboSignal a 1 (s / a ^ 2) * cos (x * s)) (𝓝[>] 0)
      (𝓝 (π⁻¹ * (1 + x ^ 2)⁻¹)) := by
  refine Tendsto.const_mul _ ?_
  rw [← integral_exp_neg_mul_cos]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => exp 1 * exp (-1 * s))
    (Eventually.of_forall fun a => (((continuous_kuboSignal a 1).comp
      (by fun_prop : Continuous fun s : ℝ => s / a ^ 2)).mul
      (by fun_prop : Continuous fun s : ℝ => cos (x * s))).aestronglyMeasurable) ?_
    ((exp_neg_integrableOn_Ioi 0 one_pos).const_mul _) ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a ha
    refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (show 0 < kuboSignal a 1 (s / a ^ 2) from exp_pos _), ← exp_add]
    refine (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans
      ((kuboSignal_fast_bounds ha.1 (le_of_lt hs)).2.trans (exp_le_exp.2 ?_))
    have h := pow_le_one₀ (n := 2) ha.1.le ha.2.le
    linarith
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
    exact (tendsto_kuboSignal_fast (le_of_lt hs)).mul_const _

end PhysicsMath.QuantumMechanics.MagneticResonance

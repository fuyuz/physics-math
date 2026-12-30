module

public import PhysicsMath.QuantumMechanics.Spectral.Conservation
public import PhysicsMath.QuantumMechanics.Spectral.Momentum

/-!
# The free particle

The Hamiltonian of a free particle of mass `m` on the line is `H = p²/(2m)`, the function `p²/(2m)`
of the momentum observable. It is self-adjoint; in Fourier space the time evolution `e^{-itH/ħ}`
is multiplication by `e^{-iħ(2πk)²t/(2m)}`; the distribution of the momentum does not change in
time; and the mean position of a Schwartz wave packet moves with the velocity `⟨p⟩/m`.

## Physical input
The description of the system: the Hamiltonian of a free particle is `p²/(2m)`. This is an input,
not a postulate; the time evolution is the Schrödinger equation of
`Unbounded.IsUnboundedSchrodingerEvolution`.

## Main results
- `freeHamiltonian`, `freeHamiltonian_toL2`: it is `-(ħ²/2m) d²/dx²` on Schwartz functions
- `fourier_freeEvolution_ae`: **the time evolution in Fourier space**
- `momentum_distribution_free`: the distribution of the momentum is constant
- `toL2_freeSchwartz`: a Schwartz function stays a Schwartz function
- `position_mean_free`: **`⟨x⟩(t) = ⟨x⟩(0) + t ⟨p⟩/m`**

## Not covered
Initial states that are not Schwartz functions, for which the mean position need not exist. The
spreading of wave packets is proved in `Optics/Beams/Widths.lean` for beams of light, which obey
the same equation (`paraxialField_eq_freeSchwartz`).

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §2.2
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* II, §IX.7
-/

@[expose] public section

open MeasureTheory SchwartzMap FourierTransform LineDeriv
open scoped InnerProductSpace ComplexConjugate SchwartzMap ENNReal Real

namespace PhysicsMath.QuantumMechanics.Spectral

open Mathematics Unbounded HarmonicOscillator

/-- A free particle: its mass and the reduced Planck constant. -/
structure FreeParticle where
  /-- The mass. -/
  mass : ℝ
  /-- The reduced Planck constant. -/
  hbar : ℝ
  /-- The mass is positive. -/
  mass_pos : 0 < mass
  /-- The reduced Planck constant is positive. -/
  hbar_pos : 0 < hbar

variable (o : FreeParticle)

/-- The energy `p²/(2m)` as a function of the momentum. -/
noncomputable def kineticEnergy (p : ℝ) : ℝ := p ^ 2 / (2 * o.mass)

/-- The kinetic energy is measurable. -/
theorem measurable_kineticEnergy : Measurable (kineticEnergy o) := by
  unfold kineticEnergy
  fun_prop

/-- The projection-valued measure of the energy: the image of that of the momentum. -/
noncomputable def freeEnergyPVM :
    ProjectionValuedMeasure ℝ (Lp ℂ 2 (volume : Measure ℝ)) :=
  (momentumPVM o.hbar).map (kineticEnergy o) (measurable_kineticEnergy o)

/-- **The Hamiltonian** `p²/(2m)` of the free particle. -/
noncomputable def freeHamiltonian : UnboundedObservable (Lp ℂ 2 (volume : Measure ℝ)) :=
  ⟨positionIntegral (freeEnergyPVM o), isSelfAdjoint_positionIntegral _⟩

/-- The spectral measure of the Hamiltonian. -/
theorem observableMeasure_freeHamiltonian :
    observableMeasure (freeHamiltonian o) = freeEnergyPVM o :=
  spectralMeasure_positionIntegral _

/-- The distribution of the energy is the image of that of the momentum under `p ↦ p²/(2m)`. -/
theorem measure_freeHamiltonian (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    (observableMeasure (freeHamiltonian o)).measure ψ
      = ((observableMeasure (momentumObservable o.hbar)).measure ψ).map (kineticEnergy o) := by
  rw [observableMeasure_freeHamiltonian, observableMeasure_momentum]
  exact (momentumPVM o.hbar).measure_map (measurable_kineticEnergy o) ψ

/-- The time evolution `e^{-itH/ħ}` of the free particle. -/
noncomputable def freeEvolution (t : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (freeEnergyPVM o).unitaryGroup.U (t / o.hbar)

/-- The time evolution solves the Schrödinger equation of the free particle. -/
theorem isUnboundedSchrodingerEvolution_free {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hψ : ψ ∈ (freeHamiltonian o).1.domain) :
    IsUnboundedSchrodingerEvolution o.hbar (freeHamiltonian o) fun t => freeEvolution o t ψ := by
  have hg : (freeEnergyPVM o).unitaryGroup.generator = (freeHamiltonian o).1 :=
    (freeEnergyPVM o).generator_unitaryGroup
  have e : hamiltonianOfGroup (freeEnergyPVM o).unitaryGroup = freeHamiltonian o :=
    Subtype.ext hg
  have h := isUnboundedSchrodingerEvolution_unitaryGroup (freeEnergyPVM o).unitaryGroup
    o.hbar_pos (hg ▸ hψ)
  rwa [e] at h

/-- The phase `e^{-iħ(2πk)²t/(2m)}` collected by the wave number `k`. -/
noncomputable def freePhase (t k : ℝ) : ℂ :=
  Complex.exp (((-(o.hbar * (2 * π * k) ^ 2 * t / (2 * o.mass)) : ℝ) : ℂ) * Complex.I)

/-- The phase is `e^{-itE/ħ}` with `E = p²/(2m)` and `p = 2πħk`. -/
theorem freePhase_eq (t k : ℝ) :
    freePhase o t k = phase (t / o.hbar) (kineticEnergy o (2 * π * o.hbar * k)) := by
  have hħ := o.hbar_pos.ne'
  have hm := o.mass_pos.ne'
  rw [freePhase, phase, kineticEnergy]
  congr 3
  field_simp

/-- The phase is bounded and measurable. -/
theorem isBddMeasurable_freePhase (t : ℝ) : IsBddMeasurable (freePhase o t) := by
  refine ⟨by unfold freePhase; fun_prop, 1, fun k => ?_⟩
  rw [freePhase, Complex.norm_exp_ofReal_mul_I]

/-- The time evolution is a multiplication operator in Fourier space. -/
theorem fourier_freeEvolution (t : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    fourierL2 (freeEvolution o t ψ) = mulCLM (freePhase o t) (fourierL2 ψ) := by
  have h1 := isBddMeasurable_phase (t / o.hbar)
  have h2 : IsBddMeasurable (phase (t / o.hbar) ∘ kineticEnergy o) := by
    obtain ⟨C, hC⟩ := h1.bound
    exact ⟨h1.measurable.comp (measurable_kineticEnergy o), C, fun x => hC _⟩
  rw [freeEvolution, ProjectionValuedMeasure.unitaryGroup_apply, freeEnergyPVM,
    ProjectionValuedMeasure.integral_map _ (measurable_kineticEnergy o) h1, momentumPVM,
    ProjectionValuedMeasure.integral_unitaryConj_apply _ _ h2,
    integral_multiplicationPVM _ h2, fourierL2.apply_symm_apply]
  have e : (phase (t / o.hbar) ∘ kineticEnergy o) ∘ (fun k => 2 * π * o.hbar * k)
      = freePhase o t := by
    funext k
    exact (freePhase_eq o t k).symm
  rw [e]
  rfl

/-- **The time evolution in Fourier space**: `(𝓕ψ_t)(k) = e^{-iħ(2πk)²t/(2m)} (𝓕ψ)(k)`. -/
theorem fourier_freeEvolution_ae (t : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    fourierL2 (freeEvolution o t ψ) =ᵐ[volume] fun k => freePhase o t k * fourierL2 ψ k := by
  rw [fourier_freeEvolution]
  exact mulCLM_ae (isBddMeasurable_freePhase o t) _

/-- **The distribution of the momentum of a free particle does not change in time**. -/
theorem momentum_distribution_free (t : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    (observableMeasure (momentumObservable o.hbar)).measure (freeEvolution o t ψ)
      = (observableMeasure (momentumObservable o.hbar)).measure ψ := by
  refine measure_apply_eq_of_commute _ (freeEvolution o t) (fun s χ hs => ?_) ψ
  rw [observableMeasure_momentum]
  set E := momentumPVM o.hbar with hE
  have h1 := isBddMeasurable_phase (t / o.hbar)
  have h2 : IsBddMeasurable (phase (t / o.hbar) ∘ kineticEnergy o) := by
    obtain ⟨C, hC⟩ := h1.bound
    exact ⟨h1.measurable.comp (measurable_kineticEnergy o), C, fun x => hC _⟩
  have e : ∀ φ, freeEvolution o t φ = E.integral (phase (t / o.hbar) ∘ kineticEnergy o) φ := by
    intro φ
    rw [freeEvolution, ProjectionValuedMeasure.unitaryGroup_apply, freeEnergyPVM,
      ProjectionValuedMeasure.integral_map _ (measurable_kineticEnergy o) h1]
  rw [e, e, ← E.integral_indicator hs, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    (E.commute_integral (IsBddMeasurable.indicator hs) h2).eq]

/-! ### Schwartz wave packets -/

/-- The phase has temperate growth, so it maps Schwartz functions to Schwartz functions. -/
theorem hasTemperateGrowth_freePhase (t : ℝ) : (freePhase o t).HasTemperateGrowth := by
  have h : Function.HasTemperateGrowth
      (fun k : ℝ => -(o.hbar * (2 * π * k) ^ 2 * t / (2 * o.mass))) := by
    have e : (fun k : ℝ => -(o.hbar * (2 * π * k) ^ 2 * t / (2 * o.mass)))
        = fun k => (-(o.hbar * (2 * π) ^ 2 * t / (2 * o.mass))) * k ^ 2 := by
      funext k
      ring
    rw [e]
    exact (Function.HasTemperateGrowth.const _).mul (Function.HasTemperateGrowth.id'.pow 2)
  exact Complex.hasTemperateGrowth_exp_mul_I.comp h

/-- The wave function at time `t` of a Schwartz wave packet. -/
noncomputable def freeSchwartz (t : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  𝓕⁻ (smulLeftCLM ℂ (freePhase o t) (𝓕 f))

/-- The Fourier transform of the wave packet at time `t`. -/
theorem fourier_freeSchwartz (t : ℝ) (f : 𝓢(ℝ, ℂ)) :
    𝓕 (freeSchwartz o t f) = smulLeftCLM ℂ (freePhase o t) (𝓕 f) :=
  FourierTransform.fourier_fourierInv_eq _

/-- The values of the Fourier transform of the wave packet at time `t`. -/
theorem fourier_freeSchwartz_apply (t : ℝ) (f : 𝓢(ℝ, ℂ)) (k : ℝ) :
    𝓕 (freeSchwartz o t f) k = freePhase o t k * 𝓕 f k := by
  rw [fourier_freeSchwartz, smulLeftCLM_apply_apply (hasTemperateGrowth_freePhase o t),
    smul_eq_mul]

/-- **A Schwartz wave packet stays a Schwartz function**. -/
theorem toL2_freeSchwartz (t : ℝ) (f : 𝓢(ℝ, ℂ)) :
    toL2 (freeSchwartz o t f) = freeEvolution o t (toL2 f) := by
  have hF : ∀ g : 𝓢(ℝ, ℂ), fourierL2 (toL2 g) = toL2 (𝓕 g) := fun g =>
    SchwartzMap.toLp_fourier_eq g
  refine fourierL2.injective (Lp.ext ?_)
  refine Filter.EventuallyEq.trans ?_ (fourier_freeEvolution_ae o t _).symm
  rw [hF, hF]
  filter_upwards [(𝓕 (freeSchwartz o t f)).coeFn_toLp two_ne_zero volume,
    (𝓕 f).coeFn_toLp two_ne_zero volume] with k h1 h2
  change toL2 (𝓕 (freeSchwartz o t f)) k = _ at h1
  change toL2 (𝓕 f) k = _ at h2
  rw [h1, h2, fourier_freeSchwartz_apply]

/-- `𝓕(x g) = (i/2π) d(𝓕g)/dk`. -/
theorem fourier_positionOp (g : 𝓢(ℝ, ℂ)) :
    𝓕 (positionOp g) = (Complex.I / (2 * π)) • derivOp (𝓕 g) := by
  have hd : derivOp (𝓕 g) = ∂_{(1 : ℝ)} (𝓕 g) := by
    ext x
    rw [derivOp_apply, lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  have e : smulLeftCLM ℂ (fun y : ℝ => inner ℝ y (1 : ℝ)) g = positionOp g := by
    have e' : (fun y : ℝ => inner ℝ y (1 : ℝ)) = fun y => y := by
      funext y
      simp
    ext x
    rw [e', positionOp_apply, smulLeftCLM_apply_apply Function.HasTemperateGrowth.id',
      Complex.real_smul]
  rw [hd, lineDerivOp_fourier_eq, e,
    show 𝓕 ((-(2 * π * Complex.I)) • positionOp g) = (-(2 * π * Complex.I)) • 𝓕 (positionOp g)
      from FourierTransform.fourier_smul _ _, smul_smul]
  have h : Complex.I / (2 * π) * -(2 * π * Complex.I) = 1 := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    rw [Complex.I_sq, neg_neg]
  rw [h, one_smul]

/-- The derivative of the Fourier transform at time `t`. -/
theorem derivOp_fourier_freeSchwartz (t : ℝ) (f : 𝓢(ℝ, ℂ)) (k : ℝ) :
    derivOp (𝓕 (freeSchwartz o t f)) k
      = freePhase o t k * (derivOp (𝓕 f) k
        - Complex.I * (o.hbar * (2 * π) ^ 2 * t / o.mass * k) * 𝓕 f k) := by
  have e : ⇑(𝓕 (freeSchwartz o t f) : 𝓢(ℝ, ℂ)) = fun k => freePhase o t k * 𝓕 f k :=
    funext (fourier_freeSchwartz_apply o t f)
  have h1 : HasDerivAt (fun k : ℝ => -(o.hbar * (2 * π * k) ^ 2 * t / (2 * o.mass)))
      (-(o.hbar * (2 * π) ^ 2 * t / o.mass * k)) k := by
    have h := ((hasDerivAt_pow 2 k).const_mul
      (-(o.hbar * (2 * π) ^ 2 * t / (2 * o.mass))))
    have e1 : (fun k : ℝ => -(o.hbar * (2 * π * k) ^ 2 * t / (2 * o.mass)))
        = fun k => -(o.hbar * (2 * π) ^ 2 * t / (2 * o.mass)) * k ^ 2 := by
      funext x
      ring
    rw [e1]
    refine h.congr_deriv ?_
    have hm := o.mass_pos.ne'
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
  have h2 : HasDerivAt (freePhase o t)
      (freePhase o t k * (((-(o.hbar * (2 * π) ^ 2 * t / o.mass * k) : ℝ) : ℂ) * Complex.I)) k :=
    (h1.ofReal_comp.mul_const Complex.I).cexp
  have h3 := h2.mul ((𝓕 f).hasDerivAt k)
  rw [derivOp_apply, e, show (fun k => freePhase o t k * 𝓕 f k)
      = freePhase o t * ⇑(𝓕 f : 𝓢(ℝ, ℂ)) from rfl,
    h3.deriv, derivOp_apply]
  push_cast
  ring

/-- **The mean position moves uniformly**: `⟨x⟩(t) = ⟨x⟩(0) + t ⟨p⟩/m`, for a Schwartz wave
packet. -/
theorem position_mean_free (t : ℝ) (f : 𝓢(ℝ, ℂ)) :
    ⟪toL2 (freeSchwartz o t f), toL2 (positionOp (freeSchwartz o t f))⟫_ℂ
      = ⟪toL2 f, toL2 (positionOp f)⟫_ℂ
        + (t / o.mass : ℝ) * ⟪toL2 f, toL2 (momentumOp ⟨o.mass, 1, o.hbar, o.mass_pos, one_pos,
            o.hbar_pos⟩ f)⟫_ℂ := by
  -- Plancherel's theorem.
  have plancherel : ∀ g h : 𝓢(ℝ, ℂ),
      ⟪toL2 g, toL2 h⟫_ℂ = ∫ k, conj (𝓕 g k) * 𝓕 h k := by
    intro g h
    rw [← inner_toL2, ← fourierL2.inner_map_map,
      show fourierL2 (toL2 g) = toL2 (𝓕 g) from SchwartzMap.toLp_fourier_eq g,
      show fourierL2 (toL2 h) = toL2 (𝓕 h) from SchwartzMap.toLp_fourier_eq h]
  have hint : ∀ g h : 𝓢(ℝ, ℂ), Integrable fun k => conj (g k) * h k := by
    intro g h
    refine (L2.integrable_inner (𝕜 := ℂ) (toL2 g) (toL2 h)).congr ?_
    filter_upwards [g.coeFn_toLp two_ne_zero volume, h.coeFn_toLp two_ne_zero volume] with x h1 h2
    change toL2 g x = _ at h1
    change toL2 h x = _ at h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  set o' : Oscillator := ⟨o.mass, 1, o.hbar, o.mass_pos, one_pos, o.hbar_pos⟩ with ho'
  rw [plancherel, plancherel, plancherel, ← integral_const_mul]
  have hi1 : Integrable fun k => conj (𝓕 f k) * 𝓕 (positionOp f) k := hint _ _
  have hi2 : Integrable fun k => ((t / o.mass : ℝ) : ℂ) * (conj (𝓕 f k) * 𝓕 (momentumOp o' f) k) :=
    (hint _ _).const_mul _
  rw [← integral_add hi1 hi2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp only [fourier_positionOp, fourier_momentumOp, smul_apply, smul_eq_mul]
  rw [derivOp_fourier_freeSchwartz, fourier_freeSchwartz_apply, map_mul]
  have hphase : conj (freePhase o t k) * freePhase o t k = 1 := by
    rw [Complex.conj_mul', freePhase, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm : (o.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr o.mass_pos.ne'
  have hħ : o'.hbar = o.hbar := rfl
  rw [hħ]
  have key : ∀ a b c : ℂ, conj (freePhase o t k) * a * (b * (freePhase o t k * c))
      = a * (b * c) := by
    intro a b c
    linear_combination (a * b * c) * hphase
  rw [key]
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- **The Hamiltonian on Schwartz functions** is `p²/(2m) = -(ħ²/2m) d²/dx²`. -/
theorem freeHamiltonian_toL2 (f : 𝓢(ℝ, ℂ)) :
    ∃ h : toL2 f ∈ (freeHamiltonian o).1.domain,
      (freeHamiltonian o).1 ⟨toL2 f, h⟩
        = toL2 ((-((o.hbar : ℂ) ^ 2 / (2 * o.mass))) • derivOp (derivOp f)) := by
  set g := (-((o.hbar : ℂ) ^ 2 / (2 * o.mass))) • derivOp (derivOp f) with hg
  set o' : Oscillator := ⟨o.mass, 1, o.hbar, o.mass_pos, one_pos, o.hbar_pos⟩ with ho'
  have hF : ∀ g : 𝓢(ℝ, ℂ), fourierL2 (toL2 g) = toL2 (𝓕 g) := fun g =>
    SchwartzMap.toLp_fourier_eq g
  have hgp : g = (2 * (o.mass : ℂ))⁻¹ • momentumOp o' (momentumOp o' f) := by
    have hI : (-(Complex.I * o.hbar)) * (-(Complex.I * o.hbar)) = -((o.hbar : ℂ) ^ 2) := by
      linear_combination ((o.hbar : ℂ) ^ 2) * Complex.I_sq
    rw [hg]
    simp only [momentumOp, ho', LinearMap.smul_apply, map_smul, smul_smul]
    congr 1
    rw [hI]
    ring
  have hfg : ∀ k, 𝓕 g k
      = (kineticEnergy o (2 * π * o.hbar * k) : ℂ) * 𝓕 f k := by
    intro k
    rw [hgp, show 𝓕 ((2 * (o.mass : ℂ))⁻¹ • momentumOp o' (momentumOp o' f))
        = (2 * (o.mass : ℂ))⁻¹ • 𝓕 (momentumOp o' (momentumOp o' f)) from
      FourierTransform.fourier_smul _ _, smul_apply, fourier_momentumOp, fourier_momentumOp,
      kineticEnergy, smul_eq_mul]
    have hħ : o'.hbar = o.hbar := rfl
    rw [hħ]
    push_cast
    ring
  have hae : toL2 (𝓕 g) =ᵐ[volume] fun k =>
      ((kineticEnergy o (2 * π * o.hbar * k) : ℝ) : ℂ) * fourierL2 (toL2 f) k := by
    rw [hF]
    filter_upwards [(𝓕 g).coeFn_toLp two_ne_zero volume, (𝓕 f).coeFn_toLp two_ne_zero volume]
      with k h1 h2
    change toL2 (𝓕 g) k = _ at h1
    change toL2 (𝓕 f) k = _ at h2
    rw [h1, h2, hfg]
  have hgm : Measurable (kineticEnergy o ∘ fun k => 2 * π * o.hbar * k) :=
    (measurable_kineticEnergy o).comp (measurable_momentumFun _)
  have hm : fourierL2 (toL2 f) ∈ (multiplicationPMap (ν := volume) hgm).domain :=
    (mem_domain_multiplicationPMap_iff _ _).mpr ((Lp.memLp _).ae_eq hae)
  -- `H = 𝓕⁻¹ (multiplication by the energy) 𝓕`.
  have hpvm : freeEnergyPVM o = (multiplicationPVM hgm).unitaryConj fourierL2.symm := by
    refine ProjectionValuedMeasure.ext_of_measurable fun s hs => ?_
    rw [freeEnergyPVM, ProjectionValuedMeasure.map_proj _ _ hs, momentumPVM]
    have : (multiplicationPVM (ν := volume) (measurable_momentumFun o.hbar)).proj
          (kineticEnergy o ⁻¹' s) = (multiplicationPVM (ν := volume) hgm).proj s := by
      refine ContinuousLinearMap.ext fun ψ => Lp.ext ?_
      refine (proj_multiplicationPVM_ae (measurable_momentumFun _)
        (measurable_kineticEnergy o hs) ψ).trans ?_
      exact (proj_multiplicationPVM_ae hgm hs ψ).symm
    change fourierL2.symm.conjStarAlgEquiv _ = fourierL2.symm.conjStarAlgEquiv _
    rw [this]
  have hmult : spectralMeasure (isSelfAdjoint_multiplicationPMap (ν := volume) hgm)
      = multiplicationPVM hgm := spectralMeasure_multiplicationPMap hgm
  have h : toL2 f ∈ (freeHamiltonian o).1.domain := by
    change toL2 f ∈ (freeEnergyPVM o).domain fun x : ℝ => (x : ℂ)
    rw [hpvm, ProjectionValuedMeasure.mem_domain_unitaryConj]
    exact hm
  refine ⟨h, ?_⟩
  have key : ∀ (F : ProjectionValuedMeasure ℝ (Lp ℂ 2 (volume : Measure ℝ)))
      (_ : F = (multiplicationPVM hgm).unitaryConj fourierL2.symm)
      (hF' : toL2 f ∈ (positionIntegral F).domain),
      positionIntegral F ⟨toL2 f, hF'⟩ = toL2 g := by
    rintro F rfl hF'
    rw [ProjectionValuedMeasure.integralPMap_unitaryConj]
    refine (LinearIsometryEquiv.symm_apply_eq _).mpr ?_
    rw [hF g]
    exact Lp.ext ((multiplicationPMap_ae hgm ⟨_, hm⟩).trans hae.symm)
  exact key _ hpvm h

end PhysicsMath.QuantumMechanics.Spectral

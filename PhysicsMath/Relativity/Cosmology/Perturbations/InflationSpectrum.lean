module

public import PhysicsMath.Relativity.Cosmology.Fluctuations.GravitationalWaves
public import PhysicsMath.Relativity.Cosmology.Fluctuations.Tilt
public import PhysicsMath.Relativity.Cosmology.Inflation.PowerLaw
public import PhysicsMath.Relativity.Cosmology.Perturbations.CurvaturePerturbation

/-!
# The quantum origin of the perturbations, and the ratio of gravitational waves

The curvature perturbation `ℛ = v/z` of `CurvaturePerturbation.lean` is quantized like the massless
field of a universe with the scale factor `|z|`: its spectrum is `P_ℛ = (k³/2π²) |v/z|²` with
`v'' + (k² - z''/z) v = 0`, `v v̄' - v̄ v' = i`, in the vacuum of the short waves. If `φ₀'/ℋ = c`
is constant, `z ∝ a`, the modes are those of a massless field and `P_ℛ = P_φ/c²`.

In power-law inflation, `a = (x⁰)^p` with `p > 1`, `c² = 2/(κp)`: `P_ℛ = (κp/2) P_φ ∝
k^(-2/(p-1))`, and the gravitational waves of the same universe have `P_T/P_ℛ = 16/p`. With
`s = 1 - n_s = 2/(p - 1)` this is `16 s/(s + 2)`: a spectrum as tilted as the observed one comes
with far stronger waves than observed, so **the exponential potential is excluded**.

## Physical assumptions
- Einstein's equation, through `IsRollingBackground` and the equations of the perturbations.

## Inputs
The action `½ ∫ (v'² - (∂v)² + (z''/z) v²)` of the perturbation `v`, which fixes the size of the
quantum fluctuations through `v v̄' - v̄ v' = i` (`ModeOscillator.lean`); **that it is the second
order of the action of gravity with the field is not derived here**. The vacuum of the short waves.
For the gravitational waves the inputs of `GravitationalWaves.lean`. The measured tilt and the
measured bound on the waves (Planck; BICEP/Keck), as hypotheses of `powerLaw_excluded`.

## Approximations
The spectra are those of the linear theory, at late times; reheating and the later evolution of
the waves and of `ℛ` are not considered here.

## Main definitions
- `curvatureSpectrum`
- `powerLawConformalScaleFactor`, `powerLawConformalField`

## Main results
- `curvatureSpectrum_of_const`: `P_ℛ = P_φ/c²`
- `isRollingBackground_powerLaw`: the exact solution in conformal time
- `exists_powerLaw_spectra`: `P_ℛ → (κp/2) P₁ k^(-2/(p-1))`, `P_T → 8κ P₁ k^(-2/(p-1))`
- `powerLaw_tensor_div_curvature`: `P_T/P_ℛ = 16/p`
- `powerLaw_ratio_of_tilt`, `tendsto_powerLaw_ratio_div_tilt`
- `powerLaw_excluded`

## Not covered
The derivation of the action of the perturbations, slow-roll expansions, other potentials,
interactions and reheating, the spectrum of the background light.

## References
- A. H. Guth, S.-Y. Pi, *Fluctuations in the New Inflationary Universe*, Phys. Rev. Lett. 49, 1110
  (1982)
- F. Lucchin, S. Matarrese, *Power-law inflation*, Phys. Rev. D 32, 1316 (1985)
- M. Sasaki, *Large Scale Quantum Fluctuations in the Inflationary Universe*, Prog. Theor. Phys.
  76, 1036 (1986)
- Planck Collaboration, *Planck 2018 results. X. Constraints on inflation*, Astron. Astrophys.
  641, A10 (2020)
- BICEP/Keck Collaboration, *Improved Constraints on Primordial Gravitational Waves using Planck,
  WMAP, and BICEP/Keck Observations through the 2018 Observing Season*, Phys. Rev. Lett. 127,
  151301 (2021)
-/

@[expose] public section

open scoped ContDiff Topology ComplexConjugate Real
open Filter Set PhysicsMath.Mathematics

namespace PhysicsMath.Relativity.Cosmology

variable {a : ScaleFactor} {κ k η c p : ℝ} {V φ₀ : ℝ → ℝ} {u v : ℝ → ℂ}

/-- The **spectrum of the curvature perturbation** `P_ℛ = (k³/2π²) |v/z|²` with the mode `v` of
`v = z ℛ`. -/
noncomputable def curvatureSpectrum (hb : IsRollingBackground a κ V φ₀) (v : ℝ → ℂ) (k η : ℝ) :
    ℝ :=
  fluctuationSpectrum (curvatureScaleFactor hb) v k η

/-! ### A constant ratio `φ₀'/ℋ` -/

theorem curvatureScaleFactor_of_const (hb : IsRollingBackground a κ V φ₀)
    (hc : ∀ η ∈ a.times, deriv φ₀ η / hubbleRate a η = c) (hη : η ∈ a.times) :
    (curvatureScaleFactor hb).toFun η = |c| * a.toFun η := by
  change |a.toFun η * deriv φ₀ η / hubbleRate a η| = _
  rw [mul_div_assoc, hc η hη, abs_mul, abs_of_pos (a.pos η hη), mul_comm]

/-- If `φ₀'/ℋ` is constant, the modes of `v` are those of a massless field. -/
theorem modeCoefficient_curvature_of_const (hb : IsRollingBackground a κ V φ₀)
    (hc : ∀ η ∈ a.times, deriv φ₀ η / hubbleRate a η = c) (hη : η ∈ a.times) (k : ℝ) :
    modeCoefficient (curvatureScaleFactor hb) 0 k η = modeCoefficient a 0 k η := by
  have hc0 : |c| ≠ 0 := by
    rw [abs_ne_zero, ← hc η hη]
    exact div_ne_zero (hb.rolling η hη) (hb.hubble_ne η hη)
  have e : ∀ s ∈ a.times, (curvatureScaleFactor hb).toFun =ᶠ[𝓝 s] fun t => |c| * a.toFun t :=
    fun s hs => Filter.eventuallyEq_of_mem (a.isOpen_times.mem_nhds hs) fun t ht =>
      curvatureScaleFactor_of_const hb hc ht
  have e1 : deriv (curvatureScaleFactor hb).toFun =ᶠ[𝓝 η] fun t => |c| * deriv a.toFun t :=
    Filter.eventuallyEq_of_mem (a.isOpen_times.mem_nhds hη) fun s hs =>
      (e s hs).deriv_eq.trans (deriv_const_mul_field _)
  have e2 : deriv (deriv (curvatureScaleFactor hb).toFun) η = |c| * deriv (deriv a.toFun) η :=
    e1.deriv_eq.trans (deriv_const_mul_field _)
  simp only [modeCoefficient, Pi.zero_apply, mul_zero, e2,
    curvatureScaleFactor_of_const hb hc hη, mul_div_mul_left _ _ hc0]

/-- **For a constant `φ₀'/ℋ = c` the spectrum of `ℛ` is that of the massless field over `c²`.** -/
theorem curvatureSpectrum_of_const (hb : IsRollingBackground a κ V φ₀)
    (hc : ∀ η ∈ a.times, deriv φ₀ η / hubbleRate a η = c) (hη : η ∈ a.times) (v : ℝ → ℂ) :
    curvatureSpectrum hb v k η = fluctuationSpectrum a v k η / c ^ 2 := by
  rw [curvatureSpectrum, fluctuationSpectrum, fluctuationSpectrum,
    curvatureScaleFactor_of_const hb hc hη, Complex.ofReal_mul, Complex.normSq_div,
    Complex.normSq_mul, Complex.normSq_ofReal, abs_mul_abs_self, Complex.normSq_div]
  ring

/-- The formula `P_φ/c²` with the modes of exponential expansion tends to `(H/2π)²/c²`. No rolling
field expands exactly exponentially: this is the leading order of a slow roll. -/
theorem tendsto_fluctuationSpectrum_deSitter_div_sq {H : ℝ} (hH : 0 < H) (hk : 0 < k) (c : ℝ) :
    Tendsto (fun η => fluctuationSpectrum (deSitterScaleFactor H hH) (bunchDavies k) k η / c ^ 2)
      (𝓝[<] 0) (𝓝 ((H / (2 * π)) ^ 2 / c ^ 2)) :=
  (tendsto_fluctuationSpectrum_deSitter hH hk).div_const _

/-! ### Power-law inflation -/

/-- The scale factor of power-law inflation `a = (x⁰)^p` as a function of the conformal time:
`a = ((p - 1)(-η))^(-p/(p - 1))` (`powerLaw_eq_powerConformal`). -/
noncomputable def powerLawConformalScaleFactor (p : ℝ) (hp : 1 < p) : ScaleFactor :=
  powerConformalScaleFactor ((p - 1) ^ (-(p / (p - 1)))) (3 / 2 + 1 / (p - 1))
    (Real.rpow_pos_of_pos (sub_pos.2 hp) _)

/-- The field of power-law inflation as a function of the conformal time. -/
noncomputable def powerLawConformalField (p κ η : ℝ) : ℝ :=
  powerLawField p κ (((p - 1) * -η) ^ (-(p - 1)⁻¹))

private theorem powerLawConformalScaleFactor_apply (hp : 1 < p) (hη : η < 0) :
    (powerLawConformalScaleFactor p hp).toFun η = ((p - 1) * -η) ^ (-(p / (p - 1))) := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have he : (1 / 2 - (3 / 2 + 1 / (p - 1)) : ℝ) = -(p / (p - 1)) := by
    have := hp1.ne'
    field_simp
    ring
  change (p - 1) ^ (-(p / (p - 1))) * (-η) ^ (1 / 2 - (3 / 2 + 1 / (p - 1)) : ℝ) = _
  rw [he, ← Real.mul_rpow hp1.le (neg_pos.2 hη).le]

private theorem hubbleRate_powerLawConformal (hp : 1 < p) (hη : η < 0) :
    hubbleRate (powerLawConformalScaleFactor p hp) η = p / ((p - 1) * -η) := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hX : 0 < (p - 1) * -η := mul_pos hp1 (neg_pos.2 hη)
  have h1 : HasDerivAt (fun s : ℝ => (p - 1) * -s) (-(p - 1)) η := by
    simpa using (hasDerivAt_neg η).const_mul (p - 1)
  have e : (powerLawConformalScaleFactor p hp).toFun
      =ᶠ[𝓝 η] fun s => ((p - 1) * -s) ^ (-(p / (p - 1))) :=
    Filter.eventuallyEq_of_mem (Iio_mem_nhds hη) fun s hs =>
      powerLawConformalScaleFactor_apply hp hs
  rw [hubbleRate, e.deriv_eq, (h1.rpow_const (Or.inl hX.ne')).deriv,
    powerLawConformalScaleFactor_apply hp hη, Real.rpow_sub_one hX.ne']
  have hr := (Real.rpow_pos_of_pos hX (-(p / (p - 1)))).ne'
  generalize ((p - 1) * -η) ^ (-(p / (p - 1))) = r at hr ⊢
  have := hp1.ne'
  have := hη.ne
  field_simp

private theorem hasDerivAt_powerLawConformalField (hp : 1 < p) (hη : η < 0) :
    HasDerivAt (powerLawConformalField p κ) (√(2 * p / κ) / ((p - 1) * -η)) η := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have h1 : HasDerivAt (fun s : ℝ => (p - 1) * -s) (-(p - 1)) η := by
    simpa using (hasDerivAt_neg η).const_mul (p - 1)
  have e : powerLawConformalField p κ
      =ᶠ[𝓝 η] fun s => √(2 * p / κ) * (-(p - 1)⁻¹ * Real.log ((p - 1) * -s)) :=
    Filter.eventuallyEq_of_mem (Iio_mem_nhds hη) fun s (hs : s < 0) => by
      rw [powerLawConformalField, powerLawField, Real.log_rpow (mul_pos hp1 (neg_pos.2 hs))]
  refine ((((h1.log (mul_pos hp1 (neg_pos.2 hη)).ne').const_mul _).const_mul
    _).congr_of_eventuallyEq e).congr_deriv ?_
  have := hp1.ne'
  have := hη.ne
  field_simp

/-- **Power-law inflation in conformal time** is a rolling background of the exponential
potential with `λ = √(2/p)`. -/
theorem isRollingBackground_powerLaw (hp : 1 < p) (hκ : 0 < κ) :
    IsRollingBackground (powerLawConformalScaleFactor p hp) κ
      (exponentialPotential (p * (3 * p - 1) / κ) √(2 / p) κ) (powerLawConformalField p κ) := by
  have hp0 : 0 < p := one_pos.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hf : ∀ η < 0, deriv (powerLawConformalField p κ) η = √(2 * p / κ) / ((p - 1) * -η) :=
    fun η hη => (hasDerivAt_powerLawConformalField hp hη).deriv
  have hsq : √(2 * p / κ) ^ 2 = 2 * p / κ := Real.sq_sqrt (by positivity)
  have hs : 0 < √(2 * p / κ) := Real.sqrt_pos.2 (by positivity)
  have hV : Differentiable ℝ (exponentialPotential (p * (3 * p - 1) / κ) √(2 / p) κ) := by
    unfold exponentialPotential
    fun_prop
  refine ⟨⟨?_, fun _ _ => hV _, fun η (hη : η < 0) => ?_, fun η (hη : η < 0) => ?_⟩, hκ.ne',
    fun η (hη : η < 0) => ?_, fun η (hη : η < 0) => ?_⟩
  · intro η (hη : η < 0)
    have hX : (p - 1) * -η ≠ 0 := (mul_pos hp1 (neg_pos.2 hη)).ne'
    have h1 : ContDiffAt ℝ ∞ (fun s : ℝ => (p - 1) * -s) η :=
      contDiffAt_const.mul contDiffAt_id.neg
    have h2 := h1.rpow_const_of_ne (p := -(p - 1)⁻¹) hX
    have h3 := h2.log (Real.rpow_pos_of_pos (mul_pos hp1 (neg_pos.2 hη)) _).ne'
    exact (contDiffAt_const.mul h3).contDiffWithinAt
  · have hX : 0 < (p - 1) * -η := mul_pos hp1 (neg_pos.2 hη)
    have hlam : (2 : ℝ) / √(2 / p) ^ 2 = p := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    have hτ : 0 < ((p - 1) * -η) ^ (-(p - 1)⁻¹) := Real.rpow_pos_of_pos hX _
    have eV := exponentialPotential_powerLawField (p * (3 * p - 1) / κ)
      (lam := √(2 / p)) (Real.sqrt_pos.2 (by positivity)) hκ hτ
    rw [hlam] at eV
    -- `a² V = V₀/((p - 1)(-η))²`
    have e : (powerLawConformalScaleFactor p hp).toFun η
        = ((p - 1) * -η) ^ (-(p - 1)⁻¹) / ((p - 1) * -η) := by
      have h : -(p / (p - 1)) = -(p - 1)⁻¹ - 1 := by
        have := hp1.ne'
        field_simp
        ring
      rw [powerLawConformalScaleFactor_apply hp hη, h, Real.rpow_sub_one hX.ne']
    rw [hubbleRate_powerLawConformal hp hη, hf η hη, e, powerLawConformalField, eV, div_pow,
      div_pow, hsq]
    have ht := hτ.ne'
    generalize ((p - 1) * -η) ^ (-(p - 1)⁻¹) = t at ht ⊢
    have := hκ.ne'
    have := hp1.ne'
    have := hη.ne
    field_simp
    ring
  · have hd : HasDerivAt (fun s : ℝ => p / ((p - 1) * -s)) (p / ((p - 1) * η ^ 2)) η := by
      have h1 : HasDerivAt (fun s : ℝ => (p - 1) * -s) (-(p - 1)) η := by
        simpa using (hasDerivAt_neg η).const_mul (p - 1)
      refine ((hasDerivAt_const η p).div h1 (mul_pos hp1 (neg_pos.2 hη)).ne').congr_deriv ?_
      have := hp1.ne'
      have := hη.ne
      field_simp
      ring
    have e : hubbleRate (powerLawConformalScaleFactor p hp)
        =ᶠ[𝓝 η] fun s => p / ((p - 1) * -s) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hη) fun s hs => hubbleRate_powerLawConformal hp hs
    rw [e.deriv_eq, hd.deriv, hubbleRate_powerLawConformal hp hη, hf η hη, div_pow, div_pow, hsq]
    have := hκ.ne'
    have := hp1.ne'
    have := hη.ne
    field_simp
    ring
  · rw [hf η hη]
    exact div_ne_zero hs.ne' (mul_pos hp1 (neg_pos.2 hη)).ne'
  · rw [hubbleRate_powerLawConformal hp hη]
    exact div_ne_zero hp0.ne' (mul_pos hp1 (neg_pos.2 hη)).ne'

/-- In power-law inflation `φ₀'/ℋ = √(2p/κ)/p` is constant. -/
theorem powerLawConformal_ratio (hp : 1 < p) (hη : η < 0) :
    deriv (powerLawConformalField p κ) η / hubbleRate (powerLawConformalScaleFactor p hp) η
      = √(2 * p / κ) / p := by
  have hp1 : (p - 1) * -η ≠ 0 := (mul_pos (sub_pos.2 hp) (neg_pos.2 hη)).ne'
  have hp0 : p ≠ 0 := (one_pos.trans hp).ne'
  rw [(hasDerivAt_powerLawConformalField hp hη).deriv, hubbleRate_powerLawConformal hp hη]
  have := hη.ne
  field_simp

private theorem powerLawConformal_ratio_sq (hp : 1 < p) (hκ : 0 < κ) :
    (√(2 * p / κ) / p) ^ 2 = 2 / (κ * p) := by
  have hp0 : 0 < p := one_pos.trans hp
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp

/-- In power-law inflation `P_ℛ = (κp/2) P_φ` at every time. -/
theorem powerLaw_curvatureSpectrum_eq (hp : 1 < p) (hκ : 0 < κ) (hη : η < 0) (v : ℝ → ℂ) :
    curvatureSpectrum (isRollingBackground_powerLaw hp hκ) v k η
      = κ * p / 2 * fluctuationSpectrum (powerLawConformalScaleFactor p hp) v k η := by
  rw [curvatureSpectrum_of_const _ (fun s hs => powerLawConformal_ratio hp hs) hη,
    powerLawConformal_ratio_sq hp hκ, div_div_eq_mul_div]
  ring

/-- A solution of the equation of `v = z ℛ` that becomes the plane wave at early times is the
mode `w(kη)/√(2k)` of a massless field. -/
theorem powerLaw_curvature_mode_eq {w w' : ℝ → ℂ} (hp : 1 < p) (hκ : 0 < κ) (hk : 0 < k)
    (hw : IsPowerLawVacuum (3 / 2 + 1 / (p - 1)) w w')
    (hu : IsOscillatorSolutionOn (modeCoefficient
      (curvatureScaleFactor (isRollingBackground_powerLaw hp hκ)) 0 k) (Iio 0) u v)
    (ht : Tendsto (fun η => u η - planeWaveMode k η) atBot (𝓝 0)) :
    EqOn u (scaledMode w k) (Iio 0) :=
  (eqOn_scaledMode_of_tendsto hw (Real.rpow_pos_of_pos (sub_pos.2 hp) _) hk
    (hu.congr_coeff fun _ hη => modeCoefficient_curvature_of_const _
      (fun _ hs => powerLawConformal_ratio hp hs) hη k) ht).1

/-- **The vacuum mode of `v = z ℛ` exists** and is normalized. -/
theorem powerLaw_curvature_vacuum {w w' : ℝ → ℂ} (hp : 1 < p) (hκ : 0 < κ) (hk : 0 < k)
    (hw : IsPowerLawVacuum (3 / 2 + 1 / (p - 1)) w w') :
    IsOscillatorSolutionOn (modeCoefficient
        (curvatureScaleFactor (isRollingBackground_powerLaw hp hκ)) 0 k) (Iio 0)
        (scaledMode w k) (fun η => k * scaledMode w' k η) ∧
      (∀ η < 0, modeWronskian (scaledMode w k) (fun η => k * scaledMode w' k η) η
        = Complex.I) ∧
      Tendsto (fun η => scaledMode w k η - planeWaveMode k η) atBot (𝓝 0) := by
  obtain ⟨h1, h2, h3⟩ := scaledMode_vacuum hw (Real.rpow_pos_of_pos (sub_pos.2 hp) _) hk
  exact ⟨h1.congr_coeff fun η hη => (modeCoefficient_curvature_of_const _
    (fun s hs => powerLawConformal_ratio hp hs) hη k).symm, h2, h3⟩

/-- **The spectra of power-law inflation**: for the vacuum of the short waves the curvature
perturbation has at late times `P_ℛ = (κp/2) P₁ k^(-2/(p-1))` and the gravitational waves have
`P_T = 8κ P₁ k^(-2/(p-1))`, with the same constant `P₁ > 0` of the massless field. -/
theorem exists_powerLaw_spectra {w w' : ℝ → ℂ} (hp : 1 < p) (hκ : 0 < κ)
    (hw : IsPowerLawVacuum (3 / 2 + 1 / (p - 1)) w w') :
    ∃ P₁ > 0, ∀ k > 0,
      Tendsto (curvatureSpectrum (isRollingBackground_powerLaw hp hκ) (scaledMode w k) k)
        (𝓝[<] 0) (𝓝 (κ * p / 2 * P₁ * k ^ (-(2 / (p - 1))))) ∧
      Tendsto (tensorSpectrum κ (powerLawConformalScaleFactor p hp) (scaledMode w k) k)
        (𝓝[<] 0) (𝓝 (8 * κ * P₁ * k ^ (-(2 / (p - 1))))) := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  obtain ⟨P₁, hP, h⟩ := exists_spectrum_powerLaw hw
    (Real.rpow_pos_of_pos hp1 (-(p / (p - 1)))) (by positivity)
  refine ⟨P₁, hP, fun k hk => ⟨?_, ?_⟩⟩
  all_goals
    have h1 := h k hk
    rw [tilt_powerLaw] at h1
  · rw [mul_assoc]
    refine (h1.const_mul (κ * p / 2)).congr' (eventually_nhdsWithin_of_forall fun η hη => ?_)
    exact (powerLaw_curvatureSpectrum_eq hp hκ hη _).symm
  · rw [mul_assoc]
    exact (h1.const_mul (8 * κ)).congr fun η => (tensorSpectrum_eq hκ.le _ _ _ _).symm

/-- **The ratio of gravitational waves to curvature perturbations** of power-law inflation is
`P_T/P_ℛ = 16/p`, for every wave number and at every time. -/
theorem powerLaw_tensor_div_curvature {uT vT : ℝ → ℂ} (hp : 1 < p) (hκ : 0 < κ) (hk : 0 < k)
    (hη : η < 0)
    (hR : IsOscillatorSolutionOn (modeCoefficient
      (curvatureScaleFactor (isRollingBackground_powerLaw hp hκ)) 0 k) (Iio 0) u v)
    (hRv : Tendsto (fun η => u η - planeWaveMode k η) atBot (𝓝 0))
    (hT : IsOscillatorSolutionOn (modeCoefficient (powerLawConformalScaleFactor p hp) 0 k)
      (Iio 0) uT vT)
    (hTv : Tendsto (fun η => uT η - planeWaveMode k η) atBot (𝓝 0)) :
    tensorSpectrum κ (powerLawConformalScaleFactor p hp) uT k η
      / curvatureSpectrum (isRollingBackground_powerLaw hp hκ) u k η = 16 / p := by
  have hC : 0 < (p - 1) ^ (-(p / (p - 1))) := Real.rpow_pos_of_pos (sub_pos.2 hp) _
  obtain ⟨w, w', hw⟩ := exists_powerLaw_vacuum (3 / 2 + 1 / (p - 1))
  have eR := powerLaw_curvature_mode_eq hp hκ hk hw hR hRv hη
  have eT := (eqOn_scaledMode_of_tendsto hw hC hk hT hTv).1 hη
  have hW := (scaledMode_vacuum hw hC hk).2.1 η hη
  have h0 : scaledMode w k η ≠ 0 := fun h => by
    rw [modeWronskian, h] at hW
    simp at hW
    exact Complex.I_ne_zero hW.symm
  have eS : fluctuationSpectrum (powerLawConformalScaleFactor p hp) uT k η
      = fluctuationSpectrum (powerLawConformalScaleFactor p hp) u k η := by
    rw [fluctuationSpectrum, fluctuationSpectrum, eR, eT]
  have hS : fluctuationSpectrum (powerLawConformalScaleFactor p hp) u k η ≠ 0 := by
    rw [fluctuationSpectrum, eR]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero 3 hk.ne') (by positivity))
      (Complex.normSq_pos.2 (div_ne_zero h0 (Complex.ofReal_ne_zero.2
        ((powerLawConformalScaleFactor p hp).ne_zero hη)))).ne'
  rw [tensorSpectrum_eq hκ.le, powerLaw_curvatureSpectrum_eq hp hκ hη, eS]
  have := hκ.ne'
  have : p ≠ 0 := (one_pos.trans hp).ne'
  field_simp
  ring

/-- **The ratio and the tilt**: with `s = 1 - n_s = 2/(p - 1)` the ratio is `16 s/(s + 2)`, and
with the tilt `n_T = -s` of the waves it is `-8 n_T (1 - 1/p)`. -/
theorem powerLaw_ratio_of_tilt (hp : 1 < p) :
    16 / p = 16 * (2 / (p - 1)) / (2 / (p - 1) + 2) ∧
      16 / p = -8 * (-(2 / (p - 1))) * (1 - 1 / p) := by
  have h1 : p - 1 ≠ 0 := (sub_pos.2 hp).ne'
  have h0 : p ≠ 0 := (one_pos.trans hp).ne'
  have h2 : 2 / (p - 1) + 2 = 2 * p / (p - 1) := by
    field_simp
    ring
  rw [h2]
  constructor <;> field_simp
  ring

/-- **For fast inflation `r ≈ -8 n_T`.** -/
theorem tendsto_powerLaw_ratio_div_tilt :
    Tendsto (fun p : ℝ => 16 / p / (-8 * (-(2 / (p - 1))))) atTop (𝓝 1) := by
  have h : Tendsto (fun p : ℝ => 1 - 1 / p) atTop (𝓝 (1 - 0)) :=
    (tendsto_id.const_div_atTop 1).const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with p hp
  have h1 : p - 1 ≠ 0 := (sub_pos.2 hp).ne'
  have h0 : p ≠ 0 := (one_pos.trans hp).ne'
  field_simp
  ring

/-- **A tilt of at least `0.02` comes with `r > 0.15`** in power-law inflation. -/
theorem powerLaw_ratio_gt_of_tilt (hp : 1 < p) (hs : 0.02 ≤ 2 / (p - 1)) : 0.15 < 16 / p := by
  have h1 : 0 < p - 1 := sub_pos.2 hp
  rw [le_div_iff₀ h1] at hs
  rw [lt_div_iff₀ (one_pos.trans hp)]
  norm_num at hs ⊢
  linarith

/-- **The exponential potential is excluded as the origin of the observed perturbations.** Suppose
that the curvature perturbations of power-law inflation, in the vacuum of the short waves, have at
late times a spectrum `∝ k^(n_s - 1)` with `n_s ≤ 0.98` (measured: `n_s ≈ 0.965`), and that the
gravitational waves are weaker than `0.036` times the curvature perturbations at some wave number
(measured bound: `r < 0.036`). This is impossible. -/
theorem powerLaw_excluded {uR vR : ℝ → ℝ → ℂ} {uT vT : ℝ → ℂ} {ns A : ℝ} (hp : 1 < p)
    (hκ : 0 < κ)
    (hR : ∀ q > 0, IsOscillatorSolutionOn (modeCoefficient
      (curvatureScaleFactor (isRollingBackground_powerLaw hp hκ)) 0 q) (Iio 0) (uR q) (vR q))
    (hRv : ∀ q > 0, Tendsto (fun η => uR q η - planeWaveMode q η) atBot (𝓝 0))
    (hspec : ∀ q > 0, Tendsto
      (curvatureSpectrum (isRollingBackground_powerLaw hp hκ) (uR q) q) (𝓝[<] 0)
      (𝓝 (A * q ^ (ns - 1))))
    (hns : ns ≤ 0.98) (hk : 0 < k) (hη : η < 0)
    (hT : IsOscillatorSolutionOn (modeCoefficient (powerLawConformalScaleFactor p hp) 0 k)
      (Iio 0) uT vT)
    (hTv : Tendsto (fun η => uT η - planeWaveMode k η) atBot (𝓝 0))
    (hr : tensorSpectrum κ (powerLawConformalScaleFactor p hp) uT k η
      / curvatureSpectrum (isRollingBackground_powerLaw hp hκ) (uR k) k η < 0.036) : False := by
  obtain ⟨w, w', hw⟩ := exists_powerLaw_vacuum (3 / 2 + 1 / (p - 1))
  obtain ⟨P₁, hP, h⟩ := exists_powerLaw_spectra hp hκ hw
  have key : ∀ q > 0, A * q ^ (ns - 1) = κ * p / 2 * P₁ * q ^ (-(2 / (p - 1))) := by
    intro q hq
    refine tendsto_nhds_unique (hspec q hq) ((h q hq).1.congr' ?_)
    refine eventually_nhdsWithin_of_forall fun s (hs : s < 0) => ?_
    have e := powerLaw_curvature_mode_eq hp hκ hq hw (hR q hq) (hRv q hq) hs
    simp only [curvatureSpectrum, fluctuationSpectrum, e]
  have h1 := key 1 one_pos
  have h2 := key 2 two_pos
  rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one] at h1
  have hA : A ≠ 0 := by
    rw [h1]
    exact (mul_pos (div_pos (mul_pos hκ (one_pos.trans hp)) two_pos) hP).ne'
  rw [← h1] at h2
  have he := (Real.rpow_right_inj two_pos (by norm_num)).1 (mul_left_cancel₀ hA h2)
  have hs : (0.02 : ℝ) ≤ 2 / (p - 1) := by
    norm_num at hns ⊢
    linarith
  have h3 := powerLaw_ratio_gt_of_tilt hp hs
  rw [powerLaw_tensor_div_curvature hp hκ hk hη (hR k hk) (hRv k hk) hT hTv] at hr
  norm_num at h3 hr
  linarith

end PhysicsMath.Relativity.Cosmology

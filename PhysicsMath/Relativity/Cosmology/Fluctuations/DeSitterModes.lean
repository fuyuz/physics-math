module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Relativity.Cosmology.Fluctuations.ModeEquation
public import PhysicsMath.Relativity.Cosmology.Fluctuations.ModeOscillator

/-!
# The fluctuations of a scalar field in de Sitter spacetime

For `a = -1/(H η)` and a massless field the modes solve `u'' + (k² - 2/η²) u = 0`. The only
solution that looks like the vacuum wave of flat space for `η → -∞`, where the wavelength is much
smaller than the horizon, is (Bunch and Davies)

`u_k = e^(-ikη)/√(2k) (1 - i/(kη))`.

Its spectrum `P(k, η) = (k³/2π²) |u_k/a|²` is `(H/2π)² (1 + k² η²)`: when a wave has left the
horizon, it tends to `(H/2π)²`, the same for all `k`.

## Inputs
The exponential expansion, given: the reaction of the field on it is neglected, which is an
approximation. The action of a free field (`FieldEquation.lean`), the quantization of a mode
(`ModeOscillator.lean`) and the choice of the state, the vacuum of the short waves. Units
`ħ = c = 1`. For these inputs the results are exact.

## Main definitions
- `bunchDavies k`, `planeWaveMode k`
- `fluctuationSpectrum a u k η`

## Main results
- `isOscillatorSolution_bunchDavies`, `modeWronskian_bunchDavies`, `eq_bunchDavies_of_tendsto`
- `fluctuationSpectrum_deSitter`: `P = (H/2π)² (1 + k² η²)`
- `tendsto_integral_spectrum_deSitter`: the waves that leave the horizon between `t₁` and `t₂` add
  `H³ (t₂ - t₁)/(4π²)` to `⟨φ²⟩`
- `tendsto_uncertainty_bunchDavies`, `tendsto_commutator_bunchDavies`: the fluctuations become
  classical: `⟨X²⟩ ⟨Π²⟩ → ∞`, and the commutator of `φ_k` at two late times tends to zero while
  `⟨φ_k²⟩` does not
- `fluctuationSpectrum_conformalMass`: for `m² = 2H²` the spectrum `(H/2π)² k² η²` tends to zero

## Not covered
The renormalization of `⟨φ²⟩`, decoherence by an environment, interactions.

## References
- T. S. Bunch, P. C. W. Davies, *Quantum field theory in de Sitter space: renormalization by
  point-splitting*, Proc. R. Soc. Lond. A 360, 117 (1978)
- A. Vilenkin, L. H. Ford, *Gravitational effects upon cosmological phase transitions*, Phys. Rev.
  D 26, 1231 (1982)
- A. D. Linde, *Scalar field fluctuations in the expanding universe and the new inflationary
  universe scenario*, Phys. Lett. B 116, 335 (1982)
- A. A. Starobinsky, *Dynamics of phase transition in the new inflationary universe scenario and
  generation of perturbations*, Phys. Lett. B 117, 175 (1982)
- D. Polarski, A. A. Starobinsky, *Semiclassicality and decoherence of cosmological
  perturbations*, Class. Quantum Grav. 13, 377 (1996)
-/

@[expose] public section

open Set Filter PhysicsMath.Mathematics
open scoped Topology ComplexConjugate Real

namespace PhysicsMath.Relativity.Cosmology

/-- The vacuum mode `e^(-ikη)/√(2k)` of flat space. -/
noncomputable def planeWaveMode (k η : ℝ) : ℂ := Complex.exp (-(Complex.I * (k * η))) / √(2 * k)

/-- The mode of Bunch and Davies, `e^(-ikη)/√(2k) (1 - i/(kη))`. -/
noncomputable def bunchDavies (k η : ℝ) : ℂ := planeWaveMode k η * (1 - Complex.I / (k * η))

/-- The derivative of `bunchDavies`. -/
noncomputable def bunchDaviesDeriv (k η : ℝ) : ℂ :=
  planeWaveMode k η * (-(Complex.I * k) - 1 / η + Complex.I / (k * η ^ 2))

/-- The **spectrum of fluctuations** `P(k, η) = (k³/2π²) |u/a|²` of the field `φ = X/a` with the
mode `u`: its contribution to `⟨φ²⟩` per logarithmic interval of `k`. -/
noncomputable def fluctuationSpectrum (a : ScaleFactor) (u : ℝ → ℂ) (k η : ℝ) : ℝ :=
  k ^ 3 / (2 * π ^ 2) * Complex.normSq (u η / a.toFun η)

/-- The spectrum is the vacuum expectation value of `φ_k² = (X/a)²` times `k³/2π²`. -/
theorem fluctuationSpectrum_eq_vacuumExpectation (a : ScaleFactor) (u : ℝ → ℂ) (k η : ℝ) :
    (fluctuationSpectrum a u k η : ℂ) = (k ^ 3 / (2 * π ^ 2) : ℝ) *
      vacuumExpectation (modeOperator (u η / a.toFun η) ∘ₗ modeOperator (u η / a.toFun η)) := by
  rw [vacuumExpectation_square, fluctuationSpectrum]
  push_cast
  ring

variable {H k η : ℝ}

theorem hasDerivAt_planeWaveMode (k η : ℝ) :
    HasDerivAt (planeWaveMode k) (-(Complex.I * k) * planeWaveMode k η) η := by
  have h : HasDerivAt (fun η : ℝ => -(Complex.I * (k * η))) (-(Complex.I * k)) η := by
    have := ((hasDerivAt_id (η : ℂ)).const_mul (-(Complex.I * k))).comp_ofReal
    simp only [id_eq, mul_one, neg_mul, mul_assoc] at this
    exact this
  refine (h.cexp.div_const _).congr_deriv ?_
  rw [planeWaveMode]
  ring

theorem normSq_planeWaveMode (hk : 0 < k) (η : ℝ) :
    Complex.normSq (planeWaveMode k η) = 1 / (2 * k) := by
  have h : ‖Complex.exp (-(Complex.I * (k * η)))‖ = 1 := by
    rw [show -(Complex.I * (k * η)) = ((-(k * η) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [planeWaveMode, Complex.normSq_div, Complex.normSq_eq_norm_sq, h, Complex.normSq_ofReal,
    Real.mul_self_sqrt (by positivity), one_pow]

private theorem conj_planeWaveMode_mul (hk : 0 < k) (η : ℝ) :
    conj (planeWaveMode k η) * planeWaveMode k η = 1 / (2 * k) := by
  rw [← Complex.normSq_eq_conj_mul_self, normSq_planeWaveMode hk]
  push_cast
  ring

/-- The plane wave is a solution for a constant frequency `k`. -/
theorem isOscillatorSolution_planeWaveMode (k : ℝ) (I : Set ℝ) :
    IsOscillatorSolutionOn (fun _ => k ^ 2) I (planeWaveMode k)
      fun η => -(Complex.I * k) * planeWaveMode k η := by
  refine ⟨fun η _ => hasDerivAt_planeWaveMode k η, fun η _ => ?_⟩
  refine ((hasDerivAt_planeWaveMode k η).const_mul _).congr_deriv ?_
  rw [Complex.real_smul]
  push_cast
  linear_combination (k : ℂ) ^ 2 * planeWaveMode k η * Complex.I_mul_I

/-- The plane wave is normalized: `u ū' - ū u' = i`. -/
theorem modeWronskian_planeWaveMode (hk : 0 < k) (η : ℝ) :
    modeWronskian (planeWaveMode k) (fun η => -(Complex.I * k) * planeWaveMode k η) η
      = Complex.I := by
  have h := conj_planeWaveMode_mul hk η
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  simp only [modeWronskian, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  linear_combination (2 * Complex.I * k) * h + Complex.I * (by field_simp : (2 : ℂ) * k
    * (1 / (2 * k)) = 1)

/-- In de Sitter spacetime `a''/a = 2/η²`: the coefficient of a massless mode is `k² - 2/η²`. -/
theorem modeCoefficient_deSitter (hH : 0 < H) (m : ℝ) (hη : η < 0) :
    modeCoefficient (deSitterScaleFactor H hH) (fun _ => m ^ 2) k η
      = k ^ 2 + (m ^ 2 / H ^ 2 - 2) / η ^ 2 := by
  have h1 : ∀ s < 0, HasDerivAt (fun η => -(H * η)⁻¹) (H⁻¹ * (s ^ 2)⁻¹) s := fun s hs => by
    have e : (fun η : ℝ => -(H * η)⁻¹) = fun η => -H⁻¹ * η⁻¹ := funext fun η => by
      rw [mul_inv, neg_mul]
    rw [e]
    refine ((hasDerivAt_inv hs.ne).const_mul (-H⁻¹)).congr_deriv ?_
    ring
  have h2 : deriv (deriv fun η => -(H * η)⁻¹) η = H⁻¹ * (-2 / η ^ 3) := by
    have he : deriv (fun η => -(H * η)⁻¹) =ᶠ[𝓝 η] fun s => H⁻¹ * (s ^ 2)⁻¹ :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hη) fun s hs => (h1 s hs).deriv
    rw [he.deriv_eq]
    refine ((((hasDerivAt_pow 2 η).fun_inv (pow_ne_zero 2 hη.ne)).const_mul H⁻¹).congr_deriv
      ?_).deriv
    have := hη.ne
    push_cast
    field_simp
  change k ^ 2 + (-(H * η)⁻¹) ^ 2 * m ^ 2 - deriv (deriv fun η => -(H * η)⁻¹) η / -(H * η)⁻¹
    = k ^ 2 + (m ^ 2 / H ^ 2 - 2) / η ^ 2
  rw [h2]
  have := hη.ne
  have := hH.ne'
  field_simp
  ring

/-- **The mode of Bunch and Davies solves the mode equation** of a massless field in de Sitter
spacetime. -/
theorem isOscillatorSolution_bunchDavies (hH : 0 < H) (hk : 0 < k) :
    IsOscillatorSolutionOn (modeCoefficient (deSitterScaleFactor H hH) 0 k) (Iio 0)
      (bunchDavies k) (bunchDaviesDeriv k) := by
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  have hinv : ∀ (c : ℂ) (n : ℕ), ∀ η < (0 : ℝ), HasDerivAt (fun η : ℝ => c * ((η : ℂ) ^ n)⁻¹)
      (c * (-(n * (η : ℂ) ^ (n - 1)) / ((η : ℂ) ^ n) ^ 2)) η := fun c n η hη =>
    (((hasDerivAt_pow n (η : ℂ)).fun_inv (pow_ne_zero n
      (Complex.ofReal_ne_zero.2 hη.ne))).const_mul c).comp_ofReal
  refine ⟨fun η hη => ?_, fun η hη => ?_⟩
  all_goals have hη' : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mem_Iio.1 hη).ne
  · have e : bunchDavies k = fun η => planeWaveMode k η
        * (1 - Complex.I / k * ((η : ℂ) ^ 1)⁻¹) := funext fun s => by
      rw [bunchDavies]
      ring
    rw [e]
    refine ((hasDerivAt_planeWaveMode k η).mul ((hinv (Complex.I / k) 1 η hη).const_sub 1)
      ).congr_deriv ?_
    simp only [bunchDaviesDeriv, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, pow_one]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  · have e : bunchDaviesDeriv k = fun η => planeWaveMode k η
        * (-(Complex.I * k) - 1 * ((η : ℂ) ^ 1)⁻¹ + Complex.I / k * ((η : ℂ) ^ 2)⁻¹) :=
      funext fun s => by
      rw [bunchDaviesDeriv]
      ring
    rw [e]
    refine ((hasDerivAt_planeWaveMode k η).mul ((((hinv 1 1 η hη).const_sub
      (-(Complex.I * k))).add (hinv (Complex.I / k) 2 η hη)))).congr_deriv ?_
    have hc : modeCoefficient (deSitterScaleFactor H hH) 0 k η = k ^ 2 - 2 / η ^ 2 := by
      have := modeCoefficient_deSitter (k := k) hH 0 (mem_Iio.1 hη)
      rw [zero_pow two_ne_zero] at this
      rw [show (0 : ℝ → ℝ) = fun _ => 0 from rfl, this]
      ring
    simp only [hc, bunchDavies, Pi.add_apply, Complex.real_smul, Nat.cast_one, Nat.sub_self,
      pow_zero, mul_one, pow_one, Nat.cast_ofNat, Nat.add_one_sub_one]
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring

private theorem conj_bunchDavies_products (hk : 0 < k) (hη : η < 0) :
    bunchDavies k η * conj (bunchDaviesDeriv k η)
      = Complex.I / 2 - 1 / (2 * k ^ 3 * η ^ 3) := by
  have h := conj_planeWaveMode_mul hk η
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  have hη' : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne
  have e : bunchDavies k η * conj (bunchDaviesDeriv k η)
      = conj (planeWaveMode k η) * planeWaveMode k η * ((1 - Complex.I / (k * η))
        * (Complex.I * k - 1 / η - Complex.I / (k * η ^ 2))) := by
    simp only [bunchDavies, bunchDaviesDeriv, map_mul, map_add, map_sub, map_neg, map_div₀,
      map_pow, map_one, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [e, h]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The mode of Bunch and Davies is normalized: `u ū' - ū u' = i`. -/
theorem modeWronskian_bunchDavies (hk : 0 < k) (hη : η < 0) :
    modeWronskian (bunchDavies k) (bunchDaviesDeriv k) η = Complex.I := by
  have h := conj_bunchDavies_products hk hη
  have h' := congrArg conj h
  simp only [map_mul, map_sub, map_div₀, map_pow, map_one, map_ofNat, Complex.conj_conj,
    Complex.conj_I, Complex.conj_ofReal] at h'
  rw [modeWronskian, h, h']
  ring

/-- For the short waves the mode of Bunch and Davies is the vacuum wave of flat space:
`u_k - e^(-ikη)/√(2k) → 0` for `η → -∞`. -/
theorem tendsto_bunchDavies_sub_planeWaveMode (hk : 0 < k) :
    Tendsto (fun η => bunchDavies k η - planeWaveMode k η) atBot (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun η : ℝ => -(1 / √(2 * k) / k) * η⁻¹) ?_ ?_
  · filter_upwards [Iio_mem_atBot (0 : ℝ)] with η hη
    have hn : ‖planeWaveMode k η‖ = 1 / √(2 * k) := by
      rw [Complex.norm_def, normSq_planeWaveMode hk, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have e : bunchDavies k η - planeWaveMode k η
        = planeWaveMode k η * -(Complex.I / (k * η)) := by
      rw [bunchDavies]
      ring
    rw [e, norm_mul, hn, norm_neg, norm_div, Complex.norm_I, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hk.le, Real.norm_of_nonpos hη.le]
    have := hη.ne
    exact le_of_eq (by field_simp)
  · simpa using (tendsto_inv_atBot_zero (𝕜 := ℝ)).const_mul (-(1 / √(2 * k) / k))

/-- **The vacuum of the short waves is unique**: the only solution of the mode equation with
`u - e^(-ikη)/√(2k) → 0` for `η → -∞` is the mode of Bunch and Davies. -/
theorem eq_bunchDavies_of_tendsto (hH : 0 < H) (hk : 0 < k) {u v : ℝ → ℂ}
    (h : IsOscillatorSolutionOn (modeCoefficient (deSitterScaleFactor H hH) 0 k) (Iio 0) u v)
    (hlim : Tendsto (fun η => u η - planeWaveMode k η) atBot (𝓝 0)) :
    EqOn u (bunchDavies k) (Iio 0) ∧ EqOn v (bunchDaviesDeriv k) (Iio 0) := by
  have hb := isOscillatorSolution_bunchDavies hH hk
  have hs : (√(2 * k) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity)))
  refine hb.eqOn_of_tendsto_sub h hb (fun x hx => modeWronskian_bunchDavies hk hx) hk.ne' hs
    ?_ ?_
  · refine (tendsto_bunchDavies_sub_planeWaveMode hk).congr fun x => ?_
    rw [planeWaveMode, div_eq_inv_mul]
  · have := hlim.sub (tendsto_bunchDavies_sub_planeWaveMode hk)
    rw [sub_zero] at this
    exact this.congr fun x => by ring

private theorem bunchDavies_div_scaleFactor (hH : 0 < H) (hk : 0 < k) (hη : η < 0) :
    bunchDavies k η / (deSitterScaleFactor H hH).toFun η
      = H * planeWaveMode k η * (Complex.I / k - η) := by
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  have hη' : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne
  have hH' : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hH.ne'
  change bunchDavies k η / ((-(H * η)⁻¹ : ℝ) : ℂ) = _
  rw [bunchDavies]
  push_cast
  field_simp
  ring

/-- **The spectrum of the fluctuations in de Sitter spacetime** is
`P(k, η) = (H/2π)² (1 + k² η²)`. -/
theorem fluctuationSpectrum_deSitter (hH : 0 < H) (hk : 0 < k) (hη : η < 0) :
    fluctuationSpectrum (deSitterScaleFactor H hH) (bunchDavies k) k η
      = (H / (2 * π)) ^ 2 * (1 + k ^ 2 * η ^ 2) := by
  have h : Complex.normSq (Complex.I / k - η) = (k⁻¹) ^ 2 + η ^ 2 := by
    have e : Complex.I / k - η = ((-η : ℝ) : ℂ) + ((k⁻¹ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e, Complex.normSq_add_mul_I, neg_sq, add_comm]
  rw [fluctuationSpectrum, bunchDavies_div_scaleFactor hH hk hη, map_mul, map_mul,
    Complex.normSq_ofReal, normSq_planeWaveMode hk, h]
  have := hk.ne'
  field_simp

/-- **Scale invariance**: when the wave leaves the horizon, `P → (H/2π)²` for every `k`. -/
theorem tendsto_fluctuationSpectrum_deSitter (hH : 0 < H) (hk : 0 < k) :
    Tendsto (fluctuationSpectrum (deSitterScaleFactor H hH) (bunchDavies k) k) (𝓝[<] 0)
      (𝓝 ((H / (2 * π)) ^ 2)) := by
  have h : Tendsto (fun η : ℝ => (H / (2 * π)) ^ 2 * (1 + k ^ 2 * η ^ 2)) (𝓝[<] 0)
      (𝓝 ((H / (2 * π)) ^ 2 * (1 + k ^ 2 * 0 ^ 2))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [zero_pow two_ne_zero, mul_zero, add_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (fluctuationSpectrum_deSitter hH hk hη).symm

/-- **The fluctuations grow** (Vilenkin, Ford; Linde; Starobinsky). The waves that leave the
horizon, `k = a H`, between the cosmic times `t₁` and `t₂` add to `⟨φ²⟩ = ∫ P dk/k` the late-time
value `H³ (t₂ - t₁)/(4π²)`. -/
theorem tendsto_integral_spectrum_deSitter (hH : 0 < H) (t₁ t₂ : ℝ) :
    Tendsto (fun η => ∫ k in (exponentialScaleFactor H).toFun t₁ * H..
        (exponentialScaleFactor H).toFun t₂ * H,
        fluctuationSpectrum (deSitterScaleFactor H hH) (bunchDavies k) k η / k)
      (𝓝[<] 0) (𝓝 (H ^ 3 * (t₂ - t₁) / (4 * π ^ 2))) := by
  set k₁ := (exponentialScaleFactor H).toFun t₁ * H with hk₁
  set k₂ := (exponentialScaleFactor H).toFun t₂ * H with hk₂
  have h1 : 0 < k₁ := mul_pos (Real.exp_pos _) hH
  have h2 : 0 < k₂ := mul_pos (Real.exp_pos _) hH
  have hpos : ∀ k ∈ uIcc k₁ k₂, 0 < k := fun k hk =>
    (lt_min h1 h2).trans_le hk.1
  have h0 : (0 : ℝ) ∉ uIcc k₁ k₂ := fun h => lt_irrefl _ (hpos 0 h)
  have hlog : Real.log (k₂ / k₁) = H * (t₂ - t₁) := by
    rw [hk₁, hk₂, mul_div_mul_right _ _ hH.ne']
    change Real.log (Real.exp (H * t₂) / Real.exp (H * t₁)) = _
    rw [← Real.exp_sub, Real.log_exp, mul_sub]
  have key : ∀ η < 0, ∫ k in k₁..k₂,
      fluctuationSpectrum (deSitterScaleFactor H hH) (bunchDavies k) k η / k
        = (H / (2 * π)) ^ 2 * (H * (t₂ - t₁) + η ^ 2 * ((k₂ ^ 2 - k₁ ^ 2) / 2)) := by
    intro η hη
    have e : EqOn (fun k => fluctuationSpectrum (deSitterScaleFactor H hH) (bunchDavies k) k η / k)
        (fun k => (H / (2 * π)) ^ 2 * (k⁻¹ + η ^ 2 * k)) (uIcc k₁ k₂) := fun k hk => by
      have hk0 := (hpos k hk).ne'
      simp only [fluctuationSpectrum_deSitter hH (hpos k hk) hη]
      field_simp
    have i1 : IntervalIntegrable (fun k : ℝ => k⁻¹) MeasureTheory.volume k₁ k₂ :=
      intervalIntegral.intervalIntegrable_inv (f := id)
        (fun k hk => (hpos k hk).ne') continuousOn_id
    have i2 : IntervalIntegrable (fun k : ℝ => η ^ 2 * k) MeasureTheory.volume k₁ k₂ :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, integral_inv h0,
      integral_id, hlog]
  have h : Tendsto (fun η : ℝ => (H / (2 * π)) ^ 2
      * (H * (t₂ - t₁) + η ^ 2 * ((k₂ ^ 2 - k₁ ^ 2) / 2))) (𝓝[<] 0)
      (𝓝 ((H / (2 * π)) ^ 2 * (H * (t₂ - t₁) + 0 ^ 2 * ((k₂ ^ 2 - k₁ ^ 2) / 2)))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have e : (H / (2 * π)) ^ 2 * (H * (t₂ - t₁) + 0 ^ 2 * ((k₂ ^ 2 - k₁ ^ 2) / 2))
      = H ^ 3 * (t₂ - t₁) / (4 * π ^ 2) := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (key η hη).symm

/-- `⟨X²⟩ ⟨Π²⟩ = ¼ + 1/(4 k⁶ η⁶)` for the mode of Bunch and Davies. -/
theorem uncertainty_product_bunchDavies (hk : 0 < k) (hη : η < 0) :
    Complex.normSq (bunchDavies k η) * Complex.normSq (bunchDaviesDeriv k η)
      = 1 / 4 + 1 / (4 * k ^ 6 * η ^ 6) := by
  have h := uncertainty_of_normalized (modeWronskian_bunchDavies hk hη)
  have e : (bunchDavies k η * conj (bunchDaviesDeriv k η)).re = -(1 / (2 * k ^ 3 * η ^ 3)) := by
    rw [conj_bunchDavies_products hk hη, Complex.sub_re]
    have : (1 / (2 * k ^ 3 * η ^ 3) : ℂ) = ((1 / (2 * k ^ 3 * η ^ 3) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [this, Complex.ofReal_re]
    simp
  rw [e] at h
  have := hk.ne'
  have := hη.ne
  have e' : (-(1 / (2 * k ^ 3 * η ^ 3))) ^ 2 = 1 / (4 * k ^ 6 * η ^ 6) := by
    field_simp
    ring
  linear_combination h + e'

/-- **The state becomes very squeezed**: `⟨X²⟩ ⟨Π²⟩ → ∞` when the wave leaves the horizon. -/
theorem tendsto_uncertainty_bunchDavies (hk : 0 < k) :
    Tendsto (fun η => Complex.normSq (bunchDavies k η) * Complex.normSq (bunchDaviesDeriv k η))
      (𝓝[<] 0) atTop := by
  have h0 : Tendsto (fun η : ℝ => 4 * k ^ 6 * η ^ 6) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun η : ℝ => 4 * k ^ 6 * η ^ 6) (𝓝 0) (𝓝 (4 * k ^ 6 * 0 ^ 6)) :=
        Continuous.tendsto (by fun_prop) 0
      rw [zero_pow (by norm_num), mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have : η ^ 6 = (η ^ 3) ^ 2 := by ring
      have h3 : η ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_lt hη)
      rw [mem_Ioi, this]
      positivity
  refine (tendsto_atTop_add_const_left _ (1 / 4) h0.inv_tendsto_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [uncertainty_product_bunchDavies hk hη, Pi.inv_apply, one_div (4 * k ^ 6 * η ^ 6)]

/-- The field `φ_k = u_k/a` freezes: it tends to `i H/√(2k³) ≠ 0`. -/
theorem tendsto_bunchDavies_div_scaleFactor (hH : 0 < H) (hk : 0 < k) :
    Tendsto (fun η => bunchDavies k η / (deSitterScaleFactor H hH).toFun η) (𝓝[<] 0)
      (𝓝 (H * planeWaveMode k 0 * (Complex.I / k))) := by
  have h : Tendsto (fun η : ℝ => H * planeWaveMode k η * (Complex.I / k - η)) (𝓝[<] 0)
      (𝓝 (H * planeWaveMode k 0 * (Complex.I / k - (0 : ℝ)))) := by
    refine (Continuous.tendsto ?_ 0).mono_left nhdsWithin_le_nhds
    have : Continuous (planeWaveMode k) :=
      continuous_iff_continuousAt.2 fun η => (hasDerivAt_planeWaveMode k η).continuousAt
    fun_prop
  rw [Complex.ofReal_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (bunchDavies_div_scaleFactor hH hk hη).symm

/-- **The fluctuations become classical** (Polarski, Starobinsky): the commutator of `φ_k` at two
late times, `[φ_k(η₁), φ_k(η₂)] = z₁ z̄₂ - z̄₁ z₂` with `z = u_k/a` (`commutator_modeOperator`),
tends to zero, while `⟨φ_k²⟩ = |z|²` tends to `H²/(2k³) > 0`. -/
theorem tendsto_commutator_bunchDavies (hH : 0 < H) (hk : 0 < k) :
    let z := fun η => bunchDavies k η / (deSitterScaleFactor H hH).toFun η
    Tendsto (fun p : ℝ × ℝ => z p.1 * conj (z p.2) - conj (z p.1) * z p.2)
        ((𝓝[<] 0) ×ˢ (𝓝[<] 0)) (𝓝 0) ∧
      Tendsto (fun η => Complex.normSq (z η)) (𝓝[<] 0) (𝓝 (H ^ 2 / (2 * k ^ 3))) := by
  intro z
  have hz := tendsto_bunchDavies_div_scaleFactor hH hk
  set L := (H : ℂ) * planeWaveMode k 0 * (Complex.I / k) with hL
  constructor
  · have h1 := hz.comp (tendsto_fst (f := 𝓝[<] (0 : ℝ)) (g := 𝓝[<] (0 : ℝ)))
    have h2 := hz.comp (tendsto_snd (f := 𝓝[<] (0 : ℝ)) (g := 𝓝[<] (0 : ℝ)))
    have := (h1.mul ((Complex.continuous_conj.tendsto _).comp h2)).sub
      (((Complex.continuous_conj.tendsto _).comp h1).mul h2)
    rw [mul_comm L, sub_self] at this
    exact this
  · have e : Complex.normSq L = H ^ 2 / (2 * k ^ 3) := by
      rw [hL, map_mul, map_mul, Complex.normSq_ofReal, normSq_planeWaveMode hk,
        Complex.normSq_div, Complex.normSq_I, Complex.normSq_ofReal]
      have := hk.ne'
      field_simp
    exact e ▸ (Complex.continuous_normSq.tendsto _).comp hz

/-- For `m² = 2 H²` the modes are those of flat space. -/
theorem modeCoefficient_deSitter_conformalMass (hH : 0 < H) (hη : η < 0) :
    modeCoefficient (deSitterScaleFactor H hH) (fun _ => 2 * H ^ 2) k η = k ^ 2 := by
  have h := modeCoefficient_deSitter (k := k) hH (√2 * H) hη
  rw [mul_pow, Real.sq_sqrt zero_le_two] at h
  have := hH.ne'
  rw [h, mul_div_cancel_right₀ _ (pow_ne_zero 2 this), sub_self, zero_div, add_zero]

/-- For `m² = 2 H²` the spectrum is `(H/2π)² k² η²`: it vanishes when the wave leaves the
horizon. -/
theorem fluctuationSpectrum_conformalMass (hH : 0 < H) (hk : 0 < k) (η : ℝ) (hη : η < 0) :
    fluctuationSpectrum (deSitterScaleFactor H hH) (planeWaveMode k) k η
      = (H / (2 * π)) ^ 2 * (k ^ 2 * η ^ 2) := by
  change k ^ 3 / (2 * π ^ 2) * Complex.normSq (planeWaveMode k η / ((-(H * η)⁻¹ : ℝ) : ℂ)) = _
  rw [Complex.normSq_div, normSq_planeWaveMode hk, Complex.normSq_ofReal]
  have := hk.ne'
  have := hH.ne'
  have := hη.ne
  field_simp

theorem tendsto_fluctuationSpectrum_conformalMass (hH : 0 < H) (hk : 0 < k) :
    Tendsto (fluctuationSpectrum (deSitterScaleFactor H hH) (planeWaveMode k) k) (𝓝[<] 0)
      (𝓝 0) := by
  have h : Tendsto (fun η : ℝ => (H / (2 * π)) ^ 2 * (k ^ 2 * η ^ 2)) (𝓝[<] 0)
      (𝓝 ((H / (2 * π)) ^ 2 * (k ^ 2 * 0 ^ 2))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [zero_pow two_ne_zero, mul_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (fluctuationSpectrum_conformalMass hH hk η hη).symm

end PhysicsMath.Relativity.Cosmology

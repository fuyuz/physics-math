module

public import PhysicsMath.Mathematics.AsymptoticOscillation
public import PhysicsMath.Relativity.Cosmology.Fluctuations.DeSitterModes
public import PhysicsMath.Relativity.Cosmology.Fluctuations.Freezing

/-!
# The tilt of the spectrum in power law inflation

For `a = C (-η)^(1/2 - ν)` one has `a''/a = (ν² - 1/4)/η²`, so the modes of a massless field for
different wave numbers are one function: if `w'' + (1 - (ν² - 1/4)/x²) w = 0` and `w ≈ e^(-ix)`
for `x → -∞`, then `u_k(η) = w(kη)/√(2k)` is the vacuum of the short waves. The spectrum at late
times is `P(k) = P(1) k^(3 - 2ν)`. For `a = (x⁰)^p` with `p > 1` one has `ν = 3/2 + 1/(p - 1)`
and `P ∝ k^(-2/(p - 1))`: nearly the same for all `k` if `p` is large (Abbott and Wise; Lucchin
and Matarrese).

## Inputs
The massless field in a given expansion (`FieldEquation.lean`, also each polarization of the
gravitational waves of `GravitationalWaves.lean`), its quantization (`ModeOscillator.lean`) and
the vacuum of the short waves. No reaction of the fluctuations on the expansion. The results are
exact for these inputs.

## Main definitions
- `scaledMode w k`: `w(kη)/√(2k)`

## Main results
- `exists_powerLaw_vacuum`: there is such a `w`
- `scaledMode_vacuum`: `u_k` solves the mode equation, is normalized and becomes a plane wave
- `eqOn_scaledMode_of_tendsto`: it is the only solution that does
- `exists_spectrum_powerLaw`: `P(k) = P₁ k^(3 - 2ν)` with `P₁ > 0`
- `tilt_powerLaw`, `tendsto_tilt_powerLaw`
- `powerLaw_vacuum_five_halves`: the solution for `a = (x⁰)²`

## References
- L. F. Abbott, M. B. Wise, *Constraints on generalized inflationary cosmologies*, Nucl. Phys. B
  244, 541 (1984)
- F. Lucchin, S. Matarrese, *Power-law inflation*, Phys. Rev. D 32, 1316 (1985)
-/

@[expose] public section

open Set Filter MeasureTheory PhysicsMath.Mathematics
open scoped Topology ComplexConjugate Real

namespace PhysicsMath.Relativity.Cosmology

/-- The mode of wave number `k` made from one function `w`: `u_k(η) = w(kη)/√(2k)`. -/
noncomputable def scaledMode (w : ℝ → ℂ) (k η : ℝ) : ℂ := w (k * η) / (√(2 * k) : ℝ)

/-- The coefficient of `a = C (-η)^(1/2 - ν)`: `a''/a = (ν² - 1/4)/η²`. -/
theorem modeCoefficient_powerConformal {C ν η : ℝ} (hC : 0 < C) (hη : η < 0) (k : ℝ) :
    modeCoefficient (powerConformalScaleFactor C ν hC) 0 k η
      = k ^ 2 - (ν ^ 2 - 1 / 4) / η ^ 2 := by
  have d : ∀ (c r : ℝ), ∀ s < 0, HasDerivAt (fun x => c * (-x) ^ r)
      (-(c * r) * (-s) ^ (r - 1)) s := by
    intro c r s hs
    have h := (((hasDerivAt_id s).fun_neg).rpow_const (p := r)
      (Or.inl (neg_pos.2 hs).ne')).const_mul c
    simp only [id_eq] at h
    exact h.congr_deriv (by ring)
  have e : deriv (fun x => C * (-x) ^ (1 / 2 - ν))
      =ᶠ[𝓝 η] fun x => -(C * (1 / 2 - ν)) * (-x) ^ (1 / 2 - ν - 1) :=
    Filter.eventuallyEq_of_mem (Iio_mem_nhds hη) fun s hs => (d _ _ s hs).deriv
  have h2 : deriv (deriv (powerConformalScaleFactor C ν hC).toFun) η
      = -(-(C * (1 / 2 - ν)) * (1 / 2 - ν - 1)) * (-η) ^ (1 / 2 - ν - 1 - 1) :=
    e.deriv_eq.trans (d _ _ η hη).deriv
  have h0 : 0 < -η := neg_pos.2 hη
  have h3 : (-η) ^ (1 / 2 - ν - 1 - 1) = (-η) ^ (1 / 2 - ν) / η ^ 2 := by
    rw [show 1 / 2 - ν - 1 - 1 = 1 / 2 - ν - (2 : ℕ) by push_cast; ring,
      Real.rpow_sub_natCast h0.ne', neg_sq]
  rw [modeCoefficient, h2, h3, Pi.zero_apply, mul_zero, add_zero]
  change k ^ 2 - _ / (C * (-η) ^ (1 / 2 - ν)) = _
  have := (Real.rpow_pos_of_pos h0 (1 / 2 - ν)).ne'
  have := hC.ne'
  have := hη.ne
  field_simp
  ring

private theorem continuousOn_q (ν : ℝ) :
    ContinuousOn (fun x : ℝ => (ν ^ 2 - 1 / 4) / x ^ 2) (Iio 0) :=
  continuousOn_const.div (continuousOn_id.pow 2) fun _ hx => pow_ne_zero 2 (ne_of_lt hx)

private theorem integrableOn_q (ν : ℝ) :
    IntegrableOn (fun x : ℝ => (ν ^ 2 - 1 / 4) / x ^ 2) (Iic (-1)) := by
  have h : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have h' : IntegrableOn (fun x : ℝ => (-x) ^ (-2 : ℝ)) (Iic (-1)) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have := h.comp_neg
    rwa [neg_Ioi] at this
  refine Integrable.congr (h'.const_mul (ν ^ 2 - 1 / 4)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x (hx : x ≤ -1)
  rw [Real.rpow_neg (by linarith), Real.rpow_two, neg_sq]
  ring

/-- `w` solves `w'' + (1 - (ν² - 1/4)/x²) w = 0` on `(-∞, 0)` and becomes `e^(-ix)` at `-∞`. -/
structure IsPowerLawVacuum (ν : ℝ) (w w' : ℝ → ℂ) : Prop where
  /-- The equation. -/
  solution : IsOscillatorSolutionOn (fun x => 1 - (ν ^ 2 - 1 / 4) / x ^ 2) (Iio 0) w w'
  /-- The value at early times. -/
  tendsto : Tendsto (fun x : ℝ => w x - Complex.exp (-(Complex.I * x))) atBot (𝓝 0)
  /-- The derivative at early times. -/
  tendsto_deriv : Tendsto (fun x : ℝ => w' x - -Complex.I * Complex.exp (-(Complex.I * x)))
    atBot (𝓝 0)

/-- **The vacuum solution exists** for every `ν`. -/
theorem exists_powerLaw_vacuum (ν : ℝ) : ∃ w w' : ℝ → ℂ, IsPowerLawVacuum ν w w' := by
  obtain ⟨w, w', h, h1, h2⟩ := exists_solution_with_asymptotic_form (continuousOn_q ν)
    (integrableOn_q ν) 1 0
  exact ⟨w, w', h, by simpa using h1, by simpa using h2⟩

variable {ν k C : ℝ} {w w' : ℝ → ℂ}

/-- **The mode `w(kη)/√(2k)`** solves the mode equation of wave number `k`, is normalized,
`u v̄ - ū v = i`, and becomes the plane wave `e^(-ikη)/√(2k)` at early times. -/
theorem scaledMode_vacuum (h : IsPowerLawVacuum ν w w') (hC : 0 < C) (hk : 0 < k) :
    IsOscillatorSolutionOn (modeCoefficient (powerConformalScaleFactor C ν hC) 0 k) (Iio 0)
        (scaledMode w k) (fun η => k * scaledMode w' k η) ∧
      (∀ η < 0, modeWronskian (scaledMode w k) (fun η => k * scaledMode w' k η) η
        = Complex.I) ∧
      Tendsto (fun η => scaledMode w k η - planeWaveMode k η) atBot (𝓝 0) := by
  have hs : (0 : ℝ) < √(2 * k) := Real.sqrt_pos.2 (by positivity)
  have hmem : ∀ η < 0, k * η < 0 := fun η hη => mul_neg_of_pos_of_neg hk hη
  have hpre : (fun x => k * x) ⁻¹' Iio 0 = Iio 0 := by
    ext x
    exact ⟨fun hx => neg_of_mul_neg_right hx hk.le, hmem x⟩
  refine ⟨?_, fun η hη => ?_, ?_⟩
  · have h1 := (h.solution.comp_mul k).const_mul ((√(2 * k) : ℝ) : ℂ)⁻¹
    rw [hpre] at h1
    have h2 := h1.congr_coeff (p := modeCoefficient (powerConformalScaleFactor C ν hC) 0 k)
      fun η (hη : η < 0) => by
        rw [modeCoefficient_powerConformal hC hη]
        have := hk.ne'
        have := hη.ne
        field_simp
    have e1 : (fun x => ((√(2 * k) : ℝ) : ℂ)⁻¹ * w (k * x)) = scaledMode w k :=
      funext fun x => by rw [scaledMode, div_eq_inv_mul]
    have e2 : (fun x => ((√(2 * k) : ℝ) : ℂ)⁻¹ * k • w' (k * x))
        = fun η => k * scaledMode w' k η :=
      funext fun x => by
        rw [scaledMode, Complex.real_smul]
        ring
    rwa [e1, e2] at h2
  · have hW := modeWronskian_of_asymptotic_form h.solution (A := 1) (B := 0)
      (by simpa using h.tendsto) (by simpa using h.tendsto_deriv) (hmem η hη)
    rw [map_one, map_zero, Complex.ofReal_one, Complex.ofReal_zero, sub_zero, mul_one,
      modeWronskian] at hW
    have hsq : ((√(2 * k) : ℝ) : ℂ) ^ 2 = 2 * k := by
      exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 * k by positivity)
    have hs0 : ((√(2 * k) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    simp only [modeWronskian, scaledMode, map_mul, map_div₀, Complex.conj_ofReal]
    generalize ((√(2 * k) : ℝ) : ℂ) = c at hsq hs0 ⊢
    field_simp
    linear_combination (k : ℂ) * hW - Complex.I * hsq
  · have hb : Tendsto (fun η => k * η) atBot atBot := tendsto_id.const_mul_atBot hk
    have := (h.tendsto.comp hb).div_const ((√(2 * k) : ℝ) : ℂ)
    rw [zero_div] at this
    refine this.congr fun η => ?_
    rw [Function.comp_apply, scaledMode, planeWaveMode, sub_div]
    push_cast
    ring_nf

/-- **The vacuum of the short waves is unique**: a solution of the mode equation that becomes the
plane wave at early times is `w(kη)/√(2k)`. -/
theorem eqOn_scaledMode_of_tendsto (h : IsPowerLawVacuum ν w w') (hC : 0 < C) (hk : 0 < k)
    {u v : ℝ → ℂ}
    (hu : IsOscillatorSolutionOn (modeCoefficient (powerConformalScaleFactor C ν hC) 0 k)
      (Iio 0) u v)
    (ht : Tendsto (fun η => u η - planeWaveMode k η) atBot (𝓝 0)) :
    EqOn u (scaledMode w k) (Iio 0) ∧ EqOn v (fun η => k * scaledMode w' k η) (Iio 0) := by
  obtain ⟨h1, h2, h3⟩ := scaledMode_vacuum h hC hk
  have hs : (0 : ℝ) < √(2 * k) := Real.sqrt_pos.2 (by positivity)
  refine h1.eqOn_of_tendsto_sub hu h1 h2 hk.ne' (b := ((√(2 * k) : ℝ) : ℂ)⁻¹)
    (inv_ne_zero (Complex.ofReal_ne_zero.2 hs.ne')) ?_ ?_
  · refine h3.congr fun η => ?_
    rw [planeWaveMode, div_eq_inv_mul]
  · have := ht.sub h3
    rw [sub_zero] at this
    exact this.congr fun η => by ring

/-- **The spectrum of power law inflation**: at late times it is `P₁ k^(3 - 2ν)` with a constant
`P₁ > 0`, for `ν > 0`. -/
theorem exists_spectrum_powerLaw (h : IsPowerLawVacuum ν w w') (hC : 0 < C) (hν : 0 < ν) :
    ∃ P₁ > 0, ∀ k > 0,
      Tendsto (fluctuationSpectrum (powerConformalScaleFactor C ν hC) (scaledMode w k) k)
        (𝓝[<] 0) (𝓝 (P₁ * k ^ (3 - 2 * ν))) := by
  set a := powerConformalScaleFactor C ν hC with ha
  obtain ⟨h1, h2, -⟩ := scaledMode_vacuum h hC one_pos
  have hsub : Ico (-1 : ℝ) 0 ⊆ Iio 0 := Ico_subset_Iio_self
  obtain ⟨L, hL, hlim⟩ := exists_tendsto_mode_ne_zero (a := a) (x₁ := -1) (k := 1)
    (isFrozenCoefficient_powerConformal hC hν (by norm_num)) hsub (h1.mono hsub)
    (h2 (-1) (by norm_num))
  refine ⟨Complex.normSq L / (2 * π ^ 2),
    div_pos (Complex.normSq_pos.2 hL) (by positivity), fun k hk => ?_⟩
  have hb : Tendsto (fun η => k * η) (𝓝[<] 0) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun η hη =>
      mul_neg_of_pos_of_neg hk hη⟩
    have : Tendsto (fun η : ℝ => k * η) (𝓝 0) (𝓝 (k * 0)) := tendsto_id.const_mul k
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hmode : Tendsto (fun η => scaledMode w k η / a.toFun η) (𝓝[<] 0)
      (𝓝 ((k ^ (-ν) : ℝ) * L)) := by
    refine ((hlim.comp hb).const_mul _).congr'
      (eventually_nhdsWithin_of_forall fun η (hη : η < 0) => ?_)
    have h0 : 0 < -η := neg_pos.2 hη
    -- `a(kη) = k^(1/2 - ν) a(η)` and `√(2k) = √2 k^(1/2)`
    have e1 : a.toFun (k * η) = k ^ (1 / 2 - ν) * a.toFun η := by
      change C * (-(k * η)) ^ (1 / 2 - ν) = k ^ (1 / 2 - ν) * (C * (-η) ^ (1 / 2 - ν))
      rw [← mul_neg, Real.mul_rpow hk.le h0.le]
      ring
    have e2 : √(2 * k) = √(2 * 1) * (k ^ (1 / 2 - ν) * k ^ ν) := by
      rw [← Real.rpow_add hk, sub_add_cancel, ← Real.sqrt_eq_rpow, mul_one,
        Real.sqrt_mul zero_le_two]
    have n1 : a.toFun η ≠ 0 := a.ne_zero hη
    have n2 : k ^ (1 / 2 - ν) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
    have n3 : k ^ ν ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
    have n4 : √(2 * 1) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    simp only [Function.comp_apply, scaledMode, one_mul]
    rw [e1, e2, Real.rpow_neg hk.le]
    have c1 : (a.toFun η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 n1
    have c2 : ((k ^ (1 / 2 - ν) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 n2
    have c3 : ((k ^ ν : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 n3
    have c4 : ((√(2 * 1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 n4
    simp only [Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp
  have := ((Complex.continuous_normSq.tendsto _).comp hmode).const_mul (k ^ 3 / (2 * π ^ 2))
  have e : k ^ 3 / (2 * π ^ 2) * Complex.normSq ((k ^ (-ν) : ℝ) * L)
      = Complex.normSq L / (2 * π ^ 2) * k ^ (3 - 2 * ν) := by
    have e3 : k ^ (3 - 2 * ν) = k ^ 3 * (k ^ (-ν) * k ^ (-ν)) := by
      rw [← Real.rpow_add hk, ← Real.rpow_natCast, ← Real.rpow_add hk]
      congr 1
      push_cast
      ring
    rw [Complex.normSq_mul, Complex.normSq_ofReal, e3]
    ring
  rw [e] at this
  exact this

/-- **The tilt for `a = (x⁰)^p`**: with `ν = 3/2 + 1/(p - 1)` the exponent of the spectrum is
`3 - 2ν = -2/(p - 1)`. -/
theorem tilt_powerLaw (p : ℝ) : 3 - 2 * (3 / 2 + 1 / (p - 1)) = -(2 / (p - 1)) := by
  ring

/-- **Fast power law inflation gives nearly the same spectrum for all `k`.** -/
theorem tendsto_tilt_powerLaw : Tendsto (fun p : ℝ => -(2 / (p - 1))) atTop (𝓝 0) := by
  have h : Tendsto (fun p : ℝ => p - 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  simpa using (h.const_div_atTop 2).neg

/-- **The vacuum solution for `ν = 5/2`**, that is for `a = (x⁰)²`:
`w = e^(-ix) (1 - 3i/x - 3/x²)`. -/
theorem powerLaw_vacuum_five_halves :
    IsPowerLawVacuum (5 / 2)
      (fun x => Complex.exp (-(Complex.I * x)) * (1 - 3 * Complex.I / x - 3 / x ^ 2))
      (fun x => Complex.exp (-(Complex.I * x))
        * (-Complex.I - 3 / x + 6 * Complex.I / x ^ 2 + 6 / x ^ 3)) := by
  have hexp : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (-(Complex.I * y)))
      (Complex.exp (-(Complex.I * x)) * -Complex.I) x := fun x => by
    have h := ((hasDerivAt_id (x : ℂ)).const_mul Complex.I).neg.cexp.comp_ofReal
    simpa using h
  have hinv : ∀ x : ℝ, x ≠ 0 → ∀ n : ℕ, HasDerivAt (fun y : ℝ => ((y : ℂ) ^ n)⁻¹)
      (-(n * (x : ℂ) ^ (n - 1)) / ((x : ℂ) ^ n) ^ 2) x := fun x hx n =>
    ((hasDerivAt_pow n (x : ℂ)).fun_inv
      (pow_ne_zero n (Complex.ofReal_ne_zero.2 hx))).comp_ofReal
  have hzero : ∀ n : ℕ, n ≠ 0 → Tendsto (fun x : ℝ => ((x : ℂ) ^ n)⁻¹) atBot (𝓝 0) := by
    intro n hn
    have h1 : Tendsto (fun x : ℝ => (x ^ n)⁻¹) atBot (𝓝 0) := by
      have := (tendsto_inv_atBot_zero (𝕜 := ℝ)).pow n
      rw [zero_pow hn] at this
      exact this.congr fun x => inv_pow x n
    have := (Complex.continuous_ofReal.tendsto 0).comp h1
    rw [Complex.ofReal_zero] at this
    exact this.congr fun x => by simp
  have hbdd : ∀ f : ℝ → ℂ, Tendsto f atBot (𝓝 0) →
      Tendsto (fun x : ℝ => Complex.exp (-(Complex.I * x)) * f x) atBot (𝓝 0) := by
    intro f hf
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    refine (tendsto_zero_iff_norm_tendsto_zero.1 hf).congr fun x => ?_
    rw [norm_mul, show -(Complex.I * x) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  refine ⟨⟨fun x (hx : x < 0) => ?_, fun x (hx : x < 0) => ?_⟩, ?_, ?_⟩
  · have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne
    have h := (hexp x).mul (((hasDerivAt_const x (1 : ℂ)).sub
      ((hinv x hx.ne 1).const_mul (3 * Complex.I))).sub ((hinv x hx.ne 2).const_mul 3))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · simp only [Pi.mul_apply, Pi.sub_apply, pow_one, div_eq_mul_inv]
    · simp only [Pi.sub_apply]
      push_cast
      field_simp
      ring_nf
      simp only [Complex.I_sq]
      ring
  · have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne
    have h := (hexp x).mul ((((hasDerivAt_const x (-Complex.I)).sub
      ((hinv x hx.ne 1).const_mul 3)).add ((hinv x hx.ne 2).const_mul (6 * Complex.I))).add
      ((hinv x hx.ne 3).const_mul 6))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, pow_one, div_eq_mul_inv]
    · simp only [Pi.sub_apply, Pi.add_apply, Complex.real_smul]
      push_cast
      field_simp
      ring_nf
      simp only [Complex.I_sq]
      ring
  · have h0 := ((hzero 1 one_ne_zero).const_mul (-(3 * Complex.I))).sub
      ((hzero 2 two_ne_zero).const_mul 3)
    rw [mul_zero, mul_zero, sub_zero] at h0
    have := hbdd _ h0
    refine this.congr fun x => ?_
    rw [pow_one]
    ring
  · have h0 := (((hzero 1 one_ne_zero).const_mul (-3)).add
      ((hzero 2 two_ne_zero).const_mul (6 * Complex.I))).add ((hzero 3 three_ne_zero).const_mul 6)
    rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero] at h0
    have := hbdd _ h0
    refine this.congr fun x => ?_
    rw [pow_one]
    ring

end PhysicsMath.Relativity.Cosmology

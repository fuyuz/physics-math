module

public import PhysicsMath.Mathematics.GaussianMellin
public import PhysicsMath.QuantumFieldTheory.ParticleCreation.ElectricCrossing
public import PhysicsMath.QuantumFieldTheory.ParticleCreation.Modes
public import PhysicsMath.QuantumFieldTheory.ParticleCreation.WeberDiagonal
public import PhysicsMath.QuantumMechanics.LandauZener.ExactSolution

/-!
# Pairs of scalar particles in a constant electric field

A mode of a charged field without spin in the constant field `E`, with the momentum `k` along the
field and the transverse mass `m`, obeys `q'' + (m² + (k + F t)²) q = 0` with `F = eE`. The mode
function that describes the vacuum in the past describes, in the future, `e^(-πm²/F)` particles:
the same number as for fermions (`ElectricCrossing.lean`), here with `|α|² - |β|² = 1`.

The solutions are Weber functions: `U_ν((1 + i) τ)` with `ν = 1/2 + iμ/2` solves
`x'' + (τ² + μ) x = 0`. It is a wave of positive frequency for `τ → ∞`, and its values at `τ = 0`
are Gamma functions, which connect it with the wave of positive frequency for `τ → -∞`.

## Physical assumptions
A free charged scalar field in a given homogeneous electric field, in the gauge of the vector
potential, which turns each momentum into `k + F t` (an input, as is the quantization of the free
modes). The field is not changed by the particles. Units `ħ = c = 1`.

## Main results
- `exists_scalarMode_vacuum`: a mode function with no quanta in the past and `e^(-πm²/F)` in the
  future
- `IsModeSolution.tendsto_createdNumber_constantField`: every mode function with no quanta in the
  past has this number in the future

## Not covered
The rate of pairs for scalar particles and the probability that the vacuum stays, and fields
that depend on time.

## References
- F. Sauter, *Über das Verhalten eines Elektrons im homogenen elektrischen Feld nach der
  relativistischen Theorie Diracs*, Z. Phys. 69, 742 (1931)
- J. Schwinger, *On Gauge Invariance and Vacuum Polarization*, Phys. Rev. 82, 664 (1951)
-/

@[expose] public section

open Complex Filter Set PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.LandauZener
open scoped ComplexConjugate Topology

namespace PhysicsMath.QuantumFieldTheory.ParticleCreation

/-- The order `ν = 1/2 + iμ/2`. -/
private noncomputable def weberOrder (μ : ℝ) : ℂ := 1 / 2 + (μ / 2 : ℝ) * I

/-- `U_ν((1 + i) τ)`, a solution of `x'' + (τ² + μ) x = 0`. -/
private noncomputable def scalarWave (μ τ : ℝ) : ℂ := weberFunction (weberOrder μ) ((1 + I) * τ)

private noncomputable def scalarWaveDeriv (μ τ : ℝ) : ℂ :=
  -(I * τ) * scalarWave μ τ - (1 + I) * weberFunction (weberOrder μ + 1) ((1 + I) * τ)

private theorem re_weberOrder (μ : ℝ) : (weberOrder μ).re = 1 / 2 := by
  simp [weberOrder]

private theorem re_weberOrder_pos (μ : ℝ) : 0 < (weberOrder μ).re := by
  rw [re_weberOrder]
  norm_num

private theorem re_weberOrder_succ_pos (μ : ℝ) : 0 < (weberOrder μ + 1).re := by
  rw [add_re, re_weberOrder, one_re]
  norm_num

private theorem hasDerivAt_scalarWave (μ τ : ℝ) :
    HasDerivAt (scalarWave μ) (scalarWaveDeriv μ τ) τ := by
  refine (hasDerivAt_weberFunction_diagonal (re_weberOrder_pos μ) τ).congr_deriv ?_
  rw [scalarWaveDeriv, scalarWave]
  linear_combination (-(τ * weberFunction (weberOrder μ) ((1 + I) * τ)) / 2) * I_sq

private theorem hasDerivAt_scalarWaveDeriv (μ τ : ℝ) :
    HasDerivAt (scalarWaveDeriv μ) (-((τ : ℂ) ^ 2 + μ) * scalarWave μ τ) τ := by
  have hrec : weberFunction (weberOrder μ + 1 + 1) ((1 + I) * τ)
      = weberOrder μ * weberFunction (weberOrder μ) ((1 + I) * τ)
        - (1 + I) * τ * weberFunction (weberOrder μ + 1) ((1 + I) * τ) := by
    have h := mul_gaussianMellin (re_weberOrder_pos μ) ((1 + I) * τ)
    have e : weberOrder μ + 2 = weberOrder μ + 1 + 1 := by ring
    rw [e] at h
    simp only [weberFunction]
    linear_combination (-cexp (-(((1 + I) * τ) ^ 2 / 4))) * h
  have h0 : HasDerivAt (fun τ : ℝ => -(I * τ)) (-I) τ := by
    simpa using ((hasDerivAt_id (τ : ℂ)).const_mul I).fun_neg.comp_ofReal
  refine ((h0.mul (hasDerivAt_scalarWave μ τ)).sub
    ((hasDerivAt_weberFunction_diagonal (re_weberOrder_succ_pos μ) τ).const_mul
      (1 + I))).congr_deriv ?_
  rw [hrec, scalarWaveDeriv, scalarWave, weberOrder]
  push_cast
  set u := weberFunction (1 / 2 + μ / 2 * I) ((1 + I) * τ)
  set v := weberFunction (1 / 2 + μ / 2 * I + 1) ((1 + I) * τ)
  linear_combination (μ * u + τ ^ 2 * u - (1 + I) * τ * v / 2 + (1 / 2 + μ / 2 * I) * u) * I_sq

/-- The energy `√(τ² + μ)` of the rescaled mode. -/
private noncomputable def rescaledEnergy (μ τ : ℝ) : ℝ := √(τ ^ 2 + μ)

/-- The wave has no negative frequency in the future. -/
private theorem tendsto_negativeAmplitude_scalarWave {μ : ℝ} (hμ : 0 ≤ μ) :
    Tendsto (fun τ => negativeAmplitude (rescaledEnergy μ τ) (scalarWave μ τ)
      (scalarWaveDeriv μ τ)) atTop (𝓝 0) := by
  have hω : Tendsto (fun τ => rescaledEnergy μ τ - τ) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun τ => μ / τ) ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_id)
    · filter_upwards [eventually_ge_atTop 0] with τ hτ
      rw [sub_nonneg]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right hμ)
    · filter_upwards [eventually_gt_atTop 0] with τ hτ
      rw [rescaledEnergy, sub_le_iff_le_add']
      refine Real.sqrt_le_iff.2 ⟨add_nonneg hτ.le (div_nonneg hμ hτ.le), ?_⟩
      have e : (τ + μ / τ) ^ 2 = τ ^ 2 + 2 * μ + (μ / τ) ^ 2 := by
        field_simp
        ring
      rw [e]
      linarith [sq_nonneg (μ / τ)]
  have hinv : Tendsto (fun τ => (((√(2 * rescaledEnergy μ τ))⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    have htop : Tendsto (fun τ => √(2 * rescaledEnergy μ τ)) atTop atTop := by
      refine Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop two_pos ?_)
      refine tendsto_atTop_mono' atTop ?_ tendsto_id
      filter_upwards [eventually_ge_atTop 0] with τ hτ
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right hμ)
    have h := (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp htop)
    rw [ofReal_zero] at h
    exact h
  have hnum := (((continuous_ofReal.tendsto 0).comp hω).mul
    (tendsto_weberFunction_diagonal (re_weberOrder_pos μ))).sub
    ((tendsto_weberFunction_diagonal (re_weberOrder_succ_pos μ)).const_mul (1 - I))
  rw [mul_zero, mul_zero, sub_zero] at hnum
  have h := hnum.mul hinv
  rw [mul_zero] at h
  refine h.congr fun τ => ?_
  rw [negativeAmplitude, div_eq_mul_inv, ← ofReal_inv, scalarWaveDeriv, scalarWave,
    Function.comp_apply]
  congr 1
  push_cast
  linear_combination (-((τ : ℂ) * weberFunction (weberOrder μ) ((1 + I) * τ))
    - weberFunction (weberOrder μ + 1) ((1 + I) * τ)) * I_mul_I

/-- **The connection at `τ = 0`**: `x(0) x̄'(0) = K (-(C - S) + i (C + S))` with `C = cosh(πμ/4)`,
`S = sinh(πμ/4)` and `K > 0`. -/
private theorem scalarWave_connection (μ : ℝ) :
    ∃ K > 0, (scalarWave μ 0 * conj (scalarWaveDeriv μ 0)).re = -(K * Real.exp (-(Real.pi * μ / 4)))
      ∧ (scalarWave μ 0 * conj (scalarWaveDeriv μ 0)).im = K * Real.exp (Real.pi * μ / 4) := by
  set C := Real.cosh (Real.pi * μ / 4) with hC
  set S := Real.sinh (Real.pi * μ / 4) with hS
  have hN : 0 < C ^ 2 + S ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos (Real.cosh_pos _) 2) (sq_nonneg _)
  set K := Real.pi * √2 / (2 * (C ^ 2 + S ^ 2)) with hK
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  refine ⟨K, div_pos (mul_pos Real.pi_pos h2) (mul_pos two_pos hN), ?_⟩
  set z : ℂ := 1 / 4 + (μ / 4 : ℝ) * I with hz
  have hprod : Gamma z * conj (Gamma (z + 1 / 2))
      = (Real.pi * √2 / (C ^ 2 + S ^ 2) : ℝ) * (C - S * I) := by
    have e : conj (z + 1 / 2) = 1 - z := by
      simp only [hz, map_add, map_div₀, map_mul, map_one, map_ofNat, conj_ofReal,
        conj_I]
      push_cast
      ring
    rw [← Gamma_conj, e, Gamma_mul_Gamma_one_sub]
    have hsin : Complex.sin (Real.pi * z) = (√2 / 2 : ℝ) * (C + S * I) := by
      have e1 : (Real.pi : ℂ) * z = (Real.pi / 4 : ℝ) + (Real.pi * μ / 4 : ℝ) * I := by
        rw [hz]
        push_cast
        ring
      rw [e1, Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I, ← ofReal_sin, ← ofReal_cos,
        ← ofReal_cosh, ← ofReal_sinh, Real.sin_pi_div_four, Real.cos_pi_div_four, ← hC, ← hS]
      ring
    have hne : (C : ℂ) + S * I ≠ 0 := fun h => by
      have := congrArg re h
      simp at this
      exact (Real.cosh_pos _).ne' this
    have h2C : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat]
    have hNC : (C : ℂ) ^ 2 + (S : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hN.ne'
    have h2ne : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h2.ne'
    rw [hsin, div_eq_iff (mul_ne_zero (ofReal_ne_zero.2 (div_ne_zero h2.ne' two_ne_zero)) hne)]
    push_cast
    field_simp
    linear_combination (-(C ^ 2 + S ^ 2 : ℂ)) * h2C + ((S : ℂ) ^ 2 * ((√2 : ℝ) : ℂ) ^ 2) * I_sq
  have h0 : ∀ s, weberFunction s 0 = gaussianMellin s 0 := fun s => by
    rw [weberFunction, zero_pow two_ne_zero, zero_div, neg_zero, Complex.exp_zero, one_mul]
  have hx : scalarWave μ 0 * conj (scalarWaveDeriv μ 0)
      = (K : ℂ) * (-(C - S : ℝ) + (C + S : ℝ) * I) := by
    have hzw : weberOrder μ / 2 = z := by
      rw [hz, weberOrder]
      push_cast
      ring
    have hzw' : (weberOrder μ + 1) / 2 = weberOrder μ / 2 + 1 / 2 := by ring
    have hpow : (2 : ℂ) ^ (weberOrder μ / 2 - 1) * conj ((2 : ℂ) ^ ((weberOrder μ + 1) / 2 - 1))
        = 1 / 2 := by
      have harg : arg (2 : ℂ) ≠ Real.pi := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from (ofReal_ofNat 2).symm,
          arg_ofReal_of_nonneg zero_le_two]
        exact Real.pi_ne_zero.symm
      have e : weberOrder μ / 2 - 1 + conj ((weberOrder μ + 1) / 2 - 1) = -1 := by
        rw [weberOrder, map_sub, map_div₀, map_add, map_add, map_mul, map_div₀, map_one,
          map_ofNat, conj_ofReal, conj_I]
        push_cast
        ring
      have hc : ∀ c : ℂ, conj ((2 : ℂ) ^ c) = (2 : ℂ) ^ conj c := fun c => by
        rw [cpow_conj _ _ harg, map_ofNat]
      rw [hc, ← cpow_add _ _ two_ne_zero, e, cpow_neg_one, one_div]
    have hzero : ((1 + I) * ((0 : ℝ) : ℂ)) = 0 := by rw [ofReal_zero, mul_zero]
    rw [scalarWaveDeriv, scalarWave, hzero, ofReal_zero, mul_zero, neg_zero, zero_mul, zero_sub,
      map_neg, map_mul, map_add, map_one, conj_I, h0, h0, gaussianMellin_zero (re_weberOrder_pos μ),
      gaussianMellin_zero (re_weberOrder_succ_pos μ), map_mul, hzw', ← hzw']
    have e : (2 : ℂ) ^ (weberOrder μ / 2 - 1) * Gamma (weberOrder μ / 2)
        * -((1 + -I) * (conj ((2 : ℂ) ^ ((weberOrder μ + 1) / 2 - 1))
          * conj (Gamma ((weberOrder μ + 1) / 2))))
        = -(1 - I) * ((2 : ℂ) ^ (weberOrder μ / 2 - 1)
          * conj ((2 : ℂ) ^ ((weberOrder μ + 1) / 2 - 1)))
          * (Gamma (weberOrder μ / 2) * conj (Gamma ((weberOrder μ + 1) / 2))) := by ring
    rw [e, hpow, hzw', hzw, hprod, hK]
    have hNC : (C : ℂ) ^ 2 + (S : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
    linear_combination (-(S : ℂ)) * I_sq
  have e1 : C - S = Real.exp (-(Real.pi * μ / 4)) := Real.cosh_sub_sinh _
  have e2 : C + S = Real.exp (Real.pi * μ / 4) := Real.cosh_add_sinh _
  rw [hx, ← e1, ← e2]
  constructor
  · simp only [mul_re, add_re, neg_re, ofReal_re, ofReal_im, I_re, I_im, mul_im, add_im, neg_im]
    ring
  · simp only [mul_re, add_re, neg_re, ofReal_re, ofReal_im, I_re, I_im, mul_im, add_im, neg_im]
    ring

private theorem isSecondOrderSolution_scalarWave {μ : ℝ} (hμ : 0 ≤ μ) :
    IsSecondOrderSolution (fun t => -rescaledEnergy μ t ^ 2) (scalarWave μ)
      (scalarWaveDeriv μ) := by
  refine ⟨hasDerivAt_scalarWave μ, continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_scalarWaveDeriv μ t).continuousAt, ∅, countable_empty, fun t _ => ?_⟩
  refine (hasDerivAt_scalarWaveDeriv μ t).congr_deriv ?_
  rw [rescaledEnergy, Real.sq_sqrt (add_nonneg (sq_nonneg _) hμ), real_smul]
  push_cast
  ring

/-- The Wronskian `x x̄' - x̄ x' = 2 i Im(x(0) x̄'(0))` at every time. -/
private theorem wronskian_scalarWave {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) :
    scalarWave μ t * conj (scalarWaveDeriv μ t) - conj (scalarWave μ t) * scalarWaveDeriv μ t
      = I * (2 * (scalarWave μ 0 * conj (scalarWaveDeriv μ 0)).im : ℝ) := by
  have hsol := isSecondOrderSolution_scalarWave hμ
  have hW0 : scalarWave μ 0 * conj (scalarWaveDeriv μ 0)
      - conj (scalarWave μ 0) * scalarWaveDeriv μ 0
      = I * (2 * (scalarWave μ 0 * conj (scalarWaveDeriv μ 0)).im : ℝ) := by
    have h := sub_conj (scalarWave μ 0 * conj (scalarWaveDeriv μ 0))
    rw [map_mul, conj_conj] at h
    rw [h]
    push_cast
    ring
  have this := hsol.wronskian_eq (hsol.map (Complex.conjCLE : ℂ →L[ℝ] ℂ)) t 0
  simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply] at this
  linear_combination this + hW0

/-- **The reflected wave**: `x(-t) = c x(t) + d x̄(t)` with `c = 2 R/(i D)` and
`d = -2 x(0) x'(0)/(i D)`, where `R + i D/2 = x(0) x̄'(0)`. -/
private theorem scalarWave_neg {μ R D : ℝ} (hμ : 0 ≤ μ) (hD0 : D ≠ 0)
    (hR : R = (scalarWave μ 0 * conj (scalarWaveDeriv μ 0)).re)
    (hD : D = 2 * (scalarWave μ 0 * conj (scalarWaveDeriv μ 0)).im) {c d : ℂ}
    (hc : c = 2 * R / (I * D))
    (hd : d = -(2 * scalarWave μ 0 * scalarWaveDeriv μ 0) / (I * D)) (t : ℝ) :
    scalarWave μ (-t) = c * scalarWave μ t + d * conj (scalarWave μ t) ∧
      -scalarWaveDeriv μ (-t)
        = c * scalarWaveDeriv μ t + d * conj (scalarWaveDeriv μ t) := by
  have hsol := isSecondOrderSolution_scalarWave hμ
  have hconj := hsol.map (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply] at hconj
  have hW0 := wronskian_scalarWave hμ 0
  rw [← hD] at hW0
  set x₀ := scalarWave μ 0 with hx₀
  set x₁ := scalarWaveDeriv μ 0 with hx₁
  have hID : I * (D : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hD0)
  have hRe : (2 : ℂ) * R = x₀ * conj x₁ + conj x₀ * x₁ := by
    have h := add_conj (x₀ * conj x₁)
    rw [map_mul, conj_conj, ← hR] at h
    rw [h]
    push_cast
    ring
  have hrefl : IsSecondOrderSolution (fun t => -rescaledEnergy μ t ^ 2)
      (fun t => scalarWave μ (-t)) (fun t => -scalarWaveDeriv μ (-t)) := by
    have h1 : ∀ t, HasDerivAt (fun t => scalarWave μ (-t)) (-scalarWaveDeriv μ (-t)) t :=
      fun t => ((hasDerivAt_scalarWave μ (-t)).scomp t (hasDerivAt_neg t)).congr_deriv
        (neg_one_smul ℝ _)
    have h2 : ∀ t, HasDerivAt (fun t => -scalarWaveDeriv μ (-t))
        ((-rescaledEnergy μ t ^ 2 : ℝ) • scalarWave μ (-t)) t := fun t => by
      refine ((hasDerivAt_scalarWaveDeriv μ (-t)).scomp t (hasDerivAt_neg t)).fun_neg
        |>.congr_deriv ?_
      simp only [rescaledEnergy, Real.sq_sqrt (add_nonneg (sq_nonneg _) hμ), real_smul]
      push_cast
      ring
    exact ⟨h1, continuous_iff_continuousAt.2 fun t => (h2 t).continuousAt, ∅,
      countable_empty, fun t _ => h2 t⟩
  have hcomb := (hsol.map ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ)).add
    (hconj.map ((ContinuousLinearMap.mul ℂ ℂ d).restrictScalars ℝ))
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.mul_apply']
    at hcomb
  have hq_cont : Continuous fun t => -rescaledEnergy μ t ^ 2 := by
    unfold rescaledEnergy
    fun_prop
  have h0 : scalarWave μ (-0) = c * scalarWave μ 0 + d * conj (scalarWave μ 0) := by
    rw [neg_zero, ← hx₀, hc, hd, hRe]
    field_simp
    linear_combination -(x₀ * hW0)
  have h0' : -scalarWaveDeriv μ (-0)
      = c * scalarWaveDeriv μ 0 + d * conj (scalarWaveDeriv μ 0) := by
    rw [neg_zero, ← hx₁, hc, hd, hRe]
    field_simp
    linear_combination x₁ * hW0
  have h := hrefl.ext hcomb (isRegularCoefficient_of_continuous hq_cont) (x₀ := 0) h0 h0'
  exact ⟨congrFun h.1 t, congrFun h.2 t⟩

/-- The rescaled mode that is the vacuum in the past, `N x̄(-τ)`, and the one that it becomes. -/
private theorem exists_rescaled_mode {μ : ℝ} (hμ : 0 ≤ μ) :
    ∃ q p : ℝ → ℂ, IsModeSolution (rescaledEnergy μ) q p ∧
      Tendsto (fun τ => createdNumber (rescaledEnergy μ τ) (q τ) (p τ)) atBot (𝓝 0) ∧
      Tendsto (fun τ => createdNumber (rescaledEnergy μ τ) (q τ) (p τ)) atTop
        (𝓝 (Real.exp (-(Real.pi * μ)))) := by
  obtain ⟨K, hK, hre, him⟩ := scalarWave_connection μ
  set x₀ := scalarWave μ 0 with hx₀
  set x₁ := scalarWaveDeriv μ 0 with hx₁
  set R := (x₀ * conj x₁).re with hR
  set J := (x₀ * conj x₁).im with hJ
  have hJ0 : 0 < J := by
    rw [him]
    exact mul_pos hK (Real.exp_pos _)
  set D := 2 * J with hD
  have hD0 : 0 < D := mul_pos two_pos hJ0
  set N : ℝ := (√D)⁻¹ with hN
  have hN2 : N ^ 2 * D = 1 := by
    rw [hN, inv_pow, Real.sq_sqrt hD0.le, inv_mul_cancel₀ hD0.ne']
  have hsol := isSecondOrderSolution_scalarWave hμ
  have hW : ∀ t, scalarWave μ t * conj (scalarWaveDeriv μ t)
      - conj (scalarWave μ t) * scalarWaveDeriv μ t = I * D :=
    wronskian_scalarWave hμ
  -- the mode
  set q : ℝ → ℂ := fun t => N * conj (scalarWave μ (-t)) with hq
  set p : ℝ → ℂ := fun t => -(N * conj (scalarWaveDeriv μ (-t))) with hp
  have hqd : ∀ t, HasDerivAt q (p t) t := fun t => by
    have h := (hasDerivAt_scalarWave μ (-t)).scomp t (hasDerivAt_neg t)
    refine (((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t h).const_mul
      (N : ℂ)).congr_deriv ?_
    simp [hp]
  have hpd : ∀ t, HasDerivAt p ((-rescaledEnergy μ t ^ 2 : ℝ) • q t) t := fun t => by
    have h := (hasDerivAt_scalarWaveDeriv μ (-t)).scomp t (hasDerivAt_neg t)
    refine (((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t h).const_mul
      (N : ℂ)).fun_neg.congr_deriv ?_
    simp only [rescaledEnergy, Real.sq_sqrt (add_nonneg (sq_nonneg _) hμ), real_smul,
      ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_neg, map_mul, map_add, map_pow,
      conj_ofReal, hq]
    push_cast
    ring
  have hmode : IsModeSolution (rescaledEnergy μ) q p := by
    refine ⟨⟨hqd, continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt, ∅,
      countable_empty, fun t _ => hpd t⟩, fun t => ?_⟩
    have h := hW (-t)
    have hNC : (N : ℂ) ^ 2 * D = 1 := by exact_mod_cast hN2
    simp only [hq, hp, map_mul, map_neg, conj_ofReal, conj_conj]
    linear_combination ((N : ℂ) ^ 2) * h + I * hNC
  -- the energies are even
  have heven : ∀ t, rescaledEnergy μ (-t) = rescaledEnergy μ t := fun t => by
    rw [rescaledEnergy, rescaledEnergy, neg_sq]
  have hneg := tendsto_negativeAmplitude_scalarWave hμ
  have hωpos : ∀ᶠ t in atTop, 0 < rescaledEnergy μ t := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos ht 2) hμ)
  refine ⟨q, p, hmode, ?_, ?_⟩
  · have h := ((hneg.comp tendsto_neg_atBot_atTop).norm.pow 2).const_mul (N ^ 2)
    rw [norm_zero, zero_pow two_ne_zero, mul_zero] at h
    refine h.congr fun t => ?_
    have e : negativeAmplitude (rescaledEnergy μ t) (q t) (p t)
        = N * conj (negativeAmplitude (rescaledEnergy μ (-t)) (scalarWave μ (-t))
          (scalarWaveDeriv μ (-t))) := by
      rw [heven, negativeAmplitude, negativeAmplitude, map_div₀, map_sub, map_mul, map_mul,
        conj_ofReal, conj_ofReal, conj_I]
      simp only [hq, hp]
      ring
    rw [createdNumber, e, norm_mul, norm_conj, norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
      Function.comp_apply]
  · -- expand `x(-t)` in `x` and `x̄`
    set c : ℂ := 2 * R / (I * D) with hc
    set d : ℂ := -(2 * x₀ * x₁) / (I * D) with hd
    have hexp := scalarWave_neg hμ hD0.ne' hR hD hc hd
    have key : ∀ t, negativeAmplitude (rescaledEnergy μ t) (q t) (p t)
        = N * (conj c * conj (positiveAmplitude (rescaledEnergy μ t) (scalarWave μ t)
            (scalarWaveDeriv μ t))
          + conj d * negativeAmplitude (rescaledEnergy μ t) (scalarWave μ t)
            (scalarWaveDeriv μ t)) := by
      intro t
      have e1 := (hexp t).1
      have e2 : scalarWaveDeriv μ (-t)
          = -(c * scalarWaveDeriv μ t + d * conj (scalarWaveDeriv μ t)) := by
        rw [← (hexp t).2, neg_neg]
      simp only [hq, hp, e1, e2, negativeAmplitude, positiveAmplitude, map_add, map_mul, map_neg,
        map_div₀, conj_ofReal, conj_I, conj_conj]
      ring
    have hpos : Tendsto (fun t => ‖positiveAmplitude (rescaledEnergy μ t) (scalarWave μ t)
        (scalarWaveDeriv μ t)‖ ^ 2) atTop (𝓝 D) := by
      have h := (hneg.norm.pow 2).add_const D
      rw [norm_zero, zero_pow two_ne_zero, zero_add] at h
      refine h.congr' ?_
      filter_upwards [hωpos] with t ht
      have hNC : ((N : ℂ)) ^ 2 * D = 1 := by exact_mod_cast hN2
      have hw : (N * scalarWave μ t) * conj (N * scalarWaveDeriv μ t)
          - conj (N * scalarWave μ t) * (N * scalarWaveDeriv μ t) = I := by
        simp only [map_mul, conj_ofReal]
        linear_combination ((N : ℂ) ^ 2) * hW t + I * hNC
      have h1 := normSq_positiveAmplitude_sub ht hw
      have hlin : ∀ f : ℝ → ℂ → ℂ → ℂ, f = positiveAmplitude ∨ f = negativeAmplitude →
          ‖f (rescaledEnergy μ t) (N * scalarWave μ t) (N * scalarWaveDeriv μ t)‖ ^ 2
            = N ^ 2 * ‖f (rescaledEnergy μ t) (scalarWave μ t) (scalarWaveDeriv μ t)‖ ^ 2 := by
        intro f hf
        have e : f (rescaledEnergy μ t) (N * scalarWave μ t) (N * scalarWaveDeriv μ t)
            = N * f (rescaledEnergy μ t) (scalarWave μ t) (scalarWaveDeriv μ t) := by
          rcases hf with rfl | rfl
          · rw [positiveAmplitude, positiveAmplitude]
            ring
          · rw [negativeAmplitude, negativeAmplitude]
            ring
        rw [e, norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [createdNumber, hlin _ (Or.inl rfl), hlin _ (Or.inr rfl), ← mul_sub] at h1
      have hN0 : N ^ 2 ≠ 0 := left_ne_zero_of_mul_eq_one hN2
      refine mul_left_cancel₀ hN0 ?_
      linear_combination hN2 - h1
    have hlim : Tendsto (fun t => createdNumber (rescaledEnergy μ t) (q t) (p t)) atTop
        (𝓝 (N ^ 2 * (‖c‖ ^ 2 * D))) := by
      -- the term with `negativeAmplitude` drops out
      have hmain : Tendsto (fun t => ‖conj c * conj (positiveAmplitude (rescaledEnergy μ t)
          (scalarWave μ t) (scalarWaveDeriv μ t))‖) atTop (𝓝 (‖c‖ * √D)) := by
        have h := (hpos.sqrt).const_mul ‖c‖
        refine h.congr fun t => ?_
        rw [Real.sqrt_sq (norm_nonneg _), norm_mul, norm_conj, norm_conj]
      have hsmall := hneg.const_mul (conj d)
      rw [mul_zero] at hsmall
      have hsum : Tendsto (fun t => ‖conj c * conj (positiveAmplitude (rescaledEnergy μ t)
          (scalarWave μ t) (scalarWaveDeriv μ t))
          + conj d * negativeAmplitude (rescaledEnergy μ t) (scalarWave μ t)
            (scalarWaveDeriv μ t)‖) atTop (𝓝 (‖c‖ * √D)) := by
        refine hmain.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun t => ?_)
          (norm_zero (E := ℂ) ▸ hsmall.norm))
        rw [Real.dist_eq, abs_sub_comm]
        refine (abs_norm_sub_norm_le _ _).trans_eq ?_
        rw [add_sub_cancel_left]
      have h := (hsum.pow 2).const_mul (N ^ 2)
      rw [mul_pow, Real.sq_sqrt hD0.le] at h
      refine h.congr fun t => ?_
      rw [createdNumber, key, norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    have hval : N ^ 2 * (‖c‖ ^ 2 * D) = Real.exp (-(Real.pi * μ)) := by
      have hcn : ‖c‖ = |R| / J := by
        rw [hc, norm_div, norm_mul, norm_mul, norm_I, one_mul, norm_real, norm_real,
          RCLike.norm_ofNat, Real.norm_eq_abs, Real.norm_of_nonneg hD0.le, hD]
        field_simp
      have hratio : |R| / J = Real.exp (-(Real.pi * μ / 2)) := by
        rw [hre, him, abs_neg, abs_of_pos (mul_pos hK (Real.exp_pos _)),
          mul_div_mul_left _ _ hK.ne', ← Real.exp_sub]
        congr 1
        ring
      rw [← mul_assoc, mul_right_comm, hN2, one_mul, hcn, hratio, sq, ← Real.exp_add]
      congr 1
      ring
    rwa [hval] at hlim

/-- **The vacuum of the past has `e^(-πm²/F)` particles in the future**, in the mode with the
momentum `k` and the transverse mass `m` in the force `F > 0`. -/
theorem exists_scalarMode_vacuum {F : ℝ} (hF : 0 < F) (k m : ℝ) :
    ∃ q p : ℝ → ℂ, IsModeSolution (fieldEnergy F k m) q p ∧
      Tendsto (fun t => createdNumber (fieldEnergy F k m t) (q t) (p t)) atBot (𝓝 0) ∧
      Tendsto (fun t => createdNumber (fieldEnergy F k m t) (q t) (p t)) atTop
        (𝓝 (pairProbability F m)) := by
  obtain ⟨q, p, h, h1, h2⟩ := exists_rescaled_mode (μ := m ^ 2 / F)
    (div_nonneg (sq_nonneg m) hF.le)
  have hr0 : 0 < √F := Real.sqrt_pos.2 hF
  have hr2 : √F ^ 2 = F := Real.sq_sqrt hF.le
  set τ : ℝ → ℝ := fun t => (k + F * t) / √F with hτ
  have hE : fieldEnergy F k m = fun t => √F * rescaledEnergy (m ^ 2 / F) (τ t) := funext fun t => by
    have e : (k + F * t) ^ 2 + m ^ 2 = √F ^ 2 * (τ t ^ 2 + m ^ 2 / F) := by
      simp only [hτ]
      rw [div_pow, hr2]
      field_simp
    rw [fieldEnergy, rescaledEnergy, e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr0.le]
  obtain ⟨Q, P, hmode, hN⟩ := h.rescale hF k
  replace hmode : IsModeSolution (fieldEnergy F k m) Q P := hE ▸ hmode
  replace hN : ∀ t, createdNumber (fieldEnergy F k m t) (Q t) (P t)
      = createdNumber (rescaledEnergy (m ^ 2 / F) (τ t)) (q (τ t)) (p (τ t)) := fun t => by
    rw [hE]
    exact hN t
  have hτtop : Tendsto τ atTop atTop :=
    (tendsto_atTop_add_const_left _ k (tendsto_id.const_mul_atTop hF)).atTop_div_const hr0
  have hτbot : Tendsto τ atBot atBot :=
    (tendsto_atBot_add_const_left _ k (tendsto_id.const_mul_atBot hF)).atBot_div_const hr0
  have hP2 : pairProbability F m = Real.exp (-(Real.pi * (m ^ 2 / F))) := by
    rw [pairProbability, mul_div_assoc]
  exact ⟨Q, P, hmode, (h1.comp hτbot).congr fun t => (hN t).symm,
    hP2 ▸ (h2.comp hτtop).congr fun t => (hN t).symm⟩

/-- **Every mode function without quanta in the past has `e^(-πm²/F)` of them in the future.** -/
theorem IsModeSolution.tendsto_createdNumber_constantField {F k m : ℝ} {q p : ℝ → ℂ}
    (h : IsModeSolution (fieldEnergy F k m) q p) (hF : 0 < F)
    (h0 : Tendsto (fun t => createdNumber (fieldEnergy F k m t) (q t) (p t)) atBot (𝓝 0)) :
    Tendsto (fun t => createdNumber (fieldEnergy F k m t) (q t) (p t)) atTop
      (𝓝 (pairProbability F m)) := by
  obtain ⟨u, v, h', hu0, hu1⟩ := exists_scalarMode_vacuum hF k m
  have hc : Continuous (fieldEnergy F k m) := by
    unfold fieldEnergy
    fun_prop
  have hpos : ∀ᶠ t in atBot, 0 < fieldEnergy F k m t := by
    filter_upwards [eventually_lt_atBot (-k / F)] with t ht
    have h1 : k + F * t < 0 := by
      have := (lt_div_iff₀ hF).1 ht
      linarith
    exact Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_neg h1) (sq_nonneg m))
  exact hu1.congr fun t => h'.createdNumber_eq_of_vacuum h hc hpos hu0 h0 _ t

end PhysicsMath.QuantumFieldTheory.ParticleCreation

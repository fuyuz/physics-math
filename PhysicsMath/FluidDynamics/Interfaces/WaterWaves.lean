module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.FluidDynamics.Interfaces.Disturbance

/-!
# Waves on water

Water of density `ρ` and depth `d` below air of constant pressure, under gravity `g` and with the
surface tension `γ`. A wave `∝ e^{i(kx₁ − ωt)}` exists iff `ω² = (gk + γk³/ρ) tanh(kd)`. In deep
water `ω² = gk + γk³/ρ`: the slowest waves have the speed `c² = 2√(gγ/ρ)`, long waves are carried
by gravity and travel in groups at half their phase speed, short ones are carried by surface tension
and their groups travel at three halves of it. Long waves in water of depth `d` have the speed
`√(gd)`.

## Physical assumptions
The linearized description is the input: `Δφ = 0` in `−d < x₃ < 0`, `∂₃φ = 0` at the bottom, and at
`x₃ = 0` the surface moves with the water, `∂ₜη = ∂₃φ`, and the pressure `−ρ(∂ₜφ + gη)` of the
water differs from that of the air by the surface tension times the curvature. Deep water is also
the case `ρ₂ = 0`, `V₁ = V₂ = 0` of `IsInterfaceDisturbance`.

## Main definitions
- `IsWaterWave`, `deepFrequency`

## Main results
- `isWaterWave_mode_iff`, `interfaceDispersion_deepWater`
- `two_sqrt_le_sq_phaseSpeed`, `sq_phaseSpeed_eq_iff`
- `hasDerivAt_deepFrequency`, `tendsto_group_div_phase_zero`, `tendsto_group_div_phase_atTop`
- `tendsto_shallow_phaseSpeed`

## Not covered
The group velocity in water of finite depth, and the nonlinear waves.
-/

@[expose] public section

open Complex Filter PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped Topology

namespace PhysicsMath.FluidDynamics.Interfaces

/-- Linear waves on water of depth `d`: the velocity potential `φ` and the height `η` of the
surface. -/
structure IsWaterWave (ρ g γ d : ℝ) (φ η : Event → ℂ) : Prop where
  contDiff_potential : ContDiff ℝ 2 φ
  contDiff_height : ContDiff ℝ 2 η
  laplace : ∀ x : Event, x 3 ∈ Set.Icc (-d) 0 → spatialLaplacian φ x = 0
  /-- The water does not cross the bottom. -/
  bottom : ∀ x : Event, x 3 = -d → partialDeriv 3 φ x = 0
  /-- The surface moves with the water. -/
  kinematic : ∀ x : Event, x 3 = 0 → partialDeriv 0 η x = partialDeriv 3 φ x
  /-- The pressure below the surface is the surface tension times the curvature. -/
  dynamic : ∀ x : Event, x 3 = 0 →
    -ρ * (partialDeriv 0 φ x + g * η x) = -γ * partialDeriv 1 (partialDeriv 1 η) x

/-- The derivatives of `cosh(k(z + d))` and `sinh(k(z + d))`. -/
private theorem hasDerivAt_hyperbolic (k d z : ℝ) :
    HasDerivAt (fun z : ℝ => ((Real.cosh (k * (z + d)) : ℝ) : ℂ))
        (k * (Real.sinh (k * (z + d)) : ℝ)) z
      ∧ HasDerivAt (fun z : ℝ => ((Real.sinh (k * (z + d)) : ℝ) : ℂ))
        (k * (Real.cosh (k * (z + d)) : ℝ)) z := by
  have h : HasDerivAt (fun z : ℝ => k * (z + d)) k z := by
    simpa using ((hasDerivAt_id' z).add_const d).const_mul k
  exact ⟨h.cosh.ofReal_comp.congr_deriv (by push_cast; ring),
    h.sinh.ofReal_comp.congr_deriv (by push_cast; ring)⟩

/-- **The dispersion relation of water waves**: the mode `φ = A cosh(k(x₃ + d))`, `η = η₀`, each
times `e^{i(kx₁ − ωt)}`, with `k, d > 0` and `η₀ ≠ 0`, is a wave iff `A` is fixed by `η₀` and
`ω² = (gk + γk³/ρ) tanh(kd)`. -/
theorem isWaterWave_mode_iff {ρ g γ d k : ℝ} (hρ : ρ ≠ 0) (hd : 0 < d) (hk : 0 < k) (ω A : ℂ)
    {η₀ : ℂ} (hη : η₀ ≠ 0) :
    IsWaterWave ρ g γ d
        (interfaceWave k ω A fun z => (Real.cosh (k * (z + d)) : ℝ))
        (interfaceWave k ω η₀ fun _ => 1)
      ↔ A = -I * ω * η₀ / (k * Real.sinh (k * d))
        ∧ ω ^ 2 = ((g * k + γ * k ^ 3 / ρ) * Real.tanh (k * d) : ℝ) := by
  set C : ℝ → ℂ := fun z => (Real.cosh (k * (z + d)) : ℝ) with hC
  set S : ℝ → ℂ := fun z => (Real.sinh (k * (z + d)) : ℝ) with hS
  have dC : ∀ z, HasDerivAt C (k * S z) z := fun z => (hasDerivAt_hyperbolic k d z).1
  have dS : ∀ z, HasDerivAt S (k * C z) z := fun z => (hasDerivAt_hyperbolic k d z).2
  have d0 : ∀ z : ℝ, HasDerivAt (fun _ : ℝ => (1 : ℂ)) 0 z := fun z => hasDerivAt_const z 1
  have n03 : (0 : Fin 4) ≠ 3 := by decide
  have n13 : (1 : Fin 4) ≠ 3 := by decide
  have n01 : (0 : Fin 4) ≠ 1 := by decide
  have n23 : (2 : Fin 4) ≠ 3 := by decide
  have n21 : (2 : Fin 4) ≠ 1 := by decide
  have n20 : (2 : Fin 4) ≠ 0 := by decide
  have n31 : (3 : Fin 4) ≠ 1 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  set W : Event → ℂ := fun x => Complex.exp (I * (k * x 1 - ω * x 0)) with hW
  have W0 : ∀ x, W x ≠ 0 := fun x => Complex.exp_ne_zero _
  have s0 : 0 < Real.sinh (k * d) := Real.sinh_pos_iff.2 (mul_pos hk hd)
  have c0 : 0 < Real.cosh (k * d) := Real.cosh_pos _
  have hkS : (k : ℂ) * (Real.sinh (k * d) : ℝ) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 hk.ne') (ofReal_ne_zero.2 s0.ne')
  have val : ∀ (a ω' B : ℂ) (Z : ℝ → ℂ) (x : Event), a = ω' → interfaceWave k ω B Z x
      = B * Z (x 3) * W x := fun _ _ _ _ _ _ => rfl
  have v : ∀ (B : ℂ) (Z : ℝ → ℂ) (x : Event), interfaceWave k ω B Z x = B * Z (x 3) * W x :=
    fun _ _ _ => rfl
  have φ0 : ∀ x, partialDeriv 0 (interfaceWave k ω A C) x = -(I * ω) * (A * C (x 3) * W x) := by
    intro x
    rw [partialDeriv_interfaceWave k ω A dC]
    simp only [n03, n01, ite_true, ite_false, zero_add, v]
  have φ3 : partialDeriv 3 (interfaceWave k ω A C) = interfaceWave k ω (A * k) S := by
    rw [partialDeriv_interfaceWave k ω A dC]
    funext x
    simp only [n31, n30, ite_true, ite_false, zero_mul, add_zero, v]
    ring
  have η0 : ∀ x, partialDeriv 0 (interfaceWave k ω η₀ fun _ => 1) x = -(I * ω) * (η₀ * W x) := by
    intro x
    rw [partialDeriv_interfaceWave k ω η₀ d0]
    simp only [n03, n01, ite_true, ite_false, zero_add, v, mul_one]
  have η1 : partialDeriv 1 (interfaceWave k ω η₀ fun _ => 1)
      = interfaceWave k ω (I * k * η₀) fun _ => 1 := by
    rw [partialDeriv_interfaceWave k ω η₀ d0]
    funext x
    simp only [n13, ite_true, ite_false, zero_add, v]
    ring
  have η11 : ∀ x, partialDeriv 1 (partialDeriv 1 (interfaceWave k ω η₀ fun _ => 1)) x
      = -k ^ 2 * (η₀ * W x) := by
    intro x
    rw [η1, partialDeriv_interfaceWave k ω _ d0]
    simp only [n13, ite_true, ite_false, zero_add, v, mul_one]
    linear_combination ((k : ℂ) ^ 2 * η₀ * W x) * I_sq
  have C0 : C 0 = (Real.cosh (k * d) : ℝ) := by simp only [hC, zero_add]
  have S0 : S 0 = (Real.sinh (k * d) : ℝ) := by simp only [hS, zero_add]
  -- the two conditions at the surface as equations for the amplitudes
  have K : -(I * ω) * η₀ = A * k * S 0 ↔ A = -I * ω * η₀ / (k * Real.sinh (k * d)) := by
    rw [eq_div_iff hkS, S0]
    constructor <;> intro h <;> linear_combination -h
  have D : A = -I * ω * η₀ / (k * Real.sinh (k * d)) →
      (-ρ * (-(I * ω) * (A * C 0) + g * η₀) = -γ * (-k ^ 2 * η₀)
        ↔ ω ^ 2 = ((g * k + γ * k ^ 3 / ρ) * Real.tanh (k * d) : ℝ)) := by
    intro hA
    have key : -ρ * (-(I * ω) * (A * C 0) + g * η₀) - -γ * (-k ^ 2 * η₀)
        = ρ * η₀ * Real.cosh (k * d) / (k * Real.sinh (k * d))
          * (ω ^ 2 - ((g * k + γ * k ^ 3 / ρ) * Real.tanh (k * d) : ℝ)) := by
      have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ
      have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
      have hs : ((Real.sinh (k * d) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 s0.ne'
      have hc : ((Real.cosh (k * d) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 c0.ne'
      rw [hA, C0, Real.tanh_eq_sinh_div_cosh]
      simp only [ofReal_mul, ofReal_add, ofReal_div, ofReal_pow]
      generalize ((Real.sinh (k * d) : ℝ) : ℂ) = s at hs ⊢
      generalize ((Real.cosh (k * d) : ℝ) : ℂ) = c at hc ⊢
      field_simp
      linear_combination (-(ρ : ℂ) * ω ^ 2 * c) * I_sq
    have coeff : (ρ : ℂ) * η₀ * Real.cosh (k * d) / (k * Real.sinh (k * d)) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hρ) hη)
        (ofReal_ne_zero.2 c0.ne')) hkS
    rw [← sub_eq_zero, key, mul_eq_zero, or_iff_right coeff, sub_eq_zero]
  have o3 : (0 : Event) 3 = 0 := rfl
  constructor
  · intro H
    have k1 := H.kinematic 0 o3
    have dy := H.dynamic 0 o3
    rw [η0, φ3, v, o3] at k1
    rw [φ0, v, η11, o3] at dy
    have a := K.1 (mul_right_cancel₀ (W0 0) (by linear_combination k1))
    exact ⟨a, (D a).1 (mul_right_cancel₀ (W0 0) (by linear_combination dy))⟩
  · rintro ⟨a, disp⟩
    have k1 := K.2 a
    have dy := (D a).2 disp
    have cC : ContDiff ℝ 2 C :=
      ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const)).cosh
    refine
      { contDiff_potential := contDiff_interfaceWave _ _ _ cC
        contDiff_height := contDiff_interfaceWave _ _ _ contDiff_const
        laplace := fun x _ => ?_
        bottom := fun x hx => ?_
        kinematic := fun x hx => ?_
        dynamic := fun x hx => ?_ }
    · have d1 : partialDeriv 1 (interfaceWave k ω A C) = interfaceWave k ω (A * (I * k)) C := by
        rw [partialDeriv_interfaceWave k ω A dC]
        funext y
        simp only [n13, ite_true, ite_false, zero_add, v]
        ring
      have d2 : partialDeriv 2 (interfaceWave k ω A C) = fun _ => 0 := by
        rw [partialDeriv_interfaceWave k ω A dC]
        funext y
        simp only [n23, n21, n20, ite_false, zero_mul, add_zero]
      have e0 : (0 : Fin 3).succ = 1 := rfl
      have e1 : (1 : Fin 3).succ = 2 := rfl
      have e2 : (2 : Fin 3).succ = 3 := rfl
      have d11 := congrFun (partialDeriv_interfaceWave k ω (A * (I * k)) dC 1) x
      have d33 := congrFun (partialDeriv_interfaceWave k ω (A * k) dS 3) x
      simp only [n13, ite_true, ite_false, zero_add, v] at d11
      simp only [n31, n30, ite_true, ite_false, zero_mul, add_zero, v] at d33
      rw [spatialLaplacian, Fin.sum_univ_three, e0, e1, e2, d1, d2, φ3, d11, d33,
        partialDeriv_const, add_zero]
      linear_combination (A * (k : ℂ) ^ 2 * C (x 3) * W x) * I_sq
    · rw [φ3, v, hx]
      simp only [hS, neg_add_cancel, mul_zero, Real.sinh_zero, ofReal_zero, zero_mul]
    · rw [η0, φ3, v, hx]
      linear_combination W x * k1
    · rw [φ0, v, η11, hx]
      linear_combination W x * dy

/-- In deep water the dispersion relation of the interface is `ω² = gk + γk³/ρ`. -/
theorem interfaceDispersion_deepWater {ρ g γ k : ℝ} (hρ : ρ ≠ 0) (ω : ℂ) :
    InterfaceDispersion ρ 0 0 0 g γ k ω ↔ ω ^ 2 = (g * k + γ * k ^ 3 / ρ : ℝ) := by
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ
  unfold InterfaceDispersion
  simp only [ofReal_zero, mul_zero, sub_zero, zero_mul, add_zero]
  have e : (g : ℂ) * k * ρ + γ * k ^ 3 = ρ * ((g * k + γ * k ^ 3 / ρ : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [e, mul_right_inj' hρ']

/-- The frequency `√(gk + γk³/ρ)` of waves on deep water. -/
noncomputable def deepFrequency (ρ g γ k : ℝ) : ℝ := √(g * k + γ * k ^ 3 / ρ)

variable {ρ g γ d k : ℝ}

/-- The square of the phase velocity of waves on deep water is `g/k + γk/ρ`. -/
theorem sq_deepPhaseSpeed (hρ : 0 < ρ) (hg : 0 ≤ g) (hγ : 0 ≤ γ) (hk : 0 < k) :
    (deepFrequency ρ g γ k / k) ^ 2 = g / k + γ * k / ρ := by
  rw [div_pow, deepFrequency, Real.sq_sqrt (by positivity)]
  have := hk.ne'
  field_simp

/-- **The slowest waves**: no wave on deep water has `c² < 2√(gγ/ρ)`. -/
theorem two_sqrt_le_sq_phaseSpeed (hρ : 0 < ρ) (hg : 0 ≤ g) (hγ : 0 ≤ γ) (hk : 0 < k) :
    2 * √(g * γ / ρ) ≤ (deepFrequency ρ g γ k / k) ^ 2 := by
  rw [sq_deepPhaseSpeed hρ hg hγ hk]
  have a : 0 ≤ g / k := div_nonneg hg hk.le
  have b : 0 ≤ γ * k / ρ := by positivity
  have e : g * γ / ρ = (g / k) * (γ * k / ρ) := by
    have := hk.ne'
    field_simp
  rw [e, Real.sqrt_mul a]
  nlinarith [sq_nonneg (√(g / k) - √(γ * k / ρ)), Real.sq_sqrt a, Real.sq_sqrt b]

/-- The slowest waves have the wave number `√(gρ/γ)`. -/
theorem sq_phaseSpeed_eq_iff (hρ : 0 < ρ) (hg : 0 ≤ g) (hγ : 0 < γ) (hk : 0 < k) :
    (deepFrequency ρ g γ k / k) ^ 2 = 2 * √(g * γ / ρ) ↔ k = √(g * ρ / γ) := by
  rw [sq_deepPhaseSpeed hρ hg hγ.le hk]
  have a : 0 ≤ g / k := div_nonneg hg hk.le
  have b : 0 ≤ γ * k / ρ := by positivity
  have e : g * γ / ρ = (g / k) * (γ * k / ρ) := by
    have := hk.ne'
    field_simp
  have am : g / k + γ * k / ρ = 2 * √(g * γ / ρ) ↔ g / k = γ * k / ρ := by
    rw [e, Real.sqrt_mul a]
    have sa := Real.sq_sqrt a
    have sb := Real.sq_sqrt b
    constructor
    · intro h
      have : (√(g / k) - √(γ * k / ρ)) ^ 2 = 0 := by linear_combination h + sa + sb
      have := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      rw [← sa, ← sb, this]
    · intro h
      rw [h, Real.mul_self_sqrt b]
      ring
  have sq : g / k = γ * k / ρ ↔ k ^ 2 = g * ρ / γ := by
    rw [div_eq_div_iff hk.ne' hρ.ne', eq_div_iff hγ.ne']
    constructor <;> intro h <;> linear_combination -h
  rw [am, sq]
  constructor
  · intro h
    rw [← h, Real.sqrt_sq hk.le]
  · intro h
    rw [h, Real.sq_sqrt (by positivity)]

/-- The **group velocity** `dω/dk = (g + 3γk²/ρ)/(2ω)` of waves on deep water. -/
theorem hasDerivAt_deepFrequency (hρ : 0 < ρ) (hg : 0 < g) (hγ : 0 ≤ γ) (hk : 0 < k) :
    HasDerivAt (deepFrequency ρ g γ)
      ((g + 3 * γ * k ^ 2 / ρ) / (2 * deepFrequency ρ g γ k)) k := by
  have h : HasDerivAt (fun k => g * k + γ * k ^ 3 / ρ) (g + 3 * γ * k ^ 2 / ρ) k := by
    refine (((hasDerivAt_id' k).const_mul g).add
      (((hasDerivAt_pow 3 k).const_mul γ).div_const ρ)).congr_deriv ?_
    push_cast
    ring
  have pos : 0 < g * k + γ * k ^ 3 / ρ :=
    add_pos_of_pos_of_nonneg (mul_pos hg hk) (by positivity)
  exact h.sqrt pos.ne'

/-- The ratio of group and phase velocity on deep water. -/
theorem group_div_phase (hρ : 0 < ρ) (hg : 0 < g) (hγ : 0 ≤ γ) (hk : 0 < k) :
    (g + 3 * γ * k ^ 2 / ρ) / (2 * deepFrequency ρ g γ k) / (deepFrequency ρ g γ k / k)
      = (g + 3 * γ * k ^ 2 / ρ) / (2 * (g + γ * k ^ 2 / ρ)) := by
  have pos : 0 < g * k + γ * k ^ 3 / ρ :=
    add_pos_of_pos_of_nonneg (mul_pos hg hk) (by positivity)
  have w : deepFrequency ρ g γ k ^ 2 = k * (g + γ * k ^ 2 / ρ) := by
    rw [deepFrequency, Real.sq_sqrt pos.le]
    ring
  have w0 : deepFrequency ρ g γ k ≠ 0 := (Real.sqrt_pos.2 pos).ne'
  have q : 0 < g + γ * k ^ 2 / ρ := add_pos_of_pos_of_nonneg hg (by positivity)
  have e : (g + 3 * γ * k ^ 2 / ρ) / (2 * deepFrequency ρ g γ k) / (deepFrequency ρ g γ k / k)
      = k * (g + 3 * γ * k ^ 2 / ρ) / (2 * deepFrequency ρ g γ k ^ 2) := by
    have := hk.ne'
    field_simp
  rw [e, w]
  have := hk.ne'
  field_simp

/-- Groups of long waves on deep water travel at half the phase velocity. -/
theorem tendsto_group_div_phase_zero (hg : g ≠ 0) :
    Tendsto (fun k => (g + 3 * γ * k ^ 2 / ρ) / (2 * (g + γ * k ^ 2 / ρ))) (𝓝[>] 0)
      (𝓝 (1 / 2)) := by
  have h : ContinuousAt (fun k => (g + 3 * γ * k ^ 2 / ρ) / (2 * (g + γ * k ^ 2 / ρ))) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simpa using hg
  have e : (g + 3 * γ * (0 : ℝ) ^ 2 / ρ) / (2 * (g + γ * (0 : ℝ) ^ 2 / ρ)) = 1 / 2 := by
    rw [zero_pow two_ne_zero, mul_zero, mul_zero, zero_div, add_zero]
    field_simp
  exact e ▸ h.tendsto.mono_left nhdsWithin_le_nhds

/-- Groups of short waves on deep water, carried by surface tension, travel at three halves of the
phase velocity. -/
theorem tendsto_group_div_phase_atTop (hρ : ρ ≠ 0) (hγ : γ ≠ 0) :
    Tendsto (fun k => (g + 3 * γ * k ^ 2 / ρ) / (2 * (g + γ * k ^ 2 / ρ))) atTop
      (𝓝 (3 / 2)) := by
  have inv : Tendsto (fun k : ℝ => (k ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have h : Tendsto (fun k : ℝ => (g * (k ^ 2)⁻¹ + 3 * γ / ρ) / (2 * (g * (k ^ 2)⁻¹ + γ / ρ)))
      atTop (𝓝 ((g * 0 + 3 * γ / ρ) / (2 * (g * 0 + γ / ρ)))) := by
    refine ((inv.const_mul g).add_const _).div (((inv.const_mul g).add_const _).const_mul 2) ?_
    simpa using div_ne_zero hγ hρ
  have e : (g * 0 + 3 * γ / ρ) / (2 * (g * 0 + γ / ρ)) = 3 / 2 := by
    rw [mul_zero, zero_add, zero_add]
    field_simp
  refine (e ▸ h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have := hk.ne'
  field_simp

/-- **Long waves in shallow water** travel with the speed `√(gd)`: the limit of `ω/k` as `k → 0`
for `ω² = (gk + γk³/ρ) tanh(kd)`. -/
theorem tendsto_shallow_phaseSpeed (hd : 0 < d) :
    Tendsto (fun k => √((g * k + γ * k ^ 3 / ρ) * Real.tanh (k * d)) / k) (𝓝[>] 0)
      (𝓝 √(g * d)) := by
  have slope : Tendsto (fun k => Real.sinh (k * d) / k) (𝓝[>] 0) (𝓝 d) := by
    have h : HasDerivAt (fun k => Real.sinh (k * d)) d 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const d).sinh
    refine (h.tendsto_slope_zero_right).congr' (Eventually.of_forall fun k => ?_)
    simp only [zero_add, zero_mul, Real.sinh_zero, sub_zero, smul_eq_mul, inv_mul_eq_div]
  have cosh : Tendsto (fun k => Real.cosh (k * d)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun k => Real.cosh (k * d) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have poly : Tendsto (fun k => g + γ * k ^ 2 / ρ) (𝓝[>] 0) (𝓝 g) := by
    have h : Continuous fun k => g + γ * k ^ 2 / ρ := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have total : Tendsto (fun k => √((g + γ * k ^ 2 / ρ)
      * (Real.sinh (k * d) / k / Real.cosh (k * d)))) (𝓝[>] 0) (𝓝 √(g * (d / 1))) :=
    (poly.mul (slope.div cosh one_ne_zero)).sqrt
  rw [div_one] at total
  refine total.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
  have e : (g * k + γ * k ^ 3 / ρ) * Real.tanh (k * d)
      = k ^ 2 * ((g + γ * k ^ 2 / ρ) * (Real.sinh (k * d) / k / Real.cosh (k * d))) := by
    have := hk.ne'
    have := (Real.cosh_pos (k * d)).ne'
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [e, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le, mul_div_cancel_left₀ _ hk.ne']

end PhysicsMath.FluidDynamics.Interfaces

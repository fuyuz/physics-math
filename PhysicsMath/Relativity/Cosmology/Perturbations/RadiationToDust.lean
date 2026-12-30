module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Relativity.Cosmology.Perturbations.FluidWaves

/-!
# A long wave from the era of radiation to the era of dust

With dust and radiation together, `ρ = ρ_d + ρ_r`, `ρ_d a³` and `ρ_r a⁴` constant, and
`y = ρ_d/ρ_r`, the conformal time can be chosen so that `a = y = η² + 2η`. For a wave much longer
than the horizon (`k = 0` in the equation of the potential) the solution that is regular at the
beginning is

`Φ = (Φ₀/10) (16 √(1 + y) + 9 y³ + 2 y² - 8 y - 16)/y³`.

It starts at `Φ₀` and tends to `(9/10) Φ₀`, and `ℛ = (3/2) Φ₀` throughout.

## Physical assumptions
- Einstein's equation, through the equations of `FluidWaves.lean`.

## Inputs
As in `FluidWaves.lean`: the sum of dust and radiation as one fluid without a change of the
entropy, `c² = p'/ρ' = 4/(3 (4 + 3y))`. The wave number zero, which is an approximation for long
waves. The units of time and of `κ ρ` are chosen such that `a = y`.

## Main definitions
- `matterRadiationConformalScaleFactor`, `matterRadiationPotential`

## Main results
- `isFluidBackground_matterRadiation`
- `isFluidPotential_matterRadiationPotential`
- `tendsto_matterRadiationPotential`, `tendsto_matterRadiationPotential_atTop`
- `fluidCurvature_matterRadiation`

## Not covered
The solution that diverges at the beginning, waves of finite length (the effect of the pressure),
a velocity of the radiation relative to the dust.

## References
- H. Kodama, M. Sasaki, *Cosmological Perturbation Theory*, Prog. Theor. Phys. Suppl. 78, 1 (1984)
- V. F. Mukhanov, H. A. Feldman, R. H. Brandenberger, *Theory of cosmological perturbations*,
  Phys. Rep. 215, 203 (1992)
-/

@[expose] public section

open scoped ContDiff Topology
open Filter Set

namespace PhysicsMath.Relativity.Cosmology

variable {κ η Φ₀ : ℝ}

/-- The scale factor `a = η² + 2η` of a universe with dust and radiation, `a = 1` where their
densities agree. -/
noncomputable def matterRadiationConformalScaleFactor : ScaleFactor where
  times := Ioi 0
  isOpen_times := isOpen_Ioi
  toFun η := η ^ 2 + 2 * η
  smooth := ((contDiff_id.pow 2).add (contDiff_const.mul contDiff_id)).contDiffOn
  pos _ hη := add_pos (pow_pos hη 2) (mul_pos two_pos hη)

/-- The potential `(Φ₀/10) (16 √(1 + y) + 9y³ + 2y² - 8y - 16)/y³`. -/
noncomputable def matterRadiationPotential (Φ₀ y : ℝ) : ℝ :=
  Φ₀ / 10 * ((16 * √(1 + y) + 9 * y ^ 3 + 2 * y ^ 2 - 8 * y - 16) / y ^ 3)

/-- The potential in terms of `s = √(1 + y)`. -/
private theorem matterRadiationPotential_sq (Φ₀ : ℝ) {s : ℝ} (hs : 1 < s) :
    matterRadiationPotential Φ₀ (s ^ 2 - 1) = Φ₀ / 10 * (9 + 2 * (s + 3) / (s + 1) ^ 3) := by
  have h1 : s - 1 ≠ 0 := (sub_pos.2 hs).ne'
  have h2 : s + 1 ≠ 0 := by linarith
  have e : s ^ 2 - 1 = (s - 1) * (s + 1) := by ring
  rw [matterRadiationPotential, add_sub_cancel, Real.sqrt_sq (zero_le_one.trans hs.le), e]
  field_simp
  ring

private theorem matterRadiationPotential_eq (Φ₀ : ℝ) {y : ℝ} (hy : 0 < y) :
    matterRadiationPotential Φ₀ y
      = Φ₀ / 10 * (9 + 2 * (√(1 + y) + 3) / (√(1 + y) + 1) ^ 3) := by
  have hs : 1 < √(1 + y) := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  have h := matterRadiationPotential_sq Φ₀ hs
  rwa [Real.sq_sqrt (by positivity), add_sub_cancel_left] at h

private theorem hubbleRate_matterRadiation (η : ℝ) :
    hubbleRate matterRadiationConformalScaleFactor η = (2 * η + 2) / (η ^ 2 + 2 * η) := by
  have h : HasDerivAt matterRadiationConformalScaleFactor.toFun (2 * η + 2) η := by
    refine ((hasDerivAt_pow 2 η).add ((hasDerivAt_id η).const_mul 2)).congr_deriv ?_
    push_cast
    ring
  rw [hubbleRate, h.deriv]
  rfl

private theorem deriv_hubbleRate_matterRadiation (hη : 0 < η) :
    deriv (hubbleRate matterRadiationConformalScaleFactor) η
      = 2 / (η ^ 2 + 2 * η) - ((2 * η + 2) / (η ^ 2 + 2 * η)) ^ 2 := by
  have e : hubbleRate matterRadiationConformalScaleFactor
      =ᶠ[𝓝 η] fun s => (2 * s + 2) / (s ^ 2 + 2 * s) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hη) fun s hs => hubbleRate_matterRadiation s
  have h0 : η ^ 2 + 2 * η ≠ 0 := (matterRadiationConformalScaleFactor.pos η hη).ne'
  have h1 : HasDerivAt (fun s : ℝ => 2 * s + 2) 2 η := by
    simpa using ((hasDerivAt_id η).const_mul 2).add_const 2
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 + 2 * s) (2 * η + 2) η := by
    refine ((hasDerivAt_pow 2 η).add ((hasDerivAt_id η).const_mul 2)).congr_deriv ?_
    push_cast
    ring
  rw [e.deriv_eq]
  refine (h1.div h2 h0).deriv.trans ?_
  have := hη.ne'
  have : η + 2 ≠ 0 := by positivity
  field_simp

/-- **Dust and radiation**: `ρ = 12 (1 + y)/(κ y⁴)` and `p = 4/(κ y⁴)` with `y = a`, the sum of
dust `12/(κ y³)` and radiation `12/(κ y⁴)`, with `c² = 4/(3 (4 + 3y))`. -/
theorem isFluidBackground_matterRadiation (hκ : κ ≠ 0) :
    IsFluidBackground matterRadiationConformalScaleFactor κ
      (fun η => 12 * (η + 1) ^ 2 / (κ * (η ^ 2 + 2 * η) ^ 4))
      (fun η => 4 / (κ * (η ^ 2 + 2 * η) ^ 4))
      fun η => 4 / (3 * (4 + 3 * (η ^ 2 + 2 * η))) := by
  have hy : ∀ η : ℝ, 0 < η → κ * (η ^ 2 + 2 * η) ^ 4 ≠ 0 := fun η hη =>
    mul_ne_zero hκ (pow_ne_zero 4 (matterRadiationConformalScaleFactor.pos η hη).ne')
  have hbase : ∀ η : ℝ, HasDerivAt (fun η : ℝ => κ * (η ^ 2 + 2 * η) ^ 4)
      (κ * (4 * (η ^ 2 + 2 * η) ^ 3 * (2 * η + 2))) η := fun η => by
    have h : HasDerivAt (fun s : ℝ => s ^ 2 + 2 * s) (2 * η + 2) η := by
      refine ((hasDerivAt_pow 2 η).add ((hasDerivAt_id η).const_mul 2)).congr_deriv ?_
      push_cast
      ring
    refine ((h.pow 4).const_mul κ).congr_deriv ?_
    push_cast
    ring
  have hd : ∀ η : ℝ, 0 < η →
      HasDerivAt (fun η => 12 * (η + 1) ^ 2 / (κ * (η ^ 2 + 2 * η) ^ 4))
        (-(24 * (η + 1) * (3 * (η ^ 2 + 2 * η) + 4)) / (κ * (η ^ 2 + 2 * η) ^ 5)) η := by
    intro η hη
    have h1 : HasDerivAt (fun s : ℝ => 12 * (s + 1) ^ 2) (24 * (η + 1)) η := by
      refine ((((hasDerivAt_id η).add_const 1).pow 2).const_mul 12).congr_deriv ?_
      simp only [id_eq]
      push_cast
      ring
    refine (h1.div (hbase η) (hy η hη)).congr_deriv ?_
    have := hη.ne'
    have : η + 2 ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨fun η hη => (hd η hη).differentiableAt, fun η (hη : 0 < η) => ?_,
    fun η (hη : 0 < η) => ?_, fun η (hη : 0 < η) => ?_⟩
  · have := hη.ne'
    have : η + 2 ≠ 0 := by positivity
    rw [hubbleRate_matterRadiation η]
    change _ = κ * ((η ^ 2 + 2 * η) ^ 2 * _)
    field_simp
    ring
  · have := hη.ne'
    have : η + 2 ≠ 0 := by positivity
    rw [hubbleRate_matterRadiation η, deriv_hubbleRate_matterRadiation hη]
    change _ = κ / 2 * ((η ^ 2 + 2 * η) ^ 2 * _)
    field_simp
    ring
  · refine ((hasDerivAt_const η 4).div (hbase η) (hy η hη)).congr_deriv ?_
    rw [(hd η hη).deriv]
    have := hη.ne'
    have : η + 2 ≠ 0 := by positivity
    have : 4 + 3 * (η ^ 2 + 2 * η) ≠ 0 := by positivity
    field_simp
    ring

/-- In the conformal time `√(1 + y) = η + 1`. -/
private theorem matterRadiationPotential_time (Φ₀ : ℝ) (hη : 0 < η) :
    matterRadiationPotential Φ₀ (matterRadiationConformalScaleFactor.toFun η)
      = Φ₀ / 10 * (9 + 2 * (η + 4) * ((η + 2) ^ 3)⁻¹) := by
  have e : matterRadiationConformalScaleFactor.toFun η = (η + 1) ^ 2 - 1 := by
    change η ^ 2 + 2 * η = (η + 1) ^ 2 - 1
    ring
  rw [e, matterRadiationPotential_sq Φ₀ (lt_add_of_pos_left 1 hη)]
  ring

private theorem hasDerivAt_matterRadiationPotential (Φ₀ : ℝ) (hη : 0 < η) :
    HasDerivAt (fun s => matterRadiationPotential Φ₀ (matterRadiationConformalScaleFactor.toFun s))
      (-(2 * Φ₀ / 5) * ((η + 5) * ((η + 2) ^ 4)⁻¹)) η := by
  have h2 : η + 2 ≠ 0 := by positivity
  have e : (fun s => matterRadiationPotential Φ₀ (matterRadiationConformalScaleFactor.toFun s))
      =ᶠ[𝓝 η] fun s => Φ₀ / 10 * (9 + 2 * (s + 4) * ((s + 2) ^ 3)⁻¹) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hη) fun s hs => matterRadiationPotential_time Φ₀ hs
  have h1 := (((hasDerivAt_id η).add_const 4).const_mul 2).mul
    ((((hasDerivAt_id η).add_const 2).pow 3).inv (pow_ne_zero 3 h2))
  refine (((h1.const_add 9).const_mul (Φ₀ / 10)).congr_of_eventuallyEq e).congr_deriv ?_
  simp only [id_eq, Pi.pow_apply, Pi.inv_apply]
  push_cast
  field_simp
  ring

private theorem hasDerivAt_deriv_matterRadiationPotential (Φ₀ : ℝ) (hη : 0 < η) :
    HasDerivAt (deriv fun s =>
        matterRadiationPotential Φ₀ (matterRadiationConformalScaleFactor.toFun s))
      (6 * Φ₀ / 5 * ((η + 6) * ((η + 2) ^ 5)⁻¹)) η := by
  have h2 : η + 2 ≠ 0 := by positivity
  have e : (deriv fun s =>
        matterRadiationPotential Φ₀ (matterRadiationConformalScaleFactor.toFun s))
      =ᶠ[𝓝 η] fun s => -(2 * Φ₀ / 5) * ((s + 5) * ((s + 2) ^ 4)⁻¹) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hη) fun s hs =>
      (hasDerivAt_matterRadiationPotential Φ₀ hs).deriv
  have h1 := ((hasDerivAt_id η).add_const 5).mul
    ((((hasDerivAt_id η).add_const 2).pow 4).inv (pow_ne_zero 4 h2))
  refine ((h1.const_mul (-(2 * Φ₀ / 5))).congr_of_eventuallyEq e).congr_deriv ?_
  simp only [id_eq, Pi.pow_apply, Pi.inv_apply]
  push_cast
  field_simp
  ring

/-- **The potential of a long wave** from the era of radiation to the era of dust solves the
equation of the potential with `k = 0`. -/
theorem isFluidPotential_matterRadiationPotential (Φ₀ : ℝ) :
    IsFluidPotential matterRadiationConformalScaleFactor
      (fun η => 4 / (3 * (4 + 3 * (η ^ 2 + 2 * η)))) 0
      fun η => matterRadiationPotential Φ₀ (matterRadiationConformalScaleFactor.toFun η) := by
  intro η (hη : 0 < η)
  have d1 := hasDerivAt_matterRadiationPotential Φ₀ hη
  have d2 := hasDerivAt_deriv_matterRadiationPotential Φ₀ hη
  refine ⟨d1.differentiableAt, d2.differentiableAt, ?_⟩
  dsimp only
  rw [d2.deriv, d1.deriv, hubbleRate_matterRadiation η, deriv_hubbleRate_matterRadiation hη,
    matterRadiationPotential_time Φ₀ hη]
  have := hη.ne'
  have : η + 2 ≠ 0 := by positivity
  have : 4 + 3 * (η ^ 2 + 2 * η) ≠ 0 := by positivity
  field_simp
  ring

/-- **The potential starts at `Φ₀`.** -/
theorem tendsto_matterRadiationPotential (Φ₀ : ℝ) :
    Tendsto (matterRadiationPotential Φ₀) (𝓝[>] 0) (𝓝 Φ₀) := by
  have hc : ContinuousAt (fun y : ℝ => Φ₀ / 10 * (9 + 2 * (√(1 + y) + 3) / (√(1 + y) + 1) ^ 3))
      0 := by
    have h1 : Continuous fun y : ℝ => √(1 + y) := (continuous_const.add continuous_id).sqrt
    refine continuousAt_const.mul (continuousAt_const.add
      ((continuousAt_const.mul (h1.continuousAt.add continuousAt_const)).div
        ((h1.continuousAt.add continuousAt_const).pow 3) ?_))
    exact pow_ne_zero 3 (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos).ne'
  have e : Φ₀ / 10 * (9 + 2 * (√(1 + 0) + 3) / (√(1 + 0) + 1) ^ 3) = Φ₀ := by
    rw [add_zero, Real.sqrt_one]
    ring
  have h := hc.tendsto
  rw [e] at h
  exact (h.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall
    fun y hy => (matterRadiationPotential_eq Φ₀ hy).symm)

/-- **Long after the dust has taken over the potential is `(9/10) Φ₀`.** -/
theorem tendsto_matterRadiationPotential_atTop (Φ₀ : ℝ) :
    Tendsto (matterRadiationPotential Φ₀) atTop (𝓝 (9 / 10 * Φ₀)) := by
  have h1 : Tendsto (fun y : ℝ => 16 * √(1 + y) / y ^ 3) atTop (𝓝 0) := by
    have hb : Tendsto (fun y : ℝ => 32 * (y ^ 2)⁻¹) atTop (𝓝 (32 * 0)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)).const_mul 32
    rw [mul_zero] at hb
    refine squeeze_zero' ?_ ?_ hb
    · filter_upwards [eventually_ge_atTop 0] with y hy
      positivity
    · filter_upwards [eventually_ge_atTop 1] with y hy
      have hy0 : 0 < y := one_pos.trans_le hy
      have hs : √(1 + y) ≤ 2 * y := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hy0 3) (pow_pos hy0 2)]
      nlinarith [mul_le_mul_of_nonneg_right hs (pow_nonneg hy0.le 2)]
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h := (h1.add ((((hi.const_mul 2).sub ((hi.pow 2).const_mul 8)).sub
    ((hi.pow 3).const_mul 16)).const_add 9)).const_mul (Φ₀ / 10)
  have e : Φ₀ / 10 * (0 + (9 + (2 * 0 - 8 * 0 ^ 2 - 16 * 0 ^ 3))) = 9 / 10 * Φ₀ := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  have := hy.ne'
  rw [matterRadiationPotential]
  field_simp
  ring

/-- **The curvature perturbation is `(3/2) Φ₀` throughout**: `(3/2)` times the potential in the
era of radiation, and `(5/3)` times the potential `(9/10) Φ₀` in the era of dust. -/
theorem fluidCurvature_matterRadiation (Φ₀ : ℝ) (hη : 0 < η) :
    fluidCurvature matterRadiationConformalScaleFactor
      (fun η => matterRadiationPotential Φ₀ (matterRadiationConformalScaleFactor.toFun η)) η
      = 3 / 2 * Φ₀ := by
  rw [fluidCurvature, (hasDerivAt_matterRadiationPotential Φ₀ hη).deriv,
    hubbleRate_matterRadiation η, deriv_hubbleRate_matterRadiation hη,
    matterRadiationPotential_time Φ₀ hη]
  have h1 := hη.ne'
  have h2 : η + 2 ≠ 0 := by positivity
  have e : ((2 * η + 2) / (η ^ 2 + 2 * η)) ^ 2
      - (2 / (η ^ 2 + 2 * η) - ((2 * η + 2) / (η ^ 2 + 2 * η)) ^ 2)
      = (6 * (η ^ 2 + 2 * η) + 8) / (η ^ 2 + 2 * η) ^ 2 := by
    field_simp
    ring
  have h3 : 6 * (η ^ 2 + 2 * η) + 8 ≠ 0 := by positivity
  rw [e]
  field_simp
  ring

end PhysicsMath.Relativity.Cosmology

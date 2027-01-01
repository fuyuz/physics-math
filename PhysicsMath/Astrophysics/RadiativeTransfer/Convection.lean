module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Convection: the criterion of Schwarzschild

An atmosphere of an ideal gas at rest, with the temperature `T(z)` and the pressure `P(z)`,
`P' = -ρg` and `ρ = P/(RT)` (`R` is the gas constant per mass). A parcel that is displaced
vertically keeps the pressure of its surroundings and its entropy, `T_p ∝ P^{(γ-1)/γ}`. Its
buoyant acceleration is `g (ρ - ρ_p)/ρ_p`, and near its starting point it is `-N² ζ` with
`N² = (g/T)(dT/dz + g/c_p)`, `c_p = γR/(γ-1)`. The linearized motion `ζ'' = -N² ζ` stays bounded
iff `N² > 0`: the atmosphere is stable iff `dT/dz > -g/c_p`. For dry air `g/c_p` is about
`9.8 K/km`.

In the grey atmosphere of Eddington's approximation with a constant opacity per mass, `τ = κP/g`
and `d log T/d log P = ¼ τ/(τ + 2/3) < ¼`. So it is stable at every depth iff `γ ≥ 4/3`, and for
`γ < 4/3` there is convection exactly below the depth `τ = 8∇/(3(1 - 4∇))`, `∇ = (γ-1)/γ`.

## Physical assumptions
- A hydrostatic ideal gas, a parcel that moves adiabatically in pressure equilibrium with its
  surroundings and no friction are inputs that describe the system. So are Eddington's temperature
  and the constant opacity for the grey atmosphere.

## Main definitions
- `parcelTemperature`, `parcelBuoyancy`, `brunt`, `IsDisplacement`, `eddingtonTemperature`

## Main results
- `hasDerivAt_parcelBuoyancy`: the buoyancy near the starting point is `-N² ζ`
- `forall_isDisplacement_bounded_iff`, `schwarzschild`
- `dryAir_lapseRate_bounds`
- `hasDerivAt_log_eddingtonTemperature`, `forall_stable_iff_four_thirds`,
  `unstable_iff_deep`

## Not covered
The motion far from the starting point, friction, the flux that convection carries, and moist air.

## References
- K. Schwarzschild, *Über das Gleichgewicht der Sonnenatmosphäre*, Nachr. Ges. Wiss. Göttingen,
  Math.-Phys. Kl., 41 (1906)
- *U.S. Standard Atmosphere, 1976*, NOAA-S/T 76-1562 (1976): the molar mass of dry air
- E. Tiesinga et al., *CODATA recommended values of the fundamental physical constants: 2018*,
  Rev. Mod. Phys. 93, 025010 (2021): the gas constant
-/

@[expose] public section

open Real Filter Set
open scoped Topology

namespace PhysicsMath.Astrophysics.RadiativeTransfer

variable {g R γ z₀ T' N2 τ Te κ P : ℝ} {T p : ℝ → ℝ}

/-- The temperature of a parcel that started at `z₀` and moves adiabatically with the pressure of
its surroundings, `T_p(z) = T(z₀) (P(z)/P(z₀))^{(γ-1)/γ}`. -/
noncomputable def parcelTemperature (γ : ℝ) (T p : ℝ → ℝ) (z₀ z : ℝ) : ℝ :=
  T z₀ * (p z / p z₀) ^ ((γ - 1) / γ)

/-- The buoyant acceleration `g (ρ - ρ_p)/ρ_p` of the parcel at the height `z`, with the densities
`ρ = P/(RT)` of the surroundings and `ρ_p = P/(RT_p)` of the parcel. -/
noncomputable def parcelBuoyancy (g R γ : ℝ) (T p : ℝ → ℝ) (z₀ z : ℝ) : ℝ :=
  g * (p z / (R * T z) - p z / (R * parcelTemperature γ T p z₀ z))
    / (p z / (R * parcelTemperature γ T p z₀ z))

/-- The square of the frequency of Brunt and Väisälä, `N² = (g/T)(dT/dz + g/c_p)` with
`c_p = γR/(γ-1)`. -/
noncomputable def brunt (g R γ T₀ T' : ℝ) : ℝ := g / T₀ * (T' + g / (γ * R / (γ - 1)))

/-- **The buoyancy near the starting point is `-N² ζ`**: its derivative at `z₀` is `-N²`, for an
atmosphere in hydrostatic equilibrium, `P' = -ρg`. -/
theorem hasDerivAt_parcelBuoyancy (hR : 0 < R) (hγ : 1 < γ) (hT0 : 0 < T z₀) (hp0 : 0 < p z₀)
    (hT : HasDerivAt T T' z₀) (hp : HasDerivAt p (-(p z₀ / (R * T z₀) * g)) z₀) :
    HasDerivAt (parcelBuoyancy g R γ T p z₀) (-brunt g R γ (T z₀) T') z₀ := by
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.2 hγ).ne'
  have e : parcelBuoyancy g R γ T p z₀
      =ᶠ[𝓝 z₀] fun z => g * (parcelTemperature γ T p z₀ z / T z - 1) := by
    filter_upwards [hp.continuousAt.eventually_const_lt hp0,
      hT.continuousAt.eventually_const_lt hT0] with z hz hTz
    have h1 : 0 < parcelTemperature γ T p z₀ z :=
      mul_pos hT0 (rpow_pos_of_pos (div_pos hz hp0) _)
    unfold parcelBuoyancy
    have := hz.ne'
    have := hTz.ne'
    have := h1.ne'
    have := hR.ne'
    field_simp
  have h0 : p z₀ / p z₀ = 1 := div_self hp0.ne'
  have hpar : HasDerivAt (parcelTemperature γ T p z₀) (-(g * (γ - 1) / (γ * R))) z₀ := by
    refine (((hp.div_const (p z₀)).rpow_const (p := (γ - 1) / γ)
      (Or.inl (by rw [h0]; exact one_ne_zero))).const_mul (T z₀)).congr_deriv ?_
    rw [h0, one_rpow]
    have := hp0.ne'
    have := hT0.ne'
    have := hR.ne'
    field_simp
  have hpar0 : parcelTemperature γ T p z₀ z₀ = T z₀ := by
    rw [parcelTemperature, h0, one_rpow, mul_one]
  refine (((hpar.div hT hT0.ne').sub_const 1).const_mul g).congr_of_eventuallyEq e
    |>.congr_deriv ?_
  rw [hpar0, brunt]
  have := hT0.ne'
  have := hR.ne'
  field_simp
  ring

/-! ### Stability -/

/-- A small vertical displacement `ζ` with the velocity `v`: `ζ'' = -N² ζ`. -/
structure IsDisplacement (N2 : ℝ) (ζ v : ℝ → ℝ) : Prop where
  velocity : ∀ t, HasDerivAt ζ (v t) t
  motion : ∀ t, HasDerivAt v (-N2 * ζ t) t

/-- **Stability**: all small displacements stay bounded iff `N² > 0`. -/
theorem forall_isDisplacement_bounded_iff :
    (∀ ζ v, IsDisplacement N2 ζ v → ∃ C, ∀ t, 0 ≤ t → |ζ t| ≤ C) ↔ 0 < N2 := by
  constructor
  · intro h
    by_contra hN
    rw [not_lt] at hN
    rcases hN.eq_or_lt with h0 | hN
    · obtain ⟨C, hC⟩ := h (fun t => t) (fun _ => 1) ⟨fun t => hasDerivAt_id t, fun t => by
        rw [h0, neg_zero, zero_mul]
        exact hasDerivAt_const t _⟩
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 le_rfl)
      have h1 := hC (C + 1) (by linarith)
      rw [abs_of_nonneg (by linarith)] at h1
      linarith
    · set w := √(-N2) with hw
      have hw0 : 0 < w := sqrt_pos.2 (neg_pos.2 hN)
      have hw2 : w * w = -N2 := mul_self_sqrt (neg_nonneg.2 hN.le)
      have he : ∀ t, HasDerivAt (fun t => exp (w * t)) (w * exp (w * t)) t := fun t => by
        refine ((hasDerivAt_id t).const_mul w).exp.congr_deriv ?_
        rw [id, mul_one, mul_comm]
      obtain ⟨C, hC⟩ := h (fun t => exp (w * t)) (fun t => w * exp (w * t))
        ⟨he, fun t => ((he t).const_mul w).congr_deriv (by rw [← mul_assoc, hw2])⟩
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 le_rfl)
      have h1 := hC (C / w) (div_nonneg hC0 hw0.le)
      rw [mul_div_cancel₀ _ hw0.ne', abs_of_pos (exp_pos _)] at h1
      linarith [add_one_le_exp C]
  · intro hN ζ v h
    set E : ℝ → ℝ := fun t => v t ^ 2 + N2 * ζ t ^ 2 with hE
    have hd : ∀ t, HasDerivAt E 0 t := fun t => by
      refine (((h.motion t).pow 2).add (((h.velocity t).pow 2).const_mul N2)).congr_deriv ?_
      push_cast
      ring
    refine ⟨√(E 0 / N2), fun t _ => abs_le_sqrt ?_⟩
    rw [le_div_iff₀ hN, is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) 0 t]
    simp only [hE]
    linarith [sq_nonneg (v t)]

/-- **The criterion of Schwarzschild**: the atmosphere is stable against small vertical
displacements iff `dT/dz > -g/c_p`. -/
theorem schwarzschild (hg : 0 < g) {T₀ : ℝ} (hT0 : 0 < T₀) :
    (∀ ζ v, IsDisplacement (brunt g R γ T₀ T') ζ v → ∃ C, ∀ t, 0 ≤ t → |ζ t| ≤ C)
      ↔ -(g / (γ * R / (γ - 1))) < T' := by
  rw [forall_isDisplacement_bounded_iff, brunt, mul_pos_iff_of_pos_left (div_pos hg hT0),
    neg_lt_iff_pos_add]

/-- For dry air, `g = 9.80665 m/s²`, molar mass `0.028965 kg/mol` and `γ = 7/5`, the adiabatic
lapse rate `g/c_p` is between `9.7` and `9.9 K/km`. -/
theorem dryAir_lapseRate_bounds :
    9.7e-3 < 9.80665 / ((7 / 5 : ℝ) * (8.314462618 / 0.028965) / (7 / 5 - 1)) ∧
      9.80665 / ((7 / 5 : ℝ) * (8.314462618 / 0.028965) / (7 / 5 - 1)) < 9.9e-3 := by
  constructor <;> norm_num

/-! ### The grey atmosphere -/

/-- With `d log T/d log P = ∇` in a hydrostatic ideal gas, `dT/dz = -∇ g/R`, and the criterion of
Schwarzschild reads `∇ < (γ - 1)/γ`. -/
theorem lapseRate_lt_iff (hg : 0 < g) (hR : 0 < R) (hγ : 1 < γ) {T₀ P₀ nabla : ℝ} (hT0 : 0 < T₀)
    (hP0 : 0 < P₀) (h : T' = nabla * T₀ / P₀ * -(P₀ / (R * T₀) * g)) :
    -(g / (γ * R / (γ - 1))) < T' ↔ nabla < (γ - 1) / γ := by
  have hγ0 : (0 : ℝ) < γ := by linarith
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.2 hγ).ne'
  have e : T' = -(g / R * nabla) := by
    rw [h]
    have := hT0.ne'
    have := hP0.ne'
    have := hR.ne'
    field_simp
  have e2 : g / (γ * R / (γ - 1)) = g / R * ((γ - 1) / γ) := by
    have := hγ0.ne'
    have := hR.ne'
    field_simp
  rw [e, e2, neg_lt_neg_iff, mul_lt_mul_iff_right₀ (div_pos hg hR)]

/-- Eddington's temperature, `T⁴ = ¾ T_e⁴ (τ + 2/3)`. -/
noncomputable def eddingtonTemperature (Te τ : ℝ) : ℝ :=
  (3 / 4 * Te ^ 4 * (τ + 2 / 3)) ^ (((4 : ℕ) : ℝ)⁻¹)

theorem eddingtonTemperature_pow_four (hτ : 0 ≤ τ) :
    eddingtonTemperature Te τ ^ 4 = 3 / 4 * Te ^ 4 * (τ + 2 / 3) :=
  rpow_inv_natCast_pow (by positivity) four_ne_zero

/-- **The gradient of the grey atmosphere**: with `τ = κP/g`,
`d log T/d log P = ¼ τ/(τ + 2/3)`. -/
theorem hasDerivAt_log_eddingtonTemperature (hTe : 0 < Te) (hκ : 0 < κ) (hg : 0 < g)
    (hP : 0 < P) :
    HasDerivAt (fun x => log (eddingtonTemperature Te (κ * exp x / g)))
      (1 / 4 * (κ * P / g / (κ * P / g + 2 / 3))) (log P) := by
  have e : (fun x => log (eddingtonTemperature Te (κ * exp x / g)))
      = fun x => (((4 : ℕ) : ℝ)⁻¹) * log (3 / 4 * Te ^ 4 * (κ * exp x / g + 2 / 3)) := by
    funext x
    rw [eddingtonTemperature, log_rpow]
    positivity
  rw [e]
  have h : 3 / 4 * Te ^ 4 * (κ * exp (log P) / g + 2 / 3) ≠ 0 := by
    rw [exp_log hP]
    positivity
  refine (((((((hasDerivAt_exp (log P)).const_mul κ).div_const g).add_const (2 / 3)).const_mul
    (3 / 4 * Te ^ 4)).log h).const_mul _).congr_deriv ?_
  rw [exp_log hP]
  have := hTe.ne'
  have : κ * P / g + 2 / 3 ≠ 0 := by positivity
  push_cast
  field_simp

/-- **The grey atmosphere is stable at every depth iff `γ ≥ 4/3`.** -/
theorem forall_stable_iff_four_thirds (hγ : 1 < γ) :
    (∀ τ : ℝ, 0 < τ → 1 / 4 * (τ / (τ + 2 / 3)) < (γ - 1) / γ) ↔ 4 / 3 ≤ γ := by
  have hγ0 : (0 : ℝ) < γ := by linarith
  have e : 4 / 3 ≤ γ ↔ 1 / 4 ≤ (γ - 1) / γ := by
    rw [le_div_iff₀ hγ0]
    constructor <;> intro h <;> linarith
  rw [e]
  constructor
  · intro h
    have hlim : Tendsto (fun τ : ℝ => 1 / 4 * (1 - 2 / 3 * (τ + 2 / 3)⁻¹)) atTop
        (𝓝 (1 / 4 * (1 - 2 / 3 * 0))) :=
      (((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (2 / 3 : ℝ)
        tendsto_id)).const_mul (2 / 3)).const_sub 1).const_mul (1 / 4)
    rw [mul_zero, sub_zero, mul_one] at hlim
    refine le_of_tendsto hlim ((eventually_gt_atTop 0).mono fun τ hτ => ?_)
    have e : 1 - 2 / 3 * (τ + 2 / 3)⁻¹ = τ / (τ + 2 / 3) := by
      have : τ + 2 / 3 ≠ 0 := by positivity
      field_simp
      ring
    rw [e]
    exact (h τ hτ).le
  · intro h τ hτ
    have h1 : τ / (τ + 2 / 3) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith

/-- **For `γ < 4/3` there is convection exactly below a certain depth**: the gradient exceeds the
adiabatic one, `∇ = (γ - 1)/γ`, iff `τ > 8∇/(3(1 - 4∇))`. -/
theorem unstable_iff_deep (hγ : 1 < γ) (hγ' : γ < 4 / 3) (hτ : 0 < τ) :
    (γ - 1) / γ < 1 / 4 * (τ / (τ + 2 / 3))
      ↔ 8 * ((γ - 1) / γ) / (3 * (1 - 4 * ((γ - 1) / γ))) < τ := by
  have hγ0 : (0 : ℝ) < γ := by linarith
  set n := (γ - 1) / γ with hn
  have hn4 : 0 < 1 - 4 * n := by
    have : n < 1 / 4 := by
      rw [hn, div_lt_iff₀ hγ0]
      linarith
    linarith
  have h1 : 0 < τ + 2 / 3 := by positivity
  have e : 1 / 4 * (τ / (τ + 2 / 3)) = τ / (4 * (τ + 2 / 3)) := by
    rw [div_mul_div_comm, one_mul]
  rw [div_lt_iff₀ (mul_pos three_pos hn4), e, lt_div_iff₀ (mul_pos four_pos h1)]
  constructor <;> intro h <;> linarith

end PhysicsMath.Astrophysics.RadiativeTransfer

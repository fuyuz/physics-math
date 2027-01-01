module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import PhysicsMath.Astrophysics.AccretionDiscs.ThinDisc

/-!
# A disc that spreads

For a viscosity that grows in proportion to the radius, `ν = ν₁ r/r₁`, the equation of diffusion of
the thin disc has the solution
`σ = (C/3πν₁) (r₁/r) τ^(-3/2) exp(-r/(r₁ τ))`, `τ = 1 + 3 ν₁ t/r₁²`.
Its mass decreases as `τ^(-1/2)` while its angular momentum stays the same: almost all mass falls to
the centre, and an ever smaller part carries the angular momentum outwards.

## Physical assumptions
`SolvesThinDisc` (`ThinDisc.lean`) with Kepler's rotation; the viscosity `ν = ν₁ r/r₁` is an input.

## Main definitions
- `spreadingTime`, `spreadingViscosity`, `spreadingDensity`, `spreadingVelocity`

## Main results
- `solvesThinDisc_spreading`: the solution
- `integral_mass_spreading`: the mass `(2 C r₁²/3ν₁) τ^(-1/2)`
- `hasDerivAt_mass_spreading`, `tendsto_accretionRate_spreading`: mass is lost at the rate
  `C τ^(-3/2)`, which is the rate at which it flows into the centre
- `integral_angularMomentum_spreading`: the angular momentum does not depend on time
- `tendsto_innerAngularMomentum_spreading`: inside every fixed radius it tends to zero

## References
- D. Lynden-Bell, J. E. Pringle, *The evolution of viscous discs and the origin of the nebular
  variables*, Mon. Not. R. Astron. Soc. **168**, 603 (1974)
- L. Hartmann, N. Calvet, E. Gullbring, P. D'Alessio, *Accretion and the evolution of T Tauri
  disks*, Astrophys. J. **495**, 385 (1998)
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace PhysicsMath.Astrophysics.AccretionDiscs

/-- The dimensionless time `τ = 1 + 3 ν₁ t/r₁²`. -/
noncomputable def spreadingTime (ν₁ r₁ t : ℝ) : ℝ := 1 + 3 * ν₁ * t / r₁ ^ 2

/-- The viscosity `ν = ν₁ r/r₁`. -/
noncomputable def spreadingViscosity (ν₁ r₁ : ℝ) : ℝ → ℝ → ℝ := fun _ r => ν₁ * r / r₁

/-- The surface density `(C/3πν₁) (r₁/r) τ^(-3/2) exp(-r/(r₁τ))` of the spreading disc. -/
noncomputable def spreadingDensity (C ν₁ r₁ : ℝ) : ℝ → ℝ → ℝ := fun t r =>
  C / (3 * π * ν₁) * (r₁ / r)
    * (spreadingTime ν₁ r₁ t * √(spreadingTime ν₁ r₁ t))⁻¹
    * exp (-r / (r₁ * spreadingTime ν₁ r₁ t))

/-- The radial velocity that belongs to the spreading density. -/
noncomputable def spreadingVelocity (C ν₁ r₁ : ℝ) : ℝ → ℝ → ℝ := fun t r =>
  -3 * √r * deriv (fun y => √y * spreadingViscosity ν₁ r₁ t y * spreadingDensity C ν₁ r₁ t y) r
    / (r * spreadingDensity C ν₁ r₁ t r)

variable {C ν₁ r₁ μ t r : ℝ}

/-- `√r ν σ = (C/3π) √r τ^(-3/2) exp(-r/(r₁τ))`. -/
private theorem spreading_torque (hν : ν₁ ≠ 0) (hr₁ : r₁ ≠ 0) (hr : r ≠ 0) :
    √r * spreadingViscosity ν₁ r₁ t r * spreadingDensity C ν₁ r₁ t r
      = C / (3 * π) * (spreadingTime ν₁ r₁ t * √(spreadingTime ν₁ r₁ t))⁻¹
        * (√r * exp (-r / (r₁ * spreadingTime ν₁ r₁ t))) := by
  have := pi_ne_zero
  simp only [spreadingViscosity, spreadingDensity]
  field_simp

private theorem hasDerivAt_spreading_torque (hν : ν₁ ≠ 0) (hr₁ : r₁ ≠ 0) (hr : 0 < r)
    (hτ : 0 < spreadingTime ν₁ r₁ t) :
    HasDerivAt (fun x => √x * spreadingViscosity ν₁ r₁ t x * spreadingDensity C ν₁ r₁ t x)
      (C / (3 * π) * (spreadingTime ν₁ r₁ t * √(spreadingTime ν₁ r₁ t))⁻¹
        * (exp (-r / (r₁ * spreadingTime ν₁ r₁ t))
          * (1 / 2 - r / (r₁ * spreadingTime ν₁ r₁ t)) / √r)) r := by
  have he : (fun x => √x * spreadingViscosity ν₁ r₁ t x * spreadingDensity C ν₁ r₁ t x)
      =ᶠ[𝓝 r] fun x => C / (3 * π) * (spreadingTime ν₁ r₁ t * √(spreadingTime ν₁ r₁ t))⁻¹
        * (√x * exp (-x / (r₁ * spreadingTime ν₁ r₁ t))) := by
    filter_upwards [Ioi_mem_nhds hr] with x (hx : 0 < x) using spreading_torque hν hr₁ hx.ne'
  have hd := (hasDerivAt_sqrt hr.ne').mul
    ((hasDerivAt_id' r).neg.div_const (r₁ * spreadingTime ν₁ r₁ t)).exp
  refine ((hd.const_mul _).congr_of_eventuallyEq he).congr_deriv (congrArg _ ?_)
  have hτ0 := hτ.ne'
  have hs : √r ≠ 0 := (sqrt_pos.2 hr).ne'
  have hq := sq_sqrt hr.le
  simp only [Pi.neg_apply]
  generalize √r = q at hq hs ⊢
  subst hq
  field_simp
  ring

private theorem hasDerivAt_spreading_flux (hν : ν₁ ≠ 0) (hr₁ : r₁ ≠ 0) (hr : 0 < r)
    (hτ : 0 < spreadingTime ν₁ r₁ t) :
    HasDerivAt (fun x => √x * deriv (fun y =>
        √y * spreadingViscosity ν₁ r₁ t y * spreadingDensity C ν₁ r₁ t y) x)
      (C / (3 * π) * (spreadingTime ν₁ r₁ t * √(spreadingTime ν₁ r₁ t))⁻¹
        * (exp (-r / (r₁ * spreadingTime ν₁ r₁ t)) / (r₁ * spreadingTime ν₁ r₁ t)
          * (r / (r₁ * spreadingTime ν₁ r₁ t) - 3 / 2))) r := by
  have he : (fun x => √x * deriv (fun y =>
        √y * spreadingViscosity ν₁ r₁ t y * spreadingDensity C ν₁ r₁ t y) x)
      =ᶠ[𝓝 r] fun x => C / (3 * π) * (spreadingTime ν₁ r₁ t * √(spreadingTime ν₁ r₁ t))⁻¹
        * (exp (-x / (r₁ * spreadingTime ν₁ r₁ t))
          * (1 / 2 - x / (r₁ * spreadingTime ν₁ r₁ t))) := by
    filter_upwards [Ioi_mem_nhds hr] with x (hx : 0 < x)
    have hs : √x ≠ 0 := (sqrt_pos.2 hx).ne'
    rw [(hasDerivAt_spreading_torque hν hr₁ hx hτ).deriv]
    field_simp
  have hd := ((hasDerivAt_id' r).neg.div_const (r₁ * spreadingTime ν₁ r₁ t)).exp.mul
    (((hasDerivAt_id' r).div_const (r₁ * spreadingTime ν₁ r₁ t)).const_sub (1 / 2))
  refine ((hd.const_mul _).congr_of_eventuallyEq he).congr_deriv (congrArg _ ?_)
  have hτ0 := hτ.ne'
  simp only [Pi.neg_apply]
  field_simp
  ring

private theorem hasDerivAt_spreadingTime (ν₁ r₁ t : ℝ) :
    HasDerivAt (spreadingTime ν₁ r₁) (3 * ν₁ / r₁ ^ 2) t := by
  have h := (((hasDerivAt_id' t).const_mul (3 * ν₁)).div_const (r₁ ^ 2)).const_add 1
  rwa [mul_one] at h

private theorem hasDerivAt_spreadingDensity (hr₁ : r₁ ≠ 0) (hτ : 0 < spreadingTime ν₁ r₁ t) :
    HasDerivAt (fun s => spreadingDensity C ν₁ r₁ s r)
      (C / (3 * π * ν₁) * (r₁ / r) * (spreadingTime ν₁ r₁ t * √(spreadingTime ν₁ r₁ t))⁻¹
        * exp (-r / (r₁ * spreadingTime ν₁ r₁ t))
        * (r / (r₁ * spreadingTime ν₁ r₁ t) - 3 / 2)
        * (3 * ν₁ / r₁ ^ 2) / spreadingTime ν₁ r₁ t) t := by
  have hs : √(spreadingTime ν₁ r₁ t) ≠ 0 := (sqrt_pos.2 hτ).ne'
  have h1 := hasDerivAt_spreadingTime ν₁ r₁ t
  have h2 := (h1.mul (h1.sqrt hτ.ne')).inv (mul_ne_zero hτ.ne' hs)
  have h3 := ((hasDerivAt_const t (-r)).div (h1.const_mul r₁)
    (mul_ne_zero hr₁ hτ.ne')).exp
  refine ((h2.const_mul (C / (3 * π * ν₁) * (r₁ / r))).mul h3).congr_deriv ?_
  have hτ0 := hτ.ne'
  have hq := sq_sqrt hτ.le
  simp only [Pi.inv_apply, Pi.mul_apply, Pi.div_apply]
  generalize spreadingTime ν₁ r₁ t = τ at hq hτ0 hs ⊢
  generalize √τ = q at hq hs ⊢
  subst hq
  field_simp
  ring

/-- **The spreading disc** solves the equations of the thin disc at all times with `τ > 0`. -/
theorem solvesThinDisc_spreading (hμ : 0 < μ) (hν : ν₁ ≠ 0) (hr₁ : r₁ ≠ 0) :
    SolvesThinDisc (keplerFrequency μ) (spreadingViscosity ν₁ r₁) (spreadingDensity C ν₁ r₁)
      (spreadingVelocity C ν₁ r₁) {t | 0 < spreadingTime ν₁ r₁ t} (Ioi 0) := by
  -- without mass all fields vanish
  rcases eq_or_ne C 0 with rfl | hC
  · have e : spreadingDensity 0 ν₁ r₁ = fun _ _ => 0 := by
      funext t r
      simp [spreadingDensity]
    rw [e]
    refine ⟨isOpen_Ioi, fun _ h => h,
      fun r hr => (hasDerivAt_keplerFrequency hμ.le hr).differentiableAt,
      fun _ _ _ _ => by simp, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp,
      fun _ _ _ _ => by simp, fun _ _ _ _ => by simp⟩
  refine solvesThinDisc_of_diffusion hμ isOpen_Ioi (fun _ h => h) ?_ ?_ ?_ ?_ ?_
  · intro t (ht : 0 < spreadingTime ν₁ r₁ t) r (hr : 0 < r)
    have hs : √(spreadingTime ν₁ r₁ t) ≠ 0 := (sqrt_pos.2 ht).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hC
      (mul_ne_zero (mul_ne_zero three_ne_zero pi_ne_zero) hν)) (div_ne_zero hr₁ hr.ne'))
      (inv_ne_zero (mul_ne_zero ht.ne' hs))) (exp_ne_zero _)
  · exact fun t ht r _ => (hasDerivAt_spreadingDensity hr₁ ht).differentiableAt
  · exact fun t ht r hr => (hasDerivAt_spreading_torque hν hr₁ hr ht).differentiableAt
  · exact fun t ht r hr => (hasDerivAt_spreading_flux hν hr₁ hr ht).differentiableAt
  · intro t (ht : 0 < spreadingTime ν₁ r₁ t) r (hr : 0 < r)
    rw [(hasDerivAt_spreadingDensity hr₁ ht).deriv,
      (hasDerivAt_spreading_flux hν hr₁ hr ht).deriv]
    have := pi_ne_zero
    have := hr.ne'
    have := ht.ne'
    field_simp

/-- **The mass of the spreading disc** is `(2 C r₁²/3ν₁) τ^(-1/2)`. -/
theorem integral_mass_spreading (hr₁ : 0 < r₁) (hτ : 0 < spreadingTime ν₁ r₁ t) :
    ∫ r in Ioi 0, 2 * π * r * spreadingDensity C ν₁ r₁ t r
      = 2 * C * r₁ ^ 2 / (3 * ν₁) * (√(spreadingTime ν₁ r₁ t))⁻¹ := by
  have hs : √(spreadingTime ν₁ r₁ t) ≠ 0 := (sqrt_pos.2 hτ).ne'
  have ha : -(r₁ * spreadingTime ν₁ r₁ t)⁻¹ < 0 := neg_neg_of_pos (inv_pos.2 (mul_pos hr₁ hτ))
  have he : EqOn (fun r => 2 * π * r * spreadingDensity C ν₁ r₁ t r)
      (fun r => 2 * C * r₁ / (3 * ν₁)
        * (spreadingTime ν₁ r₁ t * √(spreadingTime ν₁ r₁ t))⁻¹
        * exp (-(r₁ * spreadingTime ν₁ r₁ t)⁻¹ * r)) (Ioi 0) := by
    intro r (hr : 0 < r)
    have := pi_ne_zero
    have := hr.ne'
    simp only [spreadingDensity]
    rw [show -r / (r₁ * spreadingTime ν₁ r₁ t) = -(r₁ * spreadingTime ν₁ r₁ t)⁻¹ * r by ring]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, integral_exp_mul_Ioi ha,
    mul_zero, exp_zero]
  have := hτ.ne'
  have := hr₁.ne'
  field_simp

/-- The mass decreases at the rate `C τ^(-3/2)`. -/
theorem hasDerivAt_mass_spreading (hν : ν₁ ≠ 0) (hr₁ : 0 < r₁)
    (hτ : 0 < spreadingTime ν₁ r₁ t) :
    HasDerivAt (fun s => ∫ r in Ioi 0, 2 * π * r * spreadingDensity C ν₁ r₁ s r)
      (-(C * (spreadingTime ν₁ r₁ t * √(spreadingTime ν₁ r₁ t))⁻¹)) t := by
  have hs : √(spreadingTime ν₁ r₁ t) ≠ 0 := (sqrt_pos.2 hτ).ne'
  have h1 := hasDerivAt_spreadingTime ν₁ r₁ t
  have he : (fun s => ∫ r in Ioi 0, 2 * π * r * spreadingDensity C ν₁ r₁ s r)
      =ᶠ[𝓝 t] fun s => 2 * C * r₁ ^ 2 / (3 * ν₁) * (√(spreadingTime ν₁ r₁ s))⁻¹ := by
    filter_upwards [h1.continuousAt.eventually (Ioi_mem_nhds hτ)] with s hs'
      using integral_mass_spreading hr₁ hs'
  refine ((((h1.sqrt hτ.ne').inv hs).const_mul _).congr_of_eventuallyEq he).congr_deriv ?_
  have hq := sq_sqrt hτ.le
  have := hr₁.ne'
  generalize spreadingTime ν₁ r₁ t = τ at hq hs ⊢
  generalize √τ = q at hq hs ⊢
  subst hq
  field_simp

/-- The mass that crosses a small circle inwards per time tends to `C τ^(-3/2)`: what the disc
loses flows into the centre. -/
theorem tendsto_accretionRate_spreading (hν : ν₁ ≠ 0) (hr₁ : r₁ ≠ 0)
    (hτ : 0 < spreadingTime ν₁ r₁ t) :
    Tendsto (fun r => -(2 * π * r * spreadingDensity C ν₁ r₁ t r * spreadingVelocity C ν₁ r₁ t r))
      (𝓝[>] 0) (𝓝 (C * (spreadingTime ν₁ r₁ t * √(spreadingTime ν₁ r₁ t))⁻¹)) := by
  rcases eq_or_ne C 0 with rfl | hC
  · simp [spreadingDensity]
  set K := C * (spreadingTime ν₁ r₁ t * √(spreadingTime ν₁ r₁ t))⁻¹ with hK
  have hc : ContinuousAt (fun r => K * (exp (-r / (r₁ * spreadingTime ν₁ r₁ t))
      * (1 - 2 * (r / (r₁ * spreadingTime ν₁ r₁ t))))) 0 := by fun_prop
  have h0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [neg_zero, zero_div, exp_zero, mul_zero, sub_zero, mul_one] at h0
  refine h0.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) => ?_)
  have hs : √r ≠ 0 := (sqrt_pos.2 hr).ne'
  have hst : √(spreadingTime ν₁ r₁ t) ≠ 0 := (sqrt_pos.2 hτ).ne'
  have hσ : spreadingDensity C ν₁ r₁ t r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hC
      (mul_ne_zero (mul_ne_zero three_ne_zero pi_ne_zero) hν)) (div_ne_zero hr₁ hr.ne'))
      (inv_ne_zero (mul_ne_zero hτ.ne' hst))) (exp_ne_zero _)
  have hr0 := hr.ne'
  have hπ := pi_ne_zero
  have hτ0 := hτ.ne'
  simp only [spreadingVelocity]
  rw [(hasDerivAt_spreading_torque hν hr₁ hr hτ).deriv, hK]
  field_simp

/-- **The angular momentum of the spreading disc does not depend on time**, with the angular
momentum `√(μ r)` per mass of a circular orbit. -/
theorem integral_angularMomentum_spreading (μ : ℝ) (hr₁ : 0 < r₁)
    (hτ : 0 < spreadingTime ν₁ r₁ t) :
    ∫ r in Ioi 0, 2 * π * r * spreadingDensity C ν₁ r₁ t r * √(μ * r)
      = C * r₁ ^ 2 * √(π * r₁) * √μ / (3 * ν₁) := by
  have hs : √(spreadingTime ν₁ r₁ t) ≠ 0 := (sqrt_pos.2 hτ).ne'
  have hb : 0 < r₁ * spreadingTime ν₁ r₁ t := mul_pos hr₁ hτ
  have he : EqOn (fun r => 2 * π * r * spreadingDensity C ν₁ r₁ t r * √(μ * r))
      (fun r => 2 * C * r₁ * √μ / (3 * ν₁)
        * (spreadingTime ν₁ r₁ t * √(spreadingTime ν₁ r₁ t))⁻¹
        * (r ^ (3 / 2 - 1 : ℝ) * exp (-((r₁ * spreadingTime ν₁ r₁ t)⁻¹ * r)))) (Ioi 0) := by
    intro r (hr : 0 < r)
    have := pi_ne_zero
    have := hr.ne'
    have h2 : r ^ (3 / 2 - 1 : ℝ) = √r := by
      rw [sqrt_eq_rpow]
      norm_num
    simp only [spreadingDensity, h2, sqrt_mul' μ hr.le]
    rw [show -r / (r₁ * spreadingTime ν₁ r₁ t) = -((r₁ * spreadingTime ν₁ r₁ t)⁻¹ * r) by ring]
    field_simp
  have hG : Gamma (3 / 2) = √π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
    ring
  have hp : (1 / (r₁ * spreadingTime ν₁ r₁ t)⁻¹) ^ (3 / 2 : ℝ)
      = r₁ * √r₁ * (spreadingTime ν₁ r₁ t * √(spreadingTime ν₁ r₁ t)) := by
    rw [one_div, inv_inv, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hb, rpow_one,
      ← sqrt_eq_rpow, sqrt_mul hr₁.le]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (inv_pos.2 hb), hp, hG, sqrt_mul pi_pos.le]
  have := hτ.ne'
  field_simp

/-- **The angular momentum leaves every bounded region**: the part inside the radius `R` tends to
zero, although the total does not change. -/
theorem tendsto_innerAngularMomentum_spreading (μ R : ℝ) (hν : 0 < ν₁) (hr₁ : 0 < r₁) :
    Tendsto (fun t => ∫ r in Ioo 0 R, 2 * π * r * spreadingDensity C ν₁ r₁ t r * √(μ * r))
      atTop (𝓝 0) := by
  have hτ : Tendsto (spreadingTime ν₁ r₁) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      ((tendsto_id.const_mul_atTop (by positivity)).atTop_div_const (pow_pos hr₁ 2))
  set K := |C| * (2 * r₁ * √μ / (3 * ν₁) * √R) with hK
  have hK0 : 0 ≤ K := by positivity
  have hlim : Tendsto (fun t => K * (spreadingTime ν₁ r₁ t * √(spreadingTime ν₁ r₁ t))⁻¹
      * volume.real (Ioo 0 R)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp
      (hτ.atTop_mul_atTop₀ (tendsto_sqrt_atTop.comp hτ))).const_mul K
    rw [mul_zero] at h
    have h' := h.mul_const (volume.real (Ioo 0 R))
    rwa [zero_mul] at h'
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hτ.eventually_gt_atTop 0] with t ht
  have hs : 0 < √(spreadingTime ν₁ r₁ t) := sqrt_pos.2 ht
  refine norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top fun r hr => ?_
  have hr0 : 0 < r := hr.1
  have he : 2 * π * r * spreadingDensity C ν₁ r₁ t r * √(μ * r)
      = C * (2 * r₁ * √μ / (3 * ν₁) * √r
        * (spreadingTime ν₁ r₁ t * √(spreadingTime ν₁ r₁ t))⁻¹
        * exp (-r / (r₁ * spreadingTime ν₁ r₁ t))) := by
    have := pi_ne_zero
    have := hr0.ne'
    simp only [spreadingDensity, sqrt_mul' μ hr0.le]
    field_simp
  have hexp : exp (-r / (r₁ * spreadingTime ν₁ r₁ t)) ≤ 1 :=
    exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hr0.le) (mul_pos hr₁ ht).le)
  rw [he, norm_mul, Real.norm_eq_abs C, norm_of_nonneg (by positivity), hK, mul_assoc |C|]
  refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (by positivity) hexp).trans ?_)
    (abs_nonneg C)
  gcongr
  exact hr.2.le

end PhysicsMath.Astrophysics.AccretionDiscs

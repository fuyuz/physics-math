module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PhysicsMath.Mathematics.CothCotExpansion
public import PhysicsMath.ParticlePhysics.StrongFields.HeisenbergEuler
public import PhysicsMath.ParticlePhysics.StrongFields.VacuumBirefringence

/-!
# The weights 4 and 7 in the Lagrangian of fourth order

For a constant magnetic field `a` and a constant electric field `b` along the same line the
integrand of Heisenberg, Euler and Schwinger contains the factor `(eas) coth(eas) · (ebs) cot(ebs)`.
Its terms of fourth order in the fields are `-(es)⁴ ((a² - b²)² + 7a²b²)/45`, so that
`-(1/8π²) ∫₀^∞ ds s⁻³ e^(-m²s)` of them is

`κ (4S² + 7P²)`, `κ = 2α²/45m⁴`, `S = (b² - a²)/2`, `P = ab`.

For `b = 0` this is the limit of `L₁/a⁴` of the Lagrangian of `StrongFields/HeisenbergEuler.lean`.

The integral over the full integrand does not exist for `b ≠ 0`, because of the poles of the
cotangent: pairs are created. Only the terms of fourth order are integrated here.

## Physical assumptions
The integrand is an input. Its part for `b = 0` follows from the Landau levels
(`StrongFields/HeisenbergEuler.lean`). Heaviside–Lorentz units with `ħ = c = 1`, `e² = 4πα`.

## Main definitions
- `quarticIntegrand`

## Main results
- `isLittleO_eulerIntegrand`: **the terms of fourth order of the integrand**
- `integral_quarticIntegrand`: **`κ (4S² + 7P²)`**
- `quarticIntegral_eq_weakFieldLagrangian`, `tendsto_heisenbergEuler_div_pow_four_eq_coefficient`:
  agreement with the other files

## Not covered
The derivation of the integrand from quantum electrodynamics.

## References
- H. Euler, B. Kockel, *Über die Streuung von Licht an Licht nach der Diracschen Theorie*,
  Naturwissenschaften **23**, 246 (1935)
- W. Heisenberg, H. Euler, *Folgerungen aus der Diracschen Theorie des Positrons*, Z. Phys.
  **98**, 714 (1936)
- J. Schwinger, *On gauge invariance and vacuum polarization*, Phys. Rev. **82**, 664 (1951)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.LightByLight

open Real MeasureTheory Set Filter Asymptotics PhysicsMath.Mathematics
  PhysicsMath.ParticlePhysics.StrongFields
open scoped Topology

/-- The terms of fourth order in the fields of the integrand `s⁻³ e^(-m²s) (eas) coth(eas) ·
(ebs) cot(ebs)`. -/
noncomputable def quarticIntegrand (e m a b s : ℝ) : ℝ :=
  (s ^ 3)⁻¹ * exp (-(m ^ 2 * s))
    * -((e * s) ^ 4 * ((a ^ 2 - b ^ 2) ^ 2 + 7 * a ^ 2 * b ^ 2) / 45)

/-- **The integrand of Heisenberg, Euler and Schwinger** up to the fourth order in the fields: for
fields scaled by `ε`,
`(εeas) coth · (εebs) cot = 1 + ε²(es)²(a² - b²)/3 - ε⁴(es)⁴((a² - b²)² + 7a²b²)/45 + o(ε⁴)`. -/
theorem isLittleO_eulerIntegrand (e a b s : ℝ) :
    (fun ε => evenCoth (e * (ε * a) * s) * evenCot (e * (ε * b) * s)
        - (1 + ε ^ 2 * ((e * s) ^ 2 * (a ^ 2 - b ^ 2)) / 3
          - ε ^ 4 * ((e * s) ^ 4 * ((a ^ 2 - b ^ 2) ^ 2 + 7 * a ^ 2 * b ^ 2)) / 45))
      =o[𝓝 0] fun ε => ε ^ 4 := by
  refine (isLittleO_evenCoth_mul_evenCot (e * a * s) (e * b * s)).congr_left fun ε => ?_
  rw [show ε * (e * a * s) = e * (ε * a) * s by ring,
    show ε * (e * b * s) = e * (ε * b) * s by ring]
  ring

private theorem integral_mul_exp {m : ℝ} (hm : m ≠ 0) :
    IntegrableOn (fun s : ℝ => s * exp (-(m ^ 2 * s))) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), s * exp (-(m ^ 2 * s)) = (m ^ 4)⁻¹ := by
  have hm2 : 0 < m ^ 2 := pow_two_pos_of_ne_zero hm
  constructor
  · have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := m ^ 2)
      (by norm_num) one_pos hm2
    simpa only [rpow_one, neg_mul] using h
  · have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hm2
    have h2 : Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Gamma_add_one one_ne_zero, Gamma_one, mul_one]
    rw [h2, mul_one] at h
    norm_num at h
    rw [h, ← pow_mul]

/-- **The weights 4 and 7**: for `e² = 4πα`, `-(1/8π²)` times the integral of the terms of fourth
order is `κ (4S² + 7P²)` with `S = (b² - a²)/2` and `P = ab`. -/
theorem integral_quarticIntegrand {e α m : ℝ} (hm : m ≠ 0) (he : e ^ 2 = 4 * π * α) (a b : ℝ) :
    IntegrableOn (quarticIntegrand e m a b) (Ioi 0) ∧
      -(8 * π ^ 2)⁻¹ * ∫ s in Ioi (0 : ℝ), quarticIntegrand e m a b s
        = weakFieldCoefficient α m
          * (4 * ((b ^ 2 - a ^ 2) / 2) ^ 2 + 7 * (a * b) ^ 2) := by
  set Q := (a ^ 2 - b ^ 2) ^ 2 + 7 * a ^ 2 * b ^ 2 with hQ
  obtain ⟨hi, hv⟩ := integral_mul_exp hm
  have heq : EqOn (fun s => -(e ^ 4 * Q / 45) * (s * exp (-(m ^ 2 * s))))
      (quarticIntegrand e m a b) (Ioi 0) := fun s (hs : 0 < s) => by
    have := hs.ne'
    simp only [quarticIntegrand, ← hQ]
    field_simp
  refine ⟨IntegrableOn.congr_fun (hi.const_mul _) heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, hv,
    weakFieldCoefficient, show e ^ 4 = (e ^ 2) ^ 2 by ring, he, hQ]
  have := pi_ne_zero
  field_simp
  ring

/-- The terms of fourth order are the interaction term of `weakFieldLagrangian`. -/
theorem quarticIntegral_eq_weakFieldLagrangian {e α m : ℝ} (hm : m ≠ 0)
    (he : e ^ 2 = 4 * π * α) (a b : ℝ) :
    -(8 * π ^ 2)⁻¹ * ∫ s in Ioi (0 : ℝ), quarticIntegrand e m a b s
      = weakFieldLagrangian (weakFieldCoefficient α m) ((b ^ 2 - a ^ 2) / 2) (a * b)
        - (b ^ 2 - a ^ 2) / 2 := by
  rw [(integral_quarticIntegrand hm he a b).2, weakFieldLagrangian]
  ring

/-- **Without electric field** the Lagrangian of Heisenberg and Euler has the same term of fourth
order: `L₁(ea)/a⁴ → κ`. -/
theorem tendsto_heisenbergEuler_div_pow_four_eq_coefficient {e α m : ℝ} (hm : m ≠ 0) (he0 : 0 < e)
    (he : e ^ 2 = 4 * π * α) :
    Tendsto (fun a => heisenbergEuler m (e * a) / a ^ 4) (𝓝[>] 0)
      (𝓝 (weakFieldCoefficient α m)) := by
  have hmul : Tendsto (fun a => e * a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero e)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact mul_pos he0 ha
  have h := ((tendsto_heisenbergEuler_div_pow_four hm).comp hmul).const_mul (e ^ 4)
  have hval : e ^ 4 * (1 / (360 * π ^ 2 * m ^ 4)) = weakFieldCoefficient α m := by
    rw [weakFieldCoefficient, show e ^ 4 = (e ^ 2) ^ 2 by ring, he]
    have := pi_ne_zero
    field_simp
    ring
  rw [hval] at h
  refine h.congr fun a => ?_
  have := he0.ne'
  simp only [Function.comp_apply, mul_pow]
  field_simp

end PhysicsMath.ParticlePhysics.LightByLight

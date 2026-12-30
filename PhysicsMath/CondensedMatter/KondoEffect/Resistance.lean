module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The minimum of the resistance

At low temperatures the resistance of a metal with magnetic impurities of concentration `c` is
`R(T) = a T⁵ + c R₀ (1 + 2 g log (D/T))`: the scattering by phonons, and the square of Kondo's
amplitude (`KondoEffect/Logarithm.lean`) to first order in `g`. For `g > 0` it has exactly one
minimum, at `T_min = (2 g c R₀ / (5 a))^{1/5}`, which grows as `c^{1/5}`; for `g ≤ 0` there is
none.

## Physical assumptions
The formula for the resistance is an input: the `T⁵` law of the phonons at low temperature, and a
resistance of the impurities proportional to their number and to the square of the amplitude. No
transport theory is derived here.

## Main definitions
- `resistance a c R₀ g D`, `minTemperature a c R₀ g`

## Main results
- `resistance_minTemperature_lt`: the minimum
- `not_isLocalMin_resistance`: no minimum for `g ≤ 0`
- `minTemperature_eq_rpow_mul`: `T_min ∝ c^{1/5}`

## References
- J. Kondo, *Resistance Minimum in Dilute Magnetic Alloys*, Prog. Theor. Phys. 32, 37 (1964)
-/

@[expose] public section

open Real Set

namespace PhysicsMath.CondensedMatter.KondoEffect

variable {a c R₀ g D T : ℝ}

/-- The resistance of the phonons, `a T⁵`, and of the impurities. -/
noncomputable def resistance (a c R₀ g D T : ℝ) : ℝ :=
  a * T ^ 5 + c * R₀ * (1 + 2 * g * log (D / T))

/-- The temperature `(2 g c R₀ / (5 a))^{1/5}`. -/
noncomputable def minTemperature (a c R₀ g : ℝ) : ℝ := (2 * g * c * R₀ / (5 * a)) ^ (5⁻¹ : ℝ)

private theorem minTemperature_pos (ha : 0 < a) (hc : 0 < c) (hR : 0 < R₀) (hg : 0 < g) :
    0 < minTemperature a c R₀ g :=
  rpow_pos_of_pos (by positivity) _

/-- At `T_min` the two temperature-dependent terms have equal slopes. -/
theorem five_mul_minTemperature_pow (ha : 0 < a) (hc : 0 ≤ c) (hR : 0 ≤ R₀) (hg : 0 ≤ g) :
    5 * a * minTemperature a c R₀ g ^ 5 = 2 * g * c * R₀ := by
  have h : minTemperature a c R₀ g ^ 5 = 2 * g * c * R₀ / (5 * a) := by
    rw [minTemperature, show (5⁻¹ : ℝ) = ((5 : ℕ) : ℝ)⁻¹ by rw [Nat.cast_ofNat],
      rpow_inv_natCast_pow (by positivity) (by norm_num)]
  rw [h, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) ha.ne')]

/-- **The resistance has its minimum at `T_min`**, and only there, if the coupling is
antiferromagnetic. -/
theorem resistance_minTemperature_lt (ha : 0 < a) (hc : 0 < c) (hR : 0 < R₀) (hg : 0 < g)
    (hD : 0 < D) (hT : 0 < T) (hne : T ≠ minTemperature a c R₀ g) :
    resistance a c R₀ g D (minTemperature a c R₀ g) < resistance a c R₀ g D T := by
  set m := minTemperature a c R₀ g with hm
  have hm0 : 0 < m := minTemperature_pos ha hc hR hg
  have h5 := five_mul_minTemperature_pow ha hc.le hR.le hg.le
  rw [← hm] at h5
  set u := (T / m) ^ 5 with hu
  have hu0 : 0 < u := pow_pos (div_pos hT hm0) 5
  have hu1 : u ≠ 1 := fun h => hne (by
    have h' : T / m = 1 := (pow_eq_one_iff_of_nonneg (div_pos hT hm0).le (by norm_num)).1 h
    rwa [div_eq_one_iff_eq hm0.ne'] at h')
  have hlog : log u = 5 * (log (D / m) - log (D / T)) := by
    rw [hu, log_pow, log_div hT.ne' hm0.ne', log_div hD.ne' hm0.ne', log_div hD.ne' hT.ne',
      Nat.cast_ofNat]
    ring
  have hTu : T ^ 5 = u * m ^ 5 := by
    rw [hu, div_pow, div_mul_cancel₀ _ (pow_ne_zero 5 hm0.ne')]
  have key : resistance a c R₀ g D T - resistance a c R₀ g D m
      = 2 * g * c * R₀ / 5 * (u - 1 - log u) := by
    rw [resistance, resistance, hTu, hlog]
    linear_combination ((u - 1) / 5) * h5
  have h1 : 0 < u - 1 - log u := by
    have := log_lt_sub_one_of_pos hu0 hu1
    linarith
  have h2 : 0 < 2 * g * c * R₀ / 5 * (u - 1 - log u) := mul_pos (by positivity) h1
  linarith

/-- **Without antiferromagnetic coupling there is no minimum**: for `g ≤ 0` the resistance has no
local minimum at a positive temperature. -/
theorem not_isLocalMin_resistance (ha : 0 < a) (hc : 0 ≤ c) (hR : 0 ≤ R₀) (hg : g ≤ 0)
    (hD : D ≠ 0) (hT : 0 < T) : ¬IsLocalMin (resistance a c R₀ g D) T := by
  intro h
  have hd : HasDerivAt (resistance a c R₀ g D)
      (a * (5 * T ^ 4) + c * R₀ * (2 * g * (-T⁻¹))) T := by
    have hlog : HasDerivAt (fun T => log (D / T)) (-T⁻¹) T := by
      have h1 := ((hasDerivAt_const T D).div (hasDerivAt_id T) hT.ne').log
        (div_ne_zero hD hT.ne')
      refine h1.congr_deriv ?_
      simp only [id, Pi.div_apply]
      field_simp
      ring
    have h5 := (hasDerivAt_pow 5 T).const_mul a
    rw [Nat.cast_ofNat] at h5
    exact h5.add (((hlog.const_mul (2 * g)).const_add 1).const_mul (c * R₀))
  have h0 := h.hasDerivAt_eq_zero hd
  have h1 : 0 < a * (5 * T ^ 4) := by positivity
  have h2 : 0 ≤ c * R₀ * (2 * g * (-T⁻¹)) :=
    mul_nonneg (mul_nonneg hc hR) (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two hg) (neg_nonpos.2 (inv_nonneg.2 hT.le)))
  linarith

/-- **The temperature of the minimum grows as the fifth root of the concentration.** -/
theorem minTemperature_eq_rpow_mul (ha : 0 ≤ a) (hc : 0 ≤ c) (hR : 0 ≤ R₀) (hg : 0 ≤ g) :
    minTemperature a c R₀ g = c ^ (5⁻¹ : ℝ) * minTemperature a 1 R₀ g := by
  have h : 2 * g * c * R₀ / (5 * a) = c * (2 * g * 1 * R₀ / (5 * a)) := by ring
  rw [minTemperature, minTemperature, h, mul_rpow hc (by positivity)]

end PhysicsMath.CondensedMatter.KondoEffect

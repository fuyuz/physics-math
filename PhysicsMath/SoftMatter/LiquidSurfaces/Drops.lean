module

public import PhysicsMath.StatisticalMechanics.Nucleation.WallNucleation

/-!
# Drops: the pressure of Laplace and the angle of Young

A ball of liquid of the radius `R` with the excess pressure `Δp` has the energy
`σ 4πR² - Δp (4/3)πR³`, stationary exactly for `Δp = 2σ/R`. A drop on a flat wall with a given
volume: among all spherical caps, the one with the contact angle of Young,
`σ cos θ = σ_{wall,gas} - σ_{wall,liquid}`, has the least surface energy.

## Physical assumptions
The energy is the surface tension times the area of each interface, minus the pressure times the
volume (a macroscopic description, **an input**). Gravity is neglected, and only spheres and
spherical caps are compared: that the minimizer has this form is not proved.

## Main results
- `hasDerivAt_ballEnergy_eq_zero_iff`: **Laplace's pressure** `2σ/R`
- `capDropWork_young_le`, `capDropWork_young_lt`: **Young's angle** gives the least energy

## References
- T. Young, *An essay on the cohesion of fluids*, Phil. Trans. R. Soc. Lond. **95**, 65 (1805)
-/

@[expose] public section

open Real Set PhysicsMath.StatisticalMechanics.Nucleation

namespace PhysicsMath.SoftMatter.LiquidSurfaces

/-- The energy of a ball of liquid, `σ 4πR² - Δp (4/3)πR³`. -/
noncomputable def ballEnergy (σ Δp R : ℝ) : ℝ :=
  σ * (4 * π * R ^ 2) - Δp * (4 / 3 * π * R ^ 3)

/-- **The pressure of Laplace**: the energy of a ball is stationary in its radius exactly if the
excess pressure inside is `2σ/R`. -/
theorem hasDerivAt_ballEnergy_eq_zero_iff (σ Δp : ℝ) {R : ℝ} (hR : R ≠ 0) :
    HasDerivAt (ballEnergy σ Δp) 0 R ↔ Δp = 2 * σ / R := by
  have h : HasDerivAt (ballEnergy σ Δp) (4 * π * R * (2 * σ - Δp * R)) R := by
    refine ((((hasDerivAt_id' R).fun_pow 2).const_mul (4 * π)).const_mul σ |>.fun_sub
      ((((hasDerivAt_id' R).fun_pow 3).const_mul (4 / 3 * π)).const_mul Δp)).congr_deriv ?_
    push_cast
    ring
  rw [eq_div_iff hR]
  constructor
  · intro h0
    have h1 := (mul_eq_zero.1 (h.unique h0)).resolve_left
      (mul_ne_zero (mul_ne_zero four_ne_zero pi_ne_zero) hR)
    linarith
  · intro h0
    refine h.congr_deriv ?_
    rw [h0, sub_self, mul_zero]

variable {σ σold σnew c k r r' : ℝ}

/-- The energy of a cap without pressure, for the wall tensions that satisfy Young's equation
with `c = cos θ`. -/
private theorem capDropWork_young (hyoung : σold - σnew = σ * c) (hk : k ∈ Icc (-1 : ℝ) 1) :
    capDropWork σ σold σnew 0 k r = σ * π * r ^ 2 * (1 - k) * (2 - c - c * k) := by
  have h : σnew - σold = -(σ * c) := by rw [← hyoung, neg_sub]
  rw [capDropWork, capFreeArea_eq hk, capWallArea_eq hk, h]
  ring

/-- The inequality of the arithmetic and geometric means for `x, x, z`. -/
private theorem am_gm (c k : ℝ) :
    (2 - c - c * k) ^ 3 * 27 - (1 - c) ^ 2 * (2 + c) * (2 + k) ^ 2 * (1 - k) * 27
      = ((1 - c) * (2 + k) - (2 + c) * (1 - k)) ^ 2
        * (8 * ((1 - c) * (2 + k)) + (2 + c) * (1 - k)) := by
  ring

/-- **Young's angle gives the least energy**, strictly: a cap with another contact angle and the
same volume has a larger surface energy. Here `c = cos θ` is Young's value and `k` the cosine of
the contact angle of the other cap. -/
theorem capDropWork_young_lt (hσ : 0 < σ) (hyoung : σold - σnew = σ * c)
    (hc : c ∈ Ioo (-1 : ℝ) 1) (hk : k ∈ Ico (-1 : ℝ) 1) (hkc : k ≠ c) (hr : 0 < r)
    (hr' : 0 < r') (hvol : capVolume r k = capVolume r' c) :
    capDropWork σ σold σnew 0 c r' < capDropWork σ σold σnew 0 k r := by
  have hc' : c ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hc
  have hk' : k ∈ Icc (-1 : ℝ) 1 := Ico_subset_Icc_self hk
  rw [capVolume_eq hr.le hk', capVolume_eq hr'.le hc'] at hvol
  rw [capDropWork_young hyoung hc', capDropWork_young hyoung hk']
  have h1c : 0 < 1 - c := sub_pos.2 hc.2
  have h1k : 0 < 1 - k := sub_pos.2 hk.2
  have h2c : 0 < 2 + c := by linarith [hc.1]
  have h2k : 0 < 2 + k := by linarith [hk.1]
  have hvol' : r ^ 3 * (2 + k) * (1 - k) ^ 2 = r' ^ 3 * (2 + c) * (1 - c) ^ 2 :=
    mul_left_cancel₀ (div_ne_zero pi_ne_zero three_ne_zero) (by linear_combination hvol)
  have hA : 0 < 2 - c - c * k := by
    have : 2 - c - c * k = (1 - c) + (1 - c * k) := by ring
    rw [this]
    have : c * k < 1 := by
      have h1 : |c * k| < 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg c) (abs_le.2 hk')).trans_lt (abs_lt.2 hc)
      exact (le_abs_self _).trans_lt h1
    linarith
  -- the inequality of the means
  have hmean : (1 - c) ^ 2 * (2 + c) * (2 + k) ^ 2 * (1 - k) < (2 - c - c * k) ^ 3 := by
    have hne : (1 - c) * (2 + k) - (2 + c) * (1 - k) ≠ 0 := fun h =>
      hkc (by linarith [show (1 - c) * (2 + k) - (2 + c) * (1 - k) = 3 * (k - c) by ring])
    have h := am_gm c k
    have : 0 < ((1 - c) * (2 + k) - (2 + c) * (1 - k)) ^ 2
        * (8 * ((1 - c) * (2 + k)) + (2 + c) * (1 - k)) :=
      mul_pos (sq_pos_of_ne_zero hne)
        (add_pos (mul_pos (by norm_num) (mul_pos h1c h2k)) (mul_pos h2c h1k))
    linarith
  -- compare the cubes of the energies
  refine lt_of_pow_lt_pow_left₀ 3
    (mul_nonneg (mul_nonneg (by positivity) h1k.le) hA.le) ?_
  set V := r' ^ 3 * (2 + c) * (1 - c) ^ 2 with hV
  have hV0 : 0 < V := mul_pos (mul_pos (pow_pos hr' 3) h2c) (pow_pos h1c 2)
  have e1 : (σ * π * r' ^ 2 * (1 - c) * (2 - c - c * c)) ^ 3
      = (σ * π) ^ 3 * V ^ 2 * ((1 - c) ^ 2 * (2 + c)) := by
    rw [hV]
    ring
  have e2 : (σ * π * r ^ 2 * (1 - k) * (2 - c - c * k)) ^ 3 * ((2 + k) ^ 2 * (1 - k))
      = (σ * π) ^ 3 * V ^ 2 * (2 - c - c * k) ^ 3 := by
    rw [← hvol']
    ring
  have hpos : 0 < (2 + k) ^ 2 * (1 - k) := mul_pos (pow_pos h2k 2) h1k
  refine lt_of_mul_lt_mul_right ?_ hpos.le
  rw [e1, e2, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos (pow_pos (mul_pos hσ pi_pos) 3) (pow_pos hV0 2))
  linear_combination hmean

/-- **Young's angle gives the least energy** among the caps of a given volume. -/
theorem capDropWork_young_le (hσ : 0 < σ) (hyoung : σold - σnew = σ * c)
    (hc : c ∈ Ioo (-1 : ℝ) 1) (hk : k ∈ Ico (-1 : ℝ) 1) (hr : 0 < r) (hr' : 0 < r')
    (hvol : capVolume r k = capVolume r' c) :
    capDropWork σ σold σnew 0 c r' ≤ capDropWork σ σold σnew 0 k r := by
  rcases eq_or_ne k c with rfl | hkc
  · have hk' : k ∈ Icc (-1 : ℝ) 1 := Ico_subset_Icc_self hk
    rw [capVolume_eq hr.le hk', capVolume_eq hr'.le hk'] at hvol
    have h1 : 0 < π / 3 * ((2 + k) * (1 - k) ^ 2) :=
      mul_pos (div_pos pi_pos three_pos)
        (mul_pos (by linarith [hk.1]) (pow_pos (sub_pos.2 hk.2) 2))
    have h2 : r ^ 3 = r' ^ 3 := mul_left_cancel₀ h1.ne' (by linear_combination hvol)
    rw [(pow_left_inj₀ hr.le hr'.le three_ne_zero).1 h2]
  · exact (capDropWork_young_lt hσ hyoung hc hk hkc hr hr' hvol).le

end PhysicsMath.SoftMatter.LiquidSurfaces

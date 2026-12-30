module

public import PhysicsMath.Mathematics.PathSpeed
public import PhysicsMath.Mathematics.Radius

/-!
# The second order expansion of `1/|a + w|`

For `|w| ≤ |a|/4`,
`1/|a + w| = 1/r - a·w/r³ + (3 (a·w)² - r² |w|²)/(2r⁵) + O(|w|³/r⁴)` with `r = |a|`.

## Main results
- `abs_inv_sqrt_one_add_sub_le`
- `abs_inv_radius_add_sub_le`
-/

@[expose] public section

open Matrix

namespace PhysicsMath.Mathematics

/-- `(1 + x)^(-1/2) = 1 - x/2 + 3x²/8 + O(x³)`. -/
theorem abs_inv_sqrt_one_add_sub_le {x : ℝ} (hx : |x| ≤ 9 / 16) :
    |(√(1 + x))⁻¹ - (1 - x / 2 + 3 * x ^ 2 / 8)| ≤ 3 * |x| ^ 3 := by
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  set s := √(1 + x) with hs
  have hs2 : s ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hlo : 13 / 20 ≤ s := (sq_le_sq₀ (by norm_num) hs0).1 (by rw [hs2]; norm_num; linarith)
  have hhi : s ≤ 5 / 4 := (sq_le_sq₀ hs0 (by norm_num)).1 (by rw [hs2]; norm_num; linarith)
  have hsp : 0 < s := lt_of_lt_of_le (by norm_num) hlo
  have hx' : x = (s - 1) * (s + 1) := by linear_combination -hs2
  have e : s⁻¹ - (1 - x / 2 + 3 * x ^ 2 / 8)
      = -((s - 1) ^ 3 * (3 * s ^ 2 + 9 * s + 8) / (8 * s)) := by
    rw [hx']
    have := hsp.ne'
    field_simp
    ring
  have h1 : |s - 1| ≤ |x| := by
    rw [hx', abs_mul, abs_of_pos (by linarith : (0 : ℝ) < s + 1)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  have h2 : (3 * s ^ 2 + 9 * s + 8) / (8 * s) ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hlo) (sub_nonneg.2 hhi)]
  rw [e, abs_neg, mul_div_assoc, abs_mul, abs_pow,
    abs_of_nonneg (by positivity : 0 ≤ (3 * s ^ 2 + 9 * s + 8) / (8 * s))]
  exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 3) h2 (by positivity)
    (by positivity)).trans_eq (mul_comm _ _)

variable {d : ℕ}

/-- **The expansion of the inverse distance** to second order. -/
theorem abs_inv_radius_add_sub_le {a w : Fin d → ℝ} (ha : a ≠ 0)
    (hw : radius w ≤ radius a / 4) :
    |(radius (a + w))⁻¹ - ((radius a)⁻¹ - a ⬝ᵥ w / radius a ^ 3
        + (3 * (a ⬝ᵥ w) ^ 2 - radius a ^ 2 * radius w ^ 2) / (2 * radius a ^ 5))|
      ≤ 40 * radius w ^ 3 / radius a ^ 4 := by
  set r := radius a with hr
  set v := radius w with hv
  have hr0 : 0 < r := radius_pos ha
  have hv0 : 0 ≤ v := radius_nonneg w
  set q : ℝ := v / r with hq
  set c : ℝ := a ⬝ᵥ w / (r * r) with hc
  have hq0 : 0 ≤ q := div_nonneg hv0 hr0.le
  have hq4 : q ≤ 1 / 4 := by
    rw [hq, div_le_iff₀ hr0]
    linarith
  have hcq : |c| ≤ q := by
    rw [hc, hq, abs_div, abs_of_pos (mul_pos hr0 hr0), div_le_div_iff₀ (mul_pos hr0 hr0) hr0]
    have := abs_dotProduct_le_radius_mul a w
    rw [← hr, ← hv] at this
    exact (mul_le_mul_of_nonneg_right this hr0.le).trans_eq (by ring)
  set x : ℝ := 2 * c + q ^ 2 with hx
  have hq2 : q ^ 2 ≤ q / 4 := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left hq4 hq0).trans_eq (by ring)
  have hxq : |x| ≤ 9 / 4 * q := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg q)]
    linarith
  have hx9 : |x| ≤ 9 / 16 := hxq.trans (by linarith)
  -- the distance in terms of `x`
  have hsq : radiusSq (a + w) = r ^ 2 * (1 + x) := by
    have h1 : radiusSq (a + w) = r ^ 2 + 2 * (a ⬝ᵥ w) + v ^ 2 := by
      rw [hr, hv, radius_sq, radius_sq]
      simp only [radiusSq, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hx, hc, hq]
    have := hr0.ne'
    field_simp
    ring
  have hrad : radius (a + w) = r * √(1 + x) := by
    rw [radius, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr0.le]
  have key : (radius (a + w))⁻¹ - (r⁻¹ - a ⬝ᵥ w / r ^ 3
        + (3 * (a ⬝ᵥ w) ^ 2 - r ^ 2 * v ^ 2) / (2 * r ^ 5))
      = r⁻¹ * (((√(1 + x))⁻¹ - (1 - x / 2 + 3 * x ^ 2 / 8))
        + (3 * c * q ^ 2 / 2 + 3 * q ^ 4 / 8)) := by
    have h1 : a ⬝ᵥ w = c * (r * r) := by
      rw [hc, div_mul_cancel₀ _ (mul_pos hr0 hr0).ne']
    have h2 : v = q * r := by rw [hq, div_mul_cancel₀ _ hr0.ne']
    rw [hrad, mul_inv, h1, h2, hx]
    have := hr0.ne'
    field_simp
    ring
  have hb1 : |(√(1 + x))⁻¹ - (1 - x / 2 + 3 * x ^ 2 / 8)| ≤ 35 * q ^ 3 := by
    refine (abs_inv_sqrt_one_add_sub_le hx9).trans ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hxq 3) (by norm_num)).trans
      ?_
    have := pow_nonneg hq0 3
    rw [mul_pow]
    nlinarith
  have hb2 : |3 * c * q ^ 2 / 2 + 3 * q ^ 4 / 8| ≤ 2 * q ^ 3 := by
    have h3 := pow_nonneg hq0 3
    have h4 : q ^ 4 ≤ q ^ 3 := pow_le_pow_of_le_one hq0 (hq4.trans (by norm_num)) (by norm_num)
    have h5 : |c * q ^ 2| ≤ q ^ 3 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg q)]
      exact (mul_le_mul_of_nonneg_right hcq (sq_nonneg q)).trans_eq (by ring)
    obtain ⟨h6, h7⟩ := abs_le.1 h5
    have h8 := pow_nonneg hq0 4
    rw [abs_le]
    constructor <;> nlinarith
  rw [key, abs_mul, abs_of_pos (inv_pos.2 hr0)]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hb1 hb2))
    (inv_nonneg.2 hr0.le)).trans ?_
  have h9 : r⁻¹ * (35 * q ^ 3 + 2 * q ^ 3) = 37 * v ^ 3 / r ^ 4 := by
    rw [hq]
    have := hr0.ne'
    field_simp
    ring
  rw [h9]
  exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hv0 3]) (pow_nonneg hr0.le 4)

end PhysicsMath.Mathematics

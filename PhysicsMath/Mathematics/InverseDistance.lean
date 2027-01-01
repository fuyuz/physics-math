module

public import PhysicsMath.Mathematics.LegendreGenerating
public import PhysicsMath.Mathematics.PathSpeed
public import PhysicsMath.Mathematics.Radius

/-!
# The expansion of the inverse distance

For `|y| < |x|` one has `1/|x - y| = ∑ (|y|^l/|x|^{l+1}) P_l(cos θ)` with the angle `θ` between the
two vectors. For `|w| ≤ |a|/2` the sum and the difference of the inverse distances from `a` to `±w`
are given by the first terms, with explicit errors. Pure mathematics; no physical assumption is
used.

## Main definitions
- `cosAngle x y`

## Main results
- `hasSum_inv_radius_sub`: **the expansion in Legendre polynomials**
- `abs_inv_radius_even_sub_le`, `abs_inv_radius_odd_sub_le`: its even and odd parts
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.Mathematics

variable {d : ℕ} {x y a w : Fin d → ℝ}

/-- The cosine of the angle between two vectors; `0` if one of them vanishes. -/
noncomputable def cosAngle (x y : Fin d → ℝ) : ℝ :=
  x ⬝ᵥ y / (radius x * radius y)

theorem abs_cosAngle_le_one (x y : Fin d → ℝ) : |cosAngle x y| ≤ 1 := by
  rw [cosAngle, abs_div, abs_of_nonneg (mul_nonneg (radius_nonneg x) (radius_nonneg y))]
  refine div_le_one_of_le₀ ?_ (mul_nonneg (radius_nonneg x) (radius_nonneg y))
  exact abs_dotProduct_le_radius_mul x y

theorem radius_mul_cosAngle (hx : x ≠ 0) (y : Fin d → ℝ) :
    radius y * cosAngle x y = x ⬝ᵥ y / radius x := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [cosAngle]
  · have h1 := (radius_pos hx).ne'
    have h2 := (radius_pos hy).ne'
    rw [cosAngle]
    field_simp

/-- **The expansion of the Coulomb kernel**: for `|y| < |x|`,
`1/|x - y| = ∑ (|y|^l/|x|^{l+1}) P_l(cos θ)`. -/
theorem hasSum_inv_radius_sub (h : radius y < radius x) :
    HasSum (fun l => radius y ^ l / radius x ^ (l + 1) * (legendrePoly l).eval (cosAngle x y))
      (radius (x - y))⁻¹ := by
  have hr : 0 < radius x := (radius_nonneg y).trans_lt h
  have hx : x ≠ 0 := fun h0 => by
    rw [h0, radius_zero] at hr
    exact lt_irrefl _ hr
  set t := radius y / radius x with ht
  have ht1 : |t| < 1 := by
    rw [abs_of_nonneg (div_nonneg (radius_nonneg y) hr.le), div_lt_one hr]
    exact h
  have hg := (hasSum_legendrePoly_mul_pow (abs_cosAngle_le_one x y) ht1).mul_left (radius x)⁻¹
  have e : radius (x - y) = radius x * √(1 - 2 * cosAngle x y * t + t ^ 2) := by
    have h1 : radiusSq (x - y)
        = radius x ^ 2 * (1 - 2 * cosAngle x y * t + t ^ 2) := by
      have h2 : radiusSq (x - y) = radius x ^ 2 - 2 * (x ⬝ᵥ y) + radius y ^ 2 := by
        rw [radius_sq, radius_sq]
        simp only [radiusSq, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h3 : x ⬝ᵥ y = cosAngle x y * radius y * radius x := by
        rw [mul_comm (cosAngle x y), radius_mul_cosAngle hx, div_mul_cancel₀ _ hr.ne']
      rw [h2, h3, ht]
      field_simp
    rw [radius, h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]
  rw [e, mul_inv]
  refine hg.congr_fun fun l => ?_
  rw [ht, div_pow, pow_succ]
  field_simp

private noncomputable def term (a w : Fin d → ℝ) (l : ℕ) : ℝ :=
  radius w ^ l / radius a ^ (l + 1) * (legendrePoly l).eval (cosAngle a w)

private theorem hasSum_term (h : radius w < radius a) :
    HasSum (term a w) (radius (a - w))⁻¹ :=
  hasSum_inv_radius_sub h

private theorem cosAngle_neg (a w : Fin d → ℝ) : cosAngle a (-w) = -cosAngle a w := by
  rw [cosAngle, cosAngle, dotProduct_neg, radius_neg, neg_div]

private theorem abs_term_le (a w : Fin d → ℝ) (l : ℕ) :
    |term a w l| ≤ radius w ^ l / radius a ^ (l + 1) := by
  have h : 0 ≤ radius w ^ l / radius a ^ (l + 1) :=
    div_nonneg (pow_nonneg (radius_nonneg w) _) (pow_nonneg (radius_nonneg a) _)
  rw [term, abs_mul, abs_of_nonneg h]
  exact mul_le_of_le_one_right h
    (abs_eval_legendrePoly_le_one (abs_cosAngle_le_one a w) l)

/-- The tail of a series whose terms are bounded by twice those of the multipole series. -/
private theorem abs_tail_le {f : ℕ → ℝ} {S : ℝ} (hf : HasSum f S) (ha : a ≠ 0)
    (hw : radius w ≤ radius a / 2) (hb : ∀ l, |f l| ≤ 2 * (radius w ^ l / radius a ^ (l + 1)))
    (N : ℕ) :
    |S - ∑ l ∈ range N, f l| ≤ 4 * radius w ^ N / radius a ^ (N + 1) := by
  set r := radius a with hr
  set v := radius w with hv
  have hr0 : 0 < r := radius_pos ha
  have hv0 : 0 ≤ v := radius_nonneg w
  have ht : v / r ≤ 1 / 2 := by
    rw [div_le_iff₀ hr0]
    linarith
  have ht0 : 0 ≤ v / r := div_nonneg hv0 hr0.le
  have hg : HasSum (fun l => 2 * v ^ N / r ^ (N + 1) * (v / r) ^ l)
      (2 * v ^ N / r ^ (N + 1) * (1 - v / r)⁻¹) :=
    (hasSum_geometric_of_lt_one ht0 (by linarith)).mul_left _
  have h := tsum_of_norm_bounded (f := fun l => f (l + N)) hg fun l => by
    rw [Real.norm_eq_abs]
    refine (hb _).trans_eq ?_
    rw [div_pow, pow_add, show l + N + 1 = N + 1 + l by omega, pow_add r]
    field_simp
  rw [((hasSum_nat_add_iff' N).2 hf).tsum_eq, Real.norm_eq_abs] at h
  refine h.trans ?_
  have h2 : (1 - v / r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  ring

/-- **The even part of the inverse distance** to third order: the odd terms cancel, and the error is
of fourth order. -/
theorem abs_inv_radius_even_sub_le (ha : a ≠ 0) (hw : radius w ≤ radius a / 2) :
    |(radius (a - w))⁻¹ + (radius (a + w))⁻¹ - (2 / radius a
        + (3 * (a ⬝ᵥ w) ^ 2 - radius a ^ 2 * radius w ^ 2) / radius a ^ 5)|
      ≤ 4 * radius w ^ 4 / radius a ^ 5 := by
  have hr0 : 0 < radius a := radius_pos ha
  have hlt : radius w < radius a := by linarith
  have h := (hasSum_term hlt).add (hasSum_term (a := a) (w := -w) (by rwa [radius_neg]))
  rw [sub_neg_eq_add] at h
  have hb : ∀ l, |term a w l + term a (-w) l|
      ≤ 2 * (radius w ^ l / radius a ^ (l + 1)) := fun l => by
    refine (abs_add_le _ _).trans ?_
    have h' := abs_term_le a (-w) l
    rw [radius_neg] at h'
    linarith [abs_term_le a w l]
  have e : ∑ l ∈ range 4, (term a w l + term a (-w) l) = 2 / radius a
      + (3 * (a ⬝ᵥ w) ^ 2 - radius a ^ 2 * radius w ^ 2) / radius a ^ 5 := by
    have hc : a ⬝ᵥ w = radius a * (radius w * cosAngle a w) := by
      rw [radius_mul_cosAngle ha, mul_div_cancel₀ _ hr0.ne']
    have := hr0.ne'
    simp only [sum_range_succ, sum_range_zero, term, cosAngle_neg, radius_neg, legendrePoly_zero,
      Polynomial.eval_one, eval_legendrePoly_one, eval_legendrePoly_two, eval_legendrePoly_three,
      hc]
    field_simp
    ring
  rw [← e]
  exact abs_tail_le h ha hw hb 4

/-- **The odd part of the inverse distance** to second order; the error is of third order. -/
theorem abs_inv_radius_odd_sub_le (ha : a ≠ 0) (hw : radius w ≤ radius a / 2) :
    |(radius (a - w))⁻¹ - (radius (a + w))⁻¹ - 2 * (a ⬝ᵥ w) / radius a ^ 3|
      ≤ 4 * radius w ^ 3 / radius a ^ 4 := by
  have hr0 : 0 < radius a := radius_pos ha
  have hlt : radius w < radius a := by linarith
  have h := (hasSum_term hlt).sub (hasSum_term (a := a) (w := -w) (by rwa [radius_neg]))
  rw [sub_neg_eq_add] at h
  have hb : ∀ l, |term a w l - term a (-w) l|
      ≤ 2 * (radius w ^ l / radius a ^ (l + 1)) := fun l => by
    refine (abs_sub _ _).trans ?_
    have h' := abs_term_le a (-w) l
    rw [radius_neg] at h'
    linarith [abs_term_le a w l]
  have e : ∑ l ∈ range 3, (term a w l - term a (-w) l) = 2 * (a ⬝ᵥ w) / radius a ^ 3 := by
    have hc : a ⬝ᵥ w = radius a * (radius w * cosAngle a w) := by
      rw [radius_mul_cosAngle ha, mul_div_cancel₀ _ hr0.ne']
    have := hr0.ne'
    simp only [sum_range_succ, sum_range_zero, term, cosAngle_neg, radius_neg, legendrePoly_zero,
      Polynomial.eval_one, eval_legendrePoly_one, eval_legendrePoly_two, hc]
    field_simp
    ring
  rw [← e]
  exact abs_tail_le h ha hw hb 3

end PhysicsMath.Mathematics

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.Mathematics.EllipseChord
public import PhysicsMath.Mathematics.OptimalWeights

/-!
# The mean width of a set that carries isotropic weights

Finitely many points `v k` of the plane carry isotropic weights: the mean is zero, and the variance
is `1/2` in every direction. Let `H(θ)` be at least as large as the component of every point in the
direction `e^{iθ}`. Then

  **`∫₀^{2π} H(θ) dθ ≥ 3√3`**.

If `H` is the support function of the points, the integral is the perimeter of their convex hull.
There is equality for the corners of an equilateral triangle in the unit circle with equal weights,
so among all convex sets that carry an isotropic distribution of mass this triangle has the smallest
perimeter; the circle has `2π`. An application is the length of closed curves
(`IsotropicLength.lean`). The statement was not found in the literature in a search in January 2027.
Pure mathematics; no physical assumption is used.

The proof has three steps. Weights with the largest determinant of the covariance lie on an ellipse
with the semi-axes `a, b`, `ab ≥ 1`, and are isotropic after the affine map of the ellipse to the
unit circle (`OptimalWeights.lean`). Isotropic weights on the unit circle leave no gap of more than
`120°`. The inequality of `EllipseChord.lean` for the gaps is added up once around the ellipse.

## Main results
- `IsIsotropicWeight.rotate`
- `IsIsotropicWeight.exists_angle_mem_Ico`: **the gaps are at most `120°`**
- `three_sqrt_three_mul_sqrt_covarianceDet_le`: the bound for an arbitrary distribution
- `IsIsotropicWeight.three_sqrt_three_le_integral`: **the bound for isotropic weights**

## References
- F. John, *Extremum problems with inequalities as subsidiary conditions*, in Studies and Essays
  Presented to R. Courant (Interscience, 1948)
-/

@[expose] public section

open Complex Finset

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι]

/-- If the points `a cos x + i b sin x` of an ellipse, `a ≥ b > 0`, for the parameters `x` in a
closed set `A` have no gap of more than `120°`, and `H` is at least the component of these points in
every direction, then the integral of `H` over all directions is at least `3√3 √(ab)`. -/
theorem three_sqrt_three_mul_le_integral {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) {A : Set ℝ}
    (hA : IsClosed A) (hgap : ∀ t, ∃ x ∈ Set.Ico (t - 2 * Real.pi / 3) t, x ∈ A)
    (hper : ∀ x ∈ A, x + 2 * Real.pi ∈ A) {H : ℝ → ℝ} (hH : Continuous H)
    (hHper : Function.Periodic H (2 * Real.pi))
    (hle : ∀ x ∈ A, ∀ θ, a * Real.cos x * Real.cos θ + b * Real.sin x * Real.sin θ ≤ H θ) :
    3 * √3 * √(a * b) ≤ ∫ θ in 0..2 * Real.pi, H θ := by
  have h2π := Real.two_pi_pos
  have hi : ∀ u w, IntervalIntegrable H MeasureTheory.volume u w := fun u w =>
    hH.intervalIntegrable u w
  set G : ℝ → ℝ := fun x => (∫ θ in 0..x, H θ) - trianglePerimeterRatio * √(a * b) * x
    - ((a + b) / 2 - √(a * b)) * Real.sin (2 * x) with hG
  have hGc : Continuous G := by
    have := intervalIntegral.continuous_primitive hi 0
    fun_prop
  -- `G` does not decrease from one point of `A` to another one that is at most `120°` away
  have hstep : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → y - x ≤ 2 * Real.pi / 3 → G x ≤ G y :=
    fun x hx y hy h1 h2 => by
      have h3 := ellipse_gap_le hb hab hH h1 h2 (hle x hx) (hle y hy)
      rw [← intervalIntegral.integral_interval_sub_left (hi 0 y) (hi 0 x)] at h3
      simp only [hG]
      linarith
  obtain ⟨x, -, hx⟩ := hgap 0
  have hGx : G x ≤ G (x + 2 * Real.pi) := by
    have hc : IsCompact (Set.Icc x (x + 2 * Real.pi) ∩ (A ∩ {y | G y ≤ G (x + 2 * Real.pi)})) :=
      isCompact_Icc.inter_right (hA.inter (isClosed_le hGc continuous_const))
    obtain ⟨y, ⟨hy1, hyA, hy2⟩, hmin⟩ := hc.exists_isLeast
      ⟨x + 2 * Real.pi, ⟨by linarith, le_rfl⟩, hper x hx, le_refl (G _)⟩
    obtain ⟨z, hz, hzA⟩ := hgap y
    rcases le_or_gt x z with h1 | h1
    · have h2 := hmin ⟨⟨h1, hz.2.le.trans hy1.2⟩, hzA,
        (hstep z hzA y hyA hz.2.le (by linarith [hz.1])).trans hy2⟩
      exact absurd h2 hz.2.not_ge
    · exact (hstep x hx y hyA hy1.1 (by linarith [hz.1])).trans hy2
  have h1 : ∫ θ in x..(x + 2 * Real.pi), H θ = ∫ θ in 0..2 * Real.pi, H θ := by
    rw [hHper.intervalIntegral_add_eq x 0, zero_add]
  rw [← h1, ← intervalIntegral.integral_interval_sub_left (hi 0 _) (hi 0 _),
    ← trianglePerimeterRatio_mul_two_pi]
  simp only [hG, mul_add _ x] at hGx
  have h2 : Real.sin (2 * x + 2 * (2 * Real.pi)) = Real.sin (2 * x) := by
    have := Real.sin_add_nat_mul_two_pi (2 * x) 2
    rwa [Nat.cast_ofNat] at this
  rw [h2] at hGx
  linarith

namespace IsIsotropicWeight

variable {v p : ι → ℂ} {μ ν : ι → ℝ}

/-- A rotation does not change the isotropy. -/
theorem rotate (h : IsIsotropicWeight v μ) {ω : ℂ} (hω : ‖ω‖ = 1) :
    IsIsotropicWeight (fun k => ω * v k) μ where
  nonneg := h.nonneg
  sum_eq_one := h.sum_eq_one
  sum_mul := by
    rw [sum_congr rfl fun k _ => mul_left_comm _ _ _, ← mul_sum, h.sum_mul, mul_zero]
  sum_mul_sq := by
    rw [sum_congr rfl fun k _ => by rw [mul_pow, mul_left_comm], ← mul_sum, h.sum_mul_sq, mul_zero]
  sum_mul_normSq := by
    simp only [normSq_mul, normSq_eq_norm_sq ω, hω, one_pow, one_mul, h.sum_mul_normSq]

/-- Isotropic weights on the unit circle have a point with the argument in `[-π/3, π/3)`. -/
private theorem exists_arg_mem (h : IsIsotropicWeight p ν) (hp : ∀ k, ν k ≠ 0 → ‖p k‖ = 1) :
    ∃ k, ν k ≠ 0 ∧ -(Real.pi / 3) ≤ arg (p k) ∧ arg (p k) < Real.pi / 3 := by
  by_contra! harg
  have hπ := Real.pi_pos
  obtain ⟨h0, h1, ⟨hre, him⟩, ⟨hre2, -⟩, -⟩ := isIsotropicWeight_iff.1 h
  have hcos : ∀ k, ν k ≠ 0 → (p k).re ≤ 1 / 2 ∧ ((p k).im < 0 → (p k).re < 1 / 2) := fun k hk => by
    have hc := norm_mul_cos_arg (p k)
    rw [hp k hk, one_mul] at hc
    rw [← hc, ← Real.cos_pi_div_three]
    rcases le_or_gt (Real.pi / 3) (arg (p k)) with h2 | h2
    · refine ⟨Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (arg_le_pi _) h2, fun h3 => ?_⟩
      exact absurd (arg_neg_iff.2 h3) (by linarith)
    · have h3 : Real.cos (arg (p k)) < Real.cos (Real.pi / 3) := by
        rw [← Real.cos_neg (arg _)]
        refine Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [neg_pi_lt_arg (p k)])
          (lt_neg.2 (not_le.1 fun h4 => (not_lt.2 (harg k hk h4)) h2))
      exact ⟨h3.le, fun _ => h3⟩
  have hunit : ∀ k, ν k ≠ 0 → (p k).re ^ 2 + (p k).im ^ 2 = 1 := fun k hk => by
    have h2 := normSq_eq_norm_sq (p k)
    rw [hp k hk, normSq_apply] at h2
    linarith
  -- the mean of a function that is not positive outside the arc vanishes
  have hz : ∀ k, ν k * ((1 / 2 - (p k).re) * (1 + (p k).re)) = 0 := by
    have h2 : ∀ k, 0 ≤ ν k * ((1 / 2 - (p k).re) * (1 + (p k).re)) := fun k => by
      by_cases hk : ν k = 0
      · rw [hk, zero_mul]
      · have h3 := hunit k hk
        exact mul_nonneg (h0 k) (mul_nonneg (sub_nonneg.2 (hcos k hk).1)
          (by nlinarith [sq_nonneg (p k).im]))
    have h3 : ∑ k, ν k * ((1 / 2 - (p k).re) * (1 + (p k).re)) = 0 := by
      have h4 : ∀ k, ν k * ((1 / 2 - (p k).re) * (1 + (p k).re))
          = 1 / 2 * ν k - 1 / 2 * (ν k * (p k).re) - ν k * (p k).re ^ 2 := fun k => by ring
      rw [sum_congr rfl fun k _ => h4 k, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
        h1, hre, hre2]
      norm_num
    exact fun k => (sum_eq_zero_iff_of_nonneg fun k _ => h2 k).1 h3 k (mem_univ k)
  have him0 : ∀ k, 0 ≤ ν k * (p k).im := fun k => by
    by_cases hk : ν k = 0
    · rw [hk, zero_mul]
    · refine mul_nonneg (h0 k) (not_lt.1 fun h2 => ?_)
      have h3 := (hcos k hk).2 h2
      have h4 := ((mul_eq_zero.1 ((mul_eq_zero.1 (hz k)).resolve_left hk)).resolve_left
        (by linarith))
      have h5 := hunit k hk
      have h6 : (p k).re = -1 := by linarith
      rw [h6] at h5
      nlinarith
  have hall : ∀ k, ν k * (p k).re = -ν k := fun k => by
    by_cases hk : ν k = 0
    · rw [hk, zero_mul, neg_zero]
    · have h2 := (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun k _ => him0 k).1 him k
        (mem_univ k))).resolve_left hk
      have h3 := hunit k hk
      rcases mul_eq_zero.1 ((mul_eq_zero.1 (hz k)).resolve_left hk) with h4 | h4
      · rw [h2, ← sub_eq_zero.1 h4] at h3
        norm_num at h3
      · rw [show (p k).re = -1 by linarith, mul_neg_one]
  rw [sum_congr rfl fun k _ => hall k, sum_neg_distrib, h1] at hre
  norm_num at hre

/-- **Isotropic weights on the unit circle leave no gap of more than `120°`**: every half-open arc
of this length contains a point that carries a weight. -/
theorem exists_angle_mem_Ico (h : IsIsotropicWeight p ν) (hp : ∀ k, ν k ≠ 0 → normSq (p k) = 1)
    (t : ℝ) : ∃ φ ∈ Set.Ico (t - 2 * Real.pi / 3) t,
      ∃ k, ν k ≠ 0 ∧ p k = ⟨Real.cos φ, Real.sin φ⟩ := by
  have hπ := Real.pi_pos
  -- the coordinates relative to the middle of the arc
  set m := t - Real.pi / 3 with hm
  set ω := exp ((-m : ℝ) * I) with hω
  have hω1 : ‖ω‖ = 1 := norm_exp_ofReal_mul_I _
  have hq : ∀ k, ν k ≠ 0 → ‖ω * p k‖ = 1 := fun k hk => by
    have h2 := hp k hk
    rw [normSq_eq_norm_sq] at h2
    rw [norm_mul, hω1, one_mul]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  obtain ⟨k, hk, h2, h3⟩ := (h.rotate hω1).exists_arg_mem hq
  refine ⟨m + arg (ω * p k), ⟨by linarith, by linarith⟩, k, hk, ?_⟩
  have h5 : p k = exp ((m + arg (ω * p k) : ℝ) * I) := by
    have h6 := norm_mul_exp_arg_mul_I (ω * p k)
    rw [hq k hk, ofReal_one, one_mul] at h6
    rw [ofReal_add, add_mul, exp_add, h6, hω, ← mul_assoc, ← exp_add, ofReal_neg, neg_mul,
      add_neg_cancel, exp_zero, one_mul]
  refine h5.trans ?_
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, mk_eq_add_mul_I]

end IsIsotropicWeight

/-- **The mean width of a set that carries a given distribution**: if `H(θ)` is at least the
component of every point in the direction `e^{iθ}`, and the points carry weights with the sum `1`
and the covariance matrix `C`, then `∫₀^{2π} H ≥ 3√3 (4 det C)^{1/4}`. -/
theorem three_sqrt_three_mul_sqrt_covarianceDet_le {v : ι → ℂ} {μ : ι → ℝ} (h0 : ∀ k, 0 ≤ μ k)
    (h1 : ∑ k, μ k = 1) (hD : 0 < covarianceDet v μ) {H : ℝ → ℝ} (hH : Continuous H)
    (hper : Function.Periodic H (2 * Real.pi))
    (hle : ∀ k θ, (v k).re * Real.cos θ + (v k).im * Real.sin θ ≤ H θ) :
    3 * √3 * √√(covarianceDet v μ) ≤ ∫ θ in 0..2 * Real.pi, H θ := by
  obtain ⟨ω, z, a, b, p, ν, hω, hb, hab, hDab, hν, hp, hv⟩ :=
    exists_ellipse_of_covarianceDet_pos h0 h1 hD
  -- the bound in the coordinates of the ellipse
  set K : ℝ → ℝ := fun θ => H (θ - arg ω)
    - (z.re * Real.cos (θ - arg ω) + z.im * Real.sin (θ - arg ω)) with hK
  have hKper : Function.Periodic K (2 * Real.pi) := fun θ => by
    simp only [hK, add_sub_right_comm, hper (θ - arg ω), Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hKint : ∫ θ in 0..2 * Real.pi, K θ = ∫ θ in 0..2 * Real.pi, H θ := by
    set L : ℝ → ℝ := fun θ => H θ - (z.re * Real.cos θ + z.im * Real.sin θ) with hL
    have hLper : Function.Periodic L (2 * Real.pi) := fun θ => by
      simp only [hL, hper θ, Real.cos_add_two_pi, Real.sin_add_two_pi]
    calc ∫ θ in 0..2 * Real.pi, K θ = ∫ θ in (0 - arg ω)..(2 * Real.pi - arg ω), L θ :=
          intervalIntegral.integral_comp_sub_right L (arg ω)
      _ = ∫ θ in 0..2 * Real.pi, L θ := by
          have := hLper.intervalIntegral_add_eq (0 - arg ω) 0
          rwa [zero_add, show 0 - arg ω + 2 * Real.pi = 2 * Real.pi - arg ω by ring] at this
      _ = _ := by
          simp only [hL]
          rw [intervalIntegral.integral_sub (hH.intervalIntegrable _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_add
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, integral_cos, integral_sin]
          simp
  have hKle : ∀ k θ, a * (p k).re * Real.cos θ + b * (p k).im * Real.sin θ ≤ K θ := fun k θ => by
    have h2 := congrArg re (hv k)
    have h3 := congrArg im (hv k)
    have h4 := norm_mul_cos_arg ω
    have h5 := norm_mul_sin_arg ω
    rw [hω, one_mul] at h4 h5
    simp only [mul_re, mul_im, sub_re, sub_im, ← h4, ← h5] at h2 h3
    rw [← h2, ← h3]
    have h6 := hle k (θ - arg ω)
    simp only [hK]
    rw [Real.cos_sub, Real.sin_sub] at h6 ⊢
    linarith
  have h2 := three_sqrt_three_mul_le_integral hb hab
    (A := ⋃ k, {x | ν k ≠ 0 ∧ p k = ⟨Real.cos x, Real.sin x⟩}) ?_ ?_ ?_ (H := K)
    (by fun_prop) hKper ?_
  · rw [hKint] at h2
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (Real.sqrt_le_iff.2 ⟨(mul_pos (hb.trans_le hab) hb).le, hDab⟩)) (by positivity)).trans h2
  · refine isClosed_iUnion_of_finite fun k => ?_
    simp only [Complex.ext_iff]
    exact (isClosed_const.inter ((isClosed_eq continuous_const Real.continuous_cos).inter
      (isClosed_eq continuous_const Real.continuous_sin)))
  · intro t
    obtain ⟨φ, hφ, k, hk, hpk⟩ := hν.exists_angle_mem_Ico hp t
    exact ⟨φ, hφ, Set.mem_iUnion.2 ⟨k, hk, hpk⟩⟩
  · intro x hx
    obtain ⟨k, hk, hpk⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨k, hk, by rw [hpk, Real.cos_add_two_pi, Real.sin_add_two_pi]⟩
  · intro x hx θ
    obtain ⟨k, hk, hpk⟩ := Set.mem_iUnion.1 hx
    have h3 := hKle k θ
    rwa [hpk] at h3

/-- **The mean width of a set that carries isotropic weights** is at least that of an equilateral
triangle in the unit circle, `∫₀^{2π} H ≥ 3√3`. -/
theorem IsIsotropicWeight.three_sqrt_three_le_integral {v : ι → ℂ} {μ : ι → ℝ}
    (h : IsIsotropicWeight v μ) {H : ℝ → ℝ} (hH : Continuous H)
    (hper : Function.Periodic H (2 * Real.pi))
    (hle : ∀ k θ, (v k).re * Real.cos θ + (v k).im * Real.sin θ ≤ H θ) :
    3 * √3 ≤ ∫ θ in 0..2 * Real.pi, H θ := by
  have h1 := three_sqrt_three_mul_sqrt_covarianceDet_le h.nonneg h.sum_eq_one
    (h.covarianceDet_eq ▸ one_pos) hH hper hle
  rwa [h.covarianceDet_eq, Real.sqrt_one, Real.sqrt_one, mul_one] at h1

end PhysicsMath.Mathematics

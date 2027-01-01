module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Tactic.LinearCombination

/-!
# Weights with the largest covariance determinant

Finitely many points `v k` of the plane carry weights `μ k ≥ 0` with the sum `1`. The number
`covarianceDet v μ` is four times the determinant of the covariance matrix of this distribution.
There are weights for which it is largest. Then the points that carry a weight lie on an ellipse,
and in the coordinates in which this ellipse is the unit circle, the distribution has the mean zero
and the same variance in all directions. (This ellipse is the smallest one that contains all
points, the ellipse of John; only the statement above is proved here.) Pure mathematics; no
physical assumption is used.

## Main definitions
- `IsIsotropicWeight v μ`, `covarianceDet v μ`

## Main results
- `isIsotropicWeight_iff`: the conditions in coordinates
- `exists_forall_covarianceDet_le`: optimal weights exist
- `optimal_weight_le`, `optimal_weight_eq`: the conditions of first order
- `exists_ellipse_of_covarianceDet_pos`: **the ellipse of the optimal weights**

## References
- F. John, *Extremum problems with inequalities as subsidiary conditions*, in Studies and Essays
  Presented to R. Courant (Interscience, 1948)
-/

@[expose] public section

open Complex Finset
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι]

/-- **Isotropic weights**: the distribution with the weights `μ k ≥ 0` at the points `v k` of the
plane has the mean zero and the variance `1/2` in every direction. -/
structure IsIsotropicWeight (v : ι → ℂ) (μ : ι → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ μ k
  sum_eq_one : ∑ k, μ k = 1
  sum_mul : ∑ k, (μ k : ℂ) * v k = 0
  /-- The difference of the variances of the two coordinates, and twice their covariance, are
  zero. -/
  sum_mul_sq : ∑ k, (μ k : ℂ) * v k ^ 2 = 0
  /-- The sum of the variances of the two coordinates is one. -/
  sum_mul_normSq : ∑ k, μ k * normSq (v k) = 1

section moments

variable (v : ι → ℂ) (μ : ι → ℝ)

/-- The first coordinate of the mean. -/
theorem re_sum_mul : (∑ k, (μ k : ℂ) * v k).re = ∑ k, μ k * (v k).re := by
  simp only [re_sum, re_ofReal_mul]

/-- The second coordinate of the mean. -/
theorem im_sum_mul : (∑ k, (μ k : ℂ) * v k).im = ∑ k, μ k * (v k).im := by
  simp only [im_sum, im_ofReal_mul]

/-- The real part of the second moment is the difference of those of the two coordinates. -/
theorem re_sum_mul_sq : (∑ k, (μ k : ℂ) * v k ^ 2).re
    = ∑ k, μ k * (v k).re ^ 2 - ∑ k, μ k * (v k).im ^ 2 := by
  rw [re_sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by
    rw [pow_two, mul_re]
    ring

/-- The imaginary part of the second moment is twice the mixed moment of the coordinates. -/
theorem im_sum_mul_sq :
    (∑ k, (μ k : ℂ) * v k ^ 2).im = 2 * ∑ k, μ k * ((v k).re * (v k).im) := by
  rw [im_sum_mul, mul_sum]
  exact sum_congr rfl fun k _ => by
    rw [pow_two, mul_im]
    ring

/-- The mean square of the modulus is the sum of those of the two coordinates. -/
theorem sum_mul_normSq_eq : ∑ k, μ k * normSq (v k)
    = ∑ k, μ k * (v k).re ^ 2 + ∑ k, μ k * (v k).im ^ 2 := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun k _ => by
    rw [normSq_apply]
    ring

variable {v μ}

/-- The conditions for isotropic weights in terms of the two coordinates. -/
theorem isIsotropicWeight_iff : IsIsotropicWeight v μ ↔ (∀ k, 0 ≤ μ k) ∧ ∑ k, μ k = 1
    ∧ (∑ k, μ k * (v k).re = 0 ∧ ∑ k, μ k * (v k).im = 0)
    ∧ (∑ k, μ k * (v k).re ^ 2 = 1 / 2 ∧ ∑ k, μ k * (v k).im ^ 2 = 1 / 2)
    ∧ ∑ k, μ k * ((v k).re * (v k).im) = 0 := by
  refine ⟨fun h => ⟨h.nonneg, h.sum_eq_one, ⟨?_, ?_⟩, ?_, ?_⟩, fun h => ⟨h.1, h.2.1, ?_, ?_, ?_⟩⟩
  · rw [← re_sum_mul, h.sum_mul, zero_re]
  · rw [← im_sum_mul, h.sum_mul, zero_im]
  · have h1 := h.sum_mul_normSq
    have h2 := congrArg re h.sum_mul_sq
    rw [sum_mul_normSq_eq] at h1
    rw [re_sum_mul_sq, zero_re] at h2
    constructor <;> linarith
  · have h1 := congrArg im h.sum_mul_sq
    rw [im_sum_mul_sq, zero_im] at h1
    exact (mul_eq_zero.1 h1).resolve_left two_ne_zero
  · exact Complex.ext ((re_sum_mul v μ).trans h.2.2.1.1) ((im_sum_mul v μ).trans h.2.2.1.2)
  · refine Complex.ext ?_ ?_
    · rw [re_sum_mul_sq, h.2.2.2.1.1, h.2.2.2.1.2, sub_self, zero_re]
    · rw [im_sum_mul_sq, h.2.2.2.2, mul_zero, zero_im]
  · rw [sum_mul_normSq_eq, h.2.2.2.1.1, h.2.2.2.1.2, add_halves]

end moments

/-- Four times the determinant of the covariance matrix of the weights `μ` at the points `v`. With
the mean `z` it is `(∑ μ |v - z|²)² - |∑ μ (v - z)²|²`. -/
noncomputable def covarianceDet (v : ι → ℂ) (μ : ι → ℝ) : ℝ :=
  (∑ k, μ k * normSq (v k) - normSq (∑ k, μ k * v k)) ^ 2
    - normSq (∑ k, μ k * v k ^ 2 - (∑ k, μ k * v k) ^ 2)

theorem IsIsotropicWeight.covarianceDet_eq {v : ι → ℂ} {μ : ι → ℝ} (h : IsIsotropicWeight v μ) :
    covarianceDet v μ = 1 := by
  simp [covarianceDet, h.sum_mul, h.sum_mul_sq, h.sum_mul_normSq]

theorem continuous_covarianceDet (v : ι → ℂ) : Continuous (covarianceDet v) := by
  unfold covarianceDet
  fun_prop

/-- **Optimal weights exist.** -/
theorem exists_forall_covarianceDet_le [Nonempty ι] (v : ι → ℂ) :
    ∃ μ : ι → ℝ, ((∀ k, 0 ≤ μ k) ∧ ∑ k, μ k = 1)
      ∧ ∀ ν : ι → ℝ, (∀ k, 0 ≤ ν k) → ∑ k, ν k = 1 → covarianceDet v ν ≤ covarianceDet v μ := by
  classical
  have hc : IsCompact {μ : ι → ℝ | (∀ k, 0 ≤ μ k) ∧ ∑ k, μ k = 1} := by
    refine (isCompact_univ_pi fun _ : ι => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      ?_ fun μ h k _ => ⟨h.1 k, h.2 ▸ single_le_sum (fun j _ => h.1 j) (mem_univ k)⟩
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨μ, hμ, hmax⟩ := hc.exists_isMaxOn
    ⟨fun k => if k = Classical.arbitrary ι then 1 else 0, fun k => by
      dsimp only
      split_ifs <;> norm_num, by simp⟩ (continuous_covarianceDet v).continuousOn
  exact ⟨μ, hμ, fun ν h0 h1 => hmax ⟨h0, h1⟩⟩

section optimal

variable {v : ι → ℂ} {μ : ι → ℝ} {z S : ℂ} {R : ℝ}

/-- The change of the determinant if the weight `t` is moved to one point. -/
private theorem covarianceDet_mix [DecidableEq ι] (hz : ∑ k, μ k * v k = z)
    (hR : ∑ k, μ k * normSq (v k) - normSq z = R) (hS : ∑ k, μ k * v k ^ 2 - z ^ 2 = S) (k : ι)
    (t : ℝ) : covarianceDet v (fun i => (1 - t) * μ i + t * if i = k then 1 else 0)
      = (1 - t) ^ 2 * (R ^ 2 - normSq S
        + 2 * t * (R * normSq (v k - z) - (conj S * (v k - z) ^ 2).re)) := by
  have hc : ∀ f : ι → ℂ, ∑ i, (((1 - t) * μ i + t * (if i = k then 1 else 0) : ℝ) : ℂ) * f i
      = (1 - t) * ∑ i, μ i * f i + t * f k := fun f => by
    have h1 : ∀ i, (((1 - t) * μ i + t * (if i = k then 1 else 0) : ℝ) : ℂ) * f i
        = (1 - t) * (μ i * f i) + if i = k then t * f i else 0 := fun i => by
      split_ifs <;> push_cast <;> ring
    rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, ← mul_sum, sum_ite_eq' univ k,
      ite_eq_left (mem_univ k)]
  have hr : ∑ i, ((1 - t) * μ i + t * (if i = k then 1 else 0)) * normSq (v i)
      = (1 - t) * ∑ i, μ i * normSq (v i) + t * normSq (v k) := by
    have h1 := hc fun i => (normSq (v i) : ℂ)
    exact_mod_cast h1
  rw [covarianceDet, hc, hr, hc, hz, eq_add_of_sub_eq hR, eq_add_of_sub_eq hS]
  simp only [normSq_apply, pow_two, add_re, add_im, sub_re, sub_im, mul_re, mul_im, conj_re,
    conj_im, ofReal_re, ofReal_im, one_re, one_im]
  ring

variable (h0 : ∀ k, 0 ≤ μ k) (h1 : ∑ k, μ k = 1)
  (hmax : ∀ ν : ι → ℝ, (∀ k, 0 ≤ ν k) → ∑ k, ν k = 1 → covarianceDet v ν ≤ covarianceDet v μ)
  (hz : ∑ k, μ k * v k = z) (hR : ∑ k, μ k * normSq (v k) - normSq z = R)
  (hS : ∑ k, μ k * v k ^ 2 - z ^ 2 = S)

include h0 h1 hmax hz hR hS

/-- **The condition of first order**: all points lie in the ellipse that belongs to the optimal
weights. -/
theorem optimal_weight_le (hD : 0 < R ^ 2 - normSq S) (k : ι) :
    R * normSq (v k - z) - (conj S * (v k - z) ^ 2).re ≤ R ^ 2 - normSq S := by
  classical
  set D := R ^ 2 - normSq S with hDdef
  set Q := R * normSq (v k - z) - (conj S * (v k - z) ^ 2).re with hQ
  by_contra! hlt
  have hQ0 : 0 < Q := hD.trans hlt
  have hD' : covarianceDet v μ = D := by rw [covarianceDet, hz, hR, hS]
  have key : ∀ t, 0 ≤ t → t ≤ 1 → (1 - t) ^ 2 * (D + 2 * t * Q) ≤ D := fun t ht0 ht1 => by
    rw [← covarianceDet_mix hz hR hS k t, ← hD']
    refine hmax _ (fun i => add_nonneg (mul_nonneg (sub_nonneg.2 ht1) (h0 i))
      (mul_nonneg ht0 (by split_ifs <;> norm_num))) ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, h1, sum_ite_eq' univ k, ite_eq_left (mem_univ k)]
    ring
  have h4 : 0 < (Q - D) / (4 * Q) := div_pos (sub_pos.2 hlt) (by linarith)
  have h5 : (Q - D) / (4 * Q) * (4 * Q) = Q - D := div_mul_cancel₀ _ (by linarith)
  set t := (Q - D) / (4 * Q) with ht
  have h6 : t ≤ 1 := by
    rw [ht, div_le_one (by linarith)]
    linarith
  have h7 := key t h4.le h6
  have h8 : 0 ≤ t ^ 2 * (D + 2 * t * Q) := by positivity
  have h9 : 0 < t * (Q - D) := mul_pos h4 (sub_pos.2 hlt)
  have h10 : (1 - t) ^ 2 * (D + 2 * t * Q) = D + t * (Q - D) + t ^ 2 * (D + 2 * t * Q) := by
    linear_combination (-t) * h5
  linarith

omit hmax h0 hR in
private theorem sum_mul_sub_sq : ∑ k, (μ k : ℂ) * (v k - z) ^ 2 = S := by
  have h2 : ∀ k, (μ k : ℂ) * (v k - z) ^ 2 = μ k * v k ^ 2 - 2 * z * (μ k * v k) + z ^ 2 * μ k :=
    fun k => by ring
  rw [sum_congr rfl fun k _ => h2 k, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hz,
    ← ofReal_sum, h1, ofReal_one, ← hS]
  ring

omit hmax h0 hS in
private theorem sum_mul_normSq_sub : ∑ k, μ k * normSq (v k - z) = R := by
  have h3 : ∀ k, μ k * normSq (v k - z)
      = μ k * normSq (v k) - 2 * (μ k * v k * conj z).re + normSq z * μ k := fun k => by
    rw [normSq_sub, mul_assoc, re_ofReal_mul]
    ring
  rw [sum_congr rfl fun k _ => h3 k, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    ← re_sum, ← sum_mul, hz, h1, mul_conj, ofReal_re, ← hR]
  ring

/-- The points that carry a weight lie on the boundary of the ellipse. -/
theorem optimal_weight_eq (hD : 0 < R ^ 2 - normSq S) {k : ι} (hk : μ k ≠ 0) :
    R * normSq (v k - z) - (conj S * (v k - z) ^ 2).re = R ^ 2 - normSq S := by
  have hle := optimal_weight_le h0 h1 hmax hz hR hS hD
  have h3 : ∑ k, μ k * (R ^ 2 - normSq S
      - (R * normSq (v k - z) - (conj S * (v k - z) ^ 2).re)) = 0 := by
    have h4 : ∀ k, μ k * (R ^ 2 - normSq S - (R * normSq (v k - z) - (conj S * (v k - z) ^ 2).re))
        = (R ^ 2 - normSq S) * μ k - R * (μ k * normSq (v k - z))
          + (conj S * (μ k * (v k - z) ^ 2)).re := fun k => by
      rw [mul_left_comm (conj S), re_ofReal_mul]
      ring
    rw [sum_congr rfl fun k _ => h4 k, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      ← re_sum, ← mul_sum, sum_mul_sub_sq h1 hz hS,
      sum_mul_normSq_sub h1 hz hR, h1, ← normSq_eq_conj_mul_self, ofReal_re]
    ring
  have h5 := (sum_eq_zero_iff_of_nonneg fun k _ =>
    mul_nonneg (h0 k) (sub_nonneg.2 (hle k))).1 h3 k (mem_univ k)
  linarith [(mul_eq_zero.1 h5).resolve_left hk]

end optimal

/-- Every complex number becomes real and nonnegative by multiplication with the square of a number
`ω` with `|ω| = 1`. -/
theorem exists_rotation_sq_mul (S : ℂ) : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω ^ 2 * S = ‖S‖ := by
  refine ⟨exp ((-(arg S / 2) : ℝ) * I), norm_exp_ofReal_mul_I _, ?_⟩
  have h1 : ((2 : ℕ) : ℂ) * ((-(arg S / 2) : ℝ) * I) + arg S * I = 0 := by
    push_cast
    ring
  calc _ = exp ((-(arg S / 2) : ℝ) * I) ^ 2 * (‖S‖ * exp (arg S * I)) := by
        rw [norm_mul_exp_arg_mul_I]
    _ = ‖S‖ := by rw [← exp_natCast_mul, mul_left_comm, ← exp_add, h1, exp_zero, mul_one]

/-- In the axes that make `S` positive the quadratic form of an ellipse is diagonal. -/
private theorem sub_re_conj_mul_sq {ω S : ℂ} (hω : normSq ω = 1) (hωS : ω ^ 2 * S = ‖S‖) (R : ℝ)
    (x : ℂ) : R * normSq x - (conj S * x ^ 2).re
      = (R - ‖S‖) * (ω * x).re ^ 2 + (R + ‖S‖) * (ω * x).im ^ 2 := by
  have h5 : conj ω * ω = 1 := by rw [← normSq_eq_conj_mul_self, hω, ofReal_one]
  have h6 : conj S = ω ^ 2 * ‖S‖ := by
    rw [← conj_ofReal ‖S‖, ← hωS, map_mul, map_pow]
    linear_combination (-(conj S * (conj ω * ω + 1))) * h5
  have h7 : conj S * x ^ 2 = ‖S‖ * (ω * x) ^ 2 := by
    rw [h6]
    ring
  have h8 : normSq x = normSq (ω * x) := by rw [normSq_mul, hω, one_mul]
  rw [h7, h8, re_ofReal_mul]
  generalize ω * x = y
  rw [normSq_apply, pow_two y, mul_re]
  ring

/-- Points with the mean zero and the second moment `S`, rotated so that `S` is positive and
scaled by the semi-axes, have isotropic weights. -/
private theorem isIsotropicWeight_axes {u : ι → ℂ} {ν : ι → ℝ} {a b R s : ℝ} (h0 : ∀ k, 0 ≤ ν k)
    (h1 : ∑ k, ν k = 1) (ha : a ≠ 0) (hb : b ≠ 0) (ha2 : a * a = R + s) (hb2 : b * b = R - s)
    (hu1 : ∑ k, (ν k : ℂ) * u k = 0) (hu2 : ∑ k, (ν k : ℂ) * u k ^ 2 = s)
    (hu3 : ∑ k, ν k * normSq (u k) = R) :
    IsIsotropicWeight (fun k => ⟨(u k).re / a, (u k).im / b⟩) ν := by
  have hre := congrArg re hu1
  have him := congrArg im hu1
  have hre2 := congrArg re hu2
  have him2 := congrArg im hu2
  rw [re_sum_mul, zero_re] at hre
  rw [im_sum_mul, zero_im] at him
  rw [re_sum_mul_sq, ofReal_re] at hre2
  rw [im_sum_mul_sq, ofReal_im] at him2
  rw [sum_mul_normSq_eq] at hu3
  refine isIsotropicWeight_iff.2 ⟨h0, h1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simp_rw [← mul_div_assoc]
    rw [← sum_div, hre, zero_div]
  · simp_rw [← mul_div_assoc]
    rw [← sum_div, him, zero_div]
  · simp_rw [div_pow, ← mul_div_assoc]
    rw [← sum_div, div_eq_iff (pow_ne_zero 2 ha), pow_two a, ha2]
    linarith
  · simp_rw [div_pow, ← mul_div_assoc]
    rw [← sum_div, div_eq_iff (pow_ne_zero 2 hb), pow_two b, hb2]
    linarith
  · simp_rw [div_mul_div_comm, ← mul_div_assoc]
    rw [← sum_div, (mul_eq_zero.1 him2).resolve_left two_ne_zero, zero_div]

/-- **The ellipse of the optimal weights.** For weights `μ` at points `v k` that are not all on one
line there are a rotation `ω`, a point `z` and an ellipse with the semi-axes `a ≥ b > 0` and
`(ab)² ≥ covarianceDet v μ`, such that some of the points `ω (v k - z)` lie on the ellipse, and
these points, as the images of points `p k` of the unit circle, carry isotropic weights `ν`. -/
theorem exists_ellipse_of_covarianceDet_pos {v : ι → ℂ} {μ : ι → ℝ} (hμ0 : ∀ k, 0 ≤ μ k)
    (hμ1 : ∑ k, μ k = 1) (hμ : 0 < covarianceDet v μ) :
    ∃ (ω z : ℂ) (a b : ℝ) (p : ι → ℂ) (ν : ι → ℝ), ‖ω‖ = 1 ∧ 0 < b ∧ b ≤ a
      ∧ covarianceDet v μ ≤ (a * b) ^ 2 ∧ IsIsotropicWeight p ν ∧ (∀ k, ν k ≠ 0 → normSq (p k) = 1)
      ∧ ∀ k, ω * (v k - z) = ⟨a * (p k).re, b * (p k).im⟩ := by
  have : Nonempty ι := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    simp at hμ1
  obtain ⟨ν, ⟨h0, h1⟩, hmax⟩ := exists_forall_covarianceDet_le v
  obtain ⟨z, hz⟩ : ∃ z, ∑ k, (ν k : ℂ) * v k = z := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, ∑ k, ν k * normSq (v k) - normSq z = R := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, ∑ k, (ν k : ℂ) * v k ^ 2 - z ^ 2 = S := ⟨_, rfl⟩
  have hD : covarianceDet v μ ≤ R ^ 2 - normSq S := by
    have h2 := hmax μ hμ0 hμ1
    rwa [covarianceDet.eq_1 v ν, hz, hR, hS] at h2
  have hsq := sum_mul_sub_sq h1 hz hS
  have hns := sum_mul_normSq_sub h1 hz hR
  have hR0 : 0 ≤ R := hns ▸ sum_nonneg fun k _ => mul_nonneg (h0 k) (normSq_nonneg _)
  have hSR : ‖S‖ < R := by
    rw [normSq_eq_norm_sq] at hD
    exact lt_of_pow_lt_pow_left₀ 2 hR0 (by linarith)
  have hS0 := norm_nonneg S
  -- the rotation that makes `S` positive
  obtain ⟨ω, hω, hωS⟩ := exists_rotation_sq_mul S
  have hωn : normSq ω = 1 := by rw [normSq_eq_norm_sq, hω, one_pow]
  set a := √(R + ‖S‖) with ha
  set b := √(R - ‖S‖) with hb
  have ha2 : a * a = R + ‖S‖ := Real.mul_self_sqrt (by linarith)
  have hb2 : b * b = R - ‖S‖ := Real.mul_self_sqrt (by linarith)
  have hb0 : 0 < b := Real.sqrt_pos.2 (by linarith)
  have hab : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have ha0 : 0 < a := hb0.trans_le hab
  have hab2 : (a * b) ^ 2 = R ^ 2 - normSq S := by
    rw [normSq_eq_norm_sq]
    linear_combination (b * b) * ha2 + (R + ‖S‖) * hb2
  set u : ι → ℂ := fun k => ω * (v k - z) with hu
  have hu1 : ∑ k, (ν k : ℂ) * u k = 0 := by
    have h2 : ∀ k, (ν k : ℂ) * u k = ω * (ν k * v k) - ω * z * ν k := fun k => by
      simp only [hu]
      ring
    rw [sum_congr rfl fun k _ => h2 k, sum_sub_distrib, ← mul_sum, ← mul_sum, hz, ← ofReal_sum,
      h1, ofReal_one, mul_one, sub_self]
  have hu2 : ∑ k, (ν k : ℂ) * u k ^ 2 = ‖S‖ := by
    rw [← hωS, ← hsq, mul_sum]
    exact sum_congr rfl fun k _ => by
      simp only [hu]
      ring
  have hu3 : ∑ k, ν k * normSq (u k) = R := by
    rw [← hns]
    exact sum_congr rfl fun k _ => by
      simp only [hu, normSq_mul, hωn, one_mul]
  refine ⟨ω, z, a, b, fun k => ⟨(u k).re / a, (u k).im / b⟩, ν, hω, hb0, hab, hab2 ▸ hD,
    isIsotropicWeight_axes h0 h1 ha0.ne' hb0.ne' ha2 hb2 hu1 hu2 hu3, fun k hk => ?_,
    fun k => ?_⟩
  · have h2 := optimal_weight_eq h0 h1 hmax hz hR hS (by linarith) hk
    rw [sub_re_conj_mul_sq hωn hωS] at h2
    rw [normSq_mk]
    field_simp
    simp only [hu]
    linear_combination h2 - hab2 + (ω * (v k - z)).re ^ 2 * hb2 + (ω * (v k - z)).im ^ 2 * ha2
  · exact Complex.ext (mul_div_cancel₀ _ ha0.ne').symm (mul_div_cancel₀ _ hb0.ne').symm

end PhysicsMath.Mathematics

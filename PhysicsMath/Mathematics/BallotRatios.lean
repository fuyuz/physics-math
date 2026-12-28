module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Normed
public import PhysicsMath.Mathematics.BallotPolynomials

/-!
# The growth of `Z_L(x, y) = ∑_p B L p ∑_{i+j=p} x^i y^j`

For `x, y > 0` the ratio `Z_L / Z_(L+1)` tends to `1/r(X) = (X - 1)/X²` with
`X = max(x, y, 2)`. The three kinds of growth are `r(x)^L` for `x > max(y, 2)`,
`L r(x)^L` for `x = y > 2`, and, for `x, y < 2`, `C_(L-1)`, the Catalan number.

## Main results
- `tendsto_ballotSum_div_pow`, `tendsto_ballotSum_div_pow_self`, `tendsto_ballotSum_div_catalan`
- `tendsto_ballotSum_div_add`, `exists_ballotSum_div_le`: the ratios for `max(x, y) > 2`
- `tendsto_ballotSum_div_succ`: the limit of `Z_L / Z_(L+1)` for all `x, y > 0`
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace PhysicsMath

variable {x y : ℝ} {L : ℕ}

/-! ### `x > max(y, 2)` -/

private theorem tendsto_ballotPolynomial_div_of_lt (hy : 0 ≤ y) (hyx : y < x) (hx : 2 < x) :
    Tendsto (fun L => ballotPolynomial L y / ballotRate x ^ L) atTop (𝓝 0) := by
  have hr := ballotRate_pos (x := x) (by linarith)
  rcases le_or_gt y 2 with hy2 | hy2
  · refine squeeze_zero (fun L => div_nonneg (ballotPolynomial_nonneg hy L) (pow_nonneg hr.le L))
      (fun L => ?_) (by simpa using tendsto_centralBinom_div_four_pow.const_mul 2)
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) (ballotPolynomial_le_two hy hy2 L) (by positivity)
      (pow_le_pow_left₀ (by norm_num) (four_le_ballotRate (by linarith)) L)
  · have hry := ballotRate_pos (x := y) (by linarith)
    have h := (tendsto_ballotPolynomial_div hy2.le).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hry.le hr.le)
        ((div_lt_one hr).2 (ballotRate_lt_ballotRate hy2.le hyx)))
    rw [mul_zero] at h
    refine h.congr fun L => ?_
    rw [div_pow, div_mul_div_cancel₀ (pow_pos hry L).ne']

/-- **One boundary wins**: `Z_L / r(x)^L` has a positive limit for `x > max(y, 2)`. -/
theorem tendsto_ballotSum_div_pow (hy : 0 ≤ y) (hyx : y < x) (hx : 2 < x) :
    Tendsto (fun L => ballotSum L x y / ballotRate x ^ L) atTop
      (𝓝 (x * (x - 2) / (x - 1) / (x - y))) := by
  have h := ((tendsto_ballotPolynomial_div hx.le).sub
    (tendsto_ballotPolynomial_div_of_lt hy hyx hx)).div_const (x - y)
  rw [sub_zero] at h
  refine h.congr fun L => ?_
  rw [← sub_div, ← sub_mul_ballotSum, mul_div_assoc,
    mul_div_cancel_left₀ _ (sub_ne_zero.2 hyx.ne')]

/-! ### `x = y > 2` -/

private theorem ballotSum_self_succ (hx : x ≠ 1) (L : ℕ) :
    ballotSum (L + 1) x x = x * (x - 2) / (x - 1) ^ 2 * (ballotPolynomial L x - catalan L)
      + ballotRate x * ballotSum L x x := by
  have h1 := ((hasDerivAt_id' x).sub_const 1).fun_mul (hasDerivAt_ballotPolynomial (L + 1) x)
  have h2 := (hasDerivAt_pow 2 x).fun_mul
    ((hasDerivAt_ballotPolynomial L x).sub_const (catalan L : ℝ))
  have h := h1.unique
    (h2.congr_of_eventuallyEq (.of_forall fun z => ballotPolynomial_succ L z))
  rw [ballotPolynomial_succ_eq hx] at h
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.2 hx
  refine mul_left_cancel₀ hx1 ?_
  norm_num only [ballotRate] at h ⊢
  field_simp at h ⊢
  linear_combination h

/-- **The coexistence line**: `Z_L(x, x) / ((L + 1) r^L) → ((x - 2)/(x - 1))²` for `x > 2`. -/
theorem tendsto_ballotSum_div_pow_self (hx : 2 < x) :
    Tendsto (fun L : ℕ => ballotSum L x x / ((L + 1) * ballotRate x ^ L)) atTop
      (𝓝 (((x - 2) / (x - 1)) ^ 2)) := by
  have h1 : (1 : ℝ) < x := by linarith
  have hr := ballotRate_pos h1
  set u : ℕ → ℝ := fun L => ballotSum L x x / ballotRate x ^ L with hu
  have hinc : Tendsto (fun L => u (L + 1) - u L) atTop (𝓝 (((x - 2) / (x - 1)) ^ 2)) := by
    have hc : Tendsto (fun L => (catalan L : ℝ) / ballotRate x ^ L) atTop (𝓝 0) := by
      refine squeeze_zero (fun L => by positivity) (fun L => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (by norm_num) hr.le)
          ((div_lt_one hr).2 (four_lt_ballotRate hx)))
      rw [div_pow]
      exact div_le_div_of_nonneg_right (catalan_le_four_pow L) (pow_nonneg hr.le L)
    have h := ((tendsto_ballotPolynomial_div hx.le).sub hc).const_mul ((x - 2) / (x * (x - 1)))
    have hlim : (x - 2) / (x * (x - 1)) * (x * (x - 2) / (x - 1) - 0)
        = ((x - 2) / (x - 1)) ^ 2 := by
      have h0 : x ≠ 0 := by linarith
      have h1 : x - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hlim] at h
    refine h.congr fun L => ?_
    have h0 : x ≠ 0 := by linarith
    have h2 : x - 1 ≠ 0 := by linarith
    have hcoef : x * (x - 2) / (x - 1) ^ 2 = (x - 2) / (x * (x - 1)) * ballotRate x := by
      rw [ballotRate]
      field_simp
    simp only [hu]
    rw [ballotSum_self_succ h1.ne', hcoef, pow_succ]
    have h3 := hr.ne'
    field_simp
    ring
  have hces := hinc.cesaro
  simp only [sum_range_sub] at hces
  have h := (hces.mul (tendsto_natCast_div_add_atTop (1 : ℝ))).add
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (u 0))
  rw [mul_one, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have h0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have h2 : (L : ℝ) + 1 ≠ 0 := by positivity
  have h3 := (pow_pos hr L).ne'
  simp only [hu]
  field_simp
  ring

/-! ### The ratios for `max(x, y) > 2` -/

private theorem exists_ballotSum_eq_of_two_lt (hx : 0 < x) (hy : 0 < y) (h : 2 < max x y) :
    ∃ (g : ℕ → ℝ) (A : ℝ), 0 < A ∧ (∀ L, 0 < g L) ∧ Monotone g ∧
      (∀ m, Tendsto (fun L => g L / g (L + m)) atTop (𝓝 1)) ∧
      Tendsto (fun L => ballotSum L x y / (g L * ballotRate (max x y) ^ L)) atTop (𝓝 A) := by
  have key : ∀ {x y : ℝ}, 0 ≤ y → y < x → 2 < x → ∃ (g : ℕ → ℝ) (A : ℝ),
      0 < A ∧ (∀ L, 0 < g L) ∧ Monotone g ∧
      (∀ m, Tendsto (fun L => g L / g (L + m)) atTop (𝓝 1)) ∧
      Tendsto (fun L => ballotSum L x y / (g L * ballotRate x ^ L)) atTop (𝓝 A) := by
    intro x y hy hyx hx
    refine ⟨fun _ => 1, x * (x - 2) / (x - 1) / (x - y),
      div_pos (div_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith),
      fun _ => one_pos, monotone_const, fun _ => by simp, ?_⟩
    simpa only [one_mul] using tendsto_ballotSum_div_pow hy hyx hx
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · rw [max_eq_left hyx.le] at h ⊢
    exact key hy.le hyx h
  · rw [max_self] at h ⊢
    refine ⟨fun L => (L : ℝ) + 1, ((y - 2) / (y - 1)) ^ 2,
      pow_pos (div_pos (by linarith) (by linarith)) 2, fun L => by positivity,
      fun a b hab => by simpa using hab, fun m => ?_, tendsto_ballotSum_div_pow_self h⟩
    have h1 : Tendsto (fun L : ℕ => 1 - (m : ℝ) / (L + m + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop (Tendsto.atTop_add (tendsto_atTop_add_const_right
        atTop (m : ℝ) tendsto_natCast_atTop_atTop) tendsto_const_nhds)).const_sub (1 : ℝ)
    refine h1.congr fun L => ?_
    have h2 : (L : ℝ) + m + 1 ≠ 0 := by positivity
    simp only [Nat.cast_add]
    field_simp
    ring
  · rw [max_eq_right hxy.le] at h ⊢
    simpa only [ballotSum_comm _ x y] using key hx.le hxy h

/-- For `max(x, y) > 2`, `Z_L / Z_(L+m) → r^(-m)` with `r = r(max(x, y))`. -/
theorem tendsto_ballotSum_div_add (hx : 0 < x) (hy : 0 < y) (h : 2 < max x y) (m : ℕ) :
    Tendsto (fun L => ballotSum L x y / ballotSum (L + m) x y) atTop
      (𝓝 (ballotRate (max x y) ^ m)⁻¹) := by
  obtain ⟨g, A, hA, hg, -, hgm, hlim⟩ := exists_ballotSum_eq_of_two_lt hx hy h
  have hr := ballotRate_pos (x := max x y) (by linarith)
  have h1 := ((hlim.div ((tendsto_add_atTop_iff_nat m).2 hlim) hA.ne').mul (hgm m)).mul_const
    (ballotRate (max x y) ^ m)⁻¹
  rw [div_self hA.ne', one_mul, one_mul] at h1
  refine h1.congr fun L => ?_
  have h2 := (ballotSum_pos hx hy (L + m)).ne'
  have h3 := (hg L).ne'
  have h4 := (hg (L + m)).ne'
  have h5 := (pow_pos hr L).ne'
  have h6 := (pow_pos hr m).ne'
  simp only [Pi.div_apply]
  rw [pow_add]
  field_simp

/-- For `max(x, y) > 2`, `Z_j / Z_k ≤ K r^(j-k)` for all `j ≤ k`. -/
theorem exists_ballotSum_div_le (hx : 0 < x) (hy : 0 < y) (h : 2 < max x y) :
    ∃ K, ∀ j k, j ≤ k →
      ballotSum j x y / ballotSum k x y ≤ K / ballotRate (max x y) ^ (k - j) := by
  obtain ⟨g, A, hA, hg, hmono, -, hlim⟩ := exists_ballotSum_eq_of_two_lt hx hy h
  have hr := ballotRate_pos (x := max x y) (by linarith)
  set u : ℕ → ℝ := fun L => ballotSum L x y / (g L * ballotRate (max x y) ^ L) with hu
  have hupos : ∀ L, 0 < u L := fun L =>
    div_pos (ballotSum_pos hx hy L) (mul_pos (hg L) (pow_pos hr L))
  obtain ⟨M, hM⟩ := hlim.bddAbove_range
  obtain ⟨N, hN⟩ := (hlim.inv₀ hA.ne').bddAbove_range
  refine ⟨M * N, fun j k hjk => ?_⟩
  have hZ : ∀ L, ballotSum L x y = u L * (g L * ballotRate (max x y) ^ L) := fun L =>
    (div_mul_cancel₀ _ (mul_pos (hg L) (pow_pos hr L)).ne').symm
  have h1 : ballotSum j x y / ballotSum k x y
      = u j * (u k)⁻¹ * (g j / g k) / ballotRate (max x y) ^ (k - j) := by
    have h2 := (hupos k).ne'
    have h3 := (hg k).ne'
    have h4 := (pow_pos hr j).ne'
    have h5 := (pow_pos hr (k - j)).ne'
    have h6 : ballotRate (max x y) ^ k
        = ballotRate (max x y) ^ j * ballotRate (max x y) ^ (k - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hjk]
    rw [hZ j, hZ k, h6]
    field_simp
  rw [h1]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hr.le _)
  have hMN : u j * (u k)⁻¹ ≤ M * N :=
    mul_le_mul (hM ⟨j, rfl⟩) (hN ⟨k, rfl⟩) (inv_nonneg.2 (hupos k).le)
      ((hupos j).le.trans (hM ⟨j, rfl⟩))
  calc u j * (u k)⁻¹ * (g j / g k) ≤ u j * (u k)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one (hg k)).2 (hmono hjk))
          (mul_nonneg (hupos j).le (inv_nonneg.2 (hupos k).le))
    _ ≤ M * N := by rwa [mul_one]

/-! ### `x, y < 2` -/

/-- `G_(n+1)(y) ≤ K C_n` for `y < 2`. -/
theorem exists_ballotPolynomial_succ_le (hy : 0 ≤ y) (hy2 : y < 2) :
    ∃ K, ∀ n, ballotPolynomial (n + 1) y ≤ K * catalan n := by
  have hsum : Summable fun p : ℕ => ((p : ℝ) + 1) / 2 ^ p * y ^ (p + 2) := by
    have hq : ‖y / 2‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      linarith
    have h := ((summable_pow_mul_geometric_of_norm_lt_one 1 hq).add
      (summable_geometric_of_norm_lt_one hq)).mul_left (y ^ 2)
    refine h.congr fun p => ?_
    rw [div_pow]
    ring
  refine ⟨∑' p : ℕ, ((p : ℝ) + 1) / 2 ^ p * y ^ (p + 2), fun n => ?_⟩
  have h : ∀ p, (ballotNumber (n + 1) (p + 1) : ℝ) ≤ ((p : ℝ) + 1) / 2 ^ p * catalan n := by
    intro p
    have h := two_pow_mul_ballotNumber_le (n + 1) p
    rw [ballotNumber_succ_one] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast h
  calc ballotPolynomial (n + 1) y
      = ∑ p ∈ range (n + 1), (ballotNumber (n + 1) (p + 1) : ℝ) * y ^ (p + 2) := by
        rw [ballotPolynomial, sum_range_succ', ballotNumber_succ_zero, Nat.cast_zero, zero_mul,
          add_zero]
    _ ≤ ∑ p ∈ range (n + 1), ((p : ℝ) + 1) / 2 ^ p * y ^ (p + 2) * catalan n :=
        sum_le_sum fun p _ => by
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right (h p) (pow_nonneg hy _)
    _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          (hsum.sum_le_tsum _ fun p _ => by positivity) (Nat.cast_nonneg _)

/-- **Neither boundary limits the growth**: for `x, y < 2`, `Z_(n+1) / C_n` has a positive
limit. -/
theorem tendsto_ballotSum_div_catalan (hx : 0 < x) (hy : 0 < y) (hx2 : x < 2) (hy2 : y < 2) :
    ∃ K, 0 < K ∧ Tendsto (fun n => ballotSum (n + 1) x y / catalan n) atTop (𝓝 K) := by
  set h : ℕ → ℝ := fun p => ∑ q ∈ range (p + 2), x ^ q * y ^ (p + 1 - q) with hh
  have hpos : ∀ p, 0 < h p := fun p => sum_pos (fun q _ => by positivity) nonempty_range_add_one
  set M := max x y with hM
  have hM0 : 0 < M := lt_max_of_lt_left hx
  have hle : ∀ p, h p ≤ (p + 2) * M ^ (p + 1) := by
    intro p
    have h1 : ∀ q ∈ range (p + 2), x ^ q * y ^ (p + 1 - q) ≤ M ^ (p + 1) := fun q hq => by
      calc x ^ q * y ^ (p + 1 - q) ≤ M ^ q * M ^ (p + 1 - q) :=
            mul_le_mul (pow_le_pow_left₀ hx.le (le_max_left _ _) _)
              (pow_le_pow_left₀ hy.le (le_max_right _ _) _) (pow_nonneg hy.le _)
              (pow_nonneg hM0.le _)
        _ = M ^ (p + 1) := by
            rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ (mem_range.1 hq))]
    refine (sum_le_sum h1).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_two]
  set bound : ℕ → ℝ := fun p => ((p : ℝ) + 1) / 2 ^ p * h p with hbound
  have hbsum : Summable bound := by
    have hq : ‖M / 2‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity), div_lt_one two_pos]
      exact max_lt hx2 hy2
    have hs := (((summable_pow_mul_geometric_of_norm_lt_one 2 hq).add
      ((summable_pow_mul_geometric_of_norm_lt_one 1 hq).mul_left 3)).add
      ((summable_geometric_of_norm_lt_one hq).mul_left 2)).mul_left M
    refine Summable.of_nonneg_of_le (fun p => mul_nonneg (by positivity) (hpos p).le)
      (fun p => ?_) hs
    refine (mul_le_mul_of_nonneg_left (hle p) (by positivity)).trans_eq ?_
    rw [div_pow]
    ring
  refine ⟨∑' p, bound p, hbsum.tsum_pos (fun p => mul_nonneg (by positivity) (hpos p).le) 0
    (mul_pos (by positivity) (hpos 0)), ?_⟩
  have hZ : ∀ n, ballotSum (n + 1) x y / catalan n
      = ∑' p, (ballotNumber (n + 1) (p + 1) : ℝ) / catalan n * h p := by
    intro n
    rw [tsum_eq_sum (s := range (n + 1)), ballotSum, sum_range_succ', ballotNumber_succ_zero,
      Nat.cast_zero, zero_mul, add_zero, sum_div]
    · exact sum_congr rfl fun p _ => by rw [div_mul_eq_mul_div]
    · intro p hp
      rw [mem_range, not_lt] at hp
      rw [ballotNumber_of_lt (by omega), Nat.cast_zero, zero_div, zero_mul]
  simp only [hZ]
  refine tendsto_tsum_of_dominated_convergence hbsum (fun p => ?_)
    (Eventually.of_forall fun n p => ?_)
  · refine (((tendsto_add_atTop_iff_nat 1).2 (tendsto_ballotNumber_div p)).congr
      fun n => ?_).mul_const (h p)
    rw [ballotNumber_succ_one]
  · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hpos p).le)]
    refine mul_le_mul_of_nonneg_right ?_ (hpos p).le
    have h1 := two_pow_mul_ballotNumber_le (n + 1) p
    rw [ballotNumber_succ_one] at h1
    rw [div_le_div_iff₀ (catalan_cast_pos n) (by positivity), mul_comm]
    exact_mod_cast h1

/-! ### The limit of the ratio for all `x, y > 0` -/

private theorem tendsto_ballotSum_div_succ_of_lt_two (hx : 0 < x) (hy : 0 < y) (hx2 : x < 2)
    (hy2 : y < 2) :
    Tendsto (fun L => ballotSum L x y / ballotSum (L + 1) x y) atTop (𝓝 (1 / 4)) := by
  obtain ⟨K, hK, hlim⟩ := tendsto_ballotSum_div_catalan hx hy hx2 hy2
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := (hlim.div ((tendsto_add_atTop_iff_nat 1).2 hlim) hK.ne').mul (tendsto_catalan_div 1)
  rw [div_self hK.ne', one_mul, pow_one] at h
  refine h.congr fun n => ?_
  have h1 := (catalan_cast_pos n).ne'
  have h2 := (catalan_cast_pos (n + 1)).ne'
  have h3 := (ballotSum_pos hx hy (n + 1 + 1)).ne'
  simp only [Pi.div_apply]
  field_simp

private theorem tendsto_ballotSum_two_div_succ (hy : 0 < y) (hy2 : y < 2) :
    Tendsto (fun L => ballotSum L 2 y / ballotSum (L + 1) 2 y) atTop (𝓝 (1 / 4)) := by
  have hcb : ∀ n : ℕ, (0 : ℝ) < n.centralBinom := fun n => by
    exact_mod_cast Nat.centralBinom_pos n
  have hcat : ∀ n : ℕ, (n.centralBinom : ℝ) = (n + 1) * catalan n := fun n => by
    exact_mod_cast (succ_mul_catalan_eq_centralBinom n).symm
  have hG : Tendsto (fun n => ballotPolynomial n y / n.centralBinom) atTop (𝓝 0) := by
    obtain ⟨K, hK⟩ := exists_ballotPolynomial_succ_le hy.le hy2
    have hK0 : 0 ≤ K := by
      have h := (ballotPolynomial_nonneg hy.le 1).trans (hK 0)
      rwa [catalan_zero, Nat.cast_one, mul_one] at h
    rw [← tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero (fun n => div_nonneg (ballotPolynomial_nonneg hy.le _) (hcb _).le)
      (fun n => ?_) (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K)
    rw [← div_eq_mul_inv, div_le_div_iff₀ (hcb _) (by positivity), hcat, Nat.cast_add, Nat.cast_one]
    calc ballotPolynomial (n + 1) y * (n + 1)
        ≤ K * catalan (n + 1) * (n + 1 + 1) :=
          mul_le_mul ((hK n).trans (mul_le_mul_of_nonneg_left (catalan_le_succ n) hK0))
            (by linarith) (by positivity) (mul_nonneg hK0 (Nat.cast_nonneg _))
      _ = K * ((n + 1 + 1) * catalan (n + 1)) := by ring
  have hu : Tendsto (fun n => ballotSum n 2 y / n.centralBinom) atTop (𝓝 (2 / (2 - y))) := by
    have h := (hG.const_sub 2).div_const (2 - y)
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    have h1 : (2 : ℝ) - y ≠ 0 := by linarith
    have h2 := (hcb n).ne'
    have h3 := sub_mul_ballotSum n 2 y
    rw [ballotPolynomial_two] at h3
    field_simp
    linear_combination -h3
  have hratio : Tendsto (fun n : ℕ => (n.centralBinom : ℝ) / (n + 1).centralBinom) atTop
      (𝓝 (1 / 4)) := by
    have h := (tendsto_catalan_div 1).mul (tendsto_natCast_div_add_atTop (1 : ℝ))
    have h' := h.comp (tendsto_id (x := atTop))
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n + 1 + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_add_atTop_iff_nat 1).2 (tendsto_natCast_div_add_atTop (1 : ℝ))
    have h3 := (tendsto_catalan_div 1).mul h2
    rw [pow_one, mul_one] at h3
    refine h3.congr fun n => ?_
    rw [hcat, hcat, Nat.cast_add, Nat.cast_one]
    have h4 := (catalan_cast_pos (n + 1)).ne'
    field_simp
  have hA : (2 : ℝ) / (2 - y) ≠ 0 := div_ne_zero two_ne_zero (by linarith)
  have h := (hu.div ((tendsto_add_atTop_iff_nat 1).2 hu) hA).mul hratio
  rw [div_self hA, one_mul] at h
  refine h.congr fun n => ?_
  have h1 := (hcb n).ne'
  have h2 := (hcb (n + 1)).ne'
  have h3 := (ballotSum_pos two_pos hy (n + 1)).ne'
  simp only [Pi.div_apply]
  field_simp

/-- **The limit of the ratio**: `Z_L / Z_(L+1) → 1/r(X)` with `X = max(x, y, 2)`. -/
theorem tendsto_ballotSum_div_succ (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun L => ballotSum L x y / ballotSum (L + 1) x y) atTop
      (𝓝 (ballotRate (max (max x y) 2))⁻¹) := by
  rcases lt_or_ge 2 (max x y) with h | h
  · rw [max_eq_left h.le]
    simpa only [pow_one] using tendsto_ballotSum_div_add hx hy h 1
  rw [max_eq_right h, ballotRate_two, inv_eq_one_div]
  obtain ⟨hx2, hy2⟩ := max_le_iff.1 h
  rcases hx2.lt_or_eq with hx2 | rfl <;> rcases hy2.lt_or_eq with hy2 | rfl
  · exact tendsto_ballotSum_div_succ_of_lt_two hx hy hx2 hy2
  · simpa only [ballotSum_comm _ x] using tendsto_ballotSum_two_div_succ hx hx2
  · exact tendsto_ballotSum_two_div_succ hy hy2
  · refine tendsto_const_nhds.congr fun L => ?_
    have h4 : (2 : ℝ) + 2 = 2 * 2 := by norm_num
    rw [ballotSum_of_add_eq_mul h4, ballotSum_of_add_eq_mul h4, pow_succ,
      div_mul_cancel_left₀ (by positivity)]
    norm_num

end PhysicsMath

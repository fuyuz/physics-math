module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import PhysicsMath.Mathematics.SumProductAlgebra

/-!
# The polynomials of the ballot numbers

`G_L(x) = ∑_p B L p x^(p+1)` obeys `(x - 1) G_(L+1)(x) = x² (G_L(x) - C_L)`, with the Catalan
number `C_L = G_L(1)`. For `x ≥ 2` this gives `G_L(x) / r^L → x (x - 2) / (x - 1)` with
`r = x² / (x - 1)`, without generating functions: `x' = x / (x - 1) ≤ 2` has the same `r`, and
`G_L(x) - G_L(x') = r^L (x - x')`.

The sum `Z_L(x, y) = ∑_p B L p ∑_{i+j=p} x^i y^j` satisfies
`(x - y) Z_L(x, y) = G_L(x) - G_L(y)`.

## Main definitions
- `ballotPolynomial L x`, `ballotSum L x y`, `ballotRate x`

## Main results
- `ballotPolynomial_succ`, `ballotPolynomial_one` (`G_L(1) = C_L`), `sub_mul_ballotSum`
- `ballotPolynomial_two`: `G_L(2) = 2 binom(2L, L)`
- `tendsto_ballotPolynomial_div`
- `hasSum_catalan_div_pow`: `∑_m C_m / r^(m+1) = 1/x` for `x ≥ 2`
- `ballotSum_of_add_eq_mul`: `Z_L = (x + y)^L` if `x + y = x y`
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace PhysicsMath

variable {x y : ℝ} {L : ℕ}

/-- `G_L(x) = ∑_p B L p x^(p+1)`. -/
def ballotPolynomial (L : ℕ) (x : ℝ) : ℝ := ∑ p ∈ range (L + 1), ballotNumber L p * x ^ (p + 1)

/-- `Z_L(x, y) = ∑_p B L p ∑_{q ≤ p} x^q y^(p-q)`. -/
def ballotSum (L : ℕ) (x y : ℝ) : ℝ :=
  ∑ p ∈ range (L + 1), ballotNumber L p * ∑ q ∈ range (p + 1), x ^ q * y ^ (p - q)

theorem ballotSum_comm (L : ℕ) (x y : ℝ) : ballotSum L x y = ballotSum L y x :=
  sum_congr rfl fun p _ => by
    have h := geom_sum₂_comm x y (p + 1)
    simp only [Nat.add_sub_cancel] at h
    rw [h]

theorem sub_mul_ballotSum (L : ℕ) (x y : ℝ) :
    (x - y) * ballotSum L x y = ballotPolynomial L x - ballotPolynomial L y := by
  rw [ballotSum, ballotPolynomial, ballotPolynomial, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  have h := geom_sum₂_mul x y (p + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [← mul_sub, ← h]
  ring

theorem ballotSum_self (L : ℕ) (x : ℝ) :
    ballotSum L x x = ∑ p ∈ range (L + 1), ballotNumber L p * ((p + 1) * x ^ p) :=
  sum_congr rfl fun p _ => by
    have h := geom_sum₂_self x (p + 1)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
    rw [h]

theorem ballotSum_pos (hx : 0 < x) (hy : 0 < y) (L : ℕ) : 0 < ballotSum L x y := by
  refine sum_pos' (fun p _ => by positivity) ⟨L, self_mem_range_succ L, ?_⟩
  rw [ballotNumber_self, Nat.cast_one, one_mul]
  exact sum_pos (fun q _ => by positivity) nonempty_range_add_one

/-- If `x + y = x y`, the sum is a pure power. -/
theorem ballotSum_of_add_eq_mul (h : x + y = x * y) (L : ℕ) : ballotSum L x y = (x + y) ^ L := by
  have h' : y * x = y + x := by rw [mul_comm, ← h, add_comm]
  rw [add_comm, add_pow_eq_sum_ballotNumber h', ballotSum]
  exact sum_congr rfl fun p _ => by rw [nsmul_eq_mul, orderedSum]

theorem ballotPolynomial_zero (x : ℝ) : ballotPolynomial 0 x = x := by
  simp [ballotPolynomial, ballotNumber]

theorem ballotPolynomial_one (L : ℕ) : ballotPolynomial L 1 = catalan L := by
  simp only [ballotPolynomial, one_pow, mul_one, ← Nat.cast_sum, sum_ballotNumber]

/-- **The recursion** `(x - 1) G_(L+1)(x) = x² (G_L(x) - C_L)`. -/
theorem ballotPolynomial_succ (L : ℕ) (x : ℝ) :
    (x - 1) * ballotPolynomial (L + 1) x = x ^ 2 * (ballotPolynomial L x - catalan L) := by
  have h : ballotPolynomial (L + 1) x
      = ∑ p ∈ range (L + 1), ballotNumber L p * ∑ k ∈ range (p + 1), x ^ (k + 2) := by
    simp only [← nsmul_eq_mul]
    rw [sum_ballotNumber_smul, ballotPolynomial, sum_range_succ', ballotNumber_succ_zero,
      Nat.cast_zero, zero_mul, add_zero]
    exact sum_congr rfl fun k _ => (nsmul_eq_mul _ _).symm
  rw [h, ← sum_ballotNumber, Nat.cast_sum, ballotPolynomial, ← sum_sub_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have hg : ∑ k ∈ range (p + 1), x ^ (k + 2) = (∑ k ∈ range (p + 1), x ^ k) * x ^ 2 := by
    rw [sum_mul]
    exact sum_congr rfl fun k _ => pow_add _ _ _
  rw [hg]
  linear_combination (x ^ 2 * ballotNumber L p) * geom_sum_mul x (p + 1)

theorem ballotPolynomial_two (L : ℕ) : ballotPolynomial L 2 = 2 * L.centralBinom := by
  induction L with
  | zero => simp [ballotPolynomial_zero]
  | succ L ih =>
    have h := ballotPolynomial_succ L 2
    have h1 := congrArg (fun m : ℕ => (m : ℝ)) (succ_mul_catalan_eq_centralBinom L)
    have h2 := congrArg (fun m : ℕ => (m : ℝ)) (Nat.succ_mul_centralBinom_succ L)
    push_cast at h1 h2
    have hL : (L : ℝ) + 1 ≠ 0 := by positivity
    refine mul_left_cancel₀ hL ?_
    rw [ih] at h
    linear_combination ((L : ℝ) + 1) * h - 2 * h2 - 4 * h1

theorem ballotPolynomial_nonneg (hx : 0 ≤ x) (L : ℕ) : 0 ≤ ballotPolynomial L x :=
  sum_nonneg fun p _ => by positivity

theorem ballotPolynomial_le_two (hx : 0 ≤ x) (hx2 : x ≤ 2) (L : ℕ) :
    ballotPolynomial L x ≤ 2 * L.centralBinom := by
  rw [← ballotPolynomial_two]
  exact sum_le_sum fun p _ => by gcongr

theorem hasDerivAt_ballotPolynomial (L : ℕ) (x : ℝ) :
    HasDerivAt (ballotPolynomial L) (ballotSum L x x) x := by
  rw [ballotSum_self]
  refine HasDerivAt.fun_sum fun p _ => ?_
  have h := (hasDerivAt_pow (p + 1) x).const_mul (ballotNumber L p : ℝ)
  rwa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h

/-! ### Large `L` -/

/-- `r = x² / (x - 1)`, the growth rate of `G_L(x)` for `x > 2`. -/
noncomputable def ballotRate (x : ℝ) : ℝ := x ^ 2 / (x - 1)

theorem ballotPolynomial_succ_eq (hx : x ≠ 1) (L : ℕ) :
    ballotPolynomial (L + 1) x = ballotRate x * (ballotPolynomial L x - catalan L) := by
  have h : x - 1 ≠ 0 := sub_ne_zero.2 hx
  rw [ballotRate, div_mul_eq_mul_div, eq_div_iff h, mul_comm, ballotPolynomial_succ]

theorem four_le_ballotRate (hx : 1 < x) : 4 ≤ ballotRate x := by
  rw [ballotRate, le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (x - 2)]

theorem four_lt_ballotRate (hx : 2 < x) : 4 < ballotRate x := by
  rw [ballotRate, lt_div_iff₀ (by linarith)]
  nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 hx)]

theorem ballotRate_pos (hx : 1 < x) : 0 < ballotRate x :=
  lt_of_lt_of_le (by norm_num) (four_le_ballotRate hx)

theorem ballotRate_lt_ballotRate (hy : 2 ≤ y) (hxy : y < x) : ballotRate y < ballotRate x := by
  rw [ballotRate, ballotRate, div_lt_div_iff₀ (by linarith) (by linarith)]
  have h : 0 < x * y - x - y := by nlinarith
  nlinarith [mul_pos (sub_pos.2 hxy) h]

theorem ballotRate_two : ballotRate 2 = 4 := by
  rw [ballotRate]
  norm_num

private theorem tendsto_ballotPolynomial_conj (hx : 2 ≤ x) :
    Tendsto (fun L => ballotPolynomial L (x / (x - 1)) / ballotRate x ^ L) atTop (𝓝 0) := by
  have h1 : (0 : ℝ) < x - 1 := by linarith
  have h0 : (0 : ℝ) ≤ x / (x - 1) := div_nonneg (by linarith) h1.le
  have h2 : x / (x - 1) ≤ 2 := by
    rw [div_le_iff₀ h1]
    linarith
  have hr := ballotRate_pos (x := x) (by linarith)
  refine squeeze_zero (fun L => div_nonneg (ballotPolynomial_nonneg h0 L) (pow_nonneg hr.le L))
    (fun L => ?_) (by simpa using tendsto_centralBinom_div_four_pow.const_mul 2)
  rw [← mul_div_assoc]
  exact div_le_div₀ (by positivity) (ballotPolynomial_le_two h0 h2 L) (by positivity)
    (pow_le_pow_left₀ (by norm_num) (four_le_ballotRate (by linarith)) L)

private theorem ballotRate_conj (hx : 1 < x) : ballotRate (x / (x - 1)) = ballotRate x := by
  have h : x - 1 ≠ 0 := by linarith
  have h' : x / (x - 1) - 1 = 1 / (x - 1) := by
    field_simp
    ring
  rw [ballotRate, ballotRate, h']
  field_simp

private theorem conj_ne_one (hx : 1 < x) : x / (x - 1) ≠ 1 := by
  rw [Ne, div_eq_one_iff_eq (by linarith)]
  linarith

/-- **The asymptotics of `G_L`**: `G_L(x) / r^L → x (x - 2) / (x - 1)` for `x ≥ 2`. -/
theorem tendsto_ballotPolynomial_div (hx : 2 ≤ x) :
    Tendsto (fun L => ballotPolynomial L x / ballotRate x ^ L) atTop
      (𝓝 (x * (x - 2) / (x - 1))) := by
  have h1 : (1 : ℝ) < x := by linarith
  have h1' : x - 1 ≠ 0 := by linarith
  have hdiff : ∀ L, ballotPolynomial L x - ballotPolynomial L (x / (x - 1))
      = ballotRate x ^ L * (x - x / (x - 1)) := by
    intro L
    induction L with
    | zero => rw [ballotPolynomial_zero, ballotPolynomial_zero, pow_zero, one_mul]
    | succ L ih =>
      rw [ballotPolynomial_succ_eq h1.ne', ballotPolynomial_succ_eq (conj_ne_one h1),
        ballotRate_conj h1, pow_succ']
      linear_combination ballotRate x * ih
  have hlim : x - x / (x - 1) + 0 = x * (x - 2) / (x - 1) := by
    field_simp
    ring
  rw [← hlim]
  refine ((tendsto_ballotPolynomial_conj hx).const_add _).congr fun L => ?_
  have hr := (pow_pos (ballotRate_pos h1) L).ne'
  rw [eq_div_iff hr, add_mul, div_mul_cancel₀ _ hr]
  linear_combination -hdiff L

/-- `∑_m C_m / r^(m+1) = 1/x` for `x ≥ 2`. -/
theorem hasSum_catalan_div_pow (hx : 2 ≤ x) :
    HasSum (fun m => (catalan m : ℝ) / ballotRate x ^ (m + 1)) x⁻¹ := by
  have h1 : (1 : ℝ) < x := by linarith
  have hr := ballotRate_pos h1
  have hpart : ∀ L, ∑ m ∈ range L, (catalan m : ℝ) / ballotRate x ^ (m + 1)
      = x⁻¹ - ballotPolynomial L (x / (x - 1)) / ballotRate x ^ L / ballotRate x := by
    intro L
    induction L with
    | zero =>
      have h : x - 1 ≠ 0 := by linarith
      have h' : x ≠ 0 := by linarith
      rw [sum_range_zero, ballotPolynomial_zero, pow_zero, div_one, ballotRate]
      field_simp
      ring
    | succ L ih =>
      rw [sum_range_succ, ih, ballotPolynomial_succ_eq (conj_ne_one h1), ballotRate_conj h1,
        pow_succ]
      have h := hr.ne'
      field_simp
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg fun m => by positivity]
  simp only [hpart]
  simpa using ((tendsto_ballotPolynomial_conj hx).div_const (ballotRate x)).const_sub x⁻¹

end PhysicsMath

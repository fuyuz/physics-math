module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Abel's binomial identity

With `P₀(x) = 1` and `Pᵢ(x) = x (x+i)^{i−1}` (Abel's polynomials),
`∑ᵢ C(n,i) Pᵢ(x) (y+n−i)^{n−i} = (x+y+n)^n`. Pure algebra; no physical assumption is used.

## Main results
- `sum_choose_abelPolynomial_mul_pow`, `sum_choose_abelPolynomial_mul`: Abel's identities
- `sum_choose_pow_mul_pow`: `∑_{0<i<n} C(n,i) i^{i−1} (n−i)^{n−i−1} = 2(n−1) n^{n−2}`
-/

@[expose] public section

open Finset fwdDiff
open scoped Topology

namespace PhysicsMath.Mathematics

/-- Abel's polynomial `x (x+i)^{i−1}`, and `1` for `i = 0`. -/
def abelPolynomial (i : ℕ) (x : ℝ) : ℝ := if i = 0 then 1 else x * (x + i) ^ (i - 1)

private theorem sum_eq_zero_of_shift (x : ℝ) (m : ℕ) :
    ∑ i ∈ range (m + 2), ((m + 1).choose i : ℝ) * abelPolynomial i x
      * (-(x + i)) ^ (m + 1 - i) = 0 := by
  have hterm : ∀ i ∈ range (m + 2),
      ((m + 1).choose i : ℝ) * abelPolynomial i x * (-(x + i)) ^ (m + 1 - i)
        = x * (((-1 : ℤ) ^ (m + 1 - i) * (m + 1).choose i) • (x + i • (1 : ℝ)) ^ m) := by
    intro i hi
    rw [mem_range] at hi
    have hA : abelPolynomial i x * (x + i) ^ (m + 1 - i) = x * (x + i) ^ m := by
      unfold abelPolynomial
      split_ifs with h
      · subst h
        rw [one_mul, Nat.sub_zero, Nat.cast_zero, add_zero, pow_succ']
      · rw [mul_assoc, ← pow_add]
        congr 2
        omega
    rw [neg_pow, nsmul_one, zsmul_eq_mul]
    push_cast
    linear_combination ((m + 1).choose i : ℝ) * (-1) ^ (m + 1 - i) * hA
  rw [sum_congr rfl hterm, ← mul_sum,
    ← fwdDiff_iter_eq_sum_shift (1 : ℝ) (fun r : ℝ => r ^ m) (m + 1) x,
    fwdDiff_iter_pow_eq_zero_of_lt (Nat.lt_succ_self m), Pi.zero_apply, mul_zero]

/-- **Abel's identity**: `∑ᵢ C(n,i) Pᵢ(x) (y+n−i)^{n−i} = (x+y+n)^n`. -/
theorem sum_choose_abelPolynomial_mul_pow (n : ℕ) (x y : ℝ) :
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) * abelPolynomial i x
      * (y + (n - i : ℕ)) ^ (n - i) = (x + y + n) ^ n := by
  induction n generalizing y with
  | zero => simp [abelPolynomial]
  | succ m ih =>
    set F : ℝ → ℝ := fun y => ∑ i ∈ range (m + 2), ((m + 1).choose i : ℝ) * abelPolynomial i x
      * (y + (m + 1 - i : ℕ)) ^ (m + 1 - i) - (x + y + (m + 1 : ℕ)) ^ (m + 1) with hF
    have hd : ∀ y, HasDerivAt F 0 y := by
      intro y
      have h1 := HasDerivAt.fun_sum (u := range (m + 2)) (x := y) fun i _ =>
        (((hasDerivAt_id y).add_const ((m + 1 - i : ℕ) : ℝ)).pow (m + 1 - i)).const_mul
          (((m + 1).choose i : ℝ) * abelPolynomial i x)
      have h2 := (((hasDerivAt_id y).const_add x).add_const ((m + 1 : ℕ) : ℝ)).pow (m + 1)
      refine (h1.sub h2).congr_deriv ?_
      have hsum : ∑ i ∈ range (m + 2), ((m + 1).choose i : ℝ) * abelPolynomial i x
          * (((m + 1 - i : ℕ) : ℝ) * (id y + ((m + 1 - i : ℕ) : ℝ)) ^ (m + 1 - i - 1) * 1)
            = (m + 1 : ℕ) * (x + (y + 1) + m) ^ m := by
        rw [← ih (y + 1), mul_sum, sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul,
          zero_mul, mul_zero, add_zero]
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        have hi' : i ≤ m := by omega
        have e1 : m + 1 - i = (m - i) + 1 := by omega
        have hc : ((m + 1).choose i : ℝ) * ((m - i + 1 : ℕ) : ℝ) = (m + 1 : ℕ) * m.choose i := by
          have := Nat.choose_mul_succ_eq m i
          rw [e1] at this
          exact_mod_cast this.symm.trans (mul_comm _ _)
        have e2 : y + ((m - i + 1 : ℕ) : ℝ) = y + 1 + ((m - i : ℕ) : ℝ) := by
          push_cast
          ring
        rw [e1, Nat.add_sub_cancel, id_eq, e2]
        linear_combination (abelPolynomial i x * (y + 1 + ((m - i : ℕ) : ℝ)) ^ (m - i)) * hc
      rw [hsum, Nat.add_sub_cancel, id_eq]
      push_cast
      ring
    have hconst := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
      (fun y => (hd y).deriv) y (-x - (m + 1 : ℕ))
    have h0 : F (-x - (m + 1 : ℕ)) = 0 := by
      have e : x + (-x - ((m + 1 : ℕ) : ℝ)) + ((m + 1 : ℕ) : ℝ) = 0 := by ring
      simp only [hF, e, zero_pow m.succ_ne_zero, sub_zero]
      rw [← sum_eq_zero_of_shift x m]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      have : -x - ((m + 1 : ℕ) : ℝ) + ((m + 1 - i : ℕ) : ℝ) = -(x + i) := by
        rw [Nat.cast_sub (by omega : i ≤ m + 1)]
        ring
      rw [this]
    rw [h0, hF] at hconst
    exact sub_eq_zero.1 hconst

/-- **Abel's identity** in the symmetric form: `∑ᵢ C(n,i) Pᵢ(x) P_{n−i}(y) = Pₙ(x+y)`. -/
theorem sum_choose_abelPolynomial_mul (n : ℕ) (x y : ℝ) :
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) * abelPolynomial i x * abelPolynomial (n - i) y
      = abelPolynomial n (x + y) := by
  rcases n with _ | m
  · simp [abelPolynomial]
  have hsplit : ∀ j : ℕ, abelPolynomial j y
      = (y + j) ^ j - j * (y + 1 + (j - 1 : ℕ)) ^ (j - 1) := by
    intro j
    rcases j with _ | j
    · simp [abelPolynomial]
    rw [abelPolynomial, ite_eq_right j.succ_ne_zero, Nat.add_sub_cancel, pow_succ]
    push_cast
    ring
  have h2 : ∑ i ∈ range (m + 2), ((m + 1).choose i : ℝ) * abelPolynomial i x
      * (((m + 1 - i : ℕ) : ℝ) * (y + 1 + ((m + 1 - i - 1 : ℕ) : ℝ)) ^ (m + 1 - i - 1))
        = (m + 1 : ℕ) * (x + (y + 1) + m) ^ m := by
    rw [← sum_choose_abelPolynomial_mul_pow m x (y + 1), mul_sum, sum_range_succ, Nat.sub_self,
      Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have e1 : m + 1 - i = (m - i) + 1 := by omega
    have hc : ((m + 1).choose i : ℝ) * ((m - i + 1 : ℕ) : ℝ) = (m + 1 : ℕ) * m.choose i := by
      have := Nat.choose_mul_succ_eq m i
      rw [e1] at this
      exact_mod_cast this.symm.trans (mul_comm _ _)
    rw [e1, Nat.add_sub_cancel]
    linear_combination (abelPolynomial i x * (y + 1 + ((m - i : ℕ) : ℝ)) ^ (m - i)) * hc
  simp_rw [hsplit, mul_sub]
  rw [sum_sub_distrib, sum_choose_abelPolynomial_mul_pow, h2, abelPolynomial,
    ite_eq_right m.succ_ne_zero, Nat.add_sub_cancel, pow_succ]
  push_cast
  ring

/-- `∑_{0<i<n} C(n,i) i^{i−1} (n−i)^{n−i−1} = 2(n−1) n^{n−2}`. -/
theorem sum_choose_pow_mul_pow (n : ℕ) :
    ∑ i ∈ Ico 1 n, (n.choose i : ℝ) * (i : ℝ) ^ (i - 1) * ((n - i : ℕ) : ℝ) ^ (n - i - 1)
      = 2 * (n - 1 : ℕ) * (n : ℝ) ^ (n - 2) := by
  rcases n with _ | _ | m
  · simp
  · simp
  set n := m + 2 with hn
  set S : ℝ → ℝ := fun x => ∑ i ∈ Ico 1 n, (n.choose i : ℝ) * (x + i) ^ (i - 1)
    * (x + (n - i : ℕ)) ^ (n - i - 1) with hS
  set D : ℝ → ℝ := fun x => (2 * x + n) ^ (n - 1) - (x + n) ^ (n - 1) with hD
  have hDd : HasDerivAt D ((n - 1 : ℕ) * (n : ℝ) ^ (n - 2)) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).add_const (n : ℝ)).pow (n - 1)).sub
      (((hasDerivAt_id (0 : ℝ)).add_const (n : ℝ)).pow (n - 1))
    refine h.congr_deriv ?_
    have e : n - 1 - 1 = n - 2 := by omega
    simp only [id_eq, mul_zero, zero_add, e]
    ring
  have hkey : ∀ x ≠ (0 : ℝ), S x = 2 * slope D 0 x := by
    intro x hx
    have h := sum_choose_abelPolynomial_mul n x x
    rw [sum_range_succ, sum_range_eq_add_Ico _ (by omega : 0 < n)] at h
    have hmid : ∑ i ∈ Ico 1 n, (n.choose i : ℝ) * abelPolynomial i x * abelPolynomial (n - i) x
        = x ^ 2 * S x := by
      rw [hS, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_Ico] at hi
      rw [abelPolynomial, abelPolynomial, ite_eq_right (by omega : i ≠ 0),
        ite_eq_right (by omega : n - i ≠ 0)]
      ring
    have h0 : abelPolynomial 0 x = 1 := ite_eq_left rfl
    have hnx : ∀ z, abelPolynomial n z = z * (z + n) ^ (n - 1) := fun z =>
      ite_eq_right (by omega)
    rw [hmid, Nat.sub_self, Nat.sub_zero, Nat.choose_zero_right, Nat.choose_self, h0, hnx, hnx,
      ← two_mul] at h
    have e : slope D 0 x = D x / x := by
      rw [slope_def_field, sub_zero]
      have : D 0 = 0 := by simp [hD]
      rw [this, sub_zero]
    rw [e, mul_div_assoc', eq_div_iff hx]
    refine mul_left_cancel₀ hx ?_
    simp only [hD]
    push_cast at h ⊢
    linear_combination h
  have hSc : Continuous S := by
    unfold S
    fun_prop
  have h1 : Filter.Tendsto S (𝓝[≠] 0) (𝓝 (S 0)) := hSc.continuousAt.mono_left nhdsWithin_le_nhds
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hDd).const_mul 2
  have h3 := tendsto_nhds_unique h1 (h2.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx using (hkey x hx).symm))
  have hS0 : S 0 = ∑ i ∈ Ico 1 n, (n.choose i : ℝ) * (i : ℝ) ^ (i - 1)
      * ((n - i : ℕ) : ℝ) ^ (n - i - 1) := by
    simp only [hS, zero_add]
  rw [← hS0, h3, mul_assoc]

end PhysicsMath.Mathematics

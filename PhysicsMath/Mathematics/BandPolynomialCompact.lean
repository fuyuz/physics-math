module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import PhysicsMath.Mathematics.BandPolynomialVariation

/-!
# The slowest zero exists

The band polynomials of degree at most `n` with given `p 0 = c` and `p' 0 = -b`
(`BandPolynomial.lean`) are `p = 2 + (c - 2) ∏ (1 - τ i z)` with `τ i ≥ 0` and a given sum of the
`τ i`, where `τ i = 0` stands for a missing zero. So they form a compact set, and polynomials of a
lower degree belong to it. For a small `κ > 0` the functional `Re μ - κ Im μ` has a minimum on the
set of all complex zeros `μ` of all `p - c`, together with the double zeros on the real axis, which
are the limits of complex zeros.

Pure mathematics; no physical assumption is used.

## Main definitions
- `bandOfZeros c τ`: the polynomial `2 + (c - 2) ∏ (1 - τ i z)`
- `bandParameters n c b`: the parameters that belong to band polynomials
- `zeroPairs n c b`: the set of the pairs of a polynomial and a zero

## Main results
- `isBandPolynomial_bandOfZeros`, `IsBandPolynomial.exists_bandOfZeros`: **the parametrization**
- `isClosed_zeroPairs`, `norm_le_of_mem_zeroPairs`, `re_pos_of_mem_zeroPairs`
- `exists_isSlowestZero`: **the slowest zero exists**
-/

@[expose] public section

open Finset Polynomial
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

variable {n : ℕ} {c b : ℝ} {p : ℝ[X]}

/-- The polynomial `2 + (c - 2) ∏ (1 - τ i z)`. -/
noncomputable def bandOfZeros (c : ℝ) (τ : Fin n → ℝ) : ℝ[X] :=
  C 2 + C (c - 2) * ∏ i, (1 - C (τ i) * X)

theorem aeval_bandOfZeros (τ : Fin n → ℝ) (w : ℂ) :
    aeval w (bandOfZeros c τ) = 2 + (c - 2) * ∏ i, (1 - τ i * w) := by
  simp [bandOfZeros, map_prod]

theorem eval_bandOfZeros (τ : Fin n → ℝ) (x : ℝ) :
    (bandOfZeros c τ).eval x = 2 + (c - 2) * ∏ i, (1 - τ i * x) := by
  simp [bandOfZeros, eval_prod]

theorem derivative_bandOfZeros (τ : Fin n → ℝ) :
    (bandOfZeros c τ).derivative
      = -(C (c - 2) * ∑ i, (∏ j ∈ univ.erase i, (1 - C (τ j) * X)) * C (τ i)) := by
  rw [bandOfZeros, derivative_add, derivative_C, zero_add, derivative_C_mul, derivative_prod_finset,
    ← mul_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp

/-- The parameters `τ` for which `2 + (c - 2) ∏ (1 - τ i z)` is a band polynomial. The last
condition is closed, and it implies that `p + 2` has only real zeros. -/
def bandParameters (n : ℕ) (c b : ℝ) : Set (Fin n → ℝ) :=
  {τ | (∀ i, 0 ≤ τ i) ∧ ∑ i, τ i = b / (c - 2)
    ∧ ∀ w : ℂ, (|w.im| / ‖w‖) ^ n * (c + 2) ≤ ‖4 + (c - 2) * ∏ i, (1 - τ i * w)‖}

/-- The parameters give band polynomials. -/
theorem isBandPolynomial_bandOfZeros (hc : 2 < c) {τ : Fin n → ℝ} (hτ : τ ∈ bandParameters n c b) :
    IsBandPolynomial n c b (bandOfZeros c τ) := by
  obtain ⟨h0, h1, h2⟩ := hτ
  have hdeg : ∀ i, (1 - C (τ i) * X).natDegree ≤ 1 := fun i => by compute_degree
  refine ⟨?_, ?_, ?_, ?_, splits_of_im_eq_zero fun w hw => ?_, fun x hx => ?_⟩
  · refine natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans
      ((natDegree_prod_le _ _).trans ((sum_le_sum fun i _ => hdeg i).trans ?_)))
    simp
  · rw [eval_bandOfZeros]
    simp
  · rw [derivative_bandOfZeros, eval_neg, eval_mul, eval_finsetSum]
    have h3 : ∀ i, ((∏ j ∈ univ.erase i, (1 - C (τ j) * X)) * C (τ i)).eval 0 = τ i := fun i => by
      simp [eval_prod]
    rw [sum_congr rfl fun i _ => h3 i, h1, eval_C, mul_div_cancel₀ _ (by linarith)]
  · rw [bandOfZeros, add_sub_cancel_left]
    exact (Splits.prod fun i _ => Splits.of_natDegree_le_one (hdeg i)).C_mul _
  · by_contra him
    have h3 := h2 w
    rw [map_add, aeval_bandOfZeros, aeval_C] at hw
    have e : (4 + (c - 2) * ∏ i, (1 - τ i * w) : ℂ) = 0 := by
      rw [← hw]
      simp only [Complex.coe_algebraMap, Complex.ofReal_ofNat]
      ring
    rw [e, norm_zero] at h3
    have hw0 : w ≠ 0 := fun h => him (by rw [h, Complex.zero_im])
    have : 0 < |w.im| / ‖w‖ := div_pos (abs_pos.2 him) (norm_pos_iff.2 hw0)
    have := mul_pos (pow_pos this n) (by linarith : 0 < c + 2)
    linarith
  · by_contra! hx0
    have h3 : (1 : ℝ) ≤ ∏ i, (1 - τ i * x) := by
      refine one_le_prod₀ fun i _ => ?_
      linarith [mul_nonpos_of_nonneg_of_nonpos (h0 i) hx0]
    have h4 : 2 < (bandOfZeros c τ).eval x := by
      rw [eval_bandOfZeros]
      nlinarith
    rw [abs_of_pos (by linarith)] at hx
    linarith

/-- A product of linear factors with zeros that do not vanish. -/
private theorem prod_X_sub_C_eq (m : Multiset ℝ) (hm : ∀ r ∈ m, r ≠ 0) :
    (m.map (X - C ·)).prod
      = C ((m.map (X - C ·)).prod.eval 0) * (m.map fun r => 1 - C r⁻¹ * X).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons r m ih =>
    have h1 := ih fun r hr => hm r (Multiset.mem_cons_of_mem hr)
    have h2 := hm r (Multiset.mem_cons_self r m)
    have h3 : X - C r = C (-r) * (1 - C r⁻¹ * X) := by
      rw [mul_sub, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ h2, C_neg, C_neg, C_1]
      ring
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, eval_mul,
      C_mul, eval_sub, eval_X, eval_C, zero_sub]
    conv_lhs => rw [h1, h3]
    ring

/-- A multiset with at most `n` elements, completed by zeros, as a function on `Fin n`. -/
private theorem exists_fin_map_eq (m : Multiset ℝ) (hm : Multiset.card m ≤ n) :
    ∃ τ : Fin n → ℝ, univ.val.map τ = m + Multiset.replicate (n - Multiset.card m) 0 := by
  set s := m + Multiset.replicate (n - Multiset.card m) 0 with hs
  have hcard : s.toList.length = n := by
    rw [Multiset.length_toList, hs, Multiset.card_add, Multiset.card_replicate]
    omega
  refine ⟨fun i => s.toList.get (i.cast hcard.symm), ?_⟩
  rw [Fin.univ_val_map]
  conv_rhs => rw [← Multiset.coe_toList s, ← List.ofFn_get s.toList]
  congr 1
  exact (List.ofFn_congr hcard _).symm

/-- **Every band polynomial has such parameters.** -/
theorem IsBandPolynomial.exists_bandOfZeros (hc : 2 < c) (h : IsBandPolynomial n c b p) :
    ∃ τ ∈ bandParameters n c b, bandOfZeros c τ = p := by
  have hpos : ∀ r ∈ (p - C 2).roots, 0 < r := fun r hr => by
    have h1 := isRoot_of_mem_roots hr
    rw [IsRoot, eval_sub, eval_C, sub_eq_zero] at h1
    exact h.pos_of_abs_eval_eq r (by rw [h1, abs_two])
  obtain ⟨τ, hτ⟩ := exists_fin_map_eq (n := n) ((p - C 2).roots.map (·⁻¹)) (by
    rw [Multiset.card_map]
    exact (card_roots' _).trans (by rw [natDegree_sub_C]; exact h.natDegree_le))
  have hp : bandOfZeros c τ = p := by
    have h1 := h.splits_sub.eq_prod_roots
    rw [prod_X_sub_C_eq _ fun r hr => (hpos r hr).ne', ← mul_assoc, ← C_mul] at h1
    have h2 : (p - C 2).leadingCoeff * ((p - C 2).roots.map (X - C ·)).prod.eval 0 = c - 2 := by
      have h3 := congrArg (eval 0) h.splits_sub.eq_prod_roots
      rw [eval_mul, eval_C, eval_sub, eval_C, h.eval_zero] at h3
      exact h3.symm
    have h3 : ∏ i, (1 - C (τ i) * X) = ((p - C 2).roots.map fun r => 1 - C r⁻¹ * X).prod := by
      have h4 := congrArg (fun s => (s.map fun t => (1 - C t * X : ℝ[X])).prod) hτ
      simpa [Multiset.map_map, Finset.prod, Function.comp_def] using h4
    rw [bandOfZeros, h3, ← h2, ← h1]
    ring
  have h0 : ∀ i, 0 ≤ τ i := fun i => by
    have h1 : τ i ∈ univ.val.map τ := Multiset.mem_map_of_mem τ (mem_univ i)
    rw [hτ, Multiset.mem_add] at h1
    rcases h1 with h1 | h1
    · obtain ⟨r, hr, h2⟩ := Multiset.mem_map.1 h1
      rw [← h2]
      exact (inv_pos.2 (hpos r hr)).le
    · rw [Multiset.eq_of_mem_replicate h1]
  refine ⟨τ, ⟨h0, ?_, fun w => ?_⟩, hp⟩
  · have h1 := h.eval_derivative_zero
    have h3 : ∀ i, ((∏ j ∈ univ.erase i, (1 - C (τ j) * X)) * C (τ i)).eval 0 = τ i := fun i => by
      simp [eval_prod]
    rw [← hp, derivative_bandOfZeros, eval_neg, eval_mul, eval_finsetSum,
      sum_congr rfl fun i _ => h3 i, eval_C, neg_inj] at h1
    rw [eq_div_iff (by linarith), ← h1, mul_comm]
  · have h1 := pow_mul_abs_eval_zero_le h.splits_add (fun x hx => h.pos_of_abs_eval_eq x (by
      rw [eval_add, eval_C, add_eq_zero_iff_eq_neg] at hx
      rw [hx, abs_neg, abs_two])) (n := n) (by rw [natDegree_add_C]; exact h.natDegree_le) (w := w)
      (div_nonneg (abs_nonneg w.im) (norm_nonneg w))
      (div_le_one_of_le₀ (Complex.abs_im_le_norm w) (norm_nonneg w))
      fun r hr => abs_im_div_norm_mul_le w hr.le
    rw [eval_add, eval_C, h.eval_zero, abs_of_pos (by linarith : 0 < c + 2), map_add, ← hp,
      aeval_bandOfZeros, aeval_C] at h1
    refine h1.trans_eq (congrArg _ ?_)
    simp only [Complex.coe_algebraMap, Complex.ofReal_ofNat]
    ring

/-- The divided difference of `∏ (1 - τ i z)` between `μ` and its conjugate, up to the sign. -/
def conjDifference (τ : Fin n → ℝ) (μ : ℂ) : ℂ :=
  ∑ i, τ i * (∏ j with j < i, (1 - τ j * μ)) * ∏ j with i < j, (1 - τ j * conj μ)

theorem prod_eq_add_conjDifference (τ : Fin n → ℝ) (μ : ℂ) :
    ∏ i, (1 - τ i * μ) = ∏ i, (1 - τ i * conj μ) + (conj μ - μ) * conjDifference τ μ := by
  have h := prod_add_ordered univ (fun i => 1 - (τ i : ℂ) * conj μ) fun i => τ i * (conj μ - μ)
  have e : ∀ i, 1 - (τ i : ℂ) * conj μ + τ i * (conj μ - μ) = 1 - τ i * μ := fun i => by ring
  simp only [e] at h
  rw [h, conjDifference, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring

/-- On the real axis the divided difference is the derivative. -/
theorem aeval_derivative_bandOfZeros (τ : Fin n → ℝ) {μ : ℂ} (hμ : μ.im = 0) :
    aeval μ (bandOfZeros c τ).derivative = -((c - 2) * conjDifference τ μ) := by
  have hconj : conj μ = μ := Complex.conj_eq_iff_im.2 hμ
  rw [derivative_bandOfZeros, conjDifference, hconj, map_neg, map_mul, map_sum]
  congr 1
  congr 1
  · simp
  · refine sum_congr rfl fun i _ => ?_
    have h1 : univ.erase i = univ.filter (· < i) ∪ univ.filter (i < ·) := by
      ext j
      simp [lt_or_lt_iff_ne]
    have h2 : Disjoint (univ.filter (· < i)) (univ.filter (i < ·)) := disjoint_left.2
      fun j h3 h4 => (mem_filter.1 h3).2.not_gt (mem_filter.1 h4).2
    rw [h1, prod_union h2]
    simp [map_prod]
    ring

/-- The pairs of (the parameters of) a band polynomial `p` and a zero `μ` of `p - c` in the closed
upper half-plane, which is a double zero if it is real. -/
def zeroPairs (n : ℕ) (c b : ℝ) : Set ((Fin n → ℝ) × ℂ) :=
  {q | q.1 ∈ bandParameters n c b ∧ 0 ≤ q.2.im ∧ ∏ i, (1 - q.1 i * q.2) = 1
    ∧ conjDifference q.1 q.2 = 0}

theorem mem_zeroPairs_of_im_pos (hc : 2 < c) {τ : Fin n → ℝ} (hτ : τ ∈ bandParameters n c b)
    {μ : ℂ} (him : 0 < μ.im) (h : aeval μ (bandOfZeros c τ) = c) : (τ, μ) ∈ zeroPairs n c b := by
  have hc' : (c : ℂ) - 2 ≠ 0 := by exact_mod_cast (by linarith : c - 2 ≠ 0)
  rw [aeval_bandOfZeros] at h
  have h1 : ∏ i, (1 - τ i * μ) = 1 := mul_left_cancel₀ hc' (by linear_combination h)
  have h2 : ∏ i, (1 - τ i * conj μ) = 1 := by
    have h3 := congrArg conj h1
    simpa [map_prod] using h3
  have h3 := prod_eq_add_conjDifference τ μ
  rw [h1, h2, left_eq_add] at h3
  refine ⟨hτ, him.le, h1, (mul_eq_zero.1 h3).resolve_left fun h4 => him.ne' ?_⟩
  exact Complex.conj_eq_iff_im.1 (sub_eq_zero.1 h4)

theorem isClosed_zeroPairs : IsClosed (zeroPairs n c b) := by
  have h1 : IsClosed (bandParameters n c b) := by
    have e : bandParameters n c b = (⋂ i, {τ | 0 ≤ τ i}) ∩ ({τ | ∑ i, τ i = b / (c - 2)}
        ∩ ⋂ w : ℂ, {τ | (|w.im| / ‖w‖) ^ n * (c + 2)
          ≤ ‖4 + (c - 2) * ∏ i, (1 - τ i * w)‖}) := by
      ext τ
      simp [bandParameters]
    rw [e]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_iInter fun w =>
        isClosed_le continuous_const (by fun_prop)))
  have h2 : IsClosed {q : (Fin n → ℝ) × ℂ | 0 ≤ q.2.im} :=
    isClosed_le continuous_const (by fun_prop)
  have h3 : IsClosed {q : (Fin n → ℝ) × ℂ | ∏ i, (1 - q.1 i * q.2) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have h4 : IsClosed {q : (Fin n → ℝ) × ℂ | conjDifference q.1 q.2 = 0} := by
    refine isClosed_eq ?_ continuous_const
    unfold conjDifference
    fun_prop
  exact (h1.preimage continuous_fst).inter (h2.inter (h3.inter h4))

/-- All zeros have a positive real part. -/
theorem re_pos_of_mem_zeroPairs (hT : 0 < b / (c - 2)) {q : (Fin n → ℝ) × ℂ}
    (hq : q ∈ zeroPairs n c b) : 0 < q.2.re := by
  obtain ⟨⟨h0, h1, -⟩, -, h2, h3⟩ := hq
  have hμ : q.2 ≠ 0 := fun h => by
    rw [conjDifference, h, map_zero] at h3
    simp only [mul_zero, sub_zero, prod_const_one, mul_one] at h3
    rw [← Complex.ofReal_sum, h1] at h3
    exact hT.ne' (Complex.ofReal_eq_zero.1 h3)
  obtain ⟨i₀, -, hi₀⟩ : ∃ i ∈ univ, 0 < q.1 i := exists_lt_of_sum_lt (by simpa [h1] using hT)
  by_contra! hre
  have h4 : ∀ i, Complex.normSq (1 - q.1 i * q.2)
      = 1 + (q.1 i ^ 2 * Complex.normSq q.2 - 2 * (q.1 i * q.2.re)) := fun i => by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  have h5 : ∏ _i : Fin n, (1 : ℝ) < ∏ i, Complex.normSq (1 - q.1 i * q.2) := by
    refine prod_lt_prod₀ (fun _ _ => one_pos) (fun i _ => ?_) ⟨i₀, mem_univ i₀, ?_⟩
    · rw [h4]
      have := mul_nonneg (sq_nonneg (q.1 i)) (Complex.normSq_nonneg q.2)
      have := mul_nonpos_of_nonneg_of_nonpos (h0 i) hre
      linarith
    · rw [h4]
      have := mul_pos (pow_pos hi₀ 2) (Complex.normSq_pos.2 hμ)
      have := mul_nonpos_of_nonneg_of_nonpos (h0 i₀) hre
      linarith
  rw [prod_const_one, ← map_prod, h2, map_one] at h5
  exact h5.false

/-- The zeros with a bounded `Re μ - κ Im μ` are bounded. -/
theorem norm_le_of_mem_zeroPairs (hT : 0 < b / (c - 2)) {R : ℝ} (hR : 0 < R) :
    ∃ Y, 0 < Y ∧ ∀ q ∈ zeroPairs n c b, ∀ κ ≤ (1 : ℝ), q.2.re - κ * q.2.im ≤ R → ‖q.2‖ ≤ Y := by
  set T := b / (c - 2) with hTdef
  refine ⟨3 * max R (3 ^ n * n / T), by positivity, fun q hq κ hκ hle => ?_⟩
  have hx := re_pos_of_mem_zeroPairs hT hq
  obtain ⟨⟨h0, h1, -⟩, hy, h2, -⟩ := hq
  have hnorm : ‖q.2‖ ≤ R + 2 * q.2.im := by
    have h3 := Complex.norm_le_abs_re_add_abs_im q.2
    rw [abs_of_pos hx, abs_of_nonneg hy] at h3
    linarith [mul_le_mul_of_nonneg_right hκ hy]
  suffices h3 : q.2.im ≤ max R (3 ^ n * n / T) by linarith [le_max_left R (3 ^ n * n / T)]
  by_contra! h3
  obtain ⟨h4, h5⟩ := max_lt_iff.1 h3
  have hy0 : 0 < q.2.im := hR.trans h4
  have hμ : 0 < ‖q.2‖ := hy0.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hn : (univ : Finset (Fin n)).Nonempty := by
    by_contra h6
    rw [not_nonempty_iff_eq_empty.1 h6, sum_empty] at h1
    exact hT.ne h1
  obtain ⟨i₀, -, hi₀⟩ : ∃ i ∈ univ, T / n ≤ q.1 i := by
    refine exists_le_of_sum_le hn ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, h1, mul_div_cancel₀]
    have := hn.card_pos
    rw [card_univ, Fintype.card_fin] at this
    exact Nat.cast_ne_zero.2 this.ne'
  have h6 : ∀ i, 1 / 3 ≤ ‖1 - q.1 i * q.2‖ := fun i => by
    have h7 : 1 / 3 * ‖q.2‖ ≤ q.2.im := by linarith
    have h8 : (conj q.2 * (1 - q.1 i * q.2)).im = -q.2.im := by
      simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h9 := Complex.abs_im_le_norm (conj q.2 * (1 - q.1 i * q.2))
    rw [h8, abs_neg, abs_of_pos hy0, norm_mul, Complex.norm_conj, mul_comm] at h9
    exact le_of_mul_le_mul_right (h7.trans h9) hμ
  have h7 : T / n * q.2.im ≤ ‖1 - q.1 i₀ * q.2‖ := by
    have h8 := Complex.abs_im_le_norm (1 - q.1 i₀ * q.2)
    rw [Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg (h0 i₀) hy)] at h8
    exact (mul_le_mul_of_nonneg_right hi₀ hy).trans h8
  have hn0 : (0 : ℝ) < n := by
    have := hn.card_pos
    rw [card_univ, Fintype.card_fin] at this
    exact Nat.cast_pos.2 this
  have h8 : T / n * q.2.im * (1 / 3) ^ n ≤ 1 := by
    have h9 := congrArg norm h2
    rw [norm_prod, norm_one, ← mul_prod_erase _ _ (mem_univ i₀)] at h9
    refine (mul_le_mul h7 ?_ (by positivity) (norm_nonneg _)).trans_eq h9
    calc (1 / 3 : ℝ) ^ n ≤ (1 / 3) ^ (univ.erase i₀).card := by
          refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
          exact (card_le_univ _).trans_eq (Fintype.card_fin n)
      _ = ∏ _i ∈ univ.erase i₀, (1 / 3 : ℝ) := (prod_const _).symm
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => h6 i
  refine h5.not_ge ?_
  rw [le_div_iff₀ hT]
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ hn0] at h8
  linarith

/-- **The slowest zero exists**: if a band polynomial `p₀` takes the value `c` at a point `μ₀` that
is not real, then for every small `κ > 0` the functional `Re μ - κ Im μ` has a minimum, which is
positive, on the set of all such zeros of all band polynomials. -/
theorem exists_isSlowestZero (hc : 2 < c) (hb : 0 < b) {p₀ : ℝ[X]}
    (h : IsBandPolynomial n c b p₀) {μ₀ : ℂ} (him : 0 < μ₀.im) (hμ₀ : aeval μ₀ p₀ = c) :
    ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ → ∃ p μ, IsSlowestZero n c b ⟨1, κ⟩ p μ
      ∧ 0 < ((⟨1, κ⟩ : ℂ) * μ).re := by
  have hT : 0 < b / (c - 2) := div_pos hb (by linarith)
  obtain ⟨τ₀, hτ₀, rfl⟩ := h.exists_bandOfZeros hc
  have hmem := mem_zeroPairs_of_im_pos hc hτ₀ him hμ₀
  have hre : 0 < μ₀.re := re_pos_of_mem_zeroPairs hT hmem
  obtain ⟨Y, hY, hbound⟩ := norm_le_of_mem_zeroPairs (n := n) hT hre
  -- a compact set that contains all pairs that matter
  have hcompact : IsCompact (zeroPairs n c b ∩ {q | ‖q.2‖ ≤ Y}) := by
    refine ((isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := 0) (b := b / (c - 2))).prod
      (isCompact_closedBall (0 : ℂ) Y)).of_isClosed_subset
      (isClosed_zeroPairs.inter (isClosed_le (by fun_prop) continuous_const)) fun q hq => ?_
    obtain ⟨⟨⟨h0, h1, -⟩, -⟩, h2⟩ := hq
    exact ⟨fun i _ => ⟨h0 i, h1 ▸ single_le_sum (fun j _ => h0 j) (mem_univ i)⟩,
      mem_closedBall_zero_iff.2 h2⟩
  have h₀ : (τ₀, μ₀) ∈ zeroPairs n c b ∩ {q | ‖q.2‖ ≤ Y} :=
    ⟨hmem, hbound _ hmem 0 zero_le_one (by simp)⟩
  obtain ⟨q₁, hq₁, hmin₁⟩ := hcompact.exists_isMinOn ⟨_, h₀⟩
    (f := fun q => q.2.re) (by fun_prop)
  have hx := re_pos_of_mem_zeroPairs hT hq₁.1
  refine ⟨min 1 (q₁.2.re / (2 * Y)), by positivity, fun κ hκ hκ₀ => ?_⟩
  obtain ⟨hκ1, hκ2⟩ := le_min_iff.1 hκ₀
  have hu : ∀ z : ℂ, ((⟨1, κ⟩ : ℂ) * z).re = z.re - κ * z.im := fun z => by
    rw [Complex.mul_re, one_mul]
  obtain ⟨⟨τ, μ⟩, hq, hmin⟩ := hcompact.exists_isMinOn ⟨_, h₀⟩
    (f := fun q => q.2.re - κ * q.2.im) (by fun_prop)
  have hle₀ : μ.re - κ * μ.im ≤ μ₀.re := (hmin h₀).trans
    (sub_le_self _ (mul_nonneg hκ.le him.le))
  obtain ⟨⟨hτ, hμ, h1, h2⟩, h3⟩ := hq
  have hval : aeval μ (bandOfZeros c τ) = c := by
    rw [aeval_bandOfZeros, h1]
    ring
  refine ⟨bandOfZeros c τ, μ, ⟨isBandPolynomial_bandOfZeros hc hτ, hμ, hval, fun h4 => ?_,
    fun p z hp hz hpz => ?_⟩, ?_⟩
  · rw [aeval_derivative_bandOfZeros τ h4, h2, mul_zero, neg_zero]
  · rw [hu, hu]
    obtain ⟨σ, hσ, rfl⟩ := hp.exists_bandOfZeros hc
    have h5 := mem_zeroPairs_of_im_pos hc hσ hz hpz
    rcases le_total (z.re - κ * z.im) μ₀.re with h6 | h6
    · exact hmin ⟨h5, hbound _ h5 κ hκ1 h6⟩
    · exact hle₀.trans h6
  · rw [hu]
    have h4 : q₁.2.re ≤ μ.re := hmin₁ ⟨⟨hτ, hμ, h1, h2⟩, h3⟩
    have h5 : κ * μ.im ≤ q₁.2.re / (2 * Y) * Y :=
      mul_le_mul hκ2 (((le_abs_self _).trans (Complex.abs_im_le_norm μ)).trans h3) hμ
        (by positivity)
    have h6 : q₁.2.re / (2 * Y) * Y = q₁.2.re / 2 := by field_simp
    linarith

end PhysicsMath.Mathematics

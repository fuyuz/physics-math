module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Topology.Order.IntermediateValue
public import PhysicsMath.Mathematics.RealRootedEstimates

/-!
# Real polynomials with real bands

The discriminant `p` of a periodic Jacobi matrix is a real polynomial for which all solutions of
`p z = t` with `-2 ≤ t ≤ 2` are real. The set `p⁻¹ [-2, 2]` consists of the bands, and the gaps
between them belong to the critical points of `p`, where `|p| ≥ 2`. This file has the class of these
polynomials with given `p 0 > 2` and `p' 0 < 0` and with bands on the positive axis, and describes
them by the alternation of the signs at the critical points.

Pure mathematics; no physical assumption is used.

## Main definitions
- `IsBandPolynomial n c b p`: the class, with the degree at most `n`, `p 0 = c` and `p' 0 = -b`
- `HasCriticalPoints p ξ a t`: the critical points and the signs of `p` at them

## Main results
- `isBandPolynomial_of_alternating`: **a polynomial of degree at most `m + 1` that takes values
  `≥ 2` and `≤ -2` in turn at `m + 2` points `0 = t 0 < t 1 < …` is in the class**
- `IsBandPolynomial.exists_critical`: **conversely, the critical points of such a polynomial of
  degree `m + 1` are `m` different positive numbers, at which it takes values `≤ -2` and `≥ 2` in
  turn**

## References
- P. van Moerbeke, *The spectrum of Jacobi matrices*, Invent. Math. **37**, 45 (1976)
-/

@[expose] public section

open Finset Polynomial

namespace PhysicsMath.Mathematics

/-- The real polynomials `p` of degree at most `n` with `p 0 = c` and `p' 0 = -b` for which
`p - 2` and `p + 2` have only real and positive zeros. -/
structure IsBandPolynomial (n : ℕ) (c b : ℝ) (p : ℝ[X]) : Prop where
  natDegree_le : p.natDegree ≤ n
  eval_zero : p.eval 0 = c
  eval_derivative_zero : p.derivative.eval 0 = -b
  splits_sub : (p - C 2).Splits
  splits_add : (p + C 2).Splits
  pos_of_abs_eval_eq : ∀ x, |p.eval x| = 2 → 0 < x

/-- The critical points of a polynomial `p` of degree `m + 1`: `p'` has the `m` simple zeros
`0 < ξ 0 < ξ 1 < …`, at which `p` takes values `≤ -2` and `≥ 2` in turn, and `t` is a later point
where `p` has the next sign. -/
structure HasCriticalPoints (p : ℝ[X]) {m : ℕ} (ξ : Fin m → ℝ) (a t : ℝ) : Prop where
  natDegree_eq : p.natDegree = m + 1
  strictMono : StrictMono ξ
  pos : ∀ i, 0 < ξ i
  ne_zero : a ≠ 0
  derivative_eq : p.derivative = C a * ∏ i, (X - C (ξ i))
  two_le : ∀ i : Fin m, 2 ≤ (-1) ^ ((i : ℕ) + 1) * p.eval (ξ i)
  lt_last : ∀ i, ξ i < t
  last_pos : 0 < t
  two_lt_last : 2 < (-1) ^ (m + 1) * p.eval t

variable {n m : ℕ} {c b : ℝ} {p : ℝ[X]}

/-- If `p` changes its sign `m + 1` times at `m + 2` points and has the degree at most `m + 1`,
then all its zeros are real and lie between these points. -/
theorem splits_of_alternating (hp : p.natDegree ≤ m + 1) {t : Fin (m + 2) → ℝ} (ht : StrictMono t)
    (h : ∀ i : Fin (m + 2), 0 < (-1) ^ (i : ℕ) * p.eval (t i)) :
    p.Splits ∧ ∀ x, p.eval x = 0 → t 0 < x := by
  have hr : ∀ i : Fin (m + 1), ∃ r, t i.castSucc < r ∧ r < t i.succ ∧ p.eval r = 0 := fun i => by
    have h1 := h i.castSucc
    have h2 := h i.succ
    have hlt := ht i.castSucc_lt_succ
    rw [Fin.val_succ, pow_succ] at h2
    rw [Fin.val_castSucc] at h1
    have hc : ContinuousOn (fun x => (-1) ^ (i : ℕ) * p.eval x)
      (Set.Icc (t i.castSucc) (t i.succ)) := by fun_prop
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' hlt.le hc
      (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨by linarith, h1⟩)
    exact ⟨r, hr.1, hr.2, (mul_eq_zero.1 hr0).resolve_left (pow_ne_zero _ (by norm_num))⟩
  choose r hr1 hr2 hr0 using hr
  have hmono : StrictMono r := fun i j hij => by
    refine (hr2 i).trans_le (le_trans (ht.monotone ?_) (hr1 j).le)
    exact Fin.succ_le_castSucc_iff.2 hij
  have hp0 : p ≠ 0 := by
    rintro rfl
    simpa using h 0
  have hsub : univ.image r ⊆ p.roots.toFinset := fun x hx => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact Multiset.mem_toFinset.2 ((mem_roots hp0).2 (hr0 i))
  have hcard : (univ.image r).card = m + 1 := by
    rw [card_image_of_injective _ hmono.injective, card_univ, Fintype.card_fin]
  have h1 := card_le_card hsub
  have h2 := p.roots.toFinset_card_le
  have h3 := p.card_roots'
  refine ⟨splits_iff_card_roots.2 (by omega), fun x hx => ?_⟩
  have h4 := eq_of_subset_of_card_le hsub (by omega)
  have h5 : x ∈ univ.image r := h4 ▸ Multiset.mem_toFinset.2 ((mem_roots hp0).2 hx)
  obtain ⟨i, -, rfl⟩ := mem_image.1 h5
  exact (ht.monotone (Fin.zero_le _)).trans_lt (hr1 i)

/-- The bands stay away from every point that is not on the positive axis. -/
theorem pow_mul_le_norm_sub_of_alternating (hp : p.natDegree ≤ m + 1) {t : Fin (m + 2) → ℝ}
    (ht : StrictMono t) (ht0 : t 0 = 0) (hp0 : 2 < p.eval 0)
    (h : ∀ i : Fin (m + 2), 2 ≤ (-1) ^ (i : ℕ) * p.eval (t i)) {w : ℂ} {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) (hδ : ∀ r : ℝ, 0 < r → δ * r ≤ ‖w - r‖) {s : ℝ} (hs : s ∈ Set.Icc (-2 : ℝ) 2) :
    δ ^ (m + 1) * (p.eval 0 - s) ≤ ‖aeval w p - s‖ := by
  have hclosed : IsClosed {s : ℝ | δ ^ (m + 1) * (p.eval 0 - s) ≤ ‖aeval w p - (s : ℂ)‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine hclosed.closure_subset_iff.2 (fun s hs => ?_)
    (by rw [closure_Ioo (by norm_num : (-2 : ℝ) ≠ 2)]; exact hs)
  have hd : (p - C s).natDegree ≤ m + 1 := by rwa [natDegree_sub_C]
  obtain ⟨h2, h3⟩ := splits_of_alternating hd ht fun i => by
    have h4 := h i
    rw [eval_sub, eval_C]
    obtain ⟨hs1, hs2⟩ := hs
    rcases neg_one_pow_eq_or ℝ (i : ℕ) with h5 | h5 <;> rw [h5] at h4 ⊢ <;> linarith
  rw [ht0] at h3
  have h4 := pow_mul_abs_eval_zero_le h2 h3 hd h0 h1 hδ
  have h5 : 0 < p.eval 0 - s := by linarith [hs.2]
  rw [eval_sub, eval_C, abs_of_pos h5] at h4
  simpa using h4

/-- **The criterion**: a polynomial of degree at most `m + 1` that takes values `≥ 2` and `≤ -2` in
turn at `m + 2` points, beginning with `0`, has only real bands on the positive axis. -/
theorem isBandPolynomial_of_alternating (hp : p.natDegree ≤ m + 1) (hm : m + 1 ≤ n)
    (hc : 2 < c) (h0 : p.eval 0 = c) (hb : p.derivative.eval 0 = -b) {t : Fin (m + 2) → ℝ}
    (ht : StrictMono t) (ht0 : t 0 = 0)
    (h : ∀ i : Fin (m + 2), 2 ≤ (-1) ^ (i : ℕ) * p.eval (t i)) :
    IsBandPolynomial n c b p := by
  have key := fun {w : ℂ} {δ : ℝ} => pow_mul_le_norm_sub_of_alternating (w := w) (δ := δ) hp ht ht0
    (h0 ▸ hc) h
  rw [h0] at key
  have him : ∀ s ∈ Set.Icc (-2 : ℝ) 2, ∀ w : ℂ, aeval w p = s → w.im = 0 := fun s hs w hw => by
    by_contra h1
    have h2 : w ≠ 0 := fun h2 => h1 (by rw [h2, Complex.zero_im])
    have h3 := key (div_nonneg (abs_nonneg w.im) (norm_nonneg w))
      (div_le_one_of_le₀ (Complex.abs_im_le_norm w) (norm_nonneg w))
      (fun r hr => abs_im_div_norm_mul_le w hr.le) hs
    rw [hw, sub_self, norm_zero] at h3
    have h4 : 0 < |w.im| / ‖w‖ := div_pos (abs_pos.2 h1) (norm_pos_iff.2 h2)
    exact h3.not_gt (mul_pos (pow_pos h4 _) (by linarith [hs.2]))
  refine ⟨hp.trans hm, h0, hb, splits_of_im_eq_zero fun w hw => him 2 (by norm_num) w ?_,
    splits_of_im_eq_zero fun w hw => him (-2) (by norm_num) w ?_, fun x hx => ?_⟩
  · simpa [sub_eq_zero] using hw
  · simpa [add_eq_zero_iff_eq_neg] using hw
  · by_contra h1
    have hs : p.eval x ∈ Set.Icc (-2 : ℝ) 2 := by
      rw [Set.mem_Icc, ← abs_le, hx]
    have h3 := key (w := x) zero_le_one le_rfl (fun r hr => by
      rw [one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
        abs_of_pos (by linarith)]
      linarith) hs
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval,
      Complex.coe_algebraMap, sub_self, norm_zero, one_pow, one_mul] at h3
    linarith [hs.2]

/-- The sign of the product of the differences of ordered numbers. -/
theorem zero_lt_prod_sub_of_strictMono {ξ : Fin m → ℝ} (hξ : StrictMono ξ) (i : Fin m) :
    0 < (-1) ^ (m + i + 1) * ∏ l ∈ univ.erase i, (ξ i - ξ l) := by
  have h1 : univ.erase i = Iio i ∪ Ioi i := by
    ext l
    simp [lt_or_lt_iff_ne]
  have h2 : Disjoint (Iio i) (Ioi i) := disjoint_left.2 fun l h3 h4 =>
    (mem_Iio.1 h3).not_gt (mem_Ioi.1 h4)
  have h3 : 0 < ∏ l ∈ Ioi i, (-1 * (ξ i - ξ l)) := prod_pos fun l hl => by
    linarith [hξ (mem_Ioi.1 hl)]
  have h4 : 0 < ∏ l ∈ Iio i, (ξ i - ξ l) := prod_pos fun l hl => by
    linarith [hξ (mem_Iio.1 hl)]
  rw [prod_mul_distrib, prod_const, Fin.card_Ioi] at h3
  have h5 : (-1 : ℝ) ^ (m + i + 1) = (-1) ^ (m - 1 - i) := by
    have : m + i + 1 = (m - 1 - i) + 2 * (i + 1) := by omega
    rw [this, pow_add, pow_mul]
    norm_num
  rw [h1, prod_union h2, h5]
  calc 0 < (∏ l ∈ Iio i, (ξ i - ξ l)) * ((-1) ^ (m - 1 - (i : ℕ)) * ∏ l ∈ Ioi i, (ξ i - ξ l)) :=
        mul_pos h4 h3
    _ = _ := by ring

/-- One critical point as a factor of the derivative. -/
theorem derivative_eq_sub_mul {ξ : Fin m → ℝ} {a : ℝ}
    (h : p.derivative = C a * ∏ i, (X - C (ξ i))) (i : Fin m) :
    p.derivative = (X - C (ξ i)) * (C a * ∏ l ∈ univ.erase i, (X - C (ξ l))) := by
  rw [h, ← mul_prod_erase univ _ (mem_univ i)]
  ring

/-- The second derivative at a critical point. -/
theorem eval_derivative_derivative {ξ : Fin m → ℝ} {a : ℝ}
    (h : p.derivative = C a * ∏ i, (X - C (ξ i))) (i : Fin m) :
    p.derivative.derivative.eval (ξ i) = a * ∏ l ∈ univ.erase i, (ξ i - ξ l) := by
  rw [derivative_eq_sub_mul h i, derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul,
    eval_mul, eval_sub, eval_X, eval_C, eval_C, sub_self, zero_mul, add_zero, eval_prod]
  simp only [eval_sub, eval_X, eval_C]

/-- The `ξ i` are zeros of `p'`. -/
theorem HasCriticalPoints.eval_derivative {ξ : Fin m → ℝ} {a t : ℝ}
    (h : HasCriticalPoints p ξ a t) (i : Fin m) : p.derivative.eval (ξ i) = 0 := by
  rw [derivative_eq_sub_mul h.derivative_eq i]
  simp

/-- There are no other zeros of `p'`. -/
theorem HasCriticalPoints.exists_eq {ξ : Fin m → ℝ} {a t : ℝ} (h : HasCriticalPoints p ξ a t)
    {x : ℝ} (hx : p.derivative.eval x = 0) : ∃ j, x = ξ j := by
  rw [h.derivative_eq, eval_mul, eval_C, eval_prod] at hx
  obtain ⟨j, -, hj⟩ := prod_eq_zero_iff.1 ((mul_eq_zero.1 hx).resolve_left h.ne_zero)
  exact ⟨j, by simpa [sub_eq_zero] using hj⟩

namespace IsBandPolynomial

/-- The degree is not zero. -/
theorem natDegree_ne_zero (h : IsBandPolynomial n c b p) (hb : 0 < b) : p.natDegree ≠ 0 :=
  fun h0 => by
    have h1 := h.eval_derivative_zero
    rw [eq_C_of_natDegree_eq_zero h0, derivative_C, Polynomial.eval_zero] at h1
    linarith

/-- **At a critical point `|p| ≥ 2`**, and `p''` has the opposite sign of `p`. -/
theorem two_le_abs_eval (h : IsBandPolynomial n c b p) (hb : 0 < b) {x : ℝ}
    (hx : p.derivative.eval x = 0) :
    2 ≤ |p.eval x| ∧ p.eval x * p.derivative.derivative.eval x < 0 := by
  have hd := h.natDegree_ne_zero hb
  have h1 : p.eval x - 2 ≠ 0 → (p.eval x - 2) * p.derivative.derivative.eval x < 0 := fun h0 => by
    have := mul_derivative_derivative_lt_sq h.splits_sub (by rwa [natDegree_sub_C]) (x := x)
      (by simpa using h0)
    simpa [hx] using this
  have h2 : p.eval x + 2 ≠ 0 → (p.eval x + 2) * p.derivative.derivative.eval x < 0 := fun h0 => by
    have := mul_derivative_derivative_lt_sq h.splits_add (by rwa [natDegree_add_C]) (x := x)
      (by simpa using h0)
    simpa [hx] using this
  set y := p.eval x
  set z := p.derivative.derivative.eval x
  have h3 : 2 ≤ |y| := by
    by_contra! h3
    obtain ⟨h4, h5⟩ := abs_lt.1 h3
    have h6 := h1 (by linarith)
    have h7 := h2 (by linarith)
    have h8 : 0 < z := pos_of_mul_neg_right h6 (by linarith)
    exact h7.not_gt (mul_pos (by linarith) h8)
  refine ⟨h3, ?_⟩
  rcases le_abs.1 h3 with h4 | h4
  · have h5 := h2 (by linarith)
    exact mul_neg_of_pos_of_neg (by linarith) (neg_of_mul_neg_right h5 (by linarith))
  · have h5 := h1 (by linarith)
    exact mul_neg_of_neg_of_pos (by linarith) (pos_of_mul_neg_right h5 (by linarith))

/-- There are no critical points on the negative axis. -/
theorem pos_of_derivative_eq_zero (h : IsBandPolynomial n c b p) (hb : 0 < b) {x : ℝ}
    (hx : p.derivative.eval x = 0) : 0 < x := by
  by_contra! h0
  have hpos : ∀ r ∈ (p - C 2).roots, 0 < r := fun r hr => by
    have h1 := isRoot_of_mem_roots hr
    rw [IsRoot, eval_sub, eval_C, sub_eq_zero] at h1
    exact h.pos_of_abs_eval_eq r (by rw [h1, abs_two])
  have hx0 : (p - C 2).eval x ≠ 0 := fun h1 => h0.not_gt (h.pos_of_abs_eval_eq x (by
    rw [eval_sub, eval_C, sub_eq_zero] at h1
    rw [h1, abs_two]))
  have h1 := h.splits_sub.eval_derivative_eq_eval_mul_sum hx0
  rw [derivative_sub, derivative_C, sub_zero, hx] at h1
  have hne := h.splits_sub.roots_ne_zero (by rw [natDegree_sub_C]; exact h.natDegree_ne_zero hb)
  have h2 : ((p - C 2).roots.map fun z => 1 / (x - z)).sum
      < ((p - C 2).roots.map fun _ => (0 : ℝ)).sum :=
    Multiset.sum_lt_sum_of_nonempty hne fun z hz =>
      one_div_neg.2 (by linarith [hpos z hz])
  rw [(mul_eq_zero.1 h1.symm).resolve_left hx0] at h2
  simp at h2

/-- The zeros of `p'` are simple, and there are `natDegree p - 1` of them. -/
theorem exists_derivative_eq (h : IsBandPolynomial n c b p) (hb : 0 < b) :
    ∃ (m : ℕ) (ξ : Fin m → ℝ), p.natDegree = m + 1 ∧ StrictMono ξ
      ∧ p.derivative = C p.derivative.leadingCoeff * ∏ i, (X - C (ξ i)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (h.natDegree_ne_zero hb)
  have hs : p.derivative.Splits := by simpa using h.splits_sub.derivative
  have hp0 : p.derivative ≠ 0 := fun h0 => by
    have h1 := h.eval_derivative_zero
    rw [h0, Polynomial.eval_zero] at h1
    linarith
  have hnodup : p.derivative.roots.Nodup := Multiset.nodup_iff_count_le_one.2 fun x => by
    rw [count_roots]
    by_contra! h1
    obtain ⟨h2, h3⟩ := (one_lt_rootMultiplicity_iff_isRoot hp0).1 h1
    have h4 := (h.two_le_abs_eval hb h2).2
    rw [IsRoot] at h3
    rw [h3, mul_zero] at h4
    exact h4.false
  have hcard : p.derivative.roots.toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hs.natDegree_eq_card_roots, natDegree_derivative,
      hm, Nat.succ_sub_one]
  obtain ⟨ξ, hmono, himage⟩ : ∃ ξ : Fin m → ℝ, StrictMono ξ
      ∧ univ.image ξ = p.derivative.roots.toFinset := by
    refine ⟨fun i => p.derivative.roots.toFinset.orderEmbOfFin hcard i,
      (p.derivative.roots.toFinset.orderEmbOfFin hcard).strictMono, ?_⟩
    rw [← coe_inj, coe_image, coe_univ, Set.image_univ]
    exact range_orderEmbOfFin _ hcard
  refine ⟨m, ξ, hm, hmono, ?_⟩
  conv_lhs => rw [hs.eq_prod_roots]
  congr 1
  rw [← prod_image (f := fun x => X - C x) fun i _ j _ hij => hmono.injective hij, himage,
    Finset.prod, Multiset.toFinset_val, hnodup.dedup]

/-- **The critical points.** A polynomial of the class has the degree `m + 1`, where `m` is the
number of its critical points. These are positive, different from each other, and `p` takes values
`≤ -2` and `≥ 2` in turn at them, and at a later point. -/
theorem exists_critical (h : IsBandPolynomial n c b p) (hb : 0 < b) :
    ∃ (m : ℕ) (ξ : Fin m → ℝ) (a t : ℝ), HasCriticalPoints p ξ a t := by
  obtain ⟨m, ξ, hm, hmono, hprod⟩ := h.exists_derivative_eq hb
  have hroot : ∀ i, p.derivative.eval (ξ i) = 0 := fun i => by
    rw [hprod, eval_mul, eval_prod, prod_eq_zero (mem_univ i) (by simp), mul_zero]
  have hpos : ∀ i, 0 < ξ i := fun i => h.pos_of_derivative_eq_zero hb (hroot i)
  set a := p.derivative.leadingCoeff with ha
  have hsign : 0 < (-1) ^ (m + 1) * a := by
    have h1 := h.eval_derivative_zero
    rw [hprod, eval_mul, eval_C, eval_prod] at h1
    simp only [eval_sub, eval_X, eval_C, zero_sub] at h1
    rw [prod_neg, card_univ, Fintype.card_fin] at h1
    have h2 : 0 < ∏ i, ξ i := prod_pos fun i _ => hpos i
    refine pos_of_mul_pos_left ?_ h2.le
    rw [pow_succ]
    linear_combination hb + h1
  have ha0 : a ≠ 0 := right_ne_zero_of_mul hsign.ne'
  have htwo : ∀ i : Fin m, 2 ≤ (-1) ^ ((i : ℕ) + 1) * p.eval (ξ i) := fun i => by
    obtain ⟨h1, h2⟩ := h.two_le_abs_eval hb (hroot i)
    rw [eval_derivative_derivative hprod] at h2
    have h3 := mul_pos hsign (zero_lt_prod_sub_of_strictMono hmono i)
    have h4 : (-1 : ℝ) ^ (m + 1) * (-1) ^ (m + i + 1) = (-1) ^ (i : ℕ) := by
      rw [← pow_add, show m + 1 + (m + i + 1) = i + 2 * (m + 1) by ring, pow_add, pow_mul]
      norm_num
    have h5 : 0 < (-1) ^ (i : ℕ) * (a * ∏ l ∈ univ.erase i, (ξ i - ξ l)) := by
      rw [← h4]
      linear_combination h3
    rw [pow_succ]
    rcases neg_one_pow_eq_or ℝ (i : ℕ) with h6 | h6 <;> rw [h6] at h5 ⊢
    · rw [one_mul] at h5
      have := neg_of_mul_neg_left h2 h5.le
      rw [abs_of_neg this] at h1
      linarith
    · have := pos_of_mul_neg_left h2 (by linarith)
      rw [abs_of_pos this] at h1
      linarith
  have hlead : p.leadingCoeff * (m + 1) = a := by
    rw [ha, leadingCoeff, leadingCoeff, natDegree_derivative, hm, Nat.succ_sub_one,
      coeff_derivative]
  have h1 : 0 ≤ (C ((-1) ^ (m + 1)) * p).leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C]
    refine nonneg_of_mul_nonneg_left (b := (m : ℝ) + 1) ?_ (by positivity)
    rw [mul_assoc, hlead]
    exact hsign.le
  have h2 : 0 < (C ((-1) ^ (m + 1)) * p).degree := by
    rw [degree_C_mul (pow_ne_zero _ (by norm_num)), ← natDegree_pos_iff_degree_pos, hm]
    exact Nat.succ_pos m
  have h3 := (C ((-1) ^ (m + 1)) * p).tendsto_atTop_of_leadingCoeff_nonneg h2 h1
  obtain ⟨t, h4, h5, h6⟩ := ((h3.eventually_gt_atTop 2).and ((Filter.eventually_gt_atTop 0).and
    (Filter.eventually_all.2 fun i => Filter.eventually_gt_atTop (ξ i)))).exists
  exact ⟨m, ξ, a, t, hm, hmono, hpos, ha0, hprod, htwo, h6, h5, by simpa using h4⟩

end IsBandPolynomial

end PhysicsMath.Mathematics

module

public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
public import PhysicsMath.Mathematics.RealRootedEstimates
public import PhysicsMath.Mathematics.ZonalConvolution

/-!
# Polynomials with real zeros at most `-1`

The real polynomials whose complex zeros are all real and at most `-1`, and which are positive at
`1`. They are closed under products and derivatives. Their zonal convolutions are positive on
`[-1, ∞)` for every `δ > 0`. Pure mathematics; no physical assumption is used.

## Main definitions
- `ZerosLeNegOne f`: the class

## Main results
- `ZerosLeNegOne.of_aeval_ne_zero`, `ZerosLeNegOne.aeval_ne_zero`: the class by its complex zeros
- `ZerosLeNegOne.mul`, `ZerosLeNegOne.derivative`
- `ZerosLeNegOne.eval_zonalConv_pos`: convolutions are positive on `[-1, ∞)`
-/

@[expose] public section

open Polynomial Finset

namespace PhysicsMath.Mathematics

/-- All zeros of the real polynomial `f` are real and at most `-1`, and `f` is positive on the
right of them. -/
structure ZerosLeNegOne (f : ℝ[X]) : Prop where
  /-- All zeros are real. -/
  splits : f.Splits
  /-- All zeros are at most `-1`. -/
  le_neg_one : ∀ r ∈ f.roots, r ≤ -1
  /-- The sign of `f`. -/
  leadingCoeff_pos : 0 < f.leadingCoeff

namespace ZerosLeNegOne

variable {f g : ℝ[X]}

theorem ne_zero (hf : ZerosLeNegOne f) : f ≠ 0 :=
  leadingCoeff_ne_zero.1 hf.leadingCoeff_pos.ne'

/-- The factorization `f = a ∏ (X + x)` with `a > 0` and all `x ≥ 1`. -/
theorem exists_eq_prod (hf : ZerosLeNegOne f) : ∃ x : Multiset ℝ, (∀ r ∈ x, 1 ≤ r) ∧
    x.card = f.natDegree ∧ f = f.leadingCoeff • (x.map fun r => X + C r).prod := by
  refine ⟨f.roots.map Neg.neg, fun r hr => ?_, ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hr
    linarith [hf.le_neg_one s hs]
  · rw [Multiset.card_map, hf.splits.natDegree_eq_card_roots]
  · conv_lhs => rw [hf.splits.eq_prod_roots]
    rw [Multiset.map_map, smul_eq_C_mul]
    simp [sub_eq_add_neg]

theorem smul_prod {a : ℝ} (ha : 0 < a) {x : Multiset ℝ} (hx : ∀ r ∈ x, 1 ≤ r) :
    ZerosLeNegOne (a • (x.map fun r => X + C r).prod) := by
  have h : (x.map fun r => X + C r).prod = ((x.map Neg.neg).map fun r => X - C r).prod := by
    rw [Multiset.map_map]
    simp [sub_eq_add_neg]
  have hm : (x.map fun r : ℝ => X + C r).prod.Monic :=
    monic_multiset_prod_of_monic _ _ fun r _ => monic_X_add_C r
  refine ⟨?_, fun r hr => ?_, ?_⟩
  · rw [smul_eq_C_mul]
    refine (Splits.C a).mul (Splits.multisetProd fun p hp => ?_)
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hp
    exact Splits.X_add_C r
  · rw [smul_eq_C_mul, roots_C_mul _ ha.ne', h, roots_multiset_prod_X_sub_C] at hr
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hr
    linarith [hx s hs]
  · rw [smul_eq_C_mul, leadingCoeff_mul, hm.leadingCoeff, leadingCoeff_C, mul_one]
    exact ha

/-- There are no complex zeros outside `(-∞, -1]`. -/
theorem aeval_ne_zero (hf : ZerosLeNegOne f) {t : ℂ} (ht : ¬(t.im = 0 ∧ t.re ≤ -1)) :
    aeval t f ≠ 0 := by
  obtain ⟨x, hx, -, h⟩ := hf.exists_eq_prod
  rw [h, map_smul, Complex.real_smul]
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 hf.leadingCoeff_pos.ne') fun h0 => ?_
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at h0
  obtain ⟨r, hr, h1⟩ := Multiset.mem_map.1 h0
  simp only [Function.comp_apply, map_add, aeval_X, aeval_C, Complex.coe_algebraMap] at h1
  have h2 : t = ((-r : ℝ) : ℂ) := by rw [Complex.ofReal_neg]; linear_combination h1
  exact ht ⟨by rw [h2, Complex.ofReal_im], by rw [h2, Complex.ofReal_re]; linarith [hx r hr]⟩

/-- The polynomial is positive on `(-1, ∞)`. -/
theorem eval_pos (hf : ZerosLeNegOne f) {t : ℝ} (ht : -1 < t) : 0 < f.eval t := by
  obtain ⟨x, hx, -, h⟩ := hf.exists_eq_prod
  rw [h, eval_smul, smul_eq_mul]
  refine mul_pos hf.leadingCoeff_pos ?_
  rw [eval_multiset_prod, Multiset.map_map]
  refine Multiset.prod_pos fun a ha => ?_
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 ha
  simp only [Function.comp_apply, eval_add, eval_X, eval_C]
  linarith [hx r hr]

/-- A polynomial without a complex zero outside `(-∞, -1]` belongs to the class if it is positive
at `1`. -/
theorem of_aeval_ne_zero (h : ∀ t : ℂ, ¬(t.im = 0 ∧ t.re ≤ -1) → aeval t f ≠ 0)
    (h1 : 0 < f.eval 1) : ZerosLeNegOne f := by
  have hs : f.Splits := splits_of_im_eq_zero fun w hw => by
    by_contra h2
    exact h w (fun h3 => h2 h3.1) hw
  have hr : ∀ r ∈ f.roots, r ≤ -1 := fun r hr => by
    by_contra h2
    refine h r (fun h3 => h2 (by simpa using h3.2)) ?_
    have h4 : f.eval r = 0 := isRoot_of_mem_roots hr
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval, h4, map_zero]
  refine ⟨hs, hr, ?_⟩
  rw [hs.eq_prod_roots, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map] at h1
  refine pos_of_mul_pos_left h1 (Multiset.prod_nonneg fun a ha => ?_)
  obtain ⟨r, hr', rfl⟩ := Multiset.mem_map.1 ha
  simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
  linarith [hr r hr']

theorem const {a : ℝ} (ha : 0 < a) : ZerosLeNegOne (C a) := by
  simpa [smul_eq_C_mul] using smul_prod ha (x := 0) (by simp)

theorem one : ZerosLeNegOne 1 := by simpa using const one_pos

theorem X_add_C {a : ℝ} (ha : 1 ≤ a) : ZerosLeNegOne (X + C a) := by
  simpa using smul_prod one_pos (x := {a}) (by simpa using ha)

theorem mul (hf : ZerosLeNegOne f) (hg : ZerosLeNegOne g) : ZerosLeNegOne (f * g) :=
  of_aeval_ne_zero (fun t ht => by
    rw [map_mul]
    exact mul_ne_zero (hf.aeval_ne_zero ht) (hg.aeval_ne_zero ht))
    (by rw [eval_mul]; exact mul_pos (hf.eval_pos (by norm_num)) (hg.eval_pos (by norm_num)))

theorem pow (hf : ZerosLeNegOne f) (n : ℕ) : ZerosLeNegOne (f ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem smul (hf : ZerosLeNegOne f) {a : ℝ} (ha : 0 < a) : ZerosLeNegOne (a • f) := by
  rw [smul_eq_C_mul]
  exact (const ha).mul hf

/-- The derivative of a polynomial of the class that is not constant is in the class (Rolle). -/
theorem derivative (hf : ZerosLeNegOne f) (hd : f.natDegree ≠ 0) :
    ZerosLeNegOne (derivative f) := by
  have hlc : 0 < (Polynomial.derivative f).leadingCoeff := by
    rw [leadingCoeff_derivative]
    exact mul_pos hf.leadingCoeff_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd))
  refine ⟨hf.splits.derivative, fun r hr => ?_, hlc⟩
  by_contra h
  rw [not_le] at h
  have h1 := hf.eval_pos h
  have h2 := hf.splits.eval_derivative_eq_eval_mul_sum h1.ne'
  have h3 : 0 < (f.roots.map fun z => 1 / (r - z)).sum := by
    have h4 : f.roots ≠ 0 := by
      rw [← Multiset.card_pos, ← hf.splits.natDegree_eq_card_roots]
      exact Nat.pos_of_ne_zero hd
    refine Multiset.sum_induction_nonempty (fun a : ℝ => 0 < a) (fun _ _ => add_pos)
      (by simpa using h4) fun a ha => ?_
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 ha
    exact one_div_pos.2 (by linarith [hf.le_neg_one s hs])
  have h5 : (Polynomial.derivative f).eval r = 0 := isRoot_of_mem_roots hr
  rw [h5] at h2
  exact (mul_pos h1 h3).ne h2

/-- **Convolutions are positive on `[-1, ∞)`**, for every `δ > 0`. -/
theorem eval_zonalConv_pos {δ : ℝ} (hδ : 0 < δ) (hf : ZerosLeNegOne f) (hg : ZerosLeNegOne g)
    {t : ℝ} (ht : -1 ≤ t) : 0 < (zonalConv δ f g).eval t := by
  set p : Multiset ℝ → ℝ[X] := fun x => (x.map fun r => X + C r).prod with hp
  have hcons : ∀ (r : ℝ) (x : Multiset ℝ) (m : ℕ), p (r ::ₘ x) * (1 + X) ^ m
      = p x * (1 + X) ^ (m + 1) + (r - 1) • (p x * (1 + X) ^ m) := fun r x m => by
    simp only [hp, Multiset.map_cons, Multiset.prod_cons]
    rw [smul_eq_C_mul, C_sub, C_1]
    ring
  have key : ∀ x y : Multiset ℝ, (∀ r ∈ x, 1 ≤ r) → (∀ r ∈ y, 1 ≤ r) → ∀ m n : ℕ,
      0 < (zonalConv δ (p x * (1 + X) ^ m) (p y * (1 + X) ^ n)).eval t := by
    intro x y hx hy
    induction x using Multiset.induction_on with
    | empty =>
      induction y using Multiset.induction_on with
      | empty =>
        intro m n
        have h1 : 0 ≤ 1 + t := by linarith
        simp only [hp, Multiset.map_zero, Multiset.prod_zero, one_mul, zonalConv_pow_pow,
          eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X]
        refine sum_pos' (fun k _ => mul_nonneg (zonalCoeff_nonneg hδ m n k) (pow_nonneg h1 k))
          ⟨0, by simp, ?_⟩
        rw [pow_zero, mul_one]
        exact zonalCoeff_zero_pos hδ m n
      | cons r y ih =>
        intro m n
        have h := ih (fun s hs => hy s (Multiset.mem_cons_of_mem hs))
        rw [hcons, map_add, map_smul, eval_add, eval_smul, smul_eq_mul]
        exact add_pos_of_pos_of_nonneg (h m (n + 1)) (mul_nonneg
          (sub_nonneg.2 (hy r (Multiset.mem_cons_self r y))) (h m n).le)
    | cons r x ih =>
      intro m n
      have h := ih (fun s hs => hx s (Multiset.mem_cons_of_mem hs))
      rw [hcons, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, eval_add,
        eval_smul, smul_eq_mul]
      exact add_pos_of_pos_of_nonneg (h (m + 1) n) (mul_nonneg
        (sub_nonneg.2 (hx r (Multiset.mem_cons_self r x))) (h m n).le)
  obtain ⟨x, hx, -, h1⟩ := hf.exists_eq_prod
  obtain ⟨y, hy, -, h2⟩ := hg.exists_eq_prod
  have h3 := key x y hx hy 0 0
  simp only [pow_zero, mul_one] at h3
  rw [h1, h2, map_smul, map_smul, LinearMap.smul_apply, eval_smul, eval_smul, smul_eq_mul,
    smul_eq_mul]
  exact mul_pos hg.leadingCoeff_pos (mul_pos hf.leadingCoeff_pos h3)

/-- To show that the convolution preserves the class, it suffices to treat the products
`∏ (X + x)` with `x ≥ 1`. -/
theorem zonalConv_of_prod {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x y : Multiset ℝ, (∀ r ∈ x, 1 ≤ r) → (∀ r ∈ y, 1 ≤ r) → ∀ t : ℂ,
      ¬(t.im = 0 ∧ t.re ≤ -1) → aeval t (zonalConv δ (x.map fun r => X + C r).prod
        (y.map fun r => X + C r).prod) ≠ 0)
    (hf : ZerosLeNegOne f) (hg : ZerosLeNegOne g) : ZerosLeNegOne (zonalConv δ f g) := by
  refine of_aeval_ne_zero (fun t ht => ?_) (hf.eval_zonalConv_pos hδ hg (by norm_num))
  obtain ⟨x, hx, -, h1⟩ := hf.exists_eq_prod
  obtain ⟨y, hy, -, h2⟩ := hg.exists_eq_prod
  rw [h1, h2, map_smul, LinearMap.map_smul₂, map_smul, map_smul, Complex.real_smul,
    Complex.real_smul]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hg.leadingCoeff_pos.ne')
    (mul_ne_zero (Complex.ofReal_ne_zero.2 hf.leadingCoeff_pos.ne') (h x y hx hy t ht))

end ZerosLeNegOne

end PhysicsMath.Mathematics

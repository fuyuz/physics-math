module

public import PhysicsMath.Mathematics.BandPolynomialVariation
public import PhysicsMath.Mathematics.PoleDisplacement

/-!
# Opening and closing the gaps of a band polynomial

Let `ξ j` be a critical point of a band polynomial `p` (`BandPolynomial.lean`) and
`q = p' / (z - ξ j)`. The polynomials `p ∓ ε z² q` have the same values as `p` at the other critical
points and the same `p 0` and `p' 0`. With the upper sign the gap at `ξ j` becomes larger, which is
always possible. With the lower sign it becomes smaller, which is possible if `|p (ξ j)| > 2`.

If `ξ j` is the last critical point, the path `p - ε z² q` can be corrected at the order `ε²` such
that the other gaps do not close to this order. This is needed if the effect of the first order
vanishes.

Pure mathematics; no physical assumption is used.

## Main definitions
- `gapDirection ξ a j`: the polynomial `z² q`
- `gapCorrection s x a ρ`: the polynomial with given values at the other critical points

## Main results
- `eventually_open_gap`, `eventually_close_gap`: **the gaps can be opened and closed**
- `eventually_open_last_gap`: the corrected path
- `aeval_derivative_prod`, `aeval_gapCorrection`: the values at a complex point
-/

@[expose] public section

open Filter Finset Polynomial
open scoped Topology

namespace PhysicsMath.Mathematics

variable {n m : ℕ} {c b : ℝ} {p : ℝ[X]} {u μ : ℂ}

/-- The derivative of a product of linear factors at a complex point. -/
theorem aeval_derivative_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) (a : ℝ)
    (h : ∀ i ∈ s, μ - x i ≠ 0) :
    aeval μ (C a * ∏ i ∈ s, (X - C (x i))).derivative
      = aeval μ (C a * ∏ i ∈ s, (X - C (x i))) * ∑ i ∈ s, 1 / (μ - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := ih fun l hl => h l (mem_insert_of_mem hl)
    have h2 := h i (mem_insert_self i s)
    have e : C a * ∏ i ∈ insert i s, (X - C (x i))
        = (X - C (x i)) * (C a * ∏ i ∈ s, (X - C (x i))) := by
      rw [prod_insert hi]
      ring
    rw [e, derivative_mul, derivative_X_sub_C, one_mul, map_add, map_mul _ (X - C (x i)),
      map_mul _ (X - C (x i)), h1, sum_insert hi]
    have e1 : aeval μ (X - C (x i)) = μ - x i := by simp
    rw [e1]
    field_simp

/-- The correction at the critical points `x i`, `i ∈ s`, with the weights `ρ i`. -/
noncomputable def gapCorrection {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) (a : ℝ)
    (ρ : ι → ℝ) : ℝ[X] := ∑ i ∈ s, C (ρ i) * (C a * ∏ l ∈ s.erase i, (X - C (x l)))

theorem aeval_gapCorrection {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) (a : ℝ)
    (ρ : ι → ℝ) (h : ∀ i ∈ s, μ - x i ≠ 0) :
    aeval μ (gapCorrection s x a ρ)
      = aeval μ (C a * ∏ i ∈ s, (X - C (x i))) * ∑ i ∈ s, (ρ i : ℂ) / (μ - x i) := by
  rw [gapCorrection, map_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h1 := h i hi
  rw [← mul_prod_erase s _ hi]
  have e1 : aeval μ (X - C (x i)) = μ - x i := by simp
  simp only [map_mul, e1, aeval_C, Complex.coe_algebraMap]
  field_simp

theorem eval_gapCorrection {ι : Type*} [DecidableEq ι] {s : Finset ι} (x : ι → ℝ) (a : ℝ)
    (ρ : ι → ℝ) {i : ι} (hi : i ∈ s) :
    (gapCorrection s x a ρ).eval (x i) = ρ i * (a * ∏ l ∈ s.erase i, (x i - x l)) := by
  rw [gapCorrection, eval_finsetSum, sum_eq_single_of_mem i hi fun l _ hl => ?_]
  · simp [eval_prod]
  · rw [eval_mul, eval_mul, eval_prod, prod_eq_zero (mem_erase.2 ⟨hl.symm, hi⟩) (by simp),
      mul_zero, mul_zero]

theorem natDegree_const_mul_prod_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (a : ℝ) :
    (C a * ∏ i ∈ s, (X - C (x i))).natDegree ≤ s.card := by
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  simp

theorem natDegree_gapCorrection_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) (a : ℝ)
    (ρ : ι → ℝ) : (gapCorrection s x a ρ).natDegree ≤ s.card :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_le _ _).trans
    ((natDegree_const_mul_prod_le _ _ _).trans (card_le_card (erase_subset _ _)))

/-- `z² q` with `q = p' / (z - ξ j)`: the direction in which only the critical value at `ξ j`
changes. -/
noncomputable def gapDirection (ξ : Fin m → ℝ) (a : ℝ) (j : Fin m) : ℝ[X] :=
  X ^ 2 * (C a * ∏ l ∈ univ.erase j, (X - C (ξ l)))

theorem natDegree_X_sq_mul_le {g : ℝ[X]} {j : Fin m} (hg : g.natDegree ≤ (univ.erase j).card) :
    (X ^ 2 * g).natDegree ≤ m + 1 := by
  refine natDegree_mul_le.trans ?_
  rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin] at hg
  have := j.pos
  rw [natDegree_X_pow]
  omega

theorem eval_gapDirection (ξ : Fin m → ℝ) (a : ℝ) (j : Fin m) :
    (gapDirection ξ a j).eval (ξ j) = ξ j ^ 2 * (a * ∏ l ∈ univ.erase j, (ξ j - ξ l)) := by
  simp [gapDirection, eval_prod]

theorem eval_gapDirection_of_ne (ξ : Fin m → ℝ) (a : ℝ) {i j : Fin m} (hij : i ≠ j) :
    (gapDirection ξ a j).eval (ξ i) = 0 := by
  rw [gapDirection, eval_mul, eval_mul, eval_prod, prod_eq_zero (mem_erase.2 ⟨hij, mem_univ i⟩)
    (by simp), mul_zero, mul_zero]

/-- The polynomials `X² g` do not change `p 0` and `p' 0`. -/
theorem eval_X_sq_mul (g : ℝ[X]) :
    (X ^ 2 * g).eval 0 = 0 ∧ (X ^ 2 * g).derivative.eval 0 = 0 := by
  simp [derivative_mul]

/-- The sign of the second derivative at the critical points. -/
theorem HasCriticalPoints.sign_neg (h : IsBandPolynomial n c b p) (hb : 0 < b) {ξ : Fin m → ℝ}
    {a t : ℝ} (hξ : HasCriticalPoints p ξ a t) (j : Fin m) :
    (-1) ^ ((j : ℕ) + 1) * (a * ∏ l ∈ univ.erase j, (ξ j - ξ l)) < 0 := by
  have h0 : p.derivative.eval (ξ j) = 0 := by
    rw [derivative_eq_sub_mul hξ.derivative_eq j]
    simp
  have h1 := (h.two_le_abs_eval hb h0).2
  rw [eval_derivative_derivative hξ.derivative_eq] at h1
  have h2 := hξ.two_le j
  set s : ℝ := (-1) ^ ((j : ℕ) + 1) with hs
  have hs2 : s * s = 1 := by rw [hs, ← mul_pow]; norm_num
  refine neg_of_mul_neg_right (a := s * p.eval (ξ j)) ?_ (by linarith)
  calc s * p.eval (ξ j) * (s * (a * ∏ l ∈ univ.erase j, (ξ j - ξ l)))
      = s * s * (p.eval (ξ j) * (a * ∏ l ∈ univ.erase j, (ξ j - ξ l))) := by ring
    _ < 0 := by rwa [hs2, one_mul]

/-- **Opening a gap** is always possible. -/
theorem eventually_open_gap (h : IsBandPolynomial n c b p) (hc : 2 < c) (hb : 0 < b)
    {ξ : Fin m → ℝ} {a t : ℝ} (hξ : HasCriticalPoints p ξ a t) (j : Fin m) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsBandPolynomial n c b (p + C ε * (-gapDirection ξ a j) + C (ε ^ 2) * 0) := by
  obtain ⟨h0, h1⟩ := eval_X_sq_mul (C a * ∏ l ∈ univ.erase j, (X - C (ξ l)))
  refine eventually_isBandPolynomial h hc hξ
    (by rw [natDegree_neg]; exact natDegree_X_sq_mul_le (natDegree_const_mul_prod_le _ _ _))
    (by simp) (by rw [eval_neg, gapDirection, h0, neg_zero]) eval_zero
    (by rw [derivative_neg, eval_neg, gapDirection, h1, neg_zero]) (by simp) 0 fun i =>
      eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) => ?_
  have h2 := hξ.two_le i
  rcases eq_or_ne i j with rfl | hij
  · have h3 := mul_pos_of_neg_of_neg (hξ.sign_neg h hb i)
      (neg_neg_of_pos (mul_pos hε (pow_pos (hξ.pos i) 2)))
    simp only [Pi.zero_apply, mul_zero, add_zero, eval_add, eval_mul, eval_C, eval_neg,
      eval_gapDirection]
    linear_combination h2 + h3
  · simpa [eval_gapDirection_of_ne ξ a hij] using h2

/-- **Closing a gap** is possible if it is open. -/
theorem eventually_close_gap (h : IsBandPolynomial n c b p) (hc : 2 < c)
    {ξ : Fin m → ℝ} {a t : ℝ} (hξ : HasCriticalPoints p ξ a t) {j : Fin m}
    (hj : 2 < (-1) ^ ((j : ℕ) + 1) * p.eval (ξ j)) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBandPolynomial n c b (p + C ε * gapDirection ξ a j + C (ε ^ 2) * 0))
      ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IsBandPolynomial n c b (p + C ε * 0 + C (ε ^ 2) * gapDirection ξ a j) := by
  obtain ⟨h0, h1⟩ := eval_X_sq_mul (C a * ∏ l ∈ univ.erase j, (X - C (ξ l)))
  have hd : (gapDirection ξ a j).natDegree ≤ m + 1 :=
    natDegree_X_sq_mul_le (natDegree_const_mul_prod_le _ _ _)
  have hlim : ∀ k ∈ ({1, 2} : Set ℕ), ∀ i : Fin m, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 ≤ (-1) ^ ((i : ℕ) + 1)
      * (p.eval (ξ i) + ε ^ k * (gapDirection ξ a j).eval (ξ i)) := fun k hk i => by
    rcases eq_or_ne i j with rfl | hij
    · have hφ : Continuous fun ε : ℝ => (-1) ^ ((i : ℕ) + 1)
        * (p.eval (ξ i) + ε ^ k * (gapDirection ξ a i).eval (ξ i)) := by fun_prop
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk
      exact ((hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt
        (by simpa [hk0] using hj)).mono fun ε h => h.le
    · refine Eventually.of_forall fun ε => ?_
      rw [eval_gapDirection_of_ne ξ a hij, mul_zero, add_zero]
      exact hξ.two_le i
  constructor
  · refine eventually_isBandPolynomial h hc hξ hd (by simp) h0 eval_zero h1 (by simp) 0 fun i =>
      (hlim 1 (by simp) i).mono fun ε h => by simpa using h
  · refine eventually_isBandPolynomial h hc hξ (by simp) hd eval_zero h0 (by simp) h1 0 fun i =>
      (hlim 2 (by simp) i).mono fun ε h => by simpa using h

/-- The second derivative at another critical point. -/
theorem eval_derivative_gapDirection (ξ : Fin m → ℝ) (a : ℝ) {i j : Fin m} (hij : i ≠ j) :
    (gapDirection ξ a j).derivative.eval (ξ i)
      = ξ i ^ 2 * (a * ∏ l ∈ (univ.erase j).erase i, (ξ i - ξ l)) := by
  have e : gapDirection ξ a j
      = (X - C (ξ i)) * (X ^ 2 * (C a * ∏ l ∈ (univ.erase j).erase i, (X - C (ξ l)))) := by
    rw [gapDirection, ← mul_prod_erase _ _ (mem_erase.2 ⟨hij, mem_univ i⟩)]
    ring
  rw [e, derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul (p := X - C (ξ i)),
    eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  simp [eval_prod]

/-- **The path in the critical case**: the last gap is opened by `ε`, and the other ones are not
closed any further, which needs a correction of the order `ε²`. -/
theorem eventually_open_last_gap (h : IsBandPolynomial n c b p) (hc : 2 < c) (hb : 0 < b)
    {ξ : Fin m → ℝ} {a t : ℝ} (hξ : HasCriticalPoints p ξ a t) {j : Fin m}
    (hj : 2 < (-1) ^ ((j : ℕ) + 1) * p.eval (ξ j)) (hlast : ∀ i, i ≠ j → ξ i < ξ j) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBandPolynomial n c b (p + C ε * (-gapDirection ξ a j)
      + C (ε ^ 2) * (X ^ 2 * gapCorrection (univ.erase j) ξ a
        fun i => δ - ξ i ^ 2 / (2 * (ξ j - ξ i)))) := by
  obtain ⟨h0, h1⟩ := eval_X_sq_mul (C a * ∏ l ∈ univ.erase j, (X - C (ξ l)))
  set r := gapCorrection (univ.erase j) ξ a fun i => δ - ξ i ^ 2 / (2 * (ξ j - ξ i)) with hr
  refine eventually_isBandPolynomial h hc hξ
    (by rw [natDegree_neg]; exact natDegree_X_sq_mul_le (natDegree_const_mul_prod_le _ _ _))
    (natDegree_X_sq_mul_le (natDegree_gapCorrection_le _ _ _ _))
    (by rw [eval_neg, gapDirection, h0, neg_zero]) (eval_X_sq_mul r).1
    (by rw [derivative_neg, eval_neg, gapDirection, h1, neg_zero]) (eval_X_sq_mul r).2
    (fun i => if i = j then 0 else ξ i ^ 2 / (ξ i - ξ j)) fun i => ?_
  rcases eq_or_ne i j with rfl | hij
  · have hφ : Continuous fun ε : ℝ => (-1) ^ ((i : ℕ) + 1)
        * (p.eval (ξ i) + ε * (-gapDirection ξ a i).eval (ξ i) + ε ^ 2 * (X ^ 2 * r).eval (ξ i)) := by
      fun_prop
    refine ((hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt
      (by simpa using hj)).mono fun ε h => ?_
    simpa using h.le
  · simp only [hij, ite_false]
    have hlt := sub_neg.2 (hlast i hij)
    have hmem : i ∈ univ.erase j := mem_erase.2 ⟨hij, mem_univ i⟩
    set Q := a * ∏ l ∈ (univ.erase j).erase i, (ξ i - ξ l) with hQ
    have e2 : p.derivative.derivative.eval (ξ i) = (ξ i - ξ j) * Q := by
      rw [eval_derivative_derivative hξ.derivative_eq, hQ, erase_right_comm,
        ← mul_prod_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
      ring
    have e1 : p.derivative.eval (ξ i) = 0 := by
      rw [derivative_eq_sub_mul hξ.derivative_eq i]
      simp
    have hsign : 0 < (-1) ^ ((i : ℕ) + 1) * Q := by
      have h2 := hξ.sign_neg h hb i
      rw [← eval_derivative_derivative hξ.derivative_eq, e2] at h2
      refine pos_of_mul_neg_right (a := ξ i - ξ j) ?_ hlt.le
      linear_combination h2
    obtain ⟨G, hG⟩ := exists_expansion p (-gapDirection ξ a j) (X ^ 2 * r) (ξ i)
      (ξ i ^ 2 / (ξ i - ξ j)) 0
    have e3 : (X ^ 2 * r).eval (ξ i) = ξ i ^ 2 * ((δ - ξ i ^ 2 / (2 * (ξ j - ξ i))) * Q) := by
      rw [eval_mul, hr, eval_gapCorrection ξ a _ hmem]
      simp [hQ]
    have hval : ∀ ε, (p + C ε * (-gapDirection ξ a j) + C (ε ^ 2) * (X ^ 2 * r)).eval
        (ξ i + ε * (ξ i ^ 2 / (ξ i - ξ j)))
          = p.eval (ξ i) + ε ^ 2 * (ξ i ^ 2 * δ * Q + ε * G.eval ε) := fun ε => by
      have h3 := hG ε
      simp only [mul_zero, add_zero, e1, e2, e3, derivative_neg, eval_neg,
        eval_derivative_gapDirection ξ a hij, eval_gapDirection_of_ne ξ a hij, ← hQ] at h3
      rw [eval_add, eval_add, eval_C_mul, eval_C_mul, eval_neg, h3, ← neg_sub (ξ i) (ξ j)]
      have := hlt.ne
      field_simp
      ring
    have hφ : Continuous fun ε : ℝ => (-1) ^ ((i : ℕ) + 1) * (ξ i ^ 2 * δ * Q + ε * G.eval ε) := by
      fun_prop
    have h4 : 0 < (-1) ^ ((i : ℕ) + 1) * (ξ i ^ 2 * δ * Q + 0 * G.eval 0) := by
      have := mul_pos (mul_pos (pow_pos (hξ.pos i) 2) hδ) hsign
      linear_combination this
    refine ((hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt h4).mono
      fun ε h5 => ?_
    rw [hval]
    have h6 := hξ.two_le i
    have h7 := mul_nonneg (sq_nonneg ε) h5.le
    linear_combination h6 + h7

end PhysicsMath.Mathematics

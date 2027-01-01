module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cosine and sine as functions of the square of the wave number

`cos(√κ t)` and `sin(√κ t)/√κ` for real `κ` of either sign: for `κ < 0` they are the hyperbolic
functions, for `κ = 0` they are `1` and `t`. They solve `C' = -κS`, `S' = C`. Pure analysis; no
physical assumption.

## Main definitions
- `cosOfSq`, `sinOfSq`

## Main results
- `hasDerivAt_cosOfSq`, `hasDerivAt_sinOfSq`, `cosOfSq_sq_add`, `cosOfSq_eq_one_sub`
- `cos_mul_of_sq_eq`, `sin_mul_of_sq_eq`: the values of `cos(pt)`, `sin(pt)` for `p² = κ`
- `tendsto_sinOfSq_mul_div`
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `cos(√κ t)`, which is `cosh(√(-κ) t)` for `κ < 0`. -/
noncomputable def cosOfSq (κ t : ℝ) : ℝ :=
  if 0 ≤ κ then Real.cos (√κ * t) else Real.cosh (√(-κ) * t)

/-- `sin(√κ t)/√κ`, which is `sinh(√(-κ) t)/√(-κ)` for `κ < 0` and `t` for `κ = 0`. -/
noncomputable def sinOfSq (κ t : ℝ) : ℝ :=
  if 0 < κ then Real.sin (√κ * t) / √κ
  else if κ < 0 then Real.sinh (√(-κ) * t) / √(-κ) else t

variable {κ t : ℝ}

@[simp]
theorem sinOfSq_zero_right (κ : ℝ) : sinOfSq κ 0 = 0 := by
  simp [sinOfSq]

@[simp]
theorem cosOfSq_zero_right (κ : ℝ) : cosOfSq κ 0 = 1 := by
  simp [cosOfSq]

private theorem cases_sq (κ : ℝ) :
    (∃ q, 0 < q ∧ κ = q ^ 2) ∨ κ = 0 ∨ ∃ q, 0 < q ∧ κ = -q ^ 2 := by
  rcases lt_trichotomy κ 0 with h | h | h
  · exact Or.inr (Or.inr ⟨√(-κ), Real.sqrt_pos.2 (neg_pos.2 h), by
      rw [Real.sq_sqrt (neg_nonneg.2 h.le), neg_neg]⟩)
  · exact Or.inr (Or.inl h)
  · exact Or.inl ⟨√κ, Real.sqrt_pos.2 h, (Real.sq_sqrt h.le).symm⟩

private theorem values_pos {q : ℝ} (hq : 0 < q) :
    (cosOfSq (q ^ 2) = fun t => Real.cos (q * t)) ∧
      sinOfSq (q ^ 2) = fun t => Real.sin (q * t) / q := by
  constructor <;> funext t
  · rw [cosOfSq, ite_eq_left (sq_nonneg q), Real.sqrt_sq hq.le]
  · rw [sinOfSq, ite_eq_left (pow_pos hq 2), Real.sqrt_sq hq.le]

private theorem values_neg {q : ℝ} (hq : 0 < q) :
    (cosOfSq (-q ^ 2) = fun t => Real.cosh (q * t)) ∧
      sinOfSq (-q ^ 2) = fun t => Real.sinh (q * t) / q := by
  have h : -q ^ 2 < 0 := neg_neg_of_pos (pow_pos hq 2)
  constructor <;> funext t
  · rw [cosOfSq, ite_eq_right h.not_ge, neg_neg, Real.sqrt_sq hq.le]
  · rw [sinOfSq, ite_eq_right h.not_gt, ite_eq_left h, neg_neg, Real.sqrt_sq hq.le]

private theorem values_zero : (cosOfSq 0 = fun _ => 1) ∧ sinOfSq 0 = fun t => t := by
  constructor <;> funext t <;> simp [cosOfSq, sinOfSq]

theorem hasDerivAt_sinOfSq (κ t : ℝ) : HasDerivAt (sinOfSq κ) (cosOfSq κ t) t := by
  rcases cases_sq κ with ⟨q, hq, rfl⟩ | rfl | ⟨q, hq, rfl⟩
  · rw [(values_pos hq).1, (values_pos hq).2]
    refine ((((hasDerivAt_id' t).const_mul q).sin).div_const q).congr_deriv ?_
    field_simp
  · rw [values_zero.1, values_zero.2]
    exact hasDerivAt_id' t
  · rw [(values_neg hq).1, (values_neg hq).2]
    refine ((((hasDerivAt_id' t).const_mul q).sinh).div_const q).congr_deriv ?_
    field_simp

theorem hasDerivAt_cosOfSq (κ t : ℝ) : HasDerivAt (cosOfSq κ) (-(κ * sinOfSq κ t)) t := by
  rcases cases_sq κ with ⟨q, hq, rfl⟩ | rfl | ⟨q, hq, rfl⟩
  · rw [(values_pos hq).1, (values_pos hq).2]
    refine (((hasDerivAt_id' t).const_mul q).cos).congr_deriv ?_
    field_simp
  · rw [values_zero.1]
    simpa using hasDerivAt_const t (1 : ℝ)
  · rw [(values_neg hq).1, (values_neg hq).2]
    refine (((hasDerivAt_id' t).const_mul q).cosh).congr_deriv ?_
    field_simp

theorem cosOfSq_sq_add (κ t : ℝ) : cosOfSq κ t ^ 2 + κ * sinOfSq κ t ^ 2 = 1 := by
  rcases cases_sq κ with ⟨q, hq, rfl⟩ | rfl | ⟨q, hq, rfl⟩
  · rw [(values_pos hq).1, (values_pos hq).2]
    field_simp
    exact Real.cos_sq_add_sin_sq _
  · simp [values_zero.1]
  · rw [(values_neg hq).1, (values_neg hq).2]
    field_simp
    linear_combination Real.cosh_sq_sub_sinh_sq (q * t)

/-- `C(t) = 1 - 2κ S(t/2)²`. -/
theorem cosOfSq_eq_one_sub (κ t : ℝ) : cosOfSq κ t = 1 - 2 * κ * sinOfSq κ (t / 2) ^ 2 := by
  rcases cases_sq κ with ⟨q, hq, rfl⟩ | rfl | ⟨q, hq, rfl⟩
  · rw [(values_pos hq).1, (values_pos hq).2]
    have h : q * t = 2 * (q * (t / 2)) := by ring
    simp only
    rw [h, Real.cos_two_mul, Real.cos_sq']
    field_simp
    ring
  · simp [values_zero.1]
  · rw [(values_neg hq).1, (values_neg hq).2]
    have h : q * t = 2 * (q * (t / 2)) := by ring
    simp only
    rw [h, Real.cosh_two_mul, Real.cosh_sq]
    field_simp
    ring

private theorem cases_complex {p : ℂ} (h : p ^ 2 = (κ : ℂ)) :
    (∃ q : ℝ, 0 ≤ q ∧ κ = q ^ 2 ∧ (p = q ∨ p = -q)) ∨
      ∃ q : ℝ, 0 < q ∧ κ = -q ^ 2 ∧ (p = q * Complex.I ∨ p = -(q * Complex.I)) := by
  rcases le_or_gt 0 κ with hκ | hκ
  · refine Or.inl ⟨√κ, Real.sqrt_nonneg _, (Real.sq_sqrt hκ).symm, sq_eq_sq_iff_eq_or_eq_neg.1 ?_⟩
    rw [h, ← Complex.ofReal_pow, Real.sq_sqrt hκ]
  · refine Or.inr ⟨√(-κ), Real.sqrt_pos.2 (neg_pos.2 hκ), by
      rw [Real.sq_sqrt (neg_nonneg.2 hκ.le), neg_neg], sq_eq_sq_iff_eq_or_eq_neg.1 ?_⟩
    rw [h, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (neg_nonneg.2 hκ.le), Complex.I_sq]
    push_cast
    ring

/-- `cos(pt)` for a real or imaginary `p` with `p² = κ`. -/
theorem cos_mul_of_sq_eq {p : ℂ} (h : p ^ 2 = (κ : ℂ)) (t : ℝ) :
    Complex.cos (p * t) = cosOfSq κ t := by
  rcases cases_complex h with ⟨q, hq, rfl, hp⟩ | ⟨q, hq, rfl, hp⟩
  · have e : cosOfSq (q ^ 2) t = Real.cos (q * t) := by
      rw [cosOfSq, ite_eq_left (sq_nonneg q), Real.sqrt_sq hq]
    rcases hp with rfl | rfl <;> simp [e]
  · rw [(values_neg hq).1]
    have e : Complex.cos ((q : ℂ) * Complex.I * t) = (Real.cosh (q * t) : ℂ) := by
      rw [mul_right_comm, Complex.cos_mul_I, Complex.ofReal_cosh, Complex.ofReal_mul]
    rcases hp with rfl | rfl
    · exact e
    · rw [neg_mul, Complex.cos_neg, e]

/-- `sin(pt) = p S(t)` for a real or imaginary `p` with `p² = κ`. -/
theorem sin_mul_of_sq_eq {p : ℂ} (h : p ^ 2 = (κ : ℂ)) (hp0 : p ≠ 0) (t : ℝ) :
    Complex.sin (p * t) = p * sinOfSq κ t := by
  rcases cases_complex h with ⟨q, hq, rfl, hp⟩ | ⟨q, hq, rfl, hp⟩
  · have hq0 : 0 < q := by
      refine hq.lt_of_ne fun h0 => hp0 ?_
      rcases hp with rfl | rfl <;> simp [← h0]
    have e : Complex.sin ((q : ℂ) * t) = q * sinOfSq (q ^ 2) t := by
      rw [(values_pos hq0).2, ← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_mul,
        mul_div_cancel₀ _ hq0.ne']
    rcases hp with rfl | rfl
    · exact e
    · rw [neg_mul, Complex.sin_neg, e, neg_mul]
  · have e : Complex.sin ((q : ℂ) * Complex.I * t) = q * Complex.I * sinOfSq (-q ^ 2) t := by
      have h1 : (sinOfSq (-q ^ 2) t : ℂ) = Complex.sinh ((q : ℂ) * t) / q := by
        rw [(values_neg hq).2, Complex.ofReal_div, Complex.ofReal_sinh, Complex.ofReal_mul]
      have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
      rw [h1, mul_right_comm, Complex.sin_mul_I]
      field_simp
    rcases hp with rfl | rfl
    · exact e
    · rw [neg_mul, Complex.sin_neg, e, neg_mul]

/-- `S(κ, ft)/t → f` as `t → 0`. -/
theorem tendsto_sinOfSq_mul_div (κ f : ℝ) :
    Tendsto (fun t => sinOfSq κ (f * t) / t) (𝓝[≠] 0) (𝓝 f) := by
  have h : HasDerivAt (fun t => sinOfSq κ (f * t)) f 0 := by
    have h1 := (hasDerivAt_sinOfSq κ (f * 0)).comp 0 ((hasDerivAt_id' (0 : ℝ)).const_mul f)
    simpa [Function.comp_def] using h1
  refine h.tendsto_slope.congr fun t => ?_
  simp [slope_def_field]

end PhysicsMath.Mathematics

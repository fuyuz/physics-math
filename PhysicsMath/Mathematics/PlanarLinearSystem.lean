module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Linear systems with two unknowns

Pure analysis and algebra; no physical assumption is used.

## Main results
- `exists_ne_zero_two_iff`: a homogeneous system of two linear equations for two unknowns has a
  nontrivial solution exactly if its determinant vanishes
- `bounded_of_trace_neg_of_det_nonneg`: the solutions of `x' = M x` with a `2 × 2` matrix of
  negative trace and nonnegative determinant stay bounded for `t ≥ 0`
-/

@[expose] public section

open Set Matrix

namespace PhysicsMath.Mathematics

/-- A nontrivial solution of two homogeneous linear equations exists exactly if the determinant
vanishes. -/
theorem exists_ne_zero_two_iff (m₁₁ m₁₂ m₂₁ m₂₂ : ℝ) :
    (∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ m₁₁ * α + m₁₂ * β = 0 ∧ m₂₁ * α + m₂₂ * β = 0)
      ↔ m₁₁ * m₂₂ - m₁₂ * m₂₁ = 0 := by
  rw [← det_fin_two_of, ← exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨α, β, h0, h1, h2⟩
    refine ⟨![α, β], fun h => ?_, ?_⟩
    · have a : α = 0 := by simpa using congrFun h 0
      have b : β = 0 := by simpa using congrFun h 1
      exact h0.elim (· a) (· b)
    · funext i
      fin_cases i <;> simpa [mulVec, dotProduct, Fin.sum_univ_two]
  · rintro ⟨v, h0, h⟩
    refine ⟨v 0, v 1, ?_, ?_, ?_⟩
    · by_contra hc
      rw [not_or, not_not, not_not] at hc
      exact h0 (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1

/-- **Bounded solutions**: if `x' = a x + b y`, `y' = c x + d y` with `a + d < 0` and
`a d - b c ≥ 0`, then `x` and `y` are bounded for `t ≥ 0`. -/
theorem bounded_of_trace_neg_of_det_nonneg {a b c d : ℝ} {x y : ℝ → ℝ} (htr : a + d < 0)
    (hdet : 0 ≤ a * d - b * c) (hx : ∀ t, HasDerivAt x (a * x t + b * y t) t)
    (hy : ∀ t, HasDerivAt y (c * x t + d * y t) t) :
    ∃ C, ∀ t, 0 ≤ t → |x t| ≤ C ∧ |y t| ≤ C := by
  set D := a * d - b * c with hD
  set τ := a + d with hτ
  -- `p` is the derivative, `q = (τ - M) (x, y)`
  set p₁ : ℝ → ℝ := fun t => a * x t + b * y t with hp₁
  set p₂ : ℝ → ℝ := fun t => c * x t + d * y t with hp₂
  set q₁ : ℝ → ℝ := fun t => d * x t - b * y t with hq₁
  set q₂ : ℝ → ℝ := fun t => a * y t - c * x t with hq₂
  set V : ℝ → ℝ := fun t => D * (x t ^ 2 + y t ^ 2) + q₁ t ^ 2 + q₂ t ^ 2 with hV
  have dV : ∀ t, HasDerivAt V (2 * τ * D * (x t ^ 2 + y t ^ 2)) t := fun t => by
    refine (((((hx t).fun_pow 2).fun_add ((hy t).fun_pow 2)).const_mul D).fun_add
      ((((hx t).const_mul d).fun_sub ((hy t).const_mul b)).fun_pow 2)).fun_add
      ((((hy t).const_mul a).fun_sub ((hx t).const_mul c)).fun_pow 2) |>.congr_deriv ?_
    simp only [hD, hτ]
    push_cast
    ring
  have antiV : Antitone V := antitone_of_hasDerivAt_nonpos dV fun t =>
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hdet)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  -- the derivative, multiplied by its own decay factor
  set W : ℝ → ℝ := fun t => D * (p₁ t ^ 2 + p₂ t ^ 2) with hW
  have bound : ∀ t, 0 ≤ t → q₁ t ^ 2 ≤ V 0 ∧ q₂ t ^ 2 ≤ V 0 := fun t ht => by
    have h := antiV ht
    have h0 : 0 ≤ D * (x t ^ 2 + y t ^ 2) := by positivity
    simp only [hV] at h ⊢
    exact ⟨by nlinarith [sq_nonneg (q₂ t)], by nlinarith [sq_nonneg (q₁ t)]⟩
  have sq : ∀ {z B : ℝ}, z ^ 2 ≤ B → |z| ≤ √B := fun h => Real.abs_le_sqrt h
  have key : ∃ C, ∀ t, 0 ≤ t → |p₁ t| ≤ C ∧ |p₂ t| ≤ C := by
    rcases hdet.lt_or_eq with h | h
    · have bx : ∀ t, 0 ≤ t → |x t| ≤ √(V 0 / D) ∧ |y t| ≤ √(V 0 / D) := fun t ht => by
        have h1 := antiV ht
        have h2 : D * (x t ^ 2 + y t ^ 2) ≤ V 0 := by
          refine le_trans ?_ h1
          simp only [hV]
          nlinarith [sq_nonneg (q₁ t), sq_nonneg (q₂ t)]
        rw [mul_comm, ← le_div_iff₀ h] at h2
        exact ⟨sq (by nlinarith [sq_nonneg (y t)]), sq (by nlinarith [sq_nonneg (x t)])⟩
      refine ⟨(|a| + |b| + |c| + |d|) * √(V 0 / D), fun t ht => ?_⟩
      have row : ∀ α β : ℝ, |α * x t + β * y t| ≤ (|α| + |β|) * √(V 0 / D) := fun α β => by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (bx t ht).1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (bx t ht).2 (abs_nonneg _))
      have s0 := Real.sqrt_nonneg (V 0 / D)
      exact ⟨(row a b).trans (mul_le_mul_of_nonneg_right
          (by linarith [abs_nonneg c, abs_nonneg d]) s0),
        (row c d).trans (mul_le_mul_of_nonneg_right
          (by linarith [abs_nonneg a, abs_nonneg b]) s0)⟩
    · -- without determinant the derivative obeys `p' = τ p`
      have dec : ∀ {p : ℝ → ℝ}, (∀ t, HasDerivAt p (τ * p t) t) → ∀ t, 0 ≤ t → |p t| ≤ |p 0| := by
        intro p hp t ht
        have d2 : ∀ s, HasDerivAt (fun s => p s ^ 2) (2 * τ * p s ^ 2) s := fun s =>
          ((hp s).fun_pow 2).congr_deriv (by push_cast; ring)
        have := antitone_of_hasDerivAt_nonpos d2
          (fun s => mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) ht
        exact sq_le_sq.1 this
      have h1 : ∀ t, HasDerivAt p₁ (τ * p₁ t) t := fun t =>
        (((hx t).const_mul a).fun_add ((hy t).const_mul b)).congr_deriv (by
          simp only [hp₁, hτ]
          linear_combination (x t) * h - (x t) * hD)
      have h2 : ∀ t, HasDerivAt p₂ (τ * p₂ t) t := fun t =>
        (((hx t).const_mul c).fun_add ((hy t).const_mul d)).congr_deriv (by
          simp only [hp₂, hτ]
          linear_combination (y t) * h - (y t) * hD)
      refine ⟨|p₁ 0| + |p₂ 0|, fun t ht => ⟨?_, ?_⟩⟩
      · exact (dec h1 t ht).trans (le_add_of_nonneg_right (abs_nonneg _))
      · exact (dec h2 t ht).trans (le_add_of_nonneg_left (abs_nonneg _))
  obtain ⟨C, hC⟩ := key
  refine ⟨(C + √(V 0)) / |τ|, fun t ht => ?_⟩
  have τ0 : 0 < |τ| := abs_pos.2 htr.ne
  have solve : ∀ {z p q : ℝ}, τ * z = p + q → |p| ≤ C → q ^ 2 ≤ V 0 →
      |z| ≤ (C + √(V 0)) / |τ| := fun {z p q} h hp hq => by
    rw [le_div_iff₀ τ0, mul_comm, ← abs_mul, h]
    exact (abs_add_le _ _).trans (add_le_add hp (sq hq))
  exact ⟨solve (p := p₁ t) (q := q₁ t) (by simp only [hp₁, hq₁, hτ]; ring) (hC t ht).1
      (bound t ht).1,
    solve (p := p₂ t) (q := q₂ t) (by simp only [hp₂, hq₂, hτ]; ring) (hC t ht).2 (bound t ht).2⟩

end PhysicsMath.Mathematics

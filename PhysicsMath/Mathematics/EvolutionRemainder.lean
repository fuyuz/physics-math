module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Short-time expansions of unitary solutions of linear equations

Let `Y' = A t Y`, `Y 0 = 1`, with a continuous skew-adjoint `A t` of norm at most `a`. The first
terms of the Dyson series approximate `Y` with explicit remainders, and so does the exponential of
the first terms of the Magnus expansion. Pure analysis; no physical assumption is used.

## Main results
- `norm_sub_one_sub_integral_le`, `norm_sub_one_sub_integrals_le`: the remainders of the Dyson
  series after one and two terms
- `norm_sub_exp_average_le`: `‖Y T - exp (T K)‖ ≤ (a T)²` for the average `K` of `A`
- `norm_sub_exp_magnus_le`: `‖Y T - exp (∫ A + Ω₂)‖ ≤ 2 (a T)³`
- `norm_pow_sub_pow_le`: `‖a^n - b^n‖ ≤ n M^(n-1) ‖a - b‖` if `‖a‖, ‖b‖ ≤ M`
- `norm_pow_sub_pow_le_of_norm_le_one`: `‖xⁿ - yⁿ‖ ≤ n ‖x - y‖` for contractions
- `norm_star_mul_mul_sub_le_of_norm_le_one`: `‖x† a x - y† a y‖ ≤ 2 ‖a‖ ‖x - y‖`
-/

@[expose] public section

open Set MeasureTheory intervalIntegral NormedSpace

namespace PhysicsMath.Mathematics

/-- `‖a^(n+1) - b^(n+1)‖ ≤ (n+1) M^n ‖a - b‖` if `‖a‖ ≤ M` and `‖b‖ ≤ M`. -/
theorem norm_pow_sub_pow_le {𝔸 : Type*} [SeminormedRing 𝔸] {a b : 𝔸} {M : ℝ} (ha : ‖a‖ ≤ M)
    (hb : ‖b‖ ≤ M) (n : ℕ) : ‖a ^ (n + 1) - b ^ (n + 1)‖ ≤ (n + 1) * M ^ n * ‖a - b‖ := by
  have hM : 0 ≤ M := (norm_nonneg a).trans ha
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 2) - b ^ (n + 2)
        = a ^ (n + 1) * (a - b) + (a ^ (n + 1) - b ^ (n + 1)) * b := by
      rw [mul_sub, sub_mul, ← pow_succ, ← pow_succ, sub_add_sub_cancel]
    have h1 : ‖a ^ (n + 1) * (a - b)‖ ≤ M ^ (n + 1) * ‖a - b‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_pow_le' a n.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) ha _))
        (norm_nonneg _))
    have h2 : ‖(a ^ (n + 1) - b ^ (n + 1)) * b‖ ≤ (n + 1) * M ^ n * ‖a - b‖ * M :=
      (norm_mul_le _ _).trans (mul_le_mul ih hb (norm_nonneg _) (by positivity))
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    push_cast
    ring

/-- For contractions, for instance unitaries, `‖xⁿ - yⁿ‖ ≤ n ‖x - y‖`. -/
theorem norm_pow_sub_pow_le_of_norm_le_one {R : Type*} [SeminormedRing R] {x y : R}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) : ‖x ^ n - y ^ n‖ ≤ n * ‖x - y‖ := by
  cases n with
  | zero => simp
  | succ n => simpa using norm_pow_sub_pow_le hx hy n

/-- For contractions, `‖x† a x - y† a y‖ ≤ 2 ‖a‖ ‖x - y‖`. -/
theorem norm_star_mul_mul_sub_le_of_norm_le_one {R : Type*} [SeminormedRing R] [StarRing R]
    [NormedStarGroup R] {x y : R} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (a : R) :
    ‖star x * a * x - star y * a * y‖ ≤ 2 * ‖a‖ * ‖x - y‖ := by
  have e : star x * a * x - star y * a * y = star (x - y) * a * x + star y * a * (x - y) := by
    rw [star_sub, sub_mul, sub_mul, mul_sub, sub_add_sub_cancel]
  have h1 : ‖star (x - y) * a * x‖ ≤ ‖x - y‖ * ‖a‖ := by
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ?_)
    exact (norm_mul_le _ _).trans_eq (by rw [norm_star])
  have h2 : ‖star y * a * (x - y)‖ ≤ ‖a‖ * ‖x - y‖ := by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((norm_star y).trans_le hy))
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

section Dyson

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
variable {A Y : ℝ → 𝔸} {a T : ℝ}

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
private theorem norm_mul_le_of {x y : 𝔸} {b c : ℝ} (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ c) :
    ‖x * y‖ ≤ b * c :=
  (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

omit [CompleteSpace 𝔸] in
/-- An integral from `0` to `t` of a function of norm at most `c sⁿ`. -/
private theorem norm_integral_le_pow {f : ℝ → 𝔸} {c t : ℝ} {n : ℕ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, ‖f s‖ ≤ c * s ^ n) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤ c * (t ^ (n + 1) / (n + 1)) := by
  refine (norm_integral_le_of_norm_le ht (Filter.Eventually.of_forall
    fun s hs => h s (Ioc_subset_Icc_self hs))
    ((by fun_prop : Continuous fun s : ℝ => c * s ^ n).intervalIntegrable _ _)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow n.succ_ne_zero, sub_zero]

variable (hA : Continuous A) (hY : ∀ t, HasDerivAt Y (A t * Y t) t) (hY0 : Y 0 = 1)
include hA hY hY0

private theorem sub_one_eq_integral (t : ℝ) : Y t - 1 = ∫ s in (0 : ℝ)..t, A s * Y s := by
  have hc : Continuous Y := continuous_iff_continuousAt.2 fun s => (hY s).continuousAt
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => hY s) ((hA.mul hc).intervalIntegrable _ _), hY0]

variable (hAb : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ a) (hYb : ∀ s ∈ Icc 0 T, ‖Y s‖ ≤ 1)
include hAb hYb

/-- `‖Y t - 1‖ ≤ a t`. -/
theorem norm_sub_one_le {t : ℝ} (ht : t ∈ Icc 0 T) : ‖Y t - 1‖ ≤ a * t := by
  rw [sub_one_eq_integral hA hY hY0]
  refine (norm_integral_le_pow (c := a) (n := 0) ht.1 fun s hs => ?_).trans_eq (by simp)
  have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  simpa using norm_mul_le_of (hAb s hs') (hYb s hs')

/-- The remainder of the Dyson series after the first term. -/
theorem norm_sub_one_sub_integral_le {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖Y t - 1 - ∫ s in (0 : ℝ)..t, A s‖ ≤ (a * t) ^ 2 / 2 := by
  have hc : Continuous Y := continuous_iff_continuousAt.2 fun s => (hY s).continuousAt
  have e : Y t - 1 - ∫ s in (0 : ℝ)..t, A s = ∫ s in (0 : ℝ)..t, A s * (Y s - 1) := by
    simp only [mul_sub, mul_one]
    rw [integral_sub ((by fun_prop : Continuous fun s => A s * Y s).intervalIntegrable _ _)
      (hA.intervalIntegrable _ _), sub_one_eq_integral hA hY hY0]
  rw [e]
  refine (norm_integral_le_pow (c := a ^ 2) (n := 1) ht.1 fun s hs => ?_).trans_eq ?_
  · have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    refine (norm_mul_le_of (hAb s hs') (norm_sub_one_le hA hY hY0 hAb hYb hs')).trans_eq ?_
    ring
  · push_cast
    ring

/-- The remainder of the Dyson series after the second term. -/
theorem norm_sub_one_sub_integrals_le {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖Y t - 1 - (∫ s in (0 : ℝ)..t, A s) - ∫ s in (0 : ℝ)..t, A s * ∫ u in (0 : ℝ)..s, A u‖
      ≤ (a * t) ^ 3 / 6 := by
  have hc : Continuous Y := continuous_iff_continuousAt.2 fun s => (hY s).continuousAt
  have hF : Continuous fun s => ∫ u in (0 : ℝ)..s, A u :=
    continuous_primitive (fun _ _ => hA.intervalIntegrable _ _) 0
  have e : Y t - 1 - (∫ s in (0 : ℝ)..t, A s) - ∫ s in (0 : ℝ)..t, A s * ∫ u in (0 : ℝ)..s, A u
      = ∫ s in (0 : ℝ)..t, A s * (Y s - 1 - ∫ u in (0 : ℝ)..s, A u) := by
    simp only [mul_sub, mul_one]
    rw [integral_sub ((by fun_prop : Continuous fun s => A s * Y s - A s).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s => A s * ∫ u in (0 : ℝ)..s, A u).intervalIntegrable _ _),
      integral_sub ((by fun_prop : Continuous fun s => A s * Y s).intervalIntegrable _ _)
        (hA.intervalIntegrable _ _), sub_one_eq_integral hA hY hY0]
  rw [e]
  refine (norm_integral_le_pow (c := a ^ 3 / 2) (n := 2) ht.1 fun s hs => ?_).trans_eq ?_
  · have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    refine (norm_mul_le_of (hAb s hs')
      (norm_sub_one_sub_integral_le hA hY hY0 hAb hYb hs')).trans_eq ?_
    ring
  · push_cast
    ring

end Dyson

section Unitary

variable {𝔸 : Type*} [CStarAlgebra 𝔸] {X : 𝔸} {A Y : ℝ → 𝔸} {a T : ℝ}

/-- The adjoint of an integral is the integral of the adjoint. -/
theorem intervalIntegral_star (f : ℝ → 𝔸) (a b : ℝ) :
    ∫ s in a..b, star (f s) = star (∫ s in a..b, f s) := by
  rw [intervalIntegral_eq_integral_uIoc, intervalIntegral_eq_integral_uIoc, star_smul,
    star_trivial]
  exact congrArg _ ((starL' ℝ : 𝔸 ≃L[ℝ] 𝔸).integral_comp_comm _)

/-- The exponential of a skew-adjoint element solves the equation with constant coefficient. -/
private theorem exp_solution (hX : star X = -X) :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => exp (s • X)) (X * exp (t • X)) t)
      ∧ ∀ s : ℝ, ‖exp (s • X)‖ ≤ 1 := by
  refine ⟨fun t => hasDerivAt_exp_smul_const' (𝕂 := ℝ) X t, fun s => ?_⟩
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  refine CStarRing.norm_le_one_of_mem_unitary (exp_mem_unitary_of_mem_skewAdjoint ?_)
  rw [skewAdjoint.mem_iff, star_smul, star_trivial, hX, smul_neg]

/-- `‖exp X - 1 - X‖ ≤ ‖X‖² / 2` for a skew-adjoint `X`. -/
theorem norm_exp_sub_one_sub_le (hX : star X = -X) : ‖exp X - 1 - X‖ ≤ ‖X‖ ^ 2 / 2 := by
  have h := norm_sub_one_sub_integral_le (A := fun _ => X) (Y := fun s : ℝ => exp (s • X))
    (a := ‖X‖) (T := 1) continuous_const (exp_solution hX).1 (by simp) (fun _ _ => le_rfl)
    (fun s _ => (exp_solution hX).2 s) (right_mem_Icc.2 zero_le_one)
  simpa using h

/-- `‖exp X - 1 - X - X²/2‖ ≤ ‖X‖³ / 6` for a skew-adjoint `X`. -/
theorem norm_exp_sub_one_sub_sub_le (hX : star X = -X) :
    ‖exp X - 1 - X - (1 / 2 : ℝ) • (X * X)‖ ≤ ‖X‖ ^ 3 / 6 := by
  have h := norm_sub_one_sub_integrals_le (A := fun _ => X) (Y := fun s : ℝ => exp (s • X))
    (a := ‖X‖) (T := 1) continuous_const (exp_solution hX).1 (by simp) (fun _ _ => le_rfl)
    (fun s _ => (exp_solution hX).2 s) (right_mem_Icc.2 zero_le_one)
  have e : ∫ s in (0 : ℝ)..1, X * ∫ _u in (0 : ℝ)..s, X = (1 / 2 : ℝ) • (X * X) := by
    simp only [intervalIntegral.integral_const, sub_zero, mul_smul_comm]
    rw [intervalIntegral.integral_smul_const, integral_id]
    norm_num
  rw [e] at h
  simpa using h

variable (hA : Continuous A) (hY : ∀ t, HasDerivAt Y (A t * Y t) t) (hY0 : Y 0 = 1)
  (hYu : ∀ t, Y t ∈ unitary 𝔸) (hAs : ∀ t, star (A t) = -A t)
  (hAb : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ a) (hT : 0 ≤ T)
include hA hY hY0 hYu hAs hAb hT

/-- **First order**: a unitary solution differs from the exponential of the average generator `K`
by at most `(a T)²` after the time `T`. -/
theorem norm_sub_exp_average_le {K : 𝔸} (hK : T • K = ∫ s in (0 : ℝ)..T, A s) :
    ‖Y T - exp (T • K)‖ ≤ (a * T) ^ 2 := by
  have hbound : ‖T • K‖ ≤ a * T := by
    rw [hK]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (f := A)
      (C := a) fun s hs => by
        rw [uIoc_of_le hT] at hs
        exact hAb s (Ioc_subset_Icc_self hs)
    rwa [sub_zero, abs_of_nonneg hT] at h
  have hskew : star (T • K) = -(T • K) := by
    rw [hK, ← intervalIntegral.integral_neg]
    simp only [← hAs]
    exact (intervalIntegral_star _ _ _).symm
  have h1 := norm_sub_one_sub_integral_le hA hY hY0 hAb
    (fun s _ => CStarRing.norm_le_one_of_mem_unitary (hYu s)) (right_mem_Icc.2 hT)
  have h2 := (norm_exp_sub_one_sub_le hskew).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hbound 2) two_pos.le)
  rw [← hK] at h1
  have e : Y T - exp (T • K) = (Y T - 1 - T • K) - (exp (T • K) - 1 - T • K) := by abel
  rw [e]
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (add_halves _))

/-- **Second order**: with the second term `Ω₂ = ½ ∫₀ᵀ [A s, ∫₀ˢ A] ds` of the Magnus expansion
the error is at most `2 (a T)³`. -/
theorem norm_sub_exp_magnus_le :
    ‖Y T - exp ((∫ s in (0 : ℝ)..T, A s) + (1 / 2 : ℝ) • ∫ s in (0 : ℝ)..T,
        (A s * (∫ u in (0 : ℝ)..s, A u) - (∫ u in (0 : ℝ)..s, A u) * A s))‖
      ≤ 2 * (a * T) ^ 3 := by
  set F : ℝ → 𝔸 := fun s => ∫ u in (0 : ℝ)..s, A u with hFdef
  set Ω₂ : 𝔸 := (1 / 2 : ℝ) • ∫ s in (0 : ℝ)..T, (A s * F s - F s * A s) with hΩ₂
  change ‖Y T - exp (F T + Ω₂)‖ ≤ _
  have hF : Continuous F := continuous_primitive (fun _ _ => hA.intervalIntegrable _ _) 0
  have ha : 0 ≤ a := (norm_nonneg _).trans (hAb 0 (left_mem_Icc.2 hT))
  set x : ℝ := a * T with hx
  have hx0 : 0 ≤ x := mul_nonneg ha hT
  have hFs : ∀ t, star (F t) = -F t := fun t => by
    change star (∫ u in (0 : ℝ)..t, A u) = -∫ u in (0 : ℝ)..t, A u
    rw [← intervalIntegral.integral_neg]
    simp only [← hAs]
    exact (intervalIntegral_star _ _ _).symm
  have hΩs : star Ω₂ = -Ω₂ := by
    rw [hΩ₂, star_smul, star_trivial, ← intervalIntegral_star, ← smul_neg,
      ← intervalIntegral.integral_neg]
    congr 2
    funext s
    rw [star_sub, star_mul, star_mul, hAs, hFs, neg_mul_neg, neg_mul_neg, neg_sub]
  have hΩskew : star (F T + Ω₂) = -(F T + Ω₂) := by rw [star_add, hFs, hΩs, neg_add]
  rcases le_or_gt x 1 with h1 | h1
  swap
  · have h2 : ‖Y T - exp (F T + Ω₂)‖ ≤ 1 + 1 := by
      let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
      exact (norm_sub_le _ _).trans (add_le_add (CStarRing.norm_le_one_of_mem_unitary (hYu T))
        (CStarRing.norm_le_one_of_mem_unitary (exp_mem_unitary_of_mem_skewAdjoint hΩskew)))
    have h3 : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ h1.le
    linarith
  have hFb : ∀ s ∈ Icc 0 T, ‖F s‖ ≤ a * s := fun s hs => by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (f := A)
      (C := a) fun u hu => by
        rw [uIoc_of_le hs.1] at hu
        exact hAb u ⟨hu.1.le, hu.2.trans hs.2⟩
    rwa [sub_zero, abs_of_nonneg hs.1] at h
  have hFT : ‖F T‖ ≤ x := hFb T (right_mem_Icc.2 hT)
  have hΩb : ‖Ω₂‖ ≤ x ^ 2 / 2 := by
    have h := norm_integral_le_pow (f := fun s => A s * F s - F s * A s) (c := 2 * a ^ 2)
      (n := 1) hT fun s hs => by
        refine (norm_sub_le _ _).trans ?_
        refine (add_le_add (norm_mul_le_of (hAb s hs) (hFb s hs))
          (norm_mul_le_of (hFb s hs) (hAb s hs))).trans_eq ?_
        ring
    rw [hΩ₂, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq ?_
    push_cast
    ring
  -- `∫ A F = F(T)² / 2 + Ω₂`
  have hsq : F T * F T = ∫ s in (0 : ℝ)..T, (A s * F s + F s * A s) := by
    have hd : ∀ s, HasDerivAt (fun s => F s * F s) (A s * F s + F s * A s) s := fun s =>
      (hA.integral_hasStrictDerivAt 0 s).hasDerivAt.mul
        (hA.integral_hasStrictDerivAt 0 s).hasDerivAt
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((by fun_prop : Continuous fun s => A s * F s + F s * A s).intervalIntegrable _ _)]
    simp [hFdef]
  have hAF : ∫ s in (0 : ℝ)..T, A s * F s = (1 / 2 : ℝ) • (F T * F T) + Ω₂ := by
    rw [hsq, hΩ₂, ← smul_add, ← integral_add
      ((by fun_prop : Continuous fun s => A s * F s + F s * A s).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s => A s * F s - F s * A s).intervalIntegrable _ _),
      ← intervalIntegral.integral_smul]
    congr 1
    funext s
    module
  have hR := norm_sub_one_sub_integrals_le hA hY hY0 hAb
    (fun s _ => CStarRing.norm_le_one_of_mem_unitary (hYu s)) (right_mem_Icc.2 hT)
  change ‖Y T - 1 - F T - ∫ s in (0 : ℝ)..T, A s * F s‖ ≤ x ^ 3 / 6 at hR
  have hE := norm_exp_sub_one_sub_sub_le hΩskew
  have e : Y T - exp (F T + Ω₂)
      = (Y T - 1 - F T - ∫ s in (0 : ℝ)..T, A s * F s)
        - (exp (F T + Ω₂) - 1 - (F T + Ω₂) - (1 / 2 : ℝ) • ((F T + Ω₂) * (F T + Ω₂)))
        - (1 / 2 : ℝ) • (F T * Ω₂ + Ω₂ * F T + Ω₂ * Ω₂) := by
    rw [hAF]
    simp only [add_mul, mul_add]
    module
  have hx2 : x ^ 2 ≤ x := pow_le_of_le_one hx0 h1 two_ne_zero
  have hx4 : x ^ 4 ≤ x ^ 3 := pow_le_pow_of_le_one hx0 h1 (by norm_num)
  have hΩn : ‖F T + Ω₂‖ ≤ 3 / 2 * x :=
    (norm_add_le _ _).trans (by linarith)
  have hcross : ‖F T * Ω₂ + Ω₂ * F T + Ω₂ * Ω₂‖ ≤ x ^ 3 + x ^ 4 / 4 := by
    refine (norm_add₃_le).trans ?_
    refine (add_le_add_three (norm_mul_le_of hFT hΩb) (norm_mul_le_of hΩb hFT)
      (norm_mul_le_of hΩb hΩb)).trans_eq ?_
    ring
  have hE' : ‖exp (F T + Ω₂) - 1 - (F T + Ω₂) - (1 / 2 : ℝ) • ((F T + Ω₂) * (F T + Ω₂))‖
      ≤ (3 / 2 * x) ^ 3 / 6 :=
    hE.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hΩn 3) (by norm_num))
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
  have h4 : (3 / 2 * x) ^ 3 = 27 / 8 * x ^ 3 := by ring
  linarith

end Unitary

end PhysicsMath.Mathematics

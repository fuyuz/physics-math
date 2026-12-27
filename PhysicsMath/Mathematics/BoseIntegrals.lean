module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.NumberTheory.ZetaValues

/-!
# Integrals of the functions that occur in Bose statistics

`ζ(s) = ∑ₙ 1/n^s` below; the term `n = 0` vanishes.

## Main results
- `integral_rpow_div_exp_sub_one`: `∫₀^∞ x^(s-1)/(eˣ - 1) dx = Γ(s) ζ(s)` for `s > 1`
- `integral_rpow_mul_neg_log_one_sub_exp`: `∫₀^∞ x^(s-1) (-log (1 - e⁻ˣ)) dx = Γ(s) ζ(s+1)` for
  `s > 0`
- `integral_cube_div_exp_sub_one`: `∫₀^∞ x³/(eˣ - 1) dx = π⁴/15`
- `integral_sq_mul_neg_log_one_sub_exp`: `∫₀^∞ x² (-log (1 - e⁻ˣ)) dx = π⁴/45`
- `exists_isMaxOn_cube_div_exp_sub_one`: `x³/(eˣ - 1)` has its maximum on `(0, ∞)` at the solution
  of `x = 3 (1 - e⁻ˣ)`, which lies between `log 3` and `3`
-/

@[expose] public section

open Real MeasureTheory Set

namespace PhysicsMath.Mathematics

/-- A series of nonnegative functions whose integrals have a summable series may be integrated term
by term. -/
private theorem integral_eq_of_hasSum {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {c : ℕ → ℝ} {C : ℝ}
    (hf0 : ∀ n, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f n x)
    (hF : ∀ x ∈ Ioi (0 : ℝ), HasSum (fun n => f n x) (F x))
    (hint : ∀ n, IntegrableOn (f n) (Ioi 0)) (hc : ∀ n, ∫ x in Ioi 0, f n x = c n)
    (hC : HasSum c C) : ∫ x in Ioi 0, F x = C := by
  have hnorm : ∀ n, ∫ x in Ioi 0, ‖f n x‖ = c n := fun n => by
    rw [← hc n]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => norm_of_nonneg (hf0 n x hx)
  have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) hint
    (hC.summable.congr fun n => (hnorm n).symm)
  have h' : ∫ x in Ioi 0, ∑' n, f n x = ∫ x in Ioi 0, F x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => (hF x hx).tsum_eq
  rw [← h']
  exact h.unique (hC.congr_fun hc)

private theorem exp_nat_mul_add (n : ℕ) (x : ℝ) :
    exp (-x) * exp (-x) ^ n = exp (-(((n : ℝ) + 1) * x)) := by
  rw [← exp_natCast_mul, ← exp_add]
  ring_nf

private theorem integrableOn_rpow_mul_exp {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    IntegrableOn (fun x => x ^ (s - 1) * exp (-(r * x))) (Ioi 0) := by
  by_contra h
  have h1 := integral_rpow_mul_exp_neg_mul_Ioi hs hr
  rw [integral_undef h] at h1
  have := Gamma_pos_of_pos hs
  have : 0 < (1 / r) ^ s := rpow_pos_of_pos (by positivity) _
  exact (mul_pos ‹0 < (1 / r) ^ s› ‹0 < Gamma s›).ne h1

private theorem summable_nat_succ_rpow {s : ℝ} (hs : 1 < s) :
    Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s := by
  have h := (summable_nat_add_iff 1).mpr (summable_one_div_nat_rpow.mpr hs)
  simpa only [Nat.cast_add, Nat.cast_one] using h

private theorem tsum_nat_succ_rpow {s : ℝ} (hs : 1 < s) :
    ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s = ∑' n : ℕ, 1 / (n : ℝ) ^ s := by
  rw [(summable_one_div_nat_rpow.mpr hs).tsum_eq_zero_add]
  simp [zero_rpow (zero_lt_one.trans hs).ne']

private theorem exp_neg_lt_one {x : ℝ} (hx : 0 < x) : exp (-x) < 1 :=
  exp_lt_one_iff.mpr (neg_neg_of_pos hx)

/-- **The Bose integral**: `∫₀^∞ x^(s-1)/(eˣ - 1) dx = Γ(s) ζ(s)` for `s > 1`. -/
theorem integral_rpow_div_exp_sub_one {s : ℝ} (hs : 1 < s) :
    ∫ x in Ioi 0, x ^ (s - 1) / (exp x - 1) = Gamma s * ∑' n : ℕ, 1 / (n : ℝ) ^ s := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  refine integral_eq_of_hasSum
    (f := fun n x => x ^ (s - 1) * exp (-(((n : ℝ) + 1) * x)))
    (c := fun n => Gamma s * (1 / ((n : ℝ) + 1) ^ s)) ?_ ?_ ?_ ?_ ?_
  · intro n x hx
    exact mul_nonneg (rpow_nonneg (le_of_lt hx) _) (exp_pos _).le
  · intro x hx
    have h := (hasSum_geometric_of_lt_one (exp_pos (-x)).le (exp_neg_lt_one hx)).mul_left
      (x ^ (s - 1) * exp (-x))
    have hval : x ^ (s - 1) * exp (-x) * (1 - exp (-x))⁻¹ = x ^ (s - 1) / (exp x - 1) := by
      have h1 : 1 < exp x := one_lt_exp_iff.mpr hx
      have h2 := (sub_pos.mpr h1).ne'
      rw [exp_neg]
      generalize exp x = y at h1 h2 ⊢
      have h3 : y ≠ 0 := (zero_lt_one.trans h1).ne'
      field_simp
    rw [hval] at h
    refine h.congr_fun fun n => ?_
    rw [mul_assoc, ← exp_nat_mul_add]
  · intro n
    exact integrableOn_rpow_mul_exp hs0 (by positivity)
  · intro n
    rw [integral_rpow_mul_exp_neg_mul_Ioi hs0 (by positivity), div_rpow zero_le_one (by positivity),
      one_rpow, mul_comm]
  · rw [← tsum_nat_succ_rpow hs]
    exact (summable_nat_succ_rpow hs).hasSum.mul_left _

/-- `∫₀^∞ x^(s-1) (-log (1 - e⁻ˣ)) dx = Γ(s) ζ(s+1)` for `s > 0`. -/
theorem integral_rpow_mul_neg_log_one_sub_exp {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi 0, x ^ (s - 1) * -log (1 - exp (-x))
      = Gamma s * ∑' n : ℕ, 1 / (n : ℝ) ^ (s + 1) := by
  have hs1 : 1 < s + 1 := by linarith
  refine integral_eq_of_hasSum
    (f := fun n x => x ^ (s - 1) * exp (-(((n : ℝ) + 1) * x)) / ((n : ℝ) + 1))
    (c := fun n => Gamma s * (1 / ((n : ℝ) + 1) ^ (s + 1))) ?_ ?_ ?_ ?_ ?_
  · intro n x hx
    exact div_nonneg (mul_nonneg (rpow_nonneg (le_of_lt hx) _) (exp_pos _).le) (by positivity)
  · intro x hx
    have h := (hasSum_pow_div_log_of_abs_lt_one (x := exp (-x))
      (by rw [abs_of_pos (exp_pos _)]; exact exp_neg_lt_one hx)).mul_left (x ^ (s - 1))
    refine h.congr_fun fun n => ?_
    rw [mul_div_assoc, pow_succ', exp_nat_mul_add]
  · intro n
    exact (integrableOn_rpow_mul_exp hs (by positivity)).div_const _
  · intro n
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [integral_div, integral_rpow_mul_exp_neg_mul_Ioi hs hn, div_rpow zero_le_one hn.le,
      one_rpow, rpow_add_one hn.ne']
    field_simp
  · rw [← tsum_nat_succ_rpow hs1]
    exact (summable_nat_succ_rpow hs1).hasSum.mul_left _

private theorem tsum_one_div_rpow_four : ∑' n : ℕ, 1 / (n : ℝ) ^ (4 : ℝ) = π ^ 4 / 90 := by
  rw [← hasSum_zeta_four.tsum_eq]
  exact tsum_congr fun n => by rw [← rpow_natCast (n : ℝ) 4]; norm_num

/-- `∫₀^∞ x³/(eˣ - 1) dx = π⁴/15`. -/
theorem integral_cube_div_exp_sub_one :
    ∫ x in Ioi (0 : ℝ), x ^ 3 / (exp x - 1) = π ^ 4 / 15 := by
  have h := integral_rpow_div_exp_sub_one (s := 4) (by norm_num)
  have h3 : (4 : ℝ) - 1 = (3 : ℕ) := by norm_num
  have hG : Gamma 4 = 6 := by
    rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [h3, tsum_one_div_rpow_four, hG] at h
  simp only [rpow_natCast] at h
  rw [h]
  ring

/-- `∫₀^∞ x² (-log (1 - e⁻ˣ)) dx = π⁴/45`. -/
theorem integral_sq_mul_neg_log_one_sub_exp :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * -log (1 - exp (-x)) = π ^ 4 / 45 := by
  have h := integral_rpow_mul_neg_log_one_sub_exp (s := 3) (by norm_num)
  have h2 : (3 : ℝ) - 1 = (2 : ℕ) := by norm_num
  have h4 : (3 : ℝ) + 1 = 4 := by norm_num
  have hG : Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [h2, h4, tsum_one_div_rpow_four, hG] at h
  simp only [rpow_natCast] at h
  rw [h]
  ring

/-! ### The maximum of `x³/(eˣ - 1)` -/

private theorem hasDerivAt_aux (x : ℝ) :
    HasDerivAt (fun x => 3 * (1 - exp (-x)) - x) (3 * exp (-x) - 1) x := by
  have h := ((((hasDerivAt_neg x).exp).const_sub 1).const_mul 3).sub (hasDerivAt_id x)
  exact h.congr_deriv (by ring)

private theorem strictMonoOn_aux :
    StrictMonoOn (fun x => 3 * (1 - exp (-x)) - x) (Icc 0 (log 3)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_aux x).deriv, exp_neg]
  have h : exp x < 3 := (lt_log_iff_exp_lt three_pos).mp hx.2
  have : (3 : ℝ)⁻¹ < (exp x)⁻¹ := (inv_lt_inv₀ three_pos (exp_pos x)).mpr h
  linarith

private theorem strictAntiOn_aux :
    StrictAntiOn (fun x => 3 * (1 - exp (-x)) - x) (Ici (log 3)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (by fun_prop) fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_aux x).deriv, exp_neg]
  have h : 3 < exp x := (log_lt_iff_lt_exp three_pos).mp hx
  have : (exp x)⁻¹ < 3⁻¹ := (inv_lt_inv₀ (exp_pos x) three_pos).mpr h
  linarith

/-- `x = 3 (1 - e⁻ˣ)` has a solution between `log 3` and `3`, the only positive one, and
`3 (1 - e⁻ˣ) - x` is positive before it and negative after it. -/
private theorem exists_root_aux :
    ∃ a, log 3 < a ∧ a < 3 ∧ a = 3 * (1 - exp (-a)) ∧
      (∀ x, 0 < x → x < a → x < 3 * (1 - exp (-x))) ∧
      ∀ x, a < x → 3 * (1 - exp (-x)) < x := by
  set f := fun x : ℝ => 3 * (1 - exp (-x)) - x with hf
  have hlog0 : 0 < log 3 := log_pos (by norm_num)
  have hlog3 : log 3 < 3 := (log_lt_sub_one_of_pos three_pos (by norm_num)).trans (by norm_num)
  have h0 : f 0 = 0 := by simp [hf]
  have hpos : 0 < f (log 3) := by
    have := strictMonoOn_aux (left_mem_Icc.mpr hlog0.le) (right_mem_Icc.mpr hlog0.le) hlog0
    rw [← hf] at this
    linarith
  have hneg : f 3 < 0 := by
    have := exp_pos (-3 : ℝ)
    simp only [hf]; linarith
  obtain ⟨a, ⟨ha1, ha2⟩, ha⟩ := intermediate_value_Ioo' hlog3.le
    (f := f) (by simp only [hf]; fun_prop) ⟨hneg, hpos⟩
  have ha' : 3 * (1 - exp (-a)) - a = 0 := ha
  refine ⟨a, ha1, ha2, by linarith, fun x hx hxa => ?_, fun x hax => ?_⟩
  · have : 0 < f x := by
      rcases le_or_gt x (log 3) with h | h
      · have := strictMonoOn_aux (left_mem_Icc.mpr hlog0.le) ⟨hx.le, h⟩ hx
        rw [← hf] at this
        linarith
      · have := strictAntiOn_aux (mem_Ici.mpr h.le) (mem_Ici.mpr ha1.le) hxa
        rw [← hf] at this
        linarith
    simp only [hf] at this; linarith
  · have := strictAntiOn_aux (mem_Ici.mpr ha1.le) (mem_Ici.mpr (ha1.trans hax).le) hax
    rw [← hf] at this
    have : f x < 0 := by linarith
    simp only [hf] at this; linarith

private theorem hasDerivAt_cube_div {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => x ^ 3 / (exp x - 1))
      (x ^ 2 * exp x * (3 * (1 - exp (-x)) - x) / (exp x - 1) ^ 2) x := by
  have h1 : exp x - 1 ≠ 0 := (sub_pos.mpr (one_lt_exp_iff.mpr hx)).ne'
  refine ((hasDerivAt_pow 3 x).div ((hasDerivAt_exp x).sub_const 1) h1).congr_deriv ?_
  have h2 : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  congr 1
  push_cast
  linear_combination 3 * x ^ 2 * h2

/-- **The maximum of `x³/(eˣ - 1)`** on `(0, ∞)` is at the solution `a` of `a = 3 (1 - e⁻ᵃ)`, which
lies between `log 3` and `3`; it is the only positive solution. -/
theorem exists_isMaxOn_cube_div_exp_sub_one :
    ∃ a, log 3 < a ∧ a < 3 ∧ a = 3 * (1 - exp (-a)) ∧
      (∀ x, 0 < x → x = 3 * (1 - exp (-x)) → x = a) ∧
      IsMaxOn (fun x : ℝ => x ^ 3 / (exp x - 1)) (Ioi 0) a := by
  obtain ⟨a, ha1, ha2, ha, hlt, hgt⟩ := exists_root_aux
  have ha0 : 0 < a := (log_pos (by norm_num : (1 : ℝ) < 3)).trans ha1
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 / (exp x - 1)) (Ioi 0) := fun x hx =>
    (hasDerivAt_cube_div hx).continuousAt.continuousWithinAt
  have hsign : ∀ x, 0 < x → 0 ≤ x ^ 2 * exp x / (exp x - 1) ^ 2 := fun x _ =>
    div_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le) (sq_nonneg _)
  refine ⟨a, ha1, ha2, ha, fun x hx h => ?_, fun x hx => ?_⟩
  · rcases lt_trichotomy x a with h' | h' | h'
    · exact absurd h (hlt x hx h').ne
    · exact h'
    · exact absurd h (hgt x h').ne'
  · rcases le_total x a with h | h
    · have hmono : MonotoneOn (fun x : ℝ => x ^ 3 / (exp x - 1)) (Ioc 0 a) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
          (hcont.mono Ioc_subset_Ioi_self)
          (fun y hy => (hasDerivAt_cube_div (interior_subset hy).1).hasDerivWithinAt)
          fun y hy => ?_
        rw [interior_Ioc] at hy
        rw [mul_div_right_comm]
        exact mul_nonneg (hsign y hy.1) (sub_nonneg.mpr (hlt y hy.1 hy.2).le)
      exact hmono ⟨hx, h⟩ (right_mem_Ioc.mpr ha0) h
    · have hanti : AntitoneOn (fun x : ℝ => x ^ 3 / (exp x - 1)) (Ici a) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
          (hcont.mono fun y hy => ha0.trans_le hy)
          (fun y hy => (hasDerivAt_cube_div
            (ha0.trans_le (mem_Ici.mp (interior_subset hy)))).hasDerivWithinAt)
          fun y hy => ?_
        rw [interior_Ici] at hy
        rw [mul_div_right_comm]
        exact mul_nonpos_of_nonneg_of_nonpos (hsign y (ha0.trans hy))
          (sub_nonpos.mpr (hgt y hy).le)
      exact hanti self_mem_Ici h h

end PhysicsMath.Mathematics

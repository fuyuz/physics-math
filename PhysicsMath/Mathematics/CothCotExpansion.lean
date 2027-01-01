module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PhysicsMath.Mathematics.CothBounds
public import PhysicsMath.Mathematics.TrigTaylor

/-!
# `x coth x`, `x cot x` and their product at the origin

With the value `1` at `0`, `x coth x = 1 + x²/3 - x⁴/45 + o(x⁴)` and
`x cot x = 1 - x²/3 - x⁴/45 + o(x⁴)`, and hence

`(εx coth εx)(εy cot εy) = 1 + ε²(x² - y²)/3 - ε⁴(x⁴ + y⁴ + 5x²y²)/45 + o(ε⁴)`.

Pure analysis; no physical assumption is used.

## Main definitions
- `evenCoth`, `evenCot`

## Main results
- `isLittleO_evenCoth`, `isLittleO_evenCot`, `isLittleO_evenCoth_mul_evenCot`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real Filter Asymptotics
open scoped Topology

/-- `x coth x`, with its limit `1` at `0`. -/
noncomputable def evenCoth (x : ℝ) : ℝ := if x = 0 then 1 else x * (cosh x / sinh x)

/-- `x cot x`, with its limit `1` at `0`. -/
noncomputable def evenCot (x : ℝ) : ℝ := if x = 0 then 1 else x * (cos x / sin x)

@[simp] theorem evenCoth_zero : evenCoth 0 = 1 := by simp [evenCoth]

@[simp] theorem evenCot_zero : evenCot 0 = 1 := by simp [evenCot]

theorem evenCoth_of_ne_zero {x : ℝ} (hx : x ≠ 0) : evenCoth x = x * (cosh x / sinh x) := by
  rw [evenCoth, ite_eq_right hx]

private theorem evenCoth_abs (x : ℝ) : evenCoth |x| = evenCoth x := by
  rcases abs_choice x with h | h <;> rw [h]
  simp only [evenCoth, neg_eq_zero, cosh_neg, sinh_neg, div_neg, mul_neg, neg_mul, neg_neg]

/-- `x coth x = 1 + x²/3 - x⁴/45 + o(x⁴)`. -/
theorem isLittleO_evenCoth :
    (fun x => evenCoth x - (1 + x ^ 2 / 3 - x ^ 4 / 45)) =o[𝓝 0] fun x => x ^ 4 := by
  set g : ℝ → ℝ := fun x => evenCoth x - (1 + x ^ 2 / 3 - x ^ 4 / 45) with hg
  have hpos : Tendsto (fun x => g x / x ^ 4) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_mul_coth_sub_div_pow_four.add_const (1 / 45 : ℝ)
    rw [neg_add_cancel] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have := hx.ne'
    simp only [hg, evenCoth_of_ne_zero hx.ne']
    field_simp
    ring
  have hne : Tendsto (fun x => g x / x ^ 4) (𝓝[≠] 0) (𝓝 0) := by
    have habs : Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (continuous_abs.tendsto' 0 0 abs_zero).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact abs_pos.2 hx
    refine (hpos.comp habs).congr fun x => ?_
    simp only [hg, Function.comp_apply, evenCoth_abs, (by decide : Even 2).pow_abs,
      (by decide : Even 4).pow_abs]
  refine (isLittleO_iff_tendsto fun x hx => ?_).2 ?_
  · rw [pow_eq_zero_iff four_ne_zero] at hx
    simp [hx, hg]
  · refine Tendsto.mono_left ?_ (nhdsNE_sup_pure (0 : ℝ)).ge
    refine hne.sup ?_
    rw [tendsto_pure_left]
    intro s hs
    simpa using mem_of_mem_nhds hs

/-- `x cot x - (1 - x²/3 - x⁴/45) = O(x⁶)`. -/
theorem isBigO_evenCot :
    (fun x => evenCot x - (1 - x ^ 2 / 3 - x ^ 4 / 45)) =O[𝓝 0] fun x => x ^ 6 := by
  refine IsBigO.of_bound 8 ?_
  have h1 : ∀ᶠ x : ℝ in 𝓝 0, |x| ≤ 1 :=
    (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_le_const one_pos
  filter_upwards [h1] with x hx
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  have hax : 0 < |x| := abs_pos.2 h0
  obtain ⟨hc, hs⟩ := abs_cos_sin_sub_taylor_le hx
  set rc := cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) with hrc
  set rs := sin x - (x - x ^ 3 / 6 + x ^ 5 / 120) with hrs
  have hsin : |x| / 2 ≤ |sin x| := by
    have hpi : |x| ≤ π / 2 := hx.trans (by linarith [pi_gt_three])
    refine le_trans ?_ (mul_abs_le_abs_sin hpi)
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ hax.le
    rw [inv_eq_one_div, div_le_div_iff₀ two_pos pi_pos]
    linarith [pi_lt_four]
  have hsin0 : sin x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (half_pos hax) hsin)
  set P := 1 - x ^ 2 / 3 - x ^ 4 / 45 with hP
  have hx2 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 hx
  have hx4 : x ^ 4 ≤ 1 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]
    exact pow_le_one₀ (sq_nonneg x) hx2
  have hPb : |P| ≤ 2 := by
    rw [abs_le, hP]
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  have hnum : x * cos x - P * sin x
      = x ^ 7 * (-(1 / 720) - 1 / 1080 + x ^ 2 / 5400) + x * rc - P * rs := by
    rw [hrc, hrs, hP]
    ring
  have hbound : |x * cos x - P * sin x| ≤ 4 * |x| ^ 7 := by
    have a1 : |x ^ 7 * (-(1 / 720) - 1 / 1080 + x ^ 2 / 5400)| ≤ |x| ^ 7 * 1 := by
      rw [abs_mul, abs_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg x]
    have a2 : |x * rc| ≤ 1 * |x| ^ 7 := by
      rw [abs_mul]
      exact mul_le_mul hx hc (abs_nonneg _) zero_le_one
    have a3 : |P * rs| ≤ 2 * |x| ^ 7 := by
      rw [abs_mul]
      exact mul_le_mul hPb hs (abs_nonneg _) zero_le_two
    rw [hnum]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith
  have e : evenCot x - P = (x * cos x - P * sin x) / sin x := by
    rw [evenCot, ite_eq_right h0]
    field_simp
  rw [e, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow,
    div_le_iff₀ (abs_pos.2 hsin0)]
  refine hbound.trans ?_
  have := mul_le_mul_of_nonneg_left hsin (show 0 ≤ 8 * |x| ^ 6 by positivity)
  refine le_trans (le_of_eq ?_) this
  ring

/-- `x cot x = 1 - x²/3 - x⁴/45 + o(x⁴)`. -/
theorem isLittleO_evenCot :
    (fun x => evenCot x - (1 - x ^ 2 / 3 - x ^ 4 / 45)) =o[𝓝 0] fun x => x ^ 4 :=
  isBigO_evenCot.trans_isLittleO (isLittleO_pow_pow (by norm_num))

/-- **The product of `x coth x` and `y cot y`** up to the fourth order:
`1 + ε²(x² - y²)/3 - ε⁴(x⁴ + y⁴ + 5x²y²)/45 + o(ε⁴)`. -/
theorem isLittleO_evenCoth_mul_evenCot (x y : ℝ) :
    (fun ε => evenCoth (ε * x) * evenCot (ε * y)
        - (1 + ε ^ 2 * (x ^ 2 - y ^ 2) / 3
          - ε ^ 4 * (x ^ 4 + y ^ 4 + 5 * x ^ 2 * y ^ 2) / 45)) =o[𝓝 0] fun ε => ε ^ 4 := by
  have hscale : ∀ c : ℝ, Tendsto (fun ε : ℝ => ε * c) (𝓝 0) (𝓝 0) := fun c =>
    (continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul c)
  have hO : ∀ c : ℝ, (fun ε : ℝ => (ε * c) ^ 4) =O[𝓝 0] fun ε => ε ^ 4 := fun c => by
    simp only [mul_pow, mul_comm _ (c ^ 4)]
    exact (isBigO_refl _ _).const_mul_left _
  have h1 := (isLittleO_evenCoth.comp_tendsto (hscale x)).trans_isBigO (hO x)
  have h2 := (isLittleO_evenCot.comp_tendsto (hscale y)).trans_isBigO (hO y)
  simp only [Function.comp_def] at h1 h2
  set r₁ : ℝ → ℝ := fun ε => evenCoth (ε * x) - (1 + (ε * x) ^ 2 / 3 - (ε * x) ^ 4 / 45) with hr₁
  set r₂ : ℝ → ℝ := fun ε => evenCot (ε * y) - (1 - (ε * y) ^ 2 / 3 - (ε * y) ^ 4 / 45) with hr₂
  set A : ℝ → ℝ := fun ε => 1 + (ε * x) ^ 2 / 3 - (ε * x) ^ 4 / 45 with hA
  have hB : (fun ε => evenCot (ε * y)) =O[𝓝 0] fun _ => (1 : ℝ) := by
    have h0 : Tendsto r₂ (𝓝 0) (𝓝 0) :=
      h2.isBigO.trans_tendsto ((continuous_pow 4).tendsto' 0 0 (zero_pow four_ne_zero))
    have hp : Tendsto (fun ε : ℝ => 1 - (ε * y) ^ 2 / 3 - (ε * y) ^ 4 / 45) (𝓝 0) (𝓝 1) :=
      Continuous.tendsto' (by fun_prop) 0 1 (by norm_num)
    have h := h0.add hp
    refine (h.congr fun ε => ?_).isBigO_one ℝ
    simp only [hr₂, sub_add_cancel]
  have hAb : A =O[𝓝 0] fun _ => (1 : ℝ) :=
    (Continuous.tendsto (by fun_prop) 0).isBigO_one ℝ
  have hrest : (fun ε : ℝ => ε ^ 6 * (x ^ 4 * y ^ 2 / 135 - x ^ 2 * y ^ 4 / 135)
      + ε ^ 8 * (x ^ 4 * y ^ 4 / 2025)) =o[𝓝 0] fun ε => ε ^ 4 := by
    refine IsLittleO.add ?_ ?_
    · simp only [mul_comm _ (x ^ 4 * y ^ 2 / 135 - x ^ 2 * y ^ 4 / 135)]
      exact (isLittleO_pow_pow (by norm_num)).const_mul_left _
    · simp only [mul_comm _ (x ^ 4 * y ^ 4 / 2025)]
      exact (isLittleO_pow_pow (by norm_num)).const_mul_left _
  have p1 := h1.mul_isBigO hB
  have p2 := hAb.mul_isLittleO h2
  simp only [mul_one] at p1
  simp only [one_mul] at p2
  refine ((p1.add p2).add hrest).congr_left fun ε => ?_
  simp only [hr₁, hr₂, hA]
  ring

end PhysicsMath.Mathematics

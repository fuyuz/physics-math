module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Winding of a real-rooted polynomial along a level curve

Let `f z = ∏ (z + ν j)` with `ν j > 0`, and let `λ` with `Re λ < 0 < Im λ` be a solution of
`f λ = f 0`. The number `w = ∑ arg (λ + ν j) / 2π` is an integer. If it is larger than `1`, there is
another solution `z ≠ 0` of `f z = f 0` with `Re λ < Re z`: along the curve
`|f(-x + i y)| = max (f 0) |f(-x)|` the sum of the arguments changes continuously from `0` to
`2πw`, and where it is `2π` the function is real and at least `f 0`.

Pure mathematics; no physical assumption is used.

## Main results
- `exists_root_of_two_pi_lt`
-/

@[expose] public section

open Complex Finset Filter
open scoped Topology Real

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι]

/-- `|f(-x + i y)|²` for `f z = ∏ (z + ν j)`. -/
private def levelProduct (ν : ι → ℝ) (x y : ℝ) : ℝ := ∏ j, ((ν j - x) ^ 2 + y ^ 2)

private theorem continuous_levelProduct (ν : ι → ℝ) :
    Continuous fun q : ℝ × ℝ => levelProduct ν q.1 q.2 := by
  unfold levelProduct
  fun_prop

private theorem levelProduct_lt [Nonempty ι] (ν : ι → ℝ) (x : ℝ) {y y' : ℝ} (hy : 0 ≤ y)
    (hyy : y < y') : levelProduct ν x y < levelProduct ν x y' := by
  have h1 : y ^ 2 < y' ^ 2 := pow_lt_pow_left₀ hyy hy two_ne_zero
  have hpos : 0 < y' ^ 2 := (sq_nonneg y).trans_lt h1
  rcases le_or_gt (levelProduct ν x y) 0 with h2 | h2
  · refine h2.trans_lt (prod_pos fun j _ => ?_)
    positivity
  · refine prod_lt_prod₀ (fun j _ => ?_) (fun j _ => ?_) ⟨Classical.arbitrary ι, mem_univ _, ?_⟩
    · refine lt_of_le_of_ne (by positivity) fun h3 => h2.ne' ?_
      exact prod_eq_zero (mem_univ j) h3.symm
    · linarith
    · linarith

private theorem exists_level [Nonempty ι] (ν : ι → ℝ) (x : ℝ) {c : ℝ}
    (hc : levelProduct ν x 0 ≤ c) : ∃ y, 0 ≤ y ∧ levelProduct ν x y = c := by
  have hc' : 0 ≤ c := le_trans (prod_nonneg fun j _ => by positivity) hc
  have h1 : c ≤ levelProduct ν x (1 + c) := by
    have h2 : ∏ _j : ι, (1 + c) ^ 2 ≤ levelProduct ν x (1 + c) :=
      prod_le_prod₀ (fun _ _ => by positivity) fun j _ => le_add_of_nonneg_left (sq_nonneg _)
    rw [prod_const, card_univ] at h2
    refine le_trans ?_ h2
    have h3 : (1 : ℝ) ≤ (1 + c) ^ 2 := by nlinarith
    refine le_trans ?_ (le_self_pow₀ h3 Fintype.card_ne_zero)
    nlinarith
  have hcont : ContinuousOn (fun y => levelProduct ν x y) (Set.Icc 0 (1 + c)) :=
    ((continuous_levelProduct ν).comp (by fun_prop : Continuous fun y : ℝ => (x, y))).continuousOn
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 1 + c) hcont ⟨hc, h1⟩
  exact ⟨y, hy.1, he⟩

/-- The solution `y ≥ 0` of `|f(-x + i y)|² = c x` depends continuously on `x`. -/
private theorem continuous_level [Nonempty ι] (ν : ι → ℝ) {c Y : ℝ → ℝ} (hc : Continuous c)
    (hY0 : ∀ x, 0 ≤ Y x) (hY : ∀ x, levelProduct ν x (Y x) = c x) : Continuous Y := by
  have hg : ∀ y, Continuous fun x => levelProduct ν x y := fun y =>
    (continuous_levelProduct ν).comp (by fun_prop : Continuous fun x : ℝ => (x, y))
  have mono : ∀ x y y', 0 ≤ y → levelProduct ν x y < levelProduct ν x y' → 0 ≤ y' → y < y' :=
    fun x y y' _ h hy' => lt_of_not_ge fun h1 => h.not_ge (by
      rcases h1.eq_or_lt with h2 | h2
      · rw [h2]
      · exact (levelProduct_lt ν x hy' h2).le)
  refine continuous_iff_continuousAt.2 fun x₀ => Metric.tendsto_nhds.2 fun δ hδ => ?_
  have high : ∀ᶠ x in 𝓝 x₀, c x < levelProduct ν x (Y x₀ + δ) := by
    refine hc.continuousAt.eventually_lt (hg _).continuousAt ?_
    rw [← hY x₀]
    exact levelProduct_lt ν x₀ (hY0 x₀) (by linarith)
  have low : ∀ᶠ x in 𝓝 x₀, Y x₀ - δ < Y x := by
    rcases lt_or_ge (Y x₀ - δ) 0 with h1 | h1
    · exact Eventually.of_forall fun x => h1.trans_le (hY0 x)
    · have h2 : ∀ᶠ x in 𝓝 x₀, levelProduct ν x (Y x₀ - δ) < c x := by
        refine (hg _).continuousAt.eventually_lt hc.continuousAt ?_
        rw [← hY x₀]
        exact levelProduct_lt ν x₀ h1 (by linarith)
      exact h2.mono fun x h3 => mono x _ _ h1 (by rwa [hY]) (hY0 x)
  refine (high.and low).mono fun x ⟨h1, h2⟩ => ?_
  have h3 := mono x _ _ (hY0 x) (by rwa [hY]) (by linarith [hY0 x₀] : 0 ≤ Y x₀ + δ)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **A solution with a larger winding number is not the slowest one.** If `∏ (λ + ν j) = ∏ ν j`
with `ν j > 0`, `Re λ < 0 < Im λ` and `∑ arg (λ + ν j) > 2π`, then there is a solution `z ≠ 0` of
the same equation with `Re λ < Re z`. -/
theorem exists_root_of_two_pi_lt {ν : ι → ℝ} (hν : ∀ j, 0 < ν j) {lam : ℂ} (hre : lam.re < 0)
    (him : 0 < lam.im) (hF : ∏ j, (lam + ν j) = ∏ j, (ν j : ℂ))
    (harg : 2 * π < ∑ j, arg (lam + ν j)) :
    ∃ z : ℂ, z ≠ 0 ∧ lam.re < z.re ∧ ∏ j, (z + ν j) = ∏ j, (ν j : ℂ) := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [univ_eq_empty, sum_empty] at harg
    exact harg.not_gt Real.two_pi_pos
  have hprod : 0 < ∏ j, ν j := prod_pos fun j _ => hν j
  set c : ℝ → ℝ := fun x => max ((∏ j, ν j) ^ 2) (levelProduct ν x 0) with hc
  have hcc : Continuous c := continuous_const.max
    ((continuous_levelProduct ν).comp (by fun_prop : Continuous fun x : ℝ => (x, (0 : ℝ))))
  choose Y hY0 hY using fun x => exists_level ν x (le_max_right ((∏ j, ν j) ^ 2) _)
  have hYc := continuous_level ν hcc hY0 hY
  have uniq : ∀ x y y', 0 ≤ y → 0 ≤ y' → levelProduct ν x y = levelProduct ν x y' → y = y' :=
    fun x y y' h1 h2 h => by
      rcases lt_trichotomy y y' with h3 | h3 | h3
      · exact absurd h (levelProduct_lt ν x h1 h3).ne
      · exact h3
      · exact absurd h (levelProduct_lt ν x h2 h3).ne'
  set p : ℝ → ι → ℂ := fun x j => ⟨ν j - x, Y x⟩ with hp
  have hp1 : ∀ x j, ((-x : ℝ) + Y x * I : ℂ) + ν j = p x j := fun x j => by
    apply Complex.ext
    · simp only [hp, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
      ring
    · simp only [hp, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      ring
  have hnormsq : ∀ x, normSq (∏ j, p x j) = c x := fun x => by
    rw [map_prod]
    refine Eq.trans ?_ (hY x)
    exact prod_congr rfl fun j _ => by rw [normSq_apply]; ring
  have hcpos : ∀ x, 0 < c x := fun x => lt_max_of_lt_left (pow_pos hprod 2)
  have hp0 : ∀ x j, p x j ≠ 0 := fun x j h => (hcpos x).ne' (by
    rw [← hnormsq, prod_eq_zero (mem_univ j) h, map_zero])
  set θ : ℝ → ℝ := fun x => ∑ j, Real.arccos ((p x j).re / ‖p x j‖) with hθ
  have hθa : ∀ x, θ x = ∑ j, arg (p x j) := fun x => sum_congr rfl fun j _ =>
    (arg_of_im_nonneg_of_ne_zero (hY0 x) (hp0 x j)).symm
  have hpc : ∀ j, Continuous fun x => p x j := fun j => by
    have : (fun x => p x j) = fun x => ((-x : ℝ) + Y x * I : ℂ) + ν j := funext fun x =>
      (hp1 x j).symm
    rw [this]
    fun_prop
  have hθc : Continuous θ := continuous_finsetSum _ fun j _ => Real.continuous_arccos.comp
    ((continuous_re.comp (hpc j)).div (hpc j).norm fun x => norm_ne_zero_iff.2 (hp0 x j))
  have h0 : θ 0 = 0 := by
    have h1 : Y 0 = 0 := uniq 0 _ _ (hY0 0) le_rfl (by
      rw [hY, max_eq_right]
      refine le_of_eq ?_
      rw [levelProduct, ← prod_pow]
      exact prod_congr rfl fun j _ => by ring)
    rw [hθa]
    refine sum_eq_zero fun j _ => arg_eq_zero_iff.2 ⟨?_, h1⟩
    simp only [hp, sub_zero]
    exact (hν j).le
  have hYlam : Y (-lam.re) = lam.im := by
    refine uniq (-lam.re) _ _ (hY0 _) him.le ?_
    have h1 : levelProduct ν (-lam.re) lam.im = (∏ j, ν j) ^ 2 := by
      have h2 := congrArg normSq hF
      rw [map_prod, map_prod, prod_congr rfl fun j _ => normSq_ofReal (ν j), prod_mul_distrib,
        ← sq] at h2
      rw [← h2]
      refine prod_congr rfl fun j _ => ?_
      rw [normSq_apply, add_re, add_im, ofReal_re, ofReal_im]
      ring
    rw [hY, h1, max_eq_left]
    rw [← h1]
    exact (levelProduct_lt ν _ le_rfl him).le
  have h1 : θ (-lam.re) = ∑ j, arg (lam + ν j) := by
    rw [hθa]
    refine sum_congr rfl fun j _ => ?_
    rw [← hp1, hYlam]
    congr 2
    apply Complex.ext <;> simp
  obtain ⟨x, hx, hx2⟩ := intermediate_value_Ioo (by linarith : (0 : ℝ) ≤ -lam.re)
    hθc.continuousOn (⟨by rw [h0]; exact Real.two_pi_pos, by rw [h1]; exact harg⟩ :
      2 * π ∈ Set.Ioo (θ 0) (θ (-lam.re)))
  have hreal : ∏ j, p x j = (√(c x) : ℝ) := by
    have h2 : ∏ j, p x j = ∏ j, ((‖p x j‖ : ℂ) * exp (arg (p x j) * I)) :=
      prod_congr rfl fun j _ => (norm_mul_exp_arg_mul_I _).symm
    rw [h2, prod_mul_distrib, ← exp_sum, ← sum_mul, ← ofReal_sum, ← hθa, hx2, ofReal_mul,
      ofReal_ofNat, exp_two_pi_mul_I, mul_one, ← ofReal_prod, ← norm_prod, ← hnormsq,
      ← Complex.norm_def]
  rcases le_or_gt (levelProduct ν x 0) ((∏ j, ν j) ^ 2) with h2 | h2
  · refine ⟨(-x : ℝ) + Y x * I, fun h3 => hx.1.ne' ?_, ?_, ?_⟩
    · have := congrArg re h3
      simpa using this
    · simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
      linarith [hx.2]
    · rw [prod_congr rfl fun j _ => hp1 x j, hreal]
      simp only [hc]
      rw [max_eq_left h2, Real.sqrt_sq hprod.le, ofReal_prod]
  · have h3 : Y x = 0 := uniq x _ _ (hY0 x) le_rfl (by rw [hY, max_eq_right h2.le])
    have h4 : ∏ j, ν j < ∏ j, (ν j - x) := by
      have h5 : ((∏ j, (ν j - x) : ℝ) : ℂ) = (√(c x) : ℝ) := by
        rw [← hreal, ofReal_prod]
        refine prod_congr rfl fun j _ => ?_
        apply Complex.ext
        · simp [hp]
        · simp [hp, h3]
      rw [ofReal_inj.1 h5, Real.lt_sqrt hprod.le]
      exact h2.trans_le (le_max_right _ _)
    obtain ⟨k, hk⟩ := Finite.exists_min ν
    set t := min (x / 2) (ν k / 2) with ht
    have ht0 : 0 < t := lt_min (by linarith [hx.1]) (by linarith [hν k])
    have htx : t < x := (min_le_left _ _).trans_lt (by linarith [hx.1])
    have h5 : ∏ j, (ν j - t) < ∏ j, ν j := by
      have h6 : ∀ j, 0 < ν j - t := fun j => by
        have := min_le_right (x / 2) (ν k / 2)
        linarith [hk j, hν k]
      exact prod_lt_prod₀ (fun j _ => h6 j) (fun j _ => by linarith) ⟨k, mem_univ k, by linarith⟩
    obtain ⟨s, hs, hs2⟩ := intermediate_value_Ioo htx.le
      (by fun_prop : ContinuousOn (fun s => ∏ j, (ν j - s)) (Set.Icc t x)) ⟨h5, h4⟩
    refine ⟨(-s : ℝ), ofReal_ne_zero.2 (by linarith [hs.1]), ?_, ?_⟩
    · rw [ofReal_re]
      linarith [hs.2, hx.2]
    · rw [← ofReal_prod, ← hs2, ofReal_prod]
      refine prod_congr rfl fun j _ => ?_
      push_cast
      ring

end PhysicsMath.Mathematics

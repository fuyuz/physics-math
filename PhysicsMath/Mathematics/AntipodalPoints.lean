module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Wirtinger's inequality from two antipodal points

The inequality `∫ u² ≤ ∫ u'²` on a circle of the length `2π` holds for every function `u` that
vanishes at two antipodal points: if these are the zeros of `sin φ`, then
`u'² - u² = (u² cot φ)' + (u' - u cot φ)²`. A continuous function on the circle takes the same value
at two antipodal points, so `u` can be a function of it minus a constant. Here are the parts of this
argument for a circle that consists of finitely many pieces, each with its own parameter. Pure
mathematics; no physical assumption is used.

## Main results
- `exists_hasDerivAt_sq_mul_cot`: `u² cot φ` is differentiable, also at the zeros of `sin φ`, and
  the inequality for its derivative
- `exists_continuous_glue`: functions on consecutive pieces form one continuous function
- `exists_antipodal`: a continuous function takes the same value at two antipodal points
-/

@[expose] public section

open Set Real

namespace PhysicsMath.Mathematics

/-- **The integrand of Wirtinger's inequality.** If `u` vanishes wherever `sin φ` does, then
`u² cot φ` is differentiable, and its derivative is at most `u'² / φ' - u² φ'`. -/
theorem exists_hasDerivAt_sq_mul_cot {u φ : ℝ → ℝ} {u' φ' x : ℝ} (hu : HasDerivAt u u' x)
    (hφ : HasDerivAt φ φ' x) (hφ' : 0 < φ') (h0 : sin (φ x) = 0 → u x = 0) :
    ∃ y, HasDerivAt (fun x => u x ^ 2 * (cos (φ x) / sin (φ x))) y x
      ∧ y ≤ u' ^ 2 / φ' - u x ^ 2 * φ' := by
  by_cases hs : sin (φ x) = 0
  · have hux := h0 hs
    have hc : cos (φ x) ≠ 0 := fun hc => by
      have := sin_sq_add_cos_sq (φ x)
      rw [hs, hc] at this
      norm_num at this
    refine ⟨u' ^ 2 / φ', ?_, by rw [hux]; simp⟩
    have h1 := hasDerivAt_iff_tendsto_slope.1 hu
    have h2 := hasDerivAt_iff_tendsto_slope.1 hφ.sin
    have h3 : Filter.Tendsto (fun x => cos (φ x)) (nhdsWithin x {x}ᶜ) (nhds (cos (φ x))) :=
      hφ.cos.continuousAt.continuousWithinAt
    rw [hasDerivAt_iff_tendsto_slope]
    have h4 := ((h1.pow 2).mul h3).div h2 (mul_ne_zero hc hφ'.ne')
    have h5 : u' ^ 2 * cos (φ x) / (cos (φ x) * φ') = u' ^ 2 / φ' := by
      field_simp
    rw [h5] at h4
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hyx : y - x ≠ 0 := sub_ne_zero.2 hy
    simp only [Pi.div_apply, slope_def_field, hux, hs, sub_zero, div_zero, mul_zero]
    by_cases hsy : sin (φ y) = 0
    · rw [hsy]
      simp
    · field_simp
  · refine ⟨_, (hu.pow 2).mul (hφ.cos.div hφ.sin hs), ?_⟩
    have h2 : 0 ≤ (u' - u x * φ' * (cos (φ x) / sin (φ x))) ^ 2 / φ' := by positivity
    refine le_of_sub_nonneg (h2.trans_eq ?_)
    push_cast
    rw [Pi.pow_apply]
    field_simp
    ring

/-- A function of `x ∈ [p, e]` is a continuous function of `φ x`, if `φ` is continuous and strictly
increasing; outside of the values of `φ` it is continued as a constant. -/
private theorem exists_continuous_comp {p e : ℝ} {φ g : ℝ → ℝ} (hpe : p ≤ e)
    (hφ : ContinuousOn φ (Icc p e)) (hm : StrictMonoOn φ (Icc p e))
    (hg : ContinuousOn g (Icc p e)) : ∃ G : ℝ → ℝ, Continuous G
      ∧ (∀ x ∈ Icc p e, G (φ x) = g x) ∧ (∀ s ≤ φ p, G s = g p) ∧ ∀ s, φ e ≤ s → G s = g e := by
  have hp := left_mem_Icc.2 hpe
  have he := right_mem_Icc.2 hpe
  have hφpe : φ p ≤ φ e := hm.monotoneOn hp he hpe
  let f : Icc p e → Icc (φ p) (φ e) := fun x =>
    ⟨φ x, hm.monotoneOn hp x.2 x.2.1, hm.monotoneOn x.2 he x.2.2⟩
  have hf : StrictMono f := fun x y h => hm x.2 y.2 h
  have hs : Function.Surjective f := fun y => by
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hpe hφ y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let E := hf.orderIsoOfSurjective f hs
  have key : ∀ s (x : Icc p e), projIcc _ _ hφpe s = f x →
      g (E.symm (projIcc _ _ hφpe s)) = g x := fun s x h => by
    rw [h, show f x = E x from rfl, OrderIso.symm_apply_apply]
  refine ⟨fun s => g (E.symm (projIcc _ _ hφpe s)), ?_, fun x hx => ?_, fun s hs => ?_,
    fun s hs => ?_⟩
  · exact (continuousOn_iff_continuous_domRestrict.1 hg).comp
      (E.symm.continuous.comp continuous_projIcc)
  · exact key _ ⟨x, hx⟩ (projIcc_of_mem _ (f ⟨x, hx⟩).2)
  · exact key _ ⟨p, hp⟩ (projIcc_of_le_left _ hs)
  · exact key _ ⟨e, he⟩ (projIcc_of_right_le _ hs)

/-- **Glueing.** The intervals `[p n, e n]` are passed one after another, with the phase `φ n` and
the function `g n` on the interval `n`. If the values of the functions agree where the intervals
meet, they are the values of one continuous function `W` of the total phase. -/
theorem exists_continuous_glue {p e v Φ : ℕ → ℝ} {φ g : ℕ → ℝ → ℝ} (hpe : ∀ n, p n ≤ e n)
    (hφ : ∀ n, ContinuousOn (φ n) (Icc (p n) (e n)))
    (hm : ∀ n, StrictMonoOn (φ n) (Icc (p n) (e n)))
    (hg : ∀ n, ContinuousOn (g n) (Icc (p n) (e n))) (hgp : ∀ n, g n (p n) = v n)
    (hge : ∀ n, g n (e n) = v (n + 1)) (hΦ : ∀ n, Φ (n + 1) = Φ n + (φ n (e n) - φ n (p n)))
    (N : ℕ) : ∃ W : ℝ → ℝ, Continuous W ∧ (∀ s, Φ N ≤ s → W s = v N)
      ∧ ∀ n < N, ∀ x ∈ Icc (p n) (e n), W (Φ n + (φ n x - φ n (p n))) = g n x := by
  induction N with
  | zero => exact ⟨fun _ => v 0, continuous_const, fun _ _ => rfl, fun n hn => absurd hn (by simp)⟩
  | succ N ih =>
    obtain ⟨W, hW, hWr, hWn⟩ := ih
    obtain ⟨G, hG, hGn, hGl, hGr⟩ := exists_continuous_comp (hpe N) (hφ N) (hm N) (hg N)
    have hmono : Monotone Φ := monotone_nat_of_le_succ fun n => by
      rw [hΦ]
      have := (hm n).monotoneOn (left_mem_Icc.2 (hpe n)) (right_mem_Icc.2 (hpe n)) (hpe n)
      linarith
    refine ⟨fun s => W s + G (s - Φ N + φ N (p N)) - v N, by fun_prop, fun s hs => ?_,
      fun n hn x hx => ?_⟩
    · have h1 := hmono (Nat.le_succ N)
      rw [Nat.succ_eq_add_one] at h1
      beta_reduce
      rw [hWr s (h1.trans hs), hGr _ (by rw [hΦ] at hs; linarith), hge]
      ring
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | rfl
      · have h1 := hmono (Nat.succ_le_of_lt h)
        have h2 := (hm n).monotoneOn hx (right_mem_Icc.2 (hpe n)) hx.2
        rw [Nat.succ_eq_add_one, hΦ] at h1
        beta_reduce
        rw [hWn n h x hx, hGl _ (by linarith), hgp]
        ring
      · have h1 := (hm n).monotoneOn (left_mem_Icc.2 (hpe n)) hx hx.1
        beta_reduce
        rw [hWr _ (by linarith), show Φ n + (φ n x - φ n (p n)) - Φ n + φ n (p n) = φ n x by ring,
          hGn x hx]
        ring

/-- **Antipodal points.** A continuous function with `W 0 = W (2π)` takes the same value `h` at all
points of `[0, 2π]` that differ from a suitable `s₀` by a multiple of `π`. -/
theorem exists_antipodal {W : ℝ → ℝ} (hW : Continuous W) (h0 : W 0 = W (2 * π)) :
    ∃ s₀ h : ℝ, ∀ s ∈ Icc 0 (2 * π), sin (s - s₀) = 0 → W s = h := by
  have hπ := pi_pos
  obtain ⟨s₀, hs, h1⟩ : ∃ s₀ ∈ Icc 0 π, W s₀ - W (s₀ + π) = 0 := by
    have hc : ContinuousOn (fun s => W s - W (s + π)) (uIcc 0 π) := by fun_prop
    have h2 := intermediate_value_uIcc hc
    have h3 : (0 : ℝ) ∈ uIcc (W 0 - W (0 + π)) (W π - W (π + π)) := by
      rw [zero_add, ← two_mul, ← h0, ← neg_sub (W 0) (W π), mem_uIcc]
      rcases le_total 0 (W 0 - W π) with h | h
      · exact Or.inr ⟨neg_nonpos.2 h, h⟩
      · exact Or.inl ⟨h, neg_nonneg.2 h⟩
    obtain ⟨s, hs, h⟩ := h2 h3
    rw [uIcc_of_le hπ.le] at hs
    exact ⟨s, hs, h⟩
  refine ⟨s₀, W s₀, fun s hs' hsin => ?_⟩
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hsin
  have hk1 : (-1 : ℝ) ≤ k := by
    by_contra h
    have : (k : ℝ) * π < -1 * π := mul_lt_mul_of_pos_right (not_le.1 h) hπ
    linarith [hs'.1, hs.2]
  have hk2 : (k : ℝ) ≤ 2 := by
    by_contra h
    have : 2 * π < (k : ℝ) * π := mul_lt_mul_of_pos_right (not_le.1 h) hπ
    linarith [hs'.2, hs.1]
  have hk1' : -1 ≤ k := by exact_mod_cast hk1
  have hk2' : k ≤ 2 := by exact_mod_cast hk2
  interval_cases k
  · push_cast at hk
    have e1 : s₀ = π := by linarith [hs'.1, hs.2]
    have e2 : s = 0 := by linarith
    rw [e2, h0, e1, two_mul]
    rw [e1] at h1
    linarith
  · push_cast at hk
    rw [show s = s₀ by linarith]
  · push_cast at hk
    rw [show s = s₀ + π by linarith]
    linarith
  · push_cast at hk
    have e1 : s₀ = 0 := by linarith [hs'.2, hs.1]
    rw [show s = 2 * π by linarith, e1, h0]

end PhysicsMath.Mathematics

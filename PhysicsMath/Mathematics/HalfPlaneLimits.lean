module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A bounded holomorphic function in a half-plane has equal limits of its imaginary part

Let `g` be bounded, continuous on the closed and holomorphic on the open upper half-plane, with
`Im g(x) → α` for `x → +∞` and `Im g(x) → β` for `x → -∞`. Then `α = β`. Pure mathematics; no
physical assumption is used.

With `λ = (β - α)/π` the function `h(z) = g(z) - λ log(z + i)` has a bounded imaginary part with
the limit `α` at both ends of the real axis; by the theorem of Phragmén and Lindelöf
`Im h(z) → α` in the whole half-plane; by the theorem of Borel and Carathéodory then
`h'(iR) = o(1/R)`, so that `h(iR) = o(log R)`; since `g` is bounded, `λ = 0`.

## Main results
- `tendsto_im_of_upperHalfPlane`: the imaginary part in the whole half-plane
- `eq_of_tendsto_im_of_upperHalfPlane`

-/

@[expose] public section

open Complex Set Filter Metric
open scoped Real Topology ComplexConjugate

namespace PhysicsMath.Mathematics

/-- **Phragmén and Lindelöf for the upper half-plane**: a bounded holomorphic function that is
continuous up to the real axis is bounded by its bound there. -/
private theorem norm_le_of_norm_ofReal_le {f : ℂ → ℂ} {M C : ℝ}
    (hc : ContinuousOn f {z | 0 ≤ z.im}) (hd : DifferentiableOn ℂ f {z | 0 < z.im})
    (hM : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ M) (haxis : ∀ x : ℝ, ‖f x‖ ≤ C) {z : ℂ}
    (hz : 0 ≤ z.im) : ‖f z‖ ≤ C := by
  -- the half-plane turned to `0 < re`
  have hmaps : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ (I * w).im := fun w hw => by simpa
  have hdc : DiffContOnCl ℂ (fun w => f (I * w)) {w | 0 < w.re} := by
    refine ⟨hd.comp (differentiable_id.const_mul I).differentiableOn
      fun w (hw : 0 < w.re) => by simpa, ?_⟩
    rw [closure_setOfPred_lt_re]
    exact hc.comp (continuous_const.mul continuous_id).continuousOn hmaps
  have hax : ∀ t : ℝ, ‖f (I * (t * I))‖ ≤ C := fun t => by
    have e : I * ((t : ℂ) * I) = ((-t : ℝ) : ℂ) := by
      push_cast
      linear_combination (t : ℂ) * I_sq
    rw [e]
    exact haxis _
  have hbdd : ∃ c < (2 : ℝ), ∃ B, (fun w => f (I * w))
      =O[Bornology.cobounded ℂ ⊓ 𝓟 {w | 0 < w.re}] fun w => Real.exp (B * ‖w‖ ^ c) := by
    refine ⟨0, two_pos, 0, Asymptotics.IsBigO.of_bound M ?_⟩
    refine eventually_inf_principal.2 (.of_forall fun w (hw : 0 < w.re) => ?_)
    simpa using hM _ (hmaps w hw.le)
  have hre : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖f (I * x)‖ := by
    refine isBoundedUnder_of_eventually_le (a := M) ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact hM _ (hmaps _ (by simpa))
  have h := PhragmenLindelof.right_half_plane_of_bounded_on_real (z := -I * z) hdc hbdd hre hax
    (by simpa)
  have e : I * (-I * z) = z := by linear_combination (-z) * I_sq
  rwa [e] at h

/-- The factor `z/(z + iK)` is at most one in the closed upper half-plane. -/
private theorem norm_le_norm_add_mul_I {K : ℝ} (hK : 0 ≤ K) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖z‖ ≤ ‖z + K * I‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im]
  nlinarith

/-- One side of the estimate: if `h` has a bounded imaginary part and `limsup Im h(x) ≤ α` at
both ends of the real axis, then `Im h(z) ≤ α + ε` for large `|z|`. -/
private theorem eventually_im_le {h : ℂ → ℂ} {α M : ℝ}
    (hc : ContinuousOn h {z | 0 ≤ z.im}) (hd : DifferentiableOn ℂ h {z | 0 < z.im})
    (hM : ∀ z : ℂ, 0 ≤ z.im → (h z).im ≤ M)
    (htop : ∀ ε > 0, ∀ᶠ x : ℝ in atTop, (h x).im ≤ α + ε)
    (hbot : ∀ ε > 0, ∀ᶠ x : ℝ in atBot, (h x).im ≤ α + ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ z : ℂ, 0 ≤ z.im → R ≤ ‖z‖ → (h z).im ≤ α + ε := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (htop (ε / 2) (half_pos hε))
  obtain ⟨b, hb⟩ := eventually_atBot.1 (hbot (ε / 2) (half_pos hε))
  set R₁ := |a| + |b| with hR₁
  -- a constant `K` that damps the middle of the real axis
  set K := R₁ * Real.exp (M - (α + ε / 2)) + 1 with hK
  have hR₁0 : 0 ≤ R₁ := by positivity
  have hK0 : 0 < K := by positivity
  have hne : ∀ z : ℂ, 0 ≤ z.im → z + K * I ≠ 0 := fun z hz h0 => by
    have := congrArg Complex.im h0
    simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
      zero_im] at this
    linarith
  have hle : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ ‖z + K * I‖ := fun z => norm_le_norm_add_mul_I hK0.le
  set Ψ : ℂ → ℂ := fun z => cexp (-I * h z) * (z / (z + K * I)) with hΨ
  have hnΨ : ∀ z : ℂ, ‖Ψ z‖ = Real.exp (h z).im * (‖z‖ / ‖z + K * I‖) := fun z => by
    rw [hΨ, norm_mul, norm_div, norm_exp]
    congr 2
    simp
  have hΨb : ∀ z : ℂ, 0 ≤ z.im → ‖Ψ z‖ ≤ Real.exp M := fun z hz => by
    rw [hnΨ]
    refine (mul_le_mul (Real.exp_le_exp.2 (hM z hz))
      (div_le_one_of_le₀ (hle z hz) (norm_nonneg _)) (by positivity)
      (Real.exp_pos _).le).trans_eq (mul_one _)
  have haxis : ∀ x : ℝ, ‖Ψ x‖ ≤ Real.exp (α + ε / 2) := by
    intro x
    have hx0 : 0 ≤ (x : ℂ).im := by simp
    rw [hnΨ, norm_real, Real.norm_eq_abs]
    rcases le_or_gt R₁ |x| with hx | hx
    · have h1 : (h x).im ≤ α + ε / 2 := by
        rcases le_or_gt 0 x with h0 | h0
        · refine ha x ?_
          rw [abs_of_nonneg h0] at hx
          linarith [le_abs_self a, abs_nonneg b]
        · refine hb x ?_
          rw [abs_of_neg h0] at hx
          linarith [neg_le_abs b, abs_nonneg a]
      have h2 : |x| / ‖(x : ℂ) + K * I‖ ≤ 1 := by
        refine div_le_one_of_le₀ ?_ (norm_nonneg _)
        rw [← Real.norm_eq_abs, ← norm_real]
        exact hle x hx0
      exact (mul_le_mul (Real.exp_le_exp.2 h1) h2 (by positivity) (Real.exp_pos _).le).trans_eq
        (mul_one _)
    · have hden : K ≤ ‖(x : ℂ) + K * I‖ := by
        refine le_trans (le_of_eq ?_) (abs_im_le_norm _)
        simp [abs_of_pos hK0]
      have h2 : |x| / ‖(x : ℂ) + K * I‖ ≤ R₁ / K :=
        div_le_div₀ hR₁0 hx.le hK0 hden
      refine (mul_le_mul (Real.exp_le_exp.2 (hM x hx0)) h2 (by positivity)
        (Real.exp_pos _).le).trans ?_
      rw [mul_div_assoc', div_le_iff₀ hK0]
      have e : Real.exp M = Real.exp (α + ε / 2) * Real.exp (M - (α + ε / 2)) := by
        rw [← Real.exp_add, add_sub_cancel]
      rw [e, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [hK, mul_comm]
      linarith
  have hPL : ∀ z : ℂ, 0 ≤ z.im → ‖Ψ z‖ ≤ Real.exp (α + ε / 2) := fun z =>
    norm_le_of_norm_ofReal_le
      (((continuousOn_const.mul hc).cexp).mul
        (continuousOn_id.div (continuousOn_id.add continuousOn_const) hne))
      (((hd.const_mul (-I)).cexp).mul (differentiableOn_id.div
        (differentiableOn_id.add_const _) fun z (hz : 0 < z.im) => hne z hz.le))
      hΨb haxis
  -- for large `|z|` the factor is close to one
  refine ⟨K / (Real.exp (ε / 2) - 1), fun z hz hzR => ?_⟩
  have he : 0 < Real.exp (ε / 2) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (half_pos hε))
  have hz0 : 0 < ‖z‖ := (div_pos hK0 he).trans_le hzR
  have h1 : ‖z + K * I‖ ≤ Real.exp (ε / 2) * ‖z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hK0.le]
    have := (div_le_iff₀ he).1 hzR
    linear_combination this
  have h2 := hPL z hz
  have h3 : 0 < ‖z + K * I‖ := norm_pos_iff.2 (hne z hz)
  rw [hnΨ, mul_div_assoc', div_le_iff₀ h3] at h2
  refine Real.exp_le_exp.1 (le_of_mul_le_mul_right (h2.trans ?_) hz0)
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add, add_assoc, add_halves]

/-- **The imaginary part in the whole half-plane**: if `h` has a bounded imaginary part that
tends to `α` at both ends of the real axis, then `Im h(z) → α` for `|z| → ∞`. -/
theorem tendsto_im_of_upperHalfPlane {h : ℂ → ℂ} {α M : ℝ}
    (hc : ContinuousOn h {z | 0 ≤ z.im}) (hd : DifferentiableOn ℂ h {z | 0 < z.im})
    (hM : ∀ z : ℂ, 0 ≤ z.im → |(h z).im| ≤ M)
    (htop : Tendsto (fun x : ℝ => (h x).im) atTop (𝓝 α))
    (hbot : Tendsto (fun x : ℝ => (h x).im) atBot (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ z : ℂ, 0 ≤ z.im → R ≤ ‖z‖ → |(h z).im - α| ≤ ε := by
  have upper : ∀ l : Filter ℝ, Tendsto (fun x : ℝ => (h x).im) l (𝓝 α) →
      ∀ δ > 0, ∀ᶠ x : ℝ in l, (h x).im ≤ α + δ := fun l hl δ hδ =>
    (hl.eventually_lt_const (lt_add_of_pos_right α hδ)).mono fun _ => le_of_lt
  have lower : ∀ l : Filter ℝ, Tendsto (fun x : ℝ => (h x).im) l (𝓝 α) →
      ∀ δ > 0, ∀ᶠ x : ℝ in l, (-h x).im ≤ -α + δ := fun l hl δ hδ =>
    (hl.eventually_const_lt (sub_lt_self α hδ)).mono fun x hx => by
      rw [neg_im]
      linarith
  obtain ⟨R₁, h1⟩ := eventually_im_le hc hd (fun z hz => (le_abs_self _).trans (hM z hz))
    (upper _ htop) (upper _ hbot) hε
  obtain ⟨R₂, h2⟩ := eventually_im_le (h := fun z => -h z) (α := -α) hc.neg hd.neg
    (M := M) (fun z hz => by
      rw [neg_im]
      exact (neg_le_abs _).trans (hM z hz)) (lower _ htop) (lower _ hbot) hε
  refine ⟨max R₁ R₂, fun z hz hzR => abs_le.2 ⟨?_, ?_⟩⟩
  · have := h2 z hz ((le_max_right _ _).trans hzR)
    rw [neg_im] at this
    linarith
  · have := h1 z hz ((le_max_left _ _).trans hzR)
    linarith

/-- If `|Im h - α| ≤ ε` far out, then `|h'(iR)| ≤ 8ε/R`. -/
private theorem norm_deriv_le {h : ℂ → ℂ} {α ε R₀ R : ℝ} (hε : 0 < ε)
    (hd : DifferentiableOn ℂ h {z | 0 < z.im})
    (hb : ∀ z : ℂ, 0 ≤ z.im → R₀ ≤ ‖z‖ → |(h z).im - α| ≤ ε) (hR : 0 < R)
    (hR₀ : 2 * R₀ ≤ R) : ‖deriv h (I * R)‖ ≤ 8 * ε / R := by
  have hmem : ∀ w ∈ ball (0 : ℂ) (R / 2), 0 < (I * R + w).im ∧ R₀ ≤ ‖I * R + w‖ := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    have h1 := (abs_le.1 (abs_im_le_norm w)).1
    have h2 : (I * R + w).im = R + w.im := by simp
    refine ⟨by rw [h2]; linarith, ?_⟩
    have h3 := le_abs_self (I * R + w).im
    have h4 := abs_im_le_norm (I * R + w)
    linarith
  set F : ℂ → ℂ := fun w => -I * (h (I * R + w) - h (I * R)) with hF
  have hUo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hFd : DifferentiableOn ℂ F (ball 0 (R / 2)) := by
    refine ((hd.comp ((differentiableOn_const _).add differentiableOn_id)
      fun w hw => (hmem w hw).1).sub_const _).const_mul _
  have h0 : R₀ ≤ ‖I * (R : ℂ)‖ ∧ 0 ≤ (I * (R : ℂ)).im := by
    have := hmem 0 (mem_ball_self (half_pos hR))
    simp only [add_zero] at this
    exact ⟨this.2, this.1.le⟩
  have hmaps : MapsTo F (ball 0 (R / 2)) {z | z.re ≤ 2 * ε} := by
    intro w hw
    have h1 := (abs_le.1 (hb _ (hmem w hw).1.le (hmem w hw).2)).2
    have h2 := (abs_le.1 (hb _ h0.2 h0.1)).1
    have e : (F w).re = (h (I * R + w)).im - (h (I * R)).im := by
      simp [hF]
    show (F w).re ≤ 2 * ε
    rw [e]
    linarith
  have hF0 : F 0 = 0 := by simp [hF]
  have hFder : HasDerivAt F (-I * deriv h (I * R)) 0 := by
    have hh : HasDerivAt h (deriv h (I * R)) (I * R + 0) := by
      rw [add_zero]
      exact (hd.differentiableAt (hUo.mem_nhds (by simpa))).hasDerivAt
    have := ((hh.comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).const_add (I * R))).sub_const
      (h (I * R))).const_mul (-I)
    rwa [mul_one] at this
  have hlim : Tendsto (fun w : ℂ => 4 * ε / (R / 2 - ‖w‖)) (𝓝[≠] 0) (𝓝 (8 * ε / R)) := by
    have hc : ContinuousAt (fun w : ℂ => 4 * ε / (R / 2 - ‖w‖)) 0 :=
      continuousAt_const.div (continuousAt_const.sub continuous_norm.continuousAt)
        (by
          rw [norm_zero, sub_zero]
          exact (half_pos hR).ne')
    have e : 4 * ε / (R / 2 - ‖(0 : ℂ)‖) = 8 * ε / R := by
      rw [norm_zero, sub_zero]
      field_simp
      ring
    exact e ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hFder).norm
  have key := le_of_tendsto_of_tendsto hslope hlim (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds (0 : ℂ) (half_pos hR))] with w (hw : w ≠ 0) hwb
    have h1 := borelCaratheodory_zero (M := 2 * ε) (by positivity) hFd hmaps (half_pos hR) hwb hF0
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
    rw [slope_def_field, hF0, sub_zero, sub_zero, norm_div, div_le_iff₀ hw0]
    refine h1.trans_eq ?_
    ring)
  simpa using key

/-- If `|Im h - α| ≤ ε` far out, then `h` grows along the imaginary axis at most like
`8ε log R`. -/
private theorem norm_sub_imaginaryAxis_le {h : ℂ → ℂ} {α ε R₀ R₁ R : ℝ} (hε : 0 < ε)
    (hd : DifferentiableOn ℂ h {z | 0 < z.im})
    (hb : ∀ z : ℂ, 0 ≤ z.im → R₀ ≤ ‖z‖ → |(h z).im - α| ≤ ε) (hR₁ : 0 < R₁)
    (hR₀ : 2 * R₀ ≤ R₁) (hR : R₁ ≤ R) :
    ‖h (I * R) - h (I * R₁)‖ ≤ 8 * ε * Real.log R - 8 * ε * Real.log R₁ := by
  have hder : ∀ t : ℝ, 0 < t → HasDerivAt (fun t : ℝ => h (I * t) - h (I * R₁))
      (deriv h (I * t) * I) t := fun t ht => by
    have hf := (hd.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds
      (by simpa : 0 < (I * (t : ℂ)).im))).hasDerivAt
    have h1 := hf.comp (t : ℂ) ((hasDerivAt_id' (t : ℂ)).const_mul I)
    rw [mul_one] at h1
    exact h1.comp_ofReal.sub_const _
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun t : ℝ => h (I * t) - h (I * R₁)) (f' := fun t : ℝ => deriv h (I * t) * I)
    (a := R₁) (b := R)
    (B := fun t => 8 * ε * Real.log t - 8 * ε * Real.log R₁) (B' := fun t => 8 * ε / t)
    (fun t ht => (hder t (hR₁.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (hR₁.trans_le ht.1)).hasDerivWithinAt) (by simp)
    (fun t ht => ((Real.continuousAt_log (hR₁.trans_le ht.1).ne').const_mul _
      |>.sub continuousAt_const).continuousWithinAt)
    (fun t ht => by
      have := ((Real.hasDerivAt_log (hR₁.trans_le ht.1).ne').const_mul (8 * ε)).sub_const
        (8 * ε * Real.log R₁)
      rw [← div_eq_mul_inv] at this
      exact this.hasDerivWithinAt)
    (fun t ht => ?_) ⟨hR, le_rfl⟩
  rw [norm_mul, norm_I, mul_one]
  exact norm_deriv_le hε hd hb (hR₁.trans_le ht.1) (hR₀.trans ht.1)

private theorem arg_ofReal_add_I (x : ℝ) : arg ((x : ℂ) + I) = π / 2 - Real.arctan x := by
  have hn : ‖(x : ℂ) + I‖ = √(1 + x ^ 2) := by
    rw [norm_def, normSq_apply]
    simp [sq, add_comm]
  rw [arg_of_im_pos (by simp), Real.arccos_eq_pi_div_two_sub_arcsin,
    Real.arctan_eq_arcsin, hn]
  simp

/-- **A bounded holomorphic function in the upper half-plane whose imaginary part has limits at
both ends of the real axis has equal limits.** -/
theorem eq_of_tendsto_im_of_upperHalfPlane {g : ℂ → ℂ} {α β M : ℝ}
    (hc : ContinuousOn g {z | 0 ≤ z.im}) (hd : DifferentiableOn ℂ g {z | 0 < z.im})
    (hM : ∀ z : ℂ, 0 ≤ z.im → ‖g z‖ ≤ M)
    (htop : Tendsto (fun x : ℝ => (g x).im) atTop (𝓝 α))
    (hbot : Tendsto (fun x : ℝ => (g x).im) atBot (𝓝 β)) : α = β := by
  set c := (β - α) / π with hcdef
  have hslit : ∀ z : ℂ, 0 ≤ z.im → z + I ∈ slitPlane := fun z hz =>
    Or.inr (by
      rw [add_im, I_im]
      positivity)
  set h : ℂ → ℂ := fun z => g z - c * log (z + I) with hh
  have hhc : ContinuousOn h {z | 0 ≤ z.im} :=
    hc.sub (continuousOn_const.mul ((continuousOn_id.add continuousOn_const).clog hslit))
  have hhd : DifferentiableOn ℂ h {z | 0 < z.im} :=
    hd.sub (((differentiableOn_id.add_const I).clog fun z (hz : 0 < z.im) =>
      hslit z hz.le).const_mul _)
  have him : ∀ z : ℂ, (h z).im = (g z).im - c * arg (z + I) := fun z => by
    rw [hh, sub_im, im_ofReal_mul, log_im]
  have hhM : ∀ z : ℂ, 0 ≤ z.im → |(h z).im| ≤ M + |c| * π := fun z hz => by
    rw [him]
    refine (abs_sub _ _).trans (add_le_add ((abs_im_le_norm _).trans (hM z hz)) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_arg_le_pi _) (abs_nonneg _)
  have htop' : Tendsto (fun x : ℝ => (h x).im) atTop (𝓝 α) := by
    have h1 : Tendsto (fun x : ℝ => (g x).im - c * (π / 2 - Real.arctan x)) atTop
        (𝓝 (α - c * (π / 2 - π / 2))) :=
      htop.sub ((tendsto_const_nhds.sub
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)).const_mul c)
    rw [sub_self, mul_zero, sub_zero] at h1
    exact h1.congr fun x => by rw [him, arg_ofReal_add_I]
  have hbot' : Tendsto (fun x : ℝ => (h x).im) atBot (𝓝 α) := by
    have h1 : Tendsto (fun x : ℝ => (g x).im - c * (π / 2 - Real.arctan x)) atBot
        (𝓝 (β - c * (π / 2 - -(π / 2)))) :=
      hbot.sub ((tendsto_const_nhds.sub
        (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds)).const_mul c)
    have e : β - c * (π / 2 - -(π / 2)) = α := by
      rw [hcdef]
      have := Real.pi_ne_zero
      field_simp
      ring
    rw [e] at h1
    exact h1.congr fun x => by rw [him, arg_ofReal_add_I]
  -- the logarithm has no room in `h`
  have hsmall : ∀ ε > 0, |c| ≤ 8 * ε := by
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := tendsto_im_of_upperHalfPlane hhc hhd hhM htop' hbot' hε
    set R₁ := max (2 * R₀) 1 with hR₁
    have hR₁0 : 0 < R₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hbound : ∀ R ∈ Ici R₁,
        ‖h (I * R) - h (I * R₁)‖ ≤ 8 * ε * Real.log R - 8 * ε * Real.log R₁ := fun R hR =>
      norm_sub_imaginaryAxis_le hε hhd hR₀ hR₁0 (le_max_left _ _) hR
    set C := M + ‖h (I * R₁)‖ - 8 * ε * Real.log R₁ with hC
    have hev : ∀ᶠ R in atTop, |c| ≤ 8 * ε + C / Real.log R := by
      filter_upwards [eventually_ge_atTop R₁, eventually_gt_atTop 1] with R hR hR1
      have hlog : 0 < Real.log R := Real.log_pos hR1
      have hR0 : 0 < R := zero_lt_one.trans hR1
      have h1 : Real.log R ≤ Real.log ‖I * (R : ℂ) + I‖ := by
        have e : I * (R : ℂ) + I = I * ((R + 1 : ℝ) : ℂ) := by
          push_cast
          ring
        rw [e, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (by linarith)]
        exact Real.log_le_log hR0 (by linarith)
      have h2 : |c| * Real.log ‖I * (R : ℂ) + I‖ ≤ M + ‖h (I * R)‖ := by
        have e : (c : ℂ) * log (I * R + I) = g (I * R) - h (I * R) := by
          rw [hh]
          ring
        have h3 := congrArg (fun z : ℂ => |z.re|) e
        simp only [re_ofReal_mul, log_re, abs_mul] at h3
        rw [abs_of_nonneg (hlog.le.trans h1)] at h3
        rw [h3]
        refine (abs_re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add (hM _ ?_) le_rfl))
        simpa using hR0.le
      have h4 : ‖h (I * R)‖ ≤ ‖h (I * R₁)‖ + ‖h (I * R) - h (I * R₁)‖ :=
        norm_le_norm_add_norm_sub' _ _
      have h5 := hbound R hR
      rw [← sub_le_iff_le_add', le_div_iff₀ hlog, sub_mul]
      have h6 := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
      linarith
    have hlim : Tendsto (fun R => 8 * ε + C / Real.log R) atTop (𝓝 (8 * ε + 0)) :=
      tendsto_const_nhds.add (Real.tendsto_log_atTop.const_div_atTop _)
    rw [add_zero] at hlim
    exact ge_of_tendsto hlim hev
  have hc0 : c = 0 := by
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    have := hsmall (ε / 8) (by positivity)
    linarith
  rw [hcdef, div_eq_zero_iff] at hc0
  rcases hc0 with h0 | h0
  · linarith
  · exact absurd h0 Real.pi_ne_zero

end PhysicsMath.Mathematics

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.Optics.Optomechanics.RadiationPressure

/-!
# One or three stationary states

With `u = K I`, the shift of the cavity by the stationary number of photons `I`, the stationary
states of `RadiationPressure.lean` are the solutions `u ≥ 0` of the cubic
`u (κ²/4 + (Δ + u)²) = K E₀²`. It has exactly one solution for every drive if
`Δ ≥ -(√3/2) κ`. For `Δ < -(√3/2) κ` there are two folds
`u₁ < u₂`, `u = (-2Δ ∓ √(Δ² - 3κ²/4))/3`: three solutions, one on each side of the folds, exactly
if `f(u₂) < K E₀² < f(u₁)`, and one outside `[f(u₂), f(u₁)]`. So strong light has only one
state again.

## Physical assumptions
Those of `RadiationPressure.lean`.

## Main definitions
- `Setup.cubic`, `Setup.Bistable`, `Setup.foldLow`, `Setup.foldHigh`

## Main results
- `Setup.existsUnique_of_not_bistable`
- `Setup.three_states_iff`: **three stationary states**, with their places relative to the folds
- `Setup.existsUnique_of_outside`, `Setup.cubic_eq_cubic_foldLow_iff`: one state outside the
  window of powers, two at the drive of the fold `u₁`

## References
- A. Dorsel, J. D. McCullen, P. Meystre, E. Vignes, H. Walther, *Optical bistability and mirror
  confinement induced by radiation pressure*, Phys. Rev. Lett. 51, 1550 (1983)
- M. Aspelmeyer, T. J. Kippenberg, F. Marquardt, *Cavity optomechanics*, Rev. Mod. Phys. 86, 1391
  (2014)
-/

@[expose] public section

open Set

namespace PhysicsMath.Optics.Optomechanics.Setup

variable (S : Setup)

/-- The left side `f(u) = u (κ²/4 + (Δ + u)²)` of the equation of the stationary states. -/
noncomputable def cubic (u : ℝ) : ℝ := u * S.lorentzDenom (S.detuning + u)

/-- The detuning is red enough for bistability: `Δ < -(√3/2) κ`. -/
def Bistable : Prop := S.detuning < -(√3 / 2 * S.loss)

/-- The lower fold `(-2Δ - √(Δ² - 3κ²/4))/3`, a local maximum of the cubic. -/
noncomputable def foldLow : ℝ :=
  (-(2 * S.detuning) - √(S.detuning ^ 2 - 3 * S.loss ^ 2 / 4)) / 3

/-- The upper fold `(-2Δ + √(Δ² - 3κ²/4))/3`, a local minimum of the cubic. -/
noncomputable def foldHigh : ℝ :=
  (-(2 * S.detuning) + √(S.detuning ^ 2 - 3 * S.loss ^ 2 / 4)) / 3

theorem cubic_zero : S.cubic 0 = 0 := zero_mul _

theorem cubic_pos {u : ℝ} (hu : 0 < u) : 0 < S.cubic u := mul_pos hu (S.lorentzDenom_pos _)

theorem continuous_cubic : Continuous S.cubic := by
  unfold cubic lorentzDenom
  fun_prop

theorem hasDerivAt_cubic (u : ℝ) : HasDerivAt S.cubic
    (S.lorentzDenom (S.detuning + u) + 2 * u * (S.detuning + u)) u := by
  have h := ((hasDerivAt_id u).mul
    ((((hasDerivAt_id u).const_add S.detuning).pow 2).const_add (S.loss ^ 2 / 4)))
  refine h.congr_deriv ?_
  simp only [lorentzDenom, id, Pi.pow_apply]
  push_cast
  ring

/-- The cubic grows at least as fast as `κ² u / 4`, so it takes every value `p ≥ 0`. -/
theorem le_cubic {p u : ℝ} (hp : 0 ≤ p) (hu : 4 * p / S.loss ^ 2 ≤ u) : p ≤ S.cubic u := by
  have hκ := S.loss_pos
  have h0 : 0 ≤ u := le_trans (by positivity) hu
  have h1 : p ≤ u * (S.loss ^ 2 / 4) := by
    rw [div_le_iff₀ (by positivity)] at hu
    linear_combination hu / 4
  exact h1.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sq_nonneg _)) h0)

private theorem bistable_iff :
    S.Bistable ↔ S.detuning < 0 ∧ 3 * S.loss ^ 2 / 4 < S.detuning ^ 2 := by
  have hκ := S.loss_pos
  have h3 : (√3 / 2 * S.loss) ^ 2 = 3 * S.loss ^ 2 / 4 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  have h0 : 0 ≤ √3 / 2 * S.loss := by positivity
  rw [Bistable, ← h3, sq_lt_sq, abs_of_nonneg h0]
  constructor
  · intro h
    have hΔ : S.detuning < 0 := by linarith
    exact ⟨hΔ, by rw [abs_of_neg hΔ]; linarith⟩
  · rintro ⟨hΔ, h⟩
    rw [abs_of_neg hΔ] at h
    linarith

/-- Without bistability the cubic increases. -/
theorem strictMonoOn_cubic (h : ¬S.Bistable) : StrictMonoOn S.cubic (Ici 0) := by
  intro a ha b hb hab
  have hκ := S.loss_pos
  rw [mem_Ici] at ha hb
  have e : S.cubic b - S.cubic a = (b - a) * (a ^ 2 + a * b + b ^ 2
      + 2 * S.detuning * (a + b) + S.detuning ^ 2 + S.loss ^ 2 / 4) := by
    unfold cubic lorentzDenom
    ring
  rw [← sub_pos, e]
  refine mul_pos (sub_pos.2 hab) ?_
  rw [bistable_iff, not_and, not_lt] at h
  rcases le_or_gt 0 S.detuning with hΔ | hΔ
  · have h1 : 0 ≤ S.detuning * (a + b) := mul_nonneg hΔ (add_nonneg ha hb)
    have h2 : 0 < S.loss ^ 2 := by positivity
    nlinarith [sq_nonneg (a + b), mul_nonneg ha hb, sq_nonneg S.detuning]
  · have h1 := h hΔ
    have h2 : 0 < (a - b) ^ 2 := by
      have : a - b ≠ 0 := (sub_neg.2 hab).ne
      positivity
    nlinarith [sq_nonneg (a + b + 4 * S.detuning / 3)]

/-- **Without bistability every drive has exactly one stationary state.** -/
theorem existsUnique_of_not_bistable (h : ¬S.Bistable) {p : ℝ} (hp : 0 ≤ p) :
    ∃! u, 0 ≤ u ∧ S.cubic u = p := by
  have hM : 0 ≤ 4 * p / S.loss ^ 2 := by positivity
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hM S.continuous_cubic.continuousOn
    ⟨by rw [cubic_zero]; exact hp, S.le_cubic hp le_rfl⟩
  exact ⟨u, ⟨hu.1, he⟩, fun v hv =>
    (S.strictMonoOn_cubic h).injOn hv.1 hu.1 (hv.2.trans he.symm)⟩

/-- The folds are positive and ordered, and the slope of the cubic is `3 (u - u₁)(u - u₂)`. -/
theorem fold_properties (h : S.Bistable) :
    0 < S.foldLow ∧ S.foldLow < S.foldHigh ∧ ∀ u, HasDerivAt S.cubic
      (3 * (u - S.foldLow) * (u - S.foldHigh)) u := by
  obtain ⟨hΔ, h2⟩ := S.bistable_iff.1 h
  have hκ := S.loss_pos
  set s := √(S.detuning ^ 2 - 3 * S.loss ^ 2 / 4) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = S.detuning ^ 2 - 3 * S.loss ^ 2 / 4 := Real.sq_sqrt (by linarith)
  have hsΔ : s < -S.detuning := by
    have : s ^ 2 < (-S.detuning) ^ 2 := by
      have : 0 < S.loss ^ 2 := by positivity
      linarith [neg_sq S.detuning]
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) this
  have h1 : S.foldLow = (-(2 * S.detuning) - s) / 3 := rfl
  have h3 : S.foldHigh = (-(2 * S.detuning) + s) / 3 := rfl
  refine ⟨by rw [h1]; linarith, by rw [h1, h3]; linarith,
    fun u => (S.hasDerivAt_cubic u).congr_deriv ?_⟩
  rw [h1, h3]
  unfold lorentzDenom
  linear_combination hs2 / 3

private theorem monotone_pieces (h : S.Bistable) :
    StrictMonoOn S.cubic (Icc 0 S.foldLow)
      ∧ StrictAntiOn S.cubic (Icc S.foldLow S.foldHigh)
      ∧ StrictMonoOn S.cubic (Ici S.foldHigh) := by
  obtain ⟨_, h12, hd⟩ := S.fold_properties h
  refine ⟨?_, ?_, ?_⟩
  · refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) S.continuous_cubic.continuousOn
      (fun u _ => (hd u).hasDerivWithinAt) fun u hu => ?_
    rw [interior_Icc] at hu
    have h1 : u - S.foldLow < 0 := by linarith [hu.2]
    have h2 : u - S.foldHigh < 0 := by linarith [hu.2]
    exact mul_pos_of_neg_of_neg (by linarith) h2
  · refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) S.continuous_cubic.continuousOn
      (fun u _ => (hd u).hasDerivWithinAt) fun u hu => ?_
    rw [interior_Icc] at hu
    exact mul_neg_of_pos_of_neg (by linarith [hu.1]) (by linarith [hu.2])
  · refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _) S.continuous_cubic.continuousOn
      (fun u _ => (hd u).hasDerivWithinAt) fun u hu => ?_
    rw [interior_Ici] at hu
    rw [mem_Ioi] at hu
    exact mul_pos (by linarith) (by linarith)

/-- **Three stationary states** exist exactly if the detuning is red enough and the drive lies in
the window between the values of the cubic at the folds. The states lie one on each side of the
folds. -/
theorem three_states_iff {p : ℝ} :
    (∃ a b c, 0 ≤ a ∧ a < b ∧ b < c ∧ S.cubic a = p ∧ S.cubic b = p ∧ S.cubic c = p)
      ↔ S.Bistable ∧ S.cubic S.foldHigh < p ∧ p < S.cubic S.foldLow := by
  constructor
  · rintro ⟨a, b, c, ha, hab, hbc, hfa, hfb, hfc⟩
    have hb : 0 ≤ b := ha.trans hab.le
    have h : S.Bistable := by
      by_contra h
      exact (S.strictMonoOn_cubic h ha hb hab).ne (hfa.trans hfb.symm)
    obtain ⟨_, h12, _⟩ := S.fold_properties h
    obtain ⟨m1, m2, m3⟩ := S.monotone_pieces h
    have hb1 : S.foldLow < b := by
      by_contra hc
      rw [not_lt] at hc
      exact (m1 ⟨ha, hab.le.trans hc⟩ ⟨hb, hc⟩ hab).ne (hfa.trans hfb.symm)
    have hb2 : b < S.foldHigh := by
      by_contra hc
      rw [not_lt] at hc
      exact (m3 hc (hc.trans hbc.le) hbc).ne (hfb.trans hfc.symm)
    have ha1 : a < S.foldLow := by
      by_contra hc
      rw [not_lt] at hc
      exact (m2 ⟨hc, hab.le.trans hb2.le⟩ ⟨hb1.le, hb2.le⟩ hab).ne' (hfa.trans hfb.symm)
    have hc2 : S.foldHigh < c := by
      by_contra hc
      rw [not_lt] at hc
      exact (m2 ⟨hb1.le, hb2.le⟩ ⟨hb1.le.trans hbc.le, hc⟩ hbc).ne' (hfb.trans hfc.symm)
    refine ⟨h, ?_, ?_⟩
    · rw [← hfc]
      exact m3 self_mem_Ici hc2.le hc2
    · rw [← hfa]
      exact m1 ⟨ha, ha1.le⟩ ⟨ha.trans ha1.le, le_rfl⟩ ha1
  · rintro ⟨h, h2, h1⟩
    obtain ⟨h0, h12, _⟩ := S.fold_properties h
    have hp : 0 ≤ p := ((S.cubic_pos (h0.trans h12)).trans h2).le
    have hc := S.continuous_cubic
    obtain ⟨a, ha, hfa⟩ := intermediate_value_Ioo h0.le hc.continuousOn
      ⟨by rw [cubic_zero]; exact (S.cubic_pos (h0.trans h12)).trans h2, h1⟩
    obtain ⟨b, hb, hfb⟩ := intermediate_value_Ioo' h12.le hc.continuousOn ⟨h2, h1⟩
    set M := max S.foldHigh (4 * p / S.loss ^ 2) with hM
    obtain ⟨c, hcm, hfc⟩ := intermediate_value_Ioc (le_max_left _ _ : S.foldHigh ≤ M)
      hc.continuousOn ⟨h2, S.le_cubic hp (le_max_right _ _)⟩
    exact ⟨a, b, c, ha.1.le, ha.2.trans hb.1, hb.2.trans hcm.1, hfa, hfb, hfc⟩

/-- The places of three stationary states relative to the folds. -/
theorem order_of_three_states {a b c p : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c)
    (hfa : S.cubic a = p) (hfb : S.cubic b = p) (hfc : S.cubic c = p) :
    a < S.foldLow ∧ S.foldLow < b ∧ b < S.foldHigh ∧ S.foldHigh < c := by
  have h := (S.three_states_iff.1 ⟨a, b, c, ha, hab, hbc, hfa, hfb, hfc⟩).1
  obtain ⟨_, h12, _⟩ := S.fold_properties h
  obtain ⟨m1, m2, m3⟩ := S.monotone_pieces h
  have hb : 0 ≤ b := ha.trans hab.le
  have hb1 : S.foldLow < b := by
    by_contra hc
    rw [not_lt] at hc
    exact (m1 ⟨ha, hab.le.trans hc⟩ ⟨hb, hc⟩ hab).ne (hfa.trans hfb.symm)
  have hb2 : b < S.foldHigh := by
    by_contra hc
    rw [not_lt] at hc
    exact (m3 hc (hc.trans hbc.le) hbc).ne (hfb.trans hfc.symm)
  refine ⟨?_, hb1, hb2, ?_⟩
  · by_contra hc
    rw [not_lt] at hc
    exact (m2 ⟨hc, hab.le.trans hb2.le⟩ ⟨hb1.le, hb2.le⟩ hab).ne' (hfa.trans hfb.symm)
  · by_contra hc
    rw [not_lt] at hc
    exact (m2 ⟨hb1.le, hb2.le⟩ ⟨hb1.le.trans hbc.le, hc⟩ hbc).ne' (hfb.trans hfc.symm)

/-- **Outside the window there is one stationary state**, also for strong light. -/
theorem existsUnique_of_outside (h : S.Bistable) {p : ℝ} (hp : 0 ≤ p)
    (hout : p < S.cubic S.foldHigh ∨ S.cubic S.foldLow < p) : ∃! u, 0 ≤ u ∧ S.cubic u = p := by
  obtain ⟨h0, h12, _⟩ := S.fold_properties h
  obtain ⟨m1, m2, m3⟩ := S.monotone_pieces h
  have hc := S.continuous_cubic
  have h21 : S.cubic S.foldHigh < S.cubic S.foldLow :=
    m2 (left_mem_Icc.2 h12.le) (right_mem_Icc.2 h12.le) h12
  rcases hout with hlow | hhigh
  · obtain ⟨u, hu, he⟩ := intermediate_value_Icc h0.le hc.continuousOn
      ⟨by rw [cubic_zero]; exact hp, (hlow.trans h21).le⟩
    refine ⟨u, ⟨hu.1, he⟩, fun v hv => ?_⟩
    have hv1 : v ≤ S.foldLow := by
      by_contra hv1
      rw [not_le] at hv1
      have : S.cubic S.foldHigh ≤ S.cubic v := by
        rcases le_total v S.foldHigh with h' | h'
        · exact m2.antitoneOn ⟨hv1.le, h'⟩ (right_mem_Icc.2 h12.le) h'
        · exact m3.monotoneOn self_mem_Ici h' h'
      rw [hv.2] at this
      exact this.not_gt hlow
    exact m1.injOn ⟨hv.1, hv1⟩ hu (hv.2.trans he.symm)
  · set M := max S.foldHigh (4 * p / S.loss ^ 2) with hM
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc (le_max_left _ _ : S.foldHigh ≤ M)
      hc.continuousOn ⟨(h21.trans hhigh).le, S.le_cubic hp (le_max_right _ _)⟩
    refine ⟨u, ⟨(h0.trans h12).le.trans hu.1, he⟩, fun v hv => ?_⟩
    have hv2 : S.foldHigh ≤ v := by
      by_contra hv2
      rw [not_le] at hv2
      have : S.cubic v ≤ S.cubic S.foldLow := by
        rcases le_total v S.foldLow with h' | h'
        · exact m1.monotoneOn ⟨hv.1, h'⟩ (right_mem_Icc.2 h0.le) h'
        · exact m2.antitoneOn (left_mem_Icc.2 h12.le) ⟨h', hv2.le⟩ h'
      rw [hv.2] at this
      exact this.not_gt hhigh
    exact m3.injOn hv2 hu.1 (hv.2.trans he.symm)

/-- At the drive of the lower fold there are exactly two stationary states. -/
theorem cubic_eq_cubic_foldLow_iff (h : S.Bistable) (u : ℝ) :
    S.cubic u = S.cubic S.foldLow ↔ u = S.foldLow ∨ u = -(2 * S.detuning) - 2 * S.foldLow := by
  obtain ⟨hΔ, h2⟩ := S.bistable_iff.1 h
  have hs2 := Real.sq_sqrt (show 0 ≤ S.detuning ^ 2 - 3 * S.loss ^ 2 / 4 by linarith)
  have e : S.cubic u - S.cubic S.foldLow
      = (u - S.foldLow) ^ 2 * (u - (-(2 * S.detuning) - 2 * S.foldLow)) := by
    have h3 : 3 * S.foldLow ^ 2 + 4 * S.detuning * S.foldLow + S.detuning ^ 2
        + S.loss ^ 2 / 4 = 0 := by
      unfold foldLow
      linear_combination hs2 / 3
    unfold cubic lorentzDenom
    linear_combination (u - S.foldLow) * h3
  rw [← sub_eq_zero, e, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero]

end PhysicsMath.Optics.Optomechanics.Setup

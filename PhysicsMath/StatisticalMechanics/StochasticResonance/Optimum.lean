module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.StatisticalMechanics.StochasticResonance.TwoState

/-!
# Stochastic resonance: more noise makes the signal clearer

In the two-state model, let each rate without signal be Kramers' rate `r = r₀ e^{-ΔV/D}` of escape
over a barrier `ΔV` with noise `D`, and let a signal of amplitude `A` change the rates by
`ε = 2 r A / D`. Without noise there are no jumps; much noise makes the jumps random. In between, at
a definite noise, the signal stands out best: **stochastic resonance**.

## Physical assumptions
Those of `StochasticResonance/TwoState.lean`. Kramers' law `r = r₀ e^{-ΔV/D}` with a prefactor
`r₀` that does not depend on `D`, and `ε = 2 r A / D`, are inputs that describe the system
(approximations for weak noise and a weak, slow signal; see `EscapeRates/Kramers.lean`).

## Main definitions
- `kramersSignalRate r₀ ΔV D = r₀ e^{-ΔV/D}`
- `lineToBackground r₀ ΔV A D`: the leading ratio `π ε² / (4 α₀)` of line to background
- `signalAmplitude r₀ ΔV A ω D`: the amplitude `ε / √(α₀² + ω²)` of the periodic mean

## Main results
- `lineToBackground_lt_of_ne`: the ratio has exactly one maximum, at `D = ΔV / 2`
- `exists_unique_max_signalAmplitude`: the amplitude has exactly one maximum, at the only
  `D ∈ (0, ΔV)` with `4 r² = ω² (ΔV / D - 1)`
- `tendsto_lineToBackground_zero`, `tendsto_signalAmplitude_zero`: without noise both vanish

## Not covered
The full signal-to-noise ratio of a continuous bistable system, whose motion inside a well adds a
background.

## References
- B. McNamara, K. Wiesenfeld, *Theory of stochastic resonance*, Phys. Rev. A **39**, 4854 (1989),
  doi 10.1103/PhysRevA.39.4854
- R. Benzi, G. Parisi, A. Sutera, A. Vulpiani, *Stochastic resonance in climatic change*, Tellus
  **34**, 10 (1982), doi 10.3402/tellusa.v34i1.10782
-/

@[expose] public section

open Real Filter Set
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.StochasticResonance

/-- Kramers' rate `r₀ e^{-ΔV/D}` of escape over the barrier `ΔV` with the noise `D`. -/
noncomputable def kramersSignalRate (r₀ V D : ℝ) : ℝ := r₀ * exp (-V / D)

/-- The leading ratio `π ε² / (4 α₀)` of the weight of the line to the background, with
`α₀ = 2 r` and `ε = 2 r A / D`. -/
noncomputable def lineToBackground (r₀ V A D : ℝ) : ℝ :=
  π * (2 * kramersSignalRate r₀ V D * A / D) ^ 2 / (4 * (2 * kramersSignalRate r₀ V D))

/-- The amplitude `ε / √(α₀² + ω²)` of the periodic mean, with `α₀ = 2 r` and `ε = 2 r A / D`. -/
noncomputable def signalAmplitude (r₀ V A ω D : ℝ) : ℝ :=
  2 * kramersSignalRate r₀ V D * A / D
    / √((2 * kramersSignalRate r₀ V D) ^ 2 + ω ^ 2)

variable {r₀ V A ω D : ℝ}

theorem lineToBackground_eq (r₀ V A D : ℝ) :
    lineToBackground r₀ V A D = π * r₀ * A ^ 2 / 2 * (exp (-V / D) / D ^ 2) := by
  have he := exp_ne_zero (-V / D)
  rcases eq_or_ne r₀ 0 with rfl | hr
  · simp [lineToBackground, kramersSignalRate]
  rcases eq_or_ne D 0 with rfl | hD
  · simp [lineToBackground]
  unfold lineToBackground kramersSignalRate
  field_simp
  ring

private theorem hasDerivAt_exp_div_sq (hD : D ≠ 0) :
    HasDerivAt (fun D => exp (-V / D) / D ^ 2) (exp (-V / D) * (V - 2 * D) / D ^ 4) D := by
  have h1 : HasDerivAt (fun D => -V / D) (V / D ^ 2) D := by
    simpa [neg_div] using (hasDerivAt_const D (-V)).fun_div (hasDerivAt_id D) hD
  refine (h1.exp.fun_div (hasDerivAt_pow 2 D) (pow_ne_zero _ hD)).congr_deriv ?_
  push_cast
  field_simp

/-- **The ratio of line to background has exactly one maximum as a function of the noise, at
`D = ΔV / 2`.** -/
theorem lineToBackground_lt_of_ne (hr : 0 < r₀) (hV : 0 < V) (hA : A ≠ 0) (hD : 0 < D)
    (hne : D ≠ V / 2) : lineToBackground r₀ V A D < lineToBackground r₀ V A (V / 2) := by
  rw [lineToBackground_eq, lineToBackground_eq]
  have hA2 : (0 : ℝ) < A ^ 2 := by positivity
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  set f := fun D => exp (-V / D) / D ^ 2 with hf
  have hcont : ContinuousOn f (Ioi 0) := fun x hx =>
    (hasDerivAt_exp_div_sq (ne_of_gt hx)).continuousAt.continuousWithinAt
  change f D < f (V / 2)
  rcases hne.lt_or_gt with h | h
  · have hmono : StrictMonoOn f (Ioc 0 (V / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
        (hcont.mono Ioc_subset_Ioi_self) fun x hx => ?_
      rw [interior_Ioc] at hx
      rw [(hasDerivAt_exp_div_sq hx.1.ne').deriv]
      have := hx.1
      exact div_pos (mul_pos (exp_pos _) (by linarith [hx.2])) (by positivity)
    exact hmono ⟨hD, h.le⟩ ⟨by positivity, le_rfl⟩ h
  · have hanti : StrictAntiOn f (Ici (V / 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici _)
        (hcont.mono fun x (hx : V / 2 ≤ x) => lt_of_lt_of_le (by positivity) hx) fun x hx => ?_
      rw [interior_Ici, mem_Ioi] at hx
      have hx0 : 0 < x := lt_trans (by positivity) hx
      rw [(hasDerivAt_exp_div_sq hx0.ne').deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (exp_pos _) (by linarith))
        (by positivity)
    exact hanti self_mem_Ici h.le h

private theorem tendsto_exp_neg_div_div_pow (hV : 0 < V) (n : ℕ) :
    Tendsto (fun D => exp (-V / D) / D ^ n) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun D => V / D) (𝓝[>] (0 : ℝ)) atTop := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hV
  have h2 := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp h).div_const (V ^ n)
  rw [zero_div] at h2
  refine h2.congr fun D => ?_
  have hVn : V ^ n ≠ 0 := pow_ne_zero _ hV.ne'
  rw [Function.comp_apply, div_pow, neg_div]
  field_simp

theorem tendsto_lineToBackground_zero (hV : 0 < V) (r₀ A : ℝ) :
    Tendsto (lineToBackground r₀ V A) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_exp_neg_div_div_pow hV 2).const_mul (π * r₀ * A ^ 2 / 2)
  rw [mul_zero] at h
  exact h.congr fun D => (lineToBackground_eq r₀ V A D).symm

theorem tendsto_signalAmplitude_zero (hV : 0 < V) (hω : ω ≠ 0) (r₀ A : ℝ) :
    Tendsto (signalAmplitude r₀ V A ω) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_exp_neg_div_div_pow hV 1).const_mul (|2 * r₀ * A| / |ω|)
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [self_mem_nhdsWithin] with D (hD : 0 < D)
  have hω' : 0 < |ω| := abs_pos.2 hω
  have hle : |ω| ≤ √((2 * kramersSignalRate r₀ V D) ^ 2 + ω ^ 2) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  rw [norm_eq_abs, signalAmplitude, abs_div, abs_of_nonneg (sqrt_nonneg _)]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) hω' hle).trans_eq ?_
  rw [show 2 * kramersSignalRate r₀ V D * A / D = 2 * r₀ * A * (exp (-V / D) / D ^ 1) by
    unfold kramersSignalRate; ring, abs_mul,
    abs_of_pos (show 0 < exp (-V / D) / D ^ 1 by rw [pow_one]; exact div_pos (exp_pos _) hD)]
  ring

/-- **The amplitude of the response has exactly one maximum as a function of the noise**: there is
`D* ∈ (0, ΔV)` with `4 r(D*)² = ω² (ΔV / D* - 1)`, no other positive noise satisfies this equation,
and the amplitude is larger at `D*` than at every other noise. -/
theorem exists_unique_max_signalAmplitude (hr : 0 < r₀) (hV : 0 < V) (hA : 0 < A)
    (hω : ω ≠ 0) :
    ∃ Ds ∈ Ioo 0 V,
      (∀ D, 0 < D → (4 * kramersSignalRate r₀ V D ^ 2 = ω ^ 2 * (V / D - 1) ↔ D = Ds)) ∧
      ∀ D, 0 < D → D ≠ Ds → signalAmplitude r₀ V A ω D < signalAmplitude r₀ V A ω Ds := by
  set k : ℝ := ω ^ 2 / (4 * r₀ ^ 2) with hk
  have hk0 : 0 < k := by
    have : 0 < ω ^ 2 := by positivity
    positivity
  set F : ℝ → ℝ := fun D => 1 + k * exp (2 * V / D) * (1 - V / D) with hF
  set h : ℝ → ℝ := fun D => D ^ 2 * (1 + k * exp (2 * V / D)) with hh
  have hdh : ∀ D : ℝ, D ≠ 0 → HasDerivAt h (2 * D * F D) D := fun D hD => by
    have h1 : HasDerivAt (fun D => 2 * V / D) (-(2 * V) / D ^ 2) D := by
      simpa using (hasDerivAt_const D (2 * V)).fun_div (hasDerivAt_id D) hD
    refine ((hasDerivAt_pow 2 D).mul ((h1.exp.const_mul k).const_add 1)).congr_deriv ?_
    simp only [hF]
    push_cast
    field_simp
    ring
  have hFmono : StrictMonoOn F (Ioc 0 V) := by
    intro x hx y hy hxy
    have hu : V / y < V / x := div_lt_div_of_pos_left hV hx.1 hxy
    have h1 : 1 ≤ V / y := (one_le_div hy.1).2 hy.2
    have h2 : exp (2 * (V / y)) * (V / y - 1) < exp (2 * (V / x)) * (V / x - 1) :=
      mul_lt_mul' (exp_le_exp.2 (by linarith)) (by linarith) (by linarith) (exp_pos _)
    have e : ∀ D, F D = 1 - k * (exp (2 * (V / D)) * (V / D - 1)) := fun D => by
      simp only [hF, mul_div_assoc]
      ring
    rw [e, e]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left h2 hk0) 1
  have hFV : ∀ D, V ≤ D → 0 < F D := fun D hD => by
    have hD0 : 0 < D := hV.trans_le hD
    have : 0 ≤ 1 - V / D := sub_nonneg.2 ((div_le_one hD0).2 hD)
    simp only [hF]
    positivity
  obtain ⟨Ds, hDs, hF0⟩ : ∃ Ds ∈ Ioo 0 V, F Ds = 0 := by
    set u : ℝ := max 2 (1 / k) with hu
    have hu2 : 2 ≤ u := le_max_left _ _
    have hu0 : 0 < u := by linarith
    have hd0 : 0 < V / u := div_pos hV hu0
    have hdV : V / u < V := div_lt_self hV (by linarith)
    have hneg : F (V / u) < 0 := by
      have e : V / (V / u) = u := by field_simp
      have h1 : 2 * V / (V / u) = 2 * u := by rw [mul_div_assoc, e]
      have h2 : 1 < k * exp (2 * u) := by
        have h3 : 1 ≤ k * u := by
          have := mul_le_mul_of_nonneg_left (le_max_right 2 (1 / k)) hk0.le
          rwa [mul_one_div_cancel hk0.ne'] at this
        have h4 := mul_le_mul_of_nonneg_left (add_one_le_exp (2 * u)) hk0.le
        nlinarith
      simp only [hF, h1, e]
      nlinarith [mul_le_mul_of_nonneg_left hu2 (mul_pos hk0 (exp_pos (2 * u))).le]
    have hcont : ContinuousOn F (Icc (V / u) V) := fun x hx => by
      have hx0 : x ≠ 0 := (hd0.trans_le hx.1).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    obtain ⟨Ds, hDs, e⟩ := intermediate_value_Ioo hdV.le hcont
      (show (0 : ℝ) ∈ Ioo (F (V / u)) (F V) from ⟨hneg, hFV V le_rfl⟩)
    exact ⟨Ds, ⟨hd0.trans hDs.1, hDs.2⟩, e⟩
  have hsign : ∀ D, 0 < D → (D < Ds → F D < 0) ∧ (Ds < D → 0 < F D) := by
    intro D hD
    refine ⟨fun hlt => ?_, fun hlt => ?_⟩
    · rw [← hF0]
      exact hFmono ⟨hD, (hlt.trans hDs.2).le⟩ ⟨hDs.1, hDs.2.le⟩ hlt
    · rcases le_or_gt D V with h | h
      · rw [← hF0]
        exact hFmono ⟨hDs.1, hDs.2.le⟩ ⟨hD, h⟩ hlt
      · exact hFV D h.le
  have hmin : ∀ D, 0 < D → D ≠ Ds → h Ds < h D := by
    intro D hD hne
    have hcont : ContinuousOn h (Ioi 0) := fun x hx =>
      (hdh x (ne_of_gt hx)).continuousAt.continuousWithinAt
    rcases hne.lt_or_gt with hlt | hlt
    · have hanti : StrictAntiOn h (Ioc 0 Ds) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
          (hcont.mono Ioc_subset_Ioi_self) fun x hx => ?_
        rw [interior_Ioc] at hx
        rw [(hdh x hx.1.ne').deriv]
        exact mul_neg_of_pos_of_neg (mul_pos two_pos hx.1) ((hsign x hx.1).1 hx.2)
      exact hanti ⟨hD, hlt.le⟩ ⟨hDs.1, le_rfl⟩ hlt
    · have hmono : StrictMonoOn h (Ici Ds) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici _)
          (hcont.mono fun x (hx : Ds ≤ x) => hDs.1.trans_le hx) fun x hx => ?_
        rw [interior_Ici, mem_Ioi] at hx
        have hx0 := hDs.1.trans hx
        rw [(hdh x hx0.ne').deriv]
        exact mul_pos (mul_pos two_pos hx0) ((hsign x hx0).2 hx)
      exact hmono self_mem_Ici hlt.le hlt
  have hexp : ∀ D, k * exp (2 * V / D)
      = ω ^ 2 / (4 * kramersSignalRate r₀ V D ^ 2) := fun D => by
    have e : exp (2 * V / D) * exp (-V / D) ^ 2 = 1 := by
      rw [sq, ← exp_add, ← exp_add, ← exp_zero]
      congr 1
      ring
    have he := (exp_pos (-V / D)).ne'
    rw [eq_div_iff (by unfold kramersSignalRate; positivity), hk, kramersSignalRate]
    field_simp
    simp only [neg_div] at e ⊢
    linear_combination e
  have hamp : ∀ D, 0 < D → signalAmplitude r₀ V A ω D = A / √(h D) := fun D hD => by
    have hr' : 0 < kramersSignalRate r₀ V D := mul_pos hr (exp_pos _)
    set r := kramersSignalRate r₀ V D with hrD
    have e : h D = D ^ 2 * ((2 * r) ^ 2 + ω ^ 2) / (2 * r) ^ 2 := by
      simp only [hh, hexp, ← hrD]
      field_simp
      ring
    have hq : 0 < √((2 * r) ^ 2 + ω ^ 2) := sqrt_pos.2 (by positivity)
    rw [signalAmplitude, ← hrD, e, sqrt_div' _ (sq_nonneg _), sqrt_mul (sq_nonneg D),
      sqrt_sq hD.le, sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * r)]
    field_simp
  refine ⟨Ds, hDs, fun D hD => ?_, fun D hD hne => ?_⟩
  · have hr' : 0 < kramersSignalRate r₀ V D := mul_pos hr (exp_pos _)
    have e : F D = (4 * kramersSignalRate r₀ V D ^ 2 - ω ^ 2 * (V / D - 1))
        / (4 * kramersSignalRate r₀ V D ^ 2) := by
      simp only [hF, hexp]
      field_simp
      ring
    have hiff : 4 * kramersSignalRate r₀ V D ^ 2 = ω ^ 2 * (V / D - 1) ↔ F D = 0 := by
      rw [e, div_eq_zero_iff, sub_eq_zero, or_iff_left (by positivity)]
    rw [hiff]
    refine ⟨fun h0 => ?_, fun h0 => by rw [h0, hF0]⟩
    rcases lt_trichotomy D Ds with h | h | h
    · exact absurd h0 ((hsign D hD).1 h).ne
    · exact h
    · exact absurd h0 ((hsign D hD).2 h).ne'
  · have hpos : ∀ D, 0 < D → 0 < h D := fun D hD => by
      simp only [hh]
      positivity
    rw [hamp D hD, hamp Ds hDs.1]
    exact div_lt_div_of_pos_left hA (sqrt_pos.2 (hpos Ds hDs.1))
      (sqrt_lt_sqrt (hpos Ds hDs.1).le (hmin D hD hne))

end PhysicsMath.StatisticalMechanics.StochasticResonance

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import PhysicsMath.Mathematics.VectorBrownian

/-!
# Itô's formula in the mean for additive noise

Let `Y(t) = Y(0) + ∫₀ᵗ b(Y) + L W(t)`, with a Lipschitz field `b`, a constant linear map `L`, a
vector `W` of independent Brownian motions and `Y(0)` independent of `W`. For every `φ` that is `C²`
with compact support,
`E φ(Y_t) = E φ(Y_0) + ∫₀ᵗ E (𝓛φ)(Y_s) ds`, `𝓛φ = Dφ(b) + ½ ∑ⱼ D²φ(L eⱼ, L eⱼ)`.
The initial value needs no moments. No stochastic integral is used: the increment `W_{t+h} - W_t` is
independent of `Y_t`, and Taylor's formula over an interval of length `h` has a remainder `o(h)` in
the mean. Pure probability; no physical assumption is used.

Not covered: noise whose strength depends on the state, and Itô's formula path by path.

## Main definitions
- `noiseGenerator b L φ`: the operator `𝓛φ`

## Main results
- `IsVectorBrownian.hasDerivAt_integral_comp_sdeSolution`: `d/dt E φ(Y_t) = E (𝓛φ)(Y_t)`
- `IsVectorBrownian.integral_comp_sdeSolution`: the integrated form

## References
- E. Nelson, *Dynamical Theories of Brownian Motion*, Princeton University Press (1967)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Metric intervalIntegral
open scoped Topology NNReal

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- **The generator** of the equation `dY = b(Y) dt + L dW`:
`𝓛φ(y) = Dφ(y)(b y) + ½ ∑ⱼ D²φ(y)(L eⱼ, L eⱼ)`. -/
noncomputable def noiseGenerator (b : E → E) (L : (Fin k → ℝ) →L[ℝ] E) (φ : E → ℝ) (y : E) : ℝ :=
  fderiv ℝ φ y (b y)
    + 1 / 2 * ∑ j, fderiv ℝ (fderiv ℝ φ) y (L (Pi.single j 1)) (L (Pi.single j 1))

/-! ### Taylor's formula with a uniform remainder -/

/-- The second-order Taylor remainder is bounded by the oscillation of the second derivative on the
segment. -/
theorem abs_taylor_two_le {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (y u : E) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ φ) (y + θ • u) - fderiv ℝ (fderiv ℝ φ) y‖ ≤ C) :
    |φ (y + u) - φ y - fderiv ℝ φ y u - 1 / 2 * fderiv ℝ (fderiv ℝ φ) y u u| ≤ C * ‖u‖ ^ 2 := by
  set D := fderiv ℝ φ with hD
  set H := fderiv ℝ D y with hH
  have hφd : Differentiable ℝ φ := hφ.differentiable two_ne_zero
  have hDc : ContDiff ℝ 1 D := hφ.fderiv_right (by norm_num)
  have hDd : Differentiable ℝ D := hDc.differentiable one_ne_zero
  have hsymm : ∀ v w, H v w = H w v := fun v w =>
    second_derivative_symmetric (fun z => (hφd z).hasFDerivAt) (hDd y).hasFDerivAt v w
  -- the first derivative
  have h1 : ∀ θ ∈ Icc (0 : ℝ) 1, ‖D (y + θ • u) - D y - H (θ • u)‖ ≤ C * ‖u‖ := by
    intro θ hθ
    have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => D (y + s • u) - s • H u)
        (fderiv ℝ D (y + s • u) u - H u) (Icc 0 1) s := by
      intro s _
      have hl : HasDerivAt (fun s : ℝ => y + s • u) u s := by
        simpa using ((hasDerivAt_id s).smul_const u).const_add y
      have h2 := (hDd (y + s • u)).hasFDerivAt.comp_hasDerivAt s hl
      have h3 : HasDerivAt (fun s : ℝ => s • H u) (H u) s := by
        simpa using (hasDerivAt_id s).smul_const (H u)
      exact (h2.sub h3).hasDerivWithinAt
    have hb : ∀ s ∈ Ico (0 : ℝ) 1, ‖fderiv ℝ D (y + s • u) u - H u‖ ≤ C * ‖u‖ := by
      intro s hs
      change ‖(fderiv ℝ D (y + s • u) - H) u‖ ≤ C * ‖u‖
      exact ContinuousLinearMap.le_of_opNorm_le _ (hC s ⟨hs.1, hs.2.le⟩) u
    have h4 := norm_image_sub_le_of_norm_deriv_le_segment' hd hb θ hθ
    have h5 : D (y + θ • u) - D y - H (θ • u)
        = (D (y + θ • u) - θ • H u) - (D (y + (0 : ℝ) • u) - (0 : ℝ) • H u) := by
      rw [map_smul, zero_smul, zero_smul, add_zero, sub_zero]
      abel
    rw [h5]
    refine h4.trans ?_
    rw [sub_zero]
    exact mul_le_of_le_one_right (mul_nonneg hC0 (norm_nonneg u)) hθ.2
  have hd : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ => φ (y + s • u) - s * D y u - s ^ 2 / 2 * H u u)
        (D (y + s • u) u - D y u - s * H u u) (Icc 0 1) s := by
    intro s _
    have hl : HasDerivAt (fun s : ℝ => y + s • u) u s := by
      simpa using ((hasDerivAt_id s).smul_const u).const_add y
    have h2 := (hφd (y + s • u)).hasFDerivAt.comp_hasDerivAt s hl
    have h3 : HasDerivAt (fun s : ℝ => s * D y u) (D y u) s := by
      simpa using (hasDerivAt_id s).mul_const (D y u)
    have h4 : HasDerivAt (fun s : ℝ => s ^ 2 / 2 * H u u) (s * H u u) s := by
      refine (((hasDerivAt_pow 2 s).div_const 2).mul_const (H u u)).congr_deriv ?_
      norm_num
    exact ((h2.sub h3).sub h4).hasDerivWithinAt
  have hb : ∀ s ∈ Ico (0 : ℝ) 1, ‖D (y + s • u) u - D y u - s * H u u‖ ≤ C * ‖u‖ ^ 2 := by
    intro s hs
    have h2 : D (y + s • u) u - D y u - s * H u u = (D (y + s • u) - D y - H (s • u)) u := by
      simp [map_smul]
    rw [h2, pow_two, ← mul_assoc]
    exact ContinuousLinearMap.le_of_opNorm_le _ (h1 s ⟨hs.1, hs.2.le⟩) u
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 ⟨zero_le_one, le_rfl⟩
  rw [sub_zero, mul_one, Real.norm_eq_abs] at h
  refine le_of_eq_of_le (congrArg abs ?_) h
  simp only [one_smul, zero_smul, add_zero, one_pow, zero_mul, sub_zero, one_mul,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
  ring

/-! ### The path over a short time -/

/-- An estimate for `∫ (D - a)` when `D(s) ≤ g(s) + K ∫_t^s D`. -/
theorem integral_le_exp_mul_integral {D g : ℝ → ℝ} (hD : Continuous D) (hg : Continuous g)
    (hg0 : ∀ s, 0 ≤ g s) {K : ℝ} (hK : 0 ≤ K) {t h : ℝ} (hh : 0 ≤ h)
    (hle : ∀ s ∈ Icc t (t + h), D s ≤ g s + K * ∫ r in t..s, D r) :
    ∫ r in t..t + h, D r ≤ Real.exp (K * h) * ∫ r in t..t + h, g r := by
  set I : ℝ → ℝ := fun s => ∫ r in t..s, D r with hI
  set G : ℝ → ℝ := fun s => ∫ r in t..s, g r with hG
  have hId : ∀ s, HasDerivAt I (D s) s := fun s => (hD.integral_hasStrictDerivAt t s).hasDerivAt
  have hGd : ∀ s, HasDerivAt G (g s) s := fun s => (hg.integral_hasStrictDerivAt t s).hasDerivAt
  have hd : ∀ s, HasDerivAt (fun s => Real.exp (-(K * (s - t))) * I s - G s)
      (Real.exp (-(K * (s - t))) * (D s - K * I s) - g s) s := by
    intro s
    have he := ((((hasDerivAt_id s).sub_const t).const_mul K).neg).exp
    refine ((he.mul (hId s)).sub (hGd s)).congr_deriv ?_
    simp only [id_eq, Pi.neg_apply, mul_one]
    ring
  have hanti : AntitoneOn (fun s => Real.exp (-(K * (s - t))) * I s - G s) (Icc t (t + h)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt)
      fun s hs => ?_
    rw [interior_Icc] at hs
    have h1 := hle s (Ioo_subset_Icc_self hs)
    have h2 : Real.exp (-(K * (s - t))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hK (sub_nonneg.2 hs.1.le)))
    have h3 : Real.exp (-(K * (s - t))) * (D s - K * I s)
        ≤ Real.exp (-(K * (s - t))) * g s :=
      mul_le_mul_of_nonneg_left (by simp only [hI]; linarith) (Real.exp_pos _).le
    have h4 := mul_le_of_le_one_left (hg0 s) h2
    linarith
  have h0 := hanti (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
    (by linarith : t ≤ t + h)
  simp only [hI, hG, integral_same, mul_zero, sub_zero, add_sub_cancel_left] at h0
  have h1 : Real.exp (-(K * h)) * I (t + h) ≤ G (t + h) := by
    simp only [hI, hG]
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (K * h)).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2

/-- **A short time step** of `Y(t) = y + ∫₀ᵗ b(Y) + n(t)`: the drift over `[t, t + h]` is
`h b(Y_t)` up to an error that is controlled by the integral of the size `a` of the noise. -/
theorem IsDrivenSolution.norm_drift_sub_le [CompleteSpace E] {b : E → E} {K : ℝ≥0}
    {n : ℝ → E} {y : E} {Y : ℝ → E}
    (hY : IsDrivenSolution b n y Y) (hb : LipschitzWith K b) (hYc : Continuous Y) {t h : ℝ}
    (ht : 0 ≤ t) (hh : 0 ≤ h) {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ s, 0 ≤ g s)
    (hng : ∀ s ∈ Icc t (t + h), ‖n s - n t‖ ≤ g s) :
    ‖(∫ s in t..t + h, b (Y s)) - h • b (Y t)‖
      ≤ K * (Real.exp (K * h) * (h * (h * ‖b (Y t)‖) + ∫ s in t..t + h, g s)) := by
  have hbY : Continuous fun s => b (Y s) := hb.continuous.comp hYc
  have hD : Continuous fun s => ‖Y s - Y t‖ := (hYc.sub continuous_const).norm
  have hstep : ∀ s ∈ Icc t (t + h),
      ‖Y s - Y t‖ ≤ (h * ‖b (Y t)‖ + g s) + K * ∫ r in t..s, ‖Y r - Y t‖ := by
    intro s hs
    have hs0 : 0 ≤ s := ht.trans hs.1
    have heq : Y s - Y t = (∫ r in t..s, (b (Y r) - b (Y t)))
          + (s - t) • b (Y t) + (n s - n t) := by
      rw [intervalIntegral.integral_sub (hbY.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, hY.eq s hs0, hY.eq t ht,
        ← integral_add_adjacent_intervals (hbY.intervalIntegrable 0 t) (hbY.intervalIntegrable t s)]
      abel
    have h1 : ‖∫ r in t..s, (b (Y r) - b (Y t))‖ ≤ K * ∫ r in t..s, ‖Y r - Y t‖ := by
      rw [← intervalIntegral.integral_const_mul]
      exact norm_integral_le_of_norm_le hs.1 (ae_of_all _ fun r _ => hb.norm_sub_le _ _)
        ((continuous_const.mul hD).intervalIntegrable _ _)
    have h2 : ‖(s - t) • b (Y t)‖ ≤ h * ‖b (Y t)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hs.1)]
      exact mul_le_mul_of_nonneg_right (by linarith [hs.2]) (norm_nonneg _)
    have h3 := hng s hs
    rw [heq]
    refine norm_add₃_le.trans ?_
    linarith
  have hgh : Continuous fun s => h * ‖b (Y t)‖ + g s := continuous_const.add hg
  have hmain := integral_le_exp_mul_integral hD hgh
    (fun s => add_nonneg (mul_nonneg hh (norm_nonneg _)) (hg0 s)) K.2 hh hstep
  have hsum : ∫ s in t..t + h, (h * ‖b (Y t)‖ + g s)
      = h * (h * ‖b (Y t)‖) + ∫ s in t..t + h, g s := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hg.intervalIntegrable _ _),
      intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
  rw [hsum] at hmain
  have heq : (∫ s in t..t + h, b (Y s)) - h • b (Y t) = ∫ s in t..t + h, (b (Y s) - b (Y t)) := by
    rw [intervalIntegral.integral_sub (hbY.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, add_sub_cancel_left]
  rw [heq]
  refine (norm_integral_le_of_norm_le (by linarith : t ≤ t + h)
    (g := fun s => (K : ℝ) * ‖Y s - Y t‖) (ae_of_all _ fun r _ => hb.norm_sub_le _ _)
    ((continuous_const.mul hD).intervalIntegrable _ _)).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left hmain K.2

/-! ### The remainder of one time step, path by path -/

omit [NormedSpace ℝ E] in
/-- A continuous function that vanishes outside a compact set is bounded and uniformly
continuous. -/
theorem exists_bound_and_uniformContinuous_of_eq_zero {F : Type*} [NormedAddCommGroup F]
    {f : E → F} (hf : Continuous f) {s : Set E} (hs : IsCompact s) (h0 : ∀ x ∉ s, f x = 0) :
    (∃ M, ∀ x, ‖f x‖ ≤ M) ∧ UniformContinuous f := by
  have h : HasCompactSupport f := HasCompactSupport.intro hs h0
  exact ⟨h.exists_bound_of_continuous hf, h.uniformContinuous_of_continuous hf⟩

set_option maxHeartbeats 1000000 in
-- The second derivative is a bilinear map, which makes unification slow in this long estimate.
/-- The pointwise estimate of one time step: `y` is the state at the beginning, `R` the drift and
`N` the increment of the noise. -/
theorem exists_step_remainder_le {b : E → E} {K : ℝ≥0} (hb : LipschitzWith K b) {φ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∃ h₀ C, 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 ≤ C ∧ ∀ ε > 0, ∃ δ > 0, ∀ (y R N : E) (h A V : ℝ), 0 ≤ h →
      h ≤ h₀ → 0 ≤ A → 0 ≤ V → ‖N‖ ≤ ℓ * V →
      ‖R - h • b y‖ ≤ K * Real.exp K * h * (h * ‖b y‖ + ℓ * A) →
      |φ (y + R + N) - φ y - h * fderiv ℝ φ y (b y) - fderiv ℝ φ y N
          - 1 / 2 * fderiv ℝ (fderiv ℝ φ) y N N|
        ≤ C * (h * ((1 + (A + V)) * (h + (A + V))) + ε * (h + (A + V)) ^ 2
          + (h + (A + V)) ^ 3 / δ) := by
  have htaylor := abs_taylor_two_le hφ
  obtain ⟨D, hD⟩ : ∃ D : E → E →L[ℝ] ℝ, D = fderiv ℝ φ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : E → E →L[ℝ] E →L[ℝ] ℝ, H = fderiv ℝ D := ⟨_, rfl⟩
  rw [← hD, ← hH] at htaylor ⊢
  have hDc : ContDiff ℝ 1 D := hD ▸ hφ.fderiv_right (by norm_num)
  have hHc : Continuous H := hH ▸ hDc.continuous_fderiv one_ne_zero
  have hD0' : ∀ x ∉ tsupport φ, D x = 0 := fun x hx => by
    rw [hD]
    exact fderiv_of_notMem_tsupport ℝ hx
  have hH0' : ∀ x ∉ tsupport φ, H x = 0 := fun x hx => by
    rw [hH, hD]
    exact fderiv_of_notMem_tsupport ℝ fun hmem => hx (tsupport_fderiv_subset ℝ hmem)
  obtain ⟨⟨M1, hM1⟩, -⟩ :=
    exists_bound_and_uniformContinuous_of_eq_zero (F := E →L[ℝ] ℝ) hDc.continuous hφc.isCompact hD0'
  obtain ⟨⟨M2, hM2⟩, hHu⟩ :=
    exists_bound_and_uniformContinuous_of_eq_zero (F := E →L[ℝ] E →L[ℝ] ℝ) hHc hφc.isCompact hH0'
  have hM10 : 0 ≤ M1 := le_trans (norm_nonneg (D 0)) (hM1 0)
  have hM20 : 0 ≤ M2 := le_trans (norm_nonneg (H 0)) (hM2 0)
  obtain ⟨r, hr0, hr⟩ : ∃ r, 0 ≤ r ∧ ∀ z ∈ tsupport φ, ‖z‖ ≤ r := by
    obtain ⟨r, hr⟩ := hφc.isCompact.isBounded.exists_norm_le
    exact ⟨max r 0, le_max_right _ _, fun z hz => (hr z hz).trans (le_max_left _ _)⟩
  set β := ‖b 0‖ + K with hβ
  have hβ0 : 0 ≤ β := add_nonneg (norm_nonneg _) K.2
  have hbg : ∀ z, ‖b z‖ ≤ β * (1 + ‖z‖) := by
    intro z
    have h1 := hb.norm_sub_le z 0
    have h2 := norm_le_norm_add_norm_sub' (b z) (b 0)
    rw [sub_zero] at h1
    rw [hβ]
    nlinarith [mul_nonneg (norm_nonneg (b 0)) (norm_nonneg z), K.coe_nonneg]
  set c1 := (K : ℝ) * Real.exp K with hc1
  have hc10 : 0 ≤ c1 := mul_nonneg K.2 (Real.exp_pos _).le
  set c2 := 2 * β * (1 + r + c1 * ℓ + ℓ) with hc2
  have hc20 : 0 ≤ c2 := by positivity
  set c3 := (1 + c1) * c2 + c1 * ℓ with hc3
  have hc30 : 0 ≤ c3 := by positivity
  set c4 := c3 + ℓ with hc4
  have hc40 : 0 ≤ c4 := by positivity
  set h₀ := 1 / (2 * β * (1 + c1) + 1) with hh₀
  have hh₀0 : 0 < h₀ := by positivity
  have hh₀1 : h₀ ≤ 1 := by
    rw [hh₀, div_le_one (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  set C := M1 * c1 * (c2 + ℓ) + M2 * c3 * (c4 + ℓ) + c4 ^ 2 + 2 * M2 * c4 ^ 3 with hC
  have hC0 : 0 ≤ C := by positivity
  have hh₀b : β * ((1 + c1) * h₀) ≤ 1 / 2 := by
    rw [hh₀, mul_one_div, mul_div_assoc', div_le_iff₀ (by positivity)]
    linear_combination (1 / 2 : ℝ) * (zero_le_one' ℝ)
  clear_value h₀ C c4 c3 c2 c1 β
  refine ⟨h₀, C, hh₀0, hh₀1, hC0, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1 hHu ε hε
  refine ⟨δ, hδ, fun y R N h A V hh0 hh hA hV hN hR => ?_⟩
  set Z := A + V with hZ
  have hZ0 : 0 ≤ Z := add_nonneg hA hV
  have hh1 : h ≤ 1 := hh.trans hh₀1
  have hRHS : 0 ≤ C * (h * ((1 + Z) * (h + Z)) + ε * (h + Z) ^ 2 + (h + Z) ^ 3 / δ) :=
    mul_nonneg hC0 (by positivity)
  set u := R + N with hu
  rw [add_assoc, ← hu]
  by_cases hcase : ∃ θ ∈ Icc (0 : ℝ) 1, ‖y + θ • u‖ ≤ r
  swap
  · -- The whole segment is outside the support.
    have hout : ∀ θ ∈ Icc (0 : ℝ) 1, y + θ • u ∉ tsupport φ := fun θ hθ hmem =>
      hcase ⟨θ, hθ, hr _ hmem⟩
    have h0 : y ∉ tsupport φ := by simpa using hout 0 ⟨le_rfl, zero_le_one⟩
    have h1 : y + u ∉ tsupport φ := by simpa using hout 1 ⟨zero_le_one, le_rfl⟩
    have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport h0
    have hφ1 : φ (y + u) = 0 := image_eq_zero_of_notMem_tsupport h1
    rw [hφ0, hφ1, hD0' y h0, hH0' y h0]
    simpa using hRHS
  obtain ⟨θ, hθ, hθr⟩ := hcase
  have hRb : ‖R‖ ≤ h * (1 + c1) * ‖b y‖ + c1 * ℓ * h * A := by
    have h1 := norm_le_norm_add_norm_sub' R (h • b y)
    rw [norm_smul, Real.norm_of_nonneg hh0] at h1
    have h2 : c1 * h * (h * ‖b y‖) ≤ c1 * h * ‖b y‖ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hh1)
        (mul_nonneg hc10 hh0)
    have h3 : ‖R‖ ≤ h * ‖b y‖ + c1 * h * (h * ‖b y‖ + ℓ * A) := h1.trans (add_le_add le_rfl hR)
    linear_combination h3 + h2
  have hby : ‖b y‖ ≤ c2 * (1 + Z) := by
    have hyu : ‖y‖ ≤ r + ‖u‖ := by
      have h1 := norm_sub_le (y + θ • u) (θ • u)
      rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hθ.1] at h1
      have h2 := mul_le_of_le_one_left (norm_nonneg u) hθ.2
      linarith
    have huR : ‖u‖ ≤ h * (1 + c1) * ‖b y‖ + c1 * ℓ * h * A + ℓ * V :=
      (norm_add_le _ _).trans (add_le_add hRb hN)
    have h1 : β * (h * (1 + c1)) ≤ 1 / 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hβ0) hh₀b
      rw [mul_comm h]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    have h3 : c1 * ℓ * h * A ≤ c1 * ℓ * A :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hh1) hA
    have h4 : ‖b y‖ ≤ β * (1 + r + h * (1 + c1) * ‖b y‖ + c1 * ℓ * A + ℓ * V) :=
      (hbg y).trans (mul_le_mul_of_nonneg_left (by linarith) hβ0)
    have h5 : β * (h * (1 + c1)) * ‖b y‖ ≤ 1 / 2 * ‖b y‖ :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h6 : 1 + r + c1 * ℓ * A + ℓ * V ≤ (1 + r + c1 * ℓ + ℓ) * (1 + Z) := by
      have e1 : c1 * ℓ * A ≤ c1 * ℓ * Z :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hV) (by positivity)
      have e2 : ℓ * V ≤ ℓ * Z := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) hℓ
      nlinarith [mul_nonneg hr0 hZ0, mul_nonneg hc10 hℓ]
    have h7 := mul_le_mul_of_nonneg_left h6 hβ0
    rw [hc2]
    linear_combination 2 * h4 + 2 * h5 + 2 * h7
  have hRZ : ‖R‖ ≤ c3 * h * (1 + Z) := by
    have h1 : h * (1 + c1) * ‖b y‖ ≤ h * (1 + c1) * (c2 * (1 + Z)) :=
      mul_le_mul_of_nonneg_left hby (by positivity)
    have h2 : c1 * ℓ * h * A ≤ c1 * ℓ * h * (1 + Z) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hc3]
    linear_combination hRb + h1 + h2
  have hNZ : ‖N‖ ≤ ℓ * (h + Z) :=
    hN.trans (mul_le_mul_of_nonneg_left (by linarith) hℓ)
  have huZ : ‖u‖ ≤ c4 * (h + Z) := by
    have h1 : c3 * h * (1 + Z) ≤ c3 * (h + Z) := by
      have := mul_le_of_le_one_left hZ0 hh1
      nlinarith [mul_le_mul_of_nonneg_left this hc30]
    have h2 := (norm_add_le R N).trans (add_le_add (hRZ.trans h1) hNZ)
    rw [hc4]
    linear_combination h2
  -- The three parts of the remainder.
  have hsplit : φ (y + u) - φ y - h * D y (b y) - D y N - 1 / 2 * H y N N
      = (φ (y + u) - φ y - D y u - 1 / 2 * H y u u) + D y (R - h • b y)
        + 1 / 2 * (H y R u + H y N R) := by
    have h1 : H y u u = H y R u + H y N R + H y N N := by
      simp only [hu, map_add, add_apply]
      ring
    have h2 : D y u = D y R + D y N := by rw [hu, map_add]
    rw [map_sub, map_smul, smul_eq_mul, h1, h2]
    ring
  have hrem : |φ (y + u) - φ y - D y u - 1 / 2 * H y u u| ≤ (ε + 2 * M2 * ‖u‖ / δ) * ‖u‖ ^ 2 := by
    refine htaylor y u (by positivity) fun τ hτ => ?_
    rcases lt_or_ge ‖u‖ δ with hlt | hge
    · have h1 : dist (y + τ • u) y < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans_lt hlt
      have h2 := (huc h1).le
      rw [dist_eq_norm] at h2
      exact h2.trans (le_add_of_nonneg_right (by positivity))
    · have h1 : 2 * M2 ≤ 2 * M2 * ‖u‖ / δ := by
        rw [le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left hge (by positivity)
      have h2 := (norm_sub_le (H (y + τ • u)) (H y)).trans (add_le_add (hM2 _) (hM2 _))
      change ‖H (y + τ • u) - H y‖ ≤ _
      linarith
  have hrem' : |φ (y + u) - φ y - D y u - 1 / 2 * H y u u|
      ≤ c4 ^ 2 * (ε * (h + Z) ^ 2) + 2 * M2 * c4 ^ 3 * ((h + Z) ^ 3 / δ) := by
    refine hrem.trans ?_
    have h1 : (ε + 2 * M2 * ‖u‖ / δ) * ‖u‖ ^ 2
        ≤ (ε + 2 * M2 * (c4 * (h + Z)) / δ) * (c4 * (h + Z)) ^ 2 := by
      gcongr
    refine h1.trans_eq ?_
    ring
  have hdrift : |D y (R - h • b y)| ≤ M1 * c1 * (c2 + ℓ) * (h * ((1 + Z) * (h + Z))) := by
    have h1 := (D y).le_of_opNorm_le (hM1 y) (R - h • b y)
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    have h2 : h * ‖b y‖ + ℓ * A ≤ (c2 + ℓ) * ((1 + Z) * (h + Z)) := by
      have e1 : h * ‖b y‖ ≤ c2 * ((1 + Z) * (h + Z)) := by
        have := mul_le_mul_of_nonneg_left hby hh0
        have e : h * (c2 * (1 + Z)) ≤ c2 * ((1 + Z) * (h + Z)) := by
          have : 0 ≤ c2 * (1 + Z) * Z := by positivity
          linear_combination this
        linarith
      have e2 : ℓ * A ≤ ℓ * ((1 + Z) * (h + Z)) := by
        refine mul_le_mul_of_nonneg_left ?_ hℓ
        have : 0 ≤ h + h * Z + Z * Z := by positivity
        nlinarith
      linear_combination e1 + e2
    have h3 := mul_le_mul_of_nonneg_left (hR.trans (mul_le_mul_of_nonneg_left h2
      (mul_nonneg hc10 hh0))) hM10
    refine h3.trans_eq ?_
    ring
  have hcross : |1 / 2 * (H y R u + H y N R)| ≤ M2 * c3 * (c4 + ℓ) * (h * ((1 + Z) * (h + Z))) := by
    have hbil : ∀ v w : E, |H y v w| ≤ M2 * ‖v‖ * ‖w‖ := fun v w => by
      rw [← Real.norm_eq_abs]
      exact ((H y).le_opNorm₂ v w).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hM2 y) (norm_nonneg v)) (norm_nonneg w))
    have h1 : |H y R u| ≤ M2 * (c3 * h * (1 + Z)) * (c4 * (h + Z)) :=
      (hbil R u).trans (mul_le_mul (mul_le_mul_of_nonneg_left hRZ hM20) huZ (norm_nonneg _)
        (mul_nonneg hM20 (by positivity)))
    have h2 : |H y N R| ≤ M2 * (ℓ * (h + Z)) * (c3 * h * (1 + Z)) :=
      (hbil N R).trans (mul_le_mul (mul_le_mul_of_nonneg_left hNZ hM20) hRZ (norm_nonneg _)
        (mul_nonneg hM20 (by positivity)))
    have h3 := (abs_add_le (H y R u) (H y N R)).trans (add_le_add h1 h2)
    have h4 : 0 ≤ M2 * c3 * (c4 + ℓ) * (h * ((1 + Z) * (h + Z))) := by positivity
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linear_combination (1 / 2 : ℝ) * h3 + (1 / 2 : ℝ) * h4
  rw [hsplit]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add hrem' hdrift) hcross).trans ?_)
  have e1 : 0 ≤ h * ((1 + Z) * (h + Z)) := by positivity
  have e2 : 0 ≤ ε * (h + Z) ^ 2 := by positivity
  have e3 : 0 ≤ (h + Z) ^ 3 / δ := by positivity
  have f1 : 0 ≤ (c4 ^ 2 + 2 * M2 * c4 ^ 3) * (h * ((1 + Z) * (h + Z))) := by positivity
  have f2 : 0 ≤ (M1 * c1 * (c2 + ℓ) + M2 * c3 * (c4 + ℓ) + 2 * M2 * c4 ^ 3)
        * (ε * (h + Z) ^ 2) := by
    positivity
  have f3 : 0 ≤ (M1 * c1 * (c2 + ℓ) + M2 * c3 * (c4 + ℓ) + c4 ^ 2) * ((h + Z) ^ 3 / δ) := by
    positivity
  rw [hC]
  linear_combination f1 + f2 + f3

/-! ### The mean -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → Fin k → ℝ}
  {b : E → E} {K : ℝ≥0} {L : (Fin k → ℝ) →L[ℝ] E} {y₀ : Ω → E} {φ : E → ℝ}

theorem continuous_noiseGenerator (hb : Continuous b) (hφ : ContDiff ℝ 2 φ) :
    Continuous (noiseGenerator b L φ) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ φ)) := h1.continuous_fderiv one_ne_zero
  refine (h1.continuous.clm_apply hb).add (continuous_const.mul
      (continuous_finsetSum _ fun j _ => ?_))
  exact (h2.clm_apply continuous_const).clm_apply continuous_const

theorem hasCompactSupport_noiseGenerator (hφc : HasCompactSupport φ) :
    HasCompactSupport (noiseGenerator b L φ) := by
  refine HasCompactSupport.intro hφc.isCompact fun x hx => ?_
  have h1 : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hx
  have h2 : fderiv ℝ (fderiv ℝ φ) x = 0 :=
    fderiv_of_notMem_tsupport ℝ fun hmem => hx (tsupport_fderiv_subset ℝ hmem)
  simp [noiseGenerator, h1, h2]

/-- The average over `[t, t + h]` of the size of the increment of the noise since `t`. -/
noncomputable def meanIncrementSize (W : ℝ≥0 → Ω → Fin k → ℝ) (t h : ℝ≥0) (ω : Ω) : ℝ :=
  (h : ℝ)⁻¹ * ∫ s in (t : ℝ)..t + h, ∑ i, |W s.toNNReal ω i - W t ω i|

theorem meanIncrementSize_nonneg (t h : ℝ≥0) (ω : Ω) : 0 ≤ meanIncrementSize W t h ω :=
  mul_nonneg (inv_nonneg.2 h.coe_nonneg)
      (intervalIntegral.integral_nonneg (le_add_of_nonneg_right h.coe_nonneg)
    fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

variable (hW : IsVectorBrownian W P)

include hW

/-- The moments of the averaged increment, by Jensen's inequality and Fubini's theorem. -/
theorem integral_meanIncrementSize_pow_le (p : ℕ) : ∃ C, 0 ≤ C ∧ ∀ t h : ℝ≥0, 0 < h →
    Integrable (fun ω => meanIncrementSize W t h ω ^ (p + 1)) P ∧
      ∫ ω, meanIncrementSize W t h ω ^ (p + 1) ∂P ≤ C * √(h : ℝ) ^ (p + 1) := by
  have := hW.isProbabilityMeasure
  obtain ⟨C, hC0, hC⟩ := hW.integral_sum_abs_increment_pow_le p
  refine ⟨C, hC0, fun t h hh => ?_⟩
  have hhr : (0 : ℝ) < h := hh
  set g : ℝ → Ω → ℝ := fun s ω => ∑ i, |W s.toNNReal ω i - W t ω i| with hg
  have hgc : ∀ ω, Continuous fun s => g s ω := fun ω =>
    continuous_finsetSum _ fun i _ => ((((continuous_apply i).comp
      ((hW.continuous ω).comp continuous_real_toNNReal))).sub continuous_const).abs
  have hgm : ∀ s, Measurable (g s) := fun s => Finset.measurable_sum _ fun i _ =>
    continuous_abs.measurable.comp ((hW.measurable_eval _ i).sub (hW.measurable_eval _ i))
  have hg0 : ∀ s ω, 0 ≤ g s ω := fun s ω => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hjoint : StronglyMeasurable (Function.uncurry g) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hgc
      fun s => (hgm s).stronglyMeasurable
  have hle : (t : ℝ) ≤ t + h := le_add_of_nonneg_right h.coe_nonneg
  set μ := volume.restrict (Ioc (t : ℝ) (t + h)) with hμ
  have hinc : ∀ s ∈ Ioc (t : ℝ) (t + h), Integrable (fun ω => g s ω ^ (p + 1)) P ∧
      ∫ ω, g s ω ^ (p + 1) ∂P ≤ C * √(h : ℝ) ^ (p + 1) := by
    intro s hs
    have hs0 : 0 ≤ s := t.coe_nonneg.trans hs.1.le
    set r : ℝ≥0 := s.toNNReal - t with hr
    have hts : t + r = s.toNNReal := by
      refine add_tsub_cancel_of_le ?_
      exact (Real.le_toNNReal_iff_coe_le hs0).2 hs.1.le
    have hrh : (r : ℝ) ≤ h := by
      have h1 : ((t + r : ℝ≥0) : ℝ) = s := by rw [hts, Real.coe_toNNReal s hs0]
      rw [NNReal.coe_add] at h1
      linarith [hs.2]
    have heq : (fun ω => g s ω ^ (p + 1))
        = fun ω => IsVectorBrownian.incrementSize W t r ω ^ (p + 1) := by
      funext ω
      simp only [hg, IsVectorBrownian.incrementSize, hts]
    rw [heq]
    refine ⟨hW.integrable_incrementSize_pow t r _, (hC t r).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt hrh) _) hC0
  have hjm : AEStronglyMeasurable (Function.uncurry fun s ω => g s ω ^ (p + 1)) (μ.prod P) :=
    (hjoint.pow (p + 1)).aestronglyMeasurable
  have hprod : Integrable (Function.uncurry fun s ω => g s ω ^ (p + 1)) (μ.prod P) := by
    rw [integrable_prod_iff hjm]
    refine ⟨?_, ?_⟩
    · rw [hμ]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using (hinc s hs).1
    · refine Integrable.mono' (g := fun _ => C * √(h : ℝ) ^ (p + 1)) (integrable_const _)
        hjm.norm.integral_prod_right' ?_
      rw [hμ]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have : ∀ ω, ‖Function.uncurry (fun s ω => g s ω ^ (p + 1)) (s, ω)‖ = g s ω ^ (p + 1) :=
        fun ω => Real.norm_of_nonneg (pow_nonneg (hg0 s ω) _)
      simp only [this]
      rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun ω => pow_nonneg (hg0 s ω) _)]
      exact (hinc s hs).2
  -- Jensen's inequality for the average over the time interval.
  have hjensen : ∀ ω, meanIncrementSize W t h ω ^ (p + 1) ≤ (h : ℝ)⁻¹
        * ∫ s, g s ω ^ (p + 1) ∂μ := by
    intro ω
    have hvol : volume.real (Ioc (t : ℝ) (t + h)) = h := by
      rw [Real.volume_real_Ioc_of_le hle, add_sub_cancel_left]
    have havg : ∀ f : ℝ → ℝ, (⨍ s in Ioc (t : ℝ) (t + h), f s)
        = (h : ℝ)⁻¹ * ∫ s in Ioc (t : ℝ) (t + h), f s := by
      intro f
      rw [setAverage_eq, hvol, smul_eq_mul]
    have hj := (convexOn_pow (p + 1)).map_set_average_le (μ := volume) (t := Ioc (t : ℝ) (t + h))
      (f := fun s => g s ω) (continuous_pow _).continuousOn isClosed_Ici
      (by rw [Real.volume_Ioc, add_sub_cancel_left]; simpa using hh.ne')
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (ae_of_all _ fun s => hg0 s ω) (hgc ω).integrableOn_Ioc
      ((hgc ω).pow _).integrableOn_Ioc
    rw [havg, havg] at hj
    unfold meanIncrementSize
    rw [intervalIntegral.integral_of_le hle]
    exact hj
  have hright : Integrable (fun ω => (h : ℝ)⁻¹ * ∫ s, g s ω ^ (p + 1) ∂μ) P :=
    hprod.integral_prod_right.const_mul _
  have hAm : AEStronglyMeasurable (fun ω => meanIncrementSize W t h ω ^ (p + 1)) P := by
    have h1 : StronglyMeasurable fun ω => ∫ s, g s ω ∂μ := hjoint.integral_prod_left'
    have h2 : (fun ω => meanIncrementSize W t h ω) = fun ω => (h : ℝ)⁻¹ * ∫ s, g s ω ∂μ := by
      funext ω
      rw [meanIncrementSize, intervalIntegral.integral_of_le hle]
    exact ((h2 ▸ h1.const_mul _).pow _).aestronglyMeasurable
  have hint : Integrable (fun ω => meanIncrementSize W t h ω ^ (p + 1)) P := by
    refine hright.mono' hAm (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (meanIncrementSize_nonneg t h ω) _)]
    exact hjensen ω
  refine ⟨hint, (MeasureTheory.integral_mono hint hright hjensen).trans ?_⟩
  rw [MeasureTheory.integral_const_mul, ← integral_integral_swap hprod]
  have h1 : ∫ s, ∫ ω, g s ω ^ (p + 1) ∂P ∂μ ≤ ∫ _ in Ioc (t : ℝ) (t + h),
      C * √(h : ℝ) ^ (p + 1) := by
    refine integral_mono_ae hprod.integral_prod_left (integrable_const _) ?_
    rw [hμ]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using (hinc s hs).2
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hle, add_sub_cancel_left, smul_eq_mul] at h1
  refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 h.coe_nonneg)).trans_eq ?_
  field_simp

/-- The moments of the total size of the noise on a short time interval. -/
theorem integral_noiseSize_le : ∃ C, 0 ≤ C ∧ ∀ t h : ℝ≥0, 0 < h → h ≤ 1 →
    let Z := fun ω => meanIncrementSize W t h ω + IsVectorBrownian.incrementSize W t h ω
    Integrable Z P ∧ Integrable (fun ω => Z ω ^ 2) P ∧ Integrable (fun ω => Z ω ^ 3) P ∧
      ∫ ω, (1 + Z ω) * (h + Z ω) ∂P ≤ C * √(h : ℝ) ∧
      ∫ ω, (h + Z ω) ^ 2 ∂P ≤ C * h ∧
      ∫ ω, (h + Z ω) ^ 3 ∂P ≤ C * h * √(h : ℝ) := by
  have := hW.isProbabilityMeasure
  -- the moments of the sum
  have hmom : ∀ p : ℕ, ∃ C, 0 ≤ C ∧ ∀ t h : ℝ≥0, 0 < h →
      Integrable (fun ω => (meanIncrementSize W t h ω
        + IsVectorBrownian.incrementSize W t h ω) ^ (p + 1)) P ∧
      ∫ ω, (meanIncrementSize W t h ω + IsVectorBrownian.incrementSize W t h ω) ^ (p + 1) ∂P
        ≤ C * √(h : ℝ) ^ (p + 1) := by
    intro p
    obtain ⟨C1, hC1, h1⟩ := integral_meanIncrementSize_pow_le hW p
    obtain ⟨C2, hC2, h2⟩ := hW.integral_sum_abs_increment_pow_le p
    refine ⟨2 ^ p * (C1 + C2), by positivity, fun t h hh => ?_⟩
    obtain ⟨hA, hAle⟩ := h1 t h hh
    have hV := hW.integrable_incrementSize_pow t h (p + 1)
    have hle : ∀ ω, (meanIncrementSize W t h ω + IsVectorBrownian.incrementSize W t h ω) ^ (p + 1)
        ≤ 2 ^ p * (meanIncrementSize W t h ω ^ (p + 1)
          + IsVectorBrownian.incrementSize W t h ω ^ (p + 1)) := fun ω =>
      add_pow_le (meanIncrementSize_nonneg t h ω)
        (IsVectorBrownian.incrementSize_nonneg t h ω) (p + 1)
    have hAm : AEStronglyMeasurable (fun ω => meanIncrementSize W t h ω) P := by
      obtain ⟨_, _, h0⟩ := integral_meanIncrementSize_pow_le hW 0
      have := (h0 t h hh).1.aestronglyMeasurable
      simpa using this
    have hVm : AEStronglyMeasurable (fun ω => IsVectorBrownian.incrementSize W t h ω) P := by
      have := (hW.integrable_incrementSize_pow t h 1).aestronglyMeasurable
      simpa using this
    have hsum : Integrable (fun ω => 2 ^ p * (meanIncrementSize W t h ω ^ (p + 1)
        + IsVectorBrownian.incrementSize W t h ω ^ (p + 1))) P := (hA.add hV).const_mul _
    have hint : Integrable (fun ω => (meanIncrementSize W t h ω
        + IsVectorBrownian.incrementSize W t h ω) ^ (p + 1)) P := by
      refine hsum.mono' ((hAm.add hVm).pow _) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (add_nonneg (meanIncrementSize_nonneg t h ω)
        (IsVectorBrownian.incrementSize_nonneg t h ω)) _)]
      exact hle ω
    refine ⟨hint, (MeasureTheory.integral_mono hint hsum hle).trans ?_⟩
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hA hV, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [add_mul]
    exact add_le_add hAle (h2 t h)
  obtain ⟨C1, hC1, m1⟩ := hmom 0
  obtain ⟨C2, hC2, m2⟩ := hmom 1
  obtain ⟨C3, hC3, m3⟩ := hmom 2
  set C := (1 + 2 * C1 + C2) + (1 + 2 * C1 + C2) + (1 + 3 * C1 + 3 * C2 + C3) with hC
  refine ⟨C, by positivity, fun t h hh hh1 => ?_⟩
  intro Z
  obtain ⟨i1, l1⟩ := m1 t h hh
  obtain ⟨i2, l2⟩ := m2 t h hh
  obtain ⟨i3, l3⟩ := m3 t h hh
  simp only [zero_add, pow_one] at i1 l1
  change Integrable Z P at i1
  change ∫ ω, Z ω ∂P ≤ _ at l1
  change Integrable (fun ω => Z ω ^ 2) P at i2
  change ∫ ω, Z ω ^ 2 ∂P ≤ _ at l2
  change Integrable (fun ω => Z ω ^ 3) P at i3
  change ∫ ω, Z ω ^ 3 ∂P ≤ _ at l3
  set q := √(h : ℝ) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q ≤ 1 := by
    rw [hq, Real.sqrt_le_one]
    exact_mod_cast hh1
  have hqh : q ^ 2 = h := Real.sq_sqrt h.coe_nonneg
  have hh1r : (h : ℝ) ≤ 1 := by exact_mod_cast hh1
  have hhq : (h : ℝ) ≤ q := by
    rw [← hqh]
    nlinarith
  have hl2 : ∫ ω, Z ω ^ 2 ∂P ≤ C2 * h := by rwa [hqh] at l2
  have hl3 : ∫ ω, Z ω ^ 3 ∂P ≤ C3 * h * q := by
    rw [pow_succ, hqh, ← mul_assoc] at l3
    exact l3
  have hh0 : (0 : ℝ) ≤ h := h.coe_nonneg
  have e1 : ∫ ω, (1 + Z ω) * (h + Z ω) ∂P
      = h + (1 + h) * ∫ ω, Z ω ∂P + ∫ ω, Z ω ^ 2 ∂P := by
    have : ∀ ω, (1 + Z ω) * (h + Z ω) = h + (1 + h) * Z ω + Z ω ^ 2 := fun ω => by ring
    simp only [this]
    rw [MeasureTheory.integral_add ((integrable_const _).fun_add (i1.const_mul _)) i2,
      MeasureTheory.integral_add (integrable_const _) (i1.const_mul _),
        MeasureTheory.integral_const, MeasureTheory.integral_const_mul,
      probReal_univ, one_smul]
  have e2 : ∫ ω, (h + Z ω) ^ 2 ∂P = h ^ 2 + 2 * h * ∫ ω, Z ω ∂P + ∫ ω, Z ω ^ 2 ∂P := by
    have : ∀ ω, (h + Z ω) ^ 2 = h ^ 2 + 2 * h * Z ω + Z ω ^ 2 := fun ω => by ring
    simp only [this]
    rw [MeasureTheory.integral_add ((integrable_const _).fun_add (i1.const_mul _)) i2,
      MeasureTheory.integral_add (integrable_const _) (i1.const_mul _),
        MeasureTheory.integral_const, MeasureTheory.integral_const_mul,
      probReal_univ, one_smul]
  have e3 : ∫ ω, (h + Z ω) ^ 3 ∂P = h ^ 3 + 3 * h ^ 2 * ∫ ω, Z ω ∂P
      + 3 * h * ∫ ω, Z ω ^ 2 ∂P + ∫ ω, Z ω ^ 3 ∂P := by
    have : ∀ ω, (h + Z ω) ^ 3 = h ^ 3 + 3 * h ^ 2 * Z ω + 3 * h * Z ω ^ 2 + Z ω ^ 3 :=
      fun ω => by ring
    simp only [this]
    rw [MeasureTheory.integral_add (((integrable_const _).fun_add (i1.const_mul _)).fun_add
        (i2.const_mul _)) i3,
      MeasureTheory.integral_add ((integrable_const _).fun_add (i1.const_mul _)) (i2.const_mul _),
      MeasureTheory.integral_add (integrable_const _) (i1.const_mul _),
        MeasureTheory.integral_const, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, probReal_univ, one_smul]
  have hz : ∫ ω, Z ω ∂P ≤ C1 * q := l1
  refine ⟨i1, i2, i3, ?_, ?_, ?_⟩
  · rw [e1]
    have h1 : (1 + (h : ℝ)) * ∫ ω, Z ω ∂P ≤ 2 * (C1 * q) := by
      refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hC1 hq0)
    have h2 : C2 * (h : ℝ) ≤ C2 * q := mul_le_mul_of_nonneg_left hhq hC2
    have h3 : (1 + 2 * C1 + C2) * q ≤ C * q := by
      refine mul_le_mul_of_nonneg_right ?_ hq0
      rw [hC]
      linarith
    linear_combination hhq + h1 + h2 + h3 + hl2
  · rw [e2]
    have h1 : 2 * (h : ℝ) * ∫ ω, Z ω ∂P ≤ 2 * h * C1 := by
      refine mul_le_mul_of_nonneg_left (hz.trans ?_) (by positivity)
      exact mul_le_of_le_one_right hC1 hq1
    have h2 : (h : ℝ) ^ 2 ≤ h := by nlinarith
    have h3 : (1 + 2 * C1 + C2) * h ≤ C * h := by
      refine mul_le_mul_of_nonneg_right ?_ hh0
      rw [hC]
      linarith
    linear_combination h1 + h2 + h3 + hl2
  · rw [e3]
    have h0 : (h : ℝ) ^ 2 ≤ h := by nlinarith
    have h1 : (h : ℝ) ^ 3 ≤ h * q := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (h0.trans hhq) hh0
    have h2 : 3 * (h : ℝ) ^ 2 * ∫ ω, Z ω ∂P ≤ 3 * C1 * (h * q) := by
      have := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 3 * h ^ 2)
      have h4 := mul_le_mul_of_nonneg_right h0 (by positivity : (0 : ℝ) ≤ 3 * C1 * q)
      linear_combination this + h4
    have h3 : 3 * (h : ℝ) * ∫ ω, Z ω ^ 2 ∂P ≤ 3 * C2 * (h * q) := by
      have := mul_le_mul_of_nonneg_left hl2 (by positivity : (0 : ℝ) ≤ 3 * h)
      have h4 := mul_le_mul_of_nonneg_left hhq (by positivity : (0 : ℝ) ≤ 3 * C2 * h)
      linear_combination this + h4
    have h4 : (1 + 3 * C1 + 3 * C2 + C3) * (h * q) ≤ C * (h * q) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hh0 hq0)
      rw [hC]
      linarith
    linear_combination h1 + h2 + h3 + h4 + hl3

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **One time step in the mean**: `E φ(Y_{t+h}) = E φ(Y_t) + h E (𝓛φ)(Y_t) + o(h)`, uniformly in
`t`. -/
theorem integral_comp_sdeSolution_step (hb : LipschitzWith K b) (hy : AEMeasurable y₀ P)
    (hind : IndepFun y₀ (fun ω t => W t ω) P) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∀ ε > 0, ∃ δ > 0, ∀ t h : ℝ≥0, 0 < h → (h : ℝ) ≤ δ →
      |(∫ ω, φ (sdeSolution b L W y₀ (t + h : ℝ≥0) ω) ∂P)
          - (∫ ω, φ (sdeSolution b L W y₀ t ω) ∂P)
          - h * ∫ ω, noiseGenerator b L φ (sdeSolution b L W y₀ t ω) ∂P| ≤ ε * h := by
  have := hW.isProbabilityMeasure
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨h₀, C, hh₀, hh₀1, hC0, hstep⟩ := exists_step_remainder_le hb hφ hφc (norm_nonneg L)
  obtain ⟨M, hM0, hM⟩ := integral_noiseSize_le hW
  intro ε hε
  set η := ε / (2 * (C * M + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hstep⟩ := hstep η hη0
  set ρ := ε * δ / (2 * (C * M * (1 + δ) + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨min h₀ (ρ ^ 2), lt_min hh₀ (by positivity), fun t h hh hhδ => ?_⟩
  have hhr : (0 : ℝ) < h := hh
  have hhh₀ : (h : ℝ) ≤ h₀ := hhδ.trans (min_le_left _ _)
  have hh1 : h ≤ 1 := by exact_mod_cast hhh₀.trans hh₀1
  set q := √(h : ℝ) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqρ : q ≤ ρ := by
    rw [hq, Real.sqrt_le_left hρ0.le]
    exact hhδ.trans (min_le_right _ _)
  obtain ⟨iZ, iZ2, iZ3, lZ1, lZ2, lZ3⟩ := hM t h hh hh1
  set Z := fun ω => meanIncrementSize W t h ω + IsVectorBrownian.incrementSize W t h ω with hZ
  set Y := fun ω => sdeSolution b L W y₀ t ω with hY
  set Y' := fun ω => sdeSolution b L W y₀ (t + h : ℝ≥0) ω with hY'
  set N := fun ω => L (W (t + h) ω - W t ω) with hN
  have hYm : AEMeasurable Y P := hW.aemeasurable_sdeSolution hb hy t.coe_nonneg
  have hY'm : AEMeasurable Y' P := hW.aemeasurable_sdeSolution hb hy (t + h).coe_nonneg
  set D := fderiv ℝ φ with hD
  set c : Fin k → E := fun j => L (Pi.single j 1) with hc
  -- the measurable bounded functions of the state
  have hDc : ContDiff ℝ 1 D := hφ.fderiv_right (by norm_num)
  have hHc : Continuous (fderiv ℝ D) := hDc.continuous_fderiv one_ne_zero
  have hbdd : ∀ {g : E → ℝ}, Continuous g → HasCompactSupport g → ∀ {X : Ω → E},
      AEMeasurable X P → Integrable (fun ω => g (X ω)) P := by
    intro g hg hgc X hX
    obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hg
    exact Integrable.of_bound (hg.measurable.comp_aemeasurable hX).aestronglyMeasurable B
      (ae_of_all _ fun ω => hB _)
  set G : Fin k → E → ℝ := fun i y => D y (c i) with hG
  set H : Fin k → Fin k → E → ℝ := fun i j y => fderiv ℝ D y (c i) (c j) with hH
  have hGc : ∀ i, Continuous (G i) := fun i => hDc.continuous.clm_apply continuous_const
  have hHcc : ∀ i j, Continuous (H i j) := fun i j =>
    (hHc.clm_apply continuous_const).clm_apply continuous_const
  have hGs : ∀ i, HasCompactSupport (G i) := fun i => by
    refine HasCompactSupport.intro hφc.isCompact fun x hx => ?_
    have h1 : D x = 0 := fderiv_of_notMem_tsupport ℝ hx
    simp [hG, h1]
  have hHs : ∀ i j, HasCompactSupport (H i j) := fun i j => by
    refine HasCompactSupport.intro hφc.isCompact fun x hx => ?_
    have h1 : fderiv ℝ D x = 0 :=
      fderiv_of_notMem_tsupport ℝ fun hmem => hx (tsupport_fderiv_subset ℝ hmem)
    simp [hH, h1]
  have hL : ∀ v : Fin k → ℝ, L v = ∑ i, v i • c i := by
    intro v
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
  set Δ : Fin k → Ω → ℝ := fun i ω => W (t + h) ω i - W t ω i with hΔ
  have hΔm : ∀ i, Measurable (Δ i) := fun i =>
    (hW.measurable_eval _ i).sub (hW.measurable_eval _ i)
  have hΔ2 : ∀ i, MemLp (Δ i) 2 P := fun i => by
    have := hW.memLp_increment t h i 2
    exact_mod_cast this
  have hindY : IndepFun Y (fun ω => W (t + h) ω - W t ω) P :=
    hW.indepFun_sdeSolution_increment hb hy hind t h
  have hNsum : ∀ ω, N ω = ∑ i, Δ i ω • c i := fun ω => by
    rw [hN]
    exact hL _
  -- the term of first order in the noise has mean zero
  have h1i : ∀ i, Integrable (fun ω => G i (Y ω) * Δ i ω) P := fun i => by
    obtain ⟨B, hB⟩ := (hGs i).exists_bound_of_continuous (hGc i)
    exact ((hΔ2 i).integrable one_le_two).bdd_mul
      ((hGc i).measurable.comp_aemeasurable hYm).aestronglyMeasurable (ae_of_all _ fun ω => hB _)
  have h1e : (fun ω => D (Y ω) (N ω)) = fun ω => ∑ i, G i (Y ω) * Δ i ω := by
    funext ω
    rw [hNsum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have h1 : Integrable (fun ω => D (Y ω) (N ω)) P ∧ ∫ ω, D (Y ω) (N ω) ∂P = 0 := by
    rw [h1e]
    refine ⟨integrable_finsetSum _ fun i _ => h1i i, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun i _ => h1i i]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := hindY.integral_fun_comp_mul_comp (f := G i) (g := fun v : Fin k → ℝ => v i) hYm
      (hW.measurable_increment t h).aemeasurable (hGc i).measurable.aestronglyMeasurable
      (measurable_pi_apply i).aestronglyMeasurable
    simp only [Pi.sub_apply] at hi
    rw [hi, hW.integral_increment, mul_zero]
  -- the term of second order in the noise has the mean of the Itô correction
  have h2i : ∀ i j, Integrable (fun ω => H i j (Y ω) * (Δ i ω * Δ j ω)) P := fun i j => by
    obtain ⟨B, hB⟩ := (hHs i j).exists_bound_of_continuous (hHcc i j)
    exact ((hΔ2 i).integrable_mul (hΔ2 j)).bdd_mul
      ((hHcc i j).measurable.comp_aemeasurable hYm).aestronglyMeasurable
      (ae_of_all _ fun ω => hB _)
  have h2e : (fun ω => fderiv ℝ D (Y ω) (N ω) (N ω))
      = fun ω => ∑ i, ∑ j, H i j (Y ω) * (Δ i ω * Δ j ω) := by
    funext ω
    rw [Finset.sum_comm, hNsum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_sum, sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [hH]
    ring
  have h2 : Integrable (fun ω => fderiv ℝ D (Y ω) (N ω) (N ω)) P
      ∧ ∫ ω, fderiv ℝ D (Y ω) (N ω) (N ω) ∂P = h * ∑ i, ∫ ω, H i i (Y ω) ∂P := by
    rw [h2e]
    refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2i i j, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2i i j,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ => h2i i j]
    have hij : ∀ j, ∫ ω, H i j (Y ω) * (Δ i ω * Δ j ω) ∂P
        = (∫ ω, H i j (Y ω) ∂P) * if i = j then (h : ℝ) else 0 := by
      intro j
      have hj := hindY.integral_fun_comp_mul_comp (f := H i j)
        (g := fun v : Fin k → ℝ => v i * v j) hYm (hW.measurable_increment t h).aemeasurable
        (hHcc i j).measurable.aestronglyMeasurable
        ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable
      simp only [Pi.sub_apply] at hj
      rw [hj, hW.integral_increment_mul]
    simp only [hij, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [mul_comm]
  -- the three integrals in the statement
  have hDb : Integrable (fun ω => D (Y ω) (b (Y ω))) P := by
    refine hbdd (g := fun y => D y (b y)) (hDc.continuous.clm_apply hb.continuous) ?_ hYm
    refine HasCompactSupport.intro hφc.isCompact fun x hx => ?_
    have h1 : D x = 0 := fderiv_of_notMem_tsupport ℝ hx
    simp [h1]
  have hHd : ∀ i, Integrable (fun ω => H i i (Y ω)) P := fun i => hbdd (hHcc i i) (hHs i i) hYm
  have hφ1 : Integrable (fun ω => φ (Y' ω)) P := hbdd hφ.continuous hφc hY'm
  have hφ0 : Integrable (fun ω => φ (Y ω)) P := hbdd hφ.continuous hφc hYm
  have hgen : ∫ ω, noiseGenerator b L φ (Y ω) ∂P
      = (∫ ω, D (Y ω) (b (Y ω)) ∂P) + 1 / 2 * ∑ i, ∫ ω, H i i (Y ω) ∂P := by
    have : (fun ω => noiseGenerator b L φ (Y ω))
        = fun ω => D (Y ω) (b (Y ω)) + 1 / 2 * ∑ i, H i i (Y ω) := rfl
    rw [this, MeasureTheory.integral_add hDb
      ((integrable_finsetSum _ fun i _ => hHd i).const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ => hHd i]
  set Q := fun ω => φ (Y' ω) - φ (Y ω) - h * D (Y ω) (b (Y ω)) - D (Y ω) (N ω)
    - 1 / 2 * fderiv ℝ D (Y ω) (N ω) (N ω) with hQ
  have hQi : Integrable Q P :=
    (((hφ1.sub hφ0).sub (hDb.const_mul _)).sub h1.1).sub (h2.1.const_mul _)
  have hQint : ∫ ω, Q ω ∂P = (∫ ω, φ (Y' ω) ∂P) - (∫ ω, φ (Y ω) ∂P)
      - h * ∫ ω, noiseGenerator b L φ (Y ω) ∂P := by
    have i1 : Integrable (fun ω => φ (Y' ω) - φ (Y ω)) P := hφ1.sub hφ0
    have i2 : Integrable (fun ω => φ (Y' ω) - φ (Y ω) - h * D (Y ω) (b (Y ω))) P :=
      i1.sub (hDb.const_mul _)
    have i3 : Integrable (fun ω => φ (Y' ω) - φ (Y ω) - h * D (Y ω) (b (Y ω))
        - D (Y ω) (N ω)) P := i2.sub h1.1
    rw [hQ, MeasureTheory.integral_sub i3 (h2.1.const_mul _), MeasureTheory.integral_sub i2 h1.1,
      MeasureTheory.integral_sub i1 (hDb.const_mul _), MeasureTheory.integral_sub hφ1 hφ0,
        MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, h1.2, h2.2, hgen]
    ring
  -- the pointwise estimate
  set B := fun ω => C * (h * ((1 + Z ω) * (h + Z ω)) + η * (h + Z ω) ^ 2
    + (h + Z ω) ^ 3 / δ) with hB
  have hQB : ∀ ω, |Q ω| ≤ B ω := by
    intro ω
    set R := ∫ s in (t : ℝ)..t + h, b (sdeSolution b L W y₀ s ω) with hR
    have hsol := hW.isDrivenSolution_sdeSolution (y₀ := y₀) (L := L) hb ω
    have hYc := hW.continuous_sdeSolution (y₀ := y₀) (L := L) hb ω
    have hbY : Continuous fun s => b (sdeSolution b L W y₀ s ω) := hb.continuous.comp hYc
    have hdiff : Y' ω = Y ω + R + N ω := by
      have e1 := hsol.eq ((t + h : ℝ≥0) : ℝ) (t + h).coe_nonneg
      have e0 := hsol.eq (t : ℝ) t.coe_nonneg
      have e2 := integral_add_adjacent_intervals (a := 0) (b := (t : ℝ)) (c := t + h)
        (μ := volume) (hbY.intervalIntegrable _ _) (hbY.intervalIntegrable _ _)
      have n1 : noisePath L W ω ((t + h : ℝ≥0) : ℝ) = L (W (t + h) ω) := by
        simp only [noisePath, Real.toNNReal_coe]
      have n0 : noisePath L W ω (t : ℝ) = L (W t ω) := by
        simp only [noisePath, Real.toNNReal_coe]
      simp only [hY', hY, hN, hR]
      rw [e1, e0, n1, n0, NNReal.coe_add, ← e2, map_sub]
      abel
    have hng : ∀ s ∈ Icc (t : ℝ) (t + h), ‖noisePath L W ω s - noisePath L W ω t‖
        ≤ ‖L‖ * ∑ i, |W s.toNNReal ω i - W t ω i| := by
      intro s _
      rw [noisePath, noisePath, Real.toNNReal_coe, ← map_sub]
      refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (pi_norm_le_iff_of_nonneg
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i => ?_
      exact Finset.single_le_sum (f := fun i => |W s.toNNReal ω i - W t ω i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hgc : Continuous fun s : ℝ => ∑ i, |W s.toNNReal ω i - W t ω i| :=
      continuous_finsetSum _ fun i _ => ((((continuous_apply i).comp
        ((hW.continuous ω).comp continuous_real_toNNReal))).sub continuous_const).abs
    have hR' := hsol.norm_drift_sub_le hb hYc (t := t) (h := h) t.coe_nonneg h.coe_nonneg
      (g := fun s => ‖L‖ * ∑ i, |W s.toNNReal ω i - W t ω i|) (continuous_const.mul hgc)
      (fun s => mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) hng
    have hA : ∫ s in (t : ℝ)..t + h, ‖L‖ * ∑ i, |W s.toNNReal ω i - W t ω i|
        = h * (‖L‖ * meanIncrementSize W t h ω) := by
      rw [intervalIntegral.integral_const_mul, meanIncrementSize, mul_left_comm (h : ℝ),
        mul_inv_cancel_left₀ hhr.ne']
    have hRb : ‖R - (h : ℝ) • b (Y ω)‖ ≤ K * Real.exp K * h
        * (h * ‖b (Y ω)‖ + ‖L‖ * meanIncrementSize W t h ω) := by
      refine hR'.trans ?_
      rw [hA]
      have he : Real.exp (K * (h : ℝ)) ≤ Real.exp K :=
        Real.exp_le_exp.2 (mul_le_of_le_one_right K.coe_nonneg (by exact_mod_cast hh1))
      have h0 : (0 : ℝ) ≤ h * (h * ‖b (Y ω)‖) + h * (‖L‖ * meanIncrementSize W t h ω) :=
        add_nonneg (mul_nonneg h.coe_nonneg (mul_nonneg h.coe_nonneg (norm_nonneg _)))
          (mul_nonneg h.coe_nonneg (mul_nonneg (norm_nonneg _) (meanIncrementSize_nonneg t h ω)))
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he h0)
        K.coe_nonneg).trans_eq ?_
      simp only [hY]
      ring
    have hNb : ‖N ω‖ ≤ ‖L‖ * IsVectorBrownian.incrementSize W t h ω := by
      refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (pi_norm_le_iff_of_nonneg
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i => ?_
      exact Finset.single_le_sum (f := fun i => |W (t + h) ω i - W t ω i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have := hstep (Y ω) R (N ω) h (meanIncrementSize W t h ω)
      (IsVectorBrownian.incrementSize W t h ω) h.coe_nonneg hhh₀ (meanIncrementSize_nonneg t h ω)
      (IsVectorBrownian.incrementSize_nonneg t h ω) hNb hRb
    rw [← hdiff] at this
    exact this
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => add_nonneg (meanIncrementSize_nonneg t h ω)
    (IsVectorBrownian.incrementSize_nonneg t h ω)
  have j1 : Integrable (fun ω => (1 + Z ω) * (h + Z ω)) P := by
    have : (fun ω => (1 + Z ω) * (h + Z ω))
        = fun ω => (h : ℝ) + (1 + h) * Z ω + Z ω ^ 2 := by
      funext ω
      ring
    rw [this]
    exact ((integrable_const _).add (iZ.const_mul _)).add iZ2
  have j2 : Integrable (fun ω => (h + Z ω) ^ 2) P := by
    have : (fun ω => (h + Z ω) ^ 2) = fun ω => (h : ℝ) ^ 2 + 2 * h * Z ω + Z ω ^ 2 := by
      funext ω
      ring
    rw [this]
    exact ((integrable_const _).add (iZ.const_mul _)).add iZ2
  have j3 : Integrable (fun ω => (h + Z ω) ^ 3) P := by
    have : (fun ω => (h + Z ω) ^ 3)
        = fun ω => (h : ℝ) ^ 3 + 3 * h ^ 2 * Z ω + 3 * h * Z ω ^ 2 + Z ω ^ 3 := by
      funext ω
      ring
    rw [this]
    exact (((integrable_const _).add (iZ.const_mul _)).add (iZ2.const_mul _)).add iZ3
  have k1 := j1.const_mul (h : ℝ)
  have k2 := j2.const_mul η
  have k3 := j3.div_const δ
  have hBi : Integrable B P := ((k1.add k2).add k3).const_mul C
  have hBint : ∫ ω, B ω ∂P ≤ C * (h * (M * q) + η * (M * h) + M * h * q / δ) := by
    have k12 : Integrable (fun ω => h * ((1 + Z ω) * (h + Z ω)) + η * (h + Z ω) ^ 2) P :=
      k1.add k2
    rw [hB, MeasureTheory.integral_const_mul, MeasureTheory.integral_add k12 k3,
      MeasureTheory.integral_add k1 k2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_div]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left lZ1 h.coe_nonneg) (mul_le_mul_of_nonneg_left lZ2 hη0.le))
      (div_le_div_of_nonneg_right lZ3 hδ.le)) hC0
  change |(∫ ω, φ (Y' ω) ∂P) - (∫ ω, φ (Y ω) ∂P)
    - h * ∫ ω, noiseGenerator b L φ (Y ω) ∂P| ≤ ε * h
  rw [← hQint]
  refine (abs_integral_le_integral_abs.trans (MeasureTheory.integral_mono hQi.abs hBi hQB)).trans
    (hBint.trans ?_)
  have f1 : C * M * η ≤ ε / 2 := by
    rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have f2 : C * M * (1 + δ) * q ≤ δ * (ε / 2) := by
    refine (mul_le_mul_of_nonneg_left hqρ (by positivity)).trans ?_
    rw [hρ, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hε hδ]
  have f3 : C * M * q + C * M * q / δ ≤ ε / 2 := by
    have : C * M * q + C * M * q / δ = C * M * (1 + δ) * q / δ := by
      field_simp
      ring
    rw [this, div_le_iff₀ hδ, mul_comm (ε / 2)]
    exact f2
  have f4 := mul_le_mul_of_nonneg_right (add_le_add f3 f1) h.coe_nonneg
  refine le_of_eq_of_le ?_ (f4.trans_eq (by rw [add_halves]))
  ring

/-- **Itô's formula in the mean**: `d/dt E φ(Y_t) = E (𝓛φ)(Y_t)`, from the right at every time
`t ≥ 0`. -/
theorem IsVectorBrownian.hasDerivWithinAt_integral_comp_sdeSolution (hb : LipschitzWith K b)
    (hy : AEMeasurable y₀ P) (hind : IndepFun y₀ (fun ω t => W t ω) P) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ∫ ω, φ (sdeSolution b L W y₀ s ω) ∂P)
      (∫ ω, noiseGenerator b L φ (sdeSolution b L W y₀ t ω) ∂P) (Ici t) t := by
  lift t to ℝ≥0 using ht
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := integral_comp_sdeSolution_step hW (L := L) hb hy hind hφ hφc ε hε
  have hnear : ∀ᶠ s in 𝓝[Ici (t : ℝ)] (t : ℝ), s ≤ t + δ :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by linarith))
  filter_upwards [hnear, self_mem_nhdsWithin] with s hsδ hs
  rcases eq_or_lt_of_le (show (t : ℝ) ≤ s from hs) with rfl | hlt
  · simp
  set r : ℝ≥0 := (s - t).toNNReal with hr
  have hrs : (r : ℝ) = s - t := Real.coe_toNNReal _ (by linarith)
  have hr0 : 0 < r := Real.toNNReal_pos.2 (by linarith)
  have hsum : ((t + r : ℝ≥0) : ℝ) = s := by
    rw [NNReal.coe_add, hrs]
    ring
  have := h t r hr0 (by rw [hrs]; linarith)
  rw [hsum, hrs] at this
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_pos (sub_pos.2 hlt)]

/-- The mean of a bounded continuous function of the solution is continuous in time. -/
theorem IsVectorBrownian.continuousOn_integral_comp_sdeSolution (hb : LipschitzWith K b)
    (hy : AEMeasurable y₀ P) {g : E → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ContinuousOn (fun s => ∫ ω, g (sdeSolution b L W y₀ s ω) ∂P) (Ici 0) := by
  have := hW.isProbabilityMeasure
  obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hg
  refine continuousOn_of_dominated (bound := fun _ => B) (fun s hs => ?_)
    (fun s _ => ae_of_all _ fun ω => hB _) (integrable_const _) (ae_of_all _ fun ω => ?_)
  · exact (hg.measurable.comp_aemeasurable
      (hW.aemeasurable_sdeSolution hb hy hs)).aestronglyMeasurable
  · exact (hg.comp (hW.continuous_sdeSolution hb ω)).continuousOn

/-- **Itô's formula in the mean**, integrated:
`E φ(Y_t) = E φ(Y_0) + ∫₀ᵗ E (𝓛φ)(Y_s) ds`. -/
theorem IsVectorBrownian.integral_comp_sdeSolution (hb : LipschitzWith K b)
    (hy : AEMeasurable y₀ P) (hind : IndepFun y₀ (fun ω t => W t ω) P) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, φ (sdeSolution b L W y₀ t ω) ∂P = (∫ ω, φ (y₀ ω) ∂P)
      + ∫ s in 0..t, ∫ ω, noiseGenerator b L φ (sdeSolution b L W y₀ s ω) ∂P := by
  have hc := hW.continuousOn_integral_comp_sdeSolution (L := L) hb hy hφ.continuous hφc
  have hc' := hW.continuousOn_integral_comp_sdeSolution (L := L) hb hy
    (continuous_noiseGenerator (L := L) hb.continuous hφ)
    (hasCompactSupport_noiseGenerator hφc)
  have h := integral_eq_sub_of_hasDeriv_right_of_le ht (hc.mono Icc_subset_Ici_self)
    (fun s hs => (hW.hasDerivWithinAt_integral_comp_sdeSolution hb hy hind hφ hφc
      hs.1.le).mono Ioi_subset_Ici_self)
    ((hc'.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)
  have h0 : ∫ ω, φ (sdeSolution b L W y₀ 0 ω) ∂P = ∫ ω, φ (y₀ ω) ∂P := by
    simp only [hW.sdeSolution_zero hb]
  rw [h, h0]
  ring

/-- **Itô's formula in the mean**: the derivative at a time `t > 0`. -/
theorem IsVectorBrownian.hasDerivAt_integral_comp_sdeSolution (hb : LipschitzWith K b)
    (hy : AEMeasurable y₀ P) (hind : IndepFun y₀ (fun ω t => W t ω) P) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ ω, φ (sdeSolution b L W y₀ s ω) ∂P)
      (∫ ω, noiseGenerator b L φ (sdeSolution b L W y₀ t ω) ∂P) t := by
  set g := fun s => ∫ ω, noiseGenerator b L φ (sdeSolution b L W y₀ s ω) ∂P with hg
  have hc : ContinuousOn g (Ioi 0) :=
    (hW.continuousOn_integral_comp_sdeSolution (L := L) hb hy
      (continuous_noiseGenerator (L := L) hb.continuous hφ)
      (hasCompactSupport_noiseGenerator hφc)).mono Ioi_subset_Ici_self
  have hint : IntervalIntegrable g volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.le]
    exact (hW.continuousOn_integral_comp_sdeSolution (L := L) hb hy
      (continuous_noiseGenerator (L := L) hb.continuous hφ)
      (hasCompactSupport_noiseGenerator hφc)).mono Icc_subset_Ici_self
  have h := (intervalIntegral.integral_hasDerivAt_right hint
    (hc.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hc.continuousAt (Ioi_mem_nhds ht))).const_add (∫ ω, φ (y₀ ω) ∂P)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact hW.integral_comp_sdeSolution hb hy hind hφ hφc (le_of_lt hs)

end PhysicsMath.Mathematics

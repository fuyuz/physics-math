module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.Mathematics.DrivenEquation

/-!
# One time step of an equation with additive noise

For `Y(t) = y + ∫₀ᵗ b(Y) + n(t)`, with a Lipschitz field `b`, the estimates of one short time step
that lead to Itô's formula in the mean (`ItoMean.lean`): Taylor's formula with a uniform
remainder, the drift over the step, and the remainder of `φ(Y_{t+h}) - φ(Y_t)` path by path.
Pure analysis; no physical assumption is used.

## Main results
- `abs_taylor_two_le`: Taylor's formula with a uniform remainder
- `IsDrivenSolution.norm_drift_sub_le`: the drift over `[t, t + h]`
- `exists_step_remainder_le`: the pointwise estimate of one time step

## References
- E. Nelson, *Dynamical Theories of Brownian Motion*, Princeton University Press (1967)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Metric intervalIntegral
open scoped Topology NNReal

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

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

/-- Taylor's formula with a second derivative that is bounded and uniformly continuous: a step of
length at most `s`, with the modulus `δ` of `ε`, leaves a remainder of order `ε s² + s³/δ`. -/
private theorem abs_taylor_two_le_of_uniform {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) {M ε δ : ℝ}
    (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ M) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (huc : ∀ x z : E, dist x z < δ → ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) z‖ ≤ ε)
    (y u : E) {s : ℝ} (hs : ‖u‖ ≤ s) :
    |φ (y + u) - φ y - fderiv ℝ φ y u - 1 / 2 * fderiv ℝ (fderiv ℝ φ) y u u|
      ≤ (ε + 2 * M * s / δ) * s ^ 2 := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ φ) y)) (hM y)
  have hs0 : 0 ≤ s := (norm_nonneg u).trans hs
  have h : |φ (y + u) - φ y - fderiv ℝ φ y u - 1 / 2 * fderiv ℝ (fderiv ℝ φ) y u u|
      ≤ (ε + 2 * M * ‖u‖ / δ) * ‖u‖ ^ 2 := by
    refine abs_taylor_two_le hφ y u (by positivity) fun τ hτ => ?_
    rcases lt_or_ge ‖u‖ δ with hlt | hge
    · have h1 : dist (y + τ • u) y < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans_lt hlt
      exact (huc _ _ h1).trans (le_add_of_nonneg_right (by positivity))
    · have h1 : 2 * M ≤ 2 * M * ‖u‖ / δ := by
        rw [le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left hge (by positivity)
      have h2 := (norm_sub_le (fderiv ℝ (fderiv ℝ φ) (y + τ • u))
        (fderiv ℝ (fderiv ℝ φ) y)).trans (add_le_add (hM (y + τ • u)) (hM y))
      linarith
  exact h.trans (by gcongr)

/-- The second order terms of a step `R + N` that contain the drift `R`. -/
private theorem abs_cross_le (B : E →L[ℝ] E →L[ℝ] ℝ) {M : ℝ} (hM : ‖B‖ ≤ M) {R N : E}
    {ρ ν s : ℝ} (hR : ‖R‖ ≤ ρ) (hN : ‖N‖ ≤ ν) (hu : ‖R + N‖ ≤ s) :
    |B (R + N) (R + N) - B N N| ≤ M * ρ * s + M * ν * ρ := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg B) hM
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hR
  have hν : 0 ≤ ν := (norm_nonneg _).trans hN
  have hbil : ∀ (v w : E) (a c : ℝ), ‖v‖ ≤ a → ‖w‖ ≤ c → |B v w| ≤ M * a * c :=
    fun v w a c hv hw => by
      rw [← Real.norm_eq_abs]
      refine (B.le_opNorm₂ v w).trans (mul_le_mul (mul_le_mul hM hv (norm_nonneg _) hM0) hw
        (norm_nonneg _) (mul_nonneg hM0 ((norm_nonneg _).trans hv)))
  have h : B (R + N) (R + N) - B N N = B R (R + N) + B N R := by
    simp only [map_add, add_apply]
    ring
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add (hbil _ _ _ _ hR hu) (hbil _ _ _ _ hN hR))

/-- The sizes in one time step, as inequalities between numbers: `B = |b(y)|`, `Y = |y|`, `ρ` the
drift and `ν` the noise increment. -/
private theorem step_size_le {β r ℓ c c₂ c₃ h h₀ A V B Y ρ ν : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (hℓ : 0 ≤ ℓ) (hc : 0 ≤ c) (hc₂ : c₂ = 2 * β * (1 + r + c * ℓ + ℓ))
    (hc₃ : c₃ = (1 + c) * c₂ + c * ℓ) (hβh : β * ((1 + c) * h₀) ≤ 1 / 2) (hh : 0 ≤ h)
    (hhh : h ≤ h₀) (hh1 : h ≤ 1) (hA : 0 ≤ A) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (hgrowth : B ≤ β * (1 + Y)) (hY : Y ≤ r + (ρ + ν)) (hν : ν ≤ ℓ * V)
    (hρ : ρ ≤ h * B + c * h * (h * B + ℓ * A)) :
    B ≤ c₂ * (1 + (A + V)) ∧ ρ ≤ c₃ * h * (1 + (A + V)) ∧ ν ≤ ℓ * (h + (A + V)) ∧
      ρ + ν ≤ (c₃ + ℓ) * (h + (A + V)) := by
  have hc₂0 : 0 ≤ c₂ := by rw [hc₂]; positivity
  have hc₃0 : 0 ≤ c₃ := by rw [hc₃]; positivity
  set Z := A + V with hZ
  have hZ0 : 0 ≤ Z := add_nonneg hA hV
  have hρb : ρ ≤ h * (1 + c) * B + c * ℓ * h * A := by
    have h2 : c * h * (h * B) ≤ c * h * B :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hB hh1) (mul_nonneg hc hh)
    linear_combination hρ + h2
  have hby : B ≤ c₂ * (1 + Z) := by
    have h1 : β * (h * (1 + c)) ≤ 1 / 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hβ) hβh
      rw [mul_comm h]
      exact mul_le_mul_of_nonneg_left hhh (by positivity)
    have h3 : c * ℓ * h * A ≤ c * ℓ * A :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hh1) hA
    have h4 : B ≤ β * (1 + r + h * (1 + c) * B + c * ℓ * A + ℓ * V) :=
      hgrowth.trans (mul_le_mul_of_nonneg_left (by linarith) hβ)
    have h5 : β * (h * (1 + c)) * B ≤ 1 / 2 * B := mul_le_mul_of_nonneg_right h1 hB
    have h6 : 1 + r + c * ℓ * A + ℓ * V ≤ (1 + r + c * ℓ + ℓ) * (1 + Z) := by
      have e1 : c * ℓ * A ≤ c * ℓ * Z :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hV) (by positivity)
      have e2 : ℓ * V ≤ ℓ * Z := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) hℓ
      nlinarith [mul_nonneg hr hZ0, mul_nonneg hc hℓ]
    have h7 := mul_le_mul_of_nonneg_left h6 hβ
    rw [hc₂]
    linear_combination 2 * h4 + 2 * h5 + 2 * h7
  have hRZ : ρ ≤ c₃ * h * (1 + Z) := by
    have h1 : h * (1 + c) * B ≤ h * (1 + c) * (c₂ * (1 + Z)) :=
      mul_le_mul_of_nonneg_left hby (by positivity)
    have h2 : c * ℓ * h * A ≤ c * ℓ * h * (1 + Z) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hc₃]
    linear_combination hρb + h1 + h2
  have hNZ : ν ≤ ℓ * (h + Z) := hν.trans (mul_le_mul_of_nonneg_left (by linarith) hℓ)
  refine ⟨hby, hRZ, hNZ, ?_⟩
  have h1 : c₃ * h * (1 + Z) ≤ c₃ * (h + Z) := by
    have := mul_le_of_le_one_left hZ0 hh1
    nlinarith [mul_le_mul_of_nonneg_left this hc₃0]
  linear_combination hRZ + h1 + hNZ

/-- The three parts of the remainder of one time step, added up. -/
private theorem step_parts_le {M₁ M₂ c c₂ c₃ c₄ ℓ h Z A B ε δ T F X ρ : ℝ} (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hc : 0 ≤ c) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hℓ : 0 ≤ ℓ)
    (hh : 0 ≤ h) (hZ : 0 ≤ Z) (hAZ : A ≤ Z) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hB : B ≤ c₂ * (1 + Z)) (hρ : ρ ≤ c₃ * h * (1 + Z))
    (hT : T ≤ (ε + 2 * M₂ * (c₄ * (h + Z)) / δ) * (c₄ * (h + Z)) ^ 2)
    (hF : F ≤ M₁ * (c * h * (h * B + ℓ * A)))
    (hX : X ≤ M₂ * ρ * (c₄ * (h + Z)) + M₂ * (ℓ * (h + Z)) * ρ) :
    T + F + 1 / 2 * X
      ≤ (M₁ * c * (c₂ + ℓ) + M₂ * c₃ * (c₄ + ℓ) + c₄ ^ 2 + 2 * M₂ * c₄ ^ 3)
        * (h * ((1 + Z) * (h + Z)) + ε * (h + Z) ^ 2 + (h + Z) ^ 3 / δ) := by
  have hT' : T ≤ c₄ ^ 2 * (ε * (h + Z) ^ 2) + 2 * M₂ * c₄ ^ 3 * ((h + Z) ^ 3 / δ) :=
    hT.trans_eq (by ring)
  have hF' : F ≤ M₁ * c * (c₂ + ℓ) * (h * ((1 + Z) * (h + Z))) := by
    have h2 : h * B + ℓ * A ≤ (c₂ + ℓ) * ((1 + Z) * (h + Z)) := by
      have e1 : h * B ≤ c₂ * ((1 + Z) * (h + Z)) := by
        have := mul_le_mul_of_nonneg_left hB hh
        have e : h * (c₂ * (1 + Z)) ≤ c₂ * ((1 + Z) * (h + Z)) := by
          have : 0 ≤ c₂ * (1 + Z) * Z := by positivity
          linear_combination this
        linarith
      have e2 : ℓ * A ≤ ℓ * ((1 + Z) * (h + Z)) := by
        refine mul_le_mul_of_nonneg_left ?_ hℓ
        have : 0 ≤ h + h * Z + Z * Z := by positivity
        nlinarith
      linear_combination e1 + e2
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (mul_nonneg hc hh)) hM₁
    exact hF.trans (h3.trans_eq (by ring))
  have hX' : 1 / 2 * X ≤ M₂ * c₃ * (c₄ + ℓ) * (h * ((1 + Z) * (h + Z))) := by
    have h1 : M₂ * ρ * (c₄ * (h + Z)) + M₂ * (ℓ * (h + Z)) * ρ
        ≤ M₂ * (c₃ * h * (1 + Z)) * (c₄ * (h + Z))
          + M₂ * (ℓ * (h + Z)) * (c₃ * h * (1 + Z)) := by gcongr
    have h2 : M₂ * (c₃ * h * (1 + Z)) * (c₄ * (h + Z))
          + M₂ * (ℓ * (h + Z)) * (c₃ * h * (1 + Z))
        = M₂ * c₃ * (c₄ + ℓ) * (h * ((1 + Z) * (h + Z))) := by ring
    have h3 : 0 ≤ M₂ * c₃ * (c₄ + ℓ) * (h * ((1 + Z) * (h + Z))) := by positivity
    linarith
  have f1 : 0 ≤ (c₄ ^ 2 + 2 * M₂ * c₄ ^ 3) * (h * ((1 + Z) * (h + Z))) := by positivity
  have f2 : 0 ≤ (M₁ * c * (c₂ + ℓ) + M₂ * c₃ * (c₄ + ℓ) + 2 * M₂ * c₄ ^ 3)
      * (ε * (h + Z) ^ 2) := by positivity
  have f3 : 0 ≤ (M₁ * c * (c₂ + ℓ) + M₂ * c₃ * (c₄ + ℓ) + c₄ ^ 2) * ((h + Z) ^ 3 / δ) := by
    positivity
  linear_combination hT' + hF' + hX' + f1 + f2 + f3

/-- The derivatives of a `C²` function with compact support are bounded, the second one is
uniformly continuous, and outside a ball the function and both derivatives vanish. -/
private theorem exists_deriv_bounds {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∃ M₁ M₂ r : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ r ∧ (∀ x, ‖fderiv ℝ φ x‖ ≤ M₁) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ M₂) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x z : E, dist x z < δ →
        ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) z‖ ≤ ε) ∧
      ∀ z, r < ‖z‖ → φ z = 0 ∧ fderiv ℝ φ z = 0 ∧ fderiv ℝ (fderiv ℝ φ) z = 0 := by
  have hDc : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hD0 : ∀ x ∉ tsupport φ, fderiv ℝ φ x = 0 := fun x hx => fderiv_of_notMem_tsupport ℝ hx
  have hH0 : ∀ x ∉ tsupport φ, fderiv ℝ (fderiv ℝ φ) x = 0 := fun x hx =>
    fderiv_of_notMem_tsupport ℝ fun hmem => hx (tsupport_fderiv_subset ℝ hmem)
  obtain ⟨⟨M1, hM1⟩, -⟩ := exists_bound_and_uniformContinuous_of_eq_zero
    (F := E →L[ℝ] ℝ) hDc.continuous hφc.isCompact hD0
  obtain ⟨⟨M2, hM2⟩, hHu⟩ := exists_bound_and_uniformContinuous_of_eq_zero
    (F := E →L[ℝ] E →L[ℝ] ℝ) (hDc.continuous_fderiv one_ne_zero) hφc.isCompact hH0
  obtain ⟨r, hr⟩ := hφc.isCompact.isBounded.exists_norm_le
  refine ⟨M1, M2, max r 0, le_trans (norm_nonneg (fderiv ℝ φ 0)) (hM1 0),
    le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)) (hM2 0), le_max_right _ _, hM1, hM2,
    fun ε hε => ?_, fun z hz => ?_⟩
  · obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1 hHu ε hε
    refine ⟨δ, hδ, fun x z hxz => ?_⟩
    have h2 := (huc hxz).le
    rwa [dist_eq_norm] at h2
  have h : z ∉ tsupport φ := fun hmem => (hr z hmem).not_gt ((le_max_left _ _).trans_lt hz)
  exact ⟨image_eq_zero_of_notMem_tsupport h, hD0 z h, hH0 z h⟩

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
  obtain ⟨M1, M2, r, hM10, hM20, hr0, hM1, hM2, hHu, hout⟩ := exists_deriv_bounds hφ hφc
  -- the drift grows at most linearly
  set β := ‖b 0‖ + K with hβ
  have hβ0 : 0 ≤ β := add_nonneg (norm_nonneg _) K.2
  have hbg : ∀ z, ‖b z‖ ≤ β * (1 + ‖z‖) := by
    intro z
    have h1 := hb.norm_sub_le z 0
    have h2 := norm_le_norm_add_norm_sub' (b z) (b 0)
    rw [sub_zero] at h1
    rw [hβ]
    nlinarith [mul_nonneg (norm_nonneg (b 0)) (norm_nonneg z), K.coe_nonneg]
  -- the constants
  set c1 := (K : ℝ) * Real.exp K with hc1
  have hc10 : 0 ≤ c1 := mul_nonneg K.2 (Real.exp_pos _).le
  set c2 := 2 * β * (1 + r + c1 * ℓ + ℓ) with hc2
  have hc20 : 0 ≤ c2 := by positivity
  set c3 := (1 + c1) * c2 + c1 * ℓ with hc3
  have hc30 : 0 ≤ c3 := by positivity
  set h₀ := 1 / (2 * β * (1 + c1) + 1) with hh₀
  have hh₀0 : 0 < h₀ := by positivity
  have hh₀1 : h₀ ≤ 1 := by
    rw [hh₀, div_le_one (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  have hh₀b : β * ((1 + c1) * h₀) ≤ 1 / 2 := by
    rw [hh₀, mul_one_div, mul_div_assoc', div_le_iff₀ (by positivity)]
    linear_combination (1 / 2 : ℝ) * (zero_le_one' ℝ)
  set C := M1 * c1 * (c2 + ℓ) + M2 * c3 * (c3 + ℓ + ℓ) + (c3 + ℓ) ^ 2
    + 2 * M2 * (c3 + ℓ) ^ 3 with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨h₀, C, hh₀0, hh₀1, hC0, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, huc⟩ := hHu ε hε
  refine ⟨δ, hδ, fun y R N h A V hh0 hh hA hV hN hR => ?_⟩
  have hZ0 : 0 ≤ A + V := add_nonneg hA hV
  have hh1 : h ≤ 1 := hh.trans hh₀1
  rw [add_assoc y]
  by_cases hcase : ∃ θ ∈ Icc (0 : ℝ) 1, ‖y + θ • (R + N)‖ ≤ r
  swap
  · -- The whole segment is outside the support.
    have hfar : ∀ θ ∈ Icc (0 : ℝ) 1, r < ‖y + θ • (R + N)‖ := fun θ hθ =>
      lt_of_not_ge fun h => hcase ⟨θ, hθ, h⟩
    obtain ⟨hφ0, hD0, hH0⟩ := hout y (by simpa using hfar 0 ⟨le_rfl, zero_le_one⟩)
    have hφ1 := (hout _ (by simpa using hfar 1 ⟨zero_le_one, le_rfl⟩ : r < ‖y + (R + N)‖)).1
    have hRHS : 0 ≤ C * (h * ((1 + (A + V)) * (h + (A + V))) + ε * (h + (A + V)) ^ 2
        + (h + (A + V)) ^ 3 / δ) := mul_nonneg hC0 (by positivity)
    rw [hφ0, hφ1, hD0, hH0]
    simpa using hRHS
  obtain ⟨θ, hθ, hθr⟩ := hcase
  have hρ : ‖R‖ ≤ h * ‖b y‖ + c1 * h * (h * ‖b y‖ + ℓ * A) := by
    have h1 := norm_le_norm_add_norm_sub' R (h • b y)
    rw [norm_smul, Real.norm_of_nonneg hh0] at h1
    exact h1.trans (add_le_add le_rfl hR)
  have hyu : ‖y‖ ≤ r + (‖R‖ + ‖N‖) := by
    have h1 := norm_sub_le (y + θ • (R + N)) (θ • (R + N))
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hθ.1] at h1
    have h2 := mul_le_of_le_one_left (norm_nonneg (R + N)) hθ.2
    have h3 := norm_add_le R N
    linarith
  obtain ⟨hB, hRZ, hNZ, huZ⟩ := step_size_le hβ0 hr0 hℓ hc10 hc2 hc3 hh₀b hh0 hh hh1 hA hV
    (norm_nonneg (b y)) (hbg y) hyu hN hρ
  have hu : ‖R + N‖ ≤ (c3 + ℓ) * (h + (A + V)) := (norm_add_le R N).trans huZ
  -- The three parts of the remainder.
  have hsplit : φ (y + (R + N)) - φ y - h * fderiv ℝ φ y (b y) - fderiv ℝ φ y N
        - 1 / 2 * fderiv ℝ (fderiv ℝ φ) y N N
      = (φ (y + (R + N)) - φ y - fderiv ℝ φ y (R + N)
          - 1 / 2 * fderiv ℝ (fderiv ℝ φ) y (R + N) (R + N))
        + fderiv ℝ φ y (R - h • b y)
        + 1 / 2 * (fderiv ℝ (fderiv ℝ φ) y (R + N) (R + N)
          - fderiv ℝ (fderiv ℝ φ) y N N) := by
    rw [map_sub (fderiv ℝ φ y), map_smul (fderiv ℝ φ y), smul_eq_mul,
      map_add (fderiv ℝ φ y)]
    ring
  have hT := abs_taylor_two_le_of_uniform hφ hM2 hε.le hδ huc y (R + N) hu
  have hF : |fderiv ℝ φ y (R - h • b y)| ≤ M1 * (c1 * h * (h * ‖b y‖ + ℓ * A)) := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ φ y).le_of_opNorm_le (hM1 y) _).trans
      (mul_le_mul_of_nonneg_left hR hM10)
  have hX := abs_cross_le _ (hM2 y) hRZ hNZ hu
  rw [hsplit, hC]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul (1 / 2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have key := step_parts_le (c₄ := c3 + ℓ) hM10 hM20 hc10 hc20 hc30 (add_nonneg hc30 hℓ) hℓ hh0 hZ0
    (le_add_of_nonneg_right hV) hε.le hδ hB le_rfl hT hF hX
  exact key

end PhysicsMath.Mathematics

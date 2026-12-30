module

public import PhysicsMath.Astrophysics.RadiativeTransfer.Thermalization
public import PhysicsMath.Mathematics.HalfLineLimits

/-!
# Milne's problem and its flux

A grey atmosphere (the absorption does not depend on the frequency) in radiative equilibrium: every
layer emits as much as it absorbs, so the source function is the mean intensity, `S = J = ΛS`. The
flux `H > 0` comes from the deep interior. With `J = 3H (τ + q(τ))` the equation `J = ΛJ` is
**`q = Λq + E₃/2`**.

`IsHopfFunction c q` is a bounded continuous solution of `q = Λq + c E₃/2`; `c = 1` is Milne's
problem and `q` Hopf's function, and `c = 0` is the equation of the difference of two solutions. The
intensity is `I(τ, ±μ)/(3H) = τ ± μ + i(τ, ±μ)`, with `i(τ, μ) = outward q` and
`i(τ, -μ) = inward q + c μ e^{-τ/μ}`.

A solution exists (`MilneExistence.lean`). For every solution the
average of `i` over all directions is `q`, the flux `h = ½∫μ i` vanishes at every depth, and
`k = ½∫μ² i` does not depend on the depth. So the flux of `J = 3H (τ + q)` is exactly `H`.

## Physical assumptions
- The equation of transfer in a plane atmosphere with no light from outside, a grey opacity and
  radiative equilibrium `S = J` are inputs that describe the system.

## Main definitions
- `IsHopfFunction c q`, `outLight`, `inLight`
- `lightFlux` (`h`), `lightPressure` (`k`)

## Main results
- `IsHopfFunction.lambdaOp_source`: `J = 3H (τ + q)` solves `J = ΛJ`
- `IsHopfFunction.integral_outLight_add_inLight`: the average of `i` is `q`
- `IsHopfFunction.lightFlux_eq_zero`, `IsHopfFunction.lightPressure_eq`
- `IsHopfFunction.flux`: the flux of `J = 3H (τ + q)` is `H` at every depth

## References
- K. Schwarzschild, *Über das Gleichgewicht der Sonnenatmosphäre*, Nachr. Ges. Wiss. Göttingen,
  Math.-Phys. Kl., 41 (1906)
- E. A. Milne, *Radiative Equilibrium in the Outer Layers of a Star*, Mon. Not. R. Astron. Soc.
  81, 361 (1921)
- E. Hopf, *Remarks on the Schwarzschild-Milne Model of the Outer Layers of a Star*, Mon. Not. R.
  Astron. Soc. 90, 287 (1930)
-/

@[expose] public section

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology Interval

namespace PhysicsMath.Astrophysics.RadiativeTransfer

/-- A bounded continuous solution of `q = Λq + c E₃/2`. For `c = 1` it is **Hopf's function**, the
solution of Milne's problem. -/
structure IsHopfFunction (c : ℝ) (q : ℝ → ℝ) : Prop where
  continuous : Continuous q
  bounded : ∃ M : ℝ, ∀ τ, 0 ≤ τ → |q τ| ≤ M
  eq : ∀ τ, 0 ≤ τ → q τ = lambdaOp q τ + c * integralExpE 3 τ / 2

/-- `i(τ, μ)`: the difference between `I(τ, μ)/(3H)` and `τ + μ`, for `0 < μ ≤ 1`. -/
noncomputable def outLight (q : ℝ → ℝ) (τ μ : ℝ) : ℝ := outward q τ μ

/-- `i(τ, -μ)`: the difference between `I(τ, -μ)/(3H)` and `τ - μ`, for `0 < μ ≤ 1`. -/
noncomputable def inLight (c : ℝ) (q : ℝ → ℝ) (τ μ : ℝ) : ℝ :=
  inward q τ μ + c * μ * exp (-(τ / μ))

/-- The flux `h = ½∫_{-1}^1 μ i dμ`. -/
noncomputable def lightFlux (c : ℝ) (q : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (∫ μ in (0 : ℝ)..1, μ * (outLight q τ μ - inLight c q τ μ)) / 2

/-- The radiation pressure `k = ½∫_{-1}^1 μ² i dμ`. -/
noncomputable def lightPressure (c : ℝ) (q : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (∫ μ in (0 : ℝ)..1, μ ^ 2 * (outLight q τ μ + inLight c q τ μ)) / 2

variable {c M τ μ : ℝ} {q : ℝ → ℝ}

theorem IsHopfFunction.sourceGrowth (h : IsHopfFunction c q) : ∃ M, SourceGrowth q M 0 := by
  obtain ⟨M, hM⟩ := h.bounded
  exact ⟨M, h.continuous, fun t ht => by simpa using hM t ht⟩

/-! ### The intensities -/

theorem abs_outLight_le (hq : SourceGrowth q M 0) (hτ : 0 ≤ τ) (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    |outLight q τ μ| ≤ M :=
  abs_outward_le_of_bounded hq hτ hμ

theorem abs_inLight_le (hq : SourceGrowth q M 0) (c : ℝ) (hτ : 0 ≤ τ) (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    |inLight c q τ μ| ≤ M + |c| := by
  refine (abs_add_le _ _).trans (add_le_add (abs_inward_le_of_bounded hq hτ hμ.1) ?_)
  have h1 : exp (-(τ / μ)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg hτ hμ.1.le))
  rw [abs_mul, abs_mul, abs_of_pos hμ.1, abs_of_pos (exp_pos _), mul_assoc]
  exact mul_le_of_le_one_right (abs_nonneg _)
    ((mul_le_of_le_one_left (exp_pos _).le hμ.2).trans h1)

theorem continuousOn_outLight (hq : SourceGrowth q M 0) (hτ : 0 ≤ τ) :
    ContinuousOn (outLight q τ) (Ioc 0 1) :=
  (continuousOn_outward hq hτ).mono Ioc_subset_Icc_self

theorem continuousOn_inLight (hq : Continuous q) (c τ : ℝ) :
    ContinuousOn (inLight c q τ) (Ioc 0 1) :=
  (continuousOn_inward hq τ).add ((continuousOn_const.mul continuousOn_id).mul
    (ContinuousOn.rexp (ContinuousOn.neg
      (continuousOn_const.div continuousOn_id fun x (hx : x ∈ Ioc (0 : ℝ) 1) => hx.1.ne'))))

theorem hasDerivAt_outLight (hq : SourceGrowth q M 0) (hμ : 0 < μ) (τ : ℝ) :
    HasDerivAt (fun τ => outLight q τ μ) ((outLight q τ μ - q τ) / μ) τ :=
  hasDerivAt_outward hq hμ τ

theorem hasDerivAt_inLight (hq : Continuous q) (c : ℝ) (hμ : 0 < μ) (τ : ℝ) :
    HasDerivAt (fun τ => inLight c q τ μ) ((q τ - inLight c q τ μ) / μ) τ := by
  refine ((hasDerivAt_inward hq hμ τ).add
    ((((hasDerivAt_id τ).div_const μ).neg.exp).const_mul (c * μ))).congr_deriv ?_
  simp only [inLight, id_eq, Pi.neg_apply]
  have := hμ.ne'
  field_simp
  ring

@[simp]
theorem inLight_zero (c : ℝ) (q : ℝ → ℝ) (μ : ℝ) : inLight c q 0 μ = c * μ := by
  simp [inLight]

/-! ### Integrals over the directions -/

/-- A function of the direction that is continuous and bounded on `(0, 1]` can be integrated. -/
theorem intervalIntegrable_light {f : ℝ → ℝ} {C : ℝ} (hf : ContinuousOn f (Ioc 0 1))
    (hb : ∀ μ ∈ Ioc (0 : ℝ) 1, |f μ| ≤ C) : IntervalIntegrable f volume 0 1 :=
  intervalIntegrable_of_continuousOn_Ioc hf hb

theorem intervalIntegrable_outLight (hq : SourceGrowth q M 0) (hτ : 0 ≤ τ) :
    IntervalIntegrable (outLight q τ) volume 0 1 :=
  intervalIntegrable_light (continuousOn_outLight hq hτ) fun _ => abs_outLight_le hq hτ

theorem intervalIntegrable_inLight (hq : SourceGrowth q M 0) (c : ℝ) (hτ : 0 ≤ τ) :
    IntervalIntegrable (inLight c q τ) volume 0 1 :=
  intervalIntegrable_light (continuousOn_inLight hq.continuous c τ) fun _ => abs_inLight_le hq c hτ

/-- Differentiation under the integral over the directions, away from the surface, for a bounded
derivative. -/
theorem hasDerivAt_integral_light {F F' : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} (hτ : 0 < τ)
    (hF : ∀ t, 0 < t → IntervalIntegrable (F t) volume 0 1)
    (hF' : AEStronglyMeasurable (F' τ) (volume.restrict (Ι 0 1)))
    (hb : ∀ t, τ / 2 < t → ∀ μ ∈ Ioc (0 : ℝ) 1, |F' t μ| ≤ bound μ)
    (hbi : IntervalIntegrable bound volume 0 1)
    (hd : ∀ t, ∀ μ ∈ Ioc (0 : ℝ) 1, HasDerivAt (fun t => F t μ) (F' t μ) t) :
    HasDerivAt (fun t => ∫ μ in (0 : ℝ)..1, F t μ) (∫ μ in (0 : ℝ)..1, F' τ μ) τ :=
  (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := bound)
    (s := Ioi (τ / 2)) (Ioi_mem_nhds (half_lt_self hτ))
    ((eventually_gt_nhds hτ).mono fun t ht => (hF t ht).aestronglyMeasurable_restrict_uIoc)
    (hF τ hτ) hF'
    (ae_of_all _ fun μ hμ t ht => by
      rw [uIoc_of_le zero_le_one] at hμ
      exact hb t ht μ hμ) hbi
    (ae_of_all _ fun μ hμ t _ => by
      rw [uIoc_of_le zero_le_one] at hμ
      exact hd t μ hμ)).2

/-- Continuity of an integral over the directions up to the surface. -/
theorem continuousOn_integral_light {F : ℝ → ℝ → ℝ} {C : ℝ}
    (hF : ∀ t, 0 ≤ t → IntervalIntegrable (F t) volume 0 1)
    (hb : ∀ t, 0 ≤ t → ∀ μ ∈ Ioc (0 : ℝ) 1, |F t μ| ≤ C)
    (hc : ∀ μ ∈ Ioc (0 : ℝ) 1, Continuous fun t => F t μ) :
    ContinuousOn (fun t => ∫ μ in (0 : ℝ)..1, F t μ) (Ici 0) := by
  intro x _
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => C)
    (eventually_mem_nhdsWithin.mono fun t ht => (hF t ht).aestronglyMeasurable_restrict_uIoc)
    (eventually_mem_nhdsWithin.mono fun t ht => ae_of_all _ fun μ hμ => ?_)
    intervalIntegrable_const (ae_of_all _ fun μ hμ => ?_)
  · rw [uIoc_of_le zero_le_one] at hμ
    exact hb t ht μ hμ
  · rw [uIoc_of_le zero_le_one] at hμ
    exact (hc μ hμ).continuousWithinAt

/-! ### The average and the flux -/

namespace IsHopfFunction

/-- `J = 3H (τ + q)` is in radiative equilibrium, `J = ΛJ`. -/
theorem lambdaOp_source (h : IsHopfFunction 1 q) (H : ℝ) (hτ : 0 ≤ τ) :
    lambdaOp (fun t => 3 * H * (t + q t)) τ = 3 * H * (τ + q τ) := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  rw [lambdaOp_const_mul, lambdaOp_id_add hM hτ]
  rw [h.eq τ hτ]
  ring

/-- The average of `i` over all directions is `q`. -/
theorem integral_outLight_add_inLight (h : IsHopfFunction c q) (hτ : 0 ≤ τ) :
    ∫ μ in (0 : ℝ)..1, (outLight q τ μ + inLight c q τ μ) = 2 * q τ := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  have h1 := (intervalIntegrable_outward hM hτ).add (intervalIntegrable_inward hM hτ)
  have h2 : IntervalIntegrable (fun μ : ℝ => c * (μ * exp (-(τ / μ)))) volume 0 1 := by
    refine IntervalIntegrable.const_mul ?_ c
    simpa [neg_div] using intervalIntegrable_pow_mul_exp_neg_div 1 hτ
  have e : ∀ μ, outLight q τ μ + inLight c q τ μ
      = (outward q τ μ + inward q τ μ) + c * (μ * exp (-(τ / μ))) := fun μ => by
    rw [outLight, inLight]
    ring
  simp only [e]
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    integral_mul_exp_neg_div]
  rw [h.eq τ hτ, lambdaOp]
  ring

private theorem intervalIntegrable_moment (h : SourceGrowth q M 0) (c : ℝ) (n : ℕ) (s : ℝ)
    (hτ : 0 ≤ τ) :
    IntervalIntegrable (fun μ => μ ^ n * (outLight q τ μ + s * inLight c q τ μ)) volume 0 1 :=
  ((intervalIntegrable_outLight h hτ).add
    ((intervalIntegrable_inLight h c hτ).const_mul s)).continuousOn_mul
    (continuous_pow n).continuousOn

private theorem abs_moment_le (h : SourceGrowth q M 0) (c : ℝ) (n : ℕ) {s : ℝ} (hs : |s| ≤ 1)
    (hτ : 0 ≤ τ) (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    |μ ^ n * (outLight q τ μ + s * inLight c q τ μ)| ≤ M + (M + |c|) := by
  have h1 := abs_outLight_le h hτ hμ
  have h2 := abs_inLight_le h c hτ hμ
  have h3 : |s * inLight c q τ μ| ≤ M + |c| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans h2
  rw [abs_mul, abs_pow, abs_of_pos hμ.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hμ.1.le hμ.2)).trans ?_
  exact (abs_add_le _ _).trans (add_le_add h1 h3)

private theorem lightFlux_eq_integral (c : ℝ) (q : ℝ → ℝ) :
    lightFlux c q = fun τ =>
      (∫ μ in (0 : ℝ)..1, μ ^ 1 * (outLight q τ μ + -1 * inLight c q τ μ)) / 2 := by
  funext τ
  simp only [lightFlux, pow_one, neg_one_mul, ← sub_eq_add_neg]

private theorem lightPressure_eq_integral (c : ℝ) (q : ℝ → ℝ) :
    lightPressure c q = fun τ =>
      (∫ μ in (0 : ℝ)..1, μ ^ 2 * (outLight q τ μ + 1 * inLight c q τ μ)) / 2 := by
  funext τ
  simp only [lightPressure, one_mul]

theorem continuousOn_lightFlux (h : IsHopfFunction c q) :
    ContinuousOn (lightFlux c q) (Ici 0) := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  rw [lightFlux_eq_integral]
  refine (continuousOn_integral_light (fun t ht => intervalIntegrable_moment hM c 1 (-1) ht)
    (fun t ht μ hμ => abs_moment_le hM c 1 (by norm_num) ht hμ) fun μ hμ => ?_).div_const 2
  have a : Continuous fun t => outLight q t μ :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_outLight hM hμ.1 t).continuousAt
  have b : Continuous fun t => inLight c q t μ :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_inLight h.continuous c hμ.1 t).continuousAt
  fun_prop

theorem continuousOn_lightPressure (h : IsHopfFunction c q) :
    ContinuousOn (lightPressure c q) (Ici 0) := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  rw [lightPressure_eq_integral]
  refine (continuousOn_integral_light (fun t ht => intervalIntegrable_moment hM c 2 1 ht)
    (fun t ht μ hμ => abs_moment_le hM c 2 (by norm_num) ht hμ) fun μ hμ => ?_).div_const 2
  have a : Continuous fun t => outLight q t μ :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_outLight hM hμ.1 t).continuousAt
  have b : Continuous fun t => inLight c q t μ :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_inLight h.continuous c hμ.1 t).continuousAt
  fun_prop

/-- The flux does not change with the depth. -/
theorem hasDerivAt_lightFlux (h : IsHopfFunction c q) (hτ : 0 < τ) :
    HasDerivAt (lightFlux c q) 0 τ := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  rw [lightFlux_eq_integral]
  have key := hasDerivAt_integral_light (τ := τ)
    (F := fun t μ => μ ^ 1 * (outLight q t μ + -1 * inLight c q t μ))
    (F' := fun t μ => outLight q t μ + inLight c q t μ - 2 * q t)
    (bound := fun _ => M + (M + |c|) + 2 * M) hτ
    (fun t ht => intervalIntegrable_moment hM c 1 (-1) ht.le)
    (((intervalIntegrable_outLight hM hτ.le).add (intervalIntegrable_inLight hM c hτ.le)).sub
      intervalIntegrable_const).aestronglyMeasurable_restrict_uIoc
    (fun t ht μ hμ => by
      have ht0 : 0 ≤ t := (half_pos hτ).le.trans ht.le
      have a := abs_outLight_le hM ht0 hμ
      have b := abs_inLight_le hM c ht0 hμ
      have d : |2 * q t| ≤ 2 * M := by
        rw [abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_left (by simpa using hM.bound t ht0) zero_le_two
      exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a b)) d))
    intervalIntegrable_const
    (fun t μ hμ => by
      refine (((hasDerivAt_outLight hM hμ.1 t).add
        ((hasDerivAt_inLight h.continuous c hμ.1 t).const_mul (-1))).const_mul
          (μ ^ 1)).congr_deriv ?_
      have := hμ.1.ne'
      field_simp
      ring)
  refine (key.div_const 2).congr_deriv ?_
  rw [intervalIntegral.integral_sub
    (by exact (intervalIntegrable_outLight hM hτ.le).add (intervalIntegrable_inLight hM c hτ.le))
    intervalIntegrable_const, h.integral_outLight_add_inLight hτ.le,
    intervalIntegral.integral_const]
  simp

/-- `k' = h`. -/
theorem hasDerivAt_lightPressure (h : IsHopfFunction c q) (hτ : 0 < τ) :
    HasDerivAt (lightPressure c q) (lightFlux c q τ) τ := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  rw [lightPressure_eq_integral]
  have key := hasDerivAt_integral_light (τ := τ)
    (F := fun t μ => μ ^ 2 * (outLight q t μ + 1 * inLight c q t μ))
    (F' := fun t μ => μ ^ 1 * (outLight q t μ + -1 * inLight c q t μ))
    (bound := fun _ => M + (M + |c|)) hτ
    (fun t ht => intervalIntegrable_moment hM c 2 1 ht.le)
    (intervalIntegrable_moment hM c 1 (-1) hτ.le).aestronglyMeasurable_restrict_uIoc
    (fun t ht μ hμ => abs_moment_le hM c 1 (by norm_num) ((half_pos hτ).le.trans ht.le) hμ)
    intervalIntegrable_const
    (fun t μ hμ => by
      refine (((hasDerivAt_outLight hM hμ.1 t).add
        ((hasDerivAt_inLight h.continuous c hμ.1 t).const_mul 1)).const_mul (μ ^ 2)).congr_deriv ?_
      have := hμ.1.ne'
      field_simp
      ring)
  refine (key.div_const 2).congr_deriv ?_
  rw [lightFlux_eq_integral]

theorem abs_lightPressure_le (h : IsHopfFunction c q) :
    ∃ C, ∀ τ, 0 ≤ τ → |lightPressure c q τ| ≤ C := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  refine ⟨(M + (M + |c|)) / 2, fun τ hτ => ?_⟩
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := M + (M + |c|)) (f := fun μ => μ ^ 2 * (outLight q τ μ + 1 * inLight c q τ μ))
    fun μ hμ => by
      rw [uIoc_of_le zero_le_one] at hμ
      exact abs_moment_le hM c 2 (by norm_num) hτ hμ
  rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at h1
  rw [lightPressure_eq_integral]
  dsimp only
  rw [abs_div, abs_two]
  exact div_le_div_of_nonneg_right h1 zero_le_two

/-- **The flux of the difference vanishes**: `h = 0` at every depth, because `k' = h` is constant
and `k` is bounded. -/
theorem lightFlux_eq_zero (h : IsHopfFunction c q) (hτ : 0 ≤ τ) : lightFlux c q τ = 0 := by
  have hh : ∀ t, 0 ≤ t → lightFlux c q t = lightFlux c q 0 := fun t ht =>
    eq_of_hasDerivAt_zero_Ioi h.continuousOn_lightFlux (fun _ => h.hasDerivAt_lightFlux) ht
  set a := lightFlux c q 0 with ha
  have hk : ∀ t, 0 ≤ t → lightPressure c q t - a * t = lightPressure c q 0 := fun t ht => by
    have := eq_of_hasDerivAt_zero_Ioi (f := fun x => lightPressure c q x - a * x)
      (h.continuousOn_lightPressure.sub (continuousOn_const.mul continuousOn_id))
      (fun x hx => ((h.hasDerivAt_lightPressure hx).sub
        ((hasDerivAt_id x).const_mul a)).congr_deriv (by rw [hh x hx.le, mul_one, sub_self])) ht
    simpa using this
  obtain ⟨C, hC⟩ := h.abs_lightPressure_le
  have ha0 : a = 0 := by
    by_contra ha0
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 le_rfl)
    set t := (2 * C + 1) / |a| with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (abs_nonneg _)
    have h1 : |a * t| = 2 * C + 1 := by
      rw [abs_mul, abs_of_nonneg ht0, ht, mul_div_cancel₀ _ (abs_ne_zero.2 ha0)]
    have h2 : a * t = lightPressure c q t - lightPressure c q 0 := by
      linarith [hk t ht0]
    have h3 := abs_sub (lightPressure c q t) (lightPressure c q 0)
    rw [← h2, h1] at h3
    linarith [hC t ht0, hC 0 le_rfl]
  rw [hh τ hτ, ha0]

/-- `k = ½∫μ² i` does not depend on the depth. -/
theorem lightPressure_eq (h : IsHopfFunction c q) (hτ : 0 ≤ τ) :
    lightPressure c q τ = lightPressure c q 0 :=
  eq_of_hasDerivAt_zero_Ioi h.continuousOn_lightPressure (fun t ht => by
    have := h.hasDerivAt_lightPressure ht
    rwa [h.lightFlux_eq_zero ht.le] at this) hτ

/-- **The flux of `J = 3H (τ + q)` is exactly `H` at every depth**: with
`I(τ, ±μ) = 3H (τ ± μ + i(τ, ±μ))` the moment `½∫μ I` is `H`. -/
theorem flux (h : IsHopfFunction 1 q) (H : ℝ) (hτ : 0 ≤ τ) :
    (∫ μ in (0 : ℝ)..1, μ * (outward (fun t => 3 * H * (t + q t)) τ μ
      - inward (fun t => 3 * H * (t + q t)) τ μ)) / 2 = H := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  have e : ∀ μ ∈ Ι (0 : ℝ) 1, μ * (outward (fun t => 3 * H * (t + q t)) τ μ
      - inward (fun t => 3 * H * (t + q t)) τ μ)
      = 3 * H * (2 * μ ^ 2 + μ * (outLight q τ μ - inLight 1 q τ μ)) := by
    intro μ hμ
    rw [uIoc_of_le zero_le_one] at hμ
    rw [outward_const_mul, inward_const_mul,
      outward_add_mono sourceGrowth_id hM hτ (Ioc_subset_Icc_self hμ),
      inward_add (S := fun t => t) continuous_id hM.continuous, outward_id, inward_id hμ.1,
      outLight, inLight]
    ring
  have h1 : IntervalIntegrable (fun μ => μ * (outLight q τ μ - inLight 1 q τ μ)) volume 0 1 :=
    ((intervalIntegrable_outLight hM hτ).sub
      (intervalIntegrable_inLight hM 1 hτ)).continuousOn_mul continuousOn_id
  have h2 : IntervalIntegrable (fun μ : ℝ => 2 * μ ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun μ : ℝ => 2 * μ ^ 2).intervalIntegrable _ _
  have h0 := h.lightFlux_eq_zero hτ
  rw [lightFlux, div_eq_zero_iff, or_iff_left two_ne_zero] at h0
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ e), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add h2 h1, h0, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

end IsHopfFunction

end PhysicsMath.Astrophysics.RadiativeTransfer

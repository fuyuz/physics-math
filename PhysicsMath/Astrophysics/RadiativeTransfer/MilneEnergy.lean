module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Astrophysics.RadiativeTransfer.MilneExistence

/-!
# Milne's problem: the energy estimate

For the solutions of `q = Λq + c E₃/2` (`Milne.lean`) the expression `E = ½∫_{-1}^1 μ i² dμ` has
the derivative `D = ∫_{-1}^1 (i - q)² dμ ≥ 0` and is bounded, so `∫₀^∞ D < ∞`: the radiation
becomes isotropic in the depth. Also `q' = ½∫_{-1}^1 i/μ dμ`.

## Physical assumptions
- The equation of transfer in a plane atmosphere with no light from outside, a grey opacity and
  radiative equilibrium `S = J` are inputs that describe the system.

## Main definitions
- `lightEnergy` (`E`), `anisotropy` (`D`)

## Main results
- `IsHopfFunction.hasDerivAt_lightEnergy`, `IsHopfFunction.integrableOn_anisotropy`
- `IsHopfFunction.hasDerivAt`

## References
- E. Hopf, *Remarks on the Schwarzschild-Milne Model of the Outer Layers of a Star*, Mon. Not. R.
  Astron. Soc. 90, 287 (1930)
-/

@[expose] public section

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology Interval

namespace PhysicsMath.Astrophysics.RadiativeTransfer

/-- `E = ½∫_{-1}^1 μ i² dμ`. -/
noncomputable def lightEnergy (c : ℝ) (q : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (∫ μ in (0 : ℝ)..1, μ * (outLight q τ μ ^ 2 - inLight c q τ μ ^ 2)) / 2

/-- `D = ∫_{-1}^1 (i - q)² dμ`: how far the radiation is from being isotropic. -/
noncomputable def anisotropy (c : ℝ) (q : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ μ in (0 : ℝ)..1, ((outLight q τ μ - q τ) ^ 2 + (inLight c q τ μ - q τ) ^ 2)

variable {c M τ μ : ℝ} {q q₁ q₂ : ℝ → ℝ}

namespace IsHopfFunction

theorem abs_apply_le (hM : SourceGrowth q M 0) (hτ : 0 ≤ τ) : |q τ| ≤ M := by
  simpa using hM.bound τ hτ

theorem abs_light_le (hM : SourceGrowth q M 0) (c : ℝ) (hτ : 0 ≤ τ)
    (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    |outLight q τ μ| ≤ M + |c| ∧ |inLight c q τ μ| ≤ M + |c| :=
  ⟨(abs_outLight_le hM hτ hμ).trans (le_add_of_nonneg_right (abs_nonneg _)),
    abs_inLight_le hM c hτ hμ⟩

theorem intervalIntegrable_anisotropy (hM : SourceGrowth q M 0) (c : ℝ) (hτ : 0 ≤ τ) :
    IntervalIntegrable
      (fun μ => (outLight q τ μ - q τ) ^ 2 + (inLight c q τ μ - q τ) ^ 2) volume 0 1 := by
  refine intervalIntegrable_of_continuousOn_Ioc (C := (M + |c| + M) ^ 2 + (M + |c| + M) ^ 2)
    ((((continuousOn_outLight hM hτ).sub continuousOn_const).pow 2).add
      (((continuousOn_inLight hM.continuous c τ).sub continuousOn_const).pow 2)) fun μ hμ => ?_
  have h := abs_light_le hM c hτ hμ
  have hq := abs_apply_le hM hτ
  have h1 : ∀ x : ℝ, |x| ≤ M + |c| → (x - q τ) ^ 2 ≤ (M + |c| + M) ^ 2 := fun x hx => by
    refine sq_le_sq' ?_ ?_
    · linarith [neg_le_of_abs_le hx, le_of_abs_le hq]
    · linarith [le_of_abs_le hx, neg_le_of_abs_le hq]
  rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact add_le_add (h1 _ h.1) (h1 _ h.2)

theorem anisotropy_nonneg (c : ℝ) (q : ℝ → ℝ) (τ : ℝ) : 0 ≤ anisotropy c q τ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

/-! ### The energy estimate -/

private theorem abs_energy_le (hM : SourceGrowth q M 0) (c : ℝ) (hτ : 0 ≤ τ)
    (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    |μ * (outLight q τ μ ^ 2 - inLight c q τ μ ^ 2)| ≤ (M + |c|) ^ 2 + (M + |c|) ^ 2 := by
  have h := abs_light_le hM c hτ hμ
  have h1 : ∀ x : ℝ, |x| ≤ M + |c| → |x ^ 2| ≤ (M + |c|) ^ 2 := fun x hx => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [abs_mul, abs_of_pos hμ.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hμ.2).trans
    ((abs_sub _ _).trans (add_le_add (h1 _ h.1) (h1 _ h.2)))

theorem intervalIntegrable_energy (hM : SourceGrowth q M 0) (c : ℝ) (hτ : 0 ≤ τ) :
    IntervalIntegrable (fun μ => μ * (outLight q τ μ ^ 2 - inLight c q τ μ ^ 2)) volume 0 1 :=
  intervalIntegrable_of_continuousOn_Ioc (continuousOn_id.mul
      (((continuousOn_outLight hM hτ).pow 2).sub
    ((continuousOn_inLight hM.continuous c τ).pow 2))) fun _ => abs_energy_le hM c hτ

theorem continuousOn_lightEnergy (h : IsHopfFunction c q) :
    ContinuousOn (lightEnergy c q) (Ici 0) := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  refine (continuousOn_integral_zero_one (fun t ht => intervalIntegrable_energy hM c ht)
    (fun t ht μ hμ => abs_energy_le hM c ht hμ) fun μ hμ => ?_).div_const 2
  have a : Continuous fun t => outLight q t μ :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_outLight hM hμ.1 t).continuousAt
  have b : Continuous fun t => inLight c q t μ :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_inLight h.continuous c hμ.1 t).continuousAt
  fun_prop

/-- **The energy estimate**: `E' = D`. -/
theorem hasDerivAt_lightEnergy (h : IsHopfFunction c q) (hτ : 0 < τ) :
    HasDerivAt (lightEnergy c q) (anisotropy c q τ) τ := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  set N := M + |c| with hN
  have hN0 : 0 ≤ N := add_nonneg hM.a_nonneg (abs_nonneg _)
  have o := continuousOn_outLight hM hτ.le
  have i := continuousOn_inLight h.continuous c τ
  have key := hasDerivAt_integral_zero_one (τ := τ)
    (F := fun t μ => μ * (outLight q t μ ^ 2 - inLight c q t μ ^ 2))
    (F' := fun t μ => 2 * (outLight q t μ * (outLight q t μ - q t))
      - 2 * (inLight c q t μ * (q t - inLight c q t μ)))
    (bound := fun _ => 2 * (N * (N + M)) + 2 * (N * (M + N))) hτ
    (fun t ht => intervalIntegrable_energy hM c ht.le)
    (by
      rw [uIoc_of_le zero_le_one]
      exact ((continuousOn_const.mul (o.mul (o.sub continuousOn_const))).sub
        (continuousOn_const.mul (i.mul (continuousOn_const.sub i)))).aestronglyMeasurable
          measurableSet_Ioc)
    (fun t ht μ hμ => by
      have ht0 : 0 ≤ t := (half_pos hτ).le.trans ht.le
      have a := abs_light_le hM c ht0 hμ
      have b := abs_apply_le hM ht0
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_two, abs_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul a.1 ((abs_sub _ _).trans (add_le_add a.1 b))
          (abs_nonneg _) hN0) zero_le_two
      · rw [abs_mul, abs_two, abs_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul a.2 ((abs_sub _ _).trans (add_le_add b a.2))
          (abs_nonneg _) hN0) zero_le_two)
    intervalIntegrable_const
    (fun t μ hμ => by
      refine ((((hasDerivAt_outLight hM hμ.1 t).pow 2).sub
        ((hasDerivAt_inLight h.continuous c hμ.1 t).pow 2)).const_mul μ).congr_deriv ?_
      have := hμ.1.ne'
      push_cast
      field_simp)
  refine (key.div_const 2).congr_deriv ?_
  have hs : IntervalIntegrable (fun μ => outLight q τ μ + inLight c q τ μ) volume 0 1 :=
    (intervalIntegrable_outLight hM hτ.le).add (intervalIntegrable_inLight hM c hτ.le)
  have hD := intervalIntegrable_anisotropy hM c hτ.le
  have e : ∀ μ, 2 * (outLight q τ μ * (outLight q τ μ - q τ))
      - 2 * (inLight c q τ μ * (q τ - inLight c q τ μ))
      = 2 * ((outLight q τ μ - q τ) ^ 2 + (inLight c q τ μ - q τ) ^ 2)
        + 2 * q τ * ((outLight q τ μ + inLight c q τ μ) - 2 * q τ) := fun μ => by ring
  simp only [e]
  rw [intervalIntegral.integral_add (hD.const_mul 2)
      ((hs.sub intervalIntegrable_const).const_mul (2 * q τ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hs intervalIntegrable_const,
    h.integral_outLight_add_inLight hτ.le, intervalIntegral.integral_const, anisotropy]
  simp only [sub_zero, smul_eq_mul, one_mul, sub_self, mul_zero, add_zero]
  ring

theorem monotoneOn_lightEnergy (h : IsHopfFunction c q) :
    MonotoneOn (lightEnergy c q) (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) h.continuousOn_lightEnergy
    (f' := anisotropy c q) (fun t ht => ?_) fun t _ => anisotropy_nonneg _ _ _
  rw [interior_Ici] at ht ⊢
  exact (h.hasDerivAt_lightEnergy ht).hasDerivWithinAt

/-- **The radiation becomes isotropic in the depth**: `∫₀^∞ ∫_{-1}^1 (i - q)² dμ dτ < ∞`. -/
theorem integrableOn_anisotropy (h : IsHopfFunction c q) :
    IntegrableOn (anisotropy c q) (Ioi 0) := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  have hmono : Monotone fun t => lightEnergy c q (max t 0) := fun x y hxy =>
    h.monotoneOn_lightEnergy (le_max_right x 0) (le_max_right y 0) (max_le_max hxy le_rfl)
  have hbdd : BddAbove (range fun t => lightEnergy c q (max t 0)) := by
    refine ⟨((M + |c|) ^ 2 + (M + |c|) ^ 2) / 2, forall_mem_range.2 fun t => ?_⟩
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (M + |c|) ^ 2 + (M + |c|) ^ 2)
      (f := fun μ => μ * (outLight q (max t 0) μ ^ 2 - inLight c q (max t 0) μ ^ 2))
      fun μ hμ => by
        rw [uIoc_of_le zero_le_one] at hμ
        exact abs_energy_le hM c (le_max_right _ _) hμ
    rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at h1
    exact div_le_div_of_nonneg_right (le_of_abs_le h1) zero_le_two
  have hlim : Tendsto (lightEnergy c q) atTop (𝓝 (⨆ t, lightEnergy c q (max t 0))) :=
    (tendsto_atTop_ciSup hmono hbdd).congr' ((eventually_ge_atTop 0).mono fun t ht => by
      rw [max_eq_left ht])
  exact integrableOn_Ioi_deriv_of_nonneg
    (h.continuousOn_lightEnergy 0 self_mem_Ici) (fun t ht => h.hasDerivAt_lightEnergy ht)
    (fun t _ => anisotropy_nonneg _ _ _) hlim

/-! ### The derivative of `q` -/

theorem isHolderHalf (h : IsHopfFunction c q) (hM : SourceGrowth q M 0) :
    IsHolderHalf q (4 * M + |c| / 2) := by
  intro x y hx hy
  have h1 := abs_lambdaOp_sub_le hM hx hy
  have h2 := mul_le_mul_of_nonneg_left (abs_integralExpE_three_sub_le_sqrt hx hy) (abs_nonneg c)
  rw [← abs_mul, mul_sub] at h2
  have e : q x - q y = (lambdaOp q x - lambdaOp q y)
      + (c * integralExpE 3 x - c * integralExpE 3 y) / 2 := by
    conv_lhs => rw [h.eq x hx, h.eq y hy]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_two]
  linarith

theorem abs_light_sub_div_le (hM : SourceGrowth q M 0) {C : ℝ} (hC : IsHolderHalf q C)
    (c : ℝ) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ) (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    |(outLight q τ μ - inLight c q τ μ) / μ|
      ≤ 2 * C * μ ^ (-(1 / 2) : ℝ) + M / τ₀ + |c| := by
  have h1 := abs_outward_sub_inward_div_le hM hC hτ₀ hτ hμ
  have h2 : |c * exp (-(τ / μ))| ≤ |c| := by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (hτ₀.le.trans hτ) hμ.1.le)))
  have e : (outLight q τ μ - inLight c q τ μ) / μ
      = (outward q τ μ - inward q τ μ) / μ - c * exp (-(τ / μ)) := by
    have := hμ.1.ne'
    rw [outLight, inLight]
    field_simp
    ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem intervalIntegrable_light_sub_div (h : IsHopfFunction c q) (hτ : 0 < τ) :
    IntervalIntegrable (fun μ => (outLight q τ μ - inLight c q τ μ) / μ) volume 0 1 := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  refine (((intervalIntegrable_rpow_neg_half.const_mul (2 * (4 * M + |c| / 2))).add
    (intervalIntegrable_const (c := M / τ))).add (intervalIntegrable_const (c := |c|))).mono_fun'
    ?_ ?_
  · rw [uIoc_of_le zero_le_one]
    exact (((continuousOn_outLight hM hτ.le).sub (continuousOn_inLight h.continuous c τ)).div
      continuousOn_id fun μ hμ => hμ.1.ne').aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le zero_le_one]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun μ hμ =>
      abs_light_sub_div_le hM (h.isHolderHalf hM) c hτ le_rfl hμ

/-- `q' = ½∫_{-1}^1 i/μ dμ`. -/
theorem hasDerivAt (h : IsHopfFunction c q) (hτ : 0 < τ) :
    HasDerivAt q ((∫ μ in (0 : ℝ)..1, (outLight q τ μ - inLight c q τ μ) / μ) / 2) τ := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  have hd := (hasDerivAt_lambdaOp hM (h.isHolderHalf hM) hτ).add
    (((hasDerivAt_integralExpE_three hτ).const_mul c).div_const 2)
  refine (hd.congr_of_eventuallyEq ((eventually_gt_nhds hτ).mono fun t ht =>
    h.eq t ht.le)).congr_deriv ?_
  have h1 : IntervalIntegrable (fun μ => (outward q τ μ - inward q τ μ) / μ) volume 0 1 :=
    intervalIntegrable_outward_sub_inward_div hM (h.isHolderHalf hM) hτ
  have h2 := (intervalIntegrable_exp_neg_div hτ.le).const_mul c
  have e : EqOn (fun μ => (outLight q τ μ - inLight c q τ μ) / μ)
      (fun μ => (outward q τ μ - inward q τ μ) / μ - c * exp (-(τ / μ))) (Ι 0 1) := fun μ hμ => by
    rw [uIoc_of_le zero_le_one] at hμ
    have := hμ.1.ne'
    simp only [outLight, inLight]
    field_simp
    ring
  rw [lambdaDeriv, intervalIntegral.integral_congr_ae (ae_of_all _ e),
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul, integral_exp_neg_div]
  ring

end IsHopfFunction

end PhysicsMath.Astrophysics.RadiativeTransfer

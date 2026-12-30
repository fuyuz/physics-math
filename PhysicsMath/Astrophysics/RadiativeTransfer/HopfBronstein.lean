module

public import PhysicsMath.Astrophysics.RadiativeTransfer.MilneEnergy

/-!
# The theorem of Hopf and Bronstein

For the solutions of `q = Λq + c E₃/2` (`Milne.lean`):

- **The quadratic integral**: `q² - ∫₀¹ i(μ) i(-μ) dμ` does not depend on the depth, and it is
  bounded by `D/2`, which is integrable (`MilneEnergy.lean`), so it vanishes. At the surface this
  is `q(0)² = c²/3`. For Milne's problem, **`q(0) = 1/√3`** (Hopf and Bronstein).
- **Uniqueness**: a solution of `q = Λq` that is bounded vanishes.
- In the depth `q` tends to the constant `3k`.

## Physical assumptions
- The equation of transfer in a plane atmosphere with no light from outside, a grey opacity and
  radiative equilibrium `S = J` are inputs that describe the system.

## Main results
- `IsHopfFunction.sq_eq_integral`: `q² = ∫₀¹ i(μ) i(-μ) dμ`
- `IsHopfFunction.sq_apply_zero`: `q(0)² = c²/3`
- `IsHopfFunction.eqOn`: uniqueness
- `IsHopfFunction.apply_zero`: `q(0) = 1/√3`
- `IsHopfFunction.mem_Icc`: `1/2 ≤ q ≤ 1`
- `IsHopfFunction.tendsto`: `q → 3k`

## References
- E. Hopf, *Remarks on the Schwarzschild-Milne Model of the Outer Layers of a Star*, Mon. Not. R.
  Astron. Soc. 90, 287 (1930)
- G. B. Rybicki, *Integrals of the transfer equation. I. Quadratic integrals for monochromatic,
  isotropic scattering*, Astrophys. J. 213, 165 (1977)
-/

@[expose] public section

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology Interval

namespace PhysicsMath.Astrophysics.RadiativeTransfer

variable {c M τ μ : ℝ} {q q₁ q₂ : ℝ → ℝ}

namespace IsHopfFunction

/-! ### The quadratic integral -/

private theorem abs_product_le (hM : SourceGrowth q M 0) (c : ℝ) (hτ : 0 ≤ τ)
    (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    |outLight q τ μ * inLight c q τ μ| ≤ (M + |c|) * (M + |c|) := by
  have h := abs_light_le hM c hτ hμ
  rw [abs_mul]
  exact mul_le_mul h.1 h.2 (abs_nonneg _) (add_nonneg hM.a_nonneg (abs_nonneg _))

private theorem intervalIntegrable_product (hM : SourceGrowth q M 0) (c : ℝ) (hτ : 0 ≤ τ) :
    IntervalIntegrable (fun μ => outLight q τ μ * inLight c q τ μ) volume 0 1 :=
  intervalIntegrable_of_continuousOn_Ioc ((continuousOn_outLight hM hτ).mul
    (continuousOn_inLight hM.continuous c τ)) fun _ => abs_product_le hM c hτ

/-- The defect of the quadratic integral is at most half the anisotropy. -/
private theorem abs_sq_sub_integral_le (h : IsHopfFunction c q) (hM : SourceGrowth q M 0) {t : ℝ}
    (ht : 0 ≤ t) :
    |q t ^ 2 - ∫ μ in (0 : ℝ)..1, outLight q t μ * inLight c q t μ|
      ≤ anisotropy c q t / 2 := by
  have hs : IntervalIntegrable (fun μ => outLight q t μ + inLight c q t μ) volume 0 1 :=
    (intervalIntegrable_outLight hM ht).add (intervalIntegrable_inLight hM c ht)
  have hp := intervalIntegrable_product hM c ht
  have i1 : IntervalIntegrable (fun μ => outLight q t μ * inLight c q t μ
      - q t * (outLight q t μ + inLight c q t μ)) volume 0 1 := hp.sub (hs.const_mul _)
  have e : ∫ μ in (0 : ℝ)..1, (outLight q t μ - q t) * (inLight c q t μ - q t) 
      = -(q t ^ 2 - ∫ μ in (0 : ℝ)..1, outLight q t μ * inLight c q t μ) := by
    have e1 : ∀ μ, (outLight q t μ - q t) * (inLight c q t μ - q t)
        = (outLight q t μ * inLight c q t μ - q t * (outLight q t μ + inLight c q t μ))
          + q t ^ 2 := fun μ => by ring
    simp only [e1]
    rw [intervalIntegral.integral_add i1 intervalIntegrable_const,
      intervalIntegral.integral_sub hp (hs.const_mul _), intervalIntegral.integral_const_mul,
      h.integral_outLight_add_inLight ht, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul]
    ring
  have hb := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (f := fun μ => (outLight q t μ - q t) * (inLight c q t μ - q t))
    (g := fun μ => ((outLight q t μ - q t) ^ 2 + (inLight c q t μ - q t) ^ 2) / 2)
    (μ := volume) (ae_of_all _ fun μ _ => by
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · nlinarith [sq_nonneg (outLight q t μ - q t + (inLight c q t μ - q t))]
      · nlinarith [sq_nonneg (outLight q t μ - q t - (inLight c q t μ - q t))])
    ((intervalIntegrable_anisotropy hM c ht).div_const 2)
  rwa [e, norm_neg, Real.norm_eq_abs, intervalIntegral.integral_div] at hb

/-- **The quadratic integral of Milne's problem**: `q² = ∫₀¹ i(τ, μ) i(τ, -μ) dμ` at every
depth. -/
theorem sq_eq_integral (h : IsHopfFunction c q) (hτ : 0 ≤ τ) :
    q τ ^ 2 = ∫ μ in (0 : ℝ)..1, outLight q τ μ * inLight c q τ μ := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  set N := M + |c| with hN
  have hN0 : 0 ≤ N := add_nonneg hM.a_nonneg (abs_nonneg _)
  set P : ℝ → ℝ := fun t => ∫ μ in (0 : ℝ)..1, outLight q t μ * inLight c q t μ with hP
  set Q : ℝ → ℝ := fun t => q t ^ 2 - P t with hQ
  have hPc : ContinuousOn P (Ici 0) := by
    refine continuousOn_integral_zero_one (fun t ht => intervalIntegrable_product hM c ht)
      (fun t ht μ hμ => abs_product_le hM c ht hμ) fun μ hμ => ?_
    have a : Continuous fun t => outLight q t μ :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_outLight hM hμ.1 t).continuousAt
    have b : Continuous fun t => inLight c q t μ :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_inLight h.continuous c hμ.1 t).continuousAt
    fun_prop
  have hQc : ContinuousOn Q (Ici 0) := (h.continuous.continuousOn.pow 2).sub hPc
  have hQd : ∀ t, 0 < t → HasDerivAt Q 0 t := by
    intro t ht
    have h2 : 0 < t / 2 := half_pos ht
    have key := hasDerivAt_integral_zero_one (τ := t)
      (F := fun t μ => outLight q t μ * inLight c q t μ)
      (F' := fun t μ => q t * ((outLight q t μ - inLight c q t μ) / μ))
      (bound := fun μ => M * (2 * (4 * M + |c| / 2) * μ ^ (-(1 / 2) : ℝ) + M / (t / 2) + |c|)) ht
      (fun s hs => intervalIntegrable_product hM c hs.le)
      ((h.intervalIntegrable_light_sub_div ht).const_mul (q t)).aestronglyMeasurable_restrict_uIoc
      (fun s hs μ hμ => by
        rw [abs_mul]
        exact mul_le_mul (abs_apply_le hM (h2.le.trans hs.le))
          (abs_light_sub_div_le hM (h.isHolderHalf hM) c h2 hs.le hμ) (abs_nonneg _) hM.a_nonneg)
      ((((intervalIntegrable_rpow_neg_half.const_mul _).add intervalIntegrable_const).add
        intervalIntegrable_const).const_mul M)
      (fun s μ hμ => by
        refine ((hasDerivAt_outLight hM hμ.1 s).mul
          (hasDerivAt_inLight h.continuous c hμ.1 s)).congr_deriv ?_
        have := hμ.1.ne'
        field_simp
        ring)
    refine (((h.hasDerivAt ht).pow 2).sub key).congr_deriv ?_
    rw [intervalIntegral.integral_const_mul]
    push_cast
    ring
  have hQD : ∀ t, 0 ≤ t → |Q t| ≤ anisotropy c q t / 2 := fun t ht =>
    h.abs_sq_sub_integral_le hM ht
  have hQ0 : Q τ = 0 := by
    have hconst : ∀ t, 0 ≤ t → Q t = Q 0 := fun t ht => eq_of_hasDerivAt_zero_Ioi hQc hQd ht
    have h0 : |Q 0| ≤ 0 := by
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨t, ht, -, htε⟩ := exists_ge_lt_of_integrableOn h.integrableOn_anisotropy hε 0
      have h1 := hQD t ht
      rw [hconst t ht] at h1
      linarith [anisotropy_nonneg c q t]
    rw [hconst τ hτ]
    exact abs_nonpos_iff.1 h0
  exact sub_eq_zero.1 hQ0

/-- **At the surface `q(0)² = c²/3`.** -/
theorem sq_apply_zero (h : IsHopfFunction c q) : q 0 ^ 2 = c ^ 2 / 3 := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  have h1 := h.sq_eq_integral le_rfl
  have h2 := h.lightFlux_eq_zero le_rfl
  have i1 : IntervalIntegrable (fun μ => μ * outLight q 0 μ) volume 0 1 :=
    (intervalIntegrable_outLight hM le_rfl).continuousOn_mul continuousOn_id
  have i2 : IntervalIntegrable (fun μ : ℝ => c * μ ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun μ : ℝ => c * μ ^ 2).intervalIntegrable _ _
  have e1 : ∀ μ : ℝ, outLight q 0 μ * inLight c q 0 μ = c * (μ * outLight q 0 μ) := fun μ => by
    rw [inLight_zero]
    ring
  have e2 : ∀ μ : ℝ, μ * (outLight q 0 μ - inLight c q 0 μ)
      = μ * outLight q 0 μ - c * μ ^ 2 := fun μ => by
    rw [inLight_zero]
    ring
  simp only [e1] at h1
  rw [intervalIntegral.integral_const_mul] at h1
  simp only [lightFlux, e2] at h2
  rw [div_eq_zero_iff, or_iff_left two_ne_zero, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, integral_pow, sub_eq_zero] at h2
  rw [h1, h2]
  norm_num
  ring

/-! ### Uniqueness -/

theorem sub (h₁ : IsHopfFunction c q₁) (h₂ : IsHopfFunction c q₂) :
    IsHopfFunction 0 (fun τ => q₁ τ - q₂ τ) := by
  obtain ⟨M₁, hM₁⟩ := h₁.sourceGrowth
  obtain ⟨M₂, hM₂⟩ := h₂.sourceGrowth
  refine ⟨h₁.continuous.sub h₂.continuous, ⟨M₁ + M₂, fun τ hτ =>
    (abs_sub _ _).trans (add_le_add (abs_apply_le hM₁ hτ) (abs_apply_le hM₂ hτ))⟩, fun τ hτ => ?_⟩
  rw [lambdaOp_sub hM₁ hM₂ hτ, zero_mul, zero_div, add_zero]
  conv_lhs => rw [h₁.eq τ hτ, h₂.eq τ hτ]
  ring

/-- A bounded continuous solution of `q = Λq` vanishes. -/
theorem eqOn_zero (h : IsHopfFunction 0 q) : EqOn q 0 (Ici 0) := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  have q0 : q 0 = 0 := by
    have := h.sq_apply_zero
    simpa using this
  have hE0 : 0 ≤ lightEnergy 0 q 0 := by
    refine div_nonneg (intervalIntegral.integral_nonneg zero_le_one fun μ hμ => ?_) zero_le_two
    rw [inLight_zero, zero_mul, zero_pow two_ne_zero, sub_zero]
    exact mul_nonneg hμ.1 (sq_nonneg _)
  have hED : ∀ t, 0 ≤ t → lightEnergy 0 q t ≤ anisotropy 0 q t / 2 := by
    intro t ht
    have hflux := h.lightFlux_eq_zero ht
    rw [lightFlux, div_eq_zero_iff, or_iff_left two_ne_zero] at hflux
    have i1 : IntervalIntegrable (fun μ => μ * (outLight q t μ - inLight 0 q t μ)) volume 0 1 :=
      ((intervalIntegrable_outLight hM ht).sub
        (intervalIntegrable_inLight hM 0 ht)).continuousOn_mul continuousOn_id
    have e : ∫ μ in (0 : ℝ)..1, μ * (outLight q t μ ^ 2 - inLight 0 q t μ ^ 2)
        = ∫ μ in (0 : ℝ)..1, (μ * (outLight q t μ ^ 2 - inLight 0 q t μ ^ 2)
          - 2 * q t * (μ * (outLight q t μ - inLight 0 q t μ))) := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_energy hM 0 ht) (i1.const_mul _),
        intervalIntegral.integral_const_mul (2 * q t), hflux, mul_zero, sub_zero]
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    rw [e]
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      ((intervalIntegrable_energy hM 0 ht).sub (i1.const_mul _))
      (intervalIntegrable_anisotropy hM 0 ht) fun μ hμ => ?_
    have e1 : μ * (outLight q t μ ^ 2 - inLight 0 q t μ ^ 2)
        - 2 * q t * (μ * (outLight q t μ - inLight 0 q t μ))
        = μ * (outLight q t μ - q t) ^ 2 - μ * (inLight 0 q t μ - q t) ^ 2 := by ring
    rw [e1]
    have a := mul_le_of_le_one_left (sq_nonneg (outLight q t μ - q t)) hμ.2.le
    have b := mul_nonneg hμ.1.le (sq_nonneg (inLight 0 q t μ - q t))
    nlinarith [sq_nonneg (inLight 0 q t μ - q t)]
  have hE : ∀ t, 0 ≤ t → lightEnergy 0 q t = 0 := by
    intro t ht
    refine le_antisymm ?_ (hE0.trans (h.monotoneOn_lightEnergy self_mem_Ici ht ht))
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨s, hs, -, hsε⟩ := exists_ge_lt_of_integrableOn h.integrableOn_anisotropy hε t
    have h1 := h.monotoneOn_lightEnergy ht (ht.trans hs) hs
    linarith [hED s (ht.trans hs), anisotropy_nonneg 0 q s]
  have hd : ∀ t, 0 < t → HasDerivAt q 0 t := by
    intro t ht
    have hD : anisotropy 0 q t = 0 := (h.hasDerivAt_lightEnergy ht).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        ((eventually_gt_nhds ht).mono fun s hs => hE s hs.le))
    have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
      (ae_of_all _ fun μ => add_nonneg (sq_nonneg (outLight q t μ - q t))
        (sq_nonneg (inLight 0 q t μ - q t))) (intervalIntegrable_anisotropy hM 0 ht.le)).1 hD
    have h0 : ∫ μ in (0 : ℝ)..1, (outLight q t μ - inLight 0 q t μ) / μ = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine integral_eq_zero_of_ae (hae.mono fun μ hμ => ?_)
      simp only [Pi.zero_apply] at hμ ⊢
      have a := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hμ
      rw [sq_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero] at a
      rw [a.1, a.2, sub_self, zero_div]
    have := h.hasDerivAt ht
    rwa [h0, zero_div] at this
  intro t ht
  rw [eq_of_hasDerivAt_zero_Ioi h.continuous.continuousOn hd ht, q0, Pi.zero_apply]

/-- **Uniqueness**: the solution of Milne's problem is unique. -/
theorem eqOn (h₁ : IsHopfFunction c q₁) (h₂ : IsHopfFunction c q₂) : EqOn q₁ q₂ (Ici 0) :=
  fun _ ht => sub_eq_zero.1 ((h₁.sub h₂).eqOn_zero ht)

/-! ### Hopf's function -/

/-- `1/2 ≤ q ≤ 1`. -/
theorem mem_Icc (h : IsHopfFunction 1 q) (hτ : 0 ≤ τ) : q τ ∈ Icc (1 / 2 : ℝ) 1 := by
  obtain ⟨p, hp, hmem⟩ := exists_isHopfFunction
  rw [h.eqOn hp hτ]
  exact hmem τ

/-- **The theorem of Hopf and Bronstein**: `q(0) = 1/√3`. -/
theorem apply_zero (h : IsHopfFunction 1 q) : q 0 = 1 / √3 := by
  have h0 : 0 ≤ q 0 := le_trans (by norm_num) (h.mem_Icc le_rfl).1
  refine (sq_eq_sq₀ h0 (div_nonneg zero_le_one (sqrt_nonneg _))).1 ?_
  rw [h.sq_apply_zero, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- The distance from the value `3k` at great depth is controlled by the anisotropy. -/
private theorem sq_sub_le_anisotropy (h : IsHopfFunction c q) (hM : SourceGrowth q M 0) {t : ℝ}
    (ht : 0 ≤ t) : (q t - 3 * lightPressure c q 0) ^ 2 ≤ 9 / 2 * anisotropy c q t := by
  have hs : IntervalIntegrable (fun μ => outLight q t μ + inLight c q t μ) volume 0 1 :=
    (intervalIntegrable_outLight hM ht).add (intervalIntegrable_inLight hM c ht)
  have i1 : IntervalIntegrable (fun μ => μ ^ 2 * (outLight q t μ + inLight c q t μ)) volume 0 1 :=
    hs.continuousOn_mul (continuous_pow 2).continuousOn
  have i2 : IntervalIntegrable (fun μ : ℝ => 2 * q t * μ ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun μ : ℝ => 2 * q t * μ ^ 2).intervalIntegrable _ _
  set w : ℝ → ℝ := fun μ => μ ^ 2 * (outLight q t μ + inLight c q t μ - 2 * q t) with hw
  have hwi : IntervalIntegrable w volume 0 1 :=
    (hs.sub intervalIntegrable_const).continuousOn_mul (continuous_pow 2).continuousOn
  have hwe : ∫ μ in (0 : ℝ)..1, w μ = 2 * (3 * lightPressure c q 0 - q t) / 3 := by
    have e : ∀ μ, w μ = μ ^ 2 * (outLight q t μ + inLight c q t μ) - 2 * q t * μ ^ 2 :=
      fun μ => by
        simp only [hw]
        ring
    have hk := h.lightPressure_eq ht
    rw [lightPressure] at hk
    simp only [e]
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul (2 * q t),
      integral_pow, ← hk]
    norm_num
    ring
  have hwc : ContinuousOn w (Ioc 0 1) :=
    ((continuous_pow 2).continuousOn).mul (((continuousOn_outLight hM ht).add
      (continuousOn_inLight h.continuous c t)).sub continuousOn_const)
  have hwb : ∀ μ, μ ∈ Ioc (0 : ℝ) 1 →
      w μ ^ 2 ≤ 2 * ((outLight q t μ - q t) ^ 2 + (inLight c q t μ - q t) ^ 2) := by
    intro μ hμ
    have e : w μ = μ ^ 2 * ((outLight q t μ - q t) + (inLight c q t μ - q t)) := by
      simp only [hw]
      ring
    rw [e, mul_pow]
    refine (mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hμ.1.le hμ.2))).trans ?_
    nlinarith [sq_nonneg (outLight q t μ - q t - (inLight c q t μ - q t))]
  have hw2 : IntervalIntegrable (fun μ => w μ ^ 2) volume 0 1 := by
    refine ((intervalIntegrable_anisotropy hM c ht).const_mul 2).mono_fun' ?_ ?_
    · rw [uIoc_of_le zero_le_one]
      exact (hwc.pow 2).aestronglyMeasurable measurableSet_Ioc
    · rw [uIoc_of_le zero_le_one]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun μ hμ => by
        dsimp only
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hwb μ hμ
  set m := ∫ μ in (0 : ℝ)..1, w μ with hm
  have hjensen : m ^ 2 ≤ ∫ μ in (0 : ℝ)..1, w μ ^ 2 := by
    have h0 : 0 ≤ ∫ μ in (0 : ℝ)..1, (w μ - m) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have e : ∀ μ, (w μ - m) ^ 2 = w μ ^ 2 - 2 * m * w μ + m ^ 2 := fun μ => by ring
    simp only [e] at h0
    have j : IntervalIntegrable (fun μ => w μ ^ 2 - 2 * m * w μ) volume 0 1 :=
      hw2.sub (hwi.const_mul _)
    rw [intervalIntegral.integral_add j intervalIntegrable_const,
      intervalIntegral.integral_sub hw2 (hwi.const_mul _),
      intervalIntegral.integral_const_mul (2 * m), ← hm, intervalIntegral.integral_const] at h0
    simp only [sub_zero, smul_eq_mul, one_mul] at h0
    linarith
  have h3 : ∫ μ in (0 : ℝ)..1, w μ ^ 2 ≤ 2 * anisotropy c q t := by
    rw [anisotropy, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hw2
      ((intervalIntegrable_anisotropy hM c ht).const_mul 2) fun μ hμ =>
      hwb μ (Ioo_subset_Ioc_self hμ)
  have h4 := hjensen.trans h3
  rw [hwe] at h4
  nlinarith

/-- **In the depth `q` tends to the constant `3k`**, `k = ½∫μ² i`. -/
theorem tendsto (h : IsHopfFunction c q) : Tendsto q atTop (𝓝 (3 * lightPressure c q 0)) := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  set L := 3 * lightPressure c q 0 with hL
  set f : ℝ → ℝ := fun t => (q t - L) ^ 2 with hf
  have hfD : ∀ t, 0 ≤ t → f t ≤ 9 / 2 * anisotropy c q t := fun t ht =>
    h.sq_sub_le_anisotropy hM ht
  have hfi : IntegrableOn f (Ioi 0) := by
    refine (h.integrableOn_anisotropy.const_mul (9 / 2)).mono'
      ((h.continuous.sub continuous_const).pow 2).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hfD t ht.le
  have hfC : ∀ x y, 0 ≤ x → 0 ≤ y →
      |f x - f y| ≤ (2 * (M + |L|) * (4 * M + |c| / 2)) * √|x - y| := by
    intro x y hx hy
    have e : f x - f y = ((q x - L) + (q y - L)) * (q x - q y) := by
      simp only [hf]
      ring
    have h1 : |(q x - L) + (q y - L)| ≤ 2 * (M + |L|) := by
      refine (abs_add_le _ _).trans ?_
      have a := (abs_sub (q x) L).trans (add_le_add (abs_apply_le hM hx) le_rfl)
      have b := (abs_sub (q y) L).trans (add_le_add (abs_apply_le hM hy) le_rfl)
      linarith
    rw [e, abs_mul, mul_assoc]
    exact mul_le_mul h1 (h.isHolderHalf hM x y hx hy) (abs_nonneg _)
      (mul_nonneg zero_le_two (add_nonneg hM.a_nonneg (abs_nonneg _)))
  have h0 := tendsto_zero_of_integrableOn_of_sqrt hfi (fun _ _ => sq_nonneg _) hfC
  have h1 := h0.sqrt
  rw [sqrt_zero] at h1
  simp only [hf, sqrt_sq_eq_abs] at h1
  exact tendsto_sub_nhds_zero_iff.1 (tendsto_zero_iff_abs_tendsto_zero _ |>.2 h1)

end IsHopfFunction

end PhysicsMath.Astrophysics.RadiativeTransfer

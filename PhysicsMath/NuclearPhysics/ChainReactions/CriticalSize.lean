module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.BallOverlap
public import PhysicsMath.Mathematics.PlaneDerivatives
public import PhysicsMath.Mathematics.SphereShell
public import PhysicsMath.Mathematics.Wirtinger

/-!
# The critical size of a ball of fissile material

Neutrons diffuse and multiply, `∂ₜn = D Δn + α n`, in a ball of radius `R` with `n = 0` on its
surface (Peierls). For a density that depends on the radius only, `u = r n` satisfies
`∂ₜu = D ∂ᵣ²u + α u` with `u(t, 0) = u(t, R) = 0`, and the mean square of `n` over the ball is
`4π ∫₀^R u²` divided by the volume. **For `R < π √(D/α)` every solution tends to zero, for
`R > π √(D/α)` every solution with a nonnegative start that is not zero grows.**

## Physical assumptions
- **Input that describes a model**: neutrons of one energy that diffuse with the constant `D` and
  multiply at the constant net rate `α`, and are lost at the surface (`n = 0` there).

## Main definitions
- `IsNeutronDiffusion D α R u`: a solution, as `u = r n`
- `neutronMode D α R k`

## Main results
- `IsNeutronDiffusion.radial_diffusion`: `n = u/r` diffuses in three dimensions
- `IsNeutronDiffusion.integral_ball`: the square of `n` over the ball
- `isNeutronDiffusion_neutronMode`: the solutions `e^{(α - Dk²π²/R²)t} sin(kπr/R)`
- `IsNeutronDiffusion.tendsto_zero`: below the critical radius every solution dies out
- `IsNeutronDiffusion.tendsto_atTop`: above it, nonnegative solutions grow without bound

## Not covered
Densities that depend on the direction (they die out faster), the extrapolation length at the
surface, reflectors, neutrons of different energies, transport beyond diffusion, the dependence
of `D` and `α` on the temperature. Solutions are taken to be twice continuously differentiable up
to the surface.

## References
- R. Peierls, *Critical conditions in neutron multiplication*, Proc. Camb. Phil. Soc. **35**, 610
  (1939), doi 10.1017/S030500410002137X
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology PhysicsMath.Mathematics
open scoped ContDiff

namespace PhysicsMath.NuclearPhysics

variable {D α R : ℝ} {u : ℝ → ℝ → ℝ}

/-- A density of neutrons `n(t, r) = u(t, r)/r` in the ball of radius `R`: `u` is `C²`, obeys
`∂ₜu = D ∂ᵣ²u + α u` for `t ≥ 0` inside, and vanishes at the centre and on the surface. -/
structure IsNeutronDiffusion (D α R : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- Regularity. -/
  smooth : ContDiff ℝ 2 (Function.uncurry u)
  /-- Diffusion and multiplication. -/
  equation : ∀ t, 0 ≤ t → ∀ r ∈ Ioo 0 R,
    deriv (fun s => u s r) t = D * deriv (deriv (u t)) r + α * u t r
  /-- `u = r n` vanishes at the centre. -/
  center : ∀ t, 0 ≤ t → u t 0 = 0
  /-- No neutrons on the surface. -/
  surface : ∀ t, 0 ≤ t → u t R = 0

/-- The mode `e^{(α - Dk²π²/R²)t} sin(kπr/R)`. -/
noncomputable def neutronMode (D α R : ℝ) (k : ℕ) (t r : ℝ) : ℝ :=
  exp ((α - D * (k * π / R) ^ 2) * t) * sin (k * π / R * r)

/-- **The modes** solve the problem. -/
theorem isNeutronDiffusion_neutronMode (hR : R ≠ 0) (k : ℕ) :
    IsNeutronDiffusion D α R (neutronMode D α R k) := by
  refine ⟨?_, fun t _ r _ => ?_, fun t _ => by simp [neutronMode], fun t _ => ?_⟩
  · unfold neutronMode Function.uncurry
    fun_prop
  · set c := α - D * (k * π / R) ^ 2 with hc
    set q : ℝ := k * π / R with hq
    have h1 : deriv (fun s => neutronMode D α R k s r) t = c * (exp (c * t) * sin (q * r)) := by
      have h := (((hasDerivAt_id t).const_mul c).exp).mul_const (sin (q * r))
      refine HasDerivAt.deriv (h.congr_deriv ?_)
      simp only [id, mul_one]
      ring
    have h2 : deriv (neutronMode D α R k t) = fun r => exp (c * t) * (cos (q * r) * q) := by
      funext x
      have h := (((hasDerivAt_id x).const_mul q).sin).const_mul (exp (c * t))
      refine HasDerivAt.deriv (h.congr_deriv ?_)
      simp only [id, mul_one]
    have h3 : deriv (deriv (neutronMode D α R k t)) r
        = -(q ^ 2) * (exp (c * t) * sin (q * r)) := by
      rw [h2]
      have h := ((((hasDerivAt_id r).const_mul q).cos).mul_const q).const_mul (exp (c * t))
      refine HasDerivAt.deriv (h.congr_deriv ?_)
      simp only [id, mul_one]
      ring
    have h4 : neutronMode D α R k t r = exp (c * t) * sin (q * r) := rfl
    rw [h1, h3, h4, hc]
    ring
  · have e : (k : ℝ) * π / R * R = k * π := by field_simp
    simp only [neutronMode, e, sin_nat_mul_pi, mul_zero]

namespace IsNeutronDiffusion

variable (h : IsNeutronDiffusion D α R u)

include h

private theorem contDiff_slice (t : ℝ) : ContDiff ℝ 2 (u t) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

private theorem hasDerivAt_time (t r : ℝ) :
    HasDerivAt (fun s => u s r) (fstDeriv (Function.uncurry u) (t, r)) t :=
  hasDerivAt_fstDeriv (p := (t, r)) (h.smooth.differentiable two_ne_zero _)

private theorem hasDerivAt_space (t r : ℝ) : HasDerivAt (u t) (deriv (u t) r) r :=
  ((h.contDiff_slice t).differentiable two_ne_zero r).hasDerivAt

private theorem contDiff_deriv (t : ℝ) : ContDiff ℝ 1 (deriv (u t)) :=
  (h.contDiff_slice t).deriv'

private theorem hasDerivAt_space_two (t r : ℝ) :
    HasDerivAt (deriv (u t)) (deriv (deriv (u t)) r) r :=
  ((h.contDiff_deriv t).differentiable one_ne_zero r).hasDerivAt

private theorem continuous_space_two (t : ℝ) : Continuous (deriv (deriv (u t))) :=
  (h.contDiff_deriv t).continuous_deriv le_rfl

/-- **The three-dimensional equation**: `n = u/r` obeys `∂ₜn = D (∂ᵣ² + (2/r) ∂ᵣ) n + α n`. -/
theorem radial_diffusion {t r : ℝ} (ht : 0 ≤ t) (hr : r ∈ Ioo 0 R) :
    deriv (fun s => u s r / r) t
      = D * (deriv (deriv fun x => u t x / x) r + 2 / r * deriv (fun x => u t x / x) r)
        + α * (u t r / r) := by
  have hr0 : r ≠ 0 := hr.1.ne'
  have h1 : ∀ x, x ≠ 0 → HasDerivAt (fun x => u t x / x)
      ((deriv (u t) x * x - u t x * 1) / x ^ 2) x := fun x hx =>
    (h.hasDerivAt_space t x).div (hasDerivAt_id x) hx
  have h2 : deriv (fun x => u t x / x) =ᶠ[𝓝 r]
      fun x => (deriv (u t) x * x - u t x * 1) / x ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds hr0] with x hx
    exact (h1 x hx).deriv
  have h3 := (((h.hasDerivAt_space_two t r).mul (hasDerivAt_id r)).sub
    ((h.hasDerivAt_space t r).mul_const 1)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr0)
  rw [deriv_div_const, h.equation t ht r hr, h2.deriv_eq, (h1 r hr0).deriv,
    (HasDerivAt.deriv (f := fun x => (deriv (u t) x * x - u t x * 1) / x ^ 2) h3)]
  simp only [Pi.mul_apply, Pi.sub_apply, id]
  push_cast
  field_simp
  ring

/-- The density `u/r` is bounded in the ball, because `u` vanishes at the centre. -/
private theorem exists_abs_div_le {t : ℝ} (ht : 0 ≤ t) :
    ∃ M, ∀ r ∈ Icc 0 R, |u t r / r| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := R)).exists_bound_of_continuousOn
    (h.contDiff_deriv t).continuous.continuousOn
  refine ⟨max M 0, fun r hr => ?_⟩
  rcases hr.1.eq_or_lt with h0 | h0
  · simp [← h0]
  have key := (convex_Icc (0 : ℝ) R).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (h.hasDerivAt_space t x).differentiableAt) (fun x hx => hM x hx)
    (left_mem_Icc.2 (h0.le.trans hr.2)) hr
  rw [h.center t ht, sub_zero, sub_zero, norm_eq_abs, norm_eq_abs, abs_of_pos h0] at key
  rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
  exact key.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le)

/-- **The square of the density over the ball** is `4π ∫₀^R u²`. -/
theorem integral_ball (hR : 0 ≤ R) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun y : Fin 3 → ℝ =>
        (Iic R).indicator (fun r => (u t r / r) ^ 2) (radius y)) ∧
      ∫ y : Fin 3 → ℝ, (Iic R).indicator (fun r => (u t r / r) ^ 2) (radius y)
        = 4 * π * ∫ r in (0 : ℝ)..R, u t r ^ 2 := by
  have hc : Continuous (u t) := (h.contDiff_slice t).continuous
  have key : ∫ s in Ioi (0 : ℝ), s ^ 2 * (Iic R).indicator (fun r => (u t r / r) ^ 2) s
      = ∫ r in (0 : ℝ)..R, u t r ^ 2 := by
    rw [intervalIntegral.integral_of_le hR, ← Ioi_inter_Iic, ← setIntegral_indicator
      measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
    by_cases hsR : s ∈ Iic R
    · simp only [indicator_of_mem hsR]
      field_simp
    · simp only [indicator_of_notMem hsR, mul_zero]
  have hi : Integrable fun y : Fin 3 → ℝ =>
      (Iic R).indicator (fun r => (u t r / r) ^ 2) (radius y) := by
    obtain ⟨M, hM⟩ := h.exists_abs_div_le ht
    have hrad : Continuous fun y : Fin 3 → ℝ => radius y := by
      unfold radius radiusSq
      fun_prop
    have hm : Measurable fun y : Fin 3 → ℝ =>
        (Iic R).indicator (fun r => (u t r / r) ^ 2) (radius y) :=
      (((hc.measurable.div measurable_id).pow_const 2).indicator measurableSet_Iic).comp
        hrad.measurable
    have hball : IntegrableOn (fun _ : Fin 3 → ℝ => M ^ 2) (ball3 0 R) :=
      integrableOn_const (by
        rw [volume_ball3 0 hR]
        exact ENNReal.ofReal_ne_top)
    refine (hball.integrable_indicator (measurableSet_ball3 _ _)).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    by_cases hy : radius y ∈ Iic R
    · have hb : y ∈ ball3 0 R := by
        rw [ball3, mem_ofPred_eq, sub_zero, ← radius_sq]
        exact pow_le_pow_left₀ (radius_nonneg _) hy 2
      rw [indicator_of_mem hy, indicator_of_mem hb, norm_pow, norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM _ ⟨radius_nonneg _, hy⟩) 2
    · rw [indicator_of_notMem hy, norm_zero]
      exact indicator_nonneg (fun _ _ => sq_nonneg M) _
  exact ⟨hi, by rw [integral_radial hi, key]⟩

private theorem hasDerivAt_energy (t : ℝ) :
    HasDerivAt (fun s => ∫ r in (0 : ℝ)..R, u s r ^ 2)
      (∫ r in (0 : ℝ)..R, 2 * u t r * fstDeriv (Function.uncurry u) (t, r)) t := by
  refine hasDerivAt_intervalIntegral_of_continuous (F := fun s r => u s r ^ 2)
    (F' := fun s r => 2 * u s r * fstDeriv (Function.uncurry u) (s, r))
    (fun s => ((h.contDiff_slice s).continuous).pow 2) ?_ (fun s r => ?_) t
  · exact (continuous_const.mul h.smooth.continuous).mul
      (contDiff_fstDeriv (n := 1) h.smooth).continuous
  · refine ((h.hasDerivAt_time s r).pow 2).congr_deriv ?_
    push_cast
    ring

private theorem deriv_energy_le (hD : 0 ≤ D) (hR : 0 < R) {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..R, 2 * u t r * fstDeriv (Function.uncurry u) (t, r))
      ≤ 2 * (α - D * (π / R) ^ 2) * ∫ r in (0 : ℝ)..R, u t r ^ 2 := by
  have hc : Continuous (u t) := (h.contDiff_slice t).continuous
  have hc1 : Continuous (deriv (u t)) := (h.contDiff_deriv t).continuous
  have hc2 := h.continuous_space_two t
  have i1 : IntervalIntegrable (fun r => u t r * deriv (deriv (u t)) r) volume 0 R :=
    (hc.mul hc2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun r => u t r ^ 2) volume 0 R :=
    (hc.pow 2).intervalIntegrable _ _
  have e : ∫ r in (0 : ℝ)..R, 2 * u t r * fstDeriv (Function.uncurry u) (t, r)
      = 2 * D * (∫ r in (0 : ℝ)..R, u t r * deriv (deriv (u t)) r)
        + 2 * α * ∫ r in (0 : ℝ)..R, u t r ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume R] with r hne hr
    rw [uIoc_of_le hR.le] at hr
    rw [← (h.hasDerivAt_time t r).deriv, h.equation t ht r ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩]
    ring
  have parts : ∫ r in (0 : ℝ)..R, u t r * deriv (deriv (u t)) r
      = -∫ r in (0 : ℝ)..R, deriv (u t) r ^ 2 := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun r _ => h.hasDerivAt_space t r) (fun r _ => h.hasDerivAt_space_two t r)
      (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _), h.center t ht, h.surface t ht]
    simp only [zero_mul, sub_zero, zero_sub, sq]
  have w := wirtinger ((h.contDiff_slice t).of_le one_le_two) hR (h.center t ht)
    (h.surface t ht)
  rw [e, parts]
  have := mul_le_mul_of_nonneg_left w hD
  linarith

/-- The square integral is bounded by the slowest mode. -/
theorem integral_sq_le (hD : 0 ≤ D) (hR : 0 < R) {t : ℝ} (ht : 0 ≤ t) :
    ∫ r in (0 : ℝ)..R, u t r ^ 2
      ≤ (∫ r in (0 : ℝ)..R, u 0 r ^ 2) * exp (2 * (α - D * (π / R) ^ 2) * t) := by
  have hc : Continuous fun s => ∫ r in (0 : ℝ)..R, u s r ^ 2 :=
    continuous_iff_continuousAt.2 fun s => (h.hasDerivAt_energy s).continuousAt
  have key := le_gronwallBound_of_liminf_deriv_right_le
    (f := fun s => ∫ r in (0 : ℝ)..R, u s r ^ 2)
    (f' := fun s => ∫ r in (0 : ℝ)..R, 2 * u s r * fstDeriv (Function.uncurry u) (s, r))
    (δ := ∫ r in (0 : ℝ)..R, u 0 r ^ 2) (K := 2 * (α - D * (π / R) ^ 2)) (ε := 0)
    (a := 0) (b := t) hc.continuousOn
    (fun x _ r hr => (h.hasDerivAt_energy x).hasDerivWithinAt.liminf_right_slope_le hr) le_rfl
    (fun x hx => by
      rw [add_zero]
      exact h.deriv_energy_le hD hR hx.1) t ⟨ht, le_rfl⟩
  rwa [gronwallBound_ε0, sub_zero] at key

/-- **Below the critical radius** `π √(D/α)` every solution dies out in the mean square. -/
theorem tendsto_zero (hD : 0 < D) (hR : 0 < R) (hcrit : R < π * √(D / α)) :
    Tendsto (fun t => ∫ r in (0 : ℝ)..R, u t r ^ 2) atTop (𝓝 0) := by
  have hα : 0 < α := (div_pos_iff_of_pos_left (by positivity)).1
    (Real.sqrt_pos.1 (pos_of_mul_pos_right (hR.trans hcrit) pi_pos.le))
  have hneg : α - D * (π / R) ^ 2 < 0 := by
    have h1 : (R / π) ^ 2 < D / α := by
      have h2 : R / π < √(D / α) := by
        rwa [div_lt_iff₀ pi_pos, mul_comm]
      exact (lt_sqrt (div_nonneg hR.le pi_pos.le)).1 h2
    rw [sub_neg, div_pow, ← mul_div_assoc, lt_div_iff₀ (pow_pos hR 2)]
    rw [div_pow, div_lt_div_iff₀ (pow_pos pi_pos 2) hα] at h1
    linarith
  have hexp : Tendsto (fun t => (∫ r in (0 : ℝ)..R, u 0 r ^ 2)
      * exp (2 * (α - D * (π / R) ^ 2) * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => exp (2 * (α - D * (π / R) ^ 2) * t)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : 2 * (α - D * (π / R) ^ 2) < 0))
    simpa using h1.const_mul (∫ r in (0 : ℝ)..R, u 0 r ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ hexp
  · exact intervalIntegral.integral_nonneg hR.le fun _ _ => sq_nonneg _
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact h.integral_sq_le hD.le hR ht

private theorem hasDerivAt_projection (hR : 0 < R) {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..R, fstDeriv (Function.uncurry u) (t, r) * sin (π / R * r))
      = (α - D * (π / R) ^ 2) * ∫ r in (0 : ℝ)..R, u t r * sin (π / R * r) := by
  set q := π / R with hq
  have hqR : q * R = π := by rw [hq]; field_simp
  have hc : Continuous (u t) := (h.contDiff_slice t).continuous
  have hc1 : Continuous (deriv (u t)) := (h.contDiff_deriv t).continuous
  have hc2 := h.continuous_space_two t
  have hs : ∀ x, HasDerivAt (fun r => sin (q * r)) (q * cos (q * x)) x := fun x => by
    refine (((hasDerivAt_id x).const_mul q).sin).congr_deriv ?_
    simp only [id, mul_one, mul_comm]
  have hco : ∀ x, HasDerivAt (fun r => q * cos (q * r)) (-(q ^ 2 * sin (q * x))) x := fun x => by
    refine ((((hasDerivAt_id x).const_mul q).cos).const_mul q).congr_deriv ?_
    simp only [id, mul_one]
    ring
  have i1 : IntervalIntegrable (fun r => deriv (deriv (u t)) r * sin (q * r)) volume 0 R :=
    (hc2.mul (by fun_prop)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun r => u t r * sin (q * r)) volume 0 R :=
    (hc.mul (by fun_prop)).intervalIntegrable _ _
  have e : ∫ r in (0 : ℝ)..R, fstDeriv (Function.uncurry u) (t, r) * sin (q * r)
      = D * (∫ r in (0 : ℝ)..R, deriv (deriv (u t)) r * sin (q * r))
        + α * ∫ r in (0 : ℝ)..R, u t r * sin (q * r) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume R] with r hne hr
    rw [uIoc_of_le hR.le] at hr
    rw [← (h.hasDerivAt_time t r).deriv, h.equation t ht r ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩]
    ring
  have p1 : ∫ r in (0 : ℝ)..R, deriv (deriv (u t)) r * sin (q * r)
      = -∫ r in (0 : ℝ)..R, deriv (u t) r * (q * cos (q * r)) := by
    have p := intervalIntegral.integral_deriv_mul_eq_sub
      (a := 0) (b := R) (fun r _ => h.hasDerivAt_space_two t r) (fun r _ => hs r)
      (hc2.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun r => q * cos (q * r)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_add
        (f := fun r => deriv (deriv (u t)) r * sin (q * r))
        (g := fun r => deriv (u t) r * (q * cos (q * r))) i1
        ((hc1.mul (by fun_prop : Continuous fun r => q * cos (q * r))).intervalIntegrable _ _),
      hqR, sin_pi, mul_zero, mul_zero, sin_zero, mul_zero, sub_zero] at p
    exact eq_neg_of_add_eq_zero_left p
  have p2 : ∫ r in (0 : ℝ)..R, deriv (u t) r * (q * cos (q * r))
      = q ^ 2 * ∫ r in (0 : ℝ)..R, u t r * sin (q * r) := by
    have p := intervalIntegral.integral_deriv_mul_eq_sub
      (a := 0) (b := R) (fun r _ => h.hasDerivAt_space t r) (fun r _ => hco r)
      (hc1.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun r => -(q ^ 2 * sin (q * r))).intervalIntegrable _ _)
    have e2 : ∫ r in (0 : ℝ)..R, u t r * -(q ^ 2 * sin (q * r))
        = -(q ^ 2 * ∫ r in (0 : ℝ)..R, u t r * sin (q * r)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun r _ => by ring
    rw [intervalIntegral.integral_add
      (f := fun r => deriv (u t) r * (q * cos (q * r)))
      (g := fun r => u t r * -(q ^ 2 * sin (q * r)))
      ((hc1.mul (by fun_prop)).intervalIntegrable _ _)
      ((hc.mul (by fun_prop)).intervalIntegrable _ _), e2, h.center t ht, h.surface t ht,
      zero_mul, zero_mul, sub_zero] at p
    linarith
  rw [e, p1, p2]
  ring

/-- **The slowest mode** of a solution grows or decays exactly exponentially. -/
theorem integral_mul_sin_eq (hR : 0 < R) {t : ℝ} (ht : 0 ≤ t) :
    ∫ r in (0 : ℝ)..R, u t r * sin (π / R * r)
      = (∫ r in (0 : ℝ)..R, u 0 r * sin (π / R * r))
        * exp ((α - D * (π / R) ^ 2) * t) := by
  set k := α - D * (π / R) ^ 2 with hk
  set a : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..R, u s r * sin (π / R * r) with ha
  have hd : ∀ s, HasDerivAt a
      (∫ r in (0 : ℝ)..R, fstDeriv (Function.uncurry u) (s, r) * sin (π / R * r)) s := by
    intro s
    refine hasDerivAt_intervalIntegral_of_continuous
      (F := fun s r => u s r * sin (π / R * r))
      (F' := fun s r => fstDeriv (Function.uncurry u) (s, r) * sin (π / R * r))
      (fun s => ((h.contDiff_slice s).continuous).mul (by fun_prop)) ?_
      (fun s r => (h.hasDerivAt_time s r).mul_const _) s
    exact (contDiff_fstDeriv (n := 1) h.smooth).continuous.mul
      (continuous_sin.comp (continuous_const.mul continuous_snd))
  set b : ℝ → ℝ := fun s => a s * exp (-(k * s)) with hb
  have hb' : ∀ s, 0 ≤ s → HasDerivAt b 0 s := by
    intro s hs
    have h1 := (((hasDerivAt_id s).const_mul k).neg).exp
    refine ((hd s).mul h1).congr_deriv ?_
    rw [h.hasDerivAt_projection hR hs, ← hk]
    simp only [a, Pi.neg_apply, id]
    ring
  have hconst : b t = b 0 :=
    constant_of_has_deriv_right_zero
      (fun s hs => (hb' s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hb' s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [hb, mul_zero, neg_zero, exp_zero, mul_one] at hconst
  change a t = a 0 * exp (k * t)
  rw [← hconst, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- **Above the critical radius** every solution that starts nonnegative and not zero grows
without bound in the mean square. -/
theorem tendsto_atTop (hα : 0 < α) (hR : 0 < R) (hcrit : π * √(D / α) < R)
    (h0 : ∀ r ∈ Icc 0 R, 0 ≤ u 0 r) (hne : ∃ r ∈ Icc 0 R, u 0 r ≠ 0) :
    Tendsto (fun t => ∫ r in (0 : ℝ)..R, u t r ^ 2) atTop atTop := by
  set k := α - D * (π / R) ^ 2 with hk
  have hpos : 0 < k := by
    have h1 : D / α < (R / π) ^ 2 := by
      have h2 : √(D / α) < R / π := by rwa [lt_div_iff₀ pi_pos, mul_comm]
      exact (sqrt_lt' (div_pos hR pi_pos)).1 h2
    rw [hk, sub_pos, div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hR 2)]
    rw [div_pow, div_lt_div_iff₀ hα (pow_pos pi_pos 2)] at h1
    linarith
  set a0 := ∫ r in (0 : ℝ)..R, u 0 r * sin (π / R * r) with ha0
  have hsin : ∀ r ∈ Icc 0 R, 0 ≤ sin (π / R * r) := by
    intro r hr
    refine sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (div_nonneg pi_pos.le hR.le) hr.1) ?_
    refine (mul_le_mul_of_nonneg_left hr.2 (div_nonneg pi_pos.le hR.le)).trans_eq ?_
    field_simp
  have ha : 0 < a0 := by
    obtain ⟨r, hr, hur⟩ := hne
    refine intervalIntegral.integral_pos hR
      (((h.contDiff_slice 0).continuous).mul (by fun_prop)).continuousOn
      (fun x hx => mul_nonneg (h0 x (Ioc_subset_Icc_self hx)) (hsin x (Ioc_subset_Icc_self hx)))
      ⟨r, hr, ?_⟩
    have hr0 : 0 < r := lt_of_le_of_ne hr.1 fun e => hur (e ▸ h.center 0 le_rfl)
    have hrR : r < R := lt_of_le_of_ne hr.2 fun e => hur (e ▸ h.surface 0 le_rfl)
    refine mul_pos (lt_of_le_of_ne (h0 r hr) (Ne.symm hur)) (sin_pos_of_pos_of_lt_pi
      (mul_pos (div_pos pi_pos hR) hr0) ?_)
    refine (mul_lt_mul_of_pos_left hrR (div_pos pi_pos hR)).trans_eq ?_
    field_simp
  have hbound : ∀ t, 0 ≤ t →
      2 / R * (a0 * exp (k * t)) ^ 2 ≤ ∫ r in (0 : ℝ)..R, u t r ^ 2 := by
    intro t ht
    rw [← h.integral_mul_sin_eq hR ht]
    set a := ∫ r in (0 : ℝ)..R, u t r * sin (π / R * r) with hat
    have hc : Continuous (u t) := (h.contDiff_slice t).continuous
    have hss : ∫ r in (0 : ℝ)..R, sin (π / R * r) ^ 2 = R / 2 := by
      rw [intervalIntegral.integral_comp_mul_left (fun x => sin x ^ 2)
        (div_ne_zero pi_ne_zero hR.ne'), integral_sin_sq, mul_zero,
        show π / R * R = π by field_simp, sin_pi, sin_zero, smul_eq_mul]
      field_simp
      ring
    have i1 : IntervalIntegrable (fun r => u t r ^ 2) volume 0 R :=
      (hc.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun r => 4 * a / R * (u t r * sin (π / R * r))) volume 0 R :=
      (continuous_const.mul (hc.mul (by fun_prop))).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun r => (2 * a / R) ^ 2 * sin (π / R * r) ^ 2) volume 0 R :=
      (by fun_prop : Continuous fun r => (2 * a / R) ^ 2 * sin (π / R * r) ^ 2).intervalIntegrable
        _ _
    have hsq : (0 : ℝ) ≤ ∫ r in (0 : ℝ)..R, (u t r - 2 * a / R * sin (π / R * r)) ^ 2 :=
      intervalIntegral.integral_nonneg hR.le fun _ _ => sq_nonneg _
    have e4 : ∫ r in (0 : ℝ)..R, 4 * a / R * (u t r * sin (π / R * r)) = 4 * a / R * a := by
      rw [intervalIntegral.integral_const_mul]
    have e5 : ∫ r in (0 : ℝ)..R, (2 * a / R) ^ 2 * sin (π / R * r) ^ 2
        = (2 * a / R) ^ 2 * (R / 2) := by
      rw [intervalIntegral.integral_const_mul, hss]
    have e : ∫ r in (0 : ℝ)..R, (u t r - 2 * a / R * sin (π / R * r)) ^ 2
        = (∫ r in (0 : ℝ)..R, u t r ^ 2) - 4 * a / R * a + (2 * a / R) ^ 2 * (R / 2) := by
      rw [← e4, ← e5, ← intervalIntegral.integral_sub i1 i2,
        ← intervalIntegral.integral_add (i1.sub i2) i3]
      exact intervalIntegral.integral_congr fun r _ => by ring
    have e2 : (∫ r in (0 : ℝ)..R, u t r ^ 2) - 4 * a / R * a + (2 * a / R) ^ 2 * (R / 2)
        = (∫ r in (0 : ℝ)..R, u t r ^ 2) - 2 / R * a ^ 2 := by
      field_simp
      ring
    linarith
  have hgrow : Tendsto (fun t => 2 / R * (a0 * exp (k * t)) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp
      ((tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hpos)).const_mul_atTop ha)
      ).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hgrow
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact hbound t ht

end IsNeutronDiffusion

/-- **Above the critical radius there are solutions that grow**: the first mode. -/
theorem exists_growing_neutron_solution (hα : 0 < α) (hR : 0 < R)
    (hcrit : π * √(D / α) < R) :
    ∃ u, IsNeutronDiffusion D α R u ∧
      Tendsto (fun t => ∫ r in (0 : ℝ)..R, u t r ^ 2) atTop atTop := by
  have h := isNeutronDiffusion_neutronMode (D := D) (α := α) hR.ne' 1
  have hs : ∀ r ∈ Icc 0 R, 0 ≤ neutronMode D α R 1 0 r := by
    intro r hr
    simp only [neutronMode, mul_zero, exp_zero, one_mul, Nat.cast_one]
    refine sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (div_nonneg pi_pos.le hR.le) hr.1) ?_
    refine (mul_le_mul_of_nonneg_left hr.2 (div_nonneg pi_pos.le hR.le)).trans_eq ?_
    field_simp
  refine ⟨_, h, h.tendsto_atTop hα hR hcrit hs ⟨R / 2, ⟨by positivity, by linarith⟩, ?_⟩⟩
  have e : π / R * (R / 2) = π / 2 := by field_simp
  simp [neutronMode, e]

end PhysicsMath.NuclearPhysics

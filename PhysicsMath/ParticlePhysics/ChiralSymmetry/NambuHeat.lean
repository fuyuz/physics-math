module

public import PhysicsMath.CondensedMatter.Superconductivity.BCS.CriticalTemperature
public import PhysicsMath.ParticlePhysics.ChiralSymmetry.NambuJonaLasinio

/-!
# The chiral symmetry is restored by heat

At the temperature `T` the gap equation of the model of Nambu and Jona-Lasinio is
`1/(2G) = (ν/2π²) ∫₀^Λ p² tanh (E/2T)/E dp` with `E = √(p² + M²)`. For `G > G_c` there is a
temperature `T_c > 0` such that it has a solution `M > 0` exactly for `T < T_c`, and `T_c` is the
only solution of `1/(2G) = (ν/2π²) ∫₀^Λ p tanh (p/2T) dp`. For `G ≤ G_c` there is no solution at
any temperature. The kernel `tanh (E/2T)/E` is that of the theory of Bardeen, Cooper and
Schrieffer.

## Physical assumptions
As in `NambuJonaLasinio.lean` (**mean field**, **cutoff**). The gap equation at the temperature
`T`, with vanishing chemical potential, is an input.

## Main definitions
- `thermalIntegral Λ T x`: `∫₀^Λ p² tanh (E/2T)/E dp` with `E = √(p² + x)`
- `SolvesThermalGap ν G Λ T M`

## Main results
- `exists_criticalTemperature`: **the critical temperature**
- `not_solvesThermalGap_of_le`: for `G ≤ G_c` there is no solution
- `thermalIntegral_zero`: at `M = 0` the integrand is `p tanh (p/2T)`

## References
- Y. Nambu, G. Jona-Lasinio, *Dynamical Model of Elementary Particles Based on an Analogy with
  Superconductivity. I*, Phys. Rev. 122, 345 (1961)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ChiralSymmetry

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
  PhysicsMath.CondensedMatter.Superconductivity.BCS
open scoped Topology

variable {nu G L T M x : ℝ}

/-- `∫₀^Λ p² tanh (E/2T)/E dp` with `E = √(p² + x)`. -/
noncomputable def thermalIntegral (L T x : ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..L, p ^ 2 * pairKernel T √(p ^ 2 + x)

/-- The gap equation at the temperature `T`. -/
def SolvesThermalGap (nu G L T M : ℝ) : Prop :=
  1 / (2 * G) = nu / (2 * π ^ 2) * thermalIntegral L T (M ^ 2)

private theorem continuous_thermalIntegrand (T x : ℝ) :
    Continuous fun p : ℝ => p ^ 2 * pairKernel T √(p ^ 2 + x) :=
  (continuous_pow 2).mul ((continuous_pairKernel T).comp (by fun_prop))

theorem thermalIntegral_zero (hL : 0 ≤ L) (T : ℝ) :
    thermalIntegral L T 0 = ∫ p in (0 : ℝ)..L, p * tanh (p / (2 * T)) := by
  refine intervalIntegral.integral_congr fun p hp => ?_
  rw [uIcc_of_le hL] at hp
  rw [add_zero, sqrt_sq hp.1, ← mul_pairKernel]
  ring

private theorem continuous_thermalIntegral (L T : ℝ) : Continuous (thermalIntegral L T) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 L
  change Continuous fun q : ℝ × ℝ => q.2 ^ 2 * pairKernel T √(q.2 ^ 2 + q.1)
  exact (by fun_prop : Continuous fun q : ℝ × ℝ => q.2 ^ 2).mul
    ((continuous_pairKernel T).comp (by fun_prop))

private theorem strictAntiOn_thermalIntegral (hL : 0 < L) (hT : 0 < T) :
    StrictAntiOn (thermalIntegral L T) (Ici 0) := by
  intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
  have key : ∀ p : ℝ, 0 < p → p ^ 2 * pairKernel T √(p ^ 2 + b)
      < p ^ 2 * pairKernel T √(p ^ 2 + a) := fun p hp =>
    mul_lt_mul_of_pos_left (strictAntiOn_pairKernel hT (sqrt_nonneg _) (sqrt_nonneg _)
      (sqrt_lt_sqrt (add_nonneg (sq_nonneg p) ha) (by linarith))) (pow_pos hp 2)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
    (continuous_thermalIntegrand T b).continuousOn (continuous_thermalIntegrand T a).continuousOn
    (fun p hp => (key p hp.1).le) ⟨L, right_mem_Icc.2 hL.le, key L hL⟩

/-- Heat lowers the integral below its value at zero temperature. -/
private theorem thermalIntegral_le_inverseRootIntegral (hL : 0 ≤ L) (hx : 0 ≤ x) (T : ℝ) :
    thermalIntegral L T x ≤ inverseRootIntegral L x := by
  refine intervalIntegral.integral_mono_on hL
    ((continuous_thermalIntegrand T x).intervalIntegrable 0 L)
    (intervalIntegrable_sq_div_sqrt hx 0 L) fun p hp => ?_
  rcases hp.1.eq_or_lt with rfl | hp0
  · simp
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (pairKernel_lt_inv T
    (sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hp0 2) hx))).le (sq_nonneg p)

private theorem thermalIntegral_zero_le_div (hL : 0 ≤ L) (hT : 0 < T) :
    thermalIntegral L T 0 ≤ L ^ 3 / 3 / (2 * T) := by
  have h : ∫ p in (0 : ℝ)..L, p ^ 2 * (1 / (2 * T)) = L ^ 3 / 3 / (2 * T) := by
    rw [intervalIntegral.integral_mul_const, integral_pow]
    push_cast
    ring
  refine h ▸ intervalIntegral.integral_mono_on hL
    ((continuous_thermalIntegrand T 0).intervalIntegrable 0 L)
    (((continuous_pow 2).mul continuous_const).intervalIntegrable 0 L) fun p _ => ?_
  exact mul_le_mul_of_nonneg_left (pairKernel_le hT _) (sq_nonneg p)

private theorem continuousOn_thermalIntegral_temperature (L : ℝ) :
    ContinuousOn (fun T => thermalIntegral L T 0) (Ioi 0) := by
  intro a (ha : 0 < a)
  refine ContinuousAt.continuousWithinAt ?_
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun p => p ^ 2 * (1 / a))
    (Eventually.of_forall fun T => (continuous_thermalIntegrand T 0).aestronglyMeasurable) ?_
    (((continuous_pow 2).mul continuous_const).intervalIntegrable 0 L) ?_
  · filter_upwards [Ioi_mem_nhds (half_lt_self ha)] with T (hT : a / 2 < T)
    refine ae_of_all _ fun p _ => ?_
    have hT0 : 0 < T := (half_pos ha).trans hT
    rw [norm_of_nonneg (mul_nonneg (sq_nonneg p) (pairKernel_pos hT0 _).le)]
    exact mul_le_mul_of_nonneg_left ((pairKernel_le hT0 _).trans
      (one_div_le_one_div_of_le ha (by linarith))) (sq_nonneg p)
  · exact ae_of_all _ fun p _ => continuousAt_const.mul
      ((continuousOn_pairKernel_temperature _).continuousAt (Ioi_mem_nhds ha))

private theorem strictAntiOn_thermalIntegral_temperature (hL : 0 < L) :
    StrictAntiOn (fun T => thermalIntegral L T 0) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  have key : ∀ p : ℝ, 0 < p → p ^ 2 * pairKernel b √(p ^ 2 + 0)
      < p ^ 2 * pairKernel a √(p ^ 2 + 0) := fun p hp =>
    mul_lt_mul_of_pos_left (strictAntiOn_pairKernel_temperature _ ha hb hab) (pow_pos hp 2)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
    (continuous_thermalIntegrand b 0).continuousOn (continuous_thermalIntegrand a 0).continuousOn
    (fun p hp => (key p hp.1).le) ⟨L, right_mem_Icc.2 hL.le, key L hL⟩

/-- At low temperature the integral comes close to `Λ²/2`. -/
private theorem exists_lt_thermalIntegral (hL : 0 < L) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < L ^ 2 / 2) : ∃ T, 0 < T ∧ t < thermalIntegral L T 0 := by
  -- leave out the momenta below `d`
  set d := √((L ^ 2 / 2 - t)) with hd
  have hd0 : 0 < d := sqrt_pos.2 (sub_pos.2 ht)
  have hd2 : d ^ 2 = L ^ 2 / 2 - t := sq_sqrt (sub_pos.2 ht).le
  have hdL : d ≤ L := by
    refine (sqrt_le_left hL.le).2 ?_
    linarith [sq_nonneg L]
  have hlim : Tendsto (fun T : ℝ => d * pairKernel T d * ((L ^ 2 - d ^ 2) / 2)) (𝓝[>] 0)
      (𝓝 (1 * ((L ^ 2 - d ^ 2) / 2))) := by
    refine Tendsto.mul_const _ ?_
    have h : Tendsto (fun T : ℝ => d / (2 * T)) (𝓝[>] 0) atTop := by
      have e : (fun T : ℝ => d / (2 * T)) = fun T => d / 2 * T⁻¹ := by
        funext T
        ring
      rw [e]
      exact tendsto_inv_nhdsGT_zero.const_mul_atTop (half_pos hd0)
    refine (tendsto_tanh_atTop.comp h).congr fun T => ?_
    rw [Function.comp_apply, mul_pairKernel]
  have hgt : t < 1 * ((L ^ 2 - d ^ 2) / 2) := by
    rw [one_mul, hd2]
    linarith [sq_nonneg L]
  obtain ⟨T, hT, hT0⟩ := ((hlim.eventually_const_lt hgt).and self_mem_nhdsWithin).exists
  replace hT0 : 0 < T := hT0
  refine ⟨T, hT0, hT.trans_le ?_⟩
  have h1 : ∫ p in d..L, p * (d * pairKernel T d) = d * pairKernel T d * ((L ^ 2 - d ^ 2) / 2) := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  have hf := continuous_thermalIntegrand T 0
  rw [← h1, thermalIntegral,
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 d)
      (hf.intervalIntegrable d L)]
  refine le_add_of_nonneg_of_le (intervalIntegral.integral_nonneg hd0.le fun p _ =>
    mul_nonneg (sq_nonneg p) (pairKernel_pos hT0 _).le) ?_
  refine intervalIntegral.integral_mono_on hdL
    ((continuous_id.mul continuous_const).intervalIntegrable d L) (hf.intervalIntegrable d L)
    fun p hp => ?_
  have hp0 : 0 < p := hd0.trans_le hp.1
  have h2 : d * pairKernel T d ≤ p * pairKernel T p := by
    rw [mul_pairKernel, mul_pairKernel]
    exact strictMono_tanh.monotone (div_le_div_of_nonneg_right hp.1 (by positivity))
  rw [add_zero, sqrt_sq hp0.le, pow_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 hp0.le

/-- For `T > 0` a solution `M > 0` exists exactly if the right side of the gap equation at `M = 0`
exceeds the left side. -/
private theorem exists_solvesThermalGap_iff (hnu : 0 < nu) (hL : 0 < L) (hG : 0 < G)
    (hT : 0 < T) : (∃ M, 0 < M ∧ SolvesThermalGap nu G L T M)
      ↔ 1 / (2 * G) / (nu / (2 * π ^ 2)) < thermalIntegral L T 0 := by
  have hk : 0 < nu / (2 * π ^ 2) := by positivity
  set t := 1 / (2 * G) / (nu / (2 * π ^ 2)) with ht
  have ht0 : 0 < t := by positivity
  have hiff : ∀ M, SolvesThermalGap nu G L T M ↔ thermalIntegral L T (M ^ 2) = t := by
    intro M
    rw [SolvesThermalGap, ht, eq_div_iff hk.ne', mul_comm (thermalIntegral _ _ _), eq_comm]
  simp only [hiff]
  refine ⟨fun ⟨M, hM, h⟩ => h ▸ strictAntiOn_thermalIntegral hL hT self_mem_Ici (sq_nonneg M)
    (pow_pos hM 2), fun h => ?_⟩
  obtain ⟨X, hX, hX0⟩ := (((tendsto_inverseRootIntegral hL.le).eventually_lt_const ht0).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc' hX0.le
    (continuous_thermalIntegral L T).continuousOn
    ⟨(thermalIntegral_le_inverseRootIntegral hL.le hX0.le T).trans hX.le, h.le⟩
  have hx0 : 0 < x := hx.1.lt_of_ne fun e => h.ne (by rw [← hxt, ← e])
  refine ⟨√x, sqrt_pos.2 hx0, ?_⟩
  rw [sq_sqrt hx0.le, hxt]

/-- **The critical temperature**: for `G > G_c` there is a `T_c > 0` with a solution `M > 0` of
the gap equation exactly for `0 < T < T_c`; it is the only positive solution of the equation at
`M = 0`. -/
theorem exists_criticalTemperature (hnu : 0 < nu) (hL : 0 < L)
    (hc : criticalCoupling nu L < G) :
    ∃ Tc, 0 < Tc ∧ SolvesThermalGap nu G L Tc 0
      ∧ (∀ T, 0 < T → SolvesThermalGap nu G L T 0 → T = Tc)
      ∧ ∀ T, 0 < T → ((∃ M, 0 < M ∧ SolvesThermalGap nu G L T M) ↔ T < Tc) := by
  have hG : 0 < G := (criticalCoupling_pos hnu hL).trans hc
  have hk : 0 < nu / (2 * π ^ 2) := by positivity
  set t := 1 / (2 * G) / (nu / (2 * π ^ 2)) with ht
  have ht0 : 0 < t := by positivity
  have htL : t < L ^ 2 / 2 := by
    rw [ht, div_lt_iff₀' hk, ← inverseRootIntegral_zero hL.le]
    exact (criticalCoupling_lt_iff hnu hL hG).1 hc
  have hiff : ∀ T, SolvesThermalGap nu G L T 0 ↔ thermalIntegral L T 0 = t := by
    intro T
    rw [SolvesThermalGap, zero_pow two_ne_zero, ht, eq_div_iff hk.ne',
      mul_comm (thermalIntegral _ _ _), eq_comm]
  -- the equation at `M = 0` has a solution by the intermediate value theorem
  obtain ⟨a, ha, hat⟩ := exists_lt_thermalIntegral hL ht0.le htL
  set b := max a (L ^ 3 / 3 / (2 * t)) with hb
  have hab : a ≤ b := le_max_left _ _
  have hb0 : 0 < b := ha.trans_le hab
  have hbt : thermalIntegral L b 0 ≤ t := by
    refine (thermalIntegral_zero_le_div hL.le hb0).trans ?_
    rw [div_le_iff₀ (mul_pos two_pos hb0)]
    have h := (div_le_iff₀ (mul_pos two_pos ht0)).1 (le_max_right a (L ^ 3 / 3 / (2 * t)))
    rw [← hb] at h
    linear_combination h
  obtain ⟨Tc, hTc, hTct⟩ := intermediate_value_Icc' hab
    ((continuousOn_thermalIntegral_temperature L).mono fun T hT => ha.trans_le hT.1)
    ⟨hbt, hat.le⟩
  have hTc0 : 0 < Tc := ha.trans_le hTc.1
  have hanti := strictAntiOn_thermalIntegral_temperature hL
  refine ⟨Tc, hTc0, (hiff Tc).2 hTct,
    fun T hT h => hanti.injOn hT hTc0 (((hiff T).1 h).trans hTct.symm), fun T hT => ?_⟩
  rw [exists_solvesThermalGap_iff hnu hL hG hT, ← ht, ← hTct]
  exact hanti.lt_iff_gt hTc0 hT

/-- For `G ≤ G_c` there is no mass at any temperature. -/
theorem not_solvesThermalGap_of_le (hnu : 0 < nu) (hL : 0 < L) (hc : G ≤ criticalCoupling nu L)
    (hT : 0 < T) (hM : 0 < M) :
    ¬SolvesThermalGap nu G L T M := by
  intro h
  have hk : 0 < nu / (2 * π ^ 2) := by positivity
  -- the integral is positive, so a solution needs a positive coupling
  have hG : 0 < G := by
    have hI : 0 < thermalIntegral L T (M ^ 2) :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        ((continuous_thermalIntegrand T _).intervalIntegrable 0 L)
        (fun p hp => mul_pos (pow_pos hp.1 2) (pairKernel_pos hT _)) hL
    have h' : 0 < 1 / (2 * G) := h ▸ mul_pos hk hI
    exact pos_of_mul_pos_right (one_div_pos.1 h') zero_le_two
  have h0 := not_lt.1 (mt (criticalCoupling_lt_iff hnu hL hG).2 hc.not_gt)
  have h1 := (exists_solvesThermalGap_iff hnu hL hG hT).1 ⟨M, hM, h⟩
  rw [div_lt_iff₀' hk] at h1
  exact h0.not_gt (h1.trans_le (mul_le_mul_of_nonneg_left
    (thermalIntegral_le_inverseRootIntegral hL.le le_rfl T) hk.le))

end PhysicsMath.ParticlePhysics.ChiralSymmetry

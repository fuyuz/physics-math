module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.Duality

/-!
# The singularity of the free energy at the critical coupling

For equal couplings `K` (including the inverse temperature) let `p(K) = lim log Z / (M N)`.
This file shows that `p` is smooth away from `K_c = ½ log (1 + √2)`, that it is once continuously
differentiable everywhere, with `p'(K_c) = √2`, and that `p''(K) → +∞` as `K → K_c`.

Since `K = β J`, the energy per site is `-J p'(K)` and the heat capacity per site is `K² p''(K)`:
the **energy is continuous** at the critical point, with the value `-√2 J`, and the **specific heat
diverges** there.

## Physical assumptions
Those of `FreeEnergy`. The statements are about the limit `p`; that the derivatives of `log Z`
of the finite lattices converge to those of `p` is not shown.

## Not covered
The logarithmic rate of the divergence, `p''(K) ≈ -(8/π) log |K - K_c|`; analyticity of `p`
away from `K_c`; unequal couplings.

## Main definitions
- `isingSlope`: `p'`
- `isingCurvature`: `p''` away from `K_c`

## Main results
- `contDiffOn_onsagerFreeEntropy`: `p` is smooth on `(0, ∞) ∖ {K_c}`
- `hasDerivAt_onsagerFreeEntropy`, `continuousOn_isingSlope`: `p` is `C¹` on `(0, ∞)`
- `isingSlope_criticalCoupling`: `p'(K_c) = √2`
- `hasDerivAt_isingSlope`: `p''` away from `K_c`
- `tendsto_deriv_deriv_onsagerFreeEntropy`: `p''(K) → +∞` as `K → K_c`

## References
- L. Onsager, Phys. Rev. **65**, 117 (1944)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.IsingModel

open Real MeasureTheory intervalIntegral Filter Set
open scoped Topology ContDiff

variable {K q : ℝ}

/-- `h(K) = sinh 2K + 1 / sinh 2K`, so that `cosh ε(q) = h(K) - cos q` for equal couplings. -/
noncomputable def isingHopping (K : ℝ) : ℝ := sinh (2 * K) + (sinh (2 * K))⁻¹

/-- The derivative `h'(K)`. -/
noncomputable def isingHoppingSlope (K : ℝ) : ℝ :=
  2 * cosh (2 * K) * (1 - (sinh (2 * K))⁻¹ ^ 2)

/-- The derivative `h''(K)`. -/
noncomputable def isingHoppingCurvature (K : ℝ) : ℝ :=
  4 * sinh (2 * K) * (1 - (sinh (2 * K))⁻¹ ^ 2)
    + 8 * cosh (2 * K) ^ 2 * (sinh (2 * K))⁻¹ ^ 3

/-- The derivative of `ε(q)` with respect to `K`. -/
noncomputable def isingEnergySlope (K q : ℝ) : ℝ :=
  isingHoppingSlope K / √((isingHopping K - cos q) ^ 2 - 1)

/-- The second derivative of `ε(q)` with respect to `K`. -/
noncomputable def isingEnergyCurvature (K q : ℝ) : ℝ :=
  isingHoppingCurvature K / √((isingHopping K - cos q) ^ 2 - 1)
    - isingHoppingSlope K ^ 2 * (isingHopping K - cos q)
      / √((isingHopping K - cos q) ^ 2 - 1) ^ 3

/-- The first derivative `p'(K)`. -/
noncomputable def isingSlope (K : ℝ) : ℝ :=
  cosh (2 * K) / sinh (2 * K) + (∫ q in (0 : ℝ)..π, isingEnergySlope K q) / (2 * π)

/-- The second derivative `p''(K)` for `K ≠ K_c`. -/
noncomputable def isingCurvature (K : ℝ) : ℝ :=
  -2 / sinh (2 * K) ^ 2 + (∫ q in (0 : ℝ)..π, isingEnergyCurvature K q) / (2 * π)

private theorem sinh_two_mul_pos (hK : 0 < K) : 0 < sinh (2 * K) :=
  sinh_pos_iff.mpr (mul_pos two_pos hK)

/-- `h(K) - 2 = (s - 1)² / s` with `s = sinh 2K`. -/
theorem isingHopping_sub_two (hK : 0 < K) :
    isingHopping K - 2 = (sinh (2 * K) - 1) ^ 2 / sinh (2 * K) := by
  have := (sinh_two_mul_pos hK).ne'
  rw [isingHopping]
  field_simp
  ring

theorem two_le_isingHopping (hK : 0 < K) : 2 ≤ isingHopping K := by
  have h : 0 ≤ (sinh (2 * K) - 1) ^ 2 / sinh (2 * K) :=
    div_nonneg (sq_nonneg _) (sinh_two_mul_pos hK).le
  linarith [isingHopping_sub_two hK]

theorem two_lt_isingHopping (hK : 0 < K) (hc : K ≠ isingCriticalCoupling) :
    2 < isingHopping K := by
  have hs : sinh (2 * K) - 1 ≠ 0 := sub_ne_zero.mpr (mt sinh_two_mul_eq_one_iff.mp hc)
  have h : 0 < (sinh (2 * K) - 1) ^ 2 / sinh (2 * K) :=
    div_pos (by positivity) (sinh_two_mul_pos hK)
  linarith [isingHopping_sub_two hK]

theorem isingHopping_criticalCoupling : isingHopping isingCriticalCoupling = 2 := by
  rw [isingHopping, sinh_two_mul_isingCriticalCoupling, inv_one, one_add_one_eq_two]

theorem isingHoppingSlope_criticalCoupling : isingHoppingSlope isingCriticalCoupling = 0 := by
  rw [isingHoppingSlope, sinh_two_mul_isingCriticalCoupling, inv_one, one_pow, sub_self,
    mul_zero]

theorem isingHoppingCurvature_criticalCoupling :
    isingHoppingCurvature isingCriticalCoupling = 16 := by
  have hc : cosh (2 * isingCriticalCoupling) ^ 2 = 2 := by
    rw [cosh_sq, sinh_two_mul_isingCriticalCoupling, one_pow, one_add_one_eq_two]
  rw [isingHoppingCurvature, sinh_two_mul_isingCriticalCoupling, hc]
  norm_num

/-- For equal couplings, `cosh ε(q) = h(K) - cos q`. -/
theorem dispersionArg_self (hK : 0 < K) (q : ℝ) : dispersionArg K K q = isingHopping K - cos q := by
  have hs := (sinh_two_mul_pos hK).ne'
  rw [dispersionArg, cosh_two_dualCoupling hK, sinh_two_dualCoupling hK, isingHopping]
  field_simp
  rw [cosh_sq]

theorem onsagerEnergy_self (hK : 0 < K) (q : ℝ) :
    onsagerEnergy K K q = arcosh (isingHopping K - cos q) := by
  rw [onsagerEnergy, dispersionArg_self hK]

theorem hasDerivAt_isingHopping (hK : 0 < K) :
    HasDerivAt isingHopping (isingHoppingSlope K) K := by
  have hs := (sinh_two_mul_pos hK).ne'
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 K := by
    simpa using (hasDerivAt_id K).const_mul 2
  refine (h2.sinh.add (h2.sinh.inv hs)).congr_deriv ?_
  rw [isingHoppingSlope]
  field_simp
  ring

theorem hasDerivAt_isingHoppingSlope (hK : 0 < K) :
    HasDerivAt isingHoppingSlope (isingHoppingCurvature K) K := by
  have hs := (sinh_two_mul_pos hK).ne'
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 K := by
    simpa using (hasDerivAt_id K).const_mul 2
  refine ((h2.cosh.const_mul 2).mul (((h2.sinh.inv hs).pow 2).const_sub 1)).congr_deriv ?_
  rw [isingHoppingCurvature]
  simp only [Pi.inv_apply, Pi.pow_apply]
  field_simp
  rw [cosh_sq]
  simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  field_simp
  ring

theorem continuousAt_isingHopping (hK : 0 < K) : ContinuousAt isingHopping K :=
  (hasDerivAt_isingHopping hK).continuousAt

theorem continuousAt_isingHoppingSlope (hK : 0 < K) : ContinuousAt isingHoppingSlope K :=
  (hasDerivAt_isingHoppingSlope hK).continuousAt

/-- Away from `q = 0`, and at every coupling, `cosh ε(q) > 1`. -/
theorem one_lt_isingHopping_sub_cos (hK : 0 < K) (hq : cos q ≠ 1) :
    1 < isingHopping K - cos q := by
  linarith [two_le_isingHopping hK, (cos_le_one q).lt_of_ne hq]

private theorem one_lt_isingHopping_sub_cos' (hK : 0 < K) (hc : K ≠ isingCriticalCoupling)
    (q : ℝ) : 1 < isingHopping K - cos q := by
  linarith [two_lt_isingHopping hK hc, cos_le_one q]

private theorem sq_sub_one_pos {a : ℝ} (ha : 1 < a) : 0 < a ^ 2 - 1 := by
  nlinarith

private theorem cos_ne_one_of_mem (hq : q ∈ Ioc 0 π) : cos q ≠ 1 := by
  rw [Ne, cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos, hq.1])
    (by linarith [pi_pos, hq.2])]
  exact hq.1.ne'

theorem hasDerivAt_arcosh_isingHopping (hK : 0 < K) (ha : 1 < isingHopping K - cos q) :
    HasDerivAt (fun x => arcosh (isingHopping x - cos q)) (isingEnergySlope K q) K := by
  refine ((hasDerivAt_arcosh ha).comp K
    ((hasDerivAt_isingHopping hK).sub_const (cos q))).congr_deriv ?_
  rw [isingEnergySlope, inv_mul_eq_div]

theorem hasDerivAt_isingEnergySlope (hK : 0 < K) (ha : 1 < isingHopping K - cos q) :
    HasDerivAt (fun x => isingEnergySlope x q) (isingEnergyCurvature K q) K := by
  have hpos := sq_sub_one_pos ha
  have hr : √((isingHopping K - cos q) ^ 2 - 1) ≠ 0 := (sqrt_pos.mpr hpos).ne'
  have h := (((hasDerivAt_isingHopping hK).sub_const (cos q)).pow 2).sub_const 1
  refine ((hasDerivAt_isingHoppingSlope hK).div (h.sqrt hpos.ne') hr).congr_deriv ?_
  simp only [Pi.pow_apply]
  rw [isingEnergyCurvature]
  push_cast
  rw [pow_one]
  field_simp

/-- The derivative of the energies stays bounded at the critical point:
`ε'(q)² ≤ 2 cosh² 2K (sinh 2K + 1)² / sinh³ 2K`. -/
theorem abs_isingEnergySlope_le (hK : 0 < K) (hq : cos q ≠ 1) :
    |isingEnergySlope K q|
      ≤ √(2 * cosh (2 * K) ^ 2 * (sinh (2 * K) + 1) ^ 2 / sinh (2 * K) ^ 3) := by
  set s := sinh (2 * K) with hs
  set c := cosh (2 * K) with hc
  have hspos : 0 < s := sinh_two_mul_pos hK
  set a := isingHopping K - cos q with haa
  have ha : 1 < a := one_lt_isingHopping_sub_cos hK hq
  have hpos := sq_sub_one_pos ha
  refine abs_le_sqrt ?_
  rw [isingEnergySlope, ← haa, div_pow, sq_sqrt hpos.le, div_le_iff₀ hpos]
  have hslope : isingHoppingSlope K = 2 * c * ((s - 1) * (s + 1)) / s ^ 2 := by
    rw [isingHoppingSlope, ← hs, ← hc]
    field_simp
    ring
  have hlow : 2 * ((s - 1) ^ 2 / s) ≤ a ^ 2 - 1 := by
    rw [hs, ← isingHopping_sub_two hK]
    have h2 := two_le_isingHopping hK
    have h3 : isingHopping K - 1 ≤ a := by
      rw [haa]
      linarith [cos_le_one q]
    nlinarith
  have hid : (2 * c * ((s - 1) * (s + 1)) / s ^ 2) ^ 2
      = 2 * c ^ 2 * (s + 1) ^ 2 / s ^ 3 * (2 * ((s - 1) ^ 2 / s)) := by
    field_simp
  rw [hslope, hid]
  exact mul_le_mul_of_nonneg_left hlow (by positivity)

private theorem continuous_arcosh_isingHopping (hK : 0 < K) :
    Continuous fun q => arcosh (isingHopping K - cos q) := by
  refine continuousOn_arcosh.comp_continuous (by fun_prop) fun q => ?_
  exact mem_Ici.mpr (by linarith [two_le_isingHopping hK, cos_le_one q])

/-- For equal couplings, `p(K)` in terms of `h(K)`. -/
theorem onsagerFreeEntropy_self (hK : 0 < K) :
    onsagerFreeEntropy K K = log (2 * sinh (2 * K)) / 2
      + (∫ q in (0 : ℝ)..π, arcosh (isingHopping K - cos q)) / (2 * π) := by
  simp only [onsagerFreeEntropy, onsagerEnergy_self hK]

/-- **The free energy is smooth away from the critical point.** -/
theorem contDiffOn_onsagerFreeEntropy :
    ContDiffOn ℝ ∞ (fun K => onsagerFreeEntropy K K) (Ioi 0 \ {isingCriticalCoupling}) := by
  set U := Ioi (0 : ℝ) \ {isingCriticalCoupling} with hU
  have hUo : IsOpen U := isOpen_Ioi.sdiff isClosed_singleton
  have hsinh : ContDiffOn ℝ ∞ (fun K : ℝ => sinh (2 * K)) U :=
    (contDiff_sinh.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hne : ∀ K ∈ U, sinh (2 * K) ≠ 0 := fun K hK => (sinh_two_mul_pos hK.1).ne'
  have hint : ContDiffOn ℝ ∞
      (fun K => ∫ q in (0 : ℝ)..π, arcosh (isingHopping K - cos q)) U := by
    refine ContDiffOn.parametric_intervalIntegral hUo ?_
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => isingHopping p.1 - cos p.2) (U ×ˢ uIcc 0 π) := by
      have h : ContDiffOn ℝ ∞ isingHopping U := hsinh.add (hsinh.inv hne)
      exact (h.comp contDiffOn_fst (s := U ×ˢ uIcc 0 π)
        fun p (hp : p ∈ U ×ˢ uIcc 0 π) => hp.1).sub
          (contDiff_cos.comp contDiff_snd).contDiffOn
    exact (contDiffOn_arcosh (n := ∞)).comp h1 fun p hp =>
      one_lt_isingHopping_sub_cos' hp.1.1 hp.1.2 p.2
  have h : ContDiffOn ℝ ∞ (fun K => log (2 * sinh (2 * K)) / 2
      + (∫ q in (0 : ℝ)..π, arcosh (isingHopping K - cos q)) / (2 * π)) U :=
    (((contDiffOn_const.mul hsinh).log fun K hK =>
      mul_ne_zero two_ne_zero (hne K hK)).div_const 2).add (hint.div_const _)
  exact h.congr fun K hK => onsagerFreeEntropy_self hK.1

/-- **The free energy is differentiable at every coupling**, also at the critical one. -/
theorem hasDerivAt_onsagerFreeEntropy (hK : 0 < K) :
    HasDerivAt (fun K => onsagerFreeEntropy K K) (isingSlope K) K := by
  have hball : ∀ x ∈ Metric.closedBall K (K / 2), 0 < x := fun x hx => by
    rw [Real.closedBall_eq_Icc] at hx
    linarith [hx.1]
  set B : ℝ → ℝ := fun x =>
    √(2 * cosh (2 * x) ^ 2 * (sinh (2 * x) + 1) ^ 2 / sinh (2 * x) ^ 3) with hB
  obtain ⟨C, hC⟩ := (isCompact_closedBall K (K / 2)).exists_bound_of_continuousOn (f := B) <| by
    refine (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_).sqrt
    exact pow_ne_zero _ (sinh_two_mul_pos (hball x hx)).ne'
  have hint := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := π) (F := fun x q => arcosh (isingHopping x - cos q))
    (F' := isingEnergySlope) (x₀ := K) (s := Metric.closedBall K (K / 2)) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds K (half_pos hK)) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 K := by
      simpa using (hasDerivAt_id K).const_mul 2
    have hlog := ((h2.sinh.const_mul 2).log
      (mul_ne_zero two_ne_zero (sinh_two_mul_pos hK).ne')).div_const 2
    have h := hlog.add (hint.div_const (2 * π))
    have hs := (sinh_two_mul_pos hK).ne'
    have hd : 2 * (cosh (2 * K) * 2) / (2 * sinh (2 * K)) / 2
        + (∫ q in (0 : ℝ)..π, isingEnergySlope K q) / (2 * π) = isingSlope K := by
      rw [isingSlope]
      field_simp
    refine (h.congr_deriv hd).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hK] with x hx
    exact onsagerFreeEntropy_self hx
  · filter_upwards [Ioi_mem_nhds hK] with x hx
    exact (continuous_arcosh_isingHopping hx).aestronglyMeasurable
  · exact (continuous_arcosh_isingHopping hK).intervalIntegrable _ _
  · unfold isingEnergySlope
    exact (by fun_prop : Measurable fun q => isingHoppingSlope K
      / √((isingHopping K - cos q) ^ 2 - 1)).aestronglyMeasurable
  · refine Eventually.of_forall fun q hq x hx => ?_
    rw [uIoc_of_le pi_pos.le] at hq
    refine (abs_isingEnergySlope_le (hball x hx) (cos_ne_one_of_mem hq)).trans ?_
    exact (le_abs_self _).trans (hC x hx)
  · refine Eventually.of_forall fun q hq x hx => ?_
    rw [uIoc_of_le pi_pos.le] at hq
    exact hasDerivAt_arcosh_isingHopping (hball x hx)
      (one_lt_isingHopping_sub_cos (hball x hx) (cos_ne_one_of_mem hq))

/-- **The energy is continuous**: `p'` is continuous on `(0, ∞)`. -/
theorem continuousOn_isingSlope : ContinuousOn isingSlope (Ioi 0) := by
  intro K (hK : 0 < K)
  refine ContinuousAt.continuousWithinAt ?_
  have hball : ∀ x ∈ Metric.closedBall K (K / 2), 0 < x := fun x hx => by
    rw [Real.closedBall_eq_Icc] at hx
    linarith [hx.1]
  set B : ℝ → ℝ := fun x =>
    √(2 * cosh (2 * x) ^ 2 * (sinh (2 * x) + 1) ^ 2 / sinh (2 * x) ^ 3) with hB
  obtain ⟨C, hC⟩ := (isCompact_closedBall K (K / 2)).exists_bound_of_continuousOn (f := B) <| by
    refine (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_).sqrt
    exact pow_ne_zero _ (sinh_two_mul_pos (hball x hx)).ne'
  have hint : ContinuousAt (fun x => ∫ q in (0 : ℝ)..π, isingEnergySlope x q) K := by
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => C) ?_ ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall fun x => ?_
      unfold isingEnergySlope
      exact (by fun_prop : Measurable fun q => isingHoppingSlope x
        / √((isingHopping x - cos q) ^ 2 - 1)).aestronglyMeasurable
    · filter_upwards [Metric.closedBall_mem_nhds K (half_pos hK)] with x hx
      refine Eventually.of_forall fun q hq => ?_
      rw [uIoc_of_le pi_pos.le] at hq
      refine (abs_isingEnergySlope_le (hball x hx) (cos_ne_one_of_mem hq)).trans ?_
      exact (le_abs_self _).trans (hC x hx)
    · refine Eventually.of_forall fun q hq => ?_
      rw [uIoc_of_le pi_pos.le] at hq
      have ha := one_lt_isingHopping_sub_cos hK (cos_ne_one_of_mem hq)
      exact (hasDerivAt_isingEnergySlope hK ha).continuousAt
  have hs : ContinuousAt (fun x : ℝ => cosh (2 * x) / sinh (2 * x)) K :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (sinh_two_mul_pos hK).ne'
  exact hs.add (hint.div_const _)

/-- **The energy at the critical point**: `p'(K_c) = √2`. -/
theorem isingSlope_criticalCoupling : isingSlope isingCriticalCoupling = √2 := by
  have hc : cosh (2 * isingCriticalCoupling) = √2 := by
    rw [← sqrt_sq (cosh_pos (2 * isingCriticalCoupling)).le, cosh_sq,
      sinh_two_mul_isingCriticalCoupling, one_pow, one_add_one_eq_two]
  simp only [isingSlope, isingEnergySlope, isingHoppingSlope_criticalCoupling, zero_div,
    intervalIntegral.integral_zero, add_zero, sinh_two_mul_isingCriticalCoupling, div_one, hc]

private theorem continuous_isingEnergyCurvature (hK : 0 < K) (hc : K ≠ isingCriticalCoupling) :
    Continuous (isingEnergyCurvature K) := by
  have hr : ∀ q, √((isingHopping K - cos q) ^ 2 - 1) ≠ 0 := fun q =>
    (sqrt_pos.mpr (sq_sub_one_pos (one_lt_isingHopping_sub_cos' hK hc q))).ne'
  unfold isingEnergyCurvature
  refine Continuous.sub ?_ ?_
  · exact Continuous.div continuous_const (by fun_prop) hr
  · exact Continuous.div (by fun_prop) (by fun_prop) fun q => pow_ne_zero _ (hr q)

/-- The second derivative of the free energy away from the critical point. -/
theorem hasDerivAt_isingSlope (hK : 0 < K) (hc : K ≠ isingCriticalCoupling) :
    HasDerivAt isingSlope (isingCurvature K) K := by
  have hUo : IsOpen (Ioi (0 : ℝ) \ {isingCriticalCoupling}) :=
    isOpen_Ioi.sdiff isClosed_singleton
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hUo.mem_nhds ⟨hK, hc⟩)
  have hcont : ContinuousOn (fun p : ℝ × ℝ => isingEnergyCurvature p.1 p.2)
      (Metric.closedBall K r ×ˢ Icc 0 π) := by
    intro p hp
    obtain ⟨hp0, hpc⟩ := hsub hp.1
    have h1 : ContinuousAt (fun p : ℝ × ℝ => isingHopping p.1) p :=
      (continuousAt_isingHopping hp0).comp continuousAt_fst
    have h2 : ContinuousAt (fun p : ℝ × ℝ => isingHoppingSlope p.1) p :=
      (continuousAt_isingHoppingSlope hp0).comp continuousAt_fst
    have h3 : ContinuousAt (fun p : ℝ × ℝ => isingHoppingCurvature p.1) p := by
      have hs : ContinuousAt (fun p : ℝ × ℝ => (sinh (2 * p.1))⁻¹) p :=
        ContinuousAt.inv₀ (by fun_prop) (sinh_two_mul_pos hp0).ne'
      unfold isingHoppingCurvature
      fun_prop
    have h4 : ContinuousAt (fun p : ℝ × ℝ => √((isingHopping p.1 - cos p.2) ^ 2 - 1)) p := by
      fun_prop
    have h5 : √((isingHopping p.1 - cos p.2) ^ 2 - 1) ≠ 0 :=
      (sqrt_pos.mpr (sq_sub_one_pos (one_lt_isingHopping_sub_cos' hp0 hpc p.2))).ne'
    unfold isingEnergyCurvature
    exact ((h3.div h4 h5).sub (((h2.pow 2).mul (h1.sub (by fun_prop))).div (h4.pow 3)
      (pow_ne_zero _ h5))).continuousWithinAt
  obtain ⟨C, hC⟩ := ((isCompact_closedBall K r).prod isCompact_Icc).exists_bound_of_continuousOn
    hcont
  have hint := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := π) (F := isingEnergySlope) (F' := isingEnergyCurvature)
    (x₀ := K) (s := Metric.closedBall K r) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds K hr) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 K := by
      simpa using (hasDerivAt_id K).const_mul 2
    have hs := (sinh_two_mul_pos hK).ne'
    have h := (h2.cosh.div h2.sinh hs).add (hint.div_const (2 * π))
    have hd : (sinh (2 * K) * 2 * sinh (2 * K) - cosh (2 * K) * (cosh (2 * K) * 2))
          / sinh (2 * K) ^ 2 + (∫ q in (0 : ℝ)..π, isingEnergyCurvature K q) / (2 * π)
        = isingCurvature K := by
      rw [isingCurvature]
      congr 2
      linear_combination (-2 : ℝ) * cosh_sq_sub_sinh_sq (2 * K)
    exact h.congr_deriv hd
  · refine Eventually.of_forall fun x => ?_
    unfold isingEnergySlope
    exact (by fun_prop : Measurable fun q => isingHoppingSlope x
      / √((isingHopping x - cos q) ^ 2 - 1)).aestronglyMeasurable
  · refine Continuous.intervalIntegrable ?_ _ _
    exact Continuous.div continuous_const (by fun_prop) fun q =>
      (sqrt_pos.mpr (sq_sub_one_pos (one_lt_isingHopping_sub_cos' hK hc q))).ne'
  · exact (continuous_isingEnergyCurvature hK hc).aestronglyMeasurable
  · refine Eventually.of_forall fun q hq x hx => ?_
    rw [uIoc_of_le pi_pos.le] at hq
    exact hC (x, q) ⟨hx, Ioc_subset_Icc_self hq⟩
  · refine Eventually.of_forall fun q _ x hx => ?_
    obtain ⟨hx0, hxc⟩ := hsub hx
    exact hasDerivAt_isingEnergySlope hx0 (one_lt_isingHopping_sub_cos' hx0 hxc q)

/-- `∫₀^π δ / (δ + c q²)^(3/2) dq ≤ 1 / √c`, uniformly in `δ`. -/
private theorem integral_div_sqrt_cube_le {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ∫ q in (0 : ℝ)..π, δ / √(δ + c * q ^ 2) ^ 3 ≤ (√c)⁻¹ := by
  have hpos : ∀ q : ℝ, 0 < δ + c * q ^ 2 := fun q => by positivity
  have hderiv : ∀ q : ℝ, HasDerivAt (fun q => q / √(δ + c * q ^ 2))
      (δ / √(δ + c * q ^ 2) ^ 3) q := by
    intro q
    have h := (((hasDerivAt_pow 2 q).const_mul c).const_add δ).sqrt (hpos q).ne'
    have hr : √(δ + c * q ^ 2) ≠ 0 := (sqrt_pos.mpr (hpos q)).ne'
    refine ((hasDerivAt_id q).div h hr).congr_deriv ?_
    have hsq : √(δ + c * q ^ 2) ^ 2 = δ + c * q ^ 2 := sq_sqrt (hpos q).le
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    linear_combination hsq
  have hcont : Continuous fun q : ℝ => δ / √(δ + c * q ^ 2) ^ 3 :=
    Continuous.div continuous_const (by fun_prop) fun q =>
      pow_ne_zero _ (sqrt_pos.mpr (hpos q)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hderiv q) (hcont.intervalIntegrable _ _),
    zero_div, sub_zero, div_le_iff₀ (sqrt_pos.mpr (hpos π)), inv_mul_eq_div,
    le_div_iff₀ (sqrt_pos.mpr hc)]
  have h : π * √c = √(c * π ^ 2) := by
    rw [sqrt_mul hc.le, sqrt_sq pi_pos.le, mul_comm]
  rw [h]
  exact sqrt_le_sqrt (le_add_of_nonneg_left hδ.le)

/-- `∫₀^π dq / (d + q) = log (d + π) - log d`. -/
private theorem integral_inv_add {d : ℝ} (hd : 0 < d) :
    ∫ q in (0 : ℝ)..π, (d + q)⁻¹ = log (d + π) - log d := by
  rw [intervalIntegral.integral_comp_add_left (fun x => x⁻¹), add_zero,
    integral_inv_of_pos hd (by positivity), log_div (by positivity) hd.ne']

/-- `h'² = (h - 2) · 4 cosh² 2K (sinh 2K + 1)² / sinh³ 2K`: the derivative of `h` vanishes with
the gap. -/
theorem isingHoppingSlope_sq (hK : 0 < K) :
    isingHoppingSlope K ^ 2 = (isingHopping K - 2)
      * (4 * cosh (2 * K) ^ 2 * (sinh (2 * K) + 1) ^ 2 / sinh (2 * K) ^ 3) := by
  have := (sinh_two_mul_pos hK).ne'
  rw [isingHopping_sub_two hK, isingHoppingSlope]
  field_simp
  ring

/-- The part of `ε''(q)` with `h'²` has a bounded integral. -/
private theorem integral_slope_sq_le (hK : 0 < K) (hc : K ≠ isingCriticalCoupling) :
    ∫ q in (0 : ℝ)..π, isingHoppingSlope K ^ 2 * (isingHopping K - cos q)
        / √((isingHopping K - cos q) ^ 2 - 1) ^ 3
      ≤ 4 * cosh (2 * K) ^ 2 * (sinh (2 * K) + 1) ^ 2 / sinh (2 * K) ^ 3
        * (√(2 / π ^ 2))⁻¹ := by
  set h := isingHopping K with hh
  set δ := h - 2 with hδ
  have hδpos : 0 < δ := sub_pos.mpr (two_lt_isingHopping hK hc)
  set c := 2 / π ^ 2 with hcc
  have hcpos : 0 < c := by positivity
  set B := 4 * cosh (2 * K) ^ 2 * (sinh (2 * K) + 1) ^ 2 / sinh (2 * K) ^ 3 with hB
  have hB0 : 0 ≤ B := by
    have := sinh_two_mul_pos hK
    positivity
  have hsq : isingHoppingSlope K ^ 2 = δ * B := isingHoppingSlope_sq hK
  have hr : ∀ q, √((h - cos q) ^ 2 - 1) ≠ 0 := fun q =>
    (sqrt_pos.mpr (sq_sub_one_pos (one_lt_isingHopping_sub_cos' hK hc q))).ne'
  have hr' : ∀ q : ℝ, √(δ + c * q ^ 2) ≠ 0 := fun q => (sqrt_pos.mpr (by positivity)).ne'
  have hle : ∀ q ∈ Icc 0 π, isingHoppingSlope K ^ 2 * (h - cos q) / √((h - cos q) ^ 2 - 1) ^ 3
      ≤ B * (δ / √(δ + c * q ^ 2) ^ 3) := by
    intro q hq
    set a := h - cos q with haa
    have ha : 1 < a := one_lt_isingHopping_sub_cos' hK hc q
    have hcos : cos q ≤ 1 - c * q ^ 2 :=
      cos_le_one_sub_mul_cos_sq (abs_le.mpr ⟨by linarith [hq.1, pi_pos], hq.2⟩)
    have hlow : δ + c * q ^ 2 ≤ a - 1 := by linarith
    have hpos : 0 < δ + c * q ^ 2 := by positivity
    -- `a² - 1 ≥ a (a - 1)` and `a ≤ √a³`
    have hroot : a * √(δ + c * q ^ 2) ^ 3 ≤ √(a ^ 2 - 1) ^ 3 := by
      have h1 : √a * √(a - 1) ≤ √(a ^ 2 - 1) := by
        rw [← sqrt_mul (by linarith)]
        exact sqrt_le_sqrt (by nlinarith)
      have h2 : a ≤ √a ^ 3 := by
        have h := pow_le_pow_right₀ (one_le_sqrt.mpr ha.le) (by norm_num : 2 ≤ 3)
        rwa [sq_sqrt (by linarith)] at h
      calc a * √(δ + c * q ^ 2) ^ 3 ≤ √a ^ 3 * √(a - 1) ^ 3 :=
            mul_le_mul h2 (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt hlow) 3)
              (pow_nonneg (sqrt_nonneg _) 3) (pow_nonneg (sqrt_nonneg _) 3)
        _ = (√a * √(a - 1)) ^ 3 := (mul_pow _ _ _).symm
        _ ≤ √(a ^ 2 - 1) ^ 3 :=
            pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) h1 3
    have hfrac : a / √(a ^ 2 - 1) ^ 3 ≤ 1 / √(δ + c * q ^ 2) ^ 3 := by
      rw [div_le_div_iff₀ (pow_pos (sqrt_pos.mpr (sq_sub_one_pos ha)) 3)
        (pow_pos (sqrt_pos.mpr hpos) 3), one_mul]
      exact hroot
    calc isingHoppingSlope K ^ 2 * a / √(a ^ 2 - 1) ^ 3
        = δ * B * (a / √(a ^ 2 - 1) ^ 3) := by rw [hsq, mul_div_assoc]
      _ ≤ δ * B * (1 / √(δ + c * q ^ 2) ^ 3) :=
          mul_le_mul_of_nonneg_left hfrac (mul_nonneg hδpos.le hB0)
      _ = B * (δ / √(δ + c * q ^ 2) ^ 3) := by ring
  refine (integral_mono_on pi_pos.le ?_ ?_ hle).trans ?_
  · refine Continuous.intervalIntegrable ?_ _ _
    exact Continuous.div (by fun_prop) (by fun_prop) fun q => pow_ne_zero _ (hr q)
  · refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_const.mul
      (Continuous.div continuous_const (by fun_prop) fun q => pow_ne_zero _ (hr' q))
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_div_sqrt_cube_le hδpos hcpos) hB0

/-- A lower bound for `p''` near the critical point, with a logarithm of the gap. -/
private theorem le_isingCurvature (hK : 0 < K) (hc : K ≠ isingCriticalCoupling)
    (h3 : isingHopping K < 3) (hcurv : 0 ≤ isingHoppingCurvature K) :
    -2 / sinh (2 * K) ^ 2
      + (isingHoppingCurvature K * ((√5)⁻¹ * (log (√(isingHopping K - 2) + π)
          - log (√(isingHopping K - 2))))
        - 4 * cosh (2 * K) ^ 2 * (sinh (2 * K) + 1) ^ 2 / sinh (2 * K) ^ 3
            * (√(2 / π ^ 2))⁻¹) / (2 * π)
      ≤ isingCurvature K := by
  set h := isingHopping K with hh
  set d := √(h - 2) with hd
  have hdpos : 0 < d := sqrt_pos.mpr (sub_pos.mpr (two_lt_isingHopping hK hc))
  have hd2 : d ^ 2 = h - 2 := sq_sqrt (sub_nonneg.mpr (two_le_isingHopping hK))
  have ha : ∀ q, 1 < h - cos q := one_lt_isingHopping_sub_cos' hK hc
  have hr : ∀ q, √((h - cos q) ^ 2 - 1) ≠ 0 := fun q =>
    (sqrt_pos.mpr (sq_sub_one_pos (ha q))).ne'
  have hint1 : IntervalIntegrable
      (fun q => isingHoppingCurvature K / √((h - cos q) ^ 2 - 1)) volume 0 π :=
    (Continuous.div continuous_const (by fun_prop) hr).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun q => isingHoppingSlope K ^ 2 * (h - cos q)
      / √((h - cos q) ^ 2 - 1) ^ 3) volume 0 π :=
    (Continuous.div (by fun_prop) (by fun_prop) fun q =>
      pow_ne_zero _ (hr q)).intervalIntegrable _ _
  -- the term with `h''` grows like the logarithm
  have hlow : isingHoppingCurvature K * ((√5)⁻¹ * (log (d + π) - log d))
      ≤ ∫ q in (0 : ℝ)..π, isingHoppingCurvature K / √((h - cos q) ^ 2 - 1) := by
    rw [← integral_inv_add hdpos, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine integral_mono_on pi_pos.le ?_ hint1 fun q hq => ?_
    · refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (continuousOn_const.mul
        (ContinuousOn.inv₀ (by fun_prop) fun q hq => ?_))
      rw [uIcc_of_le pi_pos.le] at hq
      exact (add_pos_of_pos_of_nonneg hdpos hq.1).ne'
    · have hdq : 0 < d + q := add_pos_of_pos_of_nonneg hdpos hq.1
      have hcos : 1 - q ^ 2 / 2 ≤ cos q := one_sub_sq_div_two_le_cos
      have hup : (h - cos q) ^ 2 - 1 ≤ 5 * (d + q) ^ 2 := by
        have h1 : h - cos q - 1 ≤ (d + q) ^ 2 := by
          have := mul_nonneg hdpos.le hq.1
          nlinarith
        have h2 : h - cos q + 1 ≤ 5 := by linarith [neg_one_le_cos q]
        have h4 := mul_le_mul h1 h2 (by linarith [ha q]) (sq_nonneg _)
        nlinarith
      have hroot : √((h - cos q) ^ 2 - 1) ≤ √5 * (d + q) := by
        refine (sqrt_le_sqrt hup).trans_eq ?_
        rw [sqrt_mul (by norm_num), sqrt_sq hdq.le]
      rw [← mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (sqrt_pos.mpr (sq_sub_one_pos (ha q))) hroot) hcurv
  have hsplit : ∫ q in (0 : ℝ)..π, isingEnergyCurvature K q
      = (∫ q in (0 : ℝ)..π, isingHoppingCurvature K / √((h - cos q) ^ 2 - 1))
        - ∫ q in (0 : ℝ)..π, isingHoppingSlope K ^ 2 * (h - cos q)
            / √((h - cos q) ^ 2 - 1) ^ 3 := by
    rw [← integral_sub hint1 hint2]
    simp only [isingEnergyCurvature, ← hh]
  have h2 := integral_slope_sq_le hK hc
  rw [← hh] at h2
  rw [isingCurvature, hsplit]
  gcongr

/-- **The specific heat diverges at the critical point**: `p''(K) → +∞` as `K → K_c`. -/
theorem tendsto_isingCurvature :
    Tendsto isingCurvature (𝓝[≠] isingCriticalCoupling) atTop := by
  set Kc := isingCriticalCoupling with hKc
  have hKpos : 0 < Kc := isingCriticalCoupling_pos
  have hs1 : sinh (2 * Kc) = 1 := sinh_two_mul_isingCriticalCoupling
  have hs : ContinuousAt (fun x : ℝ => sinh (2 * x)) Kc := by fun_prop
  have hs0 : sinh (2 * Kc) ≠ 0 := by
    rw [hs1]
    exact one_ne_zero
  have hA : ContinuousAt (fun x : ℝ => -2 / sinh (2 * x) ^ 2) Kc :=
    continuousAt_const.div (hs.pow 2) (pow_ne_zero _ hs0)
  have hB : ContinuousAt (fun x : ℝ => 4 * cosh (2 * x) ^ 2 * (sinh (2 * x) + 1) ^ 2
      / sinh (2 * x) ^ 3 * (√(2 / π ^ 2))⁻¹) Kc :=
    (ContinuousAt.div (by fun_prop) (hs.pow 3) (pow_ne_zero _ hs0)).mul continuousAt_const
  have hC : ContinuousAt isingHoppingCurvature Kc := by
    have := ContinuousAt.inv₀ hs hs0
    unfold isingHoppingCurvature
    fun_prop
  -- the gap tends to zero
  have hd : Tendsto (fun x => √(isingHopping x - 2)) (𝓝[≠] Kc) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := ((continuousAt_isingHopping hKpos).sub_const 2).sqrt
      have h0 : √(isingHopping Kc - 2) = 0 := by
        rw [hKc, isingHopping_criticalCoupling, sub_self, sqrt_zero]
      have h' : Tendsto (fun x => √(isingHopping x - 2)) (𝓝 Kc)
          (𝓝 √(isingHopping Kc - 2)) := h
      rw [h0] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hKpos)]
        with x hxc hx0
      exact sqrt_pos.mpr (sub_pos.mpr (two_lt_isingHopping hx0 hxc))
  have hlog : Tendsto (fun x => (√5)⁻¹ * (log (√(isingHopping x - 2) + π)
      - log (√(isingHopping x - 2)))) (𝓝[≠] Kc) atTop := by
    refine Tendsto.const_mul_atTop (by positivity) ?_
    have h1 : Tendsto (fun x => log (√(isingHopping x - 2) + π)) (𝓝[≠] Kc) (𝓝 (log π)) := by
      have h := (hd.mono_right nhdsWithin_le_nhds).add_const π
      rw [zero_add] at h
      exact h.log pi_ne_zero
    have h2 := tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp hd)
    exact (h1.add_atTop h2).congr fun x => (sub_eq_add_neg _ _).symm
  have hC16 : Tendsto isingHoppingCurvature (𝓝[≠] Kc) (𝓝 16) := by
    have h := hC.tendsto
    rw [hKc, isingHoppingCurvature_criticalCoupling] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hmain : Tendsto (fun x => isingHoppingCurvature x * ((√5)⁻¹
      * (log (√(isingHopping x - 2) + π) - log (√(isingHopping x - 2))))) (𝓝[≠] Kc) atTop :=
    hC16.pos_mul_atTop (by norm_num) hlog
  have htot : Tendsto (fun x => -2 / sinh (2 * x) ^ 2
      + (isingHoppingCurvature x * ((√5)⁻¹ * (log (√(isingHopping x - 2) + π)
          - log (√(isingHopping x - 2))))
        - 4 * cosh (2 * x) ^ 2 * (sinh (2 * x) + 1) ^ 2 / sinh (2 * x) ^ 3
            * (√(2 / π ^ 2))⁻¹) / (2 * π)) (𝓝[≠] Kc) atTop := by
    refine (hA.tendsto.mono_left nhdsWithin_le_nhds).add_atTop (Tendsto.atTop_div_const
      two_pi_pos ?_)
    exact (hmain.atTop_add (hB.tendsto.mono_left nhdsWithin_le_nhds).neg).congr
      fun x => (sub_eq_add_neg _ _).symm
  refine tendsto_atTop_mono' _ ?_ htot
  have h3 : ∀ᶠ x in 𝓝 Kc, isingHopping x < 3 :=
    (continuousAt_isingHopping hKpos).eventually_lt_const (by
      rw [hKc, isingHopping_criticalCoupling]
      norm_num)
  have h4 : ∀ᶠ x in 𝓝 Kc, 0 < isingHoppingCurvature x :=
    hC.eventually_const_lt (by
      rw [hKc, isingHoppingCurvature_criticalCoupling]
      norm_num)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hKpos),
    mem_nhdsWithin_of_mem_nhds h3, mem_nhdsWithin_of_mem_nhds h4] with x hxc hx0 hx3 hx4
  exact le_isingCurvature hx0 hxc hx3 hx4.le

/-- **The specific heat diverges at the critical point**, stated for the derivatives of the free
energy. -/
theorem tendsto_deriv_deriv_onsagerFreeEntropy :
    Tendsto (deriv (deriv fun K => onsagerFreeEntropy K K)) (𝓝[≠] isingCriticalCoupling)
      atTop := by
  refine tendsto_isingCurvature.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds isingCriticalCoupling_pos)] with x hxc hx0
  have h : deriv (fun K => onsagerFreeEntropy K K) =ᶠ[𝓝 x] isingSlope := by
    filter_upwards [Ioi_mem_nhds hx0] with y hy
    exact (hasDerivAt_onsagerFreeEntropy hy).deriv
  rw [h.deriv_eq, (hasDerivAt_isingSlope hx0 hxc).deriv]

end PhysicsMath.StatisticalMechanics.IsingModel

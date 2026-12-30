module

public import PhysicsMath.ParticlePhysics.VacuumPolarization.Uehling

/-!
# The size of the correction of Uehling

The function `U` of `Uehling.lean` is positive and decreasing, exponentially small beyond the
Compton wavelength of the electron, and grows logarithmically close to the charge: the charge seen
at short distances is larger.

## Physical assumptions
Those of `Uehling.lean`; no postulate is added.

## Main results
- `uehlingFunction_pos`, `strictAntiOn_uehlingFunction`
- `uehlingFunction_le`: `U(r) ≤ (α/2π) e^{-2mr}` for `mr ≥ 1`
- `tendsto_uehlingFunction_div_log`: `U(r)/log (1/(mr)) → 2α/3π`

## References
- E. A. Uehling, *Polarization Effects in the Positron Theory*, Phys. Rev. 48, 55 (1935)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §7.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.VacuumPolarization

open Complex MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Real Topology

variable {Z α m r u : ℝ}

/-! ### The size of `U` -/

theorem uehlingFunction_pos (hα : 0 < α) (hm : 0 < m) (hr : 0 < r) :
    0 < uehlingFunction α m r := by
  have ha : 0 < 2 * m * r := by positivity
  have hi := integrableOn_exp_mul_uehlingWeight ha
  refine mul_pos (by positivity) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (1 : ℝ) ⊆ Function.support
        (fun u => Real.exp (-(2 * m * r * u)) * uehlingWeight u) ∩ Ioi 1 := fun u hu =>
      ⟨(mul_pos (Real.exp_pos _) (uehlingWeight_pos hu)).ne', hu⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  · exact ae_of_all _ fun u => mul_nonneg (Real.exp_pos _).le (uehlingWeight_nonneg u)
  · exact hi

theorem strictAntiOn_uehlingFunction (hα : 0 < α) (hm : 0 < m) :
    StrictAntiOn (uehlingFunction α m) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hia := integrableOn_exp_mul_uehlingWeight (a := 2 * m * a) (by positivity)
  have hib := integrableOn_exp_mul_uehlingWeight (a := 2 * m * b) (by positivity)
  have hlt : ∀ u, 1 < u → Real.exp (-(2 * m * b * u)) * uehlingWeight u
      < Real.exp (-(2 * m * a * u)) * uehlingWeight u := fun u hu => by
    refine mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (neg_lt_neg ?_)) (uehlingWeight_pos hu)
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hab (by positivity))
      (one_pos.trans hu)
  rw [← sub_pos, ← integral_sub hia hib, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (1 : ℝ) ⊆ Function.support (fun u =>
        Real.exp (-(2 * m * a * u)) * uehlingWeight u
          - Real.exp (-(2 * m * b * u)) * uehlingWeight u) ∩ Ioi 1 := fun u hu =>
      ⟨(sub_pos.2 (hlt u hu)).ne', hu⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun u hu => (sub_pos.2 (hlt u hu)).le
  · exact hia.sub hib

/-- **Beyond the Compton wavelength the correction is exponentially small**:
`U(r) ≤ (α/2π) e^{-2mr}` for `mr ≥ 1`. -/
theorem uehlingFunction_le (hα : 0 ≤ α) (hmr : 1 ≤ m * r) :
    uehlingFunction α m r ≤ α / (2 * π) * Real.exp (-(2 * m * r)) := by
  have ha : 0 < 2 * m * r := by rw [mul_assoc]; positivity
  have hi := integrableOn_exp_mul_uehlingWeight ha
  have hb : IntegrableOn (fun u => 3 / 2 * Real.exp (-(2 * m * r) * u)) (Ioi 1) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 1).const_mul _
  have h : ∫ u in Ioi (1 : ℝ), Real.exp (-(2 * m * r * u)) * uehlingWeight u
      ≤ ∫ u in Ioi (1 : ℝ), 3 / 2 * Real.exp (-(2 * m * r) * u) := by
    refine setIntegral_mono_on hi hb measurableSet_Ioi fun u (hu : 1 < u) => ?_
    have h1 : uehlingWeight u ≤ 3 / 2 :=
      ((uehlingWeight_mem hu.le).2.trans (inv_le_one_of_one_le₀ hu.le)).trans (by norm_num)
    rw [neg_mul, mul_comm (3 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos ha), mul_one, neg_div_neg_eq] at h
  have h2 : 3 / 2 * (Real.exp (-(2 * m * r)) / (2 * m * r))
      ≤ 3 / 4 * Real.exp (-(2 * m * r)) := by
    have h3 : Real.exp (-(2 * m * r)) / (2 * m * r) ≤ Real.exp (-(2 * m * r)) / 2 :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le two_pos (by rw [mul_assoc]; linarith)
    linarith
  have hπ := Real.pi_pos
  refine (mul_le_mul_of_nonneg_left (h.trans h2) (by positivity)).trans_eq ?_
  field_simp
  ring

/-- `∫₁^∞ e^{-au} g(u) du` differs from `log (1/a)` by at most `2`, for `0 < a ≤ 1`. -/
private theorem abs_integral_exp_mul_uehlingWeight_sub_log {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    |(∫ u in Ioi (1 : ℝ), Real.exp (-(a * u)) * uehlingWeight u) - Real.log a⁻¹| ≤ 2 := by
  have hi := integrableOn_exp_mul_uehlingWeight ha
  have hA : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
  have hsplit : ∫ u in Ioi (1 : ℝ), Real.exp (-(a * u)) * uehlingWeight u
      = (∫ u in (1 : ℝ)..a⁻¹, Real.exp (-(a * u)) * uehlingWeight u)
        + ∫ u in Ioi a⁻¹, Real.exp (-(a * u)) * uehlingWeight u := by
    rw [intervalIntegral.integral_of_le hA, ← setIntegral_union
      (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
      (hi.mono_set (Ioi_subset_Ioi hA)), Ioc_union_Ioi_eq_Ioi hA]
  have hne : ∀ u ∈ uIcc 1 a⁻¹, u ≠ 0 := fun u hu => by
    rw [uIcc_of_le hA] at hu
    exact (one_pos.trans_le hu.1).ne'
  have hinv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume 1 a⁻¹ :=
    (continuousOn_inv₀.mono fun u hu => hne u hu).intervalIntegrable
  have hcube : IntervalIntegrable (fun u : ℝ => u⁻¹ ^ 3) volume 1 a⁻¹ :=
    ((continuousOn_inv₀.mono fun u hu => hne u hu).pow 3).intervalIntegrable
  have hf : IntervalIntegrable (fun u => Real.exp (-(a * u)) * uehlingWeight u) volume 1 a⁻¹ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hA).2 (hi.mono_set Ioc_subset_Ioi_self)
  have hlog : ∫ u in (1 : ℝ)..a⁻¹, u⁻¹ = Real.log a⁻¹ := by
    rw [integral_inv_of_pos one_pos (inv_pos.2 ha), div_one]
  have hc3 : ∫ u in (1 : ℝ)..a⁻¹, u⁻¹ ^ 3 ≤ 1 / 2 := by
    have h0 : (0 : ℝ) ∉ uIcc 1 a⁻¹ := fun h => hne 0 h rfl
    have e : (fun u : ℝ => u⁻¹ ^ 3) = fun u => u ^ (-3 : ℤ) := by
      funext u
      rw [inv_pow, zpow_neg, zpow_ofNat]
    rw [e, integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
    have e2 : (-3 : ℤ) + 1 = -2 := by norm_num
    have e3 : a⁻¹ ^ (-2 : ℤ) = a ^ 2 := by
      rw [zpow_neg, inv_zpow, inv_inv, zpow_ofNat]
    rw [e2, e3, one_zpow]
    norm_num
    linarith [sq_nonneg a]
  have hupper : ∫ u in (1 : ℝ)..a⁻¹, Real.exp (-(a * u)) * uehlingWeight u ≤ Real.log a⁻¹ := by
    rw [← hlog]
    refine intervalIntegral.integral_mono_on hA hf hinv fun u hu => ?_
    have h1 : Real.exp (-(a * u)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha.le (zero_le_one.trans hu.1)))
    exact (mul_le_of_le_one_left (uehlingWeight_nonneg _) h1).trans (uehlingWeight_mem hu.1).2
  have hlower : Real.log a⁻¹ - 3 / 2
      ≤ ∫ u in (1 : ℝ)..a⁻¹, Real.exp (-(a * u)) * uehlingWeight u := by
    have h : ∫ u in (1 : ℝ)..a⁻¹, (u⁻¹ - u⁻¹ ^ 3 - a)
        ≤ ∫ u in (1 : ℝ)..a⁻¹, Real.exp (-(a * u)) * uehlingWeight u := by
      refine intervalIntegral.integral_mono_on hA
        ((hinv.sub hcube).sub intervalIntegrable_const) hf fun u hu => ?_
      have hu0 : 0 < u := one_pos.trans_le hu.1
      have h1 : 1 - a * u ≤ Real.exp (-(a * u)) := by
        linarith [Real.add_one_le_exp (-(a * u))]
      have h2 : 0 ≤ 1 - a * u := by
        have := mul_le_mul_of_nonneg_left hu.2 ha.le
        rw [mul_inv_cancel₀ ha.ne'] at this
        linarith
      have h3 := (uehlingWeight_mem hu.1).1
      have h4 : 0 ≤ u⁻¹ - u⁻¹ ^ 3 := sub_nonneg.2
        (pow_le_of_le_one (inv_nonneg.2 hu0.le) (inv_le_one_of_one_le₀ hu.1) three_ne_zero)
      have h5 : a * u * (u⁻¹ - u⁻¹ ^ 3) ≤ a := by
        have e : a * u * (u⁻¹ - u⁻¹ ^ 3) = a - a * u⁻¹ ^ 2 := by
          field_simp
        rw [e]
        exact sub_le_self _ (mul_nonneg ha.le (sq_nonneg _))
      refine le_trans ?_ (mul_le_mul h1 h3 h4 (Real.exp_pos _).le)
      linear_combination h5
    rw [intervalIntegral.integral_sub (hinv.sub hcube) intervalIntegrable_const,
      intervalIntegral.integral_sub hinv hcube, hlog, intervalIntegral.integral_const,
      smul_eq_mul] at h
    have e : (a⁻¹ - 1) * a = 1 - a := by
      field_simp
    linarith
  have htail0 : 0 ≤ ∫ u in Ioi a⁻¹, Real.exp (-(a * u)) * uehlingWeight u :=
    integral_nonneg fun u => mul_nonneg (Real.exp_pos _).le (uehlingWeight_nonneg _)
  have htail : ∫ u in Ioi a⁻¹, Real.exp (-(a * u)) * uehlingWeight u ≤ 1 / 2 := by
    have hb : IntegrableOn (fun u => a * Real.exp (-a * u)) (Ioi a⁻¹) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) _).const_mul _
    have h : ∫ u in Ioi a⁻¹, Real.exp (-(a * u)) * uehlingWeight u
        ≤ ∫ u in Ioi a⁻¹, a * Real.exp (-a * u) := by
      refine setIntegral_mono_on (hi.mono_set (Ioi_subset_Ioi hA)) hb measurableSet_Ioi
        fun u (hu : a⁻¹ < u) => ?_
      have h1 : uehlingWeight u ≤ a := by
        refine (uehlingWeight_mem (hA.trans hu.le)).2.trans ?_
        exact inv_le_of_inv_le₀ ha hu.le
      rw [neg_mul, mul_comm a (Real.exp _)]
      exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos ha), neg_mul,
      mul_inv_cancel₀ ha.ne', neg_div_neg_eq, mul_div_cancel₀ _ ha.ne'] at h
    refine h.trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  rw [hsplit, abs_le]
  constructor <;> linarith

/-- **Close to the charge the correction grows logarithmically**:
`U(r)/log (1/(mr)) → 2α/3π` as `r → 0`. -/
theorem tendsto_uehlingFunction_div_log (α : ℝ) (hm : 0 < m) :
    Tendsto (fun r => uehlingFunction α m r / Real.log (1 / (m * r))) (𝓝[>] 0)
      (𝓝 (2 * α / (3 * π))) := by
  set L : ℝ → ℝ := fun r => Real.log (1 / (m * r)) with hL
  set J : ℝ → ℝ := fun r => ∫ u in Ioi (1 : ℝ), Real.exp (-(2 * m * r * u)) * uehlingWeight u
    with hJ
  have hLt : Tendsto L (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun r => m * r) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun r : ℝ => m * r) (𝓝 0) (𝓝 (m * 0)) := tendsto_id.const_mul m
        rw [mul_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        exact mul_pos hm hr
    refine (Real.tendsto_log_atTop.comp h1.inv_tendsto_nhdsGT_zero).congr fun r => ?_
    simp only [hL, one_div, Function.comp_apply, Pi.inv_apply]
  have hb : ∀ᶠ r in 𝓝[>] 0, ‖(J r - L r) / L r‖ ≤ (2 + Real.log 2) / L r := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 / (2 * m) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [h1, self_mem_nhdsWithin, hLt.eventually_gt_atTop 0] with r hr (hr0 : 0 < r) hL0
    have ha : 0 < 2 * m * r := by positivity
    have ha1 : 2 * m * r ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hr.le (by positivity : (0 : ℝ) ≤ 2 * m)
      rwa [mul_one_div_cancel (by positivity)] at this
    have h := abs_integral_exp_mul_uehlingWeight_sub_log ha ha1
    have e : Real.log (2 * m * r)⁻¹ = L r - Real.log 2 := by
      simp only [hL]
      rw [one_div, mul_assoc, mul_inv, Real.log_mul (by positivity) (by positivity),
        Real.log_inv 2]
      ring
    rw [e] at h
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hL0]
    refine div_le_div_of_nonneg_right ?_ hL0.le
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  have h0 : Tendsto (fun r => (J r - L r) / L r) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' hb (tendsto_const_nhds.div_atTop hLt)
  have h := (h0.const_add 1).const_mul (2 * α / (3 * π))
  rw [add_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hLt.eventually_gt_atTop 0] with r hr
  have e : 1 + (J r - L r) / L r = J r / L r := by
    rw [sub_div, div_self hr.ne']
    ring
  rw [e, uehlingFunction]
  simp only [hJ, hL]
  ring

end PhysicsMath.ParticlePhysics.VacuumPolarization

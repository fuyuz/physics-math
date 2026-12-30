module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Order.Monotone.Union
public import PhysicsMath.Mathematics.CoexistingMaxima
public import PhysicsMath.StatisticalMechanics.Fluids.KacModel
public import PhysicsMath.Thermodynamics.StateFunctions.Examples.VanDerWaals

/-!
# The transition between liquid and vapour in the model of Kac, Uhlenbeck and Hemmer

For the hard rods with an attraction of infinite range of `KacModel.lean` the free energy density
is `φ(ρ) = -T ρ (log ((1 - aρ)/ρ) + 1) - α ρ²`, and the pressure belonging to it is **van der
Waals' equation** `p = T ρ/(1 - aρ) - α ρ²`. Below the critical temperature `T_c = 8α/(27a)` there
is exactly one fugacity at which two densities, vapour and liquid, give the pressure of the model.
They have the same pressure and chemical potential, and Maxwell's rule of equal areas follows. At
this fugacity the slope of the limiting pressure jumps: a phase transition of first order. All
these statements are exact for the model.

Units with `k_B = 1`, `β = 1/T`.

## Physical assumptions
As in `KacModel.lean`.

## Main definitions
- `kacFreeEnergyDensity`, `kacPressure`
- `IsKacDensity`: a density in `(0, 1/a)` that attains `sup G`

## Main results
- `hasDerivAt_kacFreeEnergyDensity`, `kacPressure_eq_vdwPressure`: `ρ φ' - φ = p` is van der
  Waals' equation
- `existsUnique_isKacDensity`: for `T ≥ T_c` one density at every fugacity
- `existsUnique_coexistence`: for `T < T_c` two densities at exactly one fugacity
- `kacPressure_eq_of_coexistence`, `maxwell_rule`
- `hasDerivWithinAt_limit_pressure_left`, `hasDerivWithinAt_limit_pressure_right`: the jump of
  the slope

## Not covered
The critical exponents; the metastable states of the van der Waals isotherm.

## References
- M. Kac, G. E. Uhlenbeck, P. C. Hemmer, *On the van der Waals Theory of the Vapor-Liquid
  Equilibrium. I. Discussion of a One-Dimensional Model*, J. Math. Phys. **4**, 216 (1963)
- J. L. Lebowitz, O. Penrose, *Rigorous Treatment of the Van Der Waals-Maxwell Theory of the
  Liquid-Vapor Transition*, J. Math. Phys. **7**, 98 (1966)
-/

@[expose] public section

open Filter Real Set PhysicsMath.Mathematics PhysicsMath.Thermodynamics.StateFunctions
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.Fluids

variable {a α β T z ρ ρg ρl : ℝ}

/-- The **free energy density** `φ = -T ρ (log ((1 - aρ)/ρ) + 1) - α ρ²`, up to the term
`ρ T log λ` of the momenta, which is absorbed in the fugacity. -/
noncomputable def kacFreeEnergyDensity (a α T ρ : ℝ) : ℝ :=
  -(T * ρ * (log ((1 - a * ρ) / ρ) + 1)) - α * ρ ^ 2

/-- The pressure `T ρ/(1 - aρ) - α ρ²`. -/
noncomputable def kacPressure (a α T ρ : ℝ) : ℝ :=
  T * ρ / (1 - a * ρ) - α * ρ ^ 2

/-- The chemical potential `∂φ/∂ρ`. -/
noncomputable def kacChemicalPotential (a α T ρ : ℝ) : ℝ :=
  -(T * log ((1 - a * ρ) / ρ)) + T * a * ρ / (1 - a * ρ) - 2 * α * ρ

/-- A **density of the model** at the fugacity `z` and `β = 1/T`: it attains the supremum of
`G`, which is the limit of `(1/L) log Ξ_L`. -/
def IsKacDensity (a α β z ρ : ℝ) : Prop :=
  ρ ∈ Ioo 0 a⁻¹ ∧ IsMaxOn (kacFunctional a α β z) (Ioo 0 a⁻¹) ρ

private theorem one_sub_pos (ha : 0 < a) (h : ρ ∈ Ioo 0 a⁻¹) : 0 < 1 - a * ρ := by
  have := mul_lt_mul_of_pos_left h.2 ha
  rw [mul_inv_cancel₀ ha.ne'] at this
  linarith

/-! ### The equation of state -/

/-- `∂φ/∂ρ` is the chemical potential. -/
theorem hasDerivAt_kacFreeEnergyDensity (ha : 0 < a) (h : ρ ∈ Ioo 0 a⁻¹) :
    HasDerivAt (kacFreeEnergyDensity a α T) (kacChemicalPotential a α T ρ) ρ := by
  have h1 := one_sub_pos ha h
  have h0 := h.1.ne'
  have hq : HasDerivAt (fun r => (1 - a * r) / r)
      ((-(a * 1) * ρ - (1 - a * ρ) * 1) / ρ ^ 2) ρ :=
    (((hasDerivAt_id ρ).const_mul a).const_sub 1).div (hasDerivAt_id ρ) h0
  have h2 := hq.log (div_ne_zero h1.ne' h0)
  refine ((((hasDerivAt_id ρ).const_mul T).mul (h2.add_const 1)).neg.sub
    ((hasDerivAt_pow 2 ρ).const_mul α)).congr_deriv ?_
  simp only [kacChemicalPotential, id]
  have := h1.ne'
  push_cast
  field_simp
  ring

/-- **The pressure is `ρ ∂φ/∂ρ - φ`.** -/
theorem kacPressure_eq (ha : 0 < a) (h : ρ ∈ Ioo 0 a⁻¹) :
    ρ * kacChemicalPotential a α T ρ - kacFreeEnergyDensity a α T ρ = kacPressure a α T ρ := by
  have h1 : 1 - ρ * a ≠ 0 := by rw [mul_comm]; exact (one_sub_pos ha h).ne'
  unfold kacChemicalPotential kacFreeEnergyDensity kacPressure
  rw [mul_comm a ρ]
  field_simp
  ring

/-- **It is van der Waals' equation** of one mole with `R = 1`, at the volume `1/ρ` per
particle, with the covolume `a` and the attraction `α`. -/
theorem kacPressure_eq_vdwPressure (hρ : ρ ≠ 0) :
    kacPressure a α T ρ = vdwPressure 1 1 α a (T, ρ⁻¹) := by
  have h : ρ⁻¹ - a = (1 - a * ρ) / ρ := by field_simp
  simp only [kacPressure, vdwPressure, one_mul, one_pow, mul_one, inv_pow, div_inv_eq_mul, h,
    div_div_eq_mul_div]

/-- `G(ρ) = ρ log z - β φ(ρ)`. -/
theorem kacFunctional_eq (hβ : β ≠ 0) (a α z ρ : ℝ) :
    kacFunctional a α β z ρ = ρ * log z - β * kacFreeEnergyDensity a α β⁻¹ ρ := by
  unfold kacFunctional kacFreeEnergyDensity
  field_simp
  ring

/-! ### The maximizers of `G` -/

/-- `-G` without the term of the fugacity, continuous also at `ρ = 0`. -/
private noncomputable def kacPsi (a α β ρ : ℝ) : ℝ :=
  -(ρ * log (1 - a * ρ) + negMulLog ρ + ρ) - β * α * ρ ^ 2

private noncomputable def kacSlope (a α β ρ : ℝ) : ℝ :=
  log ρ - log (1 - a * ρ) + a * ρ / (1 - a * ρ) - 2 * β * α * ρ

private theorem kacFunctional_eq_tilt (ha : 0 < a) (h : ρ ∈ Ioo 0 a⁻¹) :
    kacFunctional a α β z ρ = log z * ρ - kacPsi a α β ρ := by
  rw [kacFunctional, kacPsi, log_div (one_sub_pos ha h).ne' h.1.ne', negMulLog_def]
  ring

private theorem isKacDensity_iff (ha : 0 < a) :
    IsKacDensity a α β z ρ ↔ IsTiltMaximizer a⁻¹ (kacPsi a α β) (log z) ρ := by
  refine and_congr_right fun h => ⟨fun hm t ht => ?_, fun hm t ht => ?_⟩
  · have := hm ht
    simp only [mem_ofPred_eq, kacFunctional_eq_tilt ha h, kacFunctional_eq_tilt ha ht] at this
    exact this
  · have := hm ht
    simp only [mem_ofPred_eq] at this ⊢
    rwa [kacFunctional_eq_tilt ha h, kacFunctional_eq_tilt ha ht]

private theorem sSup_kacFunctional_eq (ha : 0 < a) :
    sSup (kacFunctional a α β z '' Ioo 0 a⁻¹) = tiltMax a⁻¹ (kacPsi a α β) (log z) := by
  rw [tiltMax]
  exact congrArg sSup (image_congr fun t ht => kacFunctional_eq_tilt ha ht)

private theorem hasDerivAt_kacPsi (ha : 0 < a) (h : ρ ∈ Ioo 0 a⁻¹) :
    HasDerivAt (kacPsi a α β) (kacSlope a α β ρ) ρ := by
  have h1 := (one_sub_pos ha h).ne'
  have h0 := h.1.ne'
  have h2 := (((hasDerivAt_id ρ).const_mul a).const_sub 1).log h1
  refine (((((hasDerivAt_id ρ).mul h2).add (hasDerivAt_negMulLog h0)).add
    (hasDerivAt_id ρ)).neg.sub ((hasDerivAt_pow 2 ρ).const_mul (β * α))).congr_deriv ?_
  simp only [kacSlope, id]
  push_cast
  field_simp
  ring

private theorem continuousAt_kacSlope (ha : 0 < a) (h : ρ ∈ Ioo 0 a⁻¹) :
    ContinuousAt (kacSlope a α β) ρ := by
  have h1 := (one_sub_pos ha h).ne'
  have h0 := h.1.ne'
  unfold kacSlope
  fun_prop (disch := assumption)

private theorem isSteepAtEnds_kac (ha : 0 < a) (α β : ℝ) :
    IsSteepAtEnds a⁻¹ (kacPsi a α β) (kacSlope a α β) where
  pos := inv_pos.2 ha
  continuousOn ρ hρ := by
    have h1 : 1 - a * ρ ≠ 0 := by
      have := mul_lt_mul_of_pos_left hρ.2 ha
      rw [mul_inv_cancel₀ ha.ne'] at this
      exact (sub_pos.2 this).ne'
    have h2 : ContinuousAt (fun r : ℝ => log (1 - a * r)) ρ :=
      ContinuousAt.log (by fun_prop) h1
    have h3 : ContinuousAt negMulLog ρ := continuous_negMulLog.continuousAt
    refine ContinuousAt.continuousWithinAt ?_
    unfold kacPsi
    fun_prop
  hasDerivAt _ h := hasDerivAt_kacPsi ha h
  continuousOn_deriv _ h := (continuousAt_kacSlope ha h).continuousWithinAt
  tendsto_zero := by
    have h1 : ContinuousAt (fun r => -log (1 - a * r) + a * r / (1 - a * r) - 2 * β * α * r) 0 := by
      have h2 : (1 : ℝ) - a * 0 ≠ 0 := by simp
      fun_prop (disch := assumption)
    have h3 := tendsto_log_nhdsGT_zero.atBot_add (h1.tendsto.mono_left nhdsWithin_le_nhds)
    refine h3.congr fun r => ?_
    rw [kacSlope]
    ring
  tendsto_top := by
    have h1 : Tendsto (fun r => 1 - a * r) (𝓝[<] a⁻¹) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun r => 1 - a * r) (𝓝 a⁻¹) (𝓝 (1 - a * a⁻¹)) :=
          Continuous.tendsto (by fun_prop) _
        rw [mul_inv_cancel₀ ha.ne', sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · refine eventually_nhdsWithin_of_forall fun r (hr : r < a⁻¹) => ?_
        have := mul_lt_mul_of_pos_left hr ha
        rw [mul_inv_cancel₀ ha.ne'] at this
        exact mem_Ioi.2 (sub_pos.2 this)
    have h2 : Tendsto (fun r => -log (1 - a * r)) (𝓝[<] a⁻¹) atTop :=
      tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp h1)
    have h3 : Tendsto (fun r => a * r / (1 - a * r)) (𝓝[<] a⁻¹) atTop := by
      have h4 : Tendsto (fun r => a * r) (𝓝[<] a⁻¹) (𝓝 1) := by
        have : Tendsto (fun r => a * r) (𝓝 a⁻¹) (𝓝 (a * a⁻¹)) :=
          Continuous.tendsto (by fun_prop) _
        rw [mul_inv_cancel₀ ha.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact h4.pos_mul_atTop one_pos h1.inv_tendsto_nhdsGT_zero
    have h5 : ContinuousAt (fun r => log r - 2 * β * α * r) a⁻¹ := by
      have := (inv_pos.2 ha).ne'
      fun_prop (disch := assumption)
    refine ((h5.tendsto.mono_left nhdsWithin_le_nhds).add_atTop
      (h2.atTop_add_atTop h3)).congr fun r => ?_
    rw [kacSlope]
    ring

/-- `m(ρ) = ρ (1 - aρ)²`, with `∂² (-G)/∂ρ² = 1/m - 2βα`. -/
private def spread (a ρ : ℝ) : ℝ := ρ * (1 - a * ρ) ^ 2

private theorem hasDerivAt_kacSlope (ha : 0 < a) (h : ρ ∈ Ioo 0 a⁻¹) :
    HasDerivAt (kacSlope a α β) ((spread a ρ)⁻¹ - 2 * β * α) ρ := by
  have h1 := (one_sub_pos ha h).ne'
  have h0 := h.1.ne'
  have h2 := ((hasDerivAt_id ρ).const_mul a).const_sub 1
  refine ((((hasDerivAt_log h0).sub (h2.log h1)).add
    (((hasDerivAt_id ρ).const_mul a).div h2 h1)).sub
    ((hasDerivAt_id ρ).const_mul (2 * β * α))).congr_deriv ?_
  have h3 : 1 - ρ * a ≠ 0 := by rwa [mul_comm]
  simp only [spread, id]
  rw [mul_comm a ρ]
  field_simp
  ring

private theorem hasDerivAt_spread (a ρ : ℝ) :
    HasDerivAt (spread a) ((1 - a * ρ) * (1 - 3 * a * ρ)) ρ := by
  refine ((hasDerivAt_id ρ).mul ((((hasDerivAt_id ρ).const_mul a).const_sub 1).pow 2)).congr_deriv
    ?_
  simp only [id, Pi.pow_apply]
  push_cast
  ring

private theorem third_lt_inv (ha : 0 < a) : (3 * a)⁻¹ < a⁻¹ :=
  inv_strictAnti₀ ha (by linarith)

private theorem strictMonoOn_spread (ha : 0 < a) : StrictMonoOn (spread a) (Icc 0 (3 * a)⁻¹) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun r _ => (hasDerivAt_spread a r).continuousAt.continuousWithinAt) fun r hr => ?_
  rw [interior_Icc] at hr
  rw [(hasDerivAt_spread a r).deriv]
  have h1 := mul_lt_mul_of_pos_left hr.2 (show 0 < 3 * a by positivity)
  rw [mul_inv_cancel₀ (by positivity)] at h1
  exact mul_pos (by nlinarith [mul_pos ha hr.1]) (by linarith)

private theorem strictAntiOn_spread (ha : 0 < a) : StrictAntiOn (spread a) (Icc (3 * a)⁻¹ a⁻¹) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun r _ => (hasDerivAt_spread a r).continuousAt.continuousWithinAt) fun r hr => ?_
  rw [interior_Icc] at hr
  rw [(hasDerivAt_spread a r).deriv]
  have h1 := mul_lt_mul_of_pos_left hr.1 (show 0 < 3 * a by positivity)
  have h2 := mul_lt_mul_of_pos_left hr.2 ha
  rw [mul_inv_cancel₀ (by positivity)] at h1
  rw [mul_inv_cancel₀ ha.ne'] at h2
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

private theorem spread_third (ha : 0 < a) : spread a (3 * a)⁻¹ = 4 / (27 * a) := by
  unfold spread
  field_simp
  ring

private theorem spread_pos (ha : 0 < a) (h : ρ ∈ Ioo 0 a⁻¹) : 0 < spread a ρ :=
  mul_pos h.1 (pow_pos (one_sub_pos ha h) 2)

/-- The slope increases where `2βα m < 1`. -/
private theorem strictMonoOn_kacSlope (ha : 0 < a) {D : Set ℝ} (hD : Convex ℝ D)
    (hsub : D ⊆ Ioo 0 a⁻¹) (h : ∀ r ∈ interior D, 2 * β * α * spread a r < 1) :
    StrictMonoOn (kacSlope a α β) D := by
  refine strictMonoOn_of_deriv_pos hD
    (fun r hr => (continuousAt_kacSlope ha (hsub hr)).continuousWithinAt) fun r hr => ?_
  have hr' := hsub (interior_subset hr)
  rw [(hasDerivAt_kacSlope ha hr').deriv, sub_pos, inv_eq_one_div,
    lt_div_iff₀ (spread_pos ha hr')]
  exact h r hr

private theorem strictMonoOn_kacSlope_above (ha : 0 < a) (hβ : 0 < β)
    (hc : β * α * 8 ≤ 27 * a) : StrictMonoOn (kacSlope a α β) (Ioo 0 a⁻¹) := by
  rcases le_or_gt α 0 with hα | hα
  · refine strictMonoOn_kacSlope ha (convex_Ioo _ _) subset_rfl fun r hr => ?_
    rw [interior_Ioo] at hr
    exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) hα) (spread_pos ha hr).le).trans_lt one_pos
  have h3 : 0 < (3 * a)⁻¹ := by positivity
  have hlt := third_lt_inv ha
  have key : ∀ r, spread a r < spread a (3 * a)⁻¹ → 2 * β * α * spread a r < 1 := by
    intro r hr
    rw [spread_third ha] at hr
    have h1 := mul_lt_mul_of_pos_left hr (show 0 < 2 * β * α by positivity)
    refine h1.trans_le ?_
    rw [mul_div_assoc', div_le_one (by positivity)]
    linarith
  have hleft : StrictMonoOn (kacSlope a α β) (Ioc 0 (3 * a)⁻¹) := by
    refine strictMonoOn_kacSlope ha (convex_Ioc _ _) (fun r hr => ⟨hr.1, hr.2.trans_lt hlt⟩)
      fun r hr => key r ?_
    rw [interior_Ioc] at hr
    exact strictMonoOn_spread ha ⟨hr.1.le, hr.2.le⟩ (right_mem_Icc.2 h3.le) hr.2
  have hright : StrictMonoOn (kacSlope a α β) (Ico (3 * a)⁻¹ a⁻¹) := by
    refine strictMonoOn_kacSlope ha (convex_Ico _ _) (fun r hr => ⟨h3.trans_le hr.1, hr.2⟩)
      fun r hr => key r ?_
    rw [interior_Ico] at hr
    exact strictAntiOn_spread ha (left_mem_Icc.2 hlt.le) ⟨hr.1.le, hr.2.le⟩ hr.1
  have h := StrictMonoOn.union hleft hright (isGreatest_Ioc h3) (isLeast_Ico hlt)
  rwa [Ioc_union_Ico_eq_Ioo h3 hlt] at h

/-- Below the critical temperature the slope increases, decreases and increases again. -/
private theorem exists_hasOneConcavePart (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (hc : 27 * a < β * α * 8) :
    ∃ r₁ r₂, HasOneConcavePart a⁻¹ r₁ r₂ (kacSlope a α β) := by
  have h3 : 0 < (3 * a)⁻¹ := by positivity
  have hlt := third_lt_inv ha
  set k := (2 * β * α)⁻¹ with hk
  have h2 : 0 < 2 * β * α := by positivity
  have hk0 : 0 < k := inv_pos.2 h2
  have hk1 : k < spread a (3 * a)⁻¹ := by
    rw [spread_third ha, hk, inv_eq_one_div, div_lt_div_iff₀ h2 (by positivity)]
    linarith
  have hcont : Continuous (spread a) :=
    continuous_iff_continuousAt.2 fun r => (hasDerivAt_spread a r).continuousAt
  have h0 : spread a 0 = 0 := by simp [spread]
  have h1 : spread a a⁻¹ = 0 := by
    rw [spread, mul_inv_cancel₀ ha.ne', sub_self, zero_pow two_ne_zero, mul_zero]
  obtain ⟨r₁, hr₁, e₁⟩ := intermediate_value_Ioo h3.le hcont.continuousOn
    (show k ∈ Ioo (spread a 0) (spread a (3 * a)⁻¹) by rw [h0]; exact ⟨hk0, hk1⟩)
  obtain ⟨r₂, hr₂, e₂⟩ := intermediate_value_Ioo' hlt.le hcont.continuousOn
    (show k ∈ Ioo (spread a a⁻¹) (spread a (3 * a)⁻¹) by rw [h1]; exact ⟨hk0, hk1⟩)
  have h12 : r₁ < r₂ := hr₁.2.trans hr₂.1
  have key : ∀ r, spread a r < k → 2 * β * α * spread a r < 1 := fun r hr => by
    have := mul_lt_mul_of_pos_left hr h2
    rwa [hk, mul_inv_cancel₀ h2.ne'] at this
  refine ⟨r₁, r₂, hr₁.1, h12, hr₂.2, ?_, ?_, ?_⟩
  · refine strictMonoOn_kacSlope ha (convex_Ioc _ _)
      (fun r hr => ⟨hr.1, hr.2.trans_lt (hr₁.2.trans hlt)⟩) fun r hr => key r ?_
    rw [interior_Ioc] at hr
    rw [← e₁]
    exact strictMonoOn_spread ha ⟨hr.1.le, (hr.2.trans hr₁.2).le⟩ (Ioo_subset_Icc_self hr₁) hr.2
  · have hsub : Icc r₁ r₂ ⊆ Ioo 0 a⁻¹ := fun r hr =>
      ⟨hr₁.1.trans_le hr.1, hr.2.trans_lt hr₂.2⟩
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun r hr => (continuousAt_kacSlope ha (hsub hr)).continuousWithinAt) fun r hr => ?_
    have hr' := hsub (interior_subset hr)
    rw [interior_Icc] at hr
    rw [(hasDerivAt_kacSlope ha hr').deriv, sub_neg, inv_eq_one_div,
      div_lt_iff₀ (spread_pos ha hr')]
    have hkr : k < spread a r := by
      rcases le_or_gt r (3 * a)⁻¹ with h | h
      · rw [← e₁]
        exact strictMonoOn_spread ha (Ioo_subset_Icc_self hr₁) ⟨hr'.1.le, h⟩ hr.1
      · rw [← e₂]
        exact strictAntiOn_spread ha ⟨h.le, hr'.2.le⟩ (Ioo_subset_Icc_self hr₂) hr.2
    have := mul_lt_mul_of_pos_left hkr h2
    rwa [hk, mul_inv_cancel₀ h2.ne'] at this
  · refine strictMonoOn_kacSlope ha (convex_Ico _ _)
      (fun r hr => ⟨(hr₁.1.trans h12).trans_le hr.1, hr.2⟩) fun r hr => key r ?_
    rw [interior_Ico] at hr
    rw [← e₂]
    exact strictAntiOn_spread ha (Ioo_subset_Icc_self hr₂) ⟨(hr₂.1.trans hr.1).le, hr.2.le⟩ hr.1

/-! ### The phase transition -/

private theorem le_critical_iff (ha : 0 < a) (hT : 0 < T) :
    8 * α / (27 * a) ≤ T ↔ T⁻¹ * α * 8 ≤ 27 * a := by
  have h : T⁻¹ * α * 8 = 8 * α / T := by ring
  rw [h, div_le_iff₀ (by positivity : 0 < 27 * a), div_le_iff₀ hT, mul_comm T]

/-- **Above the critical temperature** `T_c = 8α/(27a)` there is exactly one density at every
fugacity. -/
theorem existsUnique_isKacDensity (ha : 0 < a) (hT : 0 < T)
    (hc : 8 * α / (27 * a) ≤ T) (z : ℝ) : ∃! ρ, IsKacDensity a α T⁻¹ z ρ := by
  simp only [isKacDensity_iff ha]
  exact existsUnique_isTiltMaximizer (isSteepAtEnds_kac ha α T⁻¹)
    (strictMonoOn_kacSlope_above ha (inv_pos.2 hT) ((le_critical_iff ha hT).1 hc)) _

/-- Below a positive critical temperature there is an attraction. -/
private theorem exists_concave_of_lt (ha : 0 < a) (hT : 0 < T) (hc : T < 8 * α / (27 * a)) :
    ∃ r₁ r₂, HasOneConcavePart a⁻¹ r₁ r₂ (kacSlope a α T⁻¹) := by
  have hα : 0 < α := by
    have := (lt_div_iff₀ (by positivity : 0 < 27 * a)).1 hc
    nlinarith [mul_pos hT ha]
  exact exists_hasOneConcavePart ha hα (inv_pos.2 hT)
    (not_le.1 (mt (le_critical_iff ha hT).2 hc.not_ge))

/-- **Below the critical temperature** there is exactly one fugacity with two densities,
`ρ_g < ρ_l`: vapour and liquid coexist. -/
theorem existsUnique_coexistence (ha : 0 < a) (hT : 0 < T)
    (hc : T < 8 * α / (27 * a)) :
    ∃! z, 0 < z ∧ ∃ ρg ρl, ρg < ρl ∧ IsKacDensity a α T⁻¹ z ρg ∧ IsKacDensity a α T⁻¹ z ρl := by
  obtain ⟨r₁, r₂, hd⟩ := exists_concave_of_lt ha hT hc
  obtain ⟨h, ⟨x, y, hxy, hx, hy⟩, huniq⟩ :=
    existsUnique_two_maximizers (isSteepAtEnds_kac ha α T⁻¹) hd
  refine ⟨exp h, ⟨exp_pos _, x, y, hxy, ?_, ?_⟩, ?_⟩
  · rwa [isKacDensity_iff ha, log_exp]
  · rwa [isKacDensity_iff ha, log_exp]
  · rintro z ⟨hz, x', y', hxy', hx', hy'⟩
    rw [← exp_log hz, huniq (log z) ⟨x', y', hxy', (isKacDensity_iff ha).1 hx',
      (isKacDensity_iff ha).1 hy'⟩]

/-- At the coexistence fugacity there are only these two densities. -/
theorem eq_or_eq_of_coexistence (ha : 0 < a) (hT : 0 < T)
    (hc : T < 8 * α / (27 * a)) (hg : IsKacDensity a α T⁻¹ z ρg)
    (hl : IsKacDensity a α T⁻¹ z ρl) (h : ρg < ρl) (hρ : IsKacDensity a α T⁻¹ z ρ) :
    ρ = ρg ∨ ρ = ρl := by
  obtain ⟨r₁, r₂, hd⟩ := exists_concave_of_lt ha hT hc
  rw [isKacDensity_iff ha] at hg hl hρ
  exact eq_or_eq_of_isTiltMaximizer (isSteepAtEnds_kac ha α T⁻¹) hd hg hl h hρ

/-- At a density of the model the chemical potential is `T log z`. -/
theorem kacChemicalPotential_eq (ha : 0 < a) (hT : 0 < T) (h : IsKacDensity a α T⁻¹ z ρ) :
    kacChemicalPotential a α T ρ = T * log z := by
  have h1 := deriv_eq_of_isTiltMaximizer (isSteepAtEnds_kac ha α T⁻¹) ((isKacDensity_iff ha).1 h)
  have h2 := (one_sub_pos ha h.1).ne'
  have hT' := hT.ne'
  rw [← h1, kacChemicalPotential, kacSlope, log_div h2 h.1.1.ne']
  field_simp
  ring

/-- At a density of the model the pressure is `T sup G`: it is the pressure of the model. -/
theorem kacPressure_eq_sSup (ha : 0 < a) (hT : 0 < T) (h : IsKacDensity a α T⁻¹ z ρ) :
    kacPressure a α T ρ = T * sSup (kacFunctional a α T⁻¹ z '' Ioo 0 a⁻¹) := by
  have h1 : IsGreatest (kacFunctional a α T⁻¹ z '' Ioo 0 a⁻¹) (kacFunctional a α T⁻¹ z ρ) :=
    ⟨mem_image_of_mem _ h.1, forall_mem_image.2 fun _ ht => h.2 ht⟩
  have hT' := hT.ne'
  rw [h1.csSup_eq, kacFunctional_eq (inv_ne_zero hT'), inv_inv, ← kacPressure_eq ha h.1,
    kacChemicalPotential_eq ha hT h]
  field_simp

/-- **Coexisting phases have the same pressure** (and the same chemical potential,
`kacChemicalPotential_eq`). -/
theorem kacPressure_eq_of_coexistence (ha : 0 < a) (hT : 0 < T)
    (hg : IsKacDensity a α T⁻¹ z ρg) (hl : IsKacDensity a α T⁻¹ z ρl) :
    kacPressure a α T ρg = kacPressure a α T ρl := by
  rw [kacPressure_eq_sSup ha hT hg, kacPressure_eq_sSup ha hT hl]

/-- **Maxwell's rule of equal areas**: along the isotherm `p(ℓ) = T/(ℓ - a) - α/ℓ²` of the length
`ℓ = 1/ρ` per particle, `∫_{ℓ_l}^{ℓ_g} p dℓ = p_co (ℓ_g - ℓ_l)`. -/
theorem maxwell_rule (ha : 0 < a) (hT : 0 < T) (hg : IsKacDensity a α T⁻¹ z ρg)
    (hl : IsKacDensity a α T⁻¹ z ρl) (h : ρg < ρl) :
    ∫ ℓ in ρl⁻¹..ρg⁻¹, (T / (ℓ - a) - α / ℓ ^ 2) = kacPressure a α T ρg * (ρg⁻¹ - ρl⁻¹) := by
  have hρg := hg.1.1
  have hρl := hl.1.1
  have hle : ρl⁻¹ ≤ ρg⁻¹ := inv_anti₀ hρg h.le
  have hal : a < ρl⁻¹ := by
    have := inv_strictAnti₀ hρl hl.1.2
    rwa [inv_inv] at this
  have hd : ∀ ℓ ∈ uIcc ρl⁻¹ ρg⁻¹, HasDerivAt (fun ℓ => T * log (ℓ - a) + α * ℓ⁻¹)
      (T / (ℓ - a) - α / ℓ ^ 2) ℓ := by
    intro ℓ hℓ
    rw [uIcc_of_le hle] at hℓ
    have h1 : 0 < ℓ - a := sub_pos.2 (hal.trans_le hℓ.1)
    have h2 : ℓ ≠ 0 := (ha.trans (hal.trans_le hℓ.1)).ne'
    refine (((((hasDerivAt_id ℓ).sub_const a).log h1.ne').const_mul T).add
      ((hasDerivAt_inv h2).const_mul α)).congr_deriv ?_
    simp only [id]
    ring
  have hc : ContinuousOn (fun ℓ => T / (ℓ - a) - α / ℓ ^ 2) (uIcc ρl⁻¹ ρg⁻¹) := by
    rw [uIcc_of_le hle]
    intro ℓ hℓ
    have h1 : ℓ - a ≠ 0 := (sub_pos.2 (hal.trans_le hℓ.1)).ne'
    have h2 : ℓ ^ 2 ≠ 0 := pow_ne_zero 2 (ha.trans (hal.trans_le hℓ.1)).ne'
    refine ContinuousAt.continuousWithinAt ?_
    fun_prop (disch := assumption)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  -- at both densities `p ℓ + F(ℓ) = T log z`
  have key : ∀ ρ, IsKacDensity a α T⁻¹ z ρ →
      kacPressure a α T ρg * ρ⁻¹
        = T * log z + T * log (ρ⁻¹ - a) + T + α * ρ := by
    intro ρ hρ
    have h1 : ρ⁻¹ - a = (1 - a * ρ) / ρ := by
      have := hρ.1.1.ne'
      field_simp
    have h2 : kacPressure a α T ρg = kacPressure a α T ρ :=
      kacPressure_eq_of_coexistence ha hT hg hρ
    rw [h2, ← kacPressure_eq ha hρ.1, kacChemicalPotential_eq ha hT hρ, kacFreeEnergyDensity, h1]
    have := hρ.1.1.ne'
    field_simp
    ring
  have h1 := key ρg hg
  have h2 := key ρl hl
  rw [inv_inv, inv_inv, mul_sub, h1, h2]
  ring

/-! ### The jump of the slope of the pressure -/

/-- The limit of `(1/L) log Ξ_L`, as a function of `log z`. -/
noncomputable def kacLimitPressure (a α β h : ℝ) : ℝ :=
  sSup (kacFunctional a α β (exp h) '' Ioo 0 a⁻¹)

/-- `kacLimitPressure` is the limit of `(1/L) log Ξ_L`. -/
theorem tendsto_log_kacPartitionSum_div_exp (ha : 0 < a) (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : ℝ) :
    Tendsto (fun L => log (kacPartitionSum a α β (exp h) L) / L) atTop
      (𝓝 (kacLimitPressure a α β h)) :=
  tendsto_log_kacPartitionSum_div ha hα hβ (exp_pos h)

private theorem kacLimitPressure_eq (ha : 0 < a) (α β : ℝ) :
    kacLimitPressure a α β = tiltMax a⁻¹ (kacPsi a α β) := by
  funext h
  rw [kacLimitPressure, sSup_kacFunctional_eq ha, log_exp]

/-- **The slope of the pressure from the right** at the coexistence point is the density of the
liquid. -/
theorem hasDerivWithinAt_limit_pressure_right (ha : 0 < a) (hT : 0 < T)
    (hc : T < 8 * α / (27 * a)) (hg : IsKacDensity a α T⁻¹ z ρg)
    (hl : IsKacDensity a α T⁻¹ z ρl) (h : ρg < ρl) :
    HasDerivWithinAt (kacLimitPressure a α T⁻¹) ρl (Ici (log z)) (log z) := by
  obtain ⟨r₁, r₂, hd⟩ := exists_concave_of_lt ha hT hc
  have hs := isSteepAtEnds_kac ha α T⁻¹
  rw [isKacDensity_iff ha] at hg hl
  have hr : r₂ < ρl := by
    rcases isTiltMaximizer_lt_or_lt hs hd hl with h1 | h1
    · have := hd.mono_left ⟨hg.1.1, (h.trans h1).le⟩ ⟨hl.1.1, h1.le⟩ h
      rw [deriv_eq_of_isTiltMaximizer hs hg, deriv_eq_of_isTiltMaximizer hs hl] at this
      exact (lt_irrefl _ this).elim
    · exact h1
  rw [kacLimitPressure_eq ha]
  exact hasDerivWithinAt_tiltMax_Ici hs hd.mono_right hl hr

/-- **The slope of the pressure from the left** at the coexistence point is the density of the
vapour. -/
theorem hasDerivWithinAt_limit_pressure_left (ha : 0 < a) (hT : 0 < T)
    (hc : T < 8 * α / (27 * a)) (hg : IsKacDensity a α T⁻¹ z ρg)
    (hl : IsKacDensity a α T⁻¹ z ρl) (h : ρg < ρl) :
    HasDerivWithinAt (kacLimitPressure a α T⁻¹) ρg (Iic (log z)) (log z) := by
  obtain ⟨r₁, r₂, hd⟩ := exists_concave_of_lt ha hT hc
  have hs := isSteepAtEnds_kac ha α T⁻¹
  rw [isKacDensity_iff ha] at hg hl
  have hr : ρg < r₁ := by
    rcases isTiltMaximizer_lt_or_lt hs hd hg with h1 | h1
    · exact h1
    · have := hd.mono_right ⟨h1.le, hg.1.2⟩ ⟨(h1.trans h).le, hl.1.2⟩ h
      rw [deriv_eq_of_isTiltMaximizer hs hg, deriv_eq_of_isTiltMaximizer hs hl] at this
      exact (lt_irrefl _ this).elim
  rw [kacLimitPressure_eq ha]
  exact hasDerivWithinAt_tiltMax_Iic hs hd.mono_left hg hr

end PhysicsMath.StatisticalMechanics.Fluids

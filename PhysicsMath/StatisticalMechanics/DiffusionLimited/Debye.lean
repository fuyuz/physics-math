module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Particles that diffuse to a sphere in a force field: Debye

Particles with the density `c₀` far away diffuse in a spherical potential `U(r)` towards a sphere
of the radius `a`. In a stationary state the flux `4πr² D (c' + c U')` into the sphere is the
same through every sphere. For an absorbing sphere the rate is
`k = 4πD c₀ / ∫_a^∞ e^{U(r)} r^{-2} dr` (Debye). For a partially absorbing one (Collins and
Kimball) the resistances add, `c₀/k = e^{U(a)}/k_a + (1/4πD) ∫_a^∞ e^U r^{-2}`.

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **Diffusion with drift** of particles that do not act on each other, `D` and the potential `U`
  (in units of `T`) given; spherical symmetry and a stationary state.
- **The sphere absorbs** every particle that touches it (`c(a) = 0`), an **input**; or it takes them
  with the rate `k_a c(a)`.

## Main definitions
- `IsRadialProfile`

## Main results
- `IsRadialProfile.mul_exp_sub_eq`: the first integral
- `IsRadialProfile.concentration_eq`, `IsRadialProfile.rate_mul_eq`: **the rates add**
- `IsRadialProfile.rate_eq_of_absorbing`: **Debye's rate**
- `isRadialProfile_debyeProfile`: existence
- `IsRadialProfile.rate_coulomb`: **Coulomb's potential**
- `IsRadialProfile.smoluchowski_le_rate`, `IsRadialProfile.rate_le_smoluchowski`: attraction
  makes the rate larger, repulsion smaller

## References
- P. Debye, *Reaction Rates in Ionic Solutions*, Trans. Electrochem. Soc. **82**, 265 (1942),
  doi 10.1149/1.3071413
- F. C. Collins, G. E. Kimball, *Diffusion-controlled reaction rates*, J. Colloid Sci. **4**, 425
  (1949), doi 10.1016/0095-8522(49)90023-9
-/

@[expose] public section

open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.DiffusionLimited

variable {D a c₀ k ka rc r : ℝ} {U U' c c' : ℝ → ℝ}

/-- **A stationary spherical density** outside the sphere of the radius `a`, in the potential `U`:
the flux `4πr² D (c' + c U')` towards the centre is `k` through every sphere, and the density
tends to `c₀` far away. -/
structure IsRadialProfile (D a c₀ k : ℝ) (U U' c c' : ℝ → ℝ) : Prop where
  continuousOn_potential : ContinuousOn U (Ici a)
  continuousOn_density : ContinuousOn c (Ici a)
  hasDerivAt_potential : ∀ r ∈ Ioi a, HasDerivAt U (U' r) r
  hasDerivAt_density : ∀ r ∈ Ioi a, HasDerivAt c (c' r) r
  flux : ∀ r ∈ Ioi a, 4 * π * r ^ 2 * D * (c' r + c r * U' r) = k
  potential_far : Tendsto U atTop (𝓝 0)
  far : Tendsto c atTop (𝓝 c₀)

/-- The weight `e^{U(r)} / r²`. -/
noncomputable def sinkWeight (U : ℝ → ℝ) (r : ℝ) : ℝ := exp (U r) / r ^ 2

/-- The weight is continuous outside the sphere. -/
theorem continuousOn_sinkWeight (ha : 0 < a) (hU : ContinuousOn U (Ici a)) :
    ContinuousOn (sinkWeight U) (Ici a) :=
  hU.rexp.div (continuousOn_id.pow 2) fun _ hx => pow_ne_zero 2 (ha.trans_le hx).ne'

/-- The weight can be integrated up to infinity if the potential vanishes there. -/
theorem integrableOn_sinkWeight (ha : 0 < a) (hU : ContinuousOn U (Ici a))
    (h0 : Tendsto U atTop (𝓝 0)) : IntegrableOn (sinkWeight U) (Ioi a) := by
  have hloc : LocallyIntegrableOn (sinkWeight U) (Ici a) :=
    (continuousOn_sinkWeight ha hU).locallyIntegrableOn measurableSet_Ici
  have hO : sinkWeight U =O[atTop] fun r : ℝ => r ^ (-2 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (exp 1) ?_
    filter_upwards [h0.eventually_le_const zero_lt_one, eventually_gt_atTop 0] with r hr hr0
    rw [sinkWeight, rpow_neg hr0.le, rpow_two, norm_div, norm_inv, norm_of_nonneg (exp_pos _).le,
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.2 hr) (inv_nonneg.2 (norm_nonneg _))
  have h := hloc.integrableOn_of_isBigO_atTop hO
    ⟨Ioi 1, Ioi_mem_atTop 1, integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos⟩
  exact h.mono_set Ioi_subset_Ici_self

/-- The integral of the weight is positive. -/
theorem integral_sinkWeight_pos (ha : 0 < a) (hU : ContinuousOn U (Ici a))
    (h0 : Tendsto U atTop (𝓝 0)) : 0 < ∫ r in Ioi a, sinkWeight U r := by
  have hpos : ∀ r ∈ Ioi a, 0 < sinkWeight U r := fun r hr =>
    div_pos (exp_pos _) (pow_pos (ha.trans hr) 2)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => (hpos r hr).le)
    (integrableOn_sinkWeight ha hU h0),
    inter_eq_right.2 (fun r hr => Function.mem_support.2 (hpos r hr).ne'), volume_Ioi]
  exact ENNReal.zero_lt_top

/-- **The first integral**: `c e^U` grows by `(k/4πD) ∫ e^U r^{-2}`. -/
theorem IsRadialProfile.mul_exp_sub_eq (h : IsRadialProfile D a c₀ k U U' c c') (ha : 0 < a)
    (hD : D ≠ 0) (hr : a ≤ r) :
    c r * exp (U r) - c a * exp (U a) = k / (4 * π * D) * ∫ s in a..r, sinkWeight U s := by
  have hsub : Icc a r ⊆ Ici a := Icc_subset_Ici_self
  have hd : ∀ s ∈ Ioo a r, HasDerivAt (fun s => c s * exp (U s))
      (k / (4 * π * D) * sinkWeight U s) s := fun s hs => by
    refine ((h.hasDerivAt_density s hs.1).mul
      (h.hasDerivAt_potential s hs.1).exp).congr_deriv ?_
    have hs0 : s ≠ 0 := (ha.trans hs.1).ne'
    have := pi_ne_zero
    rw [← h.flux s hs.1, sinkWeight]
    field_simp
  have hi : IntervalIntegrable (fun s => k / (4 * π * D) * sinkWeight U s) volume a r :=
    (continuousOn_const.mul ((continuousOn_sinkWeight ha h.continuousOn_potential).mono
      hsub)).intervalIntegrable_of_Icc hr
  have e := integral_eq_sub_of_hasDerivAt_of_le hr
    ((h.continuousOn_density.mono hsub).mul (h.continuousOn_potential.mono hsub).rexp) hd hi
  rw [intervalIntegral.integral_const_mul] at e
  simp only [Pi.mul_apply] at e
  exact e.symm

/-- The density far away from the density at the surface and the flux:
`c₀ = c(a) e^{U(a)} + (k/4πD) ∫_a^∞ e^U r^{-2}`. -/
theorem IsRadialProfile.concentration_eq (h : IsRadialProfile D a c₀ k U U' c c') (ha : 0 < a)
    (hD : D ≠ 0) :
    c₀ = c a * exp (U a) + k / (4 * π * D) * ∫ s in Ioi a, sinkWeight U s := by
  have h1 : Tendsto (fun r => c r * exp (U r)) atTop (𝓝 (c₀ * exp 0)) :=
    h.far.mul h.potential_far.rexp
  have h2 : Tendsto (fun r => c a * exp (U a)
      + k / (4 * π * D) * ∫ s in a..r, sinkWeight U s) atTop
      (𝓝 (c a * exp (U a) + k / (4 * π * D) * ∫ s in Ioi a, sinkWeight U s)) :=
    ((intervalIntegral_tendsto_integral_Ioi a
      (integrableOn_sinkWeight ha h.continuousOn_potential h.potential_far)
      tendsto_id).const_mul _).const_add _
  rw [exp_zero, mul_one] at h1
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_ge_atTop a] with r hr
  rw [← h.mul_exp_sub_eq ha hD hr]
  ring

/-- **The rates add like resistances** (Collins and Kimball): for a sphere that takes particles
with the rate `k = k_a c(a)`, `c₀ / k = e^{U(a)} / k_a + (1/4πD) ∫_a^∞ e^U r^{-2}`. -/
theorem IsRadialProfile.rate_mul_eq (h : IsRadialProfile D a c₀ k U U' c c') (ha : 0 < a)
    (hD : D ≠ 0) (hka : ka ≠ 0) (hk : k ≠ 0) (hb : k = ka * c a) :
    c₀ / k = exp (U a) / ka + (∫ s in Ioi a, sinkWeight U s) / (4 * π * D) := by
  have e : c a = k / ka := by
    rw [hb, mul_div_cancel_left₀ _ hka]
  have := pi_ne_zero
  rw [h.concentration_eq ha hD, e]
  field_simp

/-- **Debye's rate** for an absorbing sphere: `k = 4πD c₀ / ∫_a^∞ e^U r^{-2}`. -/
theorem IsRadialProfile.rate_eq_of_absorbing (h : IsRadialProfile D a c₀ k U U' c c')
    (ha : 0 < a) (hD : D ≠ 0) (hb : c a = 0) :
    k = 4 * π * D * c₀ / ∫ s in Ioi a, sinkWeight U s := by
  have hI := (integral_sinkWeight_pos ha h.continuousOn_potential h.potential_far).ne'
  have := pi_ne_zero
  rw [eq_div_iff hI, h.concentration_eq ha hD, hb, zero_mul, zero_add]
  field_simp

/-- The density of the absorbing sphere, `c = c₀ e^{-U} ∫_a^r / ∫_a^∞`. -/
noncomputable def debyeProfile (a c₀ : ℝ) (U : ℝ → ℝ) (r : ℝ) : ℝ :=
  c₀ * exp (-U r) * (∫ s in a..r, sinkWeight U s) / ∫ s in Ioi a, sinkWeight U s

/-- The density vanishes at the surface. -/
theorem debyeProfile_self (a c₀ : ℝ) (U : ℝ → ℝ) : debyeProfile a c₀ U a = 0 := by
  rw [debyeProfile, integral_same, mul_zero, zero_div]

/-- **Existence**: `debyeProfile` is a stationary density with Debye's flux. -/
theorem isRadialProfile_debyeProfile (ha : 0 < a) (hD : D ≠ 0) (c₀ : ℝ)
    (hU : ContinuousOn U (Ici a)) (hU' : ∀ r ∈ Ioi a, HasDerivAt U (U' r) r)
    (h0 : Tendsto U atTop (𝓝 0)) :
    IsRadialProfile D a c₀ (4 * π * D * c₀ / ∫ s in Ioi a, sinkWeight U s) U U'
      (debyeProfile a c₀ U) (fun r => c₀ * exp (-U r) * sinkWeight U r
        / (∫ s in Ioi a, sinkWeight U s) - debyeProfile a c₀ U r * U' r) := by
  have hw := continuousOn_sinkWeight ha hU
  have hint := integrableOn_sinkWeight ha hU h0
  have hI := (integral_sinkWeight_pos ha hU h0).ne'
  have hd : ∀ r ∈ Ioi a, HasDerivAt (debyeProfile a c₀ U)
      (c₀ * exp (-U r) * sinkWeight U r / (∫ s in Ioi a, sinkWeight U s)
        - debyeProfile a c₀ U r * U' r) r := fun r hr => by
    have hint' : IntervalIntegrable (sinkWeight U) volume a r :=
      (hw.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr.le
    have hcont : ContinuousAt (sinkWeight U) r := hw.continuousAt (Ici_mem_nhds hr)
    have hF := integral_hasDerivAt_right hint'
      ((hw.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi r hr) hcont
    refine ((((hU' r hr).neg.exp.const_mul c₀).mul hF).div_const _).congr_deriv ?_
    simp only [Pi.neg_apply, debyeProfile]
    ring
  have hcont : ContinuousOn (debyeProfile a c₀ U) (Ici a) := by
    intro r hr
    refine ContinuousWithinAt.div_const (ContinuousWithinAt.mul
      (continuousWithinAt_const.mul (hU r hr).neg.rexp) ?_) _
    have hr1 : r < r + 1 := lt_add_one r
    have h1 : ContinuousOn (fun x => ∫ s in a..x, sinkWeight U s) (uIcc a (r + 1)) :=
      continuousOn_primitive_interval (by
        rw [uIcc_of_le (le_trans hr hr1.le)]
        exact (hw.mono Icc_subset_Ici_self).integrableOn_Icc)
    rw [uIcc_of_le (le_trans hr hr1.le)] at h1
    refine (h1 r ⟨hr, hr1.le⟩).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds hr1))
      fun x hx => ⟨hx.1, hx.2.le⟩
  refine ⟨hU, hcont, hU', hd, fun r hr => ?_, h0, ?_⟩
  · have hr0 : r ≠ 0 := (ha.trans hr).ne'
    have e : exp (-U r) * exp (U r) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    rw [sub_add_cancel, sinkWeight]
    field_simp
    rw [mul_assoc, e, mul_one]
  · have h1 : Tendsto (debyeProfile a c₀ U) atTop (𝓝 (c₀ * exp (-0)
        * (∫ s in Ioi a, sinkWeight U s) / ∫ s in Ioi a, sinkWeight U s)) :=
      (((h0.neg.rexp).const_mul c₀).mul
        (intervalIntegral_tendsto_integral_Ioi a hint tendsto_id)).div_const _
    rwa [neg_zero, exp_zero, mul_one, mul_div_cancel_right₀ _ hI] at h1

/-! ### Coulomb's potential and the direction of the force -/

/-- `∫_a^∞ e^{r_c/r} r^{-2} dr = (e^{r_c/a} - 1)/r_c`. -/
theorem integral_sinkWeight_coulomb (ha : 0 < a) (hrc : rc ≠ 0) :
    ∫ s in Ioi a, sinkWeight (fun r => rc / r) s = (exp (rc / a) - 1) / rc := by
  have hU : ContinuousOn (fun r : ℝ => rc / r) (Ici a) :=
    continuousOn_const.div continuousOn_id fun x hx => (ha.trans_le hx).ne'
  have h0 : Tendsto (fun r : ℝ => rc / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hd : ∀ s ∈ Ici a, HasDerivAt (fun s => -exp (rc / s) / rc)
      (sinkWeight (fun r => rc / r) s) s := fun s hs => by
    have hs0 : s ≠ 0 := (ha.trans_le hs).ne'
    refine (((hasDerivAt_const s rc).div (hasDerivAt_id s) hs0).exp.neg.div_const rc).congr_deriv
      ?_
    simp only [sinkWeight, Pi.div_apply, id_eq]
    field_simp
    ring
  have hl : Tendsto (fun s => -exp (rc / s) / rc) atTop (𝓝 (-exp 0 / rc)) :=
    h0.rexp.neg.div_const rc
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrableOn_sinkWeight ha hU h0) hl, exp_zero]
  ring

/-- **The rate with Coulomb's interaction** `U = r_c/r` (`r_c > 0` for charges of equal sign,
`r_c < 0` for opposite ones): `4πD c₀ r_c / (e^{r_c/a} - 1)`. -/
theorem IsRadialProfile.rate_coulomb (h : IsRadialProfile D a c₀ k (fun r => rc / r) U' c c')
    (ha : 0 < a) (hD : D ≠ 0) (hrc : rc ≠ 0) (hb : c a = 0) :
    k = 4 * π * D * c₀ * rc / (exp (rc / a) - 1) := by
  rw [h.rate_eq_of_absorbing ha hD hb, integral_sinkWeight_coulomb ha hrc, div_div_eq_mul_div]

/-- Without a force, `∫_a^∞ r^{-2} dr = 1/a`. -/
theorem integral_sinkWeight_zero (ha : 0 < a) :
    ∫ s in Ioi a, sinkWeight (fun _ => 0) s = a⁻¹ := by
  have e : ∀ s ∈ Ioi a, sinkWeight (fun _ => 0) s = s ^ (-2 : ℝ) := fun s hs => by
    rw [sinkWeight, exp_zero, rpow_neg (ha.trans hs).le, rpow_two, one_div]
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_Ioi_rpow_of_lt (by norm_num) ha,
    show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one, neg_div_neg_eq, div_one]

/-- **An attraction makes the rate larger** than the one without force, `4πD a c₀`. -/
theorem IsRadialProfile.smoluchowski_le_rate (h : IsRadialProfile D a c₀ k U U' c c')
    (ha : 0 < a) (hD : 0 < D) (hc : 0 ≤ c₀) (hb : c a = 0) (hU : ∀ r ∈ Ioi a, U r ≤ 0) :
    4 * π * D * a * c₀ ≤ k := by
  have hI := integral_sinkWeight_pos ha h.continuousOn_potential h.potential_far
  have h0 : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hle : ∫ s in Ioi a, sinkWeight U s ≤ a⁻¹ := by
    rw [← integral_sinkWeight_zero ha]
    refine setIntegral_mono_on
      (integrableOn_sinkWeight ha h.continuousOn_potential h.potential_far)
      (integrableOn_sinkWeight ha continuousOn_const h0) measurableSet_Ioi fun s hs => ?_
    exact div_le_div_of_nonneg_right (exp_le_exp.2 (hU s hs)) (sq_nonneg _)
  rw [h.rate_eq_of_absorbing ha hD.ne' hb, le_div_iff₀ hI]
  have e : 4 * π * D * a * c₀ * a⁻¹ = 4 * π * D * c₀ := by
    field_simp
  refine (mul_le_mul_of_nonneg_left hle ?_).trans_eq e
  have := pi_pos
  positivity

/-- **A repulsion makes the rate smaller**. -/
theorem IsRadialProfile.rate_le_smoluchowski (h : IsRadialProfile D a c₀ k U U' c c')
    (ha : 0 < a) (hD : 0 < D) (hc : 0 ≤ c₀) (hb : c a = 0) (hU : ∀ r ∈ Ioi a, 0 ≤ U r) :
    k ≤ 4 * π * D * a * c₀ := by
  have hI := integral_sinkWeight_pos ha h.continuousOn_potential h.potential_far
  have h0 : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hle : a⁻¹ ≤ ∫ s in Ioi a, sinkWeight U s := by
    rw [← integral_sinkWeight_zero ha]
    refine setIntegral_mono_on (integrableOn_sinkWeight ha continuousOn_const h0)
      (integrableOn_sinkWeight ha h.continuousOn_potential h.potential_far)
      measurableSet_Ioi fun s hs => ?_
    exact div_le_div_of_nonneg_right (exp_le_exp.2 (hU s hs)) (sq_nonneg _)
  rw [h.rate_eq_of_absorbing ha hD.ne' hb, div_le_iff₀ hI]
  have e : 4 * π * D * a * c₀ * a⁻¹ = 4 * π * D * c₀ := by
    field_simp
  refine e.symm.trans_le (mul_le_mul_of_nonneg_left hle ?_)
  have := pi_pos
  positivity

end PhysicsMath.StatisticalMechanics.DiffusionLimited

module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.Mathematics.ConstantOfDerivZero
public import PhysicsMath.StatisticalMechanics.DiffusionLimited.Debye

/-!
# Pairs that escape each other: Onsager

A pair of particles with the interaction `U(r)` (in units of `T`) at the distance `r` diffuses
until it either meets, at the distance `a`, or separates for ever. The probability `p(r)` of the
second event solves `(r² e^{-U} p')' = 0`, `p(a) = 0`, `p → 1`, hence
`p(r) = ∫_a^r e^U s^{-2} / ∫_a^∞ e^U s^{-2}`. For two opposite elementary charges and `a → 0`
this is `e^{-r_c/r}` with Onsager's radius `r_c = e²/(4πεT)`.

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **The backward equation** of the relative diffusion of the pair, `(r² e^{-U} p')' = 0`, an
  **input**, with spherical symmetry; the particles react when they meet.
- For the example, Coulomb's interaction in a medium of the permittivity `ε`.

## Main definitions
- `IsEscapeProbability`, `onsagerRadius`

## Main results
- `IsEscapeProbability.eq_integral_div`, `isEscapeProbability_integral_div`: the solution
- `integral_div_eq_exp_mul_debyeProfile`: it is the density of `Debye.lean` times `e^U`
- `IsEscapeProbability.coulomb`, `tendsto_coulomb_escape`: **Onsager's `e^{-r_c/r}`**
- `onsagerRadius_water`, `onsagerRadius_organic`: about `0.7 nm` in water, `19 nm` for
  `ε = 3 ε₀`

## Not covered
The time dependence, an external field (Onsager's field effect).

## References
- L. Onsager, *Initial Recombination of Ions*, Phys. Rev. **54**, 554 (1938),
  doi 10.1103/PhysRev.54.554
-/

@[expose] public section

open Real Set Filter MeasureTheory intervalIntegral PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.DiffusionLimited

variable {a rc r : ℝ} {U p p' : ℝ → ℝ}

/-- **The escape probability** of a pair: `p` solves the backward equation
`(r² e^{-U} p')' = 0` for `r > a`, vanishes on contact and tends to `1` far away. -/
structure IsEscapeProbability (a : ℝ) (U p p' : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn p (Ici a)
  hasDerivAt : ∀ r ∈ Ioi a, HasDerivAt p (p' r) r
  backward : ∀ r ∈ Ioi a, HasDerivAt (fun s => s ^ 2 * exp (-U s) * p' s) 0 r
  contact : p a = 0
  far : Tendsto p atTop (𝓝 1)

/-- **The escape probability is `∫_a^r / ∫_a^∞` of `e^U r^{-2}`.** -/
theorem IsEscapeProbability.eq_integral_div (h : IsEscapeProbability a U p p') (ha : 0 < a)
    (hU : ContinuousOn U (Ici a)) (h0 : Tendsto U atTop (𝓝 0)) (hr : a ≤ r) :
    p r = (∫ s in a..r, sinkWeight U s) / ∫ s in Ioi a, sinkWeight U s := by
  have hw := continuousOn_sinkWeight ha hU
  have hint := integrableOn_sinkWeight ha hU h0
  set K := (a + 1) ^ 2 * exp (-U (a + 1)) * p' (a + 1) with hK
  have hp' : ∀ s ∈ Ioi a, p' s = K * sinkWeight U s := fun s hs => by
    have e : s ^ 2 * exp (-U s) * p' s = K := eq_of_hasDerivAt_zero isOpen_Ioi
      isPreconnected_Ioi (f := fun s => s ^ 2 * exp (-U s) * p' s) h.backward hs
      (mem_Ioi.2 (lt_add_one a))
    have hs0 : s ≠ 0 := (ha.trans hs).ne'
    have e' : exp (-U s) * exp (U s) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    rw [← e, sinkWeight]
    field_simp
    rw [mul_assoc, e', mul_one]
  have hsol : ∀ x, a ≤ x → p x = K * ∫ s in a..x, sinkWeight U s := fun x hx => by
    have hi : IntervalIntegrable (fun s => K * sinkWeight U s) volume a x :=
      (continuousOn_const.mul (hw.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hx
    have e := integral_eq_sub_of_hasDerivAt_of_le hx (h.continuousOn.mono Icc_subset_Ici_self)
      (fun s hs => (h.hasDerivAt s hs.1).congr_deriv (hp' s hs.1)) hi
    rw [intervalIntegral.integral_const_mul, h.contact, sub_zero] at e
    exact e.symm
  have hlim : Tendsto p atTop (𝓝 (K * ∫ s in Ioi a, sinkWeight U s)) := by
    refine ((intervalIntegral_tendsto_integral_Ioi a hint tendsto_id).const_mul K).congr' ?_
    filter_upwards [eventually_ge_atTop a] with x hx using (hsol x hx).symm
  have hKI := tendsto_nhds_unique hlim h.far
  have hI := (integral_sinkWeight_pos ha hU h0).ne'
  rw [hsol r hr, eq_div_iff hI, mul_right_comm, hKI, one_mul]

/-- The escape probability is the density around an absorbing sphere, for `c₀ = 1`, times
`e^{U}`. -/
theorem integral_div_eq_exp_mul_debyeProfile (a : ℝ) (U : ℝ → ℝ) (r : ℝ) :
    (∫ s in a..r, sinkWeight U s) / ∫ s in Ioi a, sinkWeight U s
      = exp (U r) * debyeProfile a 1 U r := by
  have e : exp (U r) * exp (-U r) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [debyeProfile, one_mul, ← mul_div_assoc, ← mul_assoc, e, one_mul]

/-- **Existence**. -/
theorem isEscapeProbability_integral_div (ha : 0 < a) (hU : ContinuousOn U (Ici a))
    (h0 : Tendsto U atTop (𝓝 0)) :
    IsEscapeProbability a U
      (fun r => (∫ s in a..r, sinkWeight U s) / ∫ s in Ioi a, sinkWeight U s)
      (fun r => sinkWeight U r / ∫ s in Ioi a, sinkWeight U s) := by
  have hw := continuousOn_sinkWeight ha hU
  have hint := integrableOn_sinkWeight ha hU h0
  have hI := (integral_sinkWeight_pos ha hU h0).ne'
  have hd : ∀ r ∈ Ioi a, HasDerivAt (fun r => ∫ s in a..r, sinkWeight U s) (sinkWeight U r) r :=
    fun r hr => integral_hasDerivAt_right
      ((hw.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr.le)
      ((hw.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi r hr)
      (hw.continuousAt (Ici_mem_nhds hr))
  refine ⟨?_, fun r hr => (hd r hr).div_const _, fun r hr => ?_, ?_, ?_⟩
  · intro r hr
    refine ContinuousWithinAt.div_const ?_ _
    have hr1 : r < r + 1 := lt_add_one r
    have hle : a ≤ r + 1 := le_trans hr hr1.le
    have h1 : ContinuousOn (fun x => ∫ s in a..x, sinkWeight U s) (uIcc a (r + 1)) :=
      continuousOn_primitive_interval (by
        rw [uIcc_of_le hle]
        exact (hw.mono Icc_subset_Ici_self).integrableOn_Icc)
    rw [uIcc_of_le hle] at h1
    refine (h1 r ⟨hr, hr1.le⟩).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds hr1))
      fun x hx => ⟨hx.1, hx.2.le⟩
  · have e : (fun s => s ^ 2 * exp (-U s) * (sinkWeight U s / ∫ s in Ioi a, sinkWeight U s))
        =ᶠ[𝓝 r] fun _ => (∫ s in Ioi a, sinkWeight U s)⁻¹ := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      have hs0 : s ≠ 0 := (ha.trans hs).ne'
      have e' : exp (-U s) * exp (U s) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      rw [sinkWeight, ← mul_div_assoc, inv_eq_one_div]
      congr 1
      field_simp
      rw [e']
    exact (hasDerivAt_const r _).congr_of_eventuallyEq e
  · simp
  · have h := (intervalIntegral_tendsto_integral_Ioi a hint tendsto_id).div_const
      (∫ s in Ioi a, sinkWeight U s)
    rwa [div_self hI] at h

/-! ### Two opposite charges -/

/-- The escape probability for the attraction `U = -r_c/r`. -/
theorem IsEscapeProbability.coulomb (h : IsEscapeProbability a (fun r => -rc / r) p p')
    (ha : 0 < a) (hrc : rc ≠ 0) (hr : a ≤ r) :
    p r = (exp (-rc / r) - exp (-rc / a)) / (1 - exp (-rc / a)) := by
  have hrc' : -rc ≠ 0 := neg_ne_zero.2 hrc
  have hU : ∀ b : ℝ, 0 < b → ContinuousOn (fun r : ℝ => -rc / r) (Ici b) := fun b hb =>
    continuousOn_const.div continuousOn_id fun x hx => (hb.trans_le hx).ne'
  have h0 : Tendsto (fun r : ℝ => -rc / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hr0 : 0 < r := ha.trans_le hr
  have hpart : ∫ s in a..r, sinkWeight (fun r => -rc / r) s
      = (exp (-rc / a) - 1) / -rc - (exp (-rc / r) - 1) / -rc := by
    rw [← integral_sinkWeight_coulomb ha hrc', ← integral_sinkWeight_coulomb hr0 hrc',
      ← intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_sinkWeight ha (hU a ha) h0) hr]
  rw [h.eq_integral_div ha (hU a ha) h0 hr, hpart, integral_sinkWeight_coulomb ha hrc',
    div_sub_div_same, div_div_div_cancel_right₀ hrc',
    show exp (-rc / a) - 1 - (exp (-rc / r) - 1) = -(exp (-rc / r) - exp (-rc / a)) by ring,
    show exp (-rc / a) - 1 = -(1 - exp (-rc / a)) by ring, neg_div_neg_eq]

/-- **Onsager's escape probability** `e^{-r_c/r}`, the limit of small contact distance. -/
theorem tendsto_coulomb_escape (hrc : 0 < rc) (r : ℝ) :
    Tendsto (fun a => (exp (-rc / r) - exp (-rc / a)) / (1 - exp (-rc / a))) (𝓝[>] 0)
      (𝓝 (exp (-rc / r))) := by
  have h : Tendsto (fun a => exp (-rc / a)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_exp_atBot.comp ?_
    exact (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hrc)).congr
      fun a => (div_eq_mul_inv _ _).symm
  have h' := (h.const_sub (exp (-rc / r))).div (h.const_sub 1) (by norm_num)
  rwa [sub_zero, sub_zero, div_one] at h'

/-- **Onsager's radius** `e²/(4πεT)`: the distance at which the Coulomb energy of two elementary
charges in a medium of the permittivity `ε` is the thermal energy `T` (`k_B = 1`). -/
noncomputable def onsagerRadius (e ε T : ℝ) : ℝ := e ^ 2 / (4 * π * ε * T)

/-- In water, `ε = 78.4 ε₀`, at `298 K`, Onsager's radius is between `0.71 nm` and `0.72 nm` (SI
units: elementary charge, Boltzmann's constant, and the measured `ε₀`). -/
theorem onsagerRadius_water :
    onsagerRadius 1.602176634e-19 (78.4 * 8.8541878128e-12) (1.380649e-23 * 298)
      ∈ Ioo (0.71e-9 : ℝ) 0.72e-9 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  have hpi := pi_pos
  rw [onsagerRadius]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- For `ε = 3 ε₀`, as in many organic materials, at `298 K` it is about `19 nm`. -/
theorem onsagerRadius_organic :
    onsagerRadius 1.602176634e-19 (3 * 8.8541878128e-12) (1.380649e-23 * 298)
      ∈ Ioo (18.6e-9 : ℝ) 18.8e-9 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  have hpi := pi_pos
  rw [onsagerRadius]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

end PhysicsMath.StatisticalMechanics.DiffusionLimited

module

public import PhysicsMath.ParticlePhysics.ElectronSelfEnergy.MassShift
public import PhysicsMath.ParticlePhysics.RadiativeCorrections.Vertex

/-!
# Ward's identity at vanishing momentum transfer: the charge is not renormalized by the vertex

The vertex of one loop (`RadiativeCorrections/Vertex.lean`) has the form factor `F₁ - 1` of the
charge, and the self-energy (`MassShift.lean`) the slope `σ'(m)` at the mass shell, which gives the
residue `Z₂ = 1/(1 - σ'(m))` of the electron's propagator. Computed with the same regulator,
**exactly and at every finite heavy mass `Λ`**,

`lim_{ε → 0+} F₁(q² = 0) - 1 = -σ'(m)`,

so that `Z₂ F₁(0) = 1`: the vertex and the self-energies of the external lines do not change the
charge (Ward 1950). The difference of the two integrands is the total derivative of
`z (1 - z) log(Δ_Λ/Δ_M)`. Therefore `F₁(0) = 1`, an input of
`RadiativeCorrections/MagneticMoment.lean`, is derived to this order; the charge changes only by
the polarization of the vacuum, by the same factor for all particles.

## Physical assumptions
Those of `Vertex.lean` and `Loop.lean`. The photon has the mass `M > 0` (for `M = 0` both sides
diverge).

## Main results
- `radialRemainder_eq`: `J = 2π [log(Δ₂ - iε) - log(Δ₁ - iε)]`
- `tendsto_formFactorOne_zero`: **`F₁(0) - 1 → -σ'(m)`**
- `tendsto_chargeRenormalization`: **`Z₂ F₁(0) → 1`**

## References
- J. C. Ward, *An Identity in Quantum Electrodynamics*, Phys. Rev. 78, 182 (1950)
- F. J. Dyson, *The Radiation Theories of Tomonaga, Schwinger, and Feynman*,
  Phys. Rev. 75, 486 (1949)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ElectronSelfEnergy

open Complex MeasureTheory Set Filter PhysicsMath.Mathematics
  PhysicsMath.ParticlePhysics.RadiativeCorrections
open scoped Real Topology

/-- **The remainder of the loop integral of the vertex is a difference of logarithms**,
`J = 2π [log(Δ₂ - iε) - log(Δ₁ - iε)]`. -/
theorem radialRemainder_eq (Δ₁ Δ₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    radialRemainder Δ₁ Δ₂ ε
      = 2 * π * (Complex.log ((Δ₂ : ℂ) - ε * I) - Complex.log ((Δ₁ : ℂ) - ε * I)) := by
  simp only [radialRemainder, shellShift]
  exact integral_shifted_cpow_sub_neg_three_halves Δ₁ Δ₂ hε

private theorem feynmanMass_zero (m M y z : ℝ) :
    feynmanMass m M 0 y z = selfEnergyDelta m M (m ^ 2) z := by
  rw [selfEnergyDelta_shell, feynmanMass]
  ring

/-- An integral over the triangle of a function of `z` alone. -/
private theorem setIntegral_unitTriangle_snd {g : ℝ → ℂ} (hg : Continuous g) :
    ∫ r in unitTriangle, g r.2 = ∫ z in Ioc (0 : ℝ) 1, ((1 - z : ℝ) : ℂ) * g z := by
  have hi : IntegrableOn (fun r : ℝ × ℝ => g r.2) unitTriangle :=
    (hg.comp continuous_snd).continuousOn.integrableOn_compact isCompact_unitTriangle
  rw [setIntegral_unitTriangle hi, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [intervalIntegral.integral_const, sub_zero, real_smul]

section

variable {α m M Λ : ℝ}

/-- `F₁(0) - 1` at finite `ε`, as one integral over `z`. -/
private theorem formFactorOne_zero_eq {ε : ℝ} (hε : 0 < ε) :
    formFactorOne α m M Λ ε 0 = α / (2 * π) *
      ((∫ z in Ioc (0 : ℝ) 1, ((((1 - z) * ((1 - 4 * z + z ^ 2) * m ^ 2) : ℝ)) : ℂ)
          * (((selfEnergyDelta m M (m ^ 2) z : ℂ) - ε * I)⁻¹
            - ((selfEnergyDelta m Λ (m ^ 2) z : ℂ) - ε * I)⁻¹))
        + ∫ z in Ioc (0 : ℝ) 1,
          (((1 - z : ℝ)) : ℂ) * selfEnergyLogEps m M Λ ε (m ^ 2) z) := by
  have hpole : ∀ M' : ℝ, Continuous fun z =>
      ((selfEnergyDelta m M' (m ^ 2) z : ℂ) - ε * I)⁻¹ := fun M' =>
    Continuous.inv₀ ((continuous_ofReal.comp (continuous_selfEnergyDelta _ _ _)).sub
      continuous_const) fun z => slitPlane_ne_zero (ofReal_sub_mul_I_mem_slitPlane _ hε)
  have hL : Continuous (selfEnergyLogEps m M Λ ε (m ^ 2)) := continuous_selfEnergyLogEps _ _ _ _ hε
  have h1 : (∫ r in unitTriangle,
        (((((r.1 + r.2) * (1 - r.1) * 0 + (1 - 4 * r.2 + r.2 ^ 2) * m ^ 2 : ℝ))) : ℂ)
          * regulatedPole m M Λ ε 0 r.1 r.2)
      = ∫ z in Ioc (0 : ℝ) 1, ((((1 - z) * ((1 - 4 * z + z ^ 2) * m ^ 2) : ℝ)) : ℂ)
          * (((selfEnergyDelta m M (m ^ 2) z : ℂ) - ε * I)⁻¹
            - ((selfEnergyDelta m Λ (m ^ 2) z : ℂ) - ε * I)⁻¹) := by
    have hg : Continuous fun z : ℝ => ((((1 - 4 * z + z ^ 2) * m ^ 2 : ℝ)) : ℂ)
        * (((selfEnergyDelta m M (m ^ 2) z : ℂ) - ε * I)⁻¹
          - ((selfEnergyDelta m Λ (m ^ 2) z : ℂ) - ε * I)⁻¹) :=
      (by fun_prop : Continuous fun z : ℝ => ((((1 - 4 * z + z ^ 2) * m ^ 2 : ℝ)) : ℂ)).mul
        ((hpole M).sub (hpole Λ))
    have e : ∀ r : ℝ × ℝ,
        (((((r.1 + r.2) * (1 - r.1) * 0 + (1 - 4 * r.2 + r.2 ^ 2) * m ^ 2 : ℝ))) : ℂ)
          * regulatedPole m M Λ ε 0 r.1 r.2
        = ((((1 - 4 * r.2 + r.2 ^ 2) * m ^ 2 : ℝ)) : ℂ)
          * (((selfEnergyDelta m M (m ^ 2) r.2 : ℂ) - ε * I)⁻¹
            - ((selfEnergyDelta m Λ (m ^ 2) r.2 : ℂ) - ε * I)⁻¹) := fun r => by
      simp only [regulatedPole, feynmanMass_zero, mul_zero, zero_add]
    simp only [e]
    rw [setIntegral_unitTriangle_snd hg]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [ofReal_mul]
    ring
  have h2 : (∫ r in unitTriangle, radialRemainder (feynmanMass m M 0 r.1 r.2)
        (feynmanMass m Λ 0 r.1 r.2) ε)
      = 2 * π * ∫ z in Ioc (0 : ℝ) 1,
        (((1 - z : ℝ)) : ℂ) * selfEnergyLogEps m M Λ ε (m ^ 2) z := by
    have e : ∀ r : ℝ × ℝ, radialRemainder (feynmanMass m M 0 r.1 r.2)
        (feynmanMass m Λ 0 r.1 r.2) ε = 2 * π * selfEnergyLogEps m M Λ ε (m ^ 2) r.2 := by
      intro r
      rw [radialRemainder_eq _ _ hε, feynmanMass_zero, feynmanMass_zero, selfEnergyLogEps]
    simp only [e]
    rw [integral_const_mul, setIntegral_unitTriangle_snd hL]
  rw [formFactorOne, h1, h2]
  set X := ∫ z in Ioc (0 : ℝ) 1, ((((1 - z) * ((1 - 4 * z + z ^ 2) * m ^ 2) : ℝ)) : ℂ)
    * (((selfEnergyDelta m M (m ^ 2) z : ℂ) - ε * I)⁻¹
      - ((selfEnergyDelta m Λ (m ^ 2) z : ℂ) - ε * I)⁻¹)
  set Y := ∫ z in Ioc (0 : ℝ) 1, (((1 - z : ℝ)) : ℂ) * selfEnergyLogEps m M Λ ε (m ^ 2) z
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  ring

/-- **Ward's identity at `q² = 0`**: for a photon with mass, `F₁(0) - 1` tends for `ε → 0+` to
minus the slope of the self-energy at the mass shell, exactly and at finite `Λ`. -/
theorem tendsto_formFactorOne_zero (α : ℝ) (hm : 0 < m) (hM : 0 < M) (hΛ : M ≤ Λ) :
    Tendsto (fun ε => formFactorOne α m M Λ ε 0) (𝓝[>] 0)
      (𝓝 (-(selfEnergySlope α m M Λ m : ℂ))) := by
  have hpos : ∀ M' : ℝ, M ≤ M' → ∀ x ∈ Icc (0 : ℝ) 1, 0 < selfEnergyDelta m M' (m ^ 2) x := by
    intro M' hM' x hx
    rw [selfEnergyDelta_shell]
    have hM0 : 0 < M' := hM.trans_le hM'
    rcases hx.1.eq_or_lt with rfl | h0
    · simpa using pow_pos hm 2
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_pos h0 (pow_pos hM0 2))
  have hcont : ∀ M' : ℝ, M ≤ M' →
      ContinuousOn (fun x => (selfEnergyDelta m M' (m ^ 2) x)⁻¹) (Icc 0 1) := fun M' hM' =>
    (continuous_selfEnergyDelta _ _ _).continuousOn.inv₀ fun x hx => (hpos M' hM' x hx).ne'
  set w : ℝ → ℝ := fun z => (1 - z) * ((1 - 4 * z + z ^ 2) * m ^ 2) with hw
  have hwc : Continuous w := by
    rw [hw]
    fun_prop
  -- the limit of the term with the poles
  have pole : ∀ M' : ℝ, M ≤ M' → Tendsto (fun ε : ℝ => ∫ z in Ioc (0 : ℝ) 1,
        (w z : ℂ) * ((selfEnergyDelta m M' (m ^ 2) z : ℂ) - ε * I)⁻¹) (𝓝[>] 0)
      (𝓝 ((∫ z in (0 : ℝ)..1, w z * (selfEnergyDelta m M' (m ^ 2) z)⁻¹ : ℝ) : ℂ)) := by
    intro M' hM'
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_complex_ofReal]
    have hb : IntegrableOn (fun z => |w z| * (selfEnergyDelta m M' (m ^ 2) z)⁻¹) (Ioc 0 1) :=
      ((hwc.abs.continuousOn.mul (hcont M' hM')).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hb ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine ((continuous_ofReal.comp hwc).mul (Continuous.inv₀
        ((continuous_ofReal.comp (continuous_selfEnergyDelta _ _ _)).sub continuous_const)
        fun z => slitPlane_ne_zero (ofReal_sub_mul_I_mem_slitPlane _ hε))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε _
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      have hΔ := hpos M' hM' z (Ioc_subset_Icc_self hz)
      have h1 : selfEnergyDelta m M' (m ^ 2) z
          ≤ ‖(selfEnergyDelta m M' (m ^ 2) z : ℂ) - ε * I‖ := by
        have := abs_re_le_norm ((selfEnergyDelta m M' (m ^ 2) z : ℂ) - ε * I)
        simpa [abs_of_pos hΔ] using this
      rw [norm_mul, norm_real, norm_inv, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hΔ h1) (abs_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      have hΔ := hpos M' hM' z (Ioc_subset_Icc_self hz)
      have h0 : Tendsto (fun ε : ℝ => (selfEnergyDelta m M' (m ^ 2) z : ℂ) - ε * I) (𝓝[>] 0)
          (𝓝 (selfEnergyDelta m M' (m ^ 2) z : ℂ)) := by
        have : Continuous fun ε : ℝ => (selfEnergyDelta m M' (m ^ 2) z : ℂ) - ε * I := by
          fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      have := (h0.inv₀ (ofReal_ne_zero.2 hΔ.ne')).const_mul (w z : ℂ)
      simpa only [ofReal_mul, ofReal_inv] using this
  have logs := tendsto_integral_selfEnergyLogEps hm hM.le hΛ (p2 := m ^ 2) (Or.inr rfl)
    (f := fun z => 1 - z) (by fun_prop)
  have lim := (((pole M le_rfl).sub (pole Λ hΛ)).add logs).const_mul ((α : ℂ) / (2 * π))
  -- the difference of the integrands is a total derivative
  have value : α / (2 * π) * (((∫ z in (0 : ℝ)..1, w z * (selfEnergyDelta m M (m ^ 2) z)⁻¹)
        - ∫ z in (0 : ℝ)..1, w z * (selfEnergyDelta m Λ (m ^ 2) z)⁻¹)
      + ∫ z in (0 : ℝ)..1, (1 - z) * selfEnergyLog m M Λ (m ^ 2) z)
      = -selfEnergySlope α m M Λ m := by
    have hwi : ∀ M' : ℝ, M ≤ M' → IntervalIntegrable
        (fun z => w z * (selfEnergyDelta m M' (m ^ 2) z)⁻¹) volume 0 1 := fun M' hM' =>
      (hwc.continuousOn.mul (by rw [uIcc_of_le zero_le_one]; exact hcont M' hM')
        ).intervalIntegrable
    have hL : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable
        (fun z => f z * selfEnergyLog m M Λ (m ^ 2) z) volume 0 1 := fun f hf =>
      intervalIntegrable_selfEnergyLog hm hM.le hΛ (Or.inr rfl) hf
    have hR : IntervalIntegrable (fun z => 2 * m ^ 2 * ((2 - z) * z * (1 - z))
        * ((selfEnergyDelta m M (m ^ 2) z)⁻¹ - (selfEnergyDelta m Λ (m ^ 2) z)⁻¹))
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.mul (by fun_prop) ?_)
      rw [uIcc_of_le zero_le_one]
      exact (hcont M le_rfl).sub (hcont Λ hΛ)
    set G : ℝ → ℝ := fun z => w z * (selfEnergyDelta m M (m ^ 2) z)⁻¹
      - w z * (selfEnergyDelta m Λ (m ^ 2) z)⁻¹ + (1 - z) * selfEnergyLog m M Λ (m ^ 2) z
      with hG
    set H : ℝ → ℝ := fun z => -z * selfEnergyLog m M Λ (m ^ 2) z
      + 2 * m ^ 2 * ((2 - z) * z * (1 - z))
        * ((selfEnergyDelta m M (m ^ 2) z)⁻¹ - (selfEnergyDelta m Λ (m ^ 2) z)⁻¹) with hH
    have hGi : IntervalIntegrable G volume 0 1 :=
      ((hwi M le_rfl).sub (hwi Λ hΛ)).add (hL _ (by fun_prop))
    have hHi : IntervalIntegrable H volume 0 1 := (hL _ continuous_neg).add hR
    have total : ∫ z in (0 : ℝ)..1, (G z + H z) = 0 := by
      have hd : ∀ z ∈ uIcc (0 : ℝ) 1, HasDerivAt
          (fun z => z * (1 - z) * selfEnergyLog m M Λ (m ^ 2) z) (G z + H z) z := by
        intro z hz
        rw [uIcc_of_le zero_le_one] at hz
        have hlog : ∀ M' : ℝ, M ≤ M' → HasDerivAt
            (fun z => Real.log (selfEnergyDelta m M' (m ^ 2) z))
            ((-(2 * (1 - z) * m ^ 2) + M' ^ 2) / selfEnergyDelta m M' (m ^ 2) z) z := by
          intro M' hM'
          refine HasDerivAt.log ?_ (hpos M' hM' z hz).ne'
          have e : selfEnergyDelta m M' (m ^ 2)
              = fun z => (1 - z) ^ 2 * m ^ 2 + z * M' ^ 2 :=
            funext fun z => selfEnergyDelta_shell _ _ _
          rw [e]
          refine ((((hasDerivAt_id z).const_sub 1).pow 2).mul_const (m ^ 2)
            |>.add ((hasDerivAt_id z).mul_const (M' ^ 2))).congr_deriv ?_
          simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
          ring
        have h1 := (hasDerivAt_id z).mul ((hasDerivAt_id z).const_sub 1)
        refine (h1.mul ((hlog Λ hΛ).sub (hlog M le_rfl))).congr_deriv ?_
        have hA := (hpos M le_rfl z hz).ne'
        have hB := (hpos Λ hΛ z hz).ne'
        simp only [hG, hH, hw, selfEnergyLog, Pi.sub_apply, Pi.mul_apply, id]
        rw [selfEnergyDelta_shell] at hA hB
        simp only [selfEnergyDelta_shell]
        field_simp
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hGi.add hHi)]
      ring
    rw [intervalIntegral.integral_add hGi hHi] at total
    have eG : ∫ z in (0 : ℝ)..1, G z
        = (∫ z in (0 : ℝ)..1, w z * (selfEnergyDelta m M (m ^ 2) z)⁻¹)
          - (∫ z in (0 : ℝ)..1, w z * (selfEnergyDelta m Λ (m ^ 2) z)⁻¹)
          + ∫ z in (0 : ℝ)..1, (1 - z) * selfEnergyLog m M Λ (m ^ 2) z := by
      simp only [hG]
      rw [intervalIntegral.integral_add ((hwi M le_rfl).sub (hwi Λ hΛ)) (hL _ (by fun_prop)),
        intervalIntegral.integral_sub (hwi M le_rfl) (hwi Λ hΛ)]
    have eH : selfEnergySlope α m M Λ m = α / (2 * π) * ∫ z in (0 : ℝ)..1, H z :=
      selfEnergySlope_mass α m M Λ
    rw [← eG, eH]
    linear_combination (α / (2 * π)) * total
  have valueC := congrArg (fun r : ℝ => (r : ℂ)) value
  push_cast at valueC
  rw [valueC] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hi : ∀ M' : ℝ, IntegrableOn (fun z : ℝ => (w z : ℂ)
      * ((selfEnergyDelta m M' (m ^ 2) z : ℂ) - ε * I)⁻¹) (Ioc 0 1) := fun M' =>
    ((continuous_ofReal.comp hwc).mul (Continuous.inv₀
      ((continuous_ofReal.comp (continuous_selfEnergyDelta _ _ _)).sub continuous_const)
      fun z => slitPlane_ne_zero (ofReal_sub_mul_I_mem_slitPlane _ hε))).integrableOn_Ioc
  rw [formFactorOne_zero_eq hε, ← integral_sub (hi M) (hi Λ)]
  simp only [mul_sub, hw]

/-- **The vertex and the self-energies of the external lines do not change the charge**:
`Z₂ F₁(0) → 1` with `F₁(0) = 1 + (formFactorOne …)` and `Z₂ = 1/(1 - σ'(m))`. -/
theorem tendsto_chargeRenormalization (α : ℝ) (hm : 0 < m) (hM : 0 < M) (hΛ : M ≤ Λ)
    (hZ : selfEnergySlope α m M Λ m ≠ 1) :
    Tendsto (fun ε => (1 - (selfEnergySlope α m M Λ m : ℂ))⁻¹
      * (1 + formFactorOne α m M Λ ε 0)) (𝓝[>] 0) (𝓝 1) := by
  have h := ((tendsto_formFactorOne_zero α hm hM hΛ).const_add 1).const_mul
    (1 - (selfEnergySlope α m M Λ m : ℂ))⁻¹
  rw [← sub_eq_add_neg, inv_mul_cancel₀] at h
  · exact h
  · exact sub_ne_zero.2 (by exact_mod_cast hZ.symm)

end

end PhysicsMath.ParticlePhysics.ElectronSelfEnergy

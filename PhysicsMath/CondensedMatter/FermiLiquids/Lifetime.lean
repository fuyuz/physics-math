module

public import PhysicsMath.Mathematics.FermiPairIntegrals

/-!
# Why the excitations of a Fermi liquid live long

An excitation of energy `ε` (measured from the Fermi surface) decays by scattering on a particle of
energy `ε₂` into the energies `ε₃` and `ε + ε₂ - ε₃`. The exclusion principle requires the state
`ε₂` to be occupied and the two final states to be empty. With a constant matrix element the rate
is proportional to

`∫∫ n(ε₂) (1 - n(ε₃)) (1 - n(ε + ε₂ - ε₃)) dε₂ dε₃ = (ε² + π²T²)/(2(1 + e^{-ε/T}))`.

At `T = 0` it is `ε²/2` for `ε > 0` and zero below the Fermi surface. So the rate divided by the
energy vanishes at the Fermi surface: the excitations are well defined. With the reverse
processes the relaxation rate is `(ε² + π²T²)/2`, and the average of the decay rate over the
thermal window is `π²T²/3`.

## Physical assumptions
- **Fermi's golden rule** for the collision of two excitations, with a constant matrix element, and
  the phase space near the Fermi surface in three dimensions, where the conservation of momentum
  leaves constant weights for the three energies: inputs. The rate below is the remaining integral
  over the energies; its prefactor is not computed.
- The other states are in equilibrium, `n(ε) = f(ε/T)`; `k_B = 1`.

## Main definitions
- `pairRate T ε`, `pairRateZero ε`

## Main results
- `pairRate_eq`: **the rate is `(ε² + π²T²)/(2(1 + e^{-ε/T}))`**
- `pairRate_add_pairRate_neg`: the relaxation rate `(ε² + π²T²)/2`
- `pairRateZero_eq`, `tendsto_pairRate`: `ε²/2` at zero temperature
- `tendsto_pairRateZero_div`: rate/energy `→ 0`
- `average_pairRate`: the thermal average `π²T²/3`

## Not covered
The angular factors of the phase space (and two dimensions, where they give a logarithm), energy
dependence of the matrix element, the real part of the self energy.

## References
- L. D. Landau, *The theory of a Fermi liquid*, Sov. Phys. JETP **3**, 920 (1957)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.FermiLiquids

open Real MeasureTheory Set Filter
open PhysicsMath.Mathematics
open scoped Real Topology

variable {T ε : ℝ}

/-- The occupied initial state and the two empty final states:
`n(ε₂) (1 - n(ε₃)) (1 - n(ε + ε₂ - ε₃))` at the temperature `T`. -/
noncomputable def pauliFactor (T ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  fermi (p.1 / T) * (1 - fermi (p.2 / T)) * (1 - fermi ((ε + p.1 - p.2) / T))

/-- The energy integral of the decay rate at the temperature `T`. -/
noncomputable def pairRate (T ε : ℝ) : ℝ := ∫ p, pauliFactor T ε p

private theorem pauliFactor_eq (T ε : ℝ) : pauliFactor T ε = fun p : ℝ × ℝ =>
    fermi (p.1 / T) * fermi (-(p.2 / T)) * fermi (-((ε + p.1 - p.2) / T)) :=
  funext fun p => by rw [pauliFactor, fermi_neg, fermi_neg]

theorem integrable_pauliFactor (hT : 0 < T) (ε : ℝ) : Integrable (pauliFactor T ε) := by
  rw [pauliFactor_eq]
  exact (integral_fermi_pair ε hT).1

/-- **The decay rate** is `(ε² + π²T²)/(2(1 + e^{-ε/T}))`. -/
theorem pairRate_eq (hT : 0 < T) (ε : ℝ) :
    pairRate T ε = (ε ^ 2 + π ^ 2 * T ^ 2) / (2 * (1 + exp (-(ε / T)))) := by
  rw [pairRate, pauliFactor_eq]
  exact (integral_fermi_pair ε hT).2

/-- The decay of a particle and of a hole of the same energy add up to `(ε² + π²T²)/2`, the
relaxation rate of the occupation of the state. -/
theorem pairRate_add_pairRate_neg (hT : 0 < T) (ε : ℝ) :
    pairRate T ε + pairRate T (-ε) = (ε ^ 2 + π ^ 2 * T ^ 2) / 2 := by
  rw [pairRate_eq hT, pairRate_eq hT, neg_sq, neg_div, neg_neg, exp_neg]
  have := (exp_pos (ε / T)).ne'
  have : (1 : ℝ) + exp (ε / T) ≠ 0 := by positivity
  have : exp (ε / T) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The energy integral at zero temperature: the area of the energies with `ε₂` below the Fermi
surface and `ε₃`, `ε + ε₂ - ε₃` above it. -/
noncomputable def pairRateZero (ε : ℝ) : ℝ :=
  volume.real {p : ℝ × ℝ | p.1 < 0 ∧ 0 < p.2 ∧ 0 < ε + p.1 - p.2}

/-- **At zero temperature the rate is `ε²/2`** above the Fermi surface. -/
theorem pairRateZero_eq (hε : 0 ≤ ε) : pairRateZero ε = ε ^ 2 / 2 := by
  set S : Set (ℝ × ℝ) := {p | p.1 < 0 ∧ 0 < p.2 ∧ 0 < ε + p.1 - p.2} with hS
  have hm : MeasurableSet S := by
    refine (measurableSet_lt measurable_fst measurable_const).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_const
        ((measurable_const.add measurable_fst).sub measurable_snd)))
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S)
      = (Ioo (-ε) 0).indicator (fun x => ENNReal.ofReal (ε + x)) x := by
    intro x
    by_cases hx : x ∈ Ioo (-ε) 0
    · have e : Prod.mk x ⁻¹' S = Ioo 0 (ε + x) := by
        ext y
        simp only [hS, mem_preimage, mem_ofPred_eq, mem_Ioo, hx.2, true_and, sub_pos]
      rw [indicator_of_mem hx, e, Real.volume_Ioo, sub_zero]
    · have e : Prod.mk x ⁻¹' S = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy => hx ?_
        obtain ⟨h1, h2, h3⟩ := hy
        dsimp only at h1 h2 h3
        exact ⟨by linarith, h1⟩
      rw [indicator_of_notMem hx, e, measure_empty]
  have hint : IntegrableOn (fun x => ε + x) (Ioo (-ε) 0) :=
    ((continuous_const.add continuous_id).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have h : volume S = ENNReal.ofReal (ε ^ 2 / 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hm]
    simp only [hsec]
    rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => by
        simp only [Pi.zero_apply]
        linarith [hx.1]))]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_left (fun x => x), add_neg_cancel, add_zero,
      integral_id]
    ring
  rw [pairRateZero, ← hS, measureReal_def, h, ENNReal.toReal_ofReal (by positivity)]

/-- Below the Fermi surface nothing can decay at zero temperature. -/
theorem pairRateZero_of_nonpos (hε : ε ≤ 0) : pairRateZero ε = 0 := by
  have e : {p : ℝ × ℝ | p.1 < 0 ∧ 0 < p.2 ∧ 0 < ε + p.1 - p.2} = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨h1, h2, h3⟩ := hp
    linarith
  rw [pairRateZero, e, measureReal_empty]

/-- The rate at positive temperature tends to that at zero temperature. -/
theorem tendsto_pairRate (ε : ℝ) :
    Tendsto (fun T => pairRate T ε) (𝓝[>] 0) (𝓝 (pairRateZero ε)) := by
  have hnum : Tendsto (fun T : ℝ => ε ^ 2 + π ^ 2 * T ^ 2) (𝓝[>] 0) (𝓝 (ε ^ 2)) := by
    have hc : Continuous fun T : ℝ => ε ^ 2 + π ^ 2 * T ^ 2 := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hform : (fun T => (ε ^ 2 + π ^ 2 * T ^ 2) / (2 * (1 + exp (-(ε / T)))))
      =ᶠ[𝓝[>] 0] fun T => pairRate T ε := by
    filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    rw [pairRate_eq hT]
  refine Tendsto.congr' hform ?_
  rcases lt_trichotomy ε 0 with h | h | h
  · rw [pairRateZero_of_nonpos h.le]
    have hexp : Tendsto (fun T => exp (-(ε / T))) (𝓝[>] 0) atTop := by
      refine tendsto_exp_atTop.comp ?_
      refine (tendsto_inv_nhdsGT_zero.const_mul_atTop (neg_pos.2 h)).congr fun T => ?_
      ring
    exact hnum.div_atTop ((tendsto_atTop_add_const_left _ 1 hexp).const_mul_atTop two_pos)
  · rw [pairRateZero_of_nonpos h.le]
    have := hnum.div_const 4
    rw [h, zero_pow two_ne_zero, zero_div] at this
    refine this.congr fun T => ?_
    rw [h, zero_div, neg_zero, exp_zero]
    ring
  · rw [pairRateZero_eq h.le]
    have hexp : Tendsto (fun T => exp (-(ε / T))) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_exp_neg_atTop_nhds_zero.comp ?_
      exact (tendsto_inv_nhdsGT_zero.const_mul_atTop h).congr fun T => (div_eq_mul_inv ε T).symm
    have hden := (hexp.const_add 1).const_mul 2
    rw [add_zero, mul_one] at hden
    exact hnum.div hden two_ne_zero

/-- **The excitations are well defined**: the decay rate is small compared with the energy. -/
theorem tendsto_pairRateZero_div : Tendsto (fun ε => pairRateZero ε / ε) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ => ε / 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun ε : ℝ => ε / 2 := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [pairRateZero_eq hε.le]
  field_simp

/-- **The thermal average** of the rate over the window `-∂n/∂ε` is `π²T²/3`. -/
theorem average_pairRate (hT : 0 < T) :
    ∫ ε, fermiWeight (ε / T) / T * pairRate T ε = π ^ 2 * T ^ 2 / 3 := by
  set G : ℝ → ℝ := fun b => fermiWeight b * ((b ^ 2 + π ^ 2) * fermi (-b)) with hG
  have e : ∀ ε, fermiWeight (ε / T) / T * pairRate T ε = T / 2 * G (ε / T) := by
    intro ε
    have hf : fermi (-(ε / T)) = (1 + exp (-(ε / T)))⁻¹ := by
      rw [fermi, add_comm]
    rw [pairRate_eq hT, hG]
    dsimp only
    rw [hf]
    have := hT.ne'
    have : (1 : ℝ) + exp (-(ε / T)) ≠ 0 := by positivity
    field_simp
  have h2 : Integrable fun b => fermiWeight b * (b ^ 2 + π ^ 2) := by
    have h := (integrable_pow_mul_fermiWeight 2).add
      ((integrable_pow_mul_fermiWeight 0).const_mul (π ^ 2))
    refine h.congr (ae_of_all _ fun b => ?_)
    simp only [Pi.add_apply, pow_zero, one_mul]
    ring
  have hGi : Integrable G := by
    refine h2.mono' ?_ (ae_of_all _ fun b => ?_)
    · refine (continuous_fermiWeight.mul (((continuous_pow 2).add continuous_const).mul
        (continuous_fermi.comp continuous_neg))).aestronglyMeasurable
    · have hw := (fermiWeight_pos b).le
      have hq : 0 ≤ b ^ 2 + π ^ 2 := by positivity
      rw [hG]
      dsimp only
      rw [Real.norm_of_nonneg (mul_nonneg hw (mul_nonneg hq (fermi_pos _).le))]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hq (fermi_le_one _)) hw
  -- `w` is even and `f(-b) + f(b) = 1`
  have hsum : (∫ b, G b) + ∫ b, G (-b) = π ^ 2 / 3 + π ^ 2 := by
    have hGn : Integrable fun b => G (-b) := hGi.comp_neg
    rw [← integral_add hGi hGn]
    have e' : ∀ b, G b + G (-b) = b ^ 2 * fermiWeight b + π ^ 2 * fermiWeight b := fun b => by
      rw [hG]
      dsimp only
      rw [fermiWeight_neg, neg_neg, neg_sq, fermi_neg]
      ring
    have h0 : Integrable fermiWeight := by simpa using integrable_pow_mul_fermiWeight 0
    simp only [e']
    rw [integral_add (integrable_pow_mul_fermiWeight 2) (h0.const_mul _), integral_const_mul,
      integral_sq_mul_fermiWeight, integral_fermiWeight, mul_one]
  rw [integral_neg_eq_self G volume] at hsum
  simp only [e]
  rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos hT, smul_eq_mul]
  linear_combination T ^ 2 / 4 * hsum

end PhysicsMath.CondensedMatter.FermiLiquids

module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import PhysicsMath.StatisticalMechanics.QuantumTransport.Thermoelectric.Coefficients

/-!
# The Seebeck and Peltier effects

Near equilibrium a difference of temperature drives a current of charge. Without a current a
voltage `-S dT` builds up, with the **Seebeck coefficient** `S = L 1/(T L 0)`, and the heat that
flows then is `K dT` with the **heat conductance** `K = (L 2 - (L 1)²/L 0)/T`. At equal
temperatures a current of charge carries the heat `Π` per charge, the **Peltier coefficient**
`Π = L 1/L 0`. Onsager's symmetry is Kelvin's relation `Π = T S`.

## Physical assumptions
Those of `Conductor`: the reservoirs and the transmission are inputs; the transmission does not
depend on the voltage or the temperature. The statements about `S` and `K` need a positive
conductance `L 0`, which `transportCoefficient_zero_pos` gives.

Not covered: Thomson's effect, phonons.

## Main definitions
- `seebeckCoefficient`, `peltierCoefficient`, `openHeatConductance`

## Main results
- `exists_zero_current`: the voltage without a current, its slope `-S` and the heat flow `K`
- `tendsto_heatCurrent_div_landauerCurrent`: `J/I → Π` at equal temperatures
- `peltierCoefficient_eq_mul_seebeckCoefficient`: Kelvin's relation
- `openHeatConductance_nonneg`
- `seebeckCoefficient_eq_zero_of_symmetric`: no thermopower for a transmission that is even about
  `μ`

## References
- L. Onsager, *Reciprocal Relations in Irreversible Processes. I.*, Phys. Rev. **37**, 405 (1931)
- U. Sivan, Y. Imry, *Multichannel Landauer formula for thermoelectric transport with application
  to thermopower near the mobility edge*, Phys. Rev. B **33**, 551 (1986)
-/

@[expose] public section

open MeasureTheory Filter Real PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.QuantumTransport

/-- The **Seebeck coefficient** `S = L 1/(T L 0)`: the voltage per difference of temperature
without a current (`exists_zero_current`). -/
noncomputable def seebeckCoefficient (𝒯 : ℝ → ℝ) (μ T : ℝ) : ℝ :=
  transportCoefficient 𝒯 μ T 1 / (T * transportCoefficient 𝒯 μ T 0)

/-- The **Peltier coefficient** `Π = L 1/L 0`: the heat carried per charge at equal temperatures
(`tendsto_heatCurrent_div_landauerCurrent`). -/
noncomputable def peltierCoefficient (𝒯 : ℝ → ℝ) (μ T : ℝ) : ℝ :=
  transportCoefficient 𝒯 μ T 1 / transportCoefficient 𝒯 μ T 0

/-- The **heat conductance without a current** `K = (L 2 - (L 1)²/L 0)/T`
(`exists_zero_current`). -/
noncomputable def openHeatConductance (𝒯 : ℝ → ℝ) (μ T : ℝ) : ℝ :=
  (transportCoefficient 𝒯 μ T 2
    - transportCoefficient 𝒯 μ T 1 ^ 2 / transportCoefficient 𝒯 μ T 0) / T

variable {𝒯 : ℝ → ℝ} {μ T : ℝ}

/-- **Kelvin's relation** `Π = T S`. -/
theorem peltierCoefficient_eq_mul_seebeckCoefficient (𝒯 : ℝ → ℝ) (μ : ℝ) (hT : T ≠ 0) :
    peltierCoefficient 𝒯 μ T = T * seebeckCoefficient 𝒯 μ T := by
  rw [peltierCoefficient, seebeckCoefficient]
  field_simp

variable (hm : Measurable 𝒯) (h0 : ∀ E, 0 ≤ 𝒯 E) (h1 : ∀ E, 𝒯 E ≤ 1)
include hm h0 h1

/-- **The open circuit.** Near equilibrium there is a chemical potential `m t` of the left
reservoir at the temperature `t` for which no charge flows. Its slope is `-S`: the voltage is
`-S dT`. The heat current that flows then has the slope `K`. -/
theorem exists_zero_current (hT : 0 < T) (h : 0 < transportCoefficient 𝒯 μ T 0) :
    ∃ m : ℝ → ℝ, m T = μ ∧ (∀ᶠ t in 𝓝 T, landauerCurrent 𝒯 (m t) t μ T = 0) ∧
      HasDerivAt m (-seebeckCoefficient 𝒯 μ T) T ∧
      HasDerivAt (fun t => heatCurrent 𝒯 μ (m t) t μ T) (openHeatConductance 𝒯 μ T) T := by
  set a := transportCoefficient 𝒯 μ T 0 with ha
  set b := transportCoefficient 𝒯 μ T 1 with hb
  set F : ℝ × ℝ → ℝ := fun q => landauerCurrent 𝒯 q.2 q.1 μ T with hF
  set F' : ℝ × ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.snd ℝ ℝ ℝ
    + (b / T) • ContinuousLinearMap.fst ℝ ℝ ℝ with hF'
  have dF : HasStrictFDerivAt F F' (T, μ) := by
    have h := (hasStrictFDerivAt_landauerCurrent hm h0 h1 μ hT).comp (T, μ)
      ((hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (T, μ))).prodMk
        (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (T, μ))))
    exact h.congr_fderiv (ContinuousLinearMap.ext fun x => by simp [F', a, b])
  have inv : (F' ∘L .inr ℝ ℝ ℝ).IsInvertible :=
    ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 a h.ne'),
      ContinuousLinearMap.ext fun x => by simp [F', Units.smul_def]⟩
  have F0 : F (T, μ) = 0 := by simp [F, landauerCurrent]
  set m := dF.implicitFunctionOfProdDomain inv with hm'
  have mT : m T = μ :=
    (dF.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv).self_of_nhds.mp rfl
  have zero : ∀ᶠ t in 𝓝 T, landauerCurrent 𝒯 (m t) t μ T = 0 :=
    (dF.eventually_apply_implicitFunctionOfProdDomain inv).mono fun t ht => ht.trans F0
  have dm : HasDerivAt m (-seebeckCoefficient 𝒯 μ T) T := by
    have d := (dF.hasStrictFDerivAt_implicitFunctionOfProdDomain inv).hasFDerivAt.hasDerivAt
    refine d.congr_deriv ?_
    set s := -seebeckCoefficient 𝒯 μ T with hs
    have key : F' ∘L .inl ℝ ℝ ℝ = -((F' ∘L .inr ℝ ℝ ℝ)
        ∘L ContinuousLinearMap.toSpanSingleton ℝ s) := by
      refine ContinuousLinearMap.ext_ring ?_
      have hT' := hT.ne'
      have ha' := h.ne'
      simp [F', hs, seebeckCoefficient, ← ha, ← hb]
      field_simp
    simp only [key, ContinuousLinearMap.comp_neg, neg_neg]
    rw [← ContinuousLinearMap.comp_assoc, inv.inverse_comp_self, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.toSpanSingleton_apply_one]
  refine ⟨m, mT, zero, dm, ?_⟩
  have hJ := (hasStrictFDerivAt_heatCurrent hm h0 h1 μ hT).hasFDerivAt
  rw [← mT] at hJ
  have d := hJ.comp_hasDerivAt (f := fun t => (m t, t)) T (dm.prodMk (hasDerivAt_id T))
  rw [mT] at d
  refine d.congr_deriv ?_
  have hT' := hT.ne'
  have ha' := h.ne'
  simp [seebeckCoefficient, openHeatConductance, ← ha, ← hb]
  field_simp
  ring

/-- **The Peltier effect**: at equal temperatures the heat carried per charge tends to `Π` when the
voltage tends to zero. -/
theorem tendsto_heatCurrent_div_landauerCurrent (hT : 0 < T)
    (h : transportCoefficient 𝒯 μ T 0 ≠ 0) :
    Tendsto (fun m => heatCurrent 𝒯 μ m T μ T / landauerCurrent 𝒯 m T μ T) (𝓝[≠] μ)
      (𝓝 (peltierCoefficient 𝒯 μ T)) := by
  have hI := (hasDerivAt_landauerCurrent_chemicalPotential hm h0 h1 μ hT).tendsto_slope
  have hJ := (hasDerivAt_heatCurrent_chemicalPotential hm h0 h1 μ hT).tendsto_slope
  refine (hJ.div hI h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hne
  have I0 : landauerCurrent 𝒯 μ T μ T = 0 := by simp [landauerCurrent]
  have J0 : heatCurrent 𝒯 μ μ T μ T = 0 := by simp [heatCurrent]
  rw [Pi.div_apply, slope_def_field, slope_def_field, I0, J0, sub_zero, sub_zero,
    div_div_div_cancel_right₀ (sub_ne_zero.2 hne)]

/-- The heat conductance without a current is not negative. -/
theorem openHeatConductance_nonneg (hT : 0 < T) : 0 ≤ openHeatConductance 𝒯 μ T := by
  have h := transportCoefficient_sq_le hm h0 h1 μ hT
  have a0 : 0 ≤ transportCoefficient 𝒯 μ T 0 := transportCoefficient_even_nonneg h0 μ hT 0
  refine div_nonneg (sub_nonneg.2 ?_) hT.le
  rcases a0.eq_or_lt with ha | ha
  · rw [← ha, div_zero]
    exact transportCoefficient_even_nonneg h0 μ hT 1
  · rw [div_le_iff₀ ha]
    linear_combination h

omit hm h0 h1 in
/-- If the transmission is even about `μ`, the coefficient `L 1` vanishes, and with it the
Seebeck coefficient. -/
theorem seebeckCoefficient_eq_zero_of_symmetric (h : ∀ x, 𝒯 (μ - x) = 𝒯 (μ + x)) (T : ℝ) :
    seebeckCoefficient 𝒯 μ T = 0 := by
  have odd : transportCoefficient 𝒯 μ T 1 = 0 := by
    set F := fun x => 𝒯 (μ + x) * x * (fermiWeight (x / T) / T) with hF
    have shift : ∫ E, 𝒯 E * (E - μ) ^ 1 * (fermiWeight ((E - μ) / T) / T) = ∫ x, F x := by
      rw [← integral_sub_right_eq_self F μ]
      simp only [hF, add_sub_cancel, pow_one]
    have neg : ∫ x, F x = -∫ x, F x := by
      conv_lhs => rw [← integral_neg_eq_self F]
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hF, ← sub_eq_add_neg, h, neg_div, fermiWeight_neg]
      ring
    rw [transportCoefficient, shift, self_eq_neg.1 neg, mul_zero]
  rw [seebeckCoefficient, odd, zero_div]

end PhysicsMath.StatisticalMechanics.QuantumTransport

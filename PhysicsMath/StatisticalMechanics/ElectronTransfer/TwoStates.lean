module

public import PhysicsMath.Mathematics.GaussianTilt
public import PhysicsMath.StatisticalMechanics.GrandCanonical.Density

/-!
# Two electronic states and the gap between them

Classical nuclei move on the energy surface `H` (the electron on the donor) or `H + X` (the
electron on the acceptor). The canonical distributions of the two states are then related by
`ρ_P = e^{-(X - ΔF)/T} ρ_R`, `ΔF = F_P - F_R`, also for the distributions of the gap `X` alone:
the free energies of the two states as functions of the gap differ by the gap (Warshel;
Tachiya). If `X` is Gaussian in the first state, it is Gaussian in the second one with the same
variance `s²` and a mean that is lower by `s²/T`; the two free energy curves are parabolas
(Marcus) with the reorganization energy `λ = s²/2T`.

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **Classical nuclei** with a measure `μ` on their phase space and two energy functions; each
  electronic state is in thermal equilibrium (`k_B = 1`).
- The Gaussian distribution of the gap, where it is assumed, is an **approximation** that holds
  exactly for harmonic coordinates with a linear gap (see `OscillatorBath.lean`).

## Main definitions
- `canonicalLaw`, `configFreeEnergy`, `gapFreeEnergy`, `reorganizationEnergy`

## Main results
- `integral_exp_neg_gap`: `⟨e^{-X/T}⟩_R = e^{-ΔF/T}`
- `canonicalLaw_add_eq_withDensity`, `map_canonicalLaw_add`: `ρ_P = e^{-(X - ΔF)/T} ρ_R`
- `gapFreeEnergy_sub_gapFreeEnergy`: **the two free energies differ by the gap**
- `gaussian_gap`: a Gaussian gap in one state is Gaussian in the other one
- `gapFreeEnergy_gaussian`: **Marcus's parabolas**

## References
- R. A. Marcus, *On the Theory of Oxidation-Reduction Reactions Involving Electron Transfer. I*,
  J. Chem. Phys. **24**, 966 (1956), doi 10.1063/1.1742723
- A. Warshel, *Dynamics of reactions in polar solvents. Semiclassical trajectory studies of
  electron-transfer and proton-transfer reactions*, J. Phys. Chem. **86**, 2218 (1982),
  doi 10.1021/j100209a016
- M. Tachiya, *Relation between the electron-transfer rate and the free energy change of
  reaction*, J. Phys. Chem. **93**, 7050 (1989), doi 10.1021/j100357a005
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.GrandCanonical
open scoped NNReal ENNReal

namespace PhysicsMath.StatisticalMechanics.ElectronTransfer

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {H X : Ω → ℝ}
  {T ΔF m : ℝ} {v : ℝ≥0}

/-- **The canonical distribution** `e^{-H/T} μ / Z` of the nuclei on the energy surface `H`. -/
noncomputable def canonicalLaw (μ : Measure Ω) (T : ℝ) (H : Ω → ℝ) : Measure Ω :=
  μ.tilted fun ω => -H ω / T

/-- **The free energy** `-T ln ∫ e^{-H/T} dμ` of the nuclei on the energy surface `H`. -/
noncomputable def configFreeEnergy (μ : Measure Ω) (T : ℝ) (H : Ω → ℝ) : ℝ :=
  -(T * log (statePartitionFunction μ H T⁻¹))

private theorem neg_div_eq_neg_inv_mul (a T : ℝ) : -a / T = -T⁻¹ * a := by ring

/-- The statistical weight can be integrated: then the partition function is positive and the
free energy is its logarithm. -/
theorem exp_neg_configFreeEnergy_div [NeZero μ] (hT : T ≠ 0)
    (h : Integrable (fun ω => exp (-H ω / T)) μ) :
    exp (-configFreeEnergy μ T H / T) = ∫ ω, exp (-H ω / T) ∂μ := by
  have e : statePartitionFunction μ H T⁻¹ = ∫ ω, exp (-H ω / T) ∂μ := by
    simp only [statePartitionFunction, neg_div_eq_neg_inv_mul]
  rw [configFreeEnergy, neg_neg, mul_div_cancel_left₀ _ hT, e, exp_log (integral_exp_pos h)]

private theorem integrable_add_gap (hP : Integrable (fun ω => exp (-(H ω + X ω) / T)) μ) :
    Integrable (fun ω => exp (((fun ω => -H ω / T) + fun ω => -X ω / T) ω)) μ := by
  refine hP.congr (ae_of_all _ fun ω => ?_)
  simp only [Pi.add_apply]
  congr 1
  ring

/-- The distribution of the second state is that of the first one, tilted by `-X/T`. -/
theorem canonicalLaw_add (hR : Integrable (fun ω => exp (-H ω / T)) μ) (X : Ω → ℝ) :
    canonicalLaw μ T (H + X) = (canonicalLaw μ T H).tilted fun ω => -X ω / T := by
  rw [canonicalLaw, canonicalLaw, tilted_tilted hR]
  congr 1
  funext ω
  rw [Pi.add_apply, Pi.add_apply]
  ring

/-- **The free energy of the reaction from the distribution of the first state**:
`⟨e^{-X/T}⟩_R = e^{-ΔF/T}`, `ΔF = F_P - F_R`. -/
theorem integral_exp_neg_gap [NeZero μ] (hT : T ≠ 0)
    (hR : Integrable (fun ω => exp (-H ω / T)) μ)
    (hP : Integrable (fun ω => exp (-(H ω + X ω) / T)) μ) :
    ∫ ω, exp (-X ω / T) ∂canonicalLaw μ T H
      = exp (-(configFreeEnergy μ T (H + X) - configFreeEnergy μ T H) / T) := by
  have e : ∫ ω, exp (((fun ω => -H ω / T) + fun ω => -X ω / T) ω) ∂μ
      = ∫ ω, exp (-(H + X) ω / T) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply]
    congr 1
    ring
  rw [canonicalLaw, integral_exp_tilted, e, ← exp_neg_configFreeEnergy_div hT hR,
    ← exp_neg_configFreeEnergy_div hT (H := H + X) hP, ← exp_sub]
  congr 1
  ring

/-- **The relation between the two distributions**, `ρ_P = e^{-(X - ΔF)/T} ρ_R`. -/
theorem canonicalLaw_add_eq_withDensity [NeZero μ] (hT : T ≠ 0)
    (hR : Integrable (fun ω => exp (-H ω / T)) μ)
    (hP : Integrable (fun ω => exp (-(H ω + X ω) / T)) μ) :
    canonicalLaw μ T (H + X) = (canonicalLaw μ T H).withDensity fun ω => ENNReal.ofReal
      (exp (-(X ω - (configFreeEnergy μ T (H + X) - configFreeEnergy μ T H)) / T)) := by
  have e := integral_exp_neg_gap hT hR hP
  rw [canonicalLaw_add hR, Measure.tilted]
  congr 1
  funext ω
  rw [e, ← exp_sub]
  congr 2
  ring

/-- The same relation for the distributions of the gap alone. -/
theorem map_canonicalLaw_add [NeZero μ] (hT : T ≠ 0) (hX : Measurable X)
    (hR : Integrable (fun ω => exp (-H ω / T)) μ)
    (hP : Integrable (fun ω => exp (-(H ω + X ω) / T)) μ) :
    (canonicalLaw μ T (H + X)).map X = ((canonicalLaw μ T H).map X).withDensity fun x =>
      ENNReal.ofReal
        (exp (-(x - (configFreeEnergy μ T (H + X) - configFreeEnergy μ T H)) / T)) := by
  rw [canonicalLaw_add_eq_withDensity hT hR hP]
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hX hs, withDensity_apply _ (hX hs), withDensity_apply _ hs,
    setLIntegral_map hs (by fun_prop) hX]

/-- **The free energy of a state as a function of the gap**, `F - T ln p(x)`, for the density `p`
of the gap. -/
noncomputable def gapFreeEnergy (F T : ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ := F - T * log (p x)

/-- The density of the gap in the second state. -/
theorem map_canonicalLaw_add_of_density [NeZero μ] (hT : T ≠ 0) (hX : Measurable X)
    (hR : Integrable (fun ω => exp (-H ω / T)) μ)
    (hP : Integrable (fun ω => exp (-(H ω + X ω) / T)) μ) {p : ℝ → ℝ} (hpm : Measurable p)
    (hp0 : ∀ x, 0 ≤ p x)
    (hp : (canonicalLaw μ T H).map X = volume.withDensity fun x => ENNReal.ofReal (p x)) :
    (canonicalLaw μ T (H + X)).map X = volume.withDensity fun x => ENNReal.ofReal
      (p x * exp (-(x - (configFreeEnergy μ T (H + X) - configFreeEnergy μ T H)) / T)) := by
  rw [map_canonicalLaw_add hT hX hR hP, hp, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hp0 x)]

/-- **The free energies of the two states, as functions of the gap, differ by the gap**: with the
density `p` of the gap in the first state, that of the second state is `p e^{-(x - ΔF)/T}` (see
`map_canonicalLaw_add_of_density`), and the free energies at `x` differ by `x`. -/
theorem gapFreeEnergy_sub_gapFreeEnergy (hT : T ≠ 0) {FR FP : ℝ} {p : ℝ → ℝ} {x : ℝ}
    (hp : p x ≠ 0) :
    gapFreeEnergy FP T (fun x => p x * exp (-(x - (FP - FR)) / T)) x - gapFreeEnergy FR T p x
      = x := by
  rw [gapFreeEnergy, gapFreeEnergy, log_mul hp (exp_ne_zero _), log_exp]
  field_simp
  ring

/-! ### A Gaussian gap -/

/-- **The reorganization energy** `λ = s²/2T` from the variance `s²` of the gap. -/
noncomputable def reorganizationEnergy (v : ℝ≥0) (T : ℝ) : ℝ := v / (2 * T)

/-- A system whose gap has a Gaussian distribution has a nonzero phase space measure. -/
private theorem neZero_of_gaussian (hg : (canonicalLaw μ T H).map X = gaussianReal m v) :
    NeZero μ := ⟨fun h => by
  rw [h, canonicalLaw, tilted_zero_measure, Measure.map_zero] at hg
  exact IsProbabilityMeasure.ne_zero (gaussianReal m v) hg.symm⟩

/-- **A gap that is Gaussian in one state is Gaussian in the other one**, with the same variance
`s²` and the mean lowered by `s²/T`; and the mean in the first state is `ΔF + λ`, hence that in
the second one is `ΔF - λ`. -/
theorem gaussian_gap (hT : T ≠ 0) (hX : Measurable X)
    (hR : Integrable (fun ω => exp (-H ω / T)) μ)
    (hP : Integrable (fun ω => exp (-(H ω + X ω) / T)) μ)
    (hg : (canonicalLaw μ T H).map X = gaussianReal m v)
    (hΔ : ΔF = configFreeEnergy μ T (H + X) - configFreeEnergy μ T H) :
    m = ΔF + reorganizationEnergy v T
      ∧ (canonicalLaw μ T (H + X)).map X = gaussianReal (ΔF - reorganizationEnergy v T) v := by
  have := neZero_of_gaussian hg
  have hmgf : ∫ x, exp (-T⁻¹ * x) ∂gaussianReal m v
      = exp (m * -T⁻¹ + v * (-T⁻¹) ^ 2 / 2) := congrFun mgf_id_gaussianReal _
  have h1 : ∫ x, exp (-T⁻¹ * x) ∂gaussianReal m v = exp (-ΔF / T) := by
    rw [hΔ, ← integral_exp_neg_gap hT hR hP, ← hg,
      integral_map hX.aemeasurable (by fun_prop)]
    simp only [neg_div_eq_neg_inv_mul]
  have hF : ΔF = m - reorganizationEnergy v T := by
    have e := exp_injective (h1.symm.trans hmgf)
    rw [reorganizationEnergy]
    field_simp at e ⊢
    linear_combination -e
  refine ⟨by rw [hF, sub_add_cancel], ?_⟩
  have htilt : (canonicalLaw μ T (H + X)).map X
      = (gaussianReal m v).tilted fun x => -T⁻¹ * x := by
    rw [map_canonicalLaw_add hT hX hR hP, hg, Measure.tilted, h1, ← hΔ]
    congr 1
    funext x
    rw [← exp_sub]
    congr 2
    ring
  rw [htilt, gaussianReal_tilted_mul]
  congr 1
  rw [hF, reorganizationEnergy]
  ring

/-- **Marcus's parabolas**: for a Gaussian gap with the mean `m` and the variance `2λT` the free
energy of the state is `F + (x - m)²/4λ + (T/2) ln(4πλT)`. -/
theorem gapFreeEnergy_gaussian {lam F : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hv : (v : ℝ) = 2 * lam * T) (x : ℝ) :
    gapFreeEnergy F T (gaussianPDFReal m v) x
      = F + (x - m) ^ 2 / (4 * lam) + T / 2 * log (4 * π * lam * T) := by
  have h4 : 0 < 4 * π * lam * T := by positivity
  have e : 2 * π * (v : ℝ) = 4 * π * lam * T := by
    rw [hv]
    ring
  rw [gapFreeEnergy, gaussianPDFReal, e, log_mul (inv_ne_zero (sqrt_pos.2 h4).ne')
    (exp_ne_zero _), log_inv, log_sqrt h4.le, log_exp, hv]
  have := hlam.ne'
  have := hT.ne'
  field_simp
  ring

end PhysicsMath.StatisticalMechanics.ElectronTransfer

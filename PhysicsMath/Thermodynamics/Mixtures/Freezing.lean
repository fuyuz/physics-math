module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.ConstantOfDerivZero

/-!
# Freezing point depression and boiling point elevation

A pure solid, or the vapour of the solvent alone, is in equilibrium with an ideal solution whose
mole fraction of solvent is `x`. With a constant latent heat `L`, `ln x = -L (1/T - 1/T₀)` for the
freezing point and `ln x = L (1/T - 1/T₀)` for the boiling point. So the freezing point falls and
the boiling point rises, by `T₀²/L` per mole fraction `1 - x` of dissolved substance, whatever
that substance is.

## Physical assumptions
- **Ideal solution**: the chemical potential of the solvent is `μ(T) + T ln x`, with `μ` that of
  the pure liquid, at a fixed pressure. An input and an approximation.
- The other phase consists of the solvent alone, with the chemical potential `ν(T)`.
- **The equation of Gibbs and Helmholtz** `(Δg/T)' = -L/T²` for the difference `Δg` of the chemical
  potentials of the two pure phases, with a **constant latent heat** `L` per particle
  (approximation). `Δg = μ - ν` with the heat of fusion for freezing, `Δg = ν - μ` with the heat
  of vaporization for boiling.
- Units `k_B = 1`, so that `L` is a temperature: a molar latent heat divided by the gas constant.

## Main results
- `gibbs_energy_of_transition`: `Δg/T = L (1/T - 1/T₀)`
- `log_fraction_of_freezing`, `log_fraction_of_boiling`
- `log_eq_iff_eq_transitionTemperature`: the equation has one solution `T`
- `freezingTemperature_lt`, `lt_boilingTemperature`
- `hasDerivAt_transitionTemperature`: the slopes `∓T₀²/L`
- `water_freezing_slope`, `water_boiling_slope`: `1.86` and `0.51` kelvin per mole in a kilogram

## Not covered
Latent heats that depend on the temperature, and dissolved substances that enter the other
phase.

## References
- J. H. van 't Hoff, *Die Rolle des osmotischen Druckes in der Analogie zwischen Lösungen und
  Gasen*, Z. Phys. Chem. **1U**, 481 (1887)
-/

@[expose] public section

open Real Set PhysicsMath.Mathematics

namespace PhysicsMath.Thermodynamics.Mixtures

/-- Equilibrium of the solvent between a phase of the solvent alone, with the chemical potential
`ν`, and an ideal solution with the mole fraction `x` of solvent, whose pure liquid has `μ`. -/
def IsSolventEquilibrium (ν μ : ℝ → ℝ) (x T : ℝ) : Prop :=
  ν T = μ T + T * log x

/-- From the equation of Gibbs and Helmholtz with a constant latent heat `L`, and `Δg T₀ = 0`:
`Δg/T = L (1/T - 1/T₀)`, on an interval of temperatures. -/
theorem gibbs_energy_of_transition {Δg : ℝ → ℝ} {L T₀ T : ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hI' : IsPreconnected I) (h0 : (0 : ℝ) ∉ I)
    (hd : ∀ τ ∈ I, HasDerivAt (fun τ => Δg τ / τ) (-L / τ ^ 2) τ) (hT₀ : T₀ ∈ I)
    (hΔ : Δg T₀ = 0) (hT : T ∈ I) : Δg T / T = L * (T⁻¹ - T₀⁻¹) := by
  have h : ∀ τ ∈ I, HasDerivAt (fun τ => Δg τ / τ - L * τ⁻¹) 0 τ := by
    intro τ hτ
    have hτ0 : τ ≠ 0 := fun h => h0 (h ▸ hτ)
    refine ((hd τ hτ).sub ((hasDerivAt_inv hτ0).const_mul L)).congr_deriv ?_
    ring
  have := eq_of_hasDerivAt_zero hI hI' h hT hT₀
  rw [hΔ, zero_div, zero_sub] at this
  linear_combination this

/-- **The freezing point of a solution**: `ln x = -L (1/T - 1/T₀)`, with `ν` the chemical potential
of the pure solid and `L` the heat of fusion. -/
theorem log_fraction_of_freezing {ν μ : ℝ → ℝ} {L T₀ T x : ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hI' : IsPreconnected I) (h0 : (0 : ℝ) ∉ I)
    (hd : ∀ τ ∈ I, HasDerivAt (fun τ => (μ τ - ν τ) / τ) (-L / τ ^ 2) τ) (hT₀ : T₀ ∈ I)
    (hm : μ T₀ = ν T₀) (hT : T ∈ I) (h : IsSolventEquilibrium ν μ x T) :
    log x = -L * (T⁻¹ - T₀⁻¹) := by
  have hg := gibbs_energy_of_transition (Δg := fun τ => μ τ - ν τ) hI hI' h0 hd hT₀
    (sub_eq_zero.2 hm) hT
  have hT0 : T ≠ 0 := fun h => h0 (h ▸ hT)
  have e : (μ T - ν T) / T = -log x := by
    rw [div_eq_iff hT0, h]
    ring
  rw [e] at hg
  linear_combination -hg

/-- **The boiling point of a solution**: `ln x = L (1/T - 1/T₀)`, with `ν` the chemical potential
of the vapour of the solvent at the fixed pressure and `L` the heat of vaporization. -/
theorem log_fraction_of_boiling {ν μ : ℝ → ℝ} {L T₀ T x : ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hI' : IsPreconnected I) (h0 : (0 : ℝ) ∉ I)
    (hd : ∀ τ ∈ I, HasDerivAt (fun τ => (ν τ - μ τ) / τ) (-L / τ ^ 2) τ) (hT₀ : T₀ ∈ I)
    (hm : ν T₀ = μ T₀) (hT : T ∈ I) (h : IsSolventEquilibrium ν μ x T) :
    log x = L * (T⁻¹ - T₀⁻¹) := by
  have hg := gibbs_energy_of_transition (Δg := fun τ => ν τ - μ τ) hI hI' h0 hd hT₀
    (sub_eq_zero.2 hm) hT
  have hT0 : T ≠ 0 := fun h => h0 (h ▸ hT)
  have e : (ν T - μ T) / T = log x := by
    rw [div_eq_iff hT0, h]
    ring
  rw [e] at hg
  exact hg

/-- The temperature `(1/T₀ - ln x / L)⁻¹` at which a solution with the mole fraction `x` of solvent
freezes. With `-L` in place of `L` it is the temperature at which it boils. -/
noncomputable def transitionTemperature (L T₀ x : ℝ) : ℝ := (T₀⁻¹ - log x / L)⁻¹

variable {L T₀ T x : ℝ}

/-- The equation `ln x = -L (1/T - 1/T₀)` has exactly one solution. -/
theorem log_eq_iff_eq_transitionTemperature (hL : L ≠ 0) :
    log x = -L * (T⁻¹ - T₀⁻¹) ↔ T = transitionTemperature L T₀ x := by
  rw [transitionTemperature, ← inv_eq_iff_eq_inv, eq_sub_iff_add_eq]
  constructor
  · intro h
    rw [h]
    field_simp
    ring
  · intro h
    rw [← h]
    field_simp
    ring

/-- **The freezing point falls.** -/
theorem freezingTemperature_lt (hL : 0 < L) (hT₀ : 0 < T₀) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < transitionTemperature L T₀ x ∧ transitionTemperature L T₀ x < T₀ := by
  have h : log x / L < 0 := div_neg_of_neg_of_pos (log_neg hx.1 hx.2) hL
  have h1 : T₀⁻¹ < T₀⁻¹ - log x / L := by linarith
  have h2 := inv_pos.2 hT₀
  refine ⟨inv_pos.2 (h2.trans h1), ?_⟩
  have h3 := inv_strictAnti₀ h2 h1
  rwa [inv_inv] at h3

/-- **The boiling point rises**, as long as the equation has a solution, `x > exp (-L/T₀)`. -/
theorem lt_boilingTemperature (hL : 0 < L) (hT₀ : 0 < T₀) (hx : x < 1)
    (hx' : exp (-L / T₀) < x) : T₀ < transitionTemperature (-L) T₀ x := by
  have hx0 : 0 < x := (exp_pos _).trans hx'
  have h : log x / -L > 0 := div_pos_of_neg_of_neg (log_neg hx0 hx) (neg_neg_of_pos hL)
  have h1 : T₀⁻¹ - log x / -L < T₀⁻¹ := by linarith
  have h2 : 0 < T₀⁻¹ - log x / -L := by
    have h3 := log_lt_log (exp_pos _) hx'
    rw [log_exp] at h3
    have e : T₀⁻¹ - log x / -L = (log x - -L / T₀) / L := by
      field_simp
      ring
    rw [e]
    exact div_pos (sub_pos.2 h3) hL
  have h4 := inv_strictAnti₀ h2 h1
  rwa [inv_inv] at h4

/-- **The slope** `-T₀²/L` of the transition temperature in the mole fraction `c = 1 - x` of the
dissolved substance, at `c = 0`. It depends on the solvent alone. For boiling, `-L` in place of
`L`, it is `T₀²/L`. -/
theorem hasDerivAt_transitionTemperature (hL : L ≠ 0) (hT₀ : T₀ ≠ 0) :
    HasDerivAt (fun c => transitionTemperature L T₀ (1 - c)) (-(T₀ ^ 2 / L)) 0 := by
  have h1 : HasDerivAt (fun c : ℝ => log (1 - c)) (-1) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_sub 1).log (by norm_num)).congr_deriv (by norm_num)
  have h2 := (h1.div_const L).const_sub T₀⁻¹
  have h0 : T₀⁻¹ - log (1 - 0) / L ≠ 0 := by simpa using inv_ne_zero hT₀
  refine (h2.inv h0).congr_deriv ?_
  rw [sub_zero, log_one, zero_div, sub_zero]
  field_simp

/-- The slope per molality: for `b` moles of dissolved substance in a kilogram of a solvent with
the molar mass `M` (in kilograms), `x = 1/(1 + M b)`. -/
theorem hasDerivAt_transitionTemperature_molality (hL : L ≠ 0) (hT₀ : T₀ ≠ 0) (M : ℝ) :
    HasDerivAt (fun b => transitionTemperature L T₀ (1 + M * b)⁻¹) (-(T₀ ^ 2 / L * M)) 0 := by
  have hc : HasDerivAt (fun b : ℝ => 1 - (1 + M * b)⁻¹) M 0 :=
    (((((hasDerivAt_id' (0 : ℝ)).const_mul M).const_add 1).inv (by simp)).const_sub 1
      ).congr_deriv (by simp)
  have h0 : (fun b : ℝ => 1 - (1 + M * b)⁻¹) 0 = 0 := by simp
  have h := (h0 ▸ hasDerivAt_transitionTemperature hL hT₀).comp 0 hc
  refine (h.congr_of_eventuallyEq (.of_forall fun b => ?_)).congr_deriv (neg_mul _ _)
  simp

/-- **Water freezes lower by `1.86` kelvin per mole of dissolved particles in a kilogram**, from
`T₀ = 273.15 K`, the heat of fusion `6010 J/mol`, the gas constant `8.314 J/(mol K)` and the molar
mass `18.015 g/mol`. -/
theorem water_freezing_slope : ∃ s : ℝ, 1.85 < s ∧ s < 1.87 ∧ HasDerivAt
    (fun b => transitionTemperature (6010 / 8.314) 273.15 (1 + 0.018015 * b)⁻¹) (-s) 0 :=
  ⟨273.15 ^ 2 / (6010 / 8.314) * 0.018015, by norm_num, by norm_num,
    hasDerivAt_transitionTemperature_molality (by norm_num) (by norm_num) _⟩

/-- **Water boils higher by `0.51` kelvin per mole of dissolved particles in a kilogram**, from
`T₀ = 373.15 K` and the heat of vaporization `40660 J/mol`. -/
theorem water_boiling_slope : ∃ s : ℝ, 0.51 < s ∧ s < 0.52 ∧ HasDerivAt
    (fun b => transitionTemperature (-(40660 / 8.314)) 373.15 (1 + 0.018015 * b)⁻¹) s 0 := by
  refine ⟨373.15 ^ 2 / (40660 / 8.314) * 0.018015, by norm_num, by norm_num, ?_⟩
  refine (hasDerivAt_transitionTemperature_molality (by norm_num) (by norm_num)
    _).congr_deriv ?_
  rw [div_neg, neg_mul, neg_neg]

end PhysicsMath.Thermodynamics.Mixtures

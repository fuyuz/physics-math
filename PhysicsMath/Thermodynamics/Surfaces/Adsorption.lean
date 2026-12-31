module

public import PhysicsMath.StatisticalMechanics.GrandCanonical.Examples.SingleSite
public import PhysicsMath.Thermodynamics.PhaseRule.GibbsDuhem

/-!
# Gibbs' adsorption equation and Szyszkowski's equation

The excess of energy, entropy and matter that belongs to a surface is an extensive function of the
area `A`. The same homogeneity argument as for a phase gives `dσ = -s dT - ∑ Γᵢ dμᵢ`, with the
surface tension `σ`, the excess entropy `s` and the excess amounts `Γᵢ` per area. For independent
adsorption sites in equilibrium with an ideal solution of the concentration `c` this gives
Langmuir's isotherm `Γ = n K c/(1 + K c)` and Szyszkowski's equation `σ = σ₀ - T n ln (1 + K c)`.

## Physical assumptions
- The surface excess is described by an **extensive** entropy of `(U, A, N)` (Gibbs' dividing
  surface), with `σ = -T ∂S/∂A`. Which surface is chosen as the dividing one is part of the input.
- For Szyszkowski: `n` **independent sites** per area that hold at most one particle
  (`GrandCanonical/Examples/SingleSite.lean`, with the principle of maximum entropy), and an
  **ideal solution**, `μ = μ₀ + T ln c`. Inputs that describe the system.
- Units `k_B = 1`.

## Main results
- `gibbs_adsorption`
- `meanNumber_site_ideal`: the occupation of a site is `K c/(1 + K c)`
- `hasDerivAt_szyszkowski`, `szyszkowski_gibbs`: Szyszkowski's tension obeys Gibbs' equation with
  Langmuir's amount

## Not covered
Interaction between adsorbed particles and the choice of the dividing surface.

## References
- J. W. Gibbs, *On the Equilibrium of Heterogeneous Substances*, Trans. Conn. Acad. Arts Sci.
  **3**, 108 and 343 (1875–1878)
- B. v. Szyszkowski, *Experimentelle Studien über kapillare Eigenschaften der wässerigen
  Lösungen von Fettsäuren*, Z. Phys. Chem. **64U**, 385 (1908)
- I. Langmuir, *The Adsorption of Gases on Plane Surfaces of Glass, Mica and Platinum*, J. Am.
  Chem. Soc. **40**, 1361 (1918)
-/

@[expose] public section

open Real Filter Finset PhysicsMath.Thermodynamics.Equilibrium PhysicsMath.Thermodynamics.PhaseRule
open PhysicsMath.StatisticalMechanics.GrandCanonical
open PhysicsMath.StatisticalMechanics.GrandCanonical.Examples.SingleSite
open PhysicsMath.StatisticalMechanics.Canonical
open scoped Topology

namespace PhysicsMath.Thermodynamics.Surfaces

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The surface tension `σ = -T ∂S/∂A` of the surface excess with the entropy `S (U, A, N)`: minus
the "pressure" of the variables with the area in place of the volume. -/
noncomputable def surfaceTension (S : MixtureState ι → ℝ) (X : MixtureState ι) : ℝ :=
  -pressure S X

/-- **Gibbs' adsorption equation** `dσ = -s dT - ∑ Γᵢ dμᵢ`: along a differentiable path of surface
states, with the excess entropy `s = S/A` and the excess amounts `Γᵢ = Nᵢ/A` per area. -/
theorem gibbs_adsorption {D : Set (MixtureState ι)} {S : MixtureState ι → ℝ}
    (hS : IsExtensive D S) {γ : ℝ → MixtureState ι} {t : ℝ} (hγ : ∀ᶠ r in 𝓝 t, γ r ∈ D)
    (hT : invTemperature S (γ t) ≠ 0) {γ' : MixtureState ι} (h : HasDerivAt γ γ' t)
    {T' σ' : ℝ} {μ' : ι → ℝ} (hT' : HasDerivAt (fun r => temperature S (γ r)) T' t)
    (hσ' : HasDerivAt (fun r => surfaceTension S (γ r)) σ' t)
    (hμ' : ∀ i, HasDerivAt (fun r => chemicalPotential S (γ r) i) (μ' i) t)
    (hA : (γ t).2.1 ≠ 0) :
    σ' = -(S (γ t) / (γ t).2.1 * T') - ∑ i, (γ t).2.2 i / (γ t).2.1 * μ' i := by
  have hp : HasDerivAt (fun r => pressure S (γ r)) (-σ') t := by
    have := hσ'.neg
    refine this.congr_of_eventuallyEq (.of_forall fun r => ?_)
    simp [surfaceTension]
  have key := gibbs_duhem hS hγ hT h hT' hp hμ'
  have e : ∑ i, (γ t).2.2 i / (γ t).2.1 * μ' i = (∑ i, (γ t).2.2 i * μ' i) / (γ t).2.1 := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _
  rw [e]
  field_simp
  linear_combination key

/-! ### Independent sites -/

variable {T ε μ₀ n c σ₀ : ℝ}

/-- The binding constant `K = e^{(μ₀ - ε)/T}` of a site of energy `ε` in a solution with the
chemical potential `μ₀ + T ln c`. -/
noncomputable def bindingConstant (T ε μ₀ : ℝ) : ℝ := exp (T⁻¹ * (μ₀ - ε))

theorem bindingConstant_pos (T ε μ₀ : ℝ) : 0 < bindingConstant T ε μ₀ := exp_pos _

private theorem exp_site (hT : T ≠ 0) (hc : 0 < c) :
    exp (-T⁻¹ * (ε - (μ₀ + T * log c))) = bindingConstant T ε μ₀ * c := by
  have e : -T⁻¹ * (ε - (μ₀ + T * log c)) = T⁻¹ * (μ₀ - ε) + log c := by
    field_simp
    ring
  rw [e, exp_add, exp_log hc, bindingConstant]

/-- The partition function of a site is `1 + K c`. -/
theorem grandPartitionFunction_site_ideal (hT : T ≠ 0) (hc : 0 < c) :
    grandPartitionFunction (energy ε) number T⁻¹ (μ₀ + T * log c)
      = 1 + bindingConstant T ε μ₀ * c := by
  rw [grandPartitionFunction_site, exp_site hT hc]

/-- **Langmuir's isotherm**: a site is occupied with the probability `K c/(1 + K c)`. -/
theorem meanNumber_site_ideal (hT : T ≠ 0) (hc : 0 < c) :
    meanEnergy number (grandCanonical (energy ε) number T⁻¹ (μ₀ + T * log c))
      = bindingConstant T ε μ₀ * c / (1 + bindingConstant T ε μ₀ * c) := by
  have h : exp (T⁻¹ * (ε - (μ₀ + T * log c))) = (bindingConstant T ε μ₀ * c)⁻¹ := by
    rw [← exp_site hT hc, ← exp_neg, neg_mul, neg_neg]
  have h0 := (mul_pos (bindingConstant_pos T ε μ₀) hc).ne'
  have e : (bindingConstant T ε μ₀ * c)⁻¹ + 1
      = (1 + bindingConstant T ε μ₀ * c) / (bindingConstant T ε μ₀ * c) := by
    rw [add_div, div_self h0, one_div]
  rw [meanNumber_site, h, e, one_div_div]

/-- **Szyszkowski's equation** `σ = σ₀ - T n ln (1 + K c)`: the tension `σ₀` of the pure solvent
lowered by `T` times `ln Ξ` of the `n` sites per area. -/
noncomputable def szyszkowski (σ₀ T n K c : ℝ) : ℝ := σ₀ - T * n * log (1 + K * c)

theorem hasDerivAt_szyszkowski {K : ℝ} (h : 1 + K * c ≠ 0) :
    HasDerivAt (szyszkowski σ₀ T n K) (-(T * n * (K / (1 + K * c)))) c := by
  have h1 := ((((hasDerivAt_id' c).const_mul K).const_add 1).log h).const_mul (T * n)
  refine (h1.const_sub σ₀).congr_deriv ?_
  rw [mul_one]

/-- **Szyszkowski's tension obeys Gibbs' equation** `dσ = -Γ dμ` with `μ = μ₀ + T ln c` and the
amount `Γ = n ⟨N⟩` of Langmuir's sites. -/
theorem szyszkowski_gibbs (hT : T ≠ 0) (hc : 0 < c) :
    ∃ μ' : ℝ, HasDerivAt (fun c => μ₀ + T * log c) μ' c ∧
      HasDerivAt (szyszkowski σ₀ T n (bindingConstant T ε μ₀))
        (-(n * meanEnergy number (grandCanonical (energy ε) number T⁻¹ (μ₀ + T * log c)) * μ'))
        c := by
  refine ⟨T * c⁻¹, ((hasDerivAt_log hc.ne').const_mul T).const_add μ₀, ?_⟩
  have h1 : 1 + bindingConstant T ε μ₀ * c ≠ 0 :=
    (add_pos one_pos (mul_pos (bindingConstant_pos T ε μ₀) hc)).ne'
  refine (hasDerivAt_szyszkowski h1).congr_deriv ?_
  have := hc.ne'
  rw [meanNumber_site_ideal hT hc]
  field_simp

end PhysicsMath.Thermodynamics.Surfaces

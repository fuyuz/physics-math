module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.Aging

/-!
# Example: aging at half the glass transition temperature

For `T = T_g/2` the aging function is `H(r) = (2/π) arctan(1/√r)`.

## Main results
- `agingFunction_half`
- `tendsto_persistence_half`

## References
- J. P. Bouchaud, *Weak ergodicity breaking and aging in disordered systems*, J. Phys. I France
  **2**, 1705 (1992)
-/

@[expose] public section

open MeasureTheory Filter Set Real
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

/-- **The aging function for `μ = 1/2`**: `H(r) = (2/π) arctan(1/√r)`. -/
theorem agingFunction_half {r : ℝ} (hr : 0 < r) :
    agingFunction (1 / 2) r = 2 / π * arctan (√r)⁻¹ := by
  have hint : IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) / (1 + v)) (Ioi r) :=
    ((integrableOn_and_integral_agingIntegrand (by norm_num) (by norm_num)).1).mono_set
      (Ioi_subset_Ioi hr.le)
  have hder : ∀ v ∈ Ici r, HasDerivAt (fun v => 2 * arctan (√v))
      (v ^ (-(1 / 2 : ℝ)) / (1 + v)) v := fun v (hv : r ≤ v) => by
    have hv0 : 0 < v := hr.trans_le hv
    have h := ((Real.hasDerivAt_sqrt hv0.ne').arctan).const_mul 2
    refine h.congr_deriv ?_
    have hs := (sqrt_pos.mpr hv0).ne'
    rw [sq_sqrt hv0.le, rpow_neg hv0.le, ← sqrt_eq_rpow]
    field_simp
  have hlim : Tendsto (fun v => 2 * arctan (√v)) atTop (𝓝 (2 * (π / 2))) :=
    ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_sqrt_atTop).const_mul 2
  rw [agingFunction, integral_Ioi_of_hasDerivAt_of_tendsto' hder hint hlim,
    arctan_inv_of_pos (sqrt_pos.mpr hr), show π * (1 / 2) = π / 2 by ring, sin_pi_div_two]
  ring

/-- At `T = T_g/2` the persistence `Π(t_w, r t_w)` tends to `(2/π) arctan(1/√r)`. -/
theorem tendsto_persistence_half {τ₀ r : ℝ} (hτ₀ : 0 < τ₀) (hr : 0 < r) :
    Tendsto (fun tw => persistence (1 / 2) τ₀ tw (r * tw)) atTop
      (𝓝 (2 / π * arctan (√r)⁻¹)) := by
  rw [← agingFunction_half hr]
  exact tendsto_persistence_aging (by norm_num) (by norm_num) hτ₀ hr

end PhysicsMath.StatisticalMechanics.GlassyDynamics

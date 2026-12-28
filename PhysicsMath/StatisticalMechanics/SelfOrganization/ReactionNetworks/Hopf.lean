module

public import PhysicsMath.Mathematics.StuartLandau

/-!
# A stable limit cycle: the normal form of the Hopf bifurcation

The system `z' = (μ + iω) z - |z|² z` for a complex amplitude `z`. It is the description of a
system, chosen because it can be solved: for `μ ≤ 0` every solution comes to rest, for `μ > 0`
every solution that does not start at rest approaches the periodic solution of amplitude `√μ`.

No physical assumption is made. That a particular reaction network or fluid reduces to this equation
near the onset of oscillations (centre manifold and normal form) is not proven. Its relation to
`ComplexBalance.lean`: a network with a positive complex balanced state cannot behave like this for
`μ > 0` in its concentrations.

## Main definitions
- `IsHopfSolution μ ω z`

## Main results
- `exists_isHopfSolution`, `IsHopfSolution.eq_cubicSolution`: existence and uniqueness
- `IsHopfSolution.tendsto_zero`: rest for `μ ≤ 0`
- `isHopfSolution_cycle`, `IsHopfSolution.tendsto_cycle`: the limit cycle for `μ > 0`

## References
- M. C. Cross, P. C. Hohenberg, *Pattern formation outside of equilibrium*,
  Rev. Mod. Phys. **65**, 851 (1993)
-/

@[expose] public section

open Set Filter Complex
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open Mathematics

variable {μ ω : ℝ} {z : ℝ → ℂ}

/-- `z` solves the **normal form of the Hopf bifurcation** `z' = (μ + iω) z - |z|² z` at times
`t ≥ 0`. -/
def IsHopfSolution (μ ω : ℝ) (z : ℝ → ℂ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (cubicField μ ω 1 (z t)) (Ici 0) t

/-- There is a solution from every initial value. -/
theorem exists_isHopfSolution (μ ω : ℝ) (z₀ : ℂ) : ∃ z, z 0 = z₀ ∧ IsHopfSolution μ ω z :=
  ⟨cubicSolution μ ω 1 z₀, cubicSolution_zero, fun _ ht =>
    (hasDerivAt_cubicSolution zero_le_one ht).hasDerivWithinAt⟩

/-- Every solution is the explicit one. -/
theorem IsHopfSolution.eq_cubicSolution (h : IsHopfSolution μ ω z) {t : ℝ} (ht : 0 ≤ t) :
    z t = cubicSolution μ ω 1 (z 0) t :=
  Mathematics.eq_cubicSolution zero_le_one h ht

private theorem IsHopfSolution.eventuallyEq (h : IsHopfSolution μ ω z) :
    cubicSolution μ ω 1 (z 0) =ᶠ[atTop] z :=
  (eventually_ge_atTop 0).mono fun _ ht => (h.eq_cubicSolution ht).symm

/-- **Below the bifurcation**, `μ ≤ 0`, every solution comes to rest. -/
theorem IsHopfSolution.tendsto_zero (h : IsHopfSolution μ ω z) (hμ : μ ≤ 0) :
    Tendsto z atTop (𝓝 0) :=
  (tendsto_cubicSolution_zero hμ one_pos).congr' h.eventuallyEq

/-- **The periodic solution** `√μ e^{iωt}`; it is not constant if `ω ≠ 0`. -/
theorem isHopfSolution_cycle (hμ : 0 ≤ μ) (ω : ℝ) :
    IsHopfSolution μ ω fun t => (√μ : ℂ) * exp (ω * I * t) := fun t _ => by
  have h : HasDerivAt (fun t : ℝ => (√μ : ℂ) * exp (ω * I * t))
      (√μ * (exp (ω * I * t) * (ω * I))) t := by
    have h := ((hasDerivAt_id (t : ℂ)).const_mul (ω * I)).cexp.comp_ofReal
    simpa using h.const_mul (√μ : ℂ)
  refine (h.congr_deriv ?_).hasDerivWithinAt
  have hn : ‖(√μ : ℂ) * exp (ω * I * t)‖ = √μ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      show (ω : ℂ) * I * t = ((ω * t : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I,
      mul_one]
  have hs : ((√μ : ℝ) : ℂ) ^ 2 = μ := by rw [← ofReal_pow, Real.sq_sqrt hμ]
  rw [cubicField, hn, hs, ofReal_one]
  ring

/-- **Above the bifurcation**, `μ > 0`, every solution that does not start at rest approaches the
limit cycle, with the phase of its initial value. -/
theorem IsHopfSolution.tendsto_cycle (h : IsHopfSolution μ ω z) (hμ : 0 < μ) (h0 : z 0 ≠ 0) :
    Tendsto (fun t : ℝ => z t - (√μ : ℝ) * (z 0 / (‖z 0‖ : ℝ)) * exp (ω * I * t)) atTop
      (𝓝 0) := by
  have h1 := tendsto_cubicSolution_cycle (ω := ω) hμ one_pos h0
  rw [div_one] at h1
  exact h1.congr' (h.eventuallyEq.mono fun t ht => by rw [ht])

end PhysicsMath.StatisticalMechanics.SelfOrganization

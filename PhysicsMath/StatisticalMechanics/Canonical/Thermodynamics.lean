module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import PhysicsMath.StatisticalMechanics.Canonical.Temperature

/-!
# Thermodynamic relations

The temperature is `T = 1/β`, in units of energy. The identities below are valid for every `β ≠ 0`,
and `T` is a temperature in the ordinary sense only if `β > 0`.

## Main definitions
- `freeEnergy`: `F = -T log Z`

## Main results
- `freeEnergy_eq`: `F = U - T S`
- `hasDerivAt_freeEnergy`: `dF/dT = -S`
- `hasDerivAt_entropy_canonical`: `dS/dβ = β dU/dβ`
- `hasDerivAt_entropy_of_isEquilibrium`: `dS/dU = β = 1/T` for the entropy of equilibrium states

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §9, §15, §31
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.Canonical

variable {ι : Type*} [Fintype ι]

/-- The Helmholtz free energy `F = -T log Z` at temperature `T = 1/β`. -/
noncomputable def freeEnergy (E : ι → ℝ) (T : ℝ) : ℝ :=
  -T * log (partitionFunction E T⁻¹)

variable [Nonempty ι]

/-- `F = U - T S`. -/
theorem freeEnergy_eq (E : ι → ℝ) {T : ℝ} (hT : T ≠ 0) :
    freeEnergy E T
      = meanEnergy E (canonical E T⁻¹) - T * entropy (canonical E T⁻¹) := by
  rw [freeEnergy, entropy_canonical, mul_add, mul_inv_cancel_left₀ hT]
  ring

/-- `dF/dT = -S`. -/
theorem hasDerivAt_freeEnergy (E : ι → ℝ) {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (freeEnergy E) (-entropy (canonical E T⁻¹)) T := by
  have hlog := (hasDerivAt_log_partitionFunction E T⁻¹).comp T (hasDerivAt_inv hT)
  refine ((hasDerivAt_id T).neg.mul hlog).congr_deriv ?_
  simp only [Function.comp_apply, Pi.neg_apply, id_eq, entropy_canonical]
  field_simp
  ring

/-- `dS/dβ = β dU/dβ`, where `dU/dβ = -Var E`. -/
theorem hasDerivAt_entropy_canonical (E : ι → ℝ) (β : ℝ) :
    HasDerivAt (fun b => entropy (canonical E b))
      (β * -energyVariance E (canonical E β)) β := by
  have hfun : (fun b => entropy (canonical E b))
      = fun b => b * meanEnergy E (canonical E b) + log (partitionFunction E b) :=
    funext (entropy_canonical E)
  rw [hfun]
  refine (((hasDerivAt_id β).mul (hasStrictDerivAt_meanEnergy_canonical E β).hasDerivAt).add
    (hasDerivAt_log_partitionFunction E β)).congr_deriv ?_
  simp only [id_eq]
  ring

/-- **`dS/dU = 1/T`**. Let `p u` be an equilibrium state at mean energy `u` for all `u` near the
mean energy of the canonical distribution at `β`. Then the derivative of the entropy of `p u` with
respect to `u` is `β`. The energy must not be constant: otherwise only one mean energy is
possible. -/
theorem hasDerivAt_entropy_of_isEquilibrium {E : ι → ℝ} (hE : ∃ i j, E i ≠ E j) (β : ℝ)
    {p : ℝ → ι → ℝ}
    (hp : ∀ᶠ u in 𝓝 (meanEnergy E (canonical E β)), IsEquilibrium E u (p u)) :
    HasDerivAt (fun u => entropy (p u)) β (meanEnergy E (canonical E β)) := by
  have hU := hasStrictDerivAt_meanEnergy_canonical E β
  have hne : -energyVariance E (canonical E β) ≠ 0 :=
    neg_ne_zero.mpr (energyVariance_canonical_pos hE β).ne'
  -- `b` is the local inverse of `β ↦ U β`, the inverse temperature as a function of the energy.
  set b := hU.localInverse _ _ _ hne with hb_def
  have hb := (hU.to_localInverse hne).hasDerivAt
  rw [← hb_def] at hb
  have hright : ∀ᶠ u in 𝓝 (meanEnergy E (canonical E β)),
      meanEnergy E (canonical E (b u)) = u :=
    (hU.hasStrictFDerivAt_equiv hne).eventually_right_inverse
  have hbβ : b (meanEnergy E (canonical E β)) = β :=
    (strictAnti_meanEnergy_canonical hE).injective hright.self_of_nhds
  have hS := hasDerivAt_entropy_canonical E β
  rw [← hbβ] at hS
  have h := hS.comp _ hb
  rw [hbβ, mul_assoc, mul_inv_cancel₀ hne, mul_one] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hp, hright] with u hpu hu
  rw [Function.comp_apply, hpu.eq_canonical hu]

end PhysicsMath.StatisticalMechanics.Canonical

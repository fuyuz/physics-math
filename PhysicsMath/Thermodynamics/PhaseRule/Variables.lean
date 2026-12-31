module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Temperature, pressure and chemical potentials of a mixture

The extensive quantities of a system with the substances `i : ι` are the energy `U`, the volume `V`
and the numbers of particles `N i`. The intensive quantities are defined as for one substance in
`Equilibrium/Variables.lean`: `1/T = ∂S/∂U`, `p/T = ∂S/∂V` and `-μ_i/T = ∂S/∂N_i`. Units are such
that `k_B = 1`.

## Physical assumptions
None: these are definitions. The entropy `S` is an input that describes the system.

## Main definitions
- `MixtureState ι`, `temperature`, `pressure`, `chemicalPotential`

## Main results
- `fderiv_apply_mixture`: `dS = S_U dU + S_V dV + ∑ S_i dN_i`
- `fderiv_eq_iff_intensive`: two systems have the same derivative of the entropy exactly if they
  have the same `T`, `p` and `μ_i`

## Not covered
Surfaces, external fields and reactions between the substances.

## References
- J. W. Gibbs, *On the Equilibrium of Heterogeneous Substances*, Trans. Conn. Acad. Arts Sci.
  **3**, 108 and 343 (1875–1878)
-/

@[expose] public section

open Finset

namespace PhysicsMath.Thermodynamics.PhaseRule

/-- The extensive quantities `(U, V, N)` of a system with the substances `ι`. -/
abbrev MixtureState (ι : Type*) := ℝ × ℝ × (ι → ℝ)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S S' : MixtureState ι → ℝ} {X Y : MixtureState ι}

/-- The inverse temperature `1/T = ∂S/∂U`. -/
noncomputable def invTemperature (S : MixtureState ι → ℝ) (X : MixtureState ι) : ℝ :=
  fderiv ℝ S X (1, 0, 0)

/-- The temperature `T`, the inverse of `∂S/∂U`. -/
noncomputable def temperature (S : MixtureState ι → ℝ) (X : MixtureState ι) : ℝ :=
  (invTemperature S X)⁻¹

/-- The pressure `p = T ∂S/∂V`. -/
noncomputable def pressure (S : MixtureState ι → ℝ) (X : MixtureState ι) : ℝ :=
  temperature S X * fderiv ℝ S X (0, 1, 0)

/-- The chemical potential `μ_i = -T ∂S/∂N_i` of the substance `i`. -/
noncomputable def chemicalPotential (S : MixtureState ι → ℝ) (X : MixtureState ι) (i : ι) : ℝ :=
  -(temperature S X * fderiv ℝ S X (0, 0, Pi.single i 1))

/-- A linear function of the extensive quantities is the sum of its values on the unit vectors
times the components. -/
theorem fderiv_apply_mixture (f : MixtureState ι →L[ℝ] ℝ) (v : MixtureState ι) :
    f v = v.1 * f (1, 0, 0) + v.2.1 * f (0, 1, 0)
      + ∑ i, v.2.2 i * f (0, 0, Pi.single i 1) := by
  have hv : v = v.1 • ((1, 0, 0) : MixtureState ι) + v.2.1 • ((0, 1, 0) : MixtureState ι)
      + ∑ i, v.2.2 i • ((0, 0, Pi.single i 1) : MixtureState ι) := by
    refine Prod.ext ?_ (Prod.ext ?_ (funext fun j => ?_))
    · simp [Prod.fst_sum]
    · simp [Prod.fst_sum, Prod.snd_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- A nonzero inverse temperature implies that the entropy is differentiable. -/
theorem differentiableAt_of_invTemperature_ne_zero (h : invTemperature S X ≠ 0) :
    DifferentiableAt ℝ S X := by
  by_contra hn
  exact h (by rw [invTemperature, fderiv_zero_of_not_differentiableAt hn, _root_.zero_apply])

/-- Two systems, possibly with different entropies, have the same derivative of the entropy
exactly if they have the same temperature, pressure and chemical potentials. -/
theorem fderiv_eq_iff_intensive (h : invTemperature S X ≠ 0) :
    fderiv ℝ S X = fderiv ℝ S' Y ↔ temperature S X = temperature S' Y
      ∧ pressure S X = pressure S' Y ∧ chemicalPotential S X = chemicalPotential S' Y := by
  constructor
  · intro he
    have hT : temperature S X = temperature S' Y := by
      simp only [temperature, invTemperature, he]
    refine ⟨hT, ?_, funext fun i => ?_⟩
    · rw [pressure, pressure, hT, he]
    · rw [chemicalPotential, chemicalPotential, hT, he]
  · rintro ⟨hT, hp, hμ⟩
    have hU : invTemperature S X = invTemperature S' Y := inv_inj.1 hT
    have h0 : temperature S X ≠ 0 := inv_ne_zero h
    have hV : fderiv ℝ S X (0, 1, 0) = fderiv ℝ S' Y (0, 1, 0) := by
      rw [pressure, pressure, ← hT] at hp
      exact mul_left_cancel₀ h0 hp
    have hN : ∀ i, fderiv ℝ S X (0, 0, Pi.single i 1) = fderiv ℝ S' Y (0, 0, Pi.single i 1) := by
      intro i
      have hi := congrFun hμ i
      rw [chemicalPotential, chemicalPotential, ← hT, neg_inj] at hi
      exact mul_left_cancel₀ h0 hi
    refine ContinuousLinearMap.ext fun v => ?_
    unfold invTemperature at hU
    rw [fderiv_apply_mixture (fderiv ℝ S X), fderiv_apply_mixture (fderiv ℝ S' Y), hU, hV]
    simp only [hN]

end PhysicsMath.Thermodynamics.PhaseRule

module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The logarithm of a unitary with finite spectrum

A unitary `u` of a C*-algebra with finite spectrum, in particular every unitary operator of a
finite-dimensional Hilbert space, is `exp (i a)` with a self-adjoint `a`: the argument is applied
to `u` with the functional calculus. It is continuous on a finite set, although it jumps at `-1`.
Pure analysis; no physical assumption is used.

## Main definitions
- `unitaryArg u`: the argument of `u`, with values in `(-π, π]`

## Main results
- `isSelfAdjoint_unitaryArg`
- `spectrum_unitaryArg`
- `exp_I_smul_unitaryArg`: `exp (i arg u) = u`
-/

@[expose] public section

open NormedSpace

namespace PhysicsMath.Mathematics

variable {A : Type*} [CStarAlgebra A]

/-- The **argument of a unitary**: the function `arg` applied to `u` with the continuous functional
calculus. It is meaningful if the spectrum of `u` is finite. -/
noncomputable def unitaryArg (u : A) : A := cfc (fun z : ℂ => (z.arg : ℂ)) u

/-- The argument is self-adjoint. -/
theorem isSelfAdjoint_unitaryArg (u : A) : IsSelfAdjoint (unitaryArg u) := by
  rw [IsSelfAdjoint, unitaryArg, ← cfc_star]
  simp [Complex.conj_ofReal]

/-- The argument of `u` commutes with every operator that commutes with a unitary `u`. -/
theorem commute_unitaryArg {u b : A} (hu : u ∈ unitary A) (h : Commute b u) :
    Commute b (unitaryArg u) := by
  have hs : Commute (star u) b := by
    have h1 : star u * (b * u) * star u = star u * (u * b) * star u := by rw [h.eq]
    rw [mul_assoc, mul_assoc b, Unitary.mul_star_self_of_mem hu, mul_one, ← mul_assoc (star u) u,
      Unitary.star_mul_self_of_mem hu, one_mul] at h1
    exact h1
  exact (Commute.cfc (A := A) h.symm hs _).symm

/-- The spectrum of the argument is the set of arguments of the spectrum. -/
theorem spectrum_unitaryArg {u : A} (hu : u ∈ unitary A) (hf : (spectrum ℂ u).Finite) :
    spectrum ℂ (unitaryArg u) = (fun z : ℂ => (z.arg : ℂ)) '' spectrum ℂ u := by
  have hn : IsStarNormal u := ⟨by
    rw [commute_iff_eq, Unitary.star_mul_self_of_mem hu, Unitary.mul_star_self_of_mem hu]⟩
  exact cfc_map_spectrum _ u hn (hf.continuousOn _)

/-- **`exp (i arg u) = u`** for a unitary with finite spectrum. -/
theorem exp_I_smul_unitaryArg {u : A} (hu : u ∈ unitary A) (hf : (spectrum ℂ u).Finite) :
    exp (Complex.I • unitaryArg u) = u := by
  have hn : IsStarNormal u := ⟨by
    rw [commute_iff_eq, Unitary.star_mul_self_of_mem hu, Unitary.mul_star_self_of_mem hu]⟩
  have hc : ∀ f : ℂ → ℂ, ContinuousOn f (spectrum ℂ u) := fun f => hf.continuousOn f
  rw [unitaryArg, ← cfc_smul _ _ _ (hc _), ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),
    ← cfc_comp' _ _ _ ((hf.image _).continuousOn _) (hc _)]
  conv_rhs => rw [← cfc_id' ℂ u]
  refine cfc_congr fun z hz => ?_
  have h1 : ‖z‖ = 1 := by
    have := spectrum.subset_circle_of_unitary hu hz
    simpa using this
  have h2 := Complex.norm_mul_exp_arg_mul_I z
  rw [h1, Complex.ofReal_one, one_mul] at h2
  rw [← Complex.exp_eq_exp_ℂ, smul_eq_mul, mul_comm, h2]

end PhysicsMath.Mathematics

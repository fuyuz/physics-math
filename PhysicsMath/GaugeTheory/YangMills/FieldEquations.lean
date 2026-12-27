module

public import PhysicsMath.GaugeTheory.YangMills.FieldStrength

/-!
# The Yang–Mills equations

The equations `D_μ F^μν = J^ν / (2c)` as a predicate on the potential. This file only states them;
`StationaryAction.lean` derives them from stationary action. With `c = 1/2` they read
`D_μ F^μν = J^ν`.

## Main definitions
- `SolvesYangMills 𝔤 c J A`: the `C²`, `𝔤`-valued potential `A` satisfies `2c D_μ F^μν = J^ν`

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §15.2
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.YangMills

/-- **The Yang–Mills equations** `2c D_μ F^μν = J^ν` for a `C²` potential with values in `𝔤`. -/
structure SolvesYangMills {n : ℕ} (𝔤 : GaugeAlgebra n) (c : ℝ) (J : Current n)
    (A : Potential n) : Prop where
  contDiff : ContDiff ℝ 2 A
  takesValues : TakesValues 𝔤 A
  equation : ∀ (x : FourVector) (ν : Fin 4), (2 * c) • covDiv A x ν = J x ν

variable {n : ℕ} {𝔤 : GaugeAlgebra n} {c : ℝ} {J : Current n} {A : Potential n}

/-- The current of a solution takes values in `𝔤`. -/
theorem SolvesYangMills.current_takesValues (h : SolvesYangMills 𝔤 c J A) : TakesValues 𝔤 J :=
  fun x ν => h.equation x ν ▸ 𝔤.carrier.smul_mem _ (covDiv_mem h.contDiff h.takesValues x ν)

theorem continuous_covDiv (hA : ContDiff ℝ 2 A) (ν : Fin 4) :
    Continuous fun x => covDiv A x ν := by
  refine continuous_finsetSum _ fun μ _ => ?_
  have hF := contDiff_fieldStrengthUp (m := 1) hA μ ν
  have hAμ := (contDiff_component hA μ).continuous
  simp only [covAdj, Ring.lie_def]
  exact (continuous_partialDeriv hF).add
    ((hAμ.mul hF.continuous).sub (hF.continuous.mul hAμ))

/-- The current of a solution is continuous. -/
theorem SolvesYangMills.continuous_current (h : SolvesYangMills 𝔤 c J A) : Continuous J :=
  continuous_pi fun ν =>
    ((continuous_covDiv h.contDiff ν).const_smul (2 * c)).congr fun x => h.equation x ν

end PhysicsMath.GaugeTheory.YangMills

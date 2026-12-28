module

public import PhysicsMath.ParticlePhysics.DiracEquation.PlaneWaves
public import PhysicsMath.ParticlePhysics.DiracEquation.StationaryAction

/-!
# A particle at rest

In the standard representation the field `(1, 0, 0, 0) e^{-iMt}` satisfies the postulate of
stationary action; so the postulate is satisfiable by a field that does not vanish. The same
matrices give Dirac's `α` and `β`.

## Physical assumptions
- The principle of stationary action, `IsStationary`.

## Main results
- `isStationary_atRest`
- `isDiracFamily_diracGamma`: `αᵢ = γ⁰γⁱ`, `β = γ⁰` satisfy Dirac's conditions

## References
- J. D. Bjorken, S. D. Drell, *Relativistic Quantum Mechanics*, Ch. 1, 3
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Matrix Complex PhysicsMath.SpaceTime.Minkowski

/-- **Dirac's matrices exist**: `αᵢ = γ⁰γⁱ` and `β = γ⁰` of the standard representation. -/
theorem isDiracFamily_diracGamma :
    IsDiracFamily (fun i => diracGamma 0 * diracGamma i.succ) (diracGamma 0) := by
  have h := isGammaFamily_diracGamma
  have hg : gammaOf (fun i => diracGamma 0 * diracGamma i.succ) (diracGamma 0) = diracGamma := by
    funext μ
    cases μ using Fin.cases with
    | zero => rw [gammaOf, Fin.cons_zero]
    | succ i =>
      rw [gammaOf, Fin.cons_succ, ← Matrix.mul_assoc, h.gamma_zero_mul_self, Matrix.one_mul]
  refine isDiracFamily_iff_isClifford.2 ⟨?_, h.gamma_zero_mul_self⟩
  rw [hg]
  exact h.toIsClifford

/-- The amplitude `(1, 0, 0, 0)`: spin up, particle at rest. -/
def spinUp : SpinorIndex → ℂ := Pi.single (Sum.inl 0) 1

/-- **The particle at rest** `(1, 0, 0, 0) e^{-iMt}` makes the action stationary, for every mass
`M`. -/
theorem isStationary_atRest (M q : ℝ) :
    IsStationary diracGamma M q 0 (planeWave ![M, 0, 0, 0] spinUp) := by
  refine SolvesDirac.isStationary ?_ isGammaFamily_diracGamma (contDiff_planeWave _ _)
    continuous_const
  have h : SolvesDirac diracGamma M 0 0 (planeWave ![M, 0, 0, 0] spinUp) := by
    refine (solvesDirac_planeWave_iff _).2 ?_
    have hs : slash diracGamma ![M, 0, 0, 0] = (M : ℂ) • diracGamma 0 := by
      simp [slash, Fin.sum_univ_four, metricSign]
    have hu : diracGamma 0 *ᵥ spinUp = spinUp := by
      rw [spinUp, mulVec_single_one, diracGamma_zero]
      funext a
      rcases a with a | a <;> simp [Matrix.one_apply, Pi.single_apply]
    rw [hs, smul_mulVec, hu]
  exact ⟨h.differentiable, fun x => by simpa [diracResidual] using h.equation x⟩

end PhysicsMath.ParticlePhysics.DiracEquation

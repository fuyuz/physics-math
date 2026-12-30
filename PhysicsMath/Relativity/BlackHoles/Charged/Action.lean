module

public import PhysicsMath.Relativity.BlackHoles.Horizons.ChargedExtension
public import PhysicsMath.Relativity.General.Electromagnetism.StationaryAction

/-!
# The charged black hole makes the action stationary in the metric and in the potential

The Coulomb field has the potential `A = (Q/(4π r), 0, 0, 0)`, in the static coordinates
`(t, r, θ, φ)` and in the Eddington–Finkelstein coordinates `(v, r, θ, φ)`. With the
Reissner–Nordström metric and `r_q² = κ Q²/(32 π²)`, the action of gravity and the electromagnetic
field is stationary under variations of the metric and of the potential.

## Physical assumptions
- The principle of stationary action, for the metric (`IsStationaryAction`) and for the potential
  (`IsStationaryPotential`).

## Main definitions
- `coulombPotential`

## Main results
- `potentialField_coulombPotential`
- `isStationary_reissnerNordstrom`, `isStationary_eddington_reissnerNordstrom`

## References
- H. Reissner, *Über die Eigengravitation des elektrischen Feldes nach der Einsteinschen
  Theorie*, Ann. Phys. 355, 106 (1916)
-/

@[expose] public section

open scoped ContDiff Matrix
open PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.BlackHoles

/-- The **Coulomb potential** `A_0 = Q/(4π r)` of the charge `Q`; the other components vanish. -/
noncomputable def coulombPotential (Q : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Pi.single 0 (Q / (4 * Real.pi * y 1))

theorem contDiffOn_coulombPotential (Q : ℝ) :
    ContDiffOn ℝ ∞ (coulombPotential Q) {y | y 1 ≠ 0} := by
  refine contDiffOn_pi.2 fun b => ?_
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [coulombPotential, Pi.single_eq_same]
    exact contDiffOn_const.div (contDiffOn_const.mul (contDiff_apply ℝ _ 1).contDiffOn)
      fun y hy => mul_ne_zero (mul_ne_zero four_ne_zero Real.pi_ne_zero) hy
  · simp only [coulombPotential, Pi.single_eq_of_ne hb]
    exact contDiffOn_const

/-- **The Coulomb field is the field of the Coulomb potential.** -/
theorem potentialField_coulombPotential (Q : ℝ) {y : Fin 4 → ℝ} (hy : y 1 ≠ 0) :
    potentialField (coulombPotential Q) y = coulombField Q y := by
  have hπ := Real.pi_ne_zero
  have h0 : ∀ i, partialDeriv i (fun z => coulombPotential Q z 0) y
      = -(Q / (4 * Real.pi * y 1 ^ 2)) * (Pi.single i 1 : Fin 4 → ℝ) 1 := fun i => by
    have hd : HasDerivAt (fun r => Q / (4 * Real.pi * r)) (-(Q / (4 * Real.pi * y 1 ^ 2)))
        (y 1) := by
      refine ((hasDerivAt_const (y 1) Q).fun_div ((hasDerivAt_id (y 1)).const_mul (4 * Real.pi))
        (mul_ne_zero (mul_ne_zero four_ne_zero hπ) hy)).congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    have h := hd.comp_hasFDerivAt y (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) y)
    have e : (fun z => coulombPotential Q z 0)
        = (fun r => Q / (4 * Real.pi * r)) ∘ fun z : Fin 4 → ℝ => z 1 := by
      funext z
      simp [coulombPotential]
    rw [partialDeriv, e, h.fderiv]
    rfl
  have h1 : ∀ i b : Fin 4, b ≠ 0 → partialDeriv i (fun z => coulombPotential Q z b) y = 0 :=
    fun i b hb => by
      have e : (fun z => coulombPotential Q z b) = fun _ => 0 := by
        funext z
        simp [coulombPotential, hb]
      rw [e, partialDeriv_const]
  ext a b
  rw [potentialField, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> simp [h0, h1, coulombField, radialField]

private theorem isStationaryPotential_coulomb {g : ChartMetric 4} {Q : ℝ}
    (hr : ∀ y ∈ g.domain, y 1 ≠ 0) (hM : SolvesVacuumMaxwell g (coulombField Q)) :
    IsStationaryPotential g (coulombPotential Q) :=
  hM.isStationaryPotential ((contDiffOn_coulombPotential Q).mono hr)
    fun y hy => potentialField_coulombPotential Q (hr y hy)

private theorem isStationary_coulomb {g : ChartMetric 4} {Q Λ κ : ℝ} (hκ : κ ≠ 0)
    (hr : ∀ y ∈ g.domain, y 1 ≠ 0) (hM : SolvesVacuumMaxwell g (coulombField Q))
    (hE : SatisfiesEinsteinEquation g Λ κ (electromagneticStressEnergy g (coulombField Q))) :
    IsStationaryAction g Λ κ
        (electromagneticActionChange g (potentialField (coulombPotential Q)))
      ∧ IsStationaryPotential g (coulombPotential Q) := by
  have hA := isStationaryPotential_coulomb hr hM
  have hF := (isStationaryPotential_iff_solvesVacuumMaxwell hA.smooth).1 hA
  refine ⟨(isStationaryAction_electromagneticField_iff hF.antisymm hF.smooth hκ).2
    fun y hy => ?_, hA⟩
  have h : electromagneticStressEnergy g (potentialField (coulombPotential Q)) y
      = electromagneticStressEnergy g (coulombField Q) y := by
    simp only [electromagneticStressEnergy, electromagneticLagrangian,
      potentialField_coulombPotential Q (hr y hy)]
  rw [h]
  exact hE y hy

/-- **The Reissner–Nordström solution makes the action stationary** in the metric and in the
potential, with any cosmological constant. -/
theorem isStationary_reissnerNordstrom {rs rq Λ κ Q : ℝ} (hκ : κ ≠ 0)
    (h : rq ^ 2 = κ * Q ^ 2 / (32 * Real.pi ^ 2)) :
    IsStationaryAction (sphericalMetric (reissnerNordstromProfile rs rq Λ)) Λ κ
        (electromagneticActionChange (sphericalMetric (reissnerNordstromProfile rs rq Λ))
          (potentialField (coulombPotential Q)))
      ∧ IsStationaryPotential (sphericalMetric (reissnerNordstromProfile rs rq Λ))
        (coulombPotential Q) :=
  isStationary_coulomb hκ
    (fun _ hy => ((reissnerNordstromProfile rs rq Λ).radii_pos _ hy.2.1).ne')
    (solvesVacuumMaxwell_reissnerNordstrom rs rq Λ Q)
    (satisfiesEinsteinEquation_reissnerNordstrom h)

/-- **The same in the coordinates that are regular at the horizon.** -/
theorem isStationary_eddington_reissnerNordstrom {rs rq Λ κ Q : ℝ} (hκ : κ ≠ 0)
    (h : rq ^ 2 = κ * Q ^ 2 / (32 * Real.pi ^ 2)) :
    IsStationaryAction (eddingtonMetric _ (contDiffOn_reissnerNordstromFunction rs rq Λ)) Λ κ
        (electromagneticActionChange
          (eddingtonMetric _ (contDiffOn_reissnerNordstromFunction rs rq Λ))
          (potentialField (coulombPotential Q)))
      ∧ IsStationaryPotential (eddingtonMetric _ (contDiffOn_reissnerNordstromFunction rs rq Λ))
        (coulombPotential Q) :=
  isStationary_coulomb hκ (fun _ hy => ne_of_gt hy.1)
    (solvesVacuumMaxwell_eddington _ Q) (satisfiesEinsteinEquation_eddington_reissnerNordstrom h)

end PhysicsMath.Relativity.BlackHoles

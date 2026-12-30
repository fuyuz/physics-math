module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Group.LIntegral
public import PhysicsMath.StatisticalMechanics.IdealGases.ClassicalGas

/-!
# No magnetism in classical physics (Bohr and van Leeuwen)

`N` classical particles with the Hamiltonian

`H = ∑ᵢ |pᵢ - qᵢ A(xᵢ)|²/2mᵢ + U(x)`,

any interaction `U` and any measurable vector potential `A`. The substitution
`pᵢ → pᵢ + qᵢ A(xᵢ)` at fixed positions removes `A` from every integral over phase space: the
canonical distribution of positions and velocities, the partition function and the free energy do
not depend on the magnetic field. **Classical physics has no magnetism of matter in equilibrium.**

## Physical assumptions
Those of `ClassicalGas.lean` (the reference measure `dq dp/(N! h^{3N})` with the positions in a
region `Λ`, and the principle of maximum entropy behind the canonical density); the minimal
coupling `p → p - qA` to a static field. The particles have no spin and no magnetic moment of their
own, and the field produced by the particles is not treated.

## Main results
- `lintegral_velocity_eq`
- `magneticPartitionFunction_eq`
- `hasDerivAt_freeEnergy_field`: the magnetization vanishes

## References
- H.-J. van Leeuwen, *Problèmes de la théorie électronique du magnétisme*, J. Phys. Radium **2**,
  361 (1921)
-/

@[expose] public section

open MeasureTheory Real
open PhysicsMath.StatisticalMechanics.IdealGases
  PhysicsMath.StatisticalMechanics.GrandCanonical
open scoped ENNReal

namespace PhysicsMath.CondensedMatter.OrbitalMagnetism

variable {N : ℕ} {h β : ℝ} {Λ : Set (Fin 3 → ℝ)} {mass charge : Fin N → ℝ}
  {A : (Fin 3 → ℝ) → Fin 3 → ℝ} {U : Coordinates N → ℝ}

/-- The momentum `p - qA(x)` of the motion, `mᵢ vᵢ`. -/
def kineticMomentum (charge : Fin N → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (q p : Coordinates N) :
    Coordinates N :=
  p - fun i a => charge i * A (q i) a

/-- The energy `∑ |pᵢ - qᵢA(xᵢ)|²/2mᵢ + U(x)`. -/
noncomputable def magneticEnergy (mass charge : Fin N → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (U : Coordinates N → ℝ) (x : Coordinates N × Coordinates N) : ℝ :=
  (∑ i, ∑ a, kineticMomentum charge A x.1 x.2 i a ^ 2 / (2 * mass i)) + U x.1

private theorem measurable_shift (charge : Fin N → ℝ) (hA : Measurable A) :
    Measurable fun x : Coordinates N × Coordinates N =>
      (x.1, kineticMomentum charge A x.1 x.2) := by
  refine measurable_fst.prodMk (measurable_snd.sub ?_)
  refine Measurable.of_eval fun i => Measurable.of_eval fun a => ?_
  exact ((measurable_pi_apply a).comp (hA.comp ((measurable_pi_apply i).comp
    measurable_fst))).const_mul (charge i)

/-- **The vector potential disappears** from every integral over phase space of a function of the
positions and the velocities. -/
theorem lintegral_velocity_eq (ρ : Measure (Coordinates N)) [SFinite ρ] (charge : Fin N → ℝ)
    (hA : Measurable A) {F : Coordinates N × Coordinates N → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (x.1, kineticMomentum charge A x.1 x.2) ∂ρ.prod volume
      = ∫⁻ x, F x ∂ρ.prod volume := by
  have m : Measurable fun x : Coordinates N × Coordinates N =>
      F (x.1, kineticMomentum charge A x.1 x.2) := hF.comp (measurable_shift charge hA)
  rw [lintegral_prod _ m.aemeasurable, lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun q => ?_
  simp only [kineticMomentum]
  exact lintegral_sub_right_eq_self (μ := (volume : Measure (Coordinates N)))
    (fun p => F (q, p)) (fun i a => charge i * A (q i) a)

private theorem measurable_magneticEnergy (mass charge : Fin N → ℝ)
    (hA : Measurable A) (hU : Measurable U) : Measurable (magneticEnergy mass charge A U) := by
  refine (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun a _ => ?_).add
    (hU.comp measurable_fst)
  have m := (measurable_shift charge hA).snd
  exact (((measurable_pi_apply a).comp ((measurable_pi_apply i).comp m)).pow_const 2).div_const _

/-- **The partition function does not depend on the magnetic field.** -/
theorem magneticPartitionFunction_eq (hΛ : volume Λ ≠ ⊤) (h β : ℝ) (mass charge : Fin N → ℝ)
    (hA : Measurable A) (hU : Measurable U) :
    statePartitionFunction (gasMeasure N h Λ) (magneticEnergy mass charge A U) β
      = statePartitionFunction (gasMeasure N h Λ) (magneticEnergy mass charge 0 U) β := by
  have : IsFiniteMeasure (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => hΛ.lt_top
  have rep : ∀ B : (Fin 3 → ℝ) → Fin 3 → ℝ, Measurable B →
      ∫ x, exp (-β * magneticEnergy mass charge B U x)
          ∂(volume.restrict (Set.univ.pi fun _ : Fin N => Λ)).prod volume
        = (∫⁻ x, ENNReal.ofReal (exp (-β * magneticEnergy mass charge B U x))
          ∂(volume.restrict (Set.univ.pi fun _ : Fin N => Λ)).prod volume).toReal := by
    intro B hB
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (exp_pos _).le)
      ((measurable_magneticEnergy mass charge hB hU).const_mul (-β)).exp.aestronglyMeasurable
  unfold statePartitionFunction gasMeasure
  rw [integral_smul_measure, integral_smul_measure, rep A hA, rep 0 measurable_const]
  have zero : ∀ x : Coordinates N × Coordinates N,
      magneticEnergy mass charge 0 U (x.1, kineticMomentum charge A x.1 x.2)
        = magneticEnergy mass charge A U x := by
    intro x
    have e : kineticMomentum charge (0 : (Fin 3 → ℝ) → Fin 3 → ℝ) x.1
        (kineticMomentum charge A x.1 x.2) = kineticMomentum charge A x.1 x.2 := by
      funext i a
      simp [kineticMomentum]
    simp only [magneticEnergy, e]
  have key := lintegral_velocity_eq
    (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)) charge hA
    (F := fun x => ENNReal.ofReal (exp (-β * magneticEnergy mass charge 0 U x)))
    ((measurable_magneticEnergy mass charge measurable_const hU).const_mul (-β)).exp.ennreal_ofReal
  simp only [zero] at key
  rw [key]

/-- **The magnetization vanishes**: for any family of vector potentials `A(B)` the free energy
`-(1/β) log Z` does not depend on the strength `B` of the field. -/
theorem hasDerivAt_freeEnergy_field (hΛ : volume Λ ≠ ⊤) (h β : ℝ) (mass charge : Fin N → ℝ)
    {A : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ} (hA : ∀ B, Measurable (A B)) (hU : Measurable U) (B : ℝ) :
    HasDerivAt (fun B => -(1 / β) * log (statePartitionFunction (gasMeasure N h Λ)
      (magneticEnergy mass charge (A B) U) β)) 0 B := by
  simp only [magneticPartitionFunction_eq hΛ h β mass charge (hA _) hU]
  exact hasDerivAt_const _ _

end PhysicsMath.CondensedMatter.OrbitalMagnetism

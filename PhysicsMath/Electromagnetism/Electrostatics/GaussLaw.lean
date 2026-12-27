module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import PhysicsMath.Electromagnetism.Electrostatics.Poisson

/-!
# Gauss's law in integral form

The flux of the electric field through the surface of a box is the charge inside it.

## Physical assumptions
- Gauss's law `∇ · E = ρ` for a `C¹` field, `Electrostatics/Static.lean`.

## Main results
- `boxFlux_eq_charge`: `∮ E · n dA = ∫ ρ dV`
- `boxFlux_coulombSolution`: the same for the field of a charge distribution

## References
- E. M. Purcell, *Electricity and Magnetism*, §1.10
-/

@[expose] public section

open MeasureTheory Set PhysicsMath.Mathematics
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Electrostatics

/-- The outward flux of `E` through the surface of the box `[a, b]`: for each direction `i`, the
integral of `E_i` over the face `x_i = b_i` minus that over the face `x_i = a_i`. -/
noncomputable def boxFlux (E : Space → Space) (a b : Space) : ℝ :=
  ∑ i : Fin 3,
    ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), E (i.insertNth (b i) y) i)
      - ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), E (i.insertNth (a i) y) i)

/-- **Gauss's law on a box**: the flux of a `C¹` field with `∇ · E = ρ` through the surface of a box
is the charge in the box. -/
theorem boxFlux_eq_charge {E : Space → Space} {ρ : Space → ℝ} (hE : ContDiff ℝ 1 E)
    (hG : ∀ x, divergence E x = ρ x) {a b : Space} (hab : a ≤ b) :
    boxFlux E a b = ∫ x in Icc a b, ρ x := by
  have hEi : ∀ i, ContDiff ℝ 1 fun x => E x i := contDiff_pi.1 hE
  have hsum : (fun x => ∑ i : Fin 3, fderiv ℝ (fun y => E y i) x (Pi.single i 1))
      = divergence E := rfl
  have hc : Continuous (divergence E) :=
    continuous_finsetSum _ fun i _ => continuous_partialDeriv (hEi i)
  have h := integral_divergence_of_hasFDerivAt_off_countable' a b hab (fun i x => E x i)
    (fun i x => fderiv ℝ (fun y => E y i) x) ∅ countable_empty
    (fun i => (hEi i).continuous.continuousOn)
    (fun x _ i => ((hEi i).differentiable one_ne_zero x).hasFDerivAt)
    (by rw [hsum]; exact hc.continuousOn.integrableOn_Icc)
  rw [boxFlux, ← integral_congr_ae (ae_of_all _ hG), ← hsum]
  exact h.symm

/-- The flux of the field of a charge distribution through a box is the charge in the box. -/
theorem boxFlux_coulombSolution {ρ : Space → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (hρs : HasCompactSupport ρ) {a b : Space} (hab : a ≤ b) :
    boxFlux (negGrad (newtonPotential ρ)) a b = ∫ x in Icc a b, ρ x :=
  boxFlux_eq_charge
    (contDiff_pi.2 fun _ =>
      (contDiff_partialDeriv (n := 1) (contDiff_coulombSolution hρ hρs)).neg)
    (divergence_coulombSolution hρ hρs) hab

end PhysicsMath.Electromagnetism.Electrostatics

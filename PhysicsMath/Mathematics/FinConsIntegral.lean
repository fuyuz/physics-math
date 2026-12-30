module

public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Integrals over a product of equal factors

The first variable of an integral over `Fin (n + 1) → X` may be integrated last, and the variables
may be permuted.

## Main results
- `integral_pi_fin_cons`
- `integral_pi_comp_perm`
-/

@[expose] public section

open MeasureTheory

namespace PhysicsMath.Mathematics

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {n : ℕ}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The first variable is integrated last**:
`∫ F = ∫ t, ∫ x, F (t, x)` for an integrable function of `n + 1` variables. -/
theorem integral_pi_fin_cons {F : (Fin (n + 1) → X) → G}
    (hF : Integrable F (Measure.pi fun _ => μ)) :
    ∫ x, F x ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      = ∫ t, ∫ x, F (Fin.cons t x) ∂(Measure.pi fun _ : Fin n => μ) ∂μ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  have h' : ∀ p : X × (Fin n → X),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm p
        = Fin.cons p.1 p.2 := fun p => by
    change Fin.insertNth (α := fun _ => X) 0 p.1 p.2 = _
    rw [Fin.insertNth_zero]
    rfl
  rw [← h.integral_comp' F]
  have hi := h.integrable_comp_of_integrable hF
  simp only [Function.comp_def, h'] at hi ⊢
  exact integral_prod _ hi

/-- A permutation of the variables does not change the integral. -/
theorem integral_pi_comp_perm (σ : Equiv.Perm (Fin n)) (F : (Fin n → X) → G) :
    ∫ x, F (x ∘ σ) ∂(Measure.pi fun _ : Fin n => μ)
      = ∫ x, F x ∂(Measure.pi fun _ : Fin n => μ) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : Fin n => X) (fun _ => μ) σ.symm
  rw [← h.integral_comp' F]
  refine integral_congr_ae (ae_of_all _ fun x => congrArg F (funext fun i => ?_))
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  simp

end PhysicsMath.Mathematics

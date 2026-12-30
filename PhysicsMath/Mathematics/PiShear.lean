module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Translating some coordinates by a function of another one

On a finite product with a translation invariant measure on each factor, the map that subtracts
`τ (z i)` from the coordinates `z l` with `p l`, where `p i` fails, preserves the measure: it is a
skew product over the other coordinates. No physical assumptions.

## Main results
- `measurePreserving_pi_sub_apply`
-/

@[expose] public section

open MeasureTheory

namespace PhysicsMath.Mathematics

/-- Subtracting a function of the coordinate `i` from other coordinates preserves the product of
translation invariant measures. -/
theorem measurePreserving_pi_sub_apply {ι G : Type*} [Fintype ι] [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableSub₂ G] (μ : Measure G) [SigmaFinite μ]
    [μ.IsAddRightInvariant] (p : ι → Prop) [DecidablePred p] {i : ι} (hi : ¬p i) {τ : G → G}
    (hτ : Measurable τ) :
    MeasurePreserving (fun (z : ι → G) l => if p l then z l - τ (z i) else z l)
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => G) p with he
  have hsplit := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) p
  have hskew : MeasurePreserving (fun q : ({l // ¬p l} → G) × ({l // p l} → G) =>
      (q.1, fun l => q.2 l - τ (q.1 ⟨i, hi⟩)))
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ))
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) := by
    refine (MeasurePreserving.id _).skew_product
      (g := fun (a : {l // ¬p l} → G) (b : {l // p l} → G) l => b l - τ (a ⟨i, hi⟩))
      (by fun_prop) (ae_of_all _ fun a => ?_)
    exact (measurePreserving_pi _ _ fun _ : {l // p l} =>
      measurePreserving_sub_right μ (τ (a ⟨i, hi⟩))).map_eq
  have h := (hsplit.symm e).comp
    (Measure.measurePreserving_swap.comp (hskew.comp
      (Measure.measurePreserving_swap.comp hsplit)))
  convert h using 1
  funext z l
  by_cases hl : p l <;> simp [he, MeasurableEquiv.piEquivPiSubtypeProd, hl]

end PhysicsMath.Mathematics

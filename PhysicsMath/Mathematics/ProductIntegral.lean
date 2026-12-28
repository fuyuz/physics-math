module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Reordering iterated integrals

An integral over a product of four measure spaces, with the second variable moved to the inside.
Pure mathematics; no physical assumption is used.

## Main results
- `measurePreserving_prod_right_comm`
- `integral_inner_second`
-/

@[expose] public section

open MeasureTheory

namespace PhysicsMath.Mathematics

/-- Exchanging the last two factors preserves a product measure. -/
theorem measurePreserving_prod_right_comm {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (κ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite κ] :
    MeasurePreserving (fun x : (α × β) × γ => ((x.1.1, x.2), x.1.2)) ((μ.prod ν).prod κ)
      ((μ.prod κ).prod ν) := by
  have h1 := measurePreserving_prodAssoc μ ν κ
  have h2 := (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := κ))
  have h3 := (measurePreserving_prodAssoc μ κ ν).symm
  exact h3.comp (h2.comp h1)

/-- An integral over `a, b, u, ω` with `b` moved to the inside. -/
theorem integral_inner_second {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α} {ν : Measure β} {κ : Measure γ}
    {ρ : Measure δ} [SFinite μ] [SFinite ν] [SFinite κ] [SFinite ρ]
    {H : ((α × β) × γ) × δ → ℝ} (hH : Integrable H (((μ.prod ν).prod κ).prod ρ)) :
    ∫ p, H p ∂((μ.prod ν).prod κ).prod ρ
      = ∫ a, ∫ u, ∫ n, ∫ b, H (((a, b), u), n) ∂ν ∂ρ ∂κ ∂μ := by
  set T : ((α × γ) × δ) × β → ((α × β) × γ) × δ := fun q => (((q.1.1.1, q.2), q.1.1.2), q.1.2)
    with hT
  have h1 := measurePreserving_prod_right_comm (μ.prod κ) ρ ν
  have h2 := (measurePreserving_prod_right_comm μ κ ν).prod (MeasurePreserving.id ρ)
  have hmp : MeasurePreserving T (((μ.prod κ).prod ρ).prod ν) (((μ.prod ν).prod κ).prod ρ) :=
    h2.comp h1
  have hTm : MeasurableEmbedding T := by
    refine MeasurableEquiv.measurableEmbedding
      { toFun := T
        invFun := fun p => (((p.1.1.1, p.1.2), p.2), p.1.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        measurable_toFun := hmp.measurable
        measurable_invFun := ?_ }
    change Measurable fun p : ((α × β) × γ) × δ => (((p.1.1.1, p.1.2), p.2), p.1.1.2)
    fun_prop
  have hint := (hmp.integrable_comp_emb hTm).2 hH
  have hint2 := hint.integral_prod_left
  have e1 := integral_prod _ hint
  have e2 := integral_prod _ hint2
  have e3 := integral_prod _ hint2.integral_prod_left
  rw [← hmp.integral_comp hTm]
  exact e1.trans (e2.trans e3)

end PhysicsMath.Mathematics

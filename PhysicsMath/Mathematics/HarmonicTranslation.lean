module

public import PhysicsMath.Mathematics.MaximumPrinciple

/-!
# Translates of harmonic functions

Pure analysis; no physical assumption is used.
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Set

variable {d : ℕ} {u : (Fin d → ℝ) → ℝ} {U : Set (Fin d → ℝ)}

theorem partialDeriv_fun_comp_sub_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin d → ℝ) → E) (a x : Fin d → ℝ) (i : Fin d) :
    partialDeriv i (fun y => f (y - a)) x = partialDeriv i f (x - a) := by
  simp only [partialDeriv, fderiv_comp_sub]

/-- `partialDeriv_fun_comp_sub_right` as an equality of functions. -/
theorem partialDeriv_comp_sub_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin d → ℝ) → E) (a : Fin d → ℝ) (i : Fin d) :
    partialDeriv i (fun y => f (y - a)) = fun y => partialDeriv i f (y - a) :=
  funext fun y => partialDeriv_fun_comp_sub_right f a y i

/-- A translate of a harmonic function is harmonic on the translated set. -/
theorem IsHarmonicOn.comp_sub_right (h : IsHarmonicOn u U) (a : Fin d → ℝ) :
    IsHarmonicOn (fun y => u (y - a)) ((fun y => y - a) ⁻¹' U) := by
  refine ⟨h.contDiffOn.comp (contDiff_id.sub contDiff_const).contDiffOn
    (mapsTo_preimage _ _), fun x hx => ?_⟩
  have h0 := h.laplacian_eq_zero (x - a) hx
  unfold laplacian at h0 ⊢
  simpa only [partialDeriv_comp_sub_right, partialDeriv_fun_comp_sub_right] using h0

end PhysicsMath.Mathematics

module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import PhysicsMath.Thermodynamics.Equilibrium.Concavity

/-!
# Equilibrium between two systems

The two systems may be different substances. Concavity is assumed for each entropy; by
`isSuperadditive_iff_concaveOn` it follows from extensivity and the second law.

## Main results
- `isExchangeEquilibrium_iff`: two systems are in equilibrium under exchange of `L` if and only if
  the derivatives of their entropies agree on `L`
- `IsExchangeEquilibrium.trans`: equilibrium is transitive

## References
- H. B. Callen, *Thermodynamics*, 2nd ed., Ch. 2
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.Thermodynamics.Equilibrium

open Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D₁ D₂ D₃ : Set E} {S₁ S₂ S₃ : E → ℝ} {L : Submodule ℝ E} {X Y Z : E}

/-- In equilibrium the derivatives of the two entropies agree on the exchanged quantities. This
needs no concavity. -/
theorem IsExchangeEquilibrium.fderiv_eq (h : IsExchangeEquilibrium D₁ D₂ S₁ S₂ L X Y)
    (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (h₁ : DifferentiableAt ℝ S₁ X)
    (h₂ : DifferentiableAt ℝ S₂ Y) {d : E} (hd : d ∈ L) :
    fderiv ℝ S₁ X d = fderiv ℝ S₂ Y d := by
  have hf : HasDerivAt (fun t : ℝ => S₁ (X + t • d) + S₂ (Y + t • -d))
      (fderiv ℝ S₁ X d + fderiv ℝ S₂ Y (-d)) 0 := by
    have a := hasDerivAt_comp_line (f := S₁) (X := X) (d := d) (s := 0) (by simpa using h₁)
    have b := hasDerivAt_comp_line (f := S₂) (X := Y) (d := -d) (s := 0) (by simpa using h₂)
    exact (a.add b).congr_deriv (by rw [zero_smul, zero_smul, add_zero, add_zero])
  have hmax : IsLocalMax (fun t : ℝ => S₁ (X + t • d) + S₂ (Y + t • -d)) 0 := by
    have m₁ : ∀ᶠ t : ℝ in 𝓝 0, X + t • d ∈ D₁ :=
      (hD₁.preimage (by fun_prop : Continuous fun t : ℝ => X + t • d)).mem_nhds
        (by simpa using h.mem_left)
    have m₂ : ∀ᶠ t : ℝ in 𝓝 0, Y + t • -d ∈ D₂ :=
      (hD₂.preimage (by fun_prop : Continuous fun t : ℝ => Y + t • -d)).mem_nhds
        (by simpa using h.mem_right)
    filter_upwards [m₁, m₂] with t ht₁ ht₂
    have hsub : Y - t • d = Y + t • -d := by rw [smul_neg, sub_eq_add_neg]
    have := h.entropy_le (t • d) (L.smul_mem t hd) ht₁ (hsub ▸ ht₂)
    simpa [hsub] using this
  have := hmax.hasDerivAt_eq_zero hf
  rw [map_neg] at this
  linarith

/-- For concave entropies, agreement of the derivatives on `L` implies equilibrium. -/
theorem isExchangeEquilibrium_of_fderiv_eq (h₁ : ConcaveOn ℝ D₁ S₁) (h₂ : ConcaveOn ℝ D₂ S₂)
    (hX : X ∈ D₁) (hY : Y ∈ D₂) (hd₁ : DifferentiableAt ℝ S₁ X) (hd₂ : DifferentiableAt ℝ S₂ Y)
    (h : ∀ d ∈ L, fderiv ℝ S₁ X d = fderiv ℝ S₂ Y d) :
    IsExchangeEquilibrium D₁ D₂ S₁ S₂ L X Y := by
  refine ⟨hX, hY, fun d hd m₁ m₂ => ?_⟩
  have a := h₁.le_add_fderiv hX m₁ hd₁
  have b := h₂.le_add_fderiv hY m₂ hd₂
  rw [add_sub_cancel_left] at a
  rw [sub_sub_cancel_left, map_neg, ← h d hd] at b
  linarith

/-- **Condition of equilibrium**: two systems with concave differentiable entropies are in
equilibrium under exchange of `L` if and only if the derivatives of the entropies agree on `L`. -/
theorem isExchangeEquilibrium_iff (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (h₁ : ConcaveOn ℝ D₁ S₁)
    (h₂ : ConcaveOn ℝ D₂ S₂) (hX : X ∈ D₁) (hY : Y ∈ D₂) (hd₁ : DifferentiableAt ℝ S₁ X)
    (hd₂ : DifferentiableAt ℝ S₂ Y) :
    IsExchangeEquilibrium D₁ D₂ S₁ S₂ L X Y ↔ ∀ d ∈ L, fderiv ℝ S₁ X d = fderiv ℝ S₂ Y d :=
  ⟨fun h _ hd => h.fderiv_eq hD₁ hD₂ hd₁ hd₂ hd,
    isExchangeEquilibrium_of_fderiv_eq h₁ h₂ hX hY hd₁ hd₂⟩

/-- **Transitivity of equilibrium**: if the first system is in equilibrium with the second, and the
second with the third, then the first is in equilibrium with the third. Only the entropy of the
middle system has to be differentiable. -/
theorem IsExchangeEquilibrium.trans (h₁₂ : IsExchangeEquilibrium D₁ D₂ S₁ S₂ L X Y)
    (h₂₃ : IsExchangeEquilibrium D₂ D₃ S₂ S₃ L Y Z) (hD₂ : IsOpen D₂)
    (hc₁ : ConcaveOn ℝ D₁ S₁) (hc₃ : ConcaveOn ℝ D₃ S₃) (hd₂ : DifferentiableAt ℝ S₂ Y) :
    IsExchangeEquilibrium D₁ D₃ S₁ S₃ L X Z := by
  refine ⟨h₁₂.mem_left, h₂₃.mem_right, fun d hd m₁ m₃ => ?_⟩
  set g : ℝ → ℝ := fun t => S₂ (Y + t • -d) + S₂ (Y + t • d) with hg
  have hg' : HasDerivAt g 0 0 := by
    have a := hasDerivAt_comp_line (f := S₂) (X := Y) (d := -d) (s := 0) (by simpa using hd₂)
    have b := hasDerivAt_comp_line (f := S₂) (X := Y) (d := d) (s := 0) (by simpa using hd₂)
    exact (a.add b).congr_deriv (by rw [zero_smul, zero_smul, add_zero, map_neg, neg_add_cancel])
  have hslope := hg'.tendsto_slope_zero_right.neg
  rw [neg_zero] at hslope
  have key : ∀ᶠ t : ℝ in 𝓝[>] 0,
      S₁ (X + d) + S₃ (Z - d) - (S₁ X + S₃ Z) ≤ -(t⁻¹ • (g (0 + t) - g 0)) := by
    have n₁ : ∀ᶠ t : ℝ in 𝓝 0, Y + t • -d ∈ D₂ :=
      (hD₂.preimage (by fun_prop : Continuous fun t : ℝ => Y + t • -d)).mem_nhds
        (by simpa using h₁₂.mem_right)
    have n₂ : ∀ᶠ t : ℝ in 𝓝 0, Y + t • d ∈ D₂ :=
      (hD₂.preimage (by fun_prop : Continuous fun t : ℝ => Y + t • d)).mem_nhds
        (by simpa using h₁₂.mem_right)
    filter_upwards [n₁.filter_mono nhdsWithin_le_nhds, n₂.filter_mono nhdsWithin_le_nhds,
      Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht₁ ht₂ ht
    have e₁ : (1 - t) • X + t • (X + d) = X + t • d := by module
    have e₃ : (1 - t) • Z + t • (Z - d) = Z - t • d := by module
    have e₂ : Y - t • d = Y + t • -d := by rw [smul_neg, sub_eq_add_neg]
    have h0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h1 : 1 - t + t = 1 := sub_add_cancel 1 t
    have p₁ := hc₁.1 h₁₂.mem_left m₁ h0 ht.1.le h1
    have p₃ := hc₃.1 h₂₃.mem_right m₃ h0 ht.1.le h1
    have q₁ := hc₁.2 h₁₂.mem_left m₁ h0 ht.1.le h1
    have q₃ := hc₃.2 h₂₃.mem_right m₃ h0 ht.1.le h1
    rw [e₁] at p₁ q₁
    rw [e₃] at p₃ q₃
    simp only [smul_eq_mul] at q₁ q₃
    have r₁ := h₁₂.entropy_le (t • d) (L.smul_mem t hd) p₁ (e₂ ▸ ht₁)
    have r₃ := h₂₃.entropy_le (t • d) (L.smul_mem t hd) ht₂ p₃
    rw [e₂] at r₁
    have hg0 : g 0 = S₂ Y + S₂ Y := by simp only [hg, zero_smul, add_zero]
    have hΔ : t * (S₁ (X + d) + S₃ (Z - d) - (S₁ X + S₃ Z)) ≤ g 0 - g t := by
      rw [hg0]
      simp only [hg]
      linarith
    rw [zero_add, smul_eq_mul, ← mul_neg, neg_sub, inv_mul_eq_div, le_div_iff₀' ht.1]
    exact hΔ
  linarith [ge_of_tendsto hslope key]

end PhysicsMath.Thermodynamics.Equilibrium

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Partial derivatives of functions of two coordinates

The partial derivatives of `y ↦ F (y i) (y j)`, for the components of metrics that depend on two of
the coordinates. Pure calculus; no physical assumption is used.

## Main results
- `differentiableAt_two_coords`, `partialDeriv_two_coords`
-/

@[expose] public section

namespace PhysicsMath.Mathematics.PseudoRiemannian

/-- A differentiable function of two coordinates is differentiable. -/
theorem differentiableAt_two_coords {n : ℕ} {y : Fin n → ℝ} {F : ℝ → ℝ → ℝ} {i j : Fin n}
    (hF : DifferentiableAt ℝ (fun p : ℝ × ℝ => F p.1 p.2) (y i, y j)) :
    DifferentiableAt ℝ (fun z : Fin n → ℝ => F (z i) (z j)) y := by
  have hp : DifferentiableAt ℝ (fun z : Fin n → ℝ => ((z i, z j) : ℝ × ℝ)) y :=
    (differentiableAt_apply i y).prodMk (differentiableAt_apply j y)
  exact DifferentiableAt.comp (g := fun p : ℝ × ℝ => F p.1 p.2) y hF hp

/-- The partial derivatives of a function of two coordinates:
`∂_c F(y^i, y^j) = δ_ci ∂₁F + δ_cj ∂₂F`. -/
theorem partialDeriv_two_coords {n : ℕ} {y : Fin n → ℝ} {F : ℝ → ℝ → ℝ} {F₁ F₂ : ℝ}
    {i j : Fin n} (hF : DifferentiableAt ℝ (fun p : ℝ × ℝ => F p.1 p.2) (y i, y j))
    (h₁ : HasDerivAt (fun s => F s (y j)) F₁ (y i))
    (h₂ : HasDerivAt (fun s => F (y i) s) F₂ (y j)) (c : Fin n) :
    partialDeriv c (fun z => F (z i) (z j)) y
      = (if c = i then F₁ else 0) + (if c = j then F₂ else 0) := by
  set L := fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (y i, y j) with hL
  have c₁ : HasDerivAt (fun s : ℝ => ((s, y j) : ℝ × ℝ)) (1, 0) (y i) :=
    (hasDerivAt_id' (y i)).prodMk (hasDerivAt_const (y i) (y j))
  have c₂ : HasDerivAt (fun s : ℝ => ((y i, s) : ℝ × ℝ)) (0, 1) (y j) :=
    (hasDerivAt_const (y j) (y i)).prodMk (hasDerivAt_id' (y j))
  have d₁ : HasDerivAt (fun s => F s (y j)) (L (1, 0)) (y i) :=
    HasFDerivAt.comp_hasDerivAt (l := fun p : ℝ × ℝ => F p.1 p.2) (y i) hF.hasFDerivAt c₁
  have d₂ : HasDerivAt (fun s => F (y i) s) (L (0, 1)) (y j) :=
    HasFDerivAt.comp_hasDerivAt (l := fun p : ℝ × ℝ => F p.1 p.2) (y j) hF.hasFDerivAt c₂
  have e₁ : L (1, 0) = F₁ := d₁.unique h₁
  have e₂ : L (0, 1) = F₂ := d₂.unique h₂
  have h : HasFDerivAt (fun z : Fin n → ℝ => F (z i) (z j))
      (L.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).prod
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j))) y := by
    have hp : HasFDerivAt (fun z : Fin n → ℝ => ((z i, z j) : ℝ × ℝ))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).prod
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)) y :=
      HasFDerivAt.prodMk (hasFDerivAt_apply i y) (hasFDerivAt_apply j y)
    exact HasFDerivAt.comp (g := fun p : ℝ × ℝ => F p.1 p.2) y hF.hasFDerivAt hp
  have key : ∀ s t : ℝ, L (s, t) = s * F₁ + t * F₂ := fun s t => by
    have : ((s, t) : ℝ × ℝ) = s • (1, 0) + t • (0, 1) := by simp
    rw [this, map_add, map_smul, map_smul, e₁, e₂, smul_eq_mul, smul_eq_mul]
  rw [partialDeriv, h.fderiv]
  change L (Pi.single (M := fun _ : Fin n => ℝ) c 1 i,
    Pi.single (M := fun _ : Fin n => ℝ) c 1 j) = _
  rw [key]
  simp [Pi.single_apply, eq_comm]

end PhysicsMath.Mathematics.PseudoRiemannian

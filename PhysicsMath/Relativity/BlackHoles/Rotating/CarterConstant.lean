module

public import PhysicsMath.Relativity.BlackHoles.Rotating.EquatorialOrbits

/-!
# Carter's constant

Besides `g_μν u^μ u^ν = η`, the energy `E` and the angular momentum `L`, every geodesic of Kerr's
metric has a fourth constant,

`K = (1 - u²) p_u² + (a (1 - u²) E - L)²/(1 - u²) + η a² u²`, `p_μ = g_μν u^ν`.

It is the separation constant of the equation of Hamilton and Jacobi: it can also be written with
`r` and `p_r` alone, `K = -(Δ p_r² + 2 ((r² + a²) E - a L) p_r + η r²)`.

## Physical assumptions
- Free fall follows geodesics (test particles and light).

## Main definitions
- `kerrCarterConstant`

## Main results
- `kerrCarterConstant_eq_radial`
- `kerrCarterConstant_eq_of_isGeodesicOn`

## References
- B. Carter, *Global Structure of the Kerr Family of Gravitational Fields*, Phys. Rev. 174, 1559
  (1968), doi 10.1103/PhysRev.174.1559
-/

@[expose] public section

open scoped Topology Matrix
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.BlackHoles

variable {M a : ℝ} {x : ℝ → Fin 4 → ℝ} {s : Set ℝ} {l₁ l₂ : ℝ}

/-- **Carter's constant** of a velocity `w` at the point `y`. -/
noncomputable def kerrCarterConstant (M a : ℝ) (y w : Fin 4 → ℝ) : ℝ :=
  (1 - y 2 ^ 2) * (kerrMatrix M a (y 1) (y 2) *ᵥ w) 2 ^ 2
    + (a * (1 - y 2 ^ 2) * kerrEnergy M a y w - kerrAngularMomentum M a y w) ^ 2 / (1 - y 2 ^ 2)
    + (w ⬝ᵥ (kerrMatrix M a (y 1) (y 2) *ᵥ w)) * a ^ 2 * y 2 ^ 2

/-- **Separation**: Carter's constant expressed by the radial motion. -/
theorem kerrCarterConstant_eq_radial {y w : Fin 4 → ℝ} (hy : y ∈ kerrDomain a) :
    kerrCarterConstant M a y w
      = -(kerrDelta M a (y 1) * (kerrMatrix M a (y 1) (y 2) *ᵥ w) 1 ^ 2
        + 2 * ((y 1 ^ 2 + a ^ 2) * kerrEnergy M a y w - a * kerrAngularMomentum M a y w)
          * (kerrMatrix M a (y 1) (y 2) *ᵥ w) 1
        + (w ⬝ᵥ (kerrMatrix M a (y 1) (y 2) *ᵥ w)) * y 1 ^ 2) := by
  have hS : y 1 ^ 2 + a ^ 2 * y 2 ^ 2 ≠ 0 := hy.1.ne'
  have hs : 1 - y 2 ^ 2 ≠ 0 := (sub_pos.2 hy.2).ne'
  simp only [kerrCarterConstant, kerrEnergy, kerrAngularMomentum, dotProduct, Matrix.mulVec,
    Fin.sum_univ_four, kerrMatrix, kerrSigma, kerrDelta, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  generalize hT : y 1 ^ 2 + a ^ 2 * y 2 ^ 2 = T at hS ⊢
  field_simp
  subst hT
  ring

/-- **Carter's constant does not change along a geodesic.** -/
theorem kerrCarterConstant_eq_of_isGeodesicOn (hx : IsGeodesicOn (kerrMetric M a) x s)
    (hs : IsOpen s) (hs' : IsPreconnected s) (h₁ : l₁ ∈ s) (h₂ : l₂ ∈ s) :
    kerrCarterConstant M a (x l₁) (deriv x l₁) = kerrCarterConstant M a (x l₂) (deriv x l₂) := by
  have h : ∀ l ∈ s, HasDerivAt (fun t => kerrCarterConstant M a (x t) (deriv x t)) 0 l := by
    intro l hl
    have hmem := hx.mem_domain l hl
    have hsl : 1 - x l 2 ^ 2 ≠ 0 := (sub_pos.2 hmem.2).ne'
    have hu : HasDerivAt (fun t => x t 2) (deriv x l 2) l :=
      hasDerivAt_pi.1 (hx.differentiableAt l hl).hasDerivAt 2
    have hsin : HasDerivAt (fun t => 1 - x t 2 ^ 2) (-(2 * x l 2 * deriv x l 2)) l :=
      ((hu.fun_pow 2).const_sub 1).congr_deriv (by push_cast; ring)
    -- `p_u`, `E`, `L` and `η`
    have hp : HasDerivAt (fun t => (kerrMatrix M a (x t 1) (x t 2) *ᵥ deriv x t) 2)
        (deriv x l ⬝ᵥ (kerrDerivU M a (x l 1) (x l 2) *ᵥ deriv x l) / 2) l := by
      have h := hasDerivAt_covariant_velocity hx hl 2
      rw [matrixDeriv_kerrMetric hmem] at h
      exact h
    have hcyc : ∀ k : Fin 4, k = 0 ∨ k = 3 →
        HasDerivAt (fun t => (kerrMatrix M a (x t 1) (x t 2) *ᵥ deriv x t) k) 0 l := by
      intro k hk
      refine (hasDerivAt_covariant_velocity hx hl k).congr_deriv ?_
      rw [matrixDeriv_kerrMetric hmem]
      rcases hk with rfl | rfl <;> simp
    have hE : HasDerivAt (fun t => kerrEnergy M a (x t) (deriv x t)) 0 l := hcyc 0 (Or.inl rfl)
    have hL : HasDerivAt (fun t => kerrAngularMomentum M a (x t) (deriv x t)) 0 l :=
      (hcyc 3 (Or.inr rfl)).fun_neg.congr_deriv neg_zero
    have hη : HasDerivAt (fun t => deriv x t ⬝ᵥ (kerrMatrix M a (x t 1) (x t 2) *ᵥ deriv x t))
        0 l := hx.hasDerivAt_metric_velocity hl
    have h := ((hsin.fun_mul (hp.fun_pow 2)).fun_add
      (((((hsin.const_mul a).fun_mul hE).fun_sub hL).fun_pow 2).fun_div hsin hsl)).fun_add
      ((hη.mul_const (a ^ 2)).fun_mul (hu.fun_pow 2))
    refine h.congr_deriv ?_
    have hS : x l 1 ^ 2 + a ^ 2 * x l 2 ^ 2 ≠ 0 := hmem.1.ne'
    simp only [kerrEnergy, kerrAngularMomentum, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
      kerrMatrix, kerrDerivU, kerrSigma, kerrDelta, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    generalize hT : x l 1 ^ 2 + a ^ 2 * x l 2 ^ 2 = T at hS ⊢
    push_cast
    field_simp
    subst hT
    ring
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun l hl => (h l hl).differentiableAt.differentiableWithinAt) (fun l hl => (h l hl).deriv)
    h₁ h₂

end PhysicsMath.Relativity.BlackHoles

module

public import PhysicsMath.CondensedMatter.Superconductivity.Basic
public import PhysicsMath.Mathematics.ComplexFields

/-!
# Fields that depend on one coordinate

For `ψ(x₀)` the Ginzburg–Landau expressions become ordinary derivatives. Used for the domain wall
and for the Josephson link. Nothing is assumed about nature here.

## Main results
- `supercurrent_oneDim`: the supercurrent is `linkCurrent`
- `glOperator_oneDim`: without vector potential `G = -(ħ²/2m) ψ'' + αψ + β|ψ|²ψ`

## References
- M. Tinkham, *Introduction to Superconductivity*, ch. 4
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped ContDiff ComplexConjugate

namespace PhysicsMath.CondensedMatter.Superconductivity

variable {M : Material} {ψ ψ' ψ'' : ℝ → ℂ}

/-- The current density `(q/m) Re(ψ̄(-iħ∂ - qa)ψ)` in one dimension. -/
noncomputable def linkCurrent (M : Material) (a : ℝ → ℝ) (ψ ψ' : ℝ → ℂ) (x : ℝ) : ℝ :=
  M.q / M.m * (M.ħ * (conj (ψ x) * ψ' x).im - M.q * a x * ‖ψ x‖ ^ 2)

/-- `linkCurrent` is the supercurrent of the theory for fields that depend on one coordinate. -/
theorem supercurrent_oneDim {x : Space} (hψ : HasDerivAt ψ (ψ' (x 0)) (x 0)) (a : ℝ → ℝ) :
    supercurrent M (fun y => ψ (y 0)) (fun y => ![a (y 0), 0, 0]) x 0
      = linkCurrent M a ψ ψ' (x 0) := by
  have h : (conj (ψ (x 0)) * kineticMomentum M (fun y => ![a (y 0), 0, 0])
        (fun y => ψ (y 0)) 0 x).re
      = M.ħ * (conj (ψ (x 0)) * ψ' (x 0)).im - M.q * a (x 0) * ‖ψ (x 0)‖ ^ 2 := by
    rw [kineticMomentum, partialDeriv_comp_first hψ]
    simp only [↓reduceIte, Matrix.cons_val_zero, Complex.sq_norm, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [supercurrent, h, linkCurrent]

/-- The first Ginzburg–Landau equation for a field that depends on one coordinate, without vector
potential: `G = -(ħ²/2m) ψ'' + αψ + β|ψ|²ψ`, the equation of a link. -/
theorem glOperator_oneDim {x : Space} (hψ : ∀ t, HasDerivAt ψ (ψ' t) t)
    (hψ' : HasDerivAt ψ' (ψ'' (x 0)) (x 0)) :
    glOperator M (fun y => ψ (y 0)) 0 x = -(M.ħ ^ 2 / (2 * M.m) : ℝ) * ψ'' (x 0)
      + M.α * ψ (x 0) + (M.β * ‖ψ (x 0)‖ ^ 2 : ℝ) * ψ (x 0) := by
  have hP : ∀ i, kineticMomentum M 0 (fun y => ψ (y 0)) i
      = fun y => if i = 0 then -(Complex.I * M.ħ) * ψ' (y 0) else 0 := by
    intro i
    funext y
    rw [kineticMomentum, partialDeriv_comp_first (hψ (y 0))]
    split <;> simp
  have h : ∀ i, kineticMomentum M 0 (kineticMomentum M 0 (fun y => ψ (y 0)) i) i x
      = if i = 0 then -(M.ħ : ℂ) ^ 2 * ψ'' (x 0) else 0 := by
    intro i
    rw [kineticMomentum, hP]
    rcases eq_or_ne i 0 with rfl | hi
    · have hd := partialDeriv_comp_first (f := fun t => -(Complex.I * M.ħ) * ψ' t)
        (x := x) (hψ'.const_mul _) 0
      simp only [↓reduceIte, hd, Pi.zero_apply, mul_zero, Complex.ofReal_zero, zero_mul, sub_zero]
      linear_combination ((M.ħ : ℂ) ^ 2 * ψ'' (x 0)) * Complex.I_sq
    · simp [hi]
  have hm : (M.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 M.m_pos.ne'
  simp only [glOperator, h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  push_cast
  field_simp
  ring

end PhysicsMath.CondensedMatter.Superconductivity

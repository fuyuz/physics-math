module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import PhysicsMath.QuantumMechanics.Foundations.NormConservation
public import PhysicsMath.QuantumMechanics.MixedStates.Basic

/-!
# The von Neumann equation

The density operator of a solution of the Schrödinger equation satisfies `iħ dρ/dt = [H, ρ]`.
Since the equation is linear in `ρ`, so does every ensemble of solutions.

## Main results
- `vonNeumann_rankOne`: the equation for `|ψ⟩⟨ψ|`
- `vonNeumann_ofState`: the equation for the density operator of the state at time `t`
- `vonNeumann_mix`: the equation for an ensemble

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §3.4
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumMechanics.MixedStates

open Foundations InnerProductSpace DensityOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The product rule for `|f⟩⟨g|`. -/
theorem hasDerivAt_rankOne {f g : ℝ → H} {f' g' : H} {t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => rankOne ℂ (f s) (g s))
      (rankOne ℂ (f t) g' + rankOne ℂ f' (g t)) t := by
  have hsmul : ∀ (r : ℝ) (x y : H), rankOne ℂ (r • x) y = r • rankOne ℂ x y ∧
      rankOne ℂ x (r • y) = r • rankOne ℂ x y := fun r x y => by
    constructor <;> ext z <;>
      simp only [← Complex.coe_smul, smul_apply, rankOne_apply, inner_smul_left,
        Complex.conj_ofReal, mul_smul]
    rw [smul_comm]
  have hB : IsBoundedBilinearMap ℝ (fun p : H × H => rankOne ℂ p.1 p.2) :=
    { add_left := fun x₁ x₂ y => by simp
      smul_left := fun r x y => (hsmul r x y).1
      add_right := fun x y₁ y₂ => by simp
      smul_right := fun r x y => (hsmul r x y).2
      bound := ⟨1, one_pos, fun x y => by rw [norm_rankOne, one_mul]⟩ }
  exact (hB.hasFDerivAt (f t, g t)).comp_hasDerivAt t (hf.prodMk hg)

variable [FiniteDimensional ℂ H] [CompleteSpace H]
variable {ħ : ℝ} {Ham : Observable H}

omit [FiniteDimensional ℂ H] in
/-- The derivative of `|ψ⟩⟨ψ|` along a solution of the Schrödinger equation. -/
theorem hasDerivAt_rankOne_schrodinger {ψ : ℝ → H} (h : IsSchrodingerEvolution ħ Ham ψ) (t : ℝ) :
    HasDerivAt (fun s => rankOne ℂ (ψ s) (ψ s))
      (-(Complex.I / ħ) • ⁅(Ham : H →L[ℂ] H), rankOne ℂ (ψ t) (ψ t)⁆) t := by
  have hψ := h.hasDerivAt t
  refine (hasDerivAt_rankOne hψ hψ).congr_deriv ?_
  have hc : conj (-(Complex.I / ħ)) = Complex.I / ħ := by
    rw [map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal, neg_div, neg_neg]
  have hsymm : ∀ x y : H, ⟪(Ham : H →L[ℂ] H) x, y⟫_ℂ = ⟪x, (Ham : H →L[ℂ] H) y⟫_ℂ :=
    fun x y => Ham.2.isSymmetric x y
  ext z
  simp only [Ring.lie_def, add_apply, smul_apply, sub_apply, mul_apply_eq_comp, rankOne_apply,
    inner_smul_left, hc, hsymm, map_smul]
  module

omit [FiniteDimensional ℂ H] in
/-- **Von Neumann equation** for a solution of the Schrödinger equation:
`iħ d(|ψ⟩⟨ψ|)/dt = [H, |ψ⟩⟨ψ|]`. -/
theorem vonNeumann_rankOne {ψ : ℝ → H} (h : IsSchrodingerEvolution ħ Ham ψ) (t : ℝ) :
    (Complex.I * ħ) • deriv (fun s => rankOne ℂ (ψ s) (ψ s)) t
      = ⁅(Ham : H →L[ℂ] H), rankOne ℂ (ψ t) (ψ t)⁆ := by
  have hħ : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.hbar_pos.ne'
  have hc : Complex.I * ħ * -(Complex.I / ħ) = 1 := by
    field_simp
    rw [Complex.I_sq, neg_neg]
  rw [(hasDerivAt_rankOne_schrodinger h t).deriv, smul_smul, hc, one_smul]

/-- **Von Neumann equation** for the density operator of a normalized solution:
`iħ dρ/dt = [H, ρ]`. -/
theorem vonNeumann_ofState {ψ : ℝ → H} (h : IsSchrodingerEvolution ħ Ham ψ) (h0 : ‖ψ 0‖ = 1)
    (t : ℝ) :
    (Complex.I * ħ) • deriv (fun s => (ofState (h.state h0 s)).op) t
      = ⁅(Ham : H →L[ℂ] H), (ofState (h.state h0 t)).op⁆ :=
  vonNeumann_rankOne h t

/-- **Von Neumann equation** for an ensemble of solutions of the Schrödinger equation. -/
theorem vonNeumann_mix {κ : Type*} [Fintype κ] (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hsum : ∑ k, w k = 1) {ψ : κ → ℝ → H} (h : ∀ k, IsSchrodingerEvolution ħ Ham (ψ k))
    (h0 : ∀ k, ‖ψ k 0‖ = 1) (t : ℝ) :
    (Complex.I * ħ) • deriv (fun s => (mix w hw hsum fun k => ofState ((h k).state (h0 k) s)).op) t
      = ⁅(Ham : H →L[ℂ] H), (mix w hw hsum fun k => ofState ((h k).state (h0 k) t)).op⁆ := by
  have hd : HasDerivAt (fun s => ∑ k, (w k : ℂ) • rankOne ℂ (ψ k s) (ψ k s))
      (∑ k, (w k : ℂ) • deriv (fun s => rankOne ℂ (ψ k s) (ψ k s)) t) t :=
    HasDerivAt.fun_sum fun k _ =>
      (hasDerivAt_rankOne_schrodinger (h k) t).differentiableAt.hasDerivAt.const_smul (w k : ℂ)
  change (Complex.I * ħ) • deriv (fun s => ∑ k, (w k : ℂ) • rankOne ℂ (ψ k s) (ψ k s)) t
    = ⁅(Ham : H →L[ℂ] H), ∑ k, (w k : ℂ) • rankOne ℂ (ψ k t) (ψ k t)⁆
  rw [hd.deriv, Finset.smul_sum, Ring.lie_def, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm, vonNeumann_rankOne (h k), Ring.lie_def, smul_sub, mul_smul_comm,
    smul_mul_assoc]

end PhysicsMath.QuantumMechanics.MixedStates

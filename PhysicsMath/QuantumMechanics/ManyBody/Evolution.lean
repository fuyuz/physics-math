module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import PhysicsMath.Mathematics.OperatorExponential
public import PhysicsMath.Mathematics.TimeAverage
public import PhysicsMath.QuantumMechanics.Foundations.NormConservation
public import PhysicsMath.QuantumMechanics.ManyBody.Support

/-!
# Time evolution of observables

For a Hamiltonian `H` of the lattice system, the Heisenberg evolution of an operator `A` is
`τ_t A = e^{itH} A e^{-itH}` (units with `ħ = 1`). It is not a new assumption: `expectation_eq`
derives it from the Schrödinger equation of `QuantumMechanics/Foundations`.

## Main definitions
- `propagator H t`: the unitary `e^{itH}`
- `heisenberg H t`: the *-automorphism `τ_t`

## Main results
- `norm_heisenberg`: `τ_t` preserves the norm
- `heisenberg_add`: `τ_{s+t} = τ_s ∘ τ_t`
- `heisenberg_of_commutator_eq_smul`: operators that lower the energy by a fixed amount oscillate
- `propagator_apply_eigenvector`: `e^{itH}` on eigenvectors
- `hasDerivAt_heisenberg`: `d/dt τ_t A = i [H, τ_t A]`
- `isSchrodingerEvolution_propagator`: `e^{-itH} ψ` solves the Schrödinger equation
- `eq_propagator_apply`: every solution has this form
- `expectation_eq`: the Schrödinger and Heisenberg pictures give the same expectation values

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §2.2
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace PhysicsMath.QuantumMechanics.ManyBody

open Foundations Mathematics

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {Q : Λ → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)]

/-- The unitary operator `e^{itH}`. -/
noncomputable def propagator (H : selfAdjoint (Op Q)) (t : ℝ) : unitary (Op Q) :=
  selfAdjoint.expUnitary (t • H)

variable (H : selfAdjoint (Op Q))

/-- `propagator H t` is the exponential of `t (i H)`. -/
theorem coe_propagator (t : ℝ) :
    (propagator H t : Op Q) = exp (t • (Complex.I • (H : Op Q))) := by
  rw [propagator, selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, smul_comm]

/-- The Hamiltonian commutes with its propagator. -/
theorem commute_propagator_hamiltonian (t : ℝ) :
    Commute (propagator H t : Op Q) (H : Op Q) := by
  rw [coe_propagator]
  exact (((Commute.refl (H : Op Q)).smul_left Complex.I).smul_left t).exp_left

/-- **The Heisenberg evolution** `τ_t A = e^{itH} A e^{-itH}`, a *-automorphism of the
operators. -/
noncomputable def heisenberg (t : ℝ) : Op Q ≃⋆ₐ[ℂ] Op Q :=
  Unitary.conjStarAlgAut ℂ (Op Q) (propagator H t)

/-- `τ_t A = U A U†` with `U = e^{itH}`. -/
theorem heisenberg_apply (t : ℝ) (A : Op Q) :
    heisenberg H t A = (propagator H t : Op Q) * A * star (propagator H t : Op Q) := rfl

/-- The energy does not evolve: `τ_t H = H`. -/
theorem heisenberg_hamiltonian (t : ℝ) : heisenberg H t (H : Op Q) = H := by
  rw [heisenberg_apply, (commute_propagator_hamiltonian H t).eq, mul_assoc,
    Unitary.mul_star_self_of_mem (propagator H t).2, mul_one]

/-- `e^{itH}† = e^{-itH}`. -/
theorem star_propagator (t : ℝ) : star (propagator H t : Op Q) = (propagator H (-t) : Op Q) := by
  rw [coe_propagator, coe_propagator, star_exp, star_smul, star_trivial, star_smul,
    selfAdjoint.star_val_eq, Complex.star_def, Complex.conj_I, neg_smul, neg_smul, smul_neg]

/-- On an eigenvector of `H` with energy `E`, `e^{itH}` is multiplication by `e^{itE}`. -/
theorem propagator_apply_eigenvector {v : EuclideanSpace ℂ (Config Q)} {E : ℝ}
    (h : toEuclideanCLM (𝕜 := ℂ) (H : Op Q) v = (E : ℂ) • v) (t : ℝ) :
    toEuclideanCLM (𝕜 := ℂ) (propagator H t : Op Q) v
      = Complex.exp (Complex.I * E * t) • v := by
  have hc : Continuous (toEuclideanCLM (𝕜 := ℂ) (n := Config Q)) :=
    LinearMap.continuous_of_finiteDimensional
      (toEuclideanCLM (𝕜 := ℂ) (n := Config Q)).toAlgEquiv.toLinearMap
  let +nondep : NormedAlgebra ℚ (Op Q) := .restrictScalars ℚ ℂ (Op Q)
  rw [coe_propagator, map_exp _ hc]
  refine exp_apply_of_apply_eq_smul ?_
  rw [← Complex.coe_smul, smul_smul, map_smul, _root_.smul_apply, h, smul_smul]
  ring_nf

/-- The group law `e^{i(s+t)H} = e^{isH} e^{itH}`. -/
theorem propagator_add (s t : ℝ) : propagator H (s + t) = propagator H s * propagator H t := by
  have h : Commute ((s • H : selfAdjoint (Op Q)) : Op Q) ((t • H : selfAdjoint (Op Q)) : Op Q) := by
    rw [selfAdjoint.val_smul, selfAdjoint.val_smul]
    exact ((Commute.refl _).smul_left s).smul_right t
  rw [propagator, propagator, propagator, add_smul, h.expUnitary_add]

/-- At time zero nothing has happened. -/
theorem propagator_zero : propagator H 0 = 1 := by
  rw [propagator, zero_smul, selfAdjoint.expUnitary_zero]

/-- `τ_0 A = A`. -/
theorem heisenberg_zero (A : Op Q) : heisenberg H 0 A = A := by
  rw [heisenberg, propagator_zero, map_one]
  rfl

/-- **One-parameter group**: `τ_{s+t} A = τ_s (τ_t A)`. -/
theorem heisenberg_add (s t : ℝ) (A : Op Q) :
    heisenberg H (s + t) A = heisenberg H s (heisenberg H t A) := by
  rw [heisenberg, propagator_add, map_mul]
  rfl

/-- **The evolution preserves the norm.** -/
theorem norm_heisenberg (t : ℝ) (A : Op Q) : ‖heisenberg H t A‖ = ‖A‖ := by
  rw [heisenberg_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul]

/-- Evolving backwards with `H` is evolving forwards with `-H`. -/
theorem heisenberg_neg_neg (t : ℝ) (A : Op Q) : heisenberg (-H) (-t) A = heisenberg H t A := by
  have h : propagator (-H) (-t) = propagator H t := by rw [propagator, propagator, neg_smul_neg]
  rw [heisenberg, h, heisenberg]

/-- The derivative of `e^{itH}`. -/
theorem hasDerivAt_propagator (t : ℝ) :
    HasDerivAt (fun s => (propagator H s : Op Q))
      ((propagator H t : Op Q) * (Complex.I • (H : Op Q))) t := by
  simp only [coe_propagator]
  exact hasDerivAt_exp_smul_const (𝕂 := ℝ) _ t

/-- **Heisenberg equation**: `d/dt τ_t A = i [H, τ_t A]`. -/
theorem hasDerivAt_heisenberg (A : Op Q) (t : ℝ) :
    HasDerivAt (fun s => heisenberg H s A)
      (Complex.I • ((H : Op Q) * heisenberg H t A - heisenberg H t A * H)) t := by
  have h1 := hasDerivAt_propagator H t
  have h2 := h1.star
  refine ((h1.mul_const A).mul h2).congr_deriv ?_
  have hc := commute_propagator_hamiltonian H t
  have hstar : star (Complex.I • (H : Op Q)) = -(Complex.I • (H : Op Q)) := by
    rw [star_smul, selfAdjoint.star_val_eq, Complex.star_def, Complex.conj_I, neg_smul]
  have hcs : Commute (H : Op Q) (star (propagator H t : Op Q)) := by
    have h := hc.symm.star_star
    rwa [selfAdjoint.star_val_eq] at h
  rw [star_mul, hstar, heisenberg_apply, mul_smul_comm, hc.eq, neg_mul, mul_neg, smul_sub,
    sub_eq_add_neg]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  rw [hcs.eq]

/-- The evolution is continuous in time. -/
theorem continuous_heisenberg (A : Op Q) : Continuous fun t => heisenberg H t A :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_heisenberg H A t).continuousAt

/-! ### The Schrödinger picture -/

/-- The Hamiltonian as an observable on the Hilbert space `ℂ^(configurations)`. -/
noncomputable def toObservable (A : selfAdjoint (Op Q)) :
    Observable (EuclideanSpace ℂ (Config Q)) :=
  ⟨toEuclideanCLM (𝕜 := ℂ) (A : Op Q), by
    rw [selfAdjoint.mem_iff, ← map_star, selfAdjoint.star_val_eq]⟩

/-- `e^{-itH} v` solves the Schrödinger equation with `ħ = 1`. -/
theorem isSchrodingerEvolution_propagator (v : EuclideanSpace ℂ (Config Q)) :
    IsSchrodingerEvolution 1 (toObservable H)
      (fun t => toEuclideanCLM (𝕜 := ℂ) (propagator H (-t) : Op Q) v) := by
  set T : Op Q →L[ℝ] EuclideanSpace ℂ (Config Q) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => toEuclideanCLM (𝕜 := ℂ) M v
        map_add' := fun M N => by rw [map_add]; rfl
        map_smul' := fun c M => by
          rw [RingHom.id_apply, ← Complex.coe_smul, map_smul]
          rfl } with hT
  have hd : ∀ t, HasDerivAt (fun s => toEuclideanCLM (𝕜 := ℂ) (propagator H (-s) : Op Q) v)
      (toEuclideanCLM (𝕜 := ℂ)
        (-(Complex.I • ((H : Op Q) * (propagator H (-t) : Op Q)))) v) t := by
    intro t
    have h1 := (hasDerivAt_propagator H (-t)).scomp t (hasDerivAt_neg t)
    have h2 := T.hasFDerivAt.comp_hasDerivAt t h1
    have he : (-1 : ℝ) • ((propagator H (-t) : Op Q) * (Complex.I • (H : Op Q)))
        = -(Complex.I • ((H : Op Q) * (propagator H (-t) : Op Q))) := by
      rw [neg_one_smul, mul_smul_comm, (commute_propagator_hamiltonian H (-t)).eq]
    rw [he] at h2
    exact h2
  refine ⟨one_pos, fun t => (hd t).differentiableAt, fun t => ?_⟩
  rw [(hd t).deriv, map_neg, map_smul, map_mul, Complex.ofReal_one, mul_one, _root_.neg_apply,
    _root_.smul_apply, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  rfl

/-- **Every solution of the Schrödinger equation** is `ψ t = e^{-itH} ψ 0`. -/
theorem eq_propagator_apply {ψ : ℝ → EuclideanSpace ℂ (Config Q)}
    (h : IsSchrodingerEvolution 1 (toObservable H) ψ) (t : ℝ) :
    ψ t = toEuclideanCLM (𝕜 := ℂ) (propagator H (-t) : Op Q) (ψ 0) := by
  set φ := fun s => toEuclideanCLM (𝕜 := ℂ) (propagator H (-s) : Op Q) (ψ 0) with hφ
  have hφS : IsSchrodingerEvolution 1 (toObservable H) φ := isSchrodingerEvolution_propagator H _
  have h0 : ψ 0 = φ 0 := by
    simp only [hφ, neg_zero, propagator_zero, OneMemClass.coe_one, map_one, one_apply_eq_self]
  exact congrFun (h.eq_of_apply_eq hφS h0) t

/-- **Schrödinger and Heisenberg pictures agree**: the expectation value of `A` in the state at
time `t` is the expectation value of `τ_t A` in the initial state. -/
theorem expectation_eq {ψ : ℝ → EuclideanSpace ℂ (Config Q)}
    (h : IsSchrodingerEvolution 1 (toObservable H) ψ) (A : Op Q) (t : ℝ) :
    expectation (toEuclideanCLM (𝕜 := ℂ) A) (ψ t)
      = expectation (toEuclideanCLM (𝕜 := ℂ) (heisenberg H t A)) (ψ 0) := by
  have hadj : ∀ (M : Op Q) (x y : EuclideanSpace ℂ (Config Q)),
      ⟪toEuclideanCLM (𝕜 := ℂ) M x, y⟫_ℂ = ⟪x, toEuclideanCLM (𝕜 := ℂ) (star M) y⟫_ℂ := by
    intro M x y
    rw [map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  unfold expectation
  rw [eq_propagator_apply H h t, hadj, heisenberg_apply, star_propagator, star_propagator, neg_neg,
    map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]

/-- An operator that lowers the energy by `E` oscillates with the frequency `E`. -/
theorem heisenberg_of_commutator_eq_smul (d : Op Q)
    (E : ℝ) (h : (H : Op Q) * d - d * H = (-E : ℂ) • d) (t : ℝ) :
    heisenberg H t d = oscillation E (-t) • d := by
  have hsc : SemiconjBy d ((t : ℂ) • (Complex.I • (H : Op Q)) + (-(Complex.I * E * t)) • 1)
      ((t : ℂ) • (Complex.I • (H : Op Q))) := by
    have h' : (H : Op Q) * d = d * H - (E : ℂ) • d := by
      rw [sub_eq_iff_eq_add.1 h, neg_smul, neg_add_eq_sub]
    change d * _ = _ * d
    simp only [mul_add, mul_smul_comm, smul_mul_assoc, mul_one, h', smul_sub, smul_smul]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  let : NormedAlgebra ℚ (Op Q) := .restrictScalars ℚ ℂ (Op Q)
  have hexp := hsc.exp_right
  have hc : Commute ((t : ℂ) • (Complex.I • (H : Op Q))) ((-(Complex.I * E * t)) • 1) :=
    (Commute.one_right _).smul_right _
  have h1 : NormedSpace.exp ((-(Complex.I * E * t)) • (1 : Op Q))
      = oscillation E (-t) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
      Algebra.algebraMap_eq_smul_one, ← Complex.exp_eq_exp_ℂ, oscillation]
    congr 2
    push_cast
    ring
  have hU : (propagator H t : Op Q)
      = NormedSpace.exp ((t : ℂ) • (Complex.I • (H : Op Q))) := by
    rw [coe_propagator, Complex.coe_smul]
  rw [NormedSpace.exp_add_of_commute hc, h1, ← hU, mul_smul_comm, mul_one] at hexp
  rw [heisenberg_apply, ← hexp.eq, mul_smul_comm, smul_mul_assoc, mul_assoc,
    Unitary.mul_star_self_of_mem (propagator H t).2, mul_one]

end PhysicsMath.QuantumMechanics.ManyBody

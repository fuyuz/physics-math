module

public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.QuantumMechanics.Foundations.BornRule
public import PhysicsMath.QuantumMechanics.Foundations.NormConservation
public import PhysicsMath.QuantumMechanics.Foundations.Uncertainty

/-!
# A spin 1/2

The spin of a spin-1/2 particle in a constant magnetic field along the `z` axis, on the Hilbert
space `ℂ²`. It shows that the postulates can be satisfied with a nontrivial Hamiltonian
`H = (ħω/2) σz`, where `ω` is the Larmor frequency.

## Main results
- `isSchrodingerEvolution_precession`: an explicit solution of the Schrödinger equation
- `expectation_pauliX_precession`: `⟨σx⟩ = cos (ω t)`, the spin precesses
- `isBornDistribution_precession`: measuring the spin along `z` gives each outcome with
  probability `1/2`
- `robertson_pauliX_pauliY`: in the state spin up, `σx` and `σy` satisfy the Robertson relation with
  right-hand side `1`, and with equality

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §1.4, §2.1
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Foundations.SpinHalf

/-- The Hilbert space `ℂ²` of a spin 1/2. -/
abbrev Spinor := EuclideanSpace ℂ (Fin 2)

/-- The operator on `ℂ²` given by a `2 × 2` matrix. -/
noncomputable abbrev op (A : Matrix (Fin 2) (Fin 2) ℂ) : Spinor →L[ℂ] Spinor :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A

/-- The action of `op A` on the spinor with components `a` and `b`. -/
theorem op_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ) :
    op A !₂[a, b] = !₂[A 0 0 * a + A 0 1 * b, A 1 0 * a + A 1 1 * b] := by
  ext i
  fin_cases i <;> simp [op, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The inner product of two spinors in components. -/
theorem inner_spinor (a b c d : ℂ) :
    ⟪(!₂[a, b] : Spinor), !₂[c, d]⟫_ℂ = c * starRingEnd ℂ a + d * starRingEnd ℂ b := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- The operator of a Hermitian matrix is self-adjoint. -/
theorem isSelfAdjoint_op {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    IsSelfAdjoint (op A) :=
  (show IsSelfAdjoint A from hA).map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))

/-- The Pauli matrix `σx` as an observable. -/
noncomputable def pauliX : Observable Spinor :=
  ⟨op !![0, 1; 1, 0], isSelfAdjoint_op <| Matrix.IsHermitian.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp⟩

/-- The Pauli matrix `σy` as an observable. -/
noncomputable def pauliY : Observable Spinor :=
  ⟨op !![0, -Complex.I; Complex.I, 0], isSelfAdjoint_op <| Matrix.IsHermitian.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp⟩

/-- The Pauli matrix `σz` as an observable. -/
noncomputable def pauliZ : Observable Spinor :=
  ⟨op !![1, 0; 0, -1], isSelfAdjoint_op <| Matrix.IsHermitian.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp⟩

/-- `σx` exchanges the two components. -/
theorem pauliX_apply (a b : ℂ) : (pauliX : Spinor →L[ℂ] Spinor) !₂[a, b] = !₂[b, a] := by
  change op !![0, 1; 1, 0] !₂[a, b] = _
  rw [op_apply]
  simp

/-- The action of `σy`. -/
theorem pauliY_apply (a b : ℂ) :
    (pauliY : Spinor →L[ℂ] Spinor) !₂[a, b] = !₂[-Complex.I * b, Complex.I * a] := by
  change op !![0, -Complex.I; Complex.I, 0] !₂[a, b] = _
  rw [op_apply]
  simp

/-- The action of `σz`. -/
theorem pauliZ_apply (a b : ℂ) : (pauliZ : Spinor →L[ℂ] Spinor) !₂[a, b] = !₂[a, -b] := by
  change op !![1, 0; 0, -1] !₂[a, b] = _
  rw [op_apply]
  simp

/-- The Hamiltonian `(ħω/2) σz` of a spin in a magnetic field along `z`. -/
noncomputable def hamiltonian (ħ ω : ℝ) : Observable Spinor := (ħ * ω / 2) • pauliZ

/-- The solution of the Schrödinger equation that starts as the spin state along `+x`. -/
noncomputable def precession (ω t : ℝ) : Spinor :=
  !₂[(√2 : ℂ)⁻¹ * Complex.exp (-(Complex.I * ω / 2) * t),
    (√2 : ℂ)⁻¹ * Complex.exp (Complex.I * ω / 2 * t)]

/-- `precession` satisfies the Schrödinger equation with the Hamiltonian `(ħω/2) σz`. -/
theorem isSchrodingerEvolution_precession {ħ : ℝ} (hħ : 0 < ħ) (ω : ℝ) :
    IsSchrodingerEvolution ħ (hamiltonian ħ ω) (precession ω) := by
  have hexp : ∀ (k : ℂ) (t : ℝ), HasDerivAt (fun s : ℝ => (√2 : ℂ)⁻¹ * Complex.exp (k * s))
      ((√2 : ℂ)⁻¹ * (Complex.exp (k * t) * k)) t := fun k t => by
    have h : HasDerivAt (fun s : ℝ => k * s) k t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul k
    exact h.cexp.const_mul _
  have hsplit : ∀ a b : ℂ, (!₂[a, b] : Spinor) = a • !₂[1, 0] + b • !₂[0, 1] := fun a b => by
    ext i
    fin_cases i <;> simp
  have hd : ∀ t : ℝ, HasDerivAt (precession ω)
      !₂[(√2 : ℂ)⁻¹ * (Complex.exp (-(Complex.I * ω / 2) * t) * -(Complex.I * ω / 2)),
        (√2 : ℂ)⁻¹ * (Complex.exp (Complex.I * ω / 2 * t) * (Complex.I * ω / 2))] t := fun t => by
    have h := ((hexp (-(Complex.I * ω / 2)) t).smul_const (!₂[1, 0] : Spinor)).add
      ((hexp (Complex.I * ω / 2) t).smul_const (!₂[0, 1] : Spinor))
    rw [← hsplit] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hsplit _ _)
  refine ⟨hħ, fun t => (hd t).differentiableAt, fun t => ?_⟩
  have hH : (hamiltonian ħ ω : Spinor →L[ℂ] Spinor)
      = ((ħ * ω / 2 : ℝ) : ℂ) • (pauliZ : Spinor →L[ℂ] Spinor) := by
    rw [Complex.coe_smul]
    rfl
  rw [(hd t).deriv, hH, smul_apply, precession, pauliZ_apply]
  ext i
  fin_cases i <;> simp <;> ring_nf <;> rw [Complex.I_sq] <;> ring

/-- `precession` is normalized at all times. -/
theorem norm_precession (ω t : ℝ) : ‖precession ω t‖ = 1 := by
  have h1 : ‖Complex.exp (-(Complex.I * ω / 2) * t)‖ = 1 := by
    simp [Complex.norm_exp]
  have h2 : ‖Complex.exp (Complex.I * ω / 2 * t)‖ = 1 := by
    simp [Complex.norm_exp]
  have hsq : ‖precession ω t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [precession, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, h1, h2,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, mul_one, inv_pow, sq_abs]
    norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq

/-- The spin precesses: `⟨σx⟩ = cos (ω t)`. -/
theorem expectation_pauliX_precession (ω t : ℝ) :
    expectation (pauliX : Spinor →L[ℂ] Spinor) (precession ω t) = Real.cos (ω * t) := by
  have hc : ∀ k : ℂ, starRingEnd ℂ ((√2 : ℂ)⁻¹ * Complex.exp k)
      = (√2 : ℂ)⁻¹ * Complex.exp (starRingEnd ℂ k) := fun k => by
    rw [map_mul, map_inv₀, Complex.conj_ofReal, Complex.exp_conj]
  have h2 : (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt two_pos.le, Complex.ofReal_ofNat]
  have h : ⟪precession ω t, (pauliX : Spinor →L[ℂ] Spinor) (precession ω t)⟫_ℂ
      = Complex.cos (ω * t) := by
    rw [precession, pauliX_apply, inner_spinor, hc, hc, mul_mul_mul_comm, h2,
      mul_mul_mul_comm (√2 : ℂ)⁻¹, h2, ← Complex.exp_add, ← Complex.exp_add]
    simp only [map_neg, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat,
      Complex.cos]
    ring_nf
  rw [expectation, h, ← Complex.ofReal_mul, Complex.cos_ofReal_re]

/-- The measurement of the spin along `z`, with the outcomes up (`0`) and down (`1`). -/
noncomputable def measureZ : ProjectiveMeasurement Spinor (Fin 2) where
  proj i := op (Matrix.diagonal (Pi.single i 1))
  isStarProjection i := by
    refine (show IsStarProjection (Matrix.diagonal (Pi.single i (1 : ℂ))) from ⟨?_, ?_⟩).map
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
    · rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal]
      congr 1
      funext j
      by_cases h : j = i <;> simp [h]
    · refine Matrix.IsHermitian.ext fun j k => ?_
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  sum_proj := by
    rw [← map_sum, Fin.sum_univ_two, ← map_one (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))]
    congr 1
    ext j k
    fin_cases j <;> fin_cases k <;> simp

/-- In the states of `precession`, both outcomes of `measureZ` have probability `1/2`. -/
theorem isBornDistribution_precession (ω t : ℝ) :
    IsBornDistribution measureZ ⟨precession ω t, norm_precession ω t⟩ (fun _ => 1 / 2) := by
  refine ⟨fun i => ?_⟩
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  fin_cases i <;>
    simp [measureZ, precession, Matrix.mulVec_diagonal, Complex.norm_exp]

/-- The state spin up along `z`. -/
noncomputable def spinUp : State Spinor :=
  ⟨!₂[1, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩

/-- In the state spin up, `⟨[σx, σy]⟩ = 2i`. -/
theorem inner_commutator_spinUp :
    ⟪spinUp.vec, ⁅(pauliX : Spinor →L[ℂ] Spinor), (pauliY : Spinor →L[ℂ] Spinor)⁆ spinUp.vec⟫_ℂ
      = 2 * Complex.I := by
  rw [Ring.lie_def, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, inner_sub_right]
  simp only [spinUp, pauliX_apply, pauliY_apply, inner_spinor]
  simp
  ring

/-- In the state spin up, `σx` and `σy` both have variance `1`. -/
theorem variance_pauli_spinUp :
    variance (pauliX : Spinor →L[ℂ] Spinor) spinUp.vec = 1
      ∧ variance (pauliY : Spinor →L[ℂ] Spinor) spinUp.vec = 1 := by
  have hx : expectation (pauliX : Spinor →L[ℂ] Spinor) spinUp.vec = 0 := by
    simp [expectation, spinUp, pauliX_apply, inner_spinor]
  have hy : expectation (pauliY : Spinor →L[ℂ] Spinor) spinUp.vec = 0 := by
    simp [expectation, spinUp, pauliY_apply, inner_spinor]
  constructor
  · rw [variance, hx]
    simp [spinUp, pauliX_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  · rw [variance, hy]
    simp [spinUp, pauliY_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- The Robertson relation for `σx` and `σy` in the state spin up is the equality `1 = 1`: the bound
is not trivial and it is attained. -/
theorem robertson_pauliX_pauliY :
    (‖⟪spinUp.vec,
          ⁅(pauliX : Spinor →L[ℂ] Spinor), (pauliY : Spinor →L[ℂ] Spinor)⁆ spinUp.vec⟫_ℂ‖ / 2) ^ 2
        = 1
      ∧ variance (pauliX : Spinor →L[ℂ] Spinor) spinUp.vec
          * variance (pauliY : Spinor →L[ℂ] Spinor) spinUp.vec = 1 := by
  constructor
  · rw [inner_commutator_spinUp]
    simp
  · rw [variance_pauli_spinUp.1, variance_pauli_spinUp.2, mul_one]

end PhysicsMath.QuantumMechanics.Foundations.SpinHalf

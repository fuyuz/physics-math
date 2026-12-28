module

public import PhysicsMath.Mathematics.ConstantCoefficient
public import PhysicsMath.Mathematics.SineBasis
public import PhysicsMath.QuantumMechanics.OneDimension.Stationary
public import PhysicsMath.QuantumMechanics.Unbounded.DiagonalEvolution

/-!
# A particle in a box

A particle of mass `m` in the interval `(0, L)` with infinitely high walls: the wave function
vanishes at both ends. The sines are a Hilbert basis of `L²(0, L)`, and the Hamiltonian is the
diagonal operator with the energies `E_n = (n+1)²π²ħ²/(2mL²)`.

## Physical assumptions
- The Schrödinger equation of a free particle in `(0, L)`, with the condition `ψ(0) = ψ(L) = 0`
  that describes the walls (Dirichlet). Which self-adjoint operator describes a wall is part of
  the model.

## Main definitions
- `boxEnergy m ħ L n`, `boxHamiltonian`

## Main results
- `exists_boxMode_iff`: the energies with a nonzero solution that vanishes at both walls are
  exactly the `E_n`
- `isEigenvalue_boxHamiltonian_iff`, `boxEnergy_zero_le_expectation`: the lowest energy is
  positive
- `boxPropagator_revival`: **every state returns exactly** after the time `4mL²/(πħ)`
- `hasDerivAt_boxEnergy`: the force on a wall is `-dE_n/dL = 2E_n/L`

## Not covered
That this operator agrees with `-(ħ²/2m) d²/dx²` on a core of smooth functions.

## References
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §22
-/

@[expose] public section

open MeasureTheory Set Real

namespace PhysicsMath.QuantumMechanics.OneDimension

open Mathematics Unbounded

/-- The energy `E_n = (n+1)²π²ħ²/(2mL²)` of the `n`-th state of a particle in a box. -/
noncomputable def boxEnergy (m ħ L : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ 2 * π ^ 2 * ħ ^ 2 / (2 * m * L ^ 2)

/-- The **Hamiltonian of a particle in a box**, diagonal in the basis of the sines. -/
noncomputable def boxHamiltonian (m ħ L : ℝ) (hL : 0 < L) :
    UnboundedObservable (Lp ℂ 2 (volume.restrict (Ioc (0 : ℝ) L))) :=
  diagonal (sineBasis L hL) (boxEnergy m ħ L)

variable {m ħ L E : ℝ}

/-- The waves `sin kx / k` with zero value and unit slope at `0` are stationary states. -/
private theorem isStationaryState_sin (hm : 0 < m) (hħ : 0 < ħ) (hE : 0 < E) (c : ℂ) :
    IsStationaryState m ħ (fun _ => 0) E
      (fun x => c * ((Real.sin (√(2 * m * E) / ħ * x) / (√(2 * m * E) / ħ) : ℝ) : ℂ))
      fun x => c * (Real.cos (√(2 * m * E) / ħ * x) : ℂ) := by
  have hk : √(2 * m * E) / ħ ≠ 0 := (div_pos (sqrt_pos.2 (by positivity)) hħ).ne'
  have h := isSecondOrderSolution_cos 0 0 c hk
  simp only [zero_mul, zero_add, sub_zero] at h
  have e : (fun _ : ℝ => -(√(2 * m * E) / ħ) ^ 2)
      = waveCoefficient m ħ (fun _ => 0) E := by
    funext x
    rw [waveCoefficient, div_pow, sq_sqrt (by positivity)]
    ring
  rw [e] at h
  exact h

/-- **The energies of a particle between two walls**: there is a solution of the Schrödinger
equation with `ψ(0) = ψ(L) = 0` and `ψ'(0) ≠ 0` exactly for `E = E_n`. -/
theorem exists_boxMode_iff (hm : 0 < m) (hħ : 0 < ħ) (hL : 0 < L) :
    (∃ ψ φ, IsStationaryState m ħ (fun _ => 0) E ψ φ ∧ ψ 0 = 0 ∧ ψ L = 0 ∧ φ 0 ≠ 0)
      ↔ ∃ n, E = boxEnergy m ħ L n := by
  have reg : IsRegularCoefficient (fun _ : ℝ => (0 : ℝ)) :=
    isRegularCoefficient_of_continuous continuous_const
  have momentum : ∀ n : ℕ,
      √(2 * m * boxEnergy m ħ L n) / ħ * L = ((n + 1 : ℕ) : ℝ) * π := by
    intro n
    have : 2 * m * boxEnergy m ħ L n = (((n : ℝ) + 1) * π * ħ / L) ^ 2 := by
      rw [boxEnergy]
      field_simp
    rw [this, sqrt_sq (by positivity)]
    push_cast
    field_simp
  have pos : ∀ n, 0 < boxEnergy m ħ L n := fun n => by
    unfold boxEnergy
    positivity
  constructor
  · rintro ⟨ψ, φ, h, h0, hL0, hd⟩
    have hE : 0 < E := by
      by_contra hE
      rw [not_lt] at hE
      -- for `E ≤ 0` the solution is a hyperbolic sine or linear, with one zero only
      have zero : ∀ {χ ξ : ℝ → ℂ}, IsStationaryState m ħ (fun _ => 0) E χ ξ → χ 0 = 0 →
          ξ 0 = φ 0 → χ L ≠ 0 → False := fun {χ ξ} h' a b ne => by
        obtain ⟨eψ, -⟩ := IsStationaryState.ext h h' reg (x₀ := 0) (h0.trans a.symm) b.symm
        exact ne (by rw [← eψ, hL0])
      rcases hE.lt_or_eq with hE | rfl
      · set κ := √(2 * m * -E) / ħ with hκd
        have hκ : 0 < κ := div_pos (sqrt_pos.2 (by nlinarith)) hħ
        have h' := isSecondOrderSolution_cosh 0 0 (φ 0) hκ.ne'
        simp only [zero_mul, zero_add, sub_zero] at h'
        have e : (fun _ : ℝ => κ ^ 2) = waveCoefficient m ħ (fun _ => 0) E := by
          funext x
          rw [waveCoefficient, hκd, div_pow, sq_sqrt (by nlinarith)]
          ring
        rw [e] at h'
        refine zero h' (by simp) (by simp) (mul_ne_zero hd (Complex.ofReal_ne_zero.2 ?_))
        exact (div_pos (sinh_pos_iff.2 (mul_pos hκ hL)) hκ).ne'
      · have h' := isSecondOrderSolution_affine 0 0 (φ 0)
        simp only [zero_add, sub_zero] at h'
        have e : (fun _ : ℝ => (0 : ℝ)) = waveCoefficient m ħ (fun _ => 0) 0 := by
          funext x
          simp [waveCoefficient]
        rw [e] at h'
        exact zero h' (by simp) rfl (mul_ne_zero hd (Complex.ofReal_ne_zero.2 hL.ne'))
    set k := √(2 * m * E) / ħ with hk
    have hk0 : 0 < k := div_pos (sqrt_pos.2 (by positivity)) hħ
    obtain ⟨eψ, -⟩ := IsStationaryState.ext h (isStationaryState_sin hm hħ hE (φ 0)) reg
      (x₀ := 0) (by simp [h0]) (by simp)
    have hsin : Real.sin (k * L) = 0 := by
      have := congrFun eψ L
      rw [hL0, ← hk, eq_comm, mul_eq_zero, or_iff_right hd, Complex.ofReal_eq_zero,
        div_eq_zero_iff, or_iff_left hk0.ne'] at this
      exact this
    obtain ⟨z, hz⟩ := sin_eq_zero_iff.1 hsin
    have hz0 : 0 < z := by
      have : (0 : ℝ) < z * π := hz ▸ mul_pos hk0 hL
      exact_mod_cast pos_of_mul_pos_left this pi_pos.le
    obtain ⟨n, hn⟩ : ∃ n : ℕ, z = n + 1 := ⟨(z - 1).toNat, by omega⟩
    have hkL : k * L = √(2 * m * boxEnergy m ħ L n) / ħ * L := by
      rw [momentum n, ← hz, hn]
      push_cast
      ring
    have h2 := mul_right_cancel₀ hL.ne' hkL
    rw [hk, div_left_inj₀ hħ.ne', sqrt_inj (by positivity)
      (mul_nonneg (by positivity) (pos n).le)] at h2
    exact ⟨n, mul_left_cancel₀ (by positivity) h2⟩
  · rintro ⟨n, rfl⟩
    refine ⟨_, _, isStationaryState_sin hm hħ (pos n) 1, by simp, ?_, by simp⟩
    rw [momentum n, Real.sin_nat_mul_pi]
    simp

/-- The eigenvalues of the Hamiltonian are exactly the `E_n`. -/
theorem isEigenvalue_boxHamiltonian_iff (hL : 0 < L) (μ : ℂ) :
    IsEigenvalue (boxHamiltonian m ħ L hL).1 μ ↔ ∃ n, μ = boxEnergy m ħ L n :=
  isEigenvalue_diagonal_iff _ _ _

/-- **The lowest energy is not zero**: the energy of every state is at least
`E₀ = π²ħ²/(2mL²)` per unit norm. -/
theorem boxEnergy_zero_le_expectation (hm : 0 < m) (hL : 0 < L)
    (ψ : (boxHamiltonian m ħ L hL).1.domain) :
    boxEnergy m ħ L 0 * ‖(ψ : Lp ℂ 2 (volume.restrict (Ioc (0 : ℝ) L)))‖ ^ 2
      ≤ expectation (boxHamiltonian m ħ L hL).1 ψ := by
  refine le_expectation_diagonal _ _ (fun n => ?_) ψ
  unfold boxEnergy
  gcongr
  exact Nat.zero_le n

/-- **Revival**: after the time `4mL²/(πħ)` every state is exactly what it was at the start. -/
theorem boxPropagator_revival (hm : 0 < m) (hħ : 0 < ħ) (hL : 0 < L)
    (ψ : Lp ℂ 2 (volume.restrict (Ioc (0 : ℝ) L))) :
    propagator (sineBasis L hL) (boxEnergy m ħ L) ħ (4 * m * L ^ 2 / (π * ħ)) ψ = ψ := by
  apply (sineBasis L hL).repr.injective
  ext n
  have one : phase (boxEnergy m ħ L) ħ (4 * m * L ^ 2 / (π * ħ)) n = 1 := by
    have e : -(boxEnergy m ħ L n / ħ) * (4 * m * L ^ 2 / (π * ħ))
        = -(((n + 1) ^ 2 : ℕ) : ℝ) * (2 * π) := by
      rw [boxEnergy]
      push_cast
      field_simp
      ring
    rw [phase, e, Complex.exp_eq_one_iff]
    exact ⟨-(((n + 1) ^ 2 : ℕ) : ℤ), by push_cast; ring⟩
  rw [repr_propagator, one, one_mul]

/-- **The force on a wall**: `-dE_n/dL = 2E_n/L`. -/
theorem hasDerivAt_boxEnergy (m ħ : ℝ) (n : ℕ) (hL : L ≠ 0) :
    HasDerivAt (fun L => boxEnergy m ħ L n) (-(2 * boxEnergy m ħ L n / L)) L := by
  have e : (fun L => boxEnergy m ħ L n)
      = fun L => ((n : ℝ) + 1) ^ 2 * π ^ 2 * ħ ^ 2 / (2 * m) * (L ^ 2)⁻¹ := by
    funext x
    rw [boxEnergy, ← div_div, div_eq_mul_inv _ (x ^ 2)]
  rw [e, boxEnergy]
  refine (((hasDerivAt_pow 2 L).fun_inv (pow_ne_zero 2 hL)).const_mul _).congr_deriv ?_
  by_cases hm : m = 0
  · simp [hm]
  · push_cast
    field_simp

end PhysicsMath.QuantumMechanics.OneDimension

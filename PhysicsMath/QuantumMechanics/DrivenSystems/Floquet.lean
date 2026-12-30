module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import PhysicsMath.Mathematics.OperatorExponential
public import PhysicsMath.Mathematics.UnitaryLogarithm
public import PhysicsMath.QuantumMechanics.Entropy.Gibbs
public import PhysicsMath.StatisticalMechanics.LinearResponse.Evolution

/-!
# Floquet's theorem

For a Hamiltonian with `H (t + T) = H t` the propagator satisfies `U (t + T) = U t U T`: the
evolution over `n` periods is the `n`-th power of the evolution over one period. In a
finite-dimensional space the latter is `U T = exp (-i H_F T / ħ)` with a self-adjoint **Floquet
Hamiltonian** `H_F`, and `U t = P t exp (-i H_F t / ħ)` with a unitary **micromotion** `P` of
period `T`. Whatever commutes with `U T`, in particular `H_F`, has the same expectation value at all
the times `n T`. Every solution is a superposition of the **Floquet states**
`exp (-i ε t / ħ) u t` with periodic `u`.

`H_F` is not unique. Its eigenvalues, the **quasi-energies** `ε`, are determined modulo `2πħ/T`;
the choice made here uses the argument in `(-π, π]`, so that they lie in the window
`[-πħ/T, πħ/T)`.

## Physical assumptions
The von Neumann equation with a time-dependent Hamiltonian,
`LinearResponse.IsVonNeumannEvolution`; its propagator solves `iħ U' = H t U`, `U 0 = 1`.

## Inputs
A periodic Hamiltonian.

## Main definitions
- `floquetHamiltonian ħ Ham T`: `H_F`
- `micromotion ħ Ham T t`: `P t`

## Main results
- `propagator_add_period`, `propagator_nat_mul_period`: `U (nT) = (U T)ⁿ`, in any dimension
- `exp_floquetHamiltonian`: `U T = exp (-i H_F T / ħ)`
- `propagator_eq_micromotion_mul`, `micromotion_periodic`, `micromotion_mem_unitary`:
  **Floquet's theorem**
- `exp_quasiEnergy_eq_iff`: quasi-energies are determined modulo `2πħ/T`
- `quasiEnergy_mem_Ico`, `quasiEnergy_eq_of_exp_eq`: the window of the quasi-energies chosen here
- `inner_stroboscopic_eq`: conservation once per period
- `exists_floquet_basis`: the Floquet states span all solutions

## Not covered
The logarithm of `U T` in infinite dimension, unbounded Hamiltonians, the dependence of `H_F` on
the choice of the initial time.

## References
- G. Floquet, *Sur les équations différentielles linéaires à coefficients périodiques*,
  Ann. Sci. Éc. Norm. Supér. **12**, 47 (1883)
- J. H. Shirley, *Solution of the Schrödinger Equation with a Hamiltonian Periodic in Time*,
  Phys. Rev. **138**, B979 (1965)
-/

@[expose] public section

open NormedSpace
open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.DrivenSystems

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.QuantumMechanics.Entropy PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ħ T : ℝ} {Ham : ℝ → Observable H}

section Period

variable (hc : Continuous fun t => (Ham t : H →L[ℂ] H)) (hp : Function.Periodic Ham T)
include hc hp

/-- **The propagator of a periodic Hamiltonian**: `U (t + T) = U t U T`. -/
theorem propagator_add_period (t : ℝ) :
    propagator ħ Ham (t + T) = propagator ħ Ham t * propagator ħ Ham T := by
  have hY := eq_propagator (ħ := ħ) (Ham := Ham) hc
    (Y := fun s => propagator ħ Ham (s + T) * star (propagator ħ Ham T))
    (by simp [propagator_mul_star_self hc]) fun s => by
      have h := ((hasDerivAt_propagator (ħ := ħ) hc (s + T)).comp_add_const s T).mul_const
        (star (propagator ħ Ham T))
      refine h.congr_deriv ?_
      rw [generator, generator, hp s, mul_assoc]
  rw [← congrFun hY t, mul_assoc, star_propagator_mul_self hc, mul_one]

/-- **Stroboscopic evolution**: after `n` periods `U (nT) = (U T)ⁿ`. -/
theorem propagator_nat_mul_period (n : ℕ) :
    propagator ħ Ham (n * T) = propagator ħ Ham T ^ n := by
  induction n with
  | zero => simp [propagator_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_one_mul, propagator_add_period hc hp, ih, pow_succ]

/-- **Conservation once per period**: an operator that commutes with `U T` has the same
expectation value, and the same matrix elements, at all the times `n T`. -/
theorem inner_stroboscopic_eq {B : H →L[ℂ] H} (hB : Commute B (propagator ħ Ham T)) (n : ℕ)
    (φ ψ : H) :
    ⟪propagator ħ Ham (n * T) φ, B (propagator ħ Ham (n * T) ψ)⟫_ℂ = ⟪φ, B ψ⟫_ℂ := by
  have hu : propagator ħ Ham (n * T) ∈ unitary (H →L[ℂ] H) := propagator_mem_unitary hc _
  have hc' : Commute B (propagator ħ Ham (n * T)) := by
    rw [propagator_nat_mul_period hc hp]
    exact hB.pow_right n
  rw [← mul_apply_eq_comp, hc'.eq, mul_apply_eq_comp]
  exact Unitary.inner_map_map ⟨_, hu⟩ φ (B ψ)

end Period

/-- `exp (-i A t / ħ)` is unitary for a self-adjoint `A`. -/
theorem exp_smul_mem_unitary (A : Observable H) (ħ t : ℝ) :
    exp ((-(Complex.I * t / ħ)) • (A : H →L[ℂ] H)) ∈ unitary (H →L[ℂ] H) := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ (H →L[ℂ] H)
  refine exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_smul, selfAdjoint.star_val_eq, ← neg_smul]
  congr 1
  rw [Complex.star_def, map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_ofReal, neg_mul, neg_div]

/-! ### The Floquet Hamiltonian -/

section FiniteDimension

variable [FiniteDimensional ℂ H]

omit [CompleteSpace H] in
/-- In finite dimension the spectrum of an operator is that of the linear map. -/
private theorem spectrum_toLinearMap (u : H →L[ℂ] H) :
    spectrum ℂ (u : H →ₗ[ℂ] H) = spectrum ℂ u :=
  (AlgEquiv.spectrum_eq (Module.End.toContinuousLinearMap (𝕜 := ℂ) H) (u : H →ₗ[ℂ] H)).symm

omit [CompleteSpace H] in
/-- The spectrum of an operator of a finite-dimensional space is finite. -/
private theorem finite_spectrum (u : H →L[ℂ] H) : (spectrum ℂ u).Finite :=
  spectrum_toLinearMap u ▸ Module.End.finite_spectrum _

/-- The **Floquet Hamiltonian** `H_F = -(ħ/T) arg (U T)`. It is one of many operators with
`exp (-i H_F T / ħ) = U T`, the one built from the argument in `(-π, π]`. -/
noncomputable def floquetHamiltonian (ħ : ℝ) (Ham : ℝ → Observable H) (T : ℝ) : Observable H :=
  ⟨(-(ħ / T)) • unitaryArg (propagator ħ Ham T),
    (IsSelfAdjoint.all _).smul (isSelfAdjoint_unitaryArg _)⟩

/-- The **micromotion** `P t = U t exp (i H_F t / ħ)`. -/
noncomputable def micromotion (ħ : ℝ) (Ham : ℝ → Observable H) (T t : ℝ) : H →L[ℂ] H :=
  propagator ħ Ham t * exp ((Complex.I * t / ħ) • (floquetHamiltonian ħ Ham T : H →L[ℂ] H))

variable (hc : Continuous fun t => (Ham t : H →L[ℂ] H))
include hc

/-- **`U T = exp (-i H_F T / ħ)`.** -/
theorem exp_floquetHamiltonian (hħ : ħ ≠ 0) (hT : T ≠ 0) :
    exp ((-(Complex.I * T / ħ)) • (floquetHamiltonian ħ Ham T : H →L[ℂ] H))
      = propagator ħ Ham T := by
  have e : (-(Complex.I * T / ħ)) • (floquetHamiltonian ħ Ham T : H →L[ℂ] H)
      = Complex.I • unitaryArg (propagator ħ Ham T) := by
    have h1 : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
    have h2 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT
    change _ • ((-(ħ / T)) • unitaryArg (propagator ħ Ham T)) = _
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    field_simp
  rw [e, exp_I_smul_unitaryArg (propagator_mem_unitary hc T) (finite_spectrum _)]

omit [FiniteDimensional ℂ H] hc in
/-- `H_F` commutes with every operator that commutes with `U T`, if `U T` is unitary. -/
theorem commute_floquetHamiltonian_of_commute (hc : Continuous fun t => (Ham t : H →L[ℂ] H))
    {B : H →L[ℂ] H} (hB : Commute B (propagator ħ Ham T)) :
    Commute B (floquetHamiltonian ħ Ham T : H →L[ℂ] H) :=
  (commute_unitaryArg (propagator_mem_unitary hc T) hB).smul_right _

omit [FiniteDimensional ℂ H] in
/-- **`H_F` is conserved once per period.** The energy `H t` itself is in general not, see
`Rabi.lean`. -/
theorem inner_floquetHamiltonian_stroboscopic (hp : Function.Periodic Ham T) (n : ℕ) (ψ : H) :
    ⟪propagator ħ Ham (n * T) ψ,
        (floquetHamiltonian ħ Ham T : H →L[ℂ] H) (propagator ħ Ham (n * T) ψ)⟫_ℂ
      = ⟪ψ, (floquetHamiltonian ħ Ham T : H →L[ℂ] H) ψ⟫_ℂ :=
  inner_stroboscopic_eq hc hp
    (commute_floquetHamiltonian_of_commute hc (Commute.refl _)).symm n ψ ψ

omit [FiniteDimensional ℂ H] hc in
/-- **Floquet's theorem**: `U t = P t exp (-i H_F t / ħ)`. -/
theorem propagator_eq_micromotion_mul (t : ℝ) :
    propagator ħ Ham t = micromotion ħ Ham T t
      * exp ((-(Complex.I * t / ħ)) • (floquetHamiltonian ħ Ham T : H →L[ℂ] H)) := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ (H →L[ℂ] H)
  rw [micromotion, mul_assoc, neg_smul, ← exp_add_of_commute (Commute.refl _).neg_right,
    add_neg_cancel, exp_zero, mul_one]

omit [FiniteDimensional ℂ H] hc in
/-- `P 0 = 1`. -/
theorem micromotion_zero : micromotion ħ Ham T 0 = 1 := by
  simp [micromotion, propagator_zero]

omit [FiniteDimensional ℂ H] in
/-- The micromotion is unitary. -/
theorem micromotion_mem_unitary (t : ℝ) : micromotion ħ Ham T t ∈ unitary (H →L[ℂ] H) := by
  refine mul_mem (propagator_mem_unitary hc t) ?_
  have e : Complex.I * t / ħ = -(Complex.I * (-t : ℝ) / ħ) := by
    push_cast
    ring
  rw [e]
  exact exp_smul_mem_unitary _ _ _

/-- **The micromotion has the period of the drive.** -/
theorem micromotion_periodic (hħ : ħ ≠ 0) (hp : Function.Periodic Ham T) :
    Function.Periodic (micromotion ħ Ham T) T := by
  intro t
  rcases eq_or_ne T 0 with rfl | hT
  · rw [add_zero]
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ (H →L[ℂ] H)
  set K : H →L[ℂ] H := (floquetHamiltonian ħ Ham T : H →L[ℂ] H) with hK
  have hsplit : (Complex.I * (t + T : ℝ) / ħ) • K
      = (Complex.I * T / ħ) • K + (Complex.I * t / ħ) • K := by
    rw [← add_smul]
    congr 1
    push_cast
    ring
  have h1 : propagator ħ Ham T * exp ((Complex.I * T / ħ) • K) = 1 := by
    rw [← exp_floquetHamiltonian hc hħ hT, ← hK, neg_smul,
      ← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel, exp_zero]
  rw [micromotion, micromotion, ← hK, hsplit,
    exp_add_of_commute (((Commute.refl K).smul_left _).smul_right _),
    propagator_add_period hc hp, mul_assoc, ← mul_assoc (propagator ħ Ham T), h1, one_mul]

/-! ### Quasi-energies and Floquet states -/

omit hc in
/-- **Quasi-energies are determined modulo `2πħ/T`**: `ε` and `ε'` give the same eigenvalue
`e^{-iεT/ħ}` of `U T` exactly if they differ by a multiple of `2πħ/T`. -/
theorem exp_quasiEnergy_eq_iff (hħ : ħ ≠ 0) (hT : T ≠ 0) (ε ε' : ℝ) :
    Complex.exp (-(Complex.I * ε * T / ħ)) = Complex.exp (-(Complex.I * ε' * T / ħ))
      ↔ ∃ k : ℤ, ε' = ε + k * (2 * Real.pi * ħ / T) := by
  have h1 : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  have h2 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ?_
  have e : -(Complex.I * ε * T / ħ)
        - (-(Complex.I * ε' * T / ħ) + k * (2 * Real.pi * Complex.I))
      = Complex.I * T / ħ * ((ε' - (ε + k * (2 * Real.pi * ħ / T)) : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [← sub_eq_zero, e, mul_eq_zero, Complex.ofReal_eq_zero, sub_eq_zero, or_iff_right]
  exact div_ne_zero (mul_ne_zero Complex.I_ne_zero h2) h1

/-- An eigenvector of `H_F` with the quasi-energy `ε` is an eigenvector of `U T` with the
eigenvalue `e^{-iεT/ħ}`. -/
theorem propagator_period_apply (hħ : ħ ≠ 0) (hT : T ≠ 0) {v : H} {ε : ℝ}
    (hv : (floquetHamiltonian ħ Ham T : H →L[ℂ] H) v = (ε : ℂ) • v) :
    propagator ħ Ham T v = Complex.exp (-(Complex.I * ε * T / ħ)) • v := by
  rw [← exp_floquetHamiltonian hc hħ hT]
  refine exp_apply_of_apply_eq_smul ?_
  rw [_root_.smul_apply, hv, smul_smul]
  ring_nf

omit [FiniteDimensional ℂ H] hc in
/-- **A Floquet state**: from an eigenvector of `H_F` the solution is `e^{-iεt/ħ} P t v`, with
the periodic factor `P t v`. -/
theorem propagator_apply_eigenvector {v : H} {ε : ℝ}
    (hv : (floquetHamiltonian ħ Ham T : H →L[ℂ] H) v = (ε : ℂ) • v) (t : ℝ) :
    propagator ħ Ham t v = Complex.exp (-(Complex.I * ε * t / ħ)) • micromotion ħ Ham T t v := by
  have h : exp ((-(Complex.I * t / ħ)) • (floquetHamiltonian ħ Ham T : H →L[ℂ] H)) v
      = Complex.exp (-(Complex.I * ε * t / ħ)) • v := by
    refine exp_apply_of_apply_eq_smul ?_
    rw [_root_.smul_apply, hv, smul_smul]
    ring_nf
  rw [propagator_eq_micromotion_mul (T := T) t, mul_apply_eq_comp, h, map_smul]

omit hc in
/-- **The Floquet states span all solutions**: there is an orthonormal basis `b` with
quasi-energies `ε` such that every solution is
`U t ψ = ∑ᵢ ⟨bᵢ, ψ⟩ e^{-iεᵢt/ħ} uᵢ t` with `uᵢ t = P t bᵢ`, which has the period `T` by
`micromotion_periodic`. -/
theorem exists_floquet_basis :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
      (ε : Fin (Module.finrank ℂ H) → ℝ),
      (∀ i, (floquetHamiltonian ħ Ham T : H →L[ℂ] H) (b i) = (ε i : ℂ) • b i) ∧
      ∀ (ψ : H) (t : ℝ), propagator ħ Ham t ψ
        = ∑ i, ⟪b i, ψ⟫_ℂ • Complex.exp (-(Complex.I * ε i * t / ħ))
            • micromotion ħ Ham T t (b i) := by
  refine ⟨energyBasis (floquetHamiltonian ħ Ham T), energies (floquetHamiltonian ħ Ham T),
    fun i => apply_energyBasis _ i, fun ψ t => ?_⟩
  conv_lhs => rw [← (energyBasis (floquetHamiltonian ħ Ham T)).sum_repr' ψ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, propagator_apply_eigenvector (apply_energyBasis _ i)]

include hc in
/-- **The quasi-energies lie in the window** `[-πħ/T, πħ/T)`. -/
theorem quasiEnergy_mem_Ico (hħ : 0 < ħ) (hT : 0 < T) {v : H} (hv0 : v ≠ 0) {ε : ℝ}
    (hv : (floquetHamiltonian ħ Ham T : H →L[ℂ] H) v = (ε : ℂ) • v) :
    ε ∈ Set.Ico (-(Real.pi * ħ / T)) (Real.pi * ħ / T) := by
  set U := propagator ħ Ham T with hU
  have harg : unitaryArg U v = ((-(T * ε / ħ) : ℝ) : ℂ) • v := by
    have h : (-(ħ / T)) • unitaryArg U v = (ε : ℂ) • v := hv
    have h' := congrArg (fun w => (-(T / ħ)) • w) h
    simp only [smul_smul] at h'
    have e : -(T / ħ) * -(ħ / T) = 1 := by field_simp
    rw [e, one_smul] at h'
    rw [h', ← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring
  have hmem : ((-(T * ε / ħ) : ℝ) : ℂ) ∈ spectrum ℂ (unitaryArg U) := by
    rw [← spectrum_toLinearMap]
    refine Module.End.HasEigenvalue.mem_spectrum
      (Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv0⟩)
    exact Module.End.mem_eigenspace_iff.2 harg
  rw [spectrum_unitaryArg (hU ▸ propagator_mem_unitary hc T) (finite_spectrum U)] at hmem
  obtain ⟨z, -, hz⟩ := hmem
  have hz' : z.arg = -(T * ε / ħ) := Complex.ofReal_inj.1 hz
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  rw [hz'] at h1 h2
  have e : T * ε / ħ * (ħ / T) = ε := by field_simp
  have e' : Real.pi * ħ / T = Real.pi * (ħ / T) := mul_div_assoc _ _ _
  have hpos : 0 < ħ / T := div_pos hħ hT
  rw [Set.mem_Ico, e', ← neg_mul, ← e]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) hpos.le,
    mul_lt_mul_of_pos_right (by linarith) hpos⟩

include hc in
/-- **The quasi-energy of a phase is unique**: two quasi-energies that give the same eigenvalue of
`U T` are equal. -/
theorem quasiEnergy_eq_of_exp_eq (hħ : 0 < ħ) (hT : 0 < T) {v v' : H} (hv0 : v ≠ 0)
    (hv0' : v' ≠ 0) {ε ε' : ℝ} (hv : (floquetHamiltonian ħ Ham T : H →L[ℂ] H) v = (ε : ℂ) • v)
    (hv' : (floquetHamiltonian ħ Ham T : H →L[ℂ] H) v' = (ε' : ℂ) • v')
    (h : Complex.exp (-(Complex.I * ε * T / ħ)) = Complex.exp (-(Complex.I * ε' * T / ħ))) :
    ε = ε' := by
  obtain ⟨k, hk⟩ := (exp_quasiEnergy_eq_iff hħ.ne' hT.ne' ε ε').1 h
  have h1 := quasiEnergy_mem_Ico hc hħ hT hv0 hv
  have h2 := quasiEnergy_mem_Ico hc hħ hT hv0' hv'
  set w := Real.pi * ħ / T with hw
  have hw0 : 0 < w := by positivity
  have e : 2 * Real.pi * ħ / T = 2 * w := by rw [hw]; ring
  rw [e] at hk
  have hk1 : (-1 : ℝ) < k := by nlinarith [h1.2, h2.1]
  have hk2 : (k : ℝ) < 1 := by nlinarith [h1.1, h2.2]
  have hk0 : k = 0 := by
    have a : -1 < k := by exact_mod_cast hk1
    have b : k < 1 := by exact_mod_cast hk2
    omega
  rw [hk, hk0, Int.cast_zero, zero_mul, add_zero]

end FiniteDimension

end PhysicsMath.QuantumMechanics.DrivenSystems

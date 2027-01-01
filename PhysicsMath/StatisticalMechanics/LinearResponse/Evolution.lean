module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.Mathematics.ConjugationFlow
public import PhysicsMath.Mathematics.DysonSeries
public import PhysicsMath.QuantumMechanics.MixedStates.VonNeumann
public import PhysicsMath.StatisticalMechanics.LinearResponse.Postulates

/-!
# The solution of the von Neumann equation

For a continuous Hamiltonian `H t` there is a unitary propagator
`U t` with `iħ dU/dt = H t U`, `U 0 = 1`, and the only solution of the von Neumann equation with
`ρ 0 = ρ₀` is `ρ t = U t ρ₀ (U t)†`.

## Physical assumptions
The von Neumann equation, `IsVonNeumannEvolution`.

## Main definitions
- `propagator ħ Ham t`: the unitary `U t`, the time-ordered exponential, given by the Dyson series
- `evolve ħ Ham ρ₀ t`: `U t ρ₀ (U t)†`

## Main results
- `isVonNeumannEvolution_evolve`: existence
- `IsVonNeumannEvolution.eq_evolve`: uniqueness
- `IsVonNeumannEvolution.commute`: symmetries of `H` and of the initial state are preserved
- `densityEvolve`: the solution stays a density operator
- `isVonNeumannEvolution_rankOne`: for a constant Hamiltonian, a solution of the Schrödinger
  equation gives a solution of the von Neumann equation
- `IsVonNeumannEvolution.eq_rankOne`: and every solution that starts in a pure state is of this
  form, so the new postulate agrees with the old one

## Restriction
The Hamiltonian is bounded. That the solution stays a density operator is stated for a
finite-dimensional space only.
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.StatisticalMechanics.LinearResponse

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.Mathematics InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ħ : ℝ} {Ham : ℝ → Observable H}

/-- The coefficient `-(i/ħ) H t` of the Schrödinger equation. -/
noncomputable def generator (ħ : ℝ) (Ham : ℝ → Observable H) (t : ℝ) : H →L[ℂ] H :=
  (-(Complex.I / ħ)) • (Ham t : H →L[ℂ] H)

/-- The propagator of the time-dependent Hamiltonian `Ham`: the Dyson series of `-(i/ħ) H t`,
often written as a time-ordered exponential. -/
noncomputable def propagator (ħ : ℝ) (Ham : ℝ → Observable H) : ℝ → H →L[ℂ] H :=
  dysonSeries (generator ħ Ham)

/-- `U t ρ₀ (U t)†`: the state at time `t` that was `ρ₀` at time `0`. -/
noncomputable def evolve (ħ : ℝ) (Ham : ℝ → Observable H) (ρ₀ : H →L[ℂ] H) (t : ℝ) :
    H →L[ℂ] H :=
  propagator ħ Ham t * ρ₀ * star (propagator ħ Ham t)

theorem continuous_generator (h : Continuous fun t => (Ham t : H →L[ℂ] H)) :
    Continuous (generator ħ Ham) := h.const_smul (-(Complex.I / ħ) : ℂ)

/-- `(-(i/ħ) H)† = -(-(i/ħ) H)`. -/
theorem star_generator (t : ℝ) : star (generator ħ Ham t) = -generator ħ Ham t := by
  rw [generator, star_smul, selfAdjoint.star_val_eq, star_neg, Complex.star_def, map_div₀,
    Complex.conj_I, Complex.conj_ofReal, neg_div, neg_neg, neg_smul, neg_neg]

variable (h : Continuous fun t => (Ham t : H →L[ℂ] H))
include h

/-- `dU/dt = -(i/ħ) H t U`. -/
theorem hasDerivAt_propagator (t : ℝ) :
    HasDerivAt (propagator ħ Ham) (generator ħ Ham t * propagator ħ Ham t) t :=
  hasDerivAt_dysonSeries (continuous_generator h) t

/-- `dU†/dt = (i/ħ) U† H t`. -/
theorem hasDerivAt_star_propagator (t : ℝ) :
    HasDerivAt (fun s => star (propagator ħ Ham s))
      (-(star (propagator ħ Ham t) * generator ħ Ham t)) t :=
  (hasDerivAt_propagator h t).star.congr_deriv <| by rw [star_mul, star_generator, mul_neg]

omit h in
/-- `U 0 = 1`. -/
theorem propagator_zero : propagator ħ Ham 0 = 1 := dysonSeries_zero _

/-- `U† U = 1`. -/
theorem star_propagator_mul_self (t : ℝ) :
    star (propagator ħ Ham t) * propagator ħ Ham t = 1 := by
  have hd : ∀ s, HasDerivAt
      (fun s => star (propagator ħ Ham s) * propagator ħ Ham s) 0 s := fun s => by
    refine ((hasDerivAt_star_propagator h s).mul (hasDerivAt_propagator h s)).congr_deriv ?_
    rw [neg_mul, mul_assoc, neg_add_cancel]
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simpa [propagator_zero] using this

/-- `U U† = 1`: the propagator is unitary, in any dimension. -/
theorem propagator_mul_star_self (t : ℝ) :
    propagator ħ Ham t * star (propagator ħ Ham t) = 1 :=
  mul_star_self_eq_one_of_hasDerivAt (continuous_generator h) star_generator
    (hasDerivAt_propagator h) propagator_zero t

/-- The propagator is a unitary operator. -/
theorem propagator_mem_unitary (t : ℝ) : propagator ħ Ham t ∈ unitary (H →L[ℂ] H) :=
  Unitary.mem_iff.mpr ⟨star_propagator_mul_self h t, propagator_mul_star_self h t⟩

/-- Any solution of `dY/dt = -(i/ħ) H t Y` with `Y 0 = 1` is the propagator. -/
theorem eq_propagator {Y : ℝ → H →L[ℂ] H} (h0 : Y 0 = 1)
    (hY : ∀ t, HasDerivAt Y (generator ħ Ham t * Y t) t) : Y = propagator ħ Ham := by
  funext t
  have hd : ∀ s, HasDerivAt (fun s => star (propagator ħ Ham s) * Y s) 0 s := fun s => by
    refine ((hasDerivAt_star_propagator h s).mul (hY s)).congr_deriv ?_
    rw [neg_mul, mul_assoc, neg_add_cancel]
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simp only [h0, propagator_zero, star_one, mul_one] at this
  calc Y t = (propagator ħ Ham t * star (propagator ħ Ham t)) * Y t := by
        rw [propagator_mul_star_self h, one_mul]
    _ = propagator ħ Ham t := by rw [mul_assoc, this, mul_one]

omit h in
private theorem I_mul_hbar_mul (hħ : 0 < ħ) : Complex.I * ħ * -(Complex.I / ħ) = 1 := by
  have : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  field_simp
  rw [Complex.I_sq, neg_neg]

omit h in
/-- The von Neumann equation solved for the derivative. -/
theorem IsVonNeumannEvolution.hasDerivAt {ρ : ℝ → H →L[ℂ] H}
    (hρ : IsVonNeumannEvolution ħ Ham ρ) (t : ℝ) :
    HasDerivAt ρ (generator ħ Ham t * ρ t - ρ t * generator ħ Ham t) t := by
  refine (hρ.differentiable t).hasDerivAt.congr_deriv ?_
  have h1 := congrArg (fun X => (-(Complex.I / ħ)) • X) (hρ.vonNeumann t)
  simp only [smul_smul] at h1
  rw [mul_comm (-(Complex.I / (ħ : ℂ))), I_mul_hbar_mul hρ.hbar_pos, one_smul] at h1
  rw [h1, Ring.lie_def, smul_sub, generator, smul_mul_assoc, mul_smul_comm]

/-- **Existence**: `U ρ₀ U†` solves the von Neumann equation with `ρ 0 = ρ₀`. -/
theorem isVonNeumannEvolution_evolve (hħ : 0 < ħ) (ρ₀ : H →L[ℂ] H) :
    IsVonNeumannEvolution ħ Ham (evolve ħ Ham ρ₀) := by
  have hd : ∀ t, HasDerivAt (evolve ħ Ham ρ₀)
      (generator ħ Ham t * evolve ħ Ham ρ₀ t - evolve ħ Ham ρ₀ t * generator ħ Ham t) t := by
    intro t
    refine (((hasDerivAt_propagator h t).mul_const ρ₀).mul
      (hasDerivAt_star_propagator h t)).congr_deriv ?_
    rw [evolve]
    noncomm_ring
  refine ⟨hħ, h, fun t => (hd t).differentiableAt, fun t => ?_⟩
  have hg : (Complex.I * ħ) • generator ħ Ham t = (Ham t : H →L[ℂ] H) := by
    rw [generator, smul_smul, I_mul_hbar_mul hħ, one_smul]
  rw [(hd t).deriv, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, hg, Ring.lie_def]

omit h in
/-- The initial state. -/
theorem evolve_zero (ρ₀ : H →L[ℂ] H) :
    evolve ħ Ham ρ₀ 0 = ρ₀ := by
  rw [evolve, propagator_zero, star_one, one_mul, mul_one]

omit h in
/-- **Uniqueness**: every solution of the von Neumann equation is `U (ρ 0) U†`. -/
theorem IsVonNeumannEvolution.eq_evolve {ρ : ℝ → H →L[ℂ] H}
    (hρ : IsVonNeumannEvolution ħ Ham ρ) : ρ = evolve ħ Ham (ρ 0) := by
  have h := hρ.continuous_ham
  funext t
  have hd : ∀ s, HasDerivAt
      (fun s => star (propagator ħ Ham s) * ρ s * propagator ħ Ham s) 0 s := fun s => by
    refine (((hasDerivAt_star_propagator h s).mul (hρ.hasDerivAt s)).mul
      (hasDerivAt_propagator h s)).congr_deriv ?_
    simp only [Pi.mul_apply]
    noncomm_ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
    t 0
  simp only [propagator_zero, star_one, mul_one, one_mul] at hc
  calc ρ t = (propagator ħ Ham t * star (propagator ħ Ham t)) * ρ t
        * (propagator ħ Ham t * star (propagator ħ Ham t)) := by
        rw [propagator_mul_star_self h, one_mul, mul_one]
    _ = evolve ħ Ham (ρ 0) t := by
        rw [evolve, ← hc]
        simp only [mul_assoc]

omit h in
/-- **Symmetries are preserved**: an operator that commutes with `H t` at all times and with the
initial state commutes with the state at all times. -/
theorem IsVonNeumannEvolution.commute {ρ : ℝ → H →L[ℂ] H} (hρ : IsVonNeumannEvolution ħ Ham ρ)
    {U : H →L[ℂ] H} (hH : ∀ t, Commute U (Ham t : H →L[ℂ] H)) (h0 : Commute U (ρ 0)) (t : ℝ) :
    Commute U (ρ t) := by
  have hd : ∀ t, HasDerivAt (fun s => U * ρ s - ρ s * U) (U * deriv ρ t - deriv ρ t * U) t :=
    fun t => ((hρ.differentiable t).hasDerivAt.const_mul U).sub
      ((hρ.differentiable t).hasDerivAt.mul_const U)
  have hX : IsVonNeumannEvolution ħ Ham fun s => U * ρ s - ρ s * U :=
    ⟨hρ.hbar_pos, hρ.continuous_ham, fun t => (hd t).differentiableAt, fun t => by
      rw [(hd t).deriv, smul_sub, ← mul_smul_comm, ← smul_mul_assoc, hρ.vonNeumann t]
      simp only [Ring.lie_def, mul_sub, sub_mul, ← mul_assoc, (hH t).eq]
      simp only [mul_assoc, (hH t).eq]
      abel⟩
  have := congrFun hX.eq_evolve t
  rw [h0.eq, sub_self] at this
  exact sub_eq_zero.1 (this.trans (by rw [evolve, mul_zero, zero_mul]))

omit h in
/-- Cyclicity: `Tr (U ρ₀ U† B) = Tr (ρ₀ U† B U)`. -/
theorem tr_evolve_mul (ρ₀ B : H →L[ℂ] H) (t : ℝ) :
    tr (evolve ħ Ham ρ₀ t * B)
      = tr (ρ₀ * (star (propagator ħ Ham t) * B * propagator ħ Ham t)) := by
  rw [evolve, mul_assoc, mul_assoc, tr_mul_comm]
  simp only [mul_assoc]

/-- **The solution stays a density operator.** -/
noncomputable def densityEvolve [FiniteDimensional ℂ H] (ρ₀ : DensityOperator H) (t : ℝ) :
    DensityOperator H where
  op := evolve ħ Ham ρ₀.op t
  isPositive := by
    rw [evolve, ContinuousLinearMap.star_eq_adjoint]
    exact ρ₀.isPositive.conj_adjoint _
  tr_op := by
    have h1 := tr_evolve_mul (ħ := ħ) (Ham := Ham) ρ₀.op 1 t
    rw [mul_one, mul_one, star_propagator_mul_self h, mul_one] at h1
    rw [h1, ρ₀.tr_op]

omit h

/-- **Agreement with the Schrödinger equation**: for a constant Hamiltonian `|ψ⟩⟨ψ|` of a solution
of the Schrödinger equation solves the von Neumann equation. -/
theorem isVonNeumannEvolution_rankOne {Ham₀ : Observable H} {ψ : ℝ → H}
    (hψ : IsSchrodingerEvolution ħ Ham₀ ψ) :
    IsVonNeumannEvolution ħ (fun _ => Ham₀) fun t => rankOne ℂ (ψ t) (ψ t) :=
  ⟨hψ.hbar_pos, continuous_const,
    fun t => (hasDerivAt_rankOne_schrodinger hψ t).differentiableAt,
    fun t => vonNeumann_rankOne hψ t⟩

/-- **Agreement with the Schrödinger equation**, converse: for a constant Hamiltonian, the solution
of the von Neumann equation that starts in the pure state `ψ 0` is `|ψ t⟩⟨ψ t|`. -/
theorem IsVonNeumannEvolution.eq_rankOne {Ham₀ : Observable H}
    {ρ : ℝ → H →L[ℂ] H} {ψ : ℝ → H} (hρ : IsVonNeumannEvolution ħ (fun _ => Ham₀) ρ)
    (hψ : IsSchrodingerEvolution ħ Ham₀ ψ) (h0 : ρ 0 = rankOne ℂ (ψ 0) (ψ 0)) :
    ρ = fun t => rankOne ℂ (ψ t) (ψ t) := by
  rw [hρ.eq_evolve, (isVonNeumannEvolution_rankOne hψ).eq_evolve, h0]

end PhysicsMath.StatisticalMechanics.LinearResponse

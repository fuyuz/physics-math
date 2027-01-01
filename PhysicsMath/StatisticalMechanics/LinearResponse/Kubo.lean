module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import PhysicsMath.StatisticalMechanics.LinearResponse.Basic
public import PhysicsMath.StatisticalMechanics.LinearResponse.Evolution

/-!
# Kubo's formula

A system with the Hamiltonian `H₀` is in a state `ρ₀` that commutes with `H₀`, for instance the
Gibbs state. A force `ε f(t)` that couples to the observable `A` is switched on:
`H(t) = H₀ - ε f(t) A`. To first order in `ε` the mean value of the observable `B` changes by
`ε ∫₀ᵗ χ_BA(t - s) f(s) ds`, with the response function `χ_BA(t) = (i/ħ) ⟨[B(t), A]⟩` of the
*unperturbed* system.

This is a statement about the exact solution of the von Neumann equation, not about a formal
expansion: the error is at most `2 ‖B‖ ‖A‖² (∫₀ᵗ |f|)² ε² / ħ²`. The bound does not depend on the
dimension of the Hilbert space. It is of use as long as `ε ‖A‖ ∫₀ᵗ |f| ≪ ħ`; nothing is said about
long times.

## Physical assumptions
The von Neumann equation, `IsVonNeumannEvolution`. That the system is initially in a stationary
state is a hypothesis on the initial condition.

## Main results
- `abs_expectation_sub_le`: the estimate for an arbitrary time-dependent perturbation `V t`
- `kubo_estimate`: the estimate for the force `ε f(t)`
- `hasDerivAt_expectation_kubo`: **Kubo's formula**, the derivative at `ε = 0`

## Not covered
The thermodynamic limit, continuous spectra, transport coefficients as limits of infinite systems.

## References
- R. Kubo, *Statistical-mechanical theory of irreversible processes. I. General theory and simple
  applications to magnetic and conduction problems*, J. Phys. Soc. Japan **12**, 570 (1957)
-/

@[expose] public section

open NormedSpace intervalIntegral MeasureTheory Set
open scoped InnerProductSpace

namespace PhysicsMath.StatisticalMechanics.LinearResponse

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {ħ : ℝ} {H₀ : Observable H} {V : ℝ → Observable H}

/-! ### The interaction picture -/

/-- The unitary `W t = e^{iH₀t/ħ} U t` of the interaction picture, where `U` is the propagator of
`H₀ + V t`. -/
noncomputable def interactionPropagator (ħ : ℝ) (H₀ : Observable H) (V : ℝ → Observable H)
    (t : ℝ) : H →L[ℂ] H :=
  exp ((Complex.I * t / ħ) • (H₀ : H →L[ℂ] H)) * propagator ħ (fun s => H₀ + V s) t

variable (hV : Continuous fun t => (V t : H →L[ℂ] H))
include hV

omit [FiniteDimensional ℂ H] in
private theorem continuous_ham :
    Continuous fun t => ((H₀ + V t : Observable H) : H →L[ℂ] H) := by
  simp only [AddSubgroup.coe_add]
  exact continuous_const.add hV

omit hV [FiniteDimensional ℂ H] in
private theorem hasDerivAt_exp_free (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp ((Complex.I * s / ħ) • (H₀ : H →L[ℂ] H)))
      (exp ((Complex.I * t / ħ) • (H₀ : H →L[ℂ] H)) * ((Complex.I / ħ) • (H₀ : H →L[ℂ] H)))
      t := by
  have h : ∀ s : ℝ, (Complex.I * s / ħ) • (H₀ : H →L[ℂ] H)
      = s • ((Complex.I / ħ) • (H₀ : H →L[ℂ] H)) := fun s => by
    rw [← Complex.coe_smul, smul_smul]
    ring_nf
  simp only [h]
  exact hasDerivAt_exp_smul_const (𝕂 := ℝ) _ t

omit [FiniteDimensional ℂ H] in
/-- `dW/dt = -(i/ħ) V_I(t) W`, where `V_I(t) = e^{iH₀t/ħ} V t e^{-iH₀t/ħ}`. -/
theorem hasDerivAt_interactionPropagator (t : ℝ) :
    HasDerivAt (interactionPropagator ħ H₀ V)
      ((-(Complex.I / ħ)) • (freeEvolution ħ H₀ t (V t : H →L[ℂ] H)
        * interactionPropagator ħ H₀ V t)) t := by
  refine ((hasDerivAt_exp_free t).mul
    (hasDerivAt_propagator (continuous_ham hV) t)).congr_deriv ?_
  set X := exp ((Complex.I * t / ħ) • (H₀ : H →L[ℂ] H)) with hX
  set Y := exp ((-(Complex.I * t / ħ)) • (H₀ : H →L[ℂ] H)) with hY
  have hYX : Y * X = 1 := by
    have h := star_exp_free ħ H₀ t
    have h' : star X * X = 1 := by
      let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
      rw [hX, h, ← exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _),
        ← add_smul, neg_add_cancel, zero_smul, exp_zero]
    rwa [h] at h'
  set U := propagator ħ (fun s => H₀ + V s) t
  have hF : freeEvolution ħ H₀ t (V t : H →L[ℂ] H) * interactionPropagator ħ H₀ V t
      = X * (V t : H →L[ℂ] H) * U := by
    change X * (V t : H →L[ℂ] H) * Y * (X * U) = _
    rw [mul_assoc (X * (V t : H →L[ℂ] H)), ← mul_assoc Y, hYX, one_mul]
  rw [hF, generator, AddSubgroup.coe_add]
  simp only [neg_smul, neg_mul, mul_neg, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    smul_add, mul_assoc]
  abel

omit [FiniteDimensional ℂ H] in
theorem interactionPropagator_mem_unitary (t : ℝ) :
    interactionPropagator ħ H₀ V t ∈ unitary (H →L[ℂ] H) := by
  refine mul_mem ?_ (propagator_mem_unitary (continuous_ham hV) t)
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  rw [Unitary.mem_iff, star_exp_free,
    ← exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _),
    ← exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _), ← add_smul, ← add_smul,
    neg_add_cancel, add_neg_cancel, zero_smul, exp_zero]
  exact ⟨rfl, rfl⟩

omit hV [FiniteDimensional ℂ H] in
/-- `W 0 = 1`. -/
theorem interactionPropagator_zero : interactionPropagator ħ H₀ V 0 = 1 := by
  rw [interactionPropagator, propagator_zero]
  simp

omit [FiniteDimensional ℂ H] in
/-- `d(W† C W)/dt = (i/ħ) W† [V_I, C] W`. -/
theorem hasDerivAt_conj_interaction (C : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt
      (fun s => star (interactionPropagator ħ H₀ V s) * C * interactionPropagator ħ H₀ V s)
      (star (interactionPropagator ħ H₀ V t)
        * ((Complex.I / ħ) • ⁅freeEvolution ħ H₀ t (V t : H →L[ℂ] H), C⁆)
        * interactionPropagator ħ H₀ V t) t := by
  have h1 := hasDerivAt_interactionPropagator (ħ := ħ) (H₀ := H₀) hV t
  refine ((h1.star.mul_const C).mul h1).congr_deriv ?_
  set W := interactionPropagator ħ H₀ V t
  set X := freeEvolution ħ H₀ t (V t : H →L[ℂ] H)
  have hX : star X = X := isSelfAdjoint_freeEvolution ħ H₀ t (V t)
  have hc : star (-(Complex.I / ħ)) = Complex.I / ħ := by
    rw [star_neg, Complex.star_def, map_div₀, Complex.conj_I, Complex.conj_ofReal, neg_div,
      neg_neg]
  rw [star_smul, star_mul, hX, hc, Ring.lie_def]
  simp only [neg_smul, mul_neg, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, smul_sub,
    mul_assoc]
  abel

omit [FiniteDimensional ℂ H] in
private theorem continuous_norm_perturbation : Continuous fun t => ‖(V t : H →L[ℂ] H)‖ := hV.norm

omit hV [FiniteDimensional ℂ H] in
private theorem norm_lie_le (X C : H →L[ℂ] H) : ‖⁅X, C⁆‖ ≤ 2 * ‖X‖ * ‖C‖ := by
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_mul_le X C, norm_mul_le C X, mul_comm ‖C‖ ‖X‖]

omit hV [FiniteDimensional ℂ H] in
private theorem norm_I_div_hbar (hħ : 0 < ħ) : ‖Complex.I / (ħ : ℂ)‖ = ħ⁻¹ := by
  rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hħ.le, one_div]

omit [FiniteDimensional ℂ H] in
/-- `‖W† C W - C‖ ≤ 2 ‖C‖ ∫₀ᵗ ‖V‖ / ħ`. -/
theorem norm_conj_interaction_sub_le (hħ : 0 < ħ) (C : H →L[ℂ] H) {t : ℝ} (ht : 0 ≤ t) :
    ‖star (interactionPropagator ħ H₀ V t) * C * interactionPropagator ħ H₀ V t - C‖
      ≤ 2 * ‖C‖ / ħ * ∫ s in (0 : ℝ)..t, ‖(V s : H →L[ℂ] H)‖ := by
  set D := fun s => star (interactionPropagator ħ H₀ V s)
    * ((Complex.I / ħ) • ⁅freeEvolution ħ H₀ s (V s : H →L[ℂ] H), C⁆)
    * interactionPropagator ħ H₀ V s with hD
  have hW : Continuous (interactionPropagator ħ H₀ V) := continuous_iff_continuousAt.2 fun s =>
    (hasDerivAt_interactionPropagator hV s).continuousAt
  have hDc : Continuous D := by
    have := continuous_freeEvolution_ofReal ħ H₀ hV
    rw [hD]
    simp only [Ring.lie_def]
    fun_prop
  have hi : ∫ s in (0 : ℝ)..t, D s
      = star (interactionPropagator ħ H₀ V t) * C * interactionPropagator ħ H₀ V t - C := by
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_conj_interaction hV C s)
      (hDc.intervalIntegrable _ _), interactionPropagator_zero, star_one, one_mul, mul_one]
  rw [← hi, ← intervalIntegral.integral_const_mul]
  refine norm_integral_le_of_norm_le ht (Filter.Eventually.of_forall fun s _ => ?_)
    ((continuous_const.mul (continuous_norm_perturbation hV)).intervalIntegrable _ _)
  have hu := interactionPropagator_mem_unitary (ħ := ħ) (H₀ := H₀) hV s
  rw [hD]
  change ‖star (interactionPropagator ħ H₀ V s) * _ * interactionPropagator ħ H₀ V s‖ ≤ _
  rw [CStarRing.norm_mul_mem_unitary _ hu, CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu),
    norm_smul, norm_I_div_hbar hħ]
  refine (mul_le_mul_of_nonneg_left (norm_lie_le _ _) (inv_nonneg.2 hħ.le)).trans (le_of_eq ?_)
  rw [norm_freeEvolution]
  ring

omit hV [FiniteDimensional ℂ H] in
/-- `∫₀ᵗ g(s) (∫₀ˢ g) ds = (∫₀ᵗ g)² / 2`. -/
theorem integral_mul_primitive {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, g s * (∫ r in (0 : ℝ)..s, g r) = (∫ s in (0 : ℝ)..t, g s) ^ 2 / 2 := by
  have hd : ∀ s, HasDerivAt (fun s => (∫ r in (0 : ℝ)..s, g r) ^ 2 / 2)
      (g s * ∫ r in (0 : ℝ)..s, g r) s := fun s => by
    refine (((hg.integral_hasStrictDerivAt 0 s).hasDerivAt.pow 2).div_const 2).congr_deriv ?_
    push_cast
    ring
  have hc : Continuous fun s => g s * ∫ r in (0 : ℝ)..s, g r :=
    hg.mul (continuous_primitive (fun _ _ => hg.intervalIntegrable _ _) 0)
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
  simp

omit [FiniteDimensional ℂ H] in
/-- **First order in the interaction picture**, as an inequality between operators:
`W† C W = C + (i/ħ) ∫₀ᵗ [V_I(s), C] ds` up to `2 ‖C‖ (∫₀ᵗ ‖V‖)² / ħ²`. -/
theorem norm_conj_interaction_sub_first_order_le (hħ : 0 < ħ) (C : H →L[ℂ] H) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖star (interactionPropagator ħ H₀ V t) * C * interactionPropagator ħ H₀ V t - C
        - ∫ s in (0 : ℝ)..t,
          (Complex.I / ħ) • ⁅freeEvolution ħ H₀ s (V s : H →L[ℂ] H), C⁆‖
      ≤ 2 * ‖C‖ * (∫ s in (0 : ℝ)..t, ‖(V s : H →L[ℂ] H)‖) ^ 2 / ħ ^ 2 := by
  set W := interactionPropagator ħ H₀ V with hWdef
  set Y := fun s : ℝ => (Complex.I / ħ) • ⁅freeEvolution ħ H₀ s (V s : H →L[ℂ] H), C⁆ with hY
  have hW : Continuous W := continuous_iff_continuousAt.2 fun s =>
    (hasDerivAt_interactionPropagator hV s).continuousAt
  have hYc : Continuous Y := by
    have := continuous_freeEvolution_ofReal ħ H₀ hV
    rw [hY]
    simp only [Ring.lie_def]
    fun_prop
  have hDc : Continuous fun s => star (W s) * Y s * W s := by fun_prop
  have hi : ∫ s in (0 : ℝ)..t, star (W s) * Y s * W s = star (W t) * C * W t - C := by
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_conj_interaction hV C s)
      (hDc.intervalIntegrable _ _), interactionPropagator_zero, star_one, one_mul, mul_one]
  rw [← hi, ← integral_sub (hDc.intervalIntegrable _ _) (hYc.intervalIntegrable _ _)]
  set v := fun s => ‖(V s : H →L[ℂ] H)‖ with hv
  have hvc : Continuous v := continuous_norm_perturbation hV
  have hbc : Continuous fun s => 4 * ‖C‖ / ħ ^ 2 * (v s * ∫ r in (0 : ℝ)..s, v r) :=
    continuous_const.mul (hvc.mul (continuous_primitive (fun _ _ => hvc.intervalIntegrable _ _) 0))
  have hbi : ∫ s in (0 : ℝ)..t, 4 * ‖C‖ / ħ ^ 2 * (v s * ∫ r in (0 : ℝ)..s, v r)
      = 2 * ‖C‖ * (∫ s in (0 : ℝ)..t, v s) ^ 2 / ħ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_mul_primitive hvc]
    ring
  rw [← hbi]
  refine norm_integral_le_of_norm_le ht (Filter.Eventually.of_forall fun s hs => ?_)
    (hbc.intervalIntegrable _ _)
  refine (norm_conj_interaction_sub_le hV hħ (Y s) hs.1.le).trans ?_
  have hYs : ‖Y s‖ ≤ 2 * v s * ‖C‖ / ħ := by
    rw [hY]
    change ‖(Complex.I / (ħ : ℂ)) • _‖ ≤ _
    rw [norm_smul, norm_I_div_hbar hħ, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hħ.le)
    refine (norm_lie_le _ _).trans (le_of_eq ?_)
    rw [norm_freeEvolution]
  have hF : 0 ≤ ∫ r in (0 : ℝ)..s, v r := integral_nonneg hs.1.le fun _ _ => norm_nonneg _
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hYs zero_le_two) hħ.le) hF).trans (le_of_eq ?_)
  ring

/-! ### Linear response -/

/-- **Linear response to a time-dependent perturbation** `V t` of the Hamiltonian, with an explicit
error. The initial state is stationary. The first-order term is
`-∫₀ᵗ χ_{B,V(s)}(t - s) ds`. -/
theorem abs_expectation_sub_le {ρ₀ : DensityOperator H} (hρ₀ : Commute ρ₀.op (H₀ : H →L[ℂ] H))
    {ρ : ℝ → H →L[ℂ] H} (hρ : IsVonNeumannEvolution ħ (fun s => H₀ + V s) ρ)
    (h0 : ρ 0 = ρ₀.op) (B : Observable H) {t : ℝ} (ht : 0 ≤ t) :
    |(tr (ρ t * (B : H →L[ℂ] H))).re - ρ₀.expectation (B : H →L[ℂ] H)
        - ∫ s in (0 : ℝ)..t,
          -responseFunction ħ H₀ ρ₀ (B : H →L[ℂ] H) (V s : H →L[ℂ] H) (t - s)|
      ≤ 2 * ‖(B : H →L[ℂ] H)‖ * (∫ s in (0 : ℝ)..t, ‖(V s : H →L[ℂ] H)‖) ^ 2 / ħ ^ 2 := by
  have hħ := hρ.hbar_pos
  set C := freeEvolution ħ H₀ t (B : H →L[ℂ] H) with hC
  set W := interactionPropagator ħ H₀ V t with hW
  set Y := fun s : ℝ => (Complex.I / ħ) • ⁅freeEvolution ħ H₀ s (V s : H →L[ℂ] H), C⁆ with hY
  have hYc : Continuous Y := by
    have := continuous_freeEvolution_ofReal ħ H₀ hV
    rw [hY]
    simp only [Ring.lie_def]
    fun_prop
  -- the expectation value in the interaction picture
  have h1 : tr (ρ t * (B : H →L[ℂ] H)) = tr (ρ₀.op * (star W * C * W)) := by
    rw [hρ.eq_evolve, h0, tr_evolve_mul]
    congr 2
    set U := propagator ħ (fun s => H₀ + V s) t
    set X := exp ((Complex.I * t / ħ) • (H₀ : H →L[ℂ] H)) with hX
    have hstar : star X = exp ((-(Complex.I * t / ħ)) • (H₀ : H →L[ℂ] H)) :=
      star_exp_free ħ H₀ t
    have hXX : star X * X = 1 := by
      let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
      rw [hstar, hX, ← exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _),
        ← add_smul, neg_add_cancel, zero_smul, exp_zero]
    have hC' : C = X * (B : H →L[ℂ] H) * star X := by rw [hstar]; rfl
    change star U * (B : H →L[ℂ] H) * U = star (X * U) * C * (X * U)
    rw [hC', star_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (star X) X U, hXX, one_mul, ← mul_assoc (star X) X, hXX, one_mul]
  have h2 : tr (ρ₀.op * C) = tr (ρ₀.op * (B : H →L[ℂ] H)) := tr_mul_freeEvolution ħ H₀ hρ₀ _ _
  -- the first-order term
  have htr : ∀ X : H →L[ℂ] H, (LinearMap.toContinuousLinearMap
      ((LinearMap.trace ℂ H).comp ((ContinuousLinearMap.coeLM ℂ).comp
        (LinearMap.mulLeft ℂ ρ₀.op)))) X = tr (ρ₀.op * X) := fun X => rfl
  have h3 : tr (ρ₀.op * ∫ s in (0 : ℝ)..t, Y s) = ∫ s in (0 : ℝ)..t, tr (ρ₀.op * Y s) := by
    rw [← htr, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hYc.intervalIntegrable _ _)]
    rfl
  have h4 : ∀ s, (tr (ρ₀.op * Y s)).re
      = -responseFunction ħ H₀ ρ₀ (B : H →L[ℂ] H) (V s : H →L[ℂ] H) (t - s) := by
    intro s
    have hshift : C = freeEvolution ħ H₀ s (freeEvolution ħ H₀ (t - s : ℝ) (B : H →L[ℂ] H)) := by
      rw [← freeEvolution_add, hC]
      congr 1
      push_cast
      ring
    have h : tr (ρ₀.op * ⁅freeEvolution ħ H₀ s (V s : H →L[ℂ] H), C⁆)
        = -tr (ρ₀.op * ⁅freeEvolution ħ H₀ (t - s : ℝ) (B : H →L[ℂ] H), (V s : H →L[ℂ] H)⁆) := by
      have hskew : ∀ X Y : H →L[ℂ] H, ⁅X, Y⁆ = -⁅Y, X⁆ := fun X Y => by
        rw [Ring.lie_def, Ring.lie_def, neg_sub]
      rw [hshift, ← freeEvolution_lie, tr_mul_freeEvolution ħ H₀ hρ₀,
        hskew (V s : H →L[ℂ] H), mul_neg]
      simp [tr]
    rw [responseFunction, ← Complex.neg_re, ← mul_neg, ← h, hY]
    change (tr (ρ₀.op * ((Complex.I / (ħ : ℂ)) • _))).re = _
    rw [mul_smul_comm, tr_smul]
  have hcont : Continuous fun s => tr (ρ₀.op * Y s) := by
    simp only [← htr]
    exact (ContinuousLinearMap.continuous _).comp hYc
  have h5 : ∫ s in (0 : ℝ)..t,
      -responseFunction ħ H₀ ρ₀ (B : H →L[ℂ] H) (V s : H →L[ℂ] H) (t - s)
      = (tr (ρ₀.op * ∫ s in (0 : ℝ)..t, Y s)).re := by
    simp only [← h4, h3]
    exact Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable _ _)
  have h6 : (tr (ρ t * (B : H →L[ℂ] H))).re - ρ₀.expectation (B : H →L[ℂ] H)
      - ∫ s in (0 : ℝ)..t,
        -responseFunction ħ H₀ ρ₀ (B : H →L[ℂ] H) (V s : H →L[ℂ] H) (t - s)
      = (tr (ρ₀.op * (star W * C * W - C - ∫ s in (0 : ℝ)..t, Y s))).re := by
    rw [h5, DensityOperator.expectation, h1, ← h2, mul_sub, mul_sub]
    simp [tr]
  rw [h6]
  refine (Complex.abs_re_le_norm _).trans ((norm_tr_densityOperator_mul_le _ _).trans ?_)
  refine (norm_conj_interaction_sub_first_order_le hV hħ C ht).trans (le_of_eq ?_)
  rw [hC, norm_freeEvolution]

/-! ### Kubo's formula -/

omit hV
variable {A : Observable H} {f : ℝ → ℝ}

/-- The perturbation `-ε f(t) A` of a force `ε f(t)` that couples to `A`. -/
noncomputable def forcePerturbation (A : Observable H) (f : ℝ → ℝ) (ε t : ℝ) : Observable H :=
  (-(ε * f t)) • A

/-- The driven Hamiltonian `H(t) = H₀ - ε f(t) A`. -/
noncomputable def drivenHamiltonian (H₀ A : Observable H) (f : ℝ → ℝ) (ε t : ℝ) : Observable H :=
  H₀ + forcePerturbation A f ε t

omit [FiniteDimensional ℂ H] in
theorem continuous_forcePerturbation (hf : Continuous f) (ε : ℝ) :
    Continuous fun t => (forcePerturbation A f ε t : H →L[ℂ] H) := by
  simp only [forcePerturbation, selfAdjoint.val_smul]
  exact (continuous_const.mul hf).neg.smul continuous_const

omit [FiniteDimensional ℂ H] in
theorem responseFunction_smul_right (ρ : DensityOperator H) (B X : H →L[ℂ] H) (c t : ℝ) :
    responseFunction ħ H₀ ρ B (c • X) t = c * responseFunction ħ H₀ ρ B X t := by
  rw [responseFunction, responseFunction, ← Complex.re_ofReal_mul]
  congr 1
  have h : ⁅freeEvolution ħ H₀ t B, c • X⁆ = (c : ℂ) • ⁅freeEvolution ħ H₀ t B, X⁆ := by
    rw [Ring.lie_def, Ring.lie_def, Complex.coe_smul, mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [h, mul_smul_comm, tr_smul]
  ring

omit [FiniteDimensional ℂ H] in
theorem responseFunction_add_right (ρ : DensityOperator H) (B X Y : H →L[ℂ] H) (t : ℝ) :
    responseFunction ħ H₀ ρ B (X + Y) t
      = responseFunction ħ H₀ ρ B X t + responseFunction ħ H₀ ρ B Y t := by
  rw [responseFunction, responseFunction, responseFunction, ← Complex.add_re, ← mul_add]
  congr 2
  have h : ⁅freeEvolution ħ H₀ t B, X + Y⁆
      = ⁅freeEvolution ħ H₀ t B, X⁆ + ⁅freeEvolution ħ H₀ t B, Y⁆ := by
    simp only [Ring.lie_def, mul_add, add_mul]
    abel
  rw [h]
  simp [tr, mul_add]

/-- **Kubo's formula with an explicit error**:
`|⟨B⟩(t) - ⟨B⟩ - ε ∫₀ᵗ χ_BA(t - s) f(s) ds| ≤ 2 ‖B‖ ‖A‖² (∫₀ᵗ |f|)² ε² / ħ²`. -/
theorem kubo_estimate {ρ₀ : DensityOperator H} (hρ₀ : Commute ρ₀.op (H₀ : H →L[ℂ] H))
    (hf : Continuous f) {ε : ℝ} {ρ : ℝ → H →L[ℂ] H}
    (hρ : IsVonNeumannEvolution ħ (drivenHamiltonian H₀ A f ε) ρ) (h0 : ρ 0 = ρ₀.op)
    (B : Observable H) {t : ℝ} (ht : 0 ≤ t) :
    |(tr (ρ t * (B : H →L[ℂ] H))).re - ρ₀.expectation (B : H →L[ℂ] H)
        - ε * ∫ s in (0 : ℝ)..t,
          responseFunction ħ H₀ ρ₀ (B : H →L[ℂ] H) (A : H →L[ℂ] H) (t - s) * f s|
      ≤ 2 * ‖(B : H →L[ℂ] H)‖ * ‖(A : H →L[ℂ] H)‖ ^ 2 * (∫ s in (0 : ℝ)..t, |f s|) ^ 2
        / ħ ^ 2 * ε ^ 2 := by
  have h := abs_expectation_sub_le (continuous_forcePerturbation hf ε) hρ₀ hρ h0 B ht
  have h1 : ∫ s in (0 : ℝ)..t, -responseFunction ħ H₀ ρ₀ (B : H →L[ℂ] H)
        (forcePerturbation A f ε s : H →L[ℂ] H) (t - s)
      = ε * ∫ s in (0 : ℝ)..t,
        responseFunction ħ H₀ ρ₀ (B : H →L[ℂ] H) (A : H →L[ℂ] H) (t - s) * f s := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun s _ => ?_
    simp only [forcePerturbation, selfAdjoint.val_smul, responseFunction_smul_right]
    ring
  have h2 : ∫ s in (0 : ℝ)..t, ‖(forcePerturbation A f ε s : H →L[ℂ] H)‖
      = |ε| * ‖(A : H →L[ℂ] H)‖ * ∫ s in (0 : ℝ)..t, |f s| := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun s _ => ?_
    simp only [forcePerturbation, selfAdjoint.val_smul, norm_smul, norm_neg, Real.norm_eq_abs,
      abs_mul]
    ring
  rw [h1, h2] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, sq_abs]
  ring

/-- **Kubo's formula**: along the exact solutions of the driven system, the derivative of
`⟨B⟩(t)` with respect to the strength `ε` of the force, at `ε = 0`, is
`∫₀ᵗ χ_BA(t - s) f(s) ds`. -/
theorem hasDerivAt_expectation_kubo {ρ₀ : DensityOperator H}
    (hρ₀ : Commute ρ₀.op (H₀ : H →L[ℂ] H)) (hf : Continuous f) {ρ : ℝ → ℝ → H →L[ℂ] H}
    (hρ : ∀ ε, IsVonNeumannEvolution ħ (drivenHamiltonian H₀ A f ε) (ρ ε))
    (h0 : ∀ ε, ρ ε 0 = ρ₀.op) (B : Observable H) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun ε => (tr (ρ ε t * (B : H →L[ℂ] H))).re)
      (∫ s in (0 : ℝ)..t,
        responseFunction ħ H₀ ρ₀ (B : H →L[ℂ] H) (A : H →L[ℂ] H) (t - s) * f s) 0 := by
  set L := ∫ s in (0 : ℝ)..t,
    responseFunction ħ H₀ ρ₀ (B : H →L[ℂ] H) (A : H →L[ℂ] H) (t - s) * f s
  set K := 2 * ‖(B : H →L[ℂ] H)‖ * ‖(A : H →L[ℂ] H)‖ ^ 2 * (∫ s in (0 : ℝ)..t, |f s|) ^ 2
    / ħ ^ 2
  have h := fun ε => kubo_estimate hρ₀ hf (hρ ε) (h0 ε) B ht
  have hzero : (tr (ρ 0 t * (B : H →L[ℂ] H))).re = ρ₀.expectation (B : H →L[ℂ] H) := by
    have := h 0
    rw [zero_mul, sub_zero, zero_pow two_ne_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at this
    exact this
  refine hasDerivAt_of_abs_sub_le_sq (K := K) fun ε => ?_
  rw [hzero]
  exact h ε

end PhysicsMath.StatisticalMechanics.LinearResponse

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import PhysicsMath.QuantumMechanics.Foundations.NormConservation
public import PhysicsMath.QuantumMechanics.OpenSystems.Zeno

/-!
# No decay is exactly exponential at short times

For a bounded Hamiltonian `H` every solution of the Schrödinger equation is
`ψ(t) = e^{-itH/ħ} ψ(0)`, and the probability to find the initial state again is
`|⟨ψ(0), ψ(t)⟩|² ≥ 1 - (‖H‖ t/ħ)²`. It starts with the slope `0`, so it is not `e^{-γt}` with
`γ > 0` on any interval `[0, τ]`: exponential decay, as in `WeakCoupling.lean`, is a limit.

The probability is the one of `OpenSystems/Zeno.lean`, `survivalProbability`, for `K = H/ħ`.

## Physical assumptions
The Schrödinger equation.

## Main results
- `exists_isSchrodingerEvolution`, `eq_propagator`: existence and the form of all solutions
- `one_sub_sq_le_norm_inner_sq`: **`1 - (‖H‖ t/ħ)² ≤ |⟨ψ(0), ψ(t)⟩|²`**
- `norm_inner_sq_eq_survivalProbability`
- `not_exponential_decay`

## References
- B. Misra, E. C. G. Sudarshan, J. Math. Phys. 18, 756 (1977)
-/

@[expose] public section

open Real Set
open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.DecayingStates

open Foundations OpenSystems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ħ : ℝ} {Ham : Observable H} {ψ : ℝ → H}

/-- **Solutions of the Schrödinger equation exist**: `e^{-itH/ħ} ψ₀`. -/
theorem isSchrodingerEvolution_propagator (hħ : 0 < ħ) (Ham : Observable H) (ψ₀ : H) :
    IsSchrodingerEvolution ħ Ham
      (fun t => (propagator (ħ⁻¹ • Ham) t : H →L[ℂ] H) ψ₀) := by
  have hd : ∀ t, HasDerivAt (fun t => (propagator (ħ⁻¹ • Ham) t : H →L[ℂ] H) ψ₀)
      ((-Complex.I • ((ħ⁻¹ • Ham : Observable H) : H →L[ℂ] H))
        ((propagator (ħ⁻¹ • Ham) t : H →L[ℂ] H) ψ₀)) t := fun t =>
    ((ContinuousLinearMap.apply ℂ H ψ₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_propagator (ħ⁻¹ • Ham) t)
  refine ⟨hħ, fun t => (hd t).differentiableAt, fun t => ?_⟩
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
  rw [(hd t).deriv, _root_.smul_apply, selfAdjoint.val_smul, _root_.smul_apply,
    ← Complex.coe_smul, smul_smul, smul_smul]
  have hc : Complex.I * ħ * -Complex.I * (ħ⁻¹ : ℝ) = 1 := by
    rw [Complex.ofReal_inv]
    field_simp
    rw [Complex.I_sq, neg_neg]
  rw [hc, one_smul]

theorem exists_isSchrodingerEvolution (hħ : 0 < ħ) (Ham : Observable H) (ψ₀ : H) :
    ∃ ψ : ℝ → H, IsSchrodingerEvolution ħ Ham ψ ∧ ψ 0 = ψ₀ := by
  refine ⟨_, isSchrodingerEvolution_propagator hħ Ham ψ₀, ?_⟩
  rw [coe_propagator, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]

/-- **Every solution is `e^{-itH/ħ} ψ(0)`.** -/
theorem eq_propagator (h : IsSchrodingerEvolution ħ Ham ψ) (t : ℝ) :
    ψ t = (propagator (ħ⁻¹ • Ham) t : H →L[ℂ] H) (ψ 0) := by
  have h' := isSchrodingerEvolution_propagator h.hbar_pos Ham (ψ 0)
  have hsub : IsSchrodingerEvolution ħ Ham
      (fun t => ψ t - (propagator (ħ⁻¹ • Ham) t : H →L[ℂ] H) (ψ 0)) := by
    refine ⟨h.hbar_pos, h.differentiable.sub h'.differentiable, fun s => ?_⟩
    rw [deriv_fun_sub (h.differentiable s) (h'.differentiable s), smul_sub, h.schrodinger,
      h'.schrodinger, map_sub]
  have h0 : (propagator (ħ⁻¹ • Ham) 0 : H →L[ℂ] H) = 1 := by
    rw [coe_propagator, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
  have := hsub.norm_eq t 0
  rwa [h0, one_apply_eq_self, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at this

/-- The state moves away from the initial one at most with the speed `‖H‖ ‖ψ‖ / ħ`. -/
theorem norm_sub_initial_le (h : IsSchrodingerEvolution ħ Ham ψ) (t : ℝ) :
    ‖ψ t - ψ 0‖ ≤ ‖(Ham : H →L[ℂ] H)‖ * ‖ψ 0‖ / ħ * |t| := by
  have hħ := h.hbar_pos
  have hbound : ∀ s, ‖deriv ψ s‖ ≤ ‖(Ham : H →L[ℂ] H)‖ * ‖ψ 0‖ / ħ := by
    intro s
    have h1 := congrArg norm (h.schrodinger s)
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hħ.le] at h1
    rw [le_div_iff₀ hħ, mul_comm, h1, h.norm_eq 0 s]
    exact (Ham : H →L[ℂ] H).le_opNorm _
  have := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (f := ψ)
    (fun s _ => h.differentiable s) (fun s _ => hbound s) convex_univ (mem_univ 0) (mem_univ t)
  rwa [sub_zero, Real.norm_eq_abs] at this

/-- **The survival probability is `1 - O(t²)`**: for a normalized state,
`1 - (‖H‖ t/ħ)² ≤ |⟨ψ(0), ψ(t)⟩|² ≤ 1`. -/
theorem one_sub_sq_le_norm_inner_sq (h : IsSchrodingerEvolution ħ Ham ψ) (h0 : ‖ψ 0‖ = 1)
    (t : ℝ) :
    1 - (‖(Ham : H →L[ℂ] H)‖ / ħ * t) ^ 2 ≤ ‖⟪ψ 0, ψ t⟫_ℂ‖ ^ 2
      ∧ ‖⟪ψ 0, ψ t⟫_ℂ‖ ^ 2 ≤ 1 := by
  have ht : ‖ψ t‖ = 1 := (h.norm_eq t 0).trans h0
  constructor
  swap
  · have := norm_inner_le_norm (𝕜 := ℂ) (ψ 0) (ψ t)
    rw [h0, ht, one_mul] at this
    exact pow_le_one₀ (norm_nonneg _) this
  set d := ‖ψ t - ψ 0‖ with hd
  have hre : (⟪ψ 0, ψ t⟫_ℂ).re = 1 - d ^ 2 / 2 := by
    have h1 := @norm_sub_sq ℂ _ _ _ _ (ψ t) (ψ 0)
    rw [ht, h0, inner_re_symm, RCLike.re_to_complex, ← hd] at h1
    linarith
  have hdle : d ≤ ‖(Ham : H →L[ℂ] H)‖ / ħ * |t| := by
    have := norm_sub_initial_le h t
    rwa [h0, mul_one] at this
  have hsq : d ^ 2 ≤ (‖(Ham : H →L[ℂ] H)‖ / ħ * t) ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hdle 2
    rwa [mul_pow, sq_abs, ← mul_pow] at this
  have h2 : (⟪ψ 0, ψ t⟫_ℂ).re ^ 2 ≤ ‖⟪ψ 0, ψ t⟫_ℂ‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  rw [hre] at h2
  nlinarith [sq_nonneg (d ^ 2)]

/-- The probability is the survival probability of `OpenSystems/Zeno.lean` for `K = H/ħ`. -/
theorem norm_inner_sq_eq_survivalProbability (h : IsSchrodingerEvolution ħ Ham ψ)
    (h0 : ‖ψ 0‖ = 1) (t : ℝ) :
    ‖⟪ψ 0, ψ t⟫_ℂ‖ ^ 2 = survivalProbability (ħ⁻¹ • Ham) (h.state h0 0) t := by
  rw [eq_propagator h t]
  rfl

/-- **No decay is exactly exponential**: the survival probability is not `e^{-γt}` with `γ > 0` on
any interval `[0, τ]`. -/
theorem not_exponential_decay (h : IsSchrodingerEvolution ħ Ham ψ) (h0 : ‖ψ 0‖ = 1) {γ τ : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) :
    ¬ ∀ t ∈ Icc 0 τ, ‖⟪ψ 0, ψ t⟫_ℂ‖ ^ 2 = exp (-(γ * t)) := by
  intro hexp
  set C := ‖(Ham : H →L[ℂ] H)‖ / ħ with hC
  set D := C ^ 2 * (1 + γ) + 1 with hD
  have hD0 : 0 < D := by positivity
  set t := min τ (min 1 (γ / (2 * D))) with ht
  have ht0 : 0 < t := lt_min hτ (lt_min one_pos (by positivity))
  have ht1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have htD : t * (2 * D) ≤ γ := (le_div_iff₀ (by positivity)).1
    ((min_le_right _ _).trans (min_le_right _ _))
  have h1 := (one_sub_sq_le_norm_inner_sq h h0 t).1
  rw [hexp t ⟨ht0.le, min_le_left _ _⟩, ← hC] at h1
  have h2 : exp (-(γ * t)) * (1 + γ * t) ≤ 1 := by
    have := add_one_le_exp (γ * t)
    rw [exp_neg, inv_mul_le_one₀ (exp_pos _)]
    linarith
  have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 + γ * t)
  have h4 : C ^ 2 * (1 + γ * t) ≤ D := by
    have : γ * t ≤ γ := mul_le_of_le_one_right hγ.le ht1
    have := mul_le_mul_of_nonneg_left (add_le_add_right this 1) (sq_nonneg C)
    linarith
  have h5 : t * (γ - t * D) ≤ 0 := by
    have := mul_le_mul_of_nonneg_left h4 (sq_nonneg t)
    nlinarith
  have h6 : 0 < γ - t * D := by linarith
  exact absurd h5 (not_le.2 (mul_pos ht0 h6))

end PhysicsMath.QuantumMechanics.DecayingStates

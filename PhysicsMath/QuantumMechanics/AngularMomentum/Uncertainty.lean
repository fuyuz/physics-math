module

public import PhysicsMath.QuantumMechanics.AngularMomentum.Spectrum
public import PhysicsMath.QuantumMechanics.Foundations.Uncertainty

/-!
# Uncertainty of the components of angular momentum

The components do not commute, so they cannot all have sharp values, except in a state with
`J² = 0`.

## Main results
- `Triple.uncertainty`: `Δ J₁ Δ J₂ ≥ (ħ/2) |⟨J₃⟩|`, and cyclically
- `Triple.sharp_iff`: all three components are sharp in `ψ` exactly if `J² ψ = 0`
- `Triple.not_sharp`: no state with `j ≠ 0` has sharp values of all three components

The sharp values are `0` then.

## Not covered
Infinite-dimensional systems, unbounded components such as orbital angular momentum, and
statistical (mixed) states.

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §1.4, §3.5
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.AngularMomentum.Triple

open Foundations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ħ : ℝ} (A : Triple ħ H)

/-- The three commutation relations in one formula, with indices modulo `3`. -/
theorem comm_cyclic (k : Fin 3) :
    ⁅A.J k, A.J (k + 1)⁆ = (Complex.I * ħ) • A.J (k + 2) := by
  fin_cases k
  · exact A.comm₁₂
  · exact A.comm₂₃
  · exact A.comm₃₁

/-- **Uncertainty relation** `Δ J_k Δ J_{k+1} ≥ (ħ/2) |⟨J_{k+2}⟩|`; for `k = 0` this is
`Δ J₁ Δ J₂ ≥ (ħ/2) |⟨J₃⟩|`. -/
theorem uncertainty (ψ : State H) (k : Fin 3) :
    ħ / 2 * |expectation (A.J (k + 2)) ψ.vec|
      ≤ √(variance (A.J k) ψ.vec) * √(variance (A.J (k + 1)) ψ.vec) := by
  have h := robertson_uncertainty (A.obs k) (A.obs (k + 1)) ψ
  have hc : ‖⟪ψ.vec, ⁅A.J k, A.J (k + 1)⁆ ψ.vec⟫_ℂ‖ = ħ * |expectation (A.J (k + 2)) ψ.vec| := by
    rw [A.comm_cyclic, smul_apply, inner_smul_right, inner_apply_eq_expectation (A.obs (k + 2)),
      norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos A.hbar_pos]
  change (‖⟪ψ.vec, ⁅A.J k, A.J (k + 1)⁆ ψ.vec⟫_ℂ‖ / 2) ^ 2
    ≤ variance (A.J k) ψ.vec * variance (A.J (k + 1)) ψ.vec at h
  rw [hc] at h
  rw [← Real.sqrt_mul (variance_nonneg _ _), div_mul_eq_mul_div]
  refine Real.le_sqrt_of_sq_le h

/-- If `J² v = 0`, every component annihilates `v`. -/
theorem J_apply_eq_zero_of_sq_apply {v : H} (h : A.sq v = 0) (k : Fin 3) : A.J k v = 0 := by
  have key : ∀ k, ⟪v, A.J k (A.J k v)⟫_ℂ = ((‖A.J k v‖ ^ 2 : ℝ) : ℂ) := fun k => by
    rw [← A.inner_J, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h0 := congrArg (fun u => ⟪v, u⟫_ℂ) h
  simp only [sq, add_apply, mul_apply_eq_comp, inner_add_right, key, inner_zero_right] at h0
  have h1 : ‖A.J 0 v‖ ^ 2 + ‖A.J 1 v‖ ^ 2 + ‖A.J 2 v‖ ^ 2 = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_zero]
    exact h0
  refine norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ?_)
  have := sq_nonneg ‖A.J 0 v‖
  have := sq_nonneg ‖A.J 1 v‖
  have := sq_nonneg ‖A.J 2 v‖
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- **All three components are sharp exactly on the states with `J² = 0`.** -/
theorem sharp_iff (ψ : State H) : (∀ k, variance (A.J k) ψ.vec = 0) ↔ A.sq ψ.vec = 0 := by
  constructor
  · intro h
    have heig : ∀ k, A.J k ψ.vec = (expectation (A.J k) ψ.vec : ℂ) • ψ.vec := fun k => by
      have := h k
      rwa [variance, pow_eq_zero_iff two_ne_zero, norm_eq_zero, sub_eq_zero] at this
    have hzero : ∀ k, A.J k ψ.vec = 0 := by
      have h2 : ∀ k, A.J (k + 2) ψ.vec = 0 := fun k => by
        have h3 := DFunLike.congr_fun (A.comm_cyclic k) ψ.vec
        rw [Ring.lie_def, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, smul_apply,
          heig (k + 1), heig k, map_smul, map_smul, heig k, heig (k + 1), smul_comm,
          sub_self] at h3
        exact (smul_eq_zero.mp h3.symm).resolve_left
          (mul_ne_zero Complex.I_ne_zero A.hbar_ne_zero)
      intro k
      have := h2 (k + 1)
      have e : ∀ i : Fin 3, i + 1 + 2 = i := by decide
      rwa [e k] at this
    simp only [sq, add_apply, mul_apply_eq_comp, hzero, map_zero, add_zero]
  · intro h k
    have h0 := A.J_apply_eq_zero_of_sq_apply h k
    rw [variance, expectation, h0, inner_zero_right, Complex.zero_re, Complex.ofReal_zero,
      zero_smul, sub_zero, norm_zero, zero_pow two_ne_zero]

/-- **No state with `j ≠ 0` has sharp values of all three components.** -/
theorem not_sharp {n : ℕ} (hn : n ≠ 0) (ψ : State H) (h : A.sq ψ.vec = casimir ħ n • ψ.vec) :
    ¬ ∀ k, variance (A.J k) ψ.vec = 0 := by
  intro hs
  rw [(A.sharp_iff ψ).mp hs] at h
  have hψ : ψ.vec ≠ 0 := fun h0 => by
    have := ψ.norm_vec
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hc : casimir ħ n ≠ 0 := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hħ := A.hbar_pos
    rw [casimir, Complex.ofReal_ne_zero]
    positivity
  exact (smul_ne_zero hc hψ) h.symm

end PhysicsMath.QuantumMechanics.AngularMomentum.Triple

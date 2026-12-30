module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Flat functions

A smooth function that is `o(xⁿ)` at `0` for every `n` has all derivatives zero there. Pure
analysis; no physical assumption is used.

## Main results
- `iteratedDeriv_eq_zero_of_forall_isLittleO`
- `expNegInvGlue_sq_isLittleO`: `e^{-c/x²}` is `o(xⁿ)`
-/

@[expose] public section

open Real Set Filter Asymptotics
open scoped Topology ContDiff Nat

namespace PhysicsMath.Mathematics

/-- A smooth function that is `o(xⁿ)` at `0` for every `n` has all derivatives zero there. -/
theorem iteratedDeriv_eq_zero_of_forall_isLittleO {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (ho : ∀ n : ℕ, f =o[𝓝 0] fun x => x ^ n) (n : ℕ) : iteratedDeriv n f 0 = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have ht := taylor_isLittleO_univ (f := f) (x₀ := 0) (n := n)
      (hf.of_le (by exact_mod_cast le_top))
    have hp : ∀ x, taylorWithinEval f n univ 0 x
        = (n ! : ℝ)⁻¹ * iteratedDeriv n f 0 * x ^ n := fun x => by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => by
        rw [iteratedDerivWithin_univ, ih k (Finset.mem_range.1 hk), smul_zero], zero_add,
        iteratedDerivWithin_univ, sub_zero, smul_eq_mul]
      ring
    simp only [hp, sub_zero] at ht
    have h : (fun x : ℝ => (n ! : ℝ)⁻¹ * iteratedDeriv n f 0 * x ^ n) =o[𝓝 0] fun x => x ^ n :=
      ((ho n).sub ht).congr_left fun x => by ring
    by_contra h0
    have hc : (n ! : ℝ)⁻¹ * iteratedDeriv n f 0 ≠ 0 :=
      mul_ne_zero (inv_ne_zero (by positivity)) h0
    have h1 := (isLittleO_const_mul_left_iff hc).1 h
    have h2 : ∃ᶠ x : ℝ in 𝓝 0, x ^ n ≠ 0 :=
      (frequently_nhdsWithin_iff.1 (Eventually.frequently
        (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ∈ ({0}ᶜ : Set ℝ)))).mono
        fun x hx => pow_ne_zero n hx.1
    exact isLittleO_irrefl h2 h1

/-- `x ↦ e^{-c/x²}`, extended by `0`, is `o(xⁿ)` for every `n`. -/
theorem expNegInvGlue_sq_isLittleO {c : ℝ} (hc : 0 < c) (n : ℕ) :
    (fun x : ℝ => expNegInvGlue (x ^ 2 / c)) =o[𝓝 0] fun x => x ^ n := by
  have h : (fun x : ℝ => expNegInvGlue (x ^ 2 / c)) =o[𝓝 0] fun x => x ^ (2 * (n + 1)) := by
    refine (isLittleO_iff_tendsto fun x hx => ?_).2 ?_
    · rw [pow_eq_zero_iff (by omega)] at hx
      simp [hx]
    have hg : Tendsto (fun x : ℝ => x ^ 2 / c) (𝓝 0) (𝓝 0) := by
      have : Continuous fun x : ℝ => x ^ 2 / c := by fun_prop
      simpa using this.tendsto 0
    have h := ((expNegInvGlue.tendsto_polynomial_inv_mul_zero
      (Polynomial.X ^ (n + 1))).comp hg).div_const (c ^ (n + 1))
    rw [zero_div] at h
    refine h.congr fun x => ?_
    have := hc.ne'
    simp only [Function.comp_apply, Polynomial.eval_pow, Polynomial.eval_X, inv_div]
    rw [pow_mul, div_pow]
    field_simp
  exact h.trans (isLittleO_pow_pow (by omega))

end PhysicsMath.Mathematics

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PhysicsMath.Mathematics.PolynomialWinding
public import PhysicsMath.Mathematics.SwappedComposition

/-!
# The isostatic chain of Kane and Lubensky: one zero mode at one end

A chain of `N` degrees of freedom with `N - 1` bars, in which the bar `n` changes its length by
`(C u) n = q₁ u n - q₂ u (n+1)`, has by Maxwell's count one more degree of freedom than
constraints. Its zero mode `u n = (q₁/q₂)ⁿ` sits at the left end if `|q₁| < |q₂|` and at the right
end if `|q₂| < |q₁|`. In the bulk the frequencies (with unit masses and springs) are
`|q₁ - q₂ e^{ik}|`; they have the gap `||q₁| - |q₂||`, and the winding number of
`q₁ - q₂ e^{ik}` says at which end the mode is.

The chain of rotors of `RotorChain.lean` is an example with `q₁ = a + 2r sin θ` and
`q₂ = a - 2r sin θ`.

## Physical assumptions
The chain is an input: small displacements, one degree of freedom per cell, stiff bars. The
frequencies are those of the same chain with springs and masses one in place of stiff bars.

## Main definitions
- `chainMap q₁ q₂ N`: the compatibility map of the finite chain
- `bulkMap q₁ q₂`, `bulkTranspose q₁ q₂`: the maps of the infinite chain

## Main results
- `mem_ker_chainMap_iff`, `finrank_ker_chainMap`: exactly one zero mode
- `strictAnti_abs_of_abs_lt`, `strictMono_abs_of_abs_gt`: at which end it is
- `bulkTranspose_bulkMap_blochWave`, `isLeast_frequencies`: the gap
- `loopWinding_chain_of_abs_lt`, `loopWinding_chain_of_abs_gt`: the winding number

The maps `Cᵀ C` of the displacements and `C Cᵀ` of the tensions have the same nonzero
eigenvalues (`Mathematics.hasEigenvalue_comp_comm`).

## Not covered
Two- and three-dimensional isostatic lattices and their topological polarization.

## References
- C. L. Kane, T. C. Lubensky, *Topological boundary modes in isostatic lattices*,
  Nat. Phys. **10**, 39 (2014)
-/

@[expose] public section

open Module Complex PhysicsMath.Mathematics
open scoped Real

namespace PhysicsMath.Elasticity.TopologicalFrames

variable {q₁ q₂ : ℝ} {N : ℕ}

/-- The compatibility map of the chain of `N + 1` degrees of freedom and `N` bars. -/
def chainMap (q₁ q₂ : ℝ) (N : ℕ) : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun u n := q₁ * u n.castSucc - q₂ * u n.succ
  map_add' u v := by
    ext n
    simp only [Pi.add_apply]
    ring
  map_smul' c u := by
    ext n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- **The zero modes of the chain** are the multiples of `(q₁/q₂)ⁿ`. -/
theorem mem_ker_chainMap_iff (h₂ : q₂ ≠ 0) (u : Fin (N + 1) → ℝ) :
    u ∈ LinearMap.ker (chainMap q₁ q₂ N) ↔ ∀ n : Fin (N + 1), u n = u 0 * (q₁ / q₂) ^ (n : ℕ) := by
  have step : chainMap q₁ q₂ N u = 0 ↔ ∀ n : Fin N, u n.succ = q₁ / q₂ * u n.castSucc := by
    rw [funext_iff]
    refine forall_congr' fun n => ?_
    change q₁ * u n.castSucc - q₂ * u n.succ = 0 ↔ _
    rw [sub_eq_zero, div_mul_eq_mul_div, eq_div_iff h₂, mul_comm (u n.succ), eq_comm]
  rw [LinearMap.mem_ker, step]
  constructor
  · intro h n
    induction n using Fin.induction with
    | zero => simp
    | succ n ih =>
      rw [h, ih, Fin.val_succ, Fin.val_castSucc, pow_succ']
      ring
  · intro h n
    rw [h n.succ, h n.castSucc, Fin.val_succ, Fin.val_castSucc, pow_succ']
    ring

/-- **The finite chain has exactly one zero mode.** -/
theorem finrank_ker_chainMap (h₂ : q₂ ≠ 0) : finrank ℝ (LinearMap.ker (chainMap q₁ q₂ N)) = 1 := by
  set m : Fin (N + 1) → ℝ := fun n => (q₁ / q₂) ^ (n : ℕ) with hm
  have e : LinearMap.ker (chainMap q₁ q₂ N) = ℝ ∙ m := by
    ext u
    rw [mem_ker_chainMap_iff h₂, Submodule.mem_span_singleton]
    constructor
    · exact fun h => ⟨u 0, funext fun n => (h n).symm⟩
    · rintro ⟨c, rfl⟩ n
      simp [hm]
  rw [e, finrank_span_singleton]
  intro h
  simpa [hm] using congrFun h 0

private theorem abs_mode (h₂ : q₂ ≠ 0) {u : Fin (N + 1) → ℝ}
    (hu : u ∈ LinearMap.ker (chainMap q₁ q₂ N)) (hu0 : u ≠ 0) :
    0 < |u 0| ∧ ∀ n : Fin (N + 1), |u n| = |u 0| * (|q₁| / |q₂|) ^ (n : ℕ) := by
  have h := (mem_ker_chainMap_iff h₂ u).1 hu
  refine ⟨abs_pos.2 fun h0 => hu0 (funext fun n => by rw [h n, h0, zero_mul, Pi.zero_apply]),
    fun n => ?_⟩
  rw [h n, abs_mul, abs_pow, abs_div]

/-- **For `|q₁| < |q₂|` the zero mode sits at the left end**: its amplitude decreases from each
site to the next. -/
theorem strictAnti_abs_of_abs_lt (h₁ : q₁ ≠ 0) (h : |q₁| < |q₂|) {u : Fin (N + 1) → ℝ}
    (hu : u ∈ LinearMap.ker (chainMap q₁ q₂ N)) (hu0 : u ≠ 0) : StrictAnti fun n => |u n| := by
  have h2 : 0 < |q₂| := (abs_nonneg _).trans_lt h
  obtain ⟨h0, hm⟩ := abs_mode (abs_pos.1 h2) hu hu0
  intro i j hij
  dsimp only
  rw [hm i, hm j]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ (div_pos (abs_pos.2 h₁) h2)
    ((div_lt_one h2).2 h) hij) h0

/-- **For `|q₂| < |q₁|` the zero mode sits at the right end.** -/
theorem strictMono_abs_of_abs_gt (h₂ : q₂ ≠ 0) (h : |q₂| < |q₁|) {u : Fin (N + 1) → ℝ}
    (hu : u ∈ LinearMap.ker (chainMap q₁ q₂ N)) (hu0 : u ≠ 0) : StrictMono fun n => |u n| := by
  obtain ⟨h0, hm⟩ := abs_mode h₂ hu hu0
  intro i j hij
  dsimp only
  rw [hm i, hm j]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ ((one_lt_div (abs_pos.2 h₂)).2 h) hij) h0

/-! ### The bulk -/

/-- The compatibility map of the infinite chain. -/
def bulkMap (q₁ q₂ : ℝ) (u : ℤ → ℂ) (n : ℤ) : ℂ := q₁ * u n - q₂ * u (n + 1)

/-- The transpose of the compatibility map of the infinite chain: the forces from the
tensions. -/
def bulkTranspose (q₁ q₂ : ℝ) (t : ℤ → ℂ) (n : ℤ) : ℂ := q₁ * t n - q₂ * t (n - 1)

/-- **The frequencies of the bulk**: on the wave `e^{ikn}` the map `Cᵀ C` multiplies by
`|q₁ - q₂ e^{ik}|²`. -/
theorem bulkTranspose_bulkMap_blochWave (q₁ q₂ k : ℝ) (n : ℤ) :
    bulkTranspose q₁ q₂ (bulkMap q₁ q₂ fun m => exp (k * m * I)) n
      = (‖(q₁ : ℂ) - q₂ * exp (k * I)‖ : ℂ) ^ 2 * exp (k * n * I) := by
  have hp : exp (k * ((n + 1 : ℤ) : ℂ) * I) = exp (k * n * I) * exp (k * I) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  have hm : exp (k * ((n - 1 : ℤ) : ℂ) * I) = exp (k * n * I) * (starRingEnd ℂ) (exp (k * I)) := by
    rw [← exp_conj, ← exp_add]
    congr 1
    rw [map_mul, conj_ofReal, conj_I]
    push_cast
    ring
  have hu : exp (k * I) * (starRingEnd ℂ) (exp (k * I)) = 1 := by
    rw [mul_conj', norm_exp_ofReal_mul_I]
    norm_num
  rw [← mul_conj', map_sub, map_mul, conj_ofReal, conj_ofReal]
  simp only [bulkTranspose, bulkMap, sub_add_cancel, hp, hm]
  linear_combination (-(q₂ : ℂ) ^ 2 * exp (k * n * I)) * hu

/-- **The gap of the bulk**: the smallest frequency is `||q₁| - |q₂||`. -/
theorem isLeast_frequencies (q₁ q₂ : ℝ) :
    IsLeast (Set.range fun k : ℝ => ‖(q₁ : ℂ) - q₂ * exp (k * I)‖) |(|q₁| - |q₂|)| := by
  constructor
  · have h : ∀ x : ℝ, ‖(q₁ : ℂ) - x‖ = |q₁ - x| := fun x => by
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
    have value : |(|q₁| - |q₂|)| = |q₁ - q₂| ∨ |(|q₁| - |q₂|)| = |q₁ + q₂| := by
      rcases abs_cases q₁ with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        rcases abs_cases q₂ with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2]
      · exact .inl rfl
      · exact .inr (by rw [sub_neg_eq_add])
      · exact .inr (by rw [← abs_neg]; ring_nf)
      · exact .inl (by rw [← abs_neg]; ring_nf)
    rcases value with v | v
    · refine ⟨0, ?_⟩
      simp only [ofReal_zero, zero_mul, exp_zero, mul_one, h, v]
    · refine ⟨π, ?_⟩
      simp only [exp_pi_mul_I, mul_neg, mul_one, ← ofReal_neg, h, v, sub_neg_eq_add]
  · rintro _ ⟨k, rfl⟩
    have h := abs_norm_sub_norm_le (q₁ : ℂ) (q₂ * exp (k * I))
    rwa [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs] at h

private theorem loopWinding_chain (h₂ : q₂ ≠ 0) (h : |q₁| ≠ |q₂|) :
    loopWinding (fun k : ℝ => (q₁ : ℂ) - q₂ * exp (k * I)) = if |q₁| < |q₂| then 1 else 0 := by
  have h2 : (q₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₂
  have hn : ‖(q₁ : ℂ) / q₂‖ = |q₁| / |q₂| := by
    rw [norm_div, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := loopWinding_expI_sub (a := (q₁ : ℂ) / q₂) fun h1 => by
    rw [hn, div_eq_one_iff_eq (abs_ne_zero.2 h₂)] at h1
    exact h h1
  have e : (fun k : ℝ => (q₁ : ℂ) - q₂ * exp (k * I))
      = fun k : ℝ => (-(q₂ : ℂ)) * (exp (k * I) - q₁ / q₂) := by
    funext k
    rw [mul_sub, neg_mul, neg_mul, mul_div_cancel₀ _ h2]
    ring
  have hc : IsLoop fun _ : ℝ => -(q₂ : ℂ) :=
    ⟨continuous_const, fun _ => rfl, fun _ => neg_ne_zero.2 h2⟩
  rw [e, loopWinding_mul hc h1.1, loopWinding_const (neg_ne_zero.2 h2), h1.2, hn, zero_add]
  simp only [div_lt_one (abs_pos.2 h₂)]

/-- **The winding number is one** if the zero mode is at the left end. -/
theorem loopWinding_chain_of_abs_lt (h : |q₁| < |q₂|) :
    loopWinding (fun k : ℝ => (q₁ : ℂ) - q₂ * exp (k * I)) = 1 := by
  rw [loopWinding_chain (abs_pos.1 ((abs_nonneg _).trans_lt h)) h.ne, ite_eq_left h]

/-- **The winding number is zero** if the zero mode is at the right end. -/
theorem loopWinding_chain_of_abs_gt (h₂ : q₂ ≠ 0) (h : |q₂| < |q₁|) :
    loopWinding (fun k : ℝ => (q₁ : ℂ) - q₂ * exp (k * I)) = 0 := by
  rw [loopWinding_chain h₂ h.ne', ite_eq_right h.not_gt]

end PhysicsMath.Elasticity.TopologicalFrames

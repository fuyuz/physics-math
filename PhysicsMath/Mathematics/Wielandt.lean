module

public import Mathlib.Analysis.RCLike.Basic

/-!
# The commutator of two elements of a normed algebra is not a nonzero scalar

Wielandt's proof of the theorem of Wintner: if `x p - p x = c` with a scalar `c`, then
`xⁿ⁺¹ p - p xⁿ⁺¹ = (n + 1) c xⁿ`, and the norm of the right hand side grows with `n` faster than
that of the left hand side allows, unless `c = 0`. Pure mathematics; no physical assumption is
used.

## Main results
- `commutator_ne_algebraMap`: `x * p - p * x ≠ c • 1` for `c ≠ 0` in a nontrivial normed algebra

## References
- H. Wielandt, *Über die Unbeschränktheit der Operatoren der Quantenmechanik*, Math. Ann. 121
  (1949)
- A. Wintner, *The unboundedness of quantum-mechanical matrices*, Phys. Rev. 71 (1947)
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {𝕜 R : Type*} [RCLike 𝕜] [NormedRing R] [NormedAlgebra 𝕜 R]

/-- If `x p - p x = c`, then `xⁿ⁺¹ p - p xⁿ⁺¹ = (n + 1) c xⁿ`. -/
theorem pow_succ_commutator {x p : R} {c : 𝕜} (h : x * p - p * x = c • 1) (n : ℕ) :
    x ^ (n + 1) * p - p * x ^ (n + 1) = (((n + 1 : ℕ) : 𝕜) * c) • x ^ n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have key : x ^ (n + 2) * p - p * x ^ (n + 2)
        = x * (x ^ (n + 1) * p - p * x ^ (n + 1)) + (x * p - p * x) * x ^ (n + 1) := by
      rw [pow_succ' x (n + 1)]
      noncomm_ring
    rw [key, ih, h, mul_smul_comm, smul_mul_assoc, one_mul, ← pow_succ', ← add_smul]
    congr 1
    push_cast
    ring

/-- **Wintner–Wielandt**: in a nontrivial normed algebra the commutator `x p - p x` is never a
nonzero multiple of the unit. -/
theorem commutator_ne_algebraMap [Nontrivial R] (x p : R) {c : 𝕜} (hc : c ≠ 0) :
    x * p - p * x ≠ c • 1 := by
  intro h
  have down : ∀ n, x ^ n ≠ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro h0
      have := pow_succ_commutator h n
      rw [h0, zero_mul, mul_zero, sub_self, eq_comm, smul_eq_zero] at this
      exact this.elim (mul_ne_zero (Nat.cast_ne_zero.mpr n.succ_ne_zero) hc) ih
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖x‖ * ‖p‖ / ‖c‖)
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [div_lt_iff₀ hc'] at hn
  have hpos : 0 < ‖x ^ n‖ := norm_pos_iff.mpr (down n)
  have hle : ((n : ℝ) + 1) * ‖c‖ * ‖x ^ n‖ ≤ 2 * ‖x‖ * ‖p‖ * ‖x ^ n‖ := by
    have h1 : ‖x ^ (n + 1)‖ ≤ ‖x ^ n‖ * ‖x‖ := by
      rw [pow_succ]
      exact norm_mul_le _ _
    calc ((n : ℝ) + 1) * ‖c‖ * ‖x ^ n‖
        = ‖(((n + 1 : ℕ) : 𝕜) * c) • x ^ n‖ := by
          rw [norm_smul, norm_mul, RCLike.norm_natCast]
          push_cast
          ring
      _ = ‖x ^ (n + 1) * p - p * x ^ (n + 1)‖ := by rw [pow_succ_commutator h]
      _ ≤ ‖x ^ (n + 1)‖ * ‖p‖ + ‖p‖ * ‖x ^ (n + 1)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = 2 * ‖p‖ * ‖x ^ (n + 1)‖ := by ring
      _ ≤ 2 * ‖p‖ * (‖x ^ n‖ * ‖x‖) := by gcongr
      _ = 2 * ‖x‖ * ‖p‖ * ‖x ^ n‖ := by ring
  have := le_of_mul_le_mul_right hle hpos
  nlinarith

end PhysicsMath.Mathematics

module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Sequences

/-!
# Simultaneous recurrence of finitely many phases

For finitely many real frequencies `ω i` there are arbitrarily late times at which all phases
`e^{iω i t}` are close to `1`: a sequence in the compact torus has a convergent subsequence. Pure
mathematics; no physical assumption is used.

## Main results
- `exists_norm_exp_sub_one_lt`
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- For finitely many frequencies, all phases `e^{iω i t}` come arbitrarily close to `1` again at
arbitrarily late times. -/
theorem exists_norm_exp_sub_one_lt {ι : Type*} [Finite ι] (ω : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (t₀ : ℝ) :
    ∃ t > t₀, ∀ i, ‖Complex.exp (((ω i * t : ℝ) : ℂ) * Complex.I) - 1‖ < ε := by
  have := Fintype.ofFinite ι
  set τ : ℝ := max t₀ 0 + 1 with hτ
  have hτ0 : 0 < τ := by positivity
  set z : ℕ → ι → Circle := fun n i => Circle.exp (ω i * (n * τ)) with hz
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq z
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq ε hε
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  refine ⟨((φ (N + 1) : ℝ) - φ N) * τ, ?_, fun i => ?_⟩
  · have h1 : (1 : ℝ) ≤ (φ (N + 1) : ℝ) - φ N := by
      have : ((φ N + 1 : ℕ) : ℝ) ≤ φ (N + 1) := Nat.cast_le.mpr hlt
      push_cast at this
      linarith
    calc t₀ ≤ max t₀ 0 := le_max_left _ _
      _ < τ := lt_add_one _
      _ = 1 * τ := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hτ0.le
  · have h := (dist_le_pi_dist _ _ i).trans_lt (hN (N + 1) (Nat.le_succ N) N le_rfl)
    have key : ∀ a b : Circle, dist a b = ‖(a : ℂ) - b‖ := fun a b => dist_eq_norm (a : ℂ) b
    simp only [Function.comp_apply, key, hz, Circle.coe_exp] at h
    set x := ω i * ((φ N : ℝ) * τ) with hx
    set y := ω i * (((φ (N + 1) : ℝ) - φ N) * τ) with hy
    have hxy : ω i * ((φ (N + 1) : ℝ) * τ) = y + x := by
      rw [hx, hy]
      ring
    rw [hxy, Complex.ofReal_add, add_mul, Complex.exp_add, ← sub_one_mul, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one] at h
    exact h

end PhysicsMath.Mathematics

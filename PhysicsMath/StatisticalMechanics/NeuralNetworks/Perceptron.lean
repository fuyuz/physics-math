module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The perceptron

A perceptron is a single threshold neuron with adjustable weights `w`: it assigns the label
`sign ⟨w, x⟩` to the input `x`. It learns from examples `x_t` with labels `y_t = ±1`: if the label
is wrong (or `⟨w, x_t⟩ = 0`), the weights are changed by `y_t x_t`. If some weights separate the
examples with a margin, the number of corrections is bounded, however long the training goes on
(Novikoff).

## Physical assumptions
The neuron is an input that describes the system, a caricature of a real neuron. The space of
inputs is any real inner product space; no property of a nervous system enters.

## Main definitions
- `perceptronWeights z t`: the weights after `t` examples, where `z_t = y_t x_t`
- `perceptronCorrections z n`: the times before `n` at which the weights are changed

## Main results
- `card_perceptronCorrections_le`: at most `(R / γ)²` corrections, if a unit vector `u` has
  `⟨u, z_t⟩ ≥ γ > 0` and `‖z_t‖ ≤ R`
- `exists_forall_perceptronWeights_eq`: the weights are eventually constant
- `eventually_inner_perceptronWeights_pos`: an example that comes up again and again is then
  classified correctly

## Not covered
Examples that cannot be separated. For the number of separable labellings see
`NeuralNetworks/Cover.lean`.

## References
- T. M. Cover, *Geometrical and Statistical Properties of Systems of Linear Inequalities with
  Applications in Pattern Recognition*, IEEE Trans. Electron. Comput. **EC-14**, 326 (1965),
  doi 10.1109/PGEC.1965.264137
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace PhysicsMath.StatisticalMechanics.NeuralNetworks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The weights of the perceptron after `t` examples, starting from zero. Here `z t = y_t x_t` is
the input of the `t`-th example multiplied by its label; it is classified correctly if
`0 < ⟨w, z t⟩`. -/
noncomputable def perceptronWeights (z : ℕ → E) : ℕ → E
  | 0 => 0
  | t + 1 => if ⟪perceptronWeights z t, z t⟫ ≤ 0 then perceptronWeights z t + z t
      else perceptronWeights z t

/-- The times before `n` at which the weights are corrected. -/
noncomputable def perceptronCorrections (z : ℕ → E) (n : ℕ) : Finset ℕ :=
  (range n).filter fun t => ⟪perceptronWeights z t, z t⟫ ≤ 0

variable {z : ℕ → E} {u : E} {γ R : ℝ}

private theorem perceptron_bounds (hmargin : ∀ t, γ ≤ ⟪u, z t⟫) (hR : ∀ t, ‖z t‖ ≤ R)
    (n : ℕ) :
    ((perceptronCorrections z n).card : ℝ) * γ ≤ ⟪u, perceptronWeights z n⟫ ∧
      ‖perceptronWeights z n‖ ^ 2 ≤ (perceptronCorrections z n).card * R ^ 2 := by
  induction n with
  | zero => simp [perceptronCorrections, perceptronWeights]
  | succ n ih =>
    rw [perceptronCorrections, range_add_one, filter_insert, perceptronWeights]
    by_cases h : ⟪perceptronWeights z n, z n⟫ ≤ 0
    · rw [ite_eq_left h, ite_eq_left h, card_insert_of_notMem (by simp), ← perceptronCorrections,
        Nat.cast_succ, inner_add_right, norm_add_sq_real]
      refine ⟨by linarith [ih.1, hmargin n], ?_⟩
      have h2 : ‖z n‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR n) 2
      linarith [ih.2]
    · rw [ite_eq_right h, ite_eq_right h, ← perceptronCorrections]
      exact ih

/-- **Novikoff's theorem**: if a unit vector `u` separates the examples with the margin `γ` and all
have norm at most `R`, the perceptron makes at most `(R / γ)²` corrections. -/
theorem card_perceptronCorrections_le (hu : ‖u‖ = 1) (hγ : 0 < γ)
    (hmargin : ∀ t, γ ≤ ⟪u, z t⟫) (hR : ∀ t, ‖z t‖ ≤ R) (n : ℕ) :
    ((perceptronCorrections z n).card : ℝ) ≤ (R / γ) ^ 2 := by
  obtain ⟨h1, h2⟩ := perceptron_bounds hmargin hR n
  set k : ℝ := ((perceptronCorrections z n).card : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have h3 : k * γ ≤ ‖perceptronWeights z n‖ := by
    refine h1.trans ((real_inner_le_norm _ _).trans_eq ?_)
    rw [hu, one_mul]
  have h4 : (k * γ) ^ 2 ≤ k * R ^ 2 :=
    (pow_le_pow_left₀ (mul_nonneg hk0 hγ.le) h3 2).trans h2
  rw [div_pow, le_div_iff₀ (pow_pos hγ 2)]
  rcases hk0.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    positivity
  exact le_of_mul_le_mul_left (by nlinarith) h0

/-- **The perceptron stops learning**: after finitely many examples the weights do not change any
more. -/
theorem exists_forall_perceptronWeights_eq (hu : ‖u‖ = 1) (hγ : 0 < γ)
    (hmargin : ∀ t, γ ≤ ⟪u, z t⟫) (hR : ∀ t, ‖z t‖ ≤ R) :
    ∃ T w, ∀ t, T ≤ t → perceptronWeights z t = w := by
  set C := {t | ⟪perceptronWeights z t, z t⟫ ≤ 0} with hC
  have hfin : C.Finite := by
    by_contra h
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq h (⌊(R / γ) ^ 2⌋₊ + 1)
    have hsub : s ⊆ perceptronCorrections z (s.sup id + 1) := fun t ht =>
      mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) ht)), hs ht⟩
    have h1 := (Nat.cast_le (α := ℝ).2 (card_le_card hsub)).trans
      (card_perceptronCorrections_le hu hγ hmargin hR _)
    rw [hcard, Nat.cast_succ] at h1
    exact (Nat.lt_floor_add_one _).not_ge h1
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M + 1, perceptronWeights z (M + 1), fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    have h : ¬⟪perceptronWeights z t, z t⟫ ≤ 0 := fun h => by
      have : t ≤ M := hM h
      omega
    rw [perceptronWeights, ite_eq_right h, ih]

/-- **Every example that comes up again and again is learned**: with the final weights it is
classified correctly. -/
theorem eventually_inner_perceptronWeights_pos (hu : ‖u‖ = 1) (hγ : 0 < γ)
    (hmargin : ∀ t, γ ≤ ⟪u, z t⟫) (hR : ∀ t, ‖z t‖ ≤ R) :
    ∃ T w, (∀ t, T ≤ t → perceptronWeights z t = w) ∧
      ∀ x : E, (∀ n, ∃ t, n ≤ t ∧ z t = x) → 0 < ⟪w, x⟫ := by
  obtain ⟨T, w, hw⟩ := exists_forall_perceptronWeights_eq hu hγ hmargin hR
  refine ⟨T, w, hw, fun x hx => ?_⟩
  obtain ⟨t, ht, rfl⟩ := hx T
  by_contra h
  have h1 := hw (t + 1) (by omega)
  rw [perceptronWeights, hw t ht, ite_eq_left (not_lt.1 h)] at h1
  have h2 : z t = 0 := by simpa using h1
  have h3 := hmargin t
  rw [h2, inner_zero_right] at h3
  exact h3.not_gt hγ

end PhysicsMath.StatisticalMechanics.NeuralNetworks

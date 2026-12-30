module

public import PhysicsMath.StatisticalMechanics.NeuralNetworks.Hopfield

/-!
# Hebb's rule: memories as stable states

To store the patterns `ξ^μ ∈ {±1}^N`, the couplings are chosen as
`J_ij = (1/N) ∑_μ ξ^μ_i ξ^μ_j` for `i ≠ j` (Hebb's rule): a synapse is strengthened if the two
neurons are often in the same state. Patterns that are orthogonal to each other, and their
negatives, are stable states of the network. With one pattern, every state with a positive enough
overlap with it returns to it.

## Physical assumptions
Those of `NeuralNetworks/Hopfield.lean`. Hebb's rule is an input that describes the system.

## Main definitions
- `hebb ξ`: the couplings; `overlap σ τ = ∑_i σ_i τ_i`

## Main results
- `spin_mul_localField_hebb_of_orthogonal`: at a stored orthogonal pattern every neuron has
  `s_i h_i = (N - p) / N`
- `isStable_hebb_of_orthogonal`, `isStable_neg`: the patterns and their negatives are stable
- `card_le_card_of_orthogonal`: there are at most `N` orthogonal patterns
- `foldl_neuronUpdate_eq_of_one_lt_overlap`: with one pattern `η`, every state with
  `∑_i η_i σ_i > 1` is `η` after every neuron was updated

## Not covered
Patterns that are correlated, other learning rules.

## References
- J. J. Hopfield, *Neural networks and physical systems with emergent collective computational
  abilities*, Proc. Natl. Acad. Sci. USA **79**, 2554 (1982), doi 10.1073/pnas.79.8.2554
-/

@[expose] public section

open Finset

namespace PhysicsMath.StatisticalMechanics.NeuralNetworks

open Mathematics OrderingDynamics

variable {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P]

/-- **Hebb's rule** `J_ij = (1/N) ∑_μ ξ^μ_i ξ^μ_j` for `i ≠ j`, and `J_ii = 0`. -/
noncomputable def hebb (ξ : P → V → ℤˣ) (i j : V) : ℝ :=
  if i = j then 0 else (∑ μ, spin (ξ μ) i * spin (ξ μ) j) / Fintype.card V

/-- The overlap `∑_i σ_i τ_i` of two states. -/
def overlap (σ τ : V → ℤˣ) : ℝ := ∑ i, spin σ i * spin τ i

omit [DecidableEq V] in
theorem overlap_self (σ : V → ℤˣ) : overlap σ σ = Fintype.card V := by
  simp [overlap, spin_mul_self]

theorem hebb_symm (ξ : P → V → ℤˣ) (i j : V) : hebb ξ i j = hebb ξ j i := by
  unfold hebb
  rcases eq_or_ne i j with rfl | h
  · rfl
  · rw [ite_eq_right h, ite_eq_right h.symm]
    exact congrArg (· / _) (sum_congr rfl fun μ _ => mul_comm _ _)

/-- The local field of Hebb's couplings, through the overlaps with the patterns. -/
theorem localField_hebb (ξ : P → V → ℤˣ) (σ : V → ℤˣ) (i : V) :
    localField (hebb ξ) 0 σ i
      = (∑ μ, spin (ξ μ) i * (overlap (ξ μ) σ - spin (ξ μ) i * spin σ i))
        / Fintype.card V := by
  have h : ∀ j ∈ univ.erase i, hebb ξ i j * spin σ j
      = (∑ μ, spin (ξ μ) i * (spin (ξ μ) j * spin σ j)) / Fintype.card V := fun j hj => by
    rw [hebb, ite_eq_right (ne_of_mem_erase hj).symm, div_mul_eq_mul_div, sum_mul]
    simp only [mul_assoc]
  rw [localField, Pi.zero_apply, add_zero, sum_congr rfl h, ← sum_div, sum_comm]
  refine congrArg (· / _) (sum_congr rfl fun μ _ => ?_)
  rw [← mul_sum, sum_erase_eq_sub (mem_univ i), overlap]

omit [DecidableEq V] in
/-- There are at most `N` patterns that are orthogonal to each other. -/
theorem card_le_card_of_orthogonal [Nonempty V] {ξ : P → V → ℤˣ}
    (h : ∀ μ ν, μ ≠ ν → overlap (ξ μ) (ξ ν) = 0) : Fintype.card P ≤ Fintype.card V := by
  classical
  obtain ⟨i⟩ := ‹Nonempty V›
  have hsq : ∑ j, (∑ μ, spin (ξ μ) i * spin (ξ μ) j) ^ 2
      = (Fintype.card P : ℝ) * Fintype.card V := by
    have e : ∀ μ ν, ∑ j, (spin (ξ μ) i * spin (ξ μ) j) * (spin (ξ ν) i * spin (ξ ν) j)
        = if μ = ν then (Fintype.card V : ℝ) else 0 := fun μ ν => by
      have e' : ∑ j, (spin (ξ μ) i * spin (ξ μ) j) * (spin (ξ ν) i * spin (ξ ν) j)
          = spin (ξ μ) i * spin (ξ ν) i * overlap (ξ μ) (ξ ν) := by
        rw [overlap, mul_sum]
        exact sum_congr rfl fun j _ => by ring
      rw [e']
      split_ifs with hμ
      · rw [hμ, spin_mul_self, one_mul, overlap_self]
      · rw [h μ ν hμ, mul_zero]
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset V)), e]
    simp
  have hi : (∑ μ, spin (ξ μ) i * spin (ξ μ) i) = Fintype.card P := by simp [spin_mul_self]
  have hle := single_le_sum (f := fun j => (∑ μ, spin (ξ μ) i * spin (ξ μ) j) ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  rw [hsq, hi, sq] at hle
  rcases (Fintype.card P).eq_zero_or_pos with h0 | h0
  · omega
  exact_mod_cast le_of_mul_le_mul_left hle (Nat.cast_pos.2 h0)

/-- **At a stored pattern every neuron agrees with its field**, if the patterns are orthogonal:
`s_i h_i = (N - p) / N`. -/
theorem spin_mul_localField_hebb_of_orthogonal {ξ : P → V → ℤˣ}
    (h : ∀ μ ν, μ ≠ ν → overlap (ξ μ) (ξ ν) = 0) (μ : P) (i : V) :
    spin (ξ μ) i * localField (hebb ξ) 0 (ξ μ) i
      = ((Fintype.card V : ℝ) - Fintype.card P) / Fintype.card V := by
  classical
  have hsum : ∑ ν, spin (ξ ν) i * (overlap (ξ ν) (ξ μ) - spin (ξ ν) i * spin (ξ μ) i)
      = spin (ξ μ) i * Fintype.card V - spin (ξ μ) i * Fintype.card P := by
    have e : ∀ ν, spin (ξ ν) i * (overlap (ξ ν) (ξ μ) - spin (ξ ν) i * spin (ξ μ) i)
        = (if ν = μ then spin (ξ μ) i * Fintype.card V else 0) - spin (ξ μ) i := fun ν => by
      rw [mul_sub, ← mul_assoc, spin_mul_self, one_mul]
      split_ifs with hν
      · rw [hν, overlap_self]
      · rw [h ν μ hν, mul_zero]
    simp only [e, sum_sub_distrib, sum_ite_eq', Finset.mem_univ, ite_true, sum_const, card_univ,
      nsmul_eq_mul]
    ring
  rw [localField_hebb, hsum, ← mul_sub, ← mul_div_assoc, ← mul_assoc, spin_mul_self, one_mul]

/-- **Orthogonal patterns are stable states**. -/
theorem isStable_hebb_of_orthogonal {ξ : P → V → ℤˣ}
    (h : ∀ μ ν, μ ≠ ν → overlap (ξ μ) (ξ ν) = 0) (μ : P) : IsStable (hebb ξ) (ξ μ) := by
  intro i
  have : Nonempty V := ⟨i⟩
  rw [spin_mul_localField_hebb_of_orthogonal h]
  refine div_nonneg (sub_nonneg.2 ?_) (Nat.cast_nonneg _)
  exact_mod_cast card_le_card_of_orthogonal h

/-- The negative of a stable state is stable. -/
theorem isStable_neg {J : V → V → ℝ} {σ : V → ℤˣ} (h : IsStable J σ) : IsStable J (-σ) := by
  intro i
  have e : localField J 0 (-σ) i = -localField J 0 σ i := by simp [localField]
  rw [spin_neg, e, neg_mul_neg]
  exact h i

/-- **A single stored pattern is recovered**: if `∑_i η_i σ_i > 1`, then after each neuron was
updated at least once, in any order, the state is `η`. Applied to `-η`, which gives the same
couplings, it shows that the states with `∑_i η_i σ_i < -1` go to `-η`. -/
theorem foldl_neuronUpdate_eq_of_one_lt_overlap (η σ : V → ℤˣ) (h : 1 < overlap η σ) {l : List V}
    (hl : ∀ i, i ∈ l) :
    l.foldl (fun τ i => neuronUpdate (hebb fun _ : Unit => η) i τ) σ = η := by
  set J := hebb fun _ : Unit => η with hJ
  have hstep : ∀ (τ : V → ℤˣ) (i : V), 1 < overlap η τ →
      neuronUpdate J i τ = Function.update τ i (η i) := by
    intro τ i hτ
    have hN : (0 : ℝ) < Fintype.card V :=
      Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
    have hfield : 0 < spin η i * localField J 0 τ i := by
      rw [hJ, localField_hebb, Fintype.sum_unique, ← mul_div_assoc, ← mul_assoc, spin_mul_self,
        one_mul]
      refine div_pos (sub_pos.2 (lt_of_le_of_lt ?_ hτ)) hN
      rcases spin_eq_or η i with h1 | h1 <;> rcases spin_eq_or τ i with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
    funext j
    rcases eq_or_ne j i with rfl | hj
    swap
    · rw [Function.update_of_ne hj, neuronUpdate]
      split_ifs
      · exact Function.update_of_ne hj _ _
      · rfl
    rw [Function.update_self, neuronUpdate]
    rcases Int.units_eq_one_or (τ j) with h1 | h1 <;>
      rcases Int.units_eq_one_or (η j) with h2 | h2 <;>
      split_ifs with hc <;> simp_all [spin, flipSpin] <;> linarith
  have hmono : ∀ (τ : V → ℤˣ) (i : V), overlap η τ ≤ overlap η (Function.update τ i (η i)) := by
    intro τ i
    refine sum_le_sum fun j _ => ?_
    rcases eq_or_ne j i with rfl | hj
    · have e : spin (Function.update τ j (η j)) j = spin η j := by simp [spin]
      rw [e, spin_mul_self]
      rcases spin_eq_or η j with h1 | h1 <;> rcases spin_eq_or τ j with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
    · have e : spin (Function.update τ i (η i)) j = spin τ j := by
        simp [spin, Function.update_of_ne hj]
      rw [e]
  have key : ∀ (l : List V) (τ : V → ℤˣ), 1 < overlap η τ → ∀ i, i ∈ l ∨ τ i = η i →
      l.foldl (fun τ i => neuronUpdate J i τ) τ i = η i := by
    intro l
    induction l with
    | nil => exact fun τ _ i hi => hi.resolve_left List.not_mem_nil
    | cons a l ih =>
      intro τ hτ i hi
      rw [List.foldl_cons, hstep τ a hτ]
      refine ih _ (hτ.trans_le (hmono τ a)) i ?_
      rcases eq_or_ne i a with rfl | hia
      · exact .inr (Function.update_self _ _ _)
      rcases hi with hi | hi
      · exact .inl ((List.mem_cons.1 hi).resolve_left hia)
      · exact .inr (by rw [Function.update_of_ne hia]; exact hi)
  exact funext fun i => key l σ h i (.inl (hl i))

end PhysicsMath.StatisticalMechanics.NeuralNetworks

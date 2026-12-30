module

public import Mathlib.Algebra.BigOperators.Field
public import PhysicsMath.StatisticalMechanics.Sandpiles.Avalanches

/-!
# The sandpile in one dimension, exactly

The sites are `1, …, N`; a site topples with two grains and gives one to each neighbour, and grains
leave at both ends. The Green function and the mean sizes of the avalanches are explicit. The
avalanches themselves are in `ChainAvalanches.lean`.

## Physical assumptions
The rule of toppling of `Toppling.lean`, the random addition of grains of `Stationary.lean` and the
assumption that an avalanche is over before the next grain is added. These are inputs that describe
a model.

## Main definitions
- `chainMatrix N`: the toppling matrix of the chain

## Main results
- `green_chain`: `G x y = min(x, y) (N + 1 - max(x, y)) / (N + 1)`
- `meanSize_chain`, `sum_meanSize_chain`: `s x = x (N + 1 - x) / 2`, and its mean over the sites
  is `(N + 1) (N + 2) / 12`

## References
- D. Dhar, *Self-organized critical state of sandpile automaton models*, Phys. Rev. Lett. **64**,
  1613 (1990)
-/

@[expose] public section

open Finset Matrix

namespace PhysicsMath.StatisticalMechanics.Sandpiles

variable {N : ℕ}

/-- The toppling matrix of the chain of `N` sites. -/
def chainMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℤ := fun x y =>
  (if x = y then 2 else 0) - (if (y : ℤ) = x + 1 then 1 else 0)
    - (if (y : ℤ) = x - 1 then 1 else 0)

/-- The coordinate `1, …, N` of a site. -/
def chainPos (x : Fin N) : ℤ := (x : ℤ) + 1

theorem one_le_chainPos (x : Fin N) : 1 ≤ chainPos x := by simp [chainPos]

theorem chainPos_le (x : Fin N) : chainPos x ≤ N := by
  have := x.isLt
  simp only [chainPos]
  omega

theorem chainPos_inj {x y : Fin N} : chainPos x = chainPos y ↔ x = y := by
  simp only [chainPos, add_left_inj, Nat.cast_inj, Fin.val_inj]

theorem exists_chainPos_eq {p : ℤ} (h1 : 1 ≤ p) (h2 : p ≤ N) : ∃ y : Fin N, chainPos y = p :=
  ⟨⟨(p - 1).toNat, by omega⟩, by simp only [chainPos]; omega⟩

theorem chainMatrix_self (x : Fin N) : chainMatrix N x x = 2 := by
  simp only [chainMatrix, ite_true]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, sub_zero]

theorem chainMatrix_comm (x y : Fin N) : chainMatrix N x y = chainMatrix N y x := by
  have h1 : ((y : ℤ) = x + 1) = ((x : ℤ) = y - 1) := propext (by omega)
  have h2 : ((y : ℤ) = x - 1) = ((x : ℤ) = y + 1) := propext (by omega)
  simp only [chainMatrix, h1, h2, eq_comm (a := x), sub_right_comm]

private theorem sum_ite_chain (g : ℤ → ℝ) (p : ℤ) :
    ∑ y : Fin N, (if (y : ℤ) + 1 = p then g ((y : ℤ) + 1) else 0)
      = if 1 ≤ p ∧ p ≤ N then g p else 0 := by
  split_ifs with h
  · obtain ⟨y₀, hy₀⟩ := exists_chainPos_eq h.1 h.2
    simp only [chainPos] at hy₀
    rw [sum_eq_single_of_mem y₀ (mem_univ _) fun y _ hy => ite_eq_right fun e => hy (by
      have : (y : ℤ) = y₀ := by omega
      exact Fin.ext (by exact_mod_cast this)), ite_eq_left hy₀, hy₀]
  · exact sum_eq_zero fun y _ => ite_eq_right fun e => h (by
      have := y.isLt
      omega)

/-- The action of the toppling matrix on a function of the coordinate: the values outside of the
chain are missing. -/
theorem realMatrix_chain_mulVec (g : ℤ → ℝ) (x : Fin N) :
    (realMatrix (chainMatrix N) *ᵥ fun y => g (chainPos y)) x
      = 2 * g (chainPos x)
        - (if chainPos x + 1 ≤ N then g (chainPos x + 1) else 0)
        - (if 2 ≤ chainPos x then g (chainPos x - 1) else 0) := by
  have h : ∀ y : Fin N, realMatrix (chainMatrix N) x y * g (chainPos y)
      = (if x = y then 2 * g (chainPos y) else 0)
        - (if (y : ℤ) + 1 = chainPos x + 1 then g ((y : ℤ) + 1) else 0)
        - (if (y : ℤ) + 1 = chainPos x - 1 then g ((y : ℤ) + 1) else 0) := fun y => by
    have h1 : ((y : ℤ) + 1 = chainPos x + 1) ↔ (y : ℤ) = x + 1 := by simp [chainPos]
    have h2 : ((y : ℤ) + 1 = chainPos x - 1) ↔ (y : ℤ) = x - 1 := by simp only [chainPos]; omega
    rw [show chainPos y = (y : ℤ) + 1 from rfl]
    simp only [h1, h2, realMatrix_apply, chainMatrix, Int.cast_sub, Int.cast_ite,
      Int.cast_ofNat, Int.cast_zero, Int.cast_one]
    split_ifs <;> first | (exfalso; omega) | ring
  simp only [mulVec, dotProduct, h, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true,
    sum_ite_chain]
  have h1 := one_le_chainPos x
  have h2 := chainPos_le x
  congr 1
  · congr 1
    exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
  · exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl

/-- If the function vanishes at both ends, the action is the second difference. -/
theorem realMatrix_chain_mulVec_of_zero {g : ℤ → ℝ} (h0 : g 0 = 0) (h1 : g (N + 1) = 0)
    (x : Fin N) :
    (realMatrix (chainMatrix N) *ᵥ fun y => g (chainPos y)) x
      = 2 * g (chainPos x) - g (chainPos x + 1) - g (chainPos x - 1) := by
  have hx1 := one_le_chainPos x
  have hx2 := chainPos_le x
  rw [realMatrix_chain_mulVec]
  congr 1
  · congr 1
    split_ifs with h
    · rfl
    · rw [show chainPos x + 1 = N + 1 by omega, h1]
  · split_ifs with h
    · rfl
    · rw [show chainPos x - 1 = 0 by omega, h0]

/-- **The chain is a sandpile.** -/
theorem isTopplingMatrix_chain (N : ℕ) : IsTopplingMatrix (chainMatrix N) := by
  have hrow : ∀ x : Fin N, (∑ y, (chainMatrix N x y : ℝ))
      = 2 - (if chainPos x + 1 ≤ N then 1 else 0) - (if 2 ≤ chainPos x then 1 else 0) := fun x => by
    have h := realMatrix_chain_mulVec (fun _ => 1) x
    simpa only [mulVec, dotProduct, mul_one, realMatrix_apply] using h
  have hnn : ∀ x : Fin N, 0 ≤ ∑ y, chainMatrix N x y := fun x => by
    have h : (0 : ℝ) ≤ ∑ y, (chainMatrix N x y : ℝ) := by
      rw [hrow]
      split_ifs <;> norm_num
    exact_mod_cast h
  refine ⟨fun x y hxy => ?_, hnn, fun x => ?_⟩
  · rw [chainMatrix, ite_eq_right hxy, zero_sub]
    split_ifs <;> norm_num
  induction hk : (x : ℕ) generalizing x with
  | zero =>
    refine ⟨x, .refl, ?_⟩
    have h : (0 : ℝ) < ∑ y, (chainMatrix N x y : ℝ) := by
      rw [hrow, ite_eq_right (show ¬2 ≤ chainPos x by simp only [chainPos, hk]; omega)]
      split_ifs <;> norm_num
    exact_mod_cast h
  | succ k ih =>
    have hkN : k < N := by
      have := x.isLt
      omega
    have hlt : chainMatrix N x ⟨k, hkN⟩ < 0 := by
      have hne : x ≠ ⟨k, hkN⟩ := fun e => by
        have := congrArg Fin.val e
        simp only at this
        omega
      rw [chainMatrix, ite_eq_right hne,
        ite_eq_right (show ¬(((⟨k, hkN⟩ : Fin N) : ℕ) : ℤ) = x + 1 by simp only; omega),
        ite_eq_left (show (((⟨k, hkN⟩ : Fin N) : ℕ) : ℤ) = x - 1 by simp only; omega)]
      norm_num
    obtain ⟨y, hxy, hy⟩ := ih ⟨k, hkN⟩ rfl
    exact ⟨y, .head hlt hxy, hy⟩

/-! ### The Green function and the mean sizes -/

/-- **The Green function of the chain.** -/
theorem green_chain (x y : Fin N) :
    green (chainMatrix N) x y
      = (min (chainPos x) (chainPos y) : ℤ) * (N + 1 - (max (chainPos x) (chainPos y) : ℤ))
        / (N + 1) := by
  have hΔ := isTopplingMatrix_chain N
  set q := chainPos y with hq
  set g : ℤ → ℝ := fun p => (min p q : ℤ) * (N + 1 - (max p q : ℤ)) / (N + 1) with hg
  have hq1 := one_le_chainPos y
  have hq2 := chainPos_le y
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  have h : realMatrix (chainMatrix N) *ᵥ (fun z => g (chainPos z))
      = (Pi.single y 1 : Fin N → ℝ) := by
    funext z
    have h0 : g 0 = 0 := by
      simp only [hg, min_eq_left (show (0 : ℤ) ≤ q by omega), Int.cast_zero, zero_mul, zero_div]
    have h1 : g (N + 1) = 0 := by
      simp only [hg, max_eq_left (show q ≤ (N : ℤ) + 1 by omega), Int.cast_add, Int.cast_natCast,
        Int.cast_one, sub_self, mul_zero, zero_div]
    rw [realMatrix_chain_mulVec_of_zero h0 h1]
    set p := chainPos z with hp
    have hz : (Pi.single y 1 : Fin N → ℝ) z = if p = q then 1 else 0 := by
      simp only [Pi.single_apply, hp, hq, chainPos_inj]
    rw [hz]
    rcases lt_trichotomy p q with hlt | heq | hlt
    · rw [ite_eq_right hlt.ne]
      simp only [hg, min_eq_left hlt.le, max_eq_right hlt.le,
        min_eq_left (show p + 1 ≤ q by omega), max_eq_right (show p + 1 ≤ q by omega),
        min_eq_left (show p - 1 ≤ q by omega), max_eq_right (show p - 1 ≤ q by omega)]
      push_cast
      ring
    · rw [ite_eq_left heq]
      simp only [hg, heq, min_self, max_self, min_eq_right (show q ≤ q + 1 by omega),
        max_eq_left (show q ≤ q + 1 by omega), min_eq_left (show q - 1 ≤ q by omega),
        max_eq_right (show q - 1 ≤ q by omega)]
      push_cast
      field_simp
      ring
    · rw [ite_eq_right hlt.ne']
      simp only [hg, min_eq_right hlt.le, max_eq_left hlt.le,
        min_eq_right (show q ≤ p + 1 by omega), max_eq_left (show q ≤ p + 1 by omega),
        min_eq_right (show q ≤ p - 1 by omega), max_eq_left (show q ≤ p - 1 by omega)]
      push_cast
      ring
  have h' := congrArg (fun f => green (chainMatrix N) *ᵥ f) h
  simp only [mulVec_mulVec, hΔ.green_mul_realMatrix, one_mulVec, mulVec_single_one] at h'
  exact (congrFun h' x).symm

/-- **The mean size of the avalanches that start at `x`** is `x (N + 1 - x) / 2`. -/
theorem meanSize_chain (x : Fin N) :
    meanSize (chainMatrix N) x = (chainPos x : ℝ) * (N + 1 - chainPos x) / 2 := by
  set g : ℤ → ℝ := fun p => (p : ℝ) * (N + 1 - p) / 2 with hg
  have hΔ := isTopplingMatrix_chain N
  have h : realMatrix (chainMatrix N) *ᵥ (fun z => g (chainPos z)) = 1 := by
    funext z
    rw [realMatrix_chain_mulVec_of_zero (by simp [hg]) (by simp [hg]), Pi.one_apply]
    simp only [hg]
    push_cast
    ring
  have h' := congrArg (fun f => green (chainMatrix N) *ᵥ f) h
  simp only [mulVec_mulVec, hΔ.green_mul_realMatrix, one_mulVec] at h'
  exact (congrFun h' x).symm

private theorem six_mul_sum_range (M : ℝ) (n : ℕ) :
    6 * ∑ i ∈ range n, ((i : ℝ) + 1) * (M - i) = n * (n + 1) * (3 * M - 2 * n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_add_one]
    ring

/-- **The mean over all sites** of the mean size is `(N + 1) (N + 2) / 12`. -/
theorem sum_meanSize_chain (hN : 0 < N) :
    (∑ x : Fin N, meanSize (chainMatrix N) x) / N = (N + 1) * (N + 2) / 12 := by
  have h : ∀ x : Fin N, meanSize (chainMatrix N) x
      = ((x : ℕ) + 1 : ℝ) * (N - (x : ℕ)) / 2 := fun x => by
    rw [meanSize_chain]
    simp only [chainPos]
    push_cast
    ring
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [sum_congr rfl fun x _ => h x, ← sum_div,
    Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1) * (N - i)) N]
  have h6 := six_mul_sum_range N N
  field_simp
  linear_combination 2 * h6

end PhysicsMath.StatisticalMechanics.Sandpiles

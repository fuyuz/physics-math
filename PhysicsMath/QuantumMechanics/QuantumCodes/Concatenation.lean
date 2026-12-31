module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import PhysicsMath.Mathematics.CoinUnionBound

/-!
# Codes of codes

A block of `n` qubits has independent errors of the probability `p`, and its recovery fails only if
more than `t` of the qubits have an error (`t = 1` for a code of distance three). Encoding every
qubit of the block again, `L` times, gives `N = n^L` qubits. If the recovery itself is perfect, the
errors of the blocks are again independent, and the same rule applies at every level:
`p_(L+1) = blockFailure n t (p_L)`. Below a threshold the failure then vanishes doubly
exponentially in `L`.

## Physical assumptions
None beyond the postulates of quantum mechanics. The inputs of the model: the errors of the qubits
are independent, the recovery fails exactly if more than `t` qubits of a block have failed, and the
recovery itself is perfect (no faulty gates or measurements).

## Main definitions
- `blockFailure n t p`, `levelFailure n t p L`

## Main results
- `blockFailure_le`: at most `C(n, t+1) p^(t+1)`
- `levelFailure_le`: `λ p_L ≤ (λ p)^((t+1)^L)` if `C(n, t+1) ≤ λ^t`
- `levelFailure_le_of_distance_three`: `p_L ≤ (C p)^(2^L)/C` with `C = C(n, 2)`
- `tendsto_levelFailure_mul_pow`: below the threshold `p < 1/C` the failure vanishes faster than
  every power of `n^(-L)`
- `levelFailure_le_exp`: at most `exp(-c N^(log 2/log n))/C` with `N = n^L` qubits

## Not covered
Faulty gates and measurements (fault tolerance), correlated errors, and the errors that accumulate
while one corrects.

## References
- E. Knill, R. Laflamme, W. H. Zurek, *Resilient Quantum Computation*, Science **279**, 342
  (1998), doi 10.1126/science.279.5349.342
-/

@[expose] public section

open Finset Filter Real
open scoped Topology

namespace PhysicsMath.QuantumMechanics.QuantumCodes

open Mathematics

/-- The probability that more than `t` of `n` independent qubits, each with an error with the
probability `p`, have an error: the binomial distribution. -/
def blockFailure (n t : ℕ) (p : ℝ) : ℝ :=
  ∑ S : Finset (Fin n) with t < #S, coinWeight (fun _ => p) S

theorem blockFailure_nonneg {n t : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ blockFailure n t p :=
  sum_nonneg fun _ _ => coinWeight_nonneg (fun _ => h0) (fun _ => h1) _

theorem blockFailure_le_one {n t : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    blockFailure n t p ≤ 1 := by
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
    coinWeight_nonneg (fun _ => h0) (fun _ => h1) _).trans (le_of_eq (sum_coinWeight _))

/-- **A block fails with a probability of order `p^(t+1)`.** -/
theorem blockFailure_le {n t : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    blockFailure n t p ≤ n.choose (t + 1) * p ^ (t + 1) := by
  have h := sum_coinWeight_card_inter_le h0 h1 (univ : Finset (Fin n)) (t + 1)
  simp only [univ_inter, card_univ, Fintype.card_fin] at h
  exact h

/-- The failure probability of a code of codes with `L` levels. -/
def levelFailure (n t : ℕ) (p : ℝ) : ℕ → ℝ
  | 0 => p
  | L + 1 => blockFailure n t (levelFailure n t p L)

theorem levelFailure_mem {n t : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (L : ℕ) :
    0 ≤ levelFailure n t p L ∧ levelFailure n t p L ≤ 1 := by
  induction L with
  | zero => exact ⟨h0, h1⟩
  | succ L ih => exact ⟨blockFailure_nonneg ih.1 ih.2, blockFailure_le_one ih.1 ih.2⟩

/-- **The threshold of codes of codes**: if `C(n, t+1) ≤ λ^t`, then
`λ p_L ≤ (λ p)^((t+1)^L)`. So `p_L` vanishes doubly exponentially if `p < 1/λ`. -/
theorem levelFailure_le {n t : ℕ} {p l : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hl : 0 ≤ l)
    (hC : (n.choose (t + 1) : ℝ) ≤ l ^ t) (L : ℕ) :
    l * levelFailure n t p L ≤ (l * p) ^ (t + 1) ^ L := by
  induction L with
  | zero => simp [levelFailure]
  | succ L ih =>
    obtain ⟨hq0, hq1⟩ := levelFailure_mem (n := n) (t := t) h0 h1 L
    calc l * levelFailure n t p (L + 1)
        ≤ l * (l ^ t * levelFailure n t p L ^ (t + 1)) :=
          mul_le_mul_of_nonneg_left ((blockFailure_le hq0 hq1).trans
            (mul_le_mul_of_nonneg_right hC (pow_nonneg hq0 _))) hl
      _ = (l * levelFailure n t p L) ^ (t + 1) := by ring
      _ ≤ ((l * p) ^ (t + 1) ^ L) ^ (t + 1) := pow_le_pow_left₀ (mul_nonneg hl hq0) ih _
      _ = (l * p) ^ (t + 1) ^ (L + 1) := by rw [← pow_mul, ← pow_succ]

/-- For blocks that correct one error: `p_L ≤ (C p)^(2^L)/C` with `C = C(n, 2)`. -/
theorem levelFailure_le_of_distance_three {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (L : ℕ) : levelFailure n 1 p L ≤ (n.choose 2 * p) ^ 2 ^ L / n.choose 2 := by
  have hC : (0 : ℝ) < n.choose 2 := Nat.cast_pos.2 (Nat.choose_pos hn)
  rw [le_div_iff₀ hC, mul_comm]
  exact levelFailure_le h0 h1 hC.le (by rw [pow_one]) L

/-- **Below the threshold the failure vanishes faster than every power of the number of
qubits**: `p_L (n^L)^k → 0` for every `k`. -/
theorem tendsto_levelFailure_mul_pow {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (h0 : 0 ≤ p)
    (hp : n.choose 2 * p < 1) (k : ℕ) :
    Tendsto (fun L => levelFailure n 1 p L * ((n : ℝ) ^ L) ^ k) atTop (𝓝 0) := by
  have hC : (1 : ℝ) ≤ n.choose 2 := Nat.one_le_cast.2 (Nat.choose_pos hn)
  have h1 : p ≤ 1 := ((le_mul_of_one_le_left h0 hC).trans hp.le)
  set r : ℝ := n.choose 2 * p with hr
  have hr0 : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _) h0
  have hlim : Tendsto (fun L : ℕ => ((2 ^ L : ℕ) : ℝ) ^ (n * k) * r ^ 2 ^ L) atTop (𝓝 0) :=
    (tendsto_pow_const_mul_const_pow_of_lt_one (n * k) hr0 hp).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine squeeze_zero (fun L => mul_nonneg (levelFailure_mem h0 h1 L).1 (by positivity))
    (fun L => ?_) hlim
  have hpow : ((n : ℝ) ^ L) ^ k ≤ ((2 ^ L : ℕ) : ℝ) ^ (n * k) := by
    have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    calc ((n : ℝ) ^ L) ^ k ≤ (((2 : ℝ) ^ n) ^ L) ^ k := by gcongr
      _ = ((2 ^ L : ℕ) : ℝ) ^ (n * k) := by
        push_cast
        rw [← pow_mul, ← pow_mul, ← pow_mul]
        ring_nf
  have hle : levelFailure n 1 p L ≤ r ^ 2 ^ L :=
    (levelFailure_le_of_distance_three hn h0 h1 L).trans (div_le_self (pow_nonneg hr0 _) hC)
  rw [mul_comm (((2 ^ L : ℕ) : ℝ) ^ (n * k))]
  exact mul_le_mul hle hpow (by positivity) (pow_nonneg hr0 _)

/-- With `N = n^L` qubits the failure probability is at most
`exp(-c N^(log 2/log n))/C`, where `c = -log (C p) > 0`. -/
theorem levelFailure_le_exp {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (h0 : 0 < p)
    (hp : n.choose 2 * p < 1) (L : ℕ) :
    levelFailure n 1 p L
      ≤ exp (-(-log (n.choose 2 * p)) * ((n : ℝ) ^ L) ^ (log 2 / log n)) / n.choose 2 := by
  have hC : (1 : ℝ) ≤ n.choose 2 := Nat.one_le_cast.2 (Nat.choose_pos hn)
  have h1 : p ≤ 1 := ((le_mul_of_one_le_left h0.le hC).trans hp.le)
  refine (levelFailure_le_of_distance_three hn h0.le h1 L).trans (le_of_eq ?_)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hlog : log n ≠ 0 := (log_pos (Nat.one_lt_cast.2 (by omega))).ne'
  have hN : ((n : ℝ) ^ L) ^ (log 2 / log n) = ((2 ^ L : ℕ) : ℝ) := by
    rw [rpow_def_of_pos (pow_pos hn0 L), log_pow, mul_assoc, mul_div_cancel₀ _ hlog,
      Nat.cast_pow, Nat.cast_ofNat, ← log_pow, exp_log (pow_pos two_pos L)]
  rw [hN, neg_neg, mul_comm (log _), exp_natCast_mul,
    exp_log (mul_pos (zero_lt_one.trans_le hC) h0)]

end PhysicsMath.QuantumMechanics.QuantumCodes

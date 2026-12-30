module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Symmetric tridiagonal matrices

The real symmetric tridiagonal (Jacobi) matrix with the diagonal `b` and the couplings `a`, where
`a k` couples the indices `k - 1` and `k`, and the antisymmetric matrix with the same couplings.
The sequences live on `ℕ` and the matrices are their first `N` rows and columns; the conditions
`a 0 = 0` and `a N = 0` say that nothing couples to the outside. Pure linear algebra; no physical
assumption is used.

## Main results
- `commutator_upperSubLower_tridiagonal`, `trace_mul_tridiagonal`
- `commutator_skew_tridiagonal`: `[B, L]` is again tridiagonal
- `trace_tridiagonal`, `trace_tridiagonal_sq`, `trace_tridiagonal_cube`
- `roots_charpoly_tridiagonal_nodup`: if no coupling vanishes, all eigenvalues are simple
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.Mathematics

/-- The entry `(i, k)` of the symmetric tridiagonal matrix. -/
def tridiagonalEntry (a b : ℕ → ℝ) (i k : ℕ) : ℝ :=
  if k = i then b i else if k = i + 1 then a k else if i = k + 1 then a i else 0

/-- The entry `(i, k)` of the antisymmetric tridiagonal matrix. -/
def skewEntry (a : ℕ → ℝ) (i k : ℕ) : ℝ :=
  if k = i + 1 then a k else if i = k + 1 then -a i else 0

/-- The symmetric tridiagonal matrix of size `N`. -/
def tridiagonal (N : ℕ) (a b : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i k => tridiagonalEntry a b i k

/-- The antisymmetric tridiagonal matrix of size `N`. -/
def skewTridiagonal (N : ℕ) (a : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i k => skewEntry a i k

variable {N : ℕ} {a b : ℕ → ℝ}

theorem tridiagonalEntry_comm (i k : ℕ) : tridiagonalEntry a b i k = tridiagonalEntry a b k i := by
  unfold tridiagonalEntry
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1)

theorem isHermitian_tridiagonal : (tridiagonal N a b).IsHermitian :=
  Matrix.ext fun i k => by
    simp [tridiagonal, tridiagonalEntry_comm (k : ℕ)]

theorem conjTranspose_skewTridiagonal :
    (skewTridiagonal N a)ᴴ = -skewTridiagonal N a := by
  ext i k
  simp only [conjTranspose_apply, skewTridiagonal, of_apply, star_trivial, Matrix.neg_apply,
    skewEntry]
  split_ifs <;> first | simp | (exfalso; omega)

private theorem sum_ite_succ (hN : a N = 0) {i : ℕ} (hi : i < N) (f : ℕ → ℝ) :
    ∑ k ∈ range N, (if k = i + 1 then a k * f k else 0) = a (i + 1) * f (i + 1) := by
  rw [sum_ite_eq']
  split_ifs with h
  · rfl
  · have : i + 1 = N := by
      rw [mem_range] at h
      omega
    rw [this, hN, zero_mul]

private theorem sum_ite_pred (h0 : a 0 = 0) {i : ℕ} (hi : i < N) (f : ℕ → ℝ) :
    ∑ k ∈ range N, (if i = k + 1 then a i * f k else 0) = a i * f (i - 1) := by
  cases i with
  | zero => simp [h0]
  | succ j =>
    simp only [Nat.add_right_cancel_iff, sum_ite_eq, mem_range, add_tsub_cancel_right]
    rw [ite_eq_left (by omega)]

/-- A row of the symmetric matrix applied to a sequence. -/
theorem sum_tridiagonalEntry_mul (h0 : a 0 = 0) (hN : a N = 0) {i : ℕ} (hi : i < N)
    (f : ℕ → ℝ) : ∑ k : Fin N, tridiagonalEntry a b i k * f k
      = b i * f i + a (i + 1) * f (i + 1) + a i * f (i - 1) := by
  have e : ∀ k, tridiagonalEntry a b i k * f k
      = (if k = i then b i * f k else 0) + (if k = i + 1 then a k * f k else 0)
        + (if i = k + 1 then a i * f k else 0) := by
    intro k
    unfold tridiagonalEntry
    split_ifs <;> first | (exfalso; omega) | simp [*]
  rw [Fin.sum_univ_eq_sum_range fun k => tridiagonalEntry a b i k * f k]
  simp only [e, sum_add_distrib]
  rw [sum_ite_succ hN hi, sum_ite_pred h0 hi, sum_ite_eq', ite_eq_left (mem_range.2 hi)]

/-- A row of the antisymmetric matrix applied to a sequence. -/
theorem sum_skewEntry_mul (h0 : a 0 = 0) (hN : a N = 0) {i : ℕ} (hi : i < N) (f : ℕ → ℝ) :
    ∑ k : Fin N, skewEntry a i k * f k = a (i + 1) * f (i + 1) - a i * f (i - 1) := by
  have e : ∀ k, skewEntry a i k * f k
      = (if k = i + 1 then a k * f k else 0) - (if i = k + 1 then a i * f k else 0) := by
    intro k
    unfold skewEntry
    split_ifs <;> first | (exfalso; omega) | simp [*]
  rw [Fin.sum_univ_eq_sum_range fun k => skewEntry a i k * f k]
  simp only [e, sum_sub_distrib]
  rw [sum_ite_succ hN hi, sum_ite_pred h0 hi]

/-- **The commutator of the two matrices** is the symmetric tridiagonal matrix with the couplings
`a k (b k - b (k - 1))` and the diagonal `2 (a (i + 1)² - a i²)`. -/
theorem commutator_skew_tridiagonal (h0 : a 0 = 0) (hN : a N = 0) :
    skewTridiagonal N a * tridiagonal N a b - tridiagonal N a b * skewTridiagonal N a
      = tridiagonal N (fun k => a k * (b k - b (k - 1)))
          (fun k => 2 * (a (k + 1) ^ 2 - a k ^ 2)) := by
  ext ⟨i, hi⟩ ⟨k, hk⟩
  simp only [Matrix.sub_apply, Matrix.mul_apply, tridiagonal, skewTridiagonal, of_apply]
  rw [sum_skewEntry_mul h0 hN hi fun j => tridiagonalEntry a b j k,
    sum_tridiagonalEntry_mul h0 hN hi fun j => skewEntry a j k]
  cases i with
  | zero =>
    simp only [tridiagonalEntry, skewEntry, zero_add]
    rcases k with _ | _ | _ | k <;> simp [h0] <;> ring
  | succ i =>
    simp only [add_tsub_cancel_right]
    obtain h | h | h | h | h | h | h : k + 2 < i + 1 ∨ k + 1 = i ∨ k = i ∨ k = i + 1
        ∨ k = i + 2 ∨ k = i + 3 ∨ i + 3 < k := by omega
    all_goals
      unfold tridiagonalEntry skewEntry
      split_ifs <;> try (exfalso; omega)
    all_goals
      first
        | ring1
        | (subst_vars; simp only [add_tsub_cancel_right, show i + 2 - 1 = i + 1 from rfl]; ring1)

private theorem sum_range_shift {g : ℕ → ℝ} (h0 : g 0 = 0) (hN : g N = 0) :
    ∑ i ∈ range N, g (i + 1) = ∑ i ∈ range N, g i := by
  have h := sum_range_succ' g N
  rw [sum_range_succ, h0, hN, add_zero, add_zero] at h
  exact h.symm

theorem trace_tridiagonal : (tridiagonal N a b).trace = ∑ i ∈ range N, b i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by simp [tridiagonal, tridiagonalEntry]

private theorem sq_apply (h0 : a 0 = 0) (hN : a N = 0) (i k : Fin N) :
    (tridiagonal N a b ^ 2) i k
      = b i * tridiagonalEntry a b i k + a (i + 1) * tridiagonalEntry a b (i + 1) k
        + a i * tridiagonalEntry a b ((i : ℕ) - 1) k := by
  rw [sq, Matrix.mul_apply]
  exact sum_tridiagonalEntry_mul h0 hN i.2 fun j => tridiagonalEntry a b j k

theorem trace_tridiagonal_sq (h0 : a 0 = 0) (hN : a N = 0) :
    (tridiagonal N a b ^ 2).trace = ∑ i ∈ range N, (b i ^ 2 + 2 * a i ^ 2) := by
  have e : ∀ i : ℕ, b i * tridiagonalEntry a b i i + a (i + 1) * tridiagonalEntry a b (i + 1) i
        + a i * tridiagonalEntry a b (i - 1) i = b i ^ 2 + a (i + 1) ^ 2 + a i ^ 2 := by
    intro i
    cases i with
    | zero => simp [tridiagonalEntry, h0, sq]
    | succ j =>
      simp only [tridiagonalEntry, add_tsub_cancel_right]
      split_ifs <;> first | (exfalso; omega) | ring
  simp only [Matrix.trace, diag_apply, sq_apply h0 hN, e]
  rw [Fin.sum_univ_eq_sum_range fun i => b i ^ 2 + a (i + 1) ^ 2 + a i ^ 2]
  simp only [sum_add_distrib, ← mul_sum]
  rw [sum_range_shift (g := fun i => a i ^ 2) (by simp [h0]) (by simp [hN])]
  ring

theorem trace_tridiagonal_cube (h0 : a 0 = 0) (hN : a N = 0) :
    (tridiagonal N a b ^ 3).trace
      = ∑ i ∈ range N, (b i ^ 3 + 3 * a i ^ 2 * (b (i - 1) + b i)) := by
  set S : ℕ → ℕ → ℝ := fun j k => b j * tridiagonalEntry a b j k
    + a (j + 1) * tridiagonalEntry a b (j + 1) k + a j * tridiagonalEntry a b (j - 1) k with hS
  have e : ∀ i : Fin N, (tridiagonal N a b ^ 3) i i
      = b i * S i i + a (i + 1) * S (i + 1) i + a i * S ((i : ℕ) - 1) i := by
    intro i
    rw [pow_succ', Matrix.mul_apply]
    have : ∀ j : Fin N, tridiagonal N a b i j * (tridiagonal N a b ^ 2) j i
        = tridiagonalEntry a b i j * S j i := fun j => by
      rw [sq_apply h0 hN]
      rfl
    simp only [this]
    exact sum_tridiagonalEntry_mul h0 hN i.2 fun j => S j i
  have f : ∀ i : ℕ, b i * S i i + a (i + 1) * S (i + 1) i + a i * S (i - 1) i
      = b i ^ 3 + a i ^ 2 * b i + a (i + 1) ^ 2 * b i + a (i + 1) ^ 2 * (b i + b (i + 1))
        + a i ^ 2 * (b (i - 1) + b i) := by
    intro i
    rcases i with _ | _ | j <;>
      simp only [hS, tridiagonalEntry, h0, add_tsub_cancel_right, zero_add, zero_tsub] <;>
      split_ifs <;> first | (exfalso; omega) | ring
  simp only [Matrix.trace, diag_apply, e, f]
  rw [Fin.sum_univ_eq_sum_range fun i => b i ^ 3 + a i ^ 2 * b i + a (i + 1) ^ 2 * b i
    + a (i + 1) ^ 2 * (b i + b (i + 1)) + a i ^ 2 * (b (i - 1) + b i)]
  have s := sum_range_shift (N := N) (g := fun i => a i ^ 2 * (b (i - 1) + b i))
    (by simp [h0]) (by simp [hN])
  have s' := sum_range_shift (N := N) (g := fun i => a i ^ 2 * b (i - 1))
    (by simp [h0]) (by simp [hN])
  simp only [add_tsub_cancel_right] at s s'
  simp only [sum_add_distrib, mul_assoc, ← mul_sum (a := (3 : ℝ))]
  rw [s, s']
  simp only [mul_add, sum_add_distrib]
  ring

/-- An eigenvector whose first component vanishes is zero, if no coupling vanishes. -/
theorem eq_zero_of_tridiagonal_mulVec (h0 : a 0 = 0) (hN : a N = 0)
    (ha : ∀ k, 0 < k → k < N → a k ≠ 0) {v : Fin N → ℝ} {x : ℝ}
    (hv : tridiagonal N a b *ᵥ v = x • v) (hv0 : ∀ i : Fin N, (i : ℕ) = 0 → v i = 0) :
    v = 0 := by
  set w : ℕ → ℝ := fun k => if h : k < N then v ⟨k, h⟩ else 0 with hw
  have wv : ∀ i : Fin N, w i = v i := fun i => by simp [hw]
  have row : ∀ i < N, b i * w i + a (i + 1) * w (i + 1) + a i * w (i - 1) = x * w i := by
    intro i hi
    have h := congrFun hv ⟨i, hi⟩
    simp only [mulVec, dotProduct, tridiagonal, of_apply, Pi.smul_apply, smul_eq_mul,
      ← wv] at h
    rwa [sum_tridiagonalEntry_mul h0 hN hi w] at h
  have key : ∀ k, k < N → w k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      cases k with
      | zero => exact (wv ⟨0, hk⟩).trans (hv0 _ rfl)
      | succ j =>
        have h := row j (by omega)
        rw [ih j (by omega) (by omega), ih (j - 1) (by omega) (by omega)] at h
        simp only [mul_zero, zero_add, add_zero] at h
        exact (mul_eq_zero.1 h).resolve_left (ha _ (by omega) hk)
  funext i
  rw [← wv, key i i.2, Pi.zero_apply]

/-- **All eigenvalues are simple** if no coupling vanishes. -/
theorem roots_charpoly_tridiagonal_nodup (h0 : a 0 = 0) (hN : a N = 0)
    (ha : ∀ k, 0 < k → k < N → a k ≠ 0) : (tridiagonal N a b).charpoly.roots.Nodup := by
  have hH : (tridiagonal N a b).IsHermitian := isHermitian_tridiagonal
  rw [hH.roots_charpoly_eq_eigenvalues]
  refine Finset.univ.nodup.map fun i j hij => ?_
  by_contra hne
  have hN0 : 0 < N := i.pos
  set z : Fin N := ⟨0, hN0⟩ with hz
  set e := hH.eigenvectorBasis with he
  have eig : ∀ k, tridiagonal N a b *ᵥ (e k).ofLp = hH.eigenvalues k • (e k).ofLp :=
    fun k => hH.mulVec_eigenvectorBasis k
  have first : ∀ (v : Fin N → ℝ) (x : ℝ), tridiagonal N a b *ᵥ v = x • v → v z = 0 → v = 0 :=
    fun v x hv h => eq_zero_of_tridiagonal_mulVec h0 hN ha hv fun k hk => by
      rwa [show k = z from Fin.ext hk]
  have hi : (e i).ofLp z ≠ 0 := fun h => e.toBasis.ne_zero i <| by
    rw [e.coe_toBasis]
    exact (WithLp.ofLp_eq_zero 2).1 (first _ _ (eig i) h)
  set w := (e j).ofLp z • e i - (e i).ofLp z • e j with hw
  have h : w.ofLp = 0 := by
    refine first _ (hH.eigenvalues i) ?_ ?_
    · rw [hw, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_smul, mulVec_sub, mulVec_smul,
        mulVec_smul, eig, eig, ← show hH.eigenvalues i = hH.eigenvalues j from hij, smul_sub,
        smul_comm (hH.eigenvalues i), smul_comm (hH.eigenvalues i)]
    · rw [hw, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  rw [WithLp.ofLp_eq_zero] at h
  have h' := congrArg (fun y => inner ℝ (e j) y) h
  simp only [hw, inner_sub_right, real_inner_smul_right, e.inner_eq_ite, inner_zero_right,
    ite_eq_right (Ne.symm hne), ite_true, mul_zero, mul_one, zero_sub, neg_eq_zero] at h'
  exact hi h'

/-! ### Pairing with a symmetric matrix, and the commutator with its triangular parts -/

/-- The entry `(i, k)` of a matrix, zero outside its range. -/
def entryExtend (M : Matrix (Fin N) (Fin N) ℝ) (i k : ℕ) : ℝ :=
  if h : i < N ∧ k < N then M ⟨i, h.1⟩ ⟨k, h.2⟩ else 0

theorem entryExtend_fin (M : Matrix (Fin N) (Fin N) ℝ) (i k : Fin N) :
    entryExtend M i k = M i k := by
  simp [entryExtend]

theorem entryExtend_comm {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm) (i k : ℕ) :
    entryExtend M i k = entryExtend M k i := by
  by_cases h : i < N ∧ k < N
  · rw [entryExtend, entryExtend, dite_eq_left h, dite_eq_left h.symm]
    exact hM.apply _ _
  · rw [entryExtend, entryExtend, dite_eq_right h, dite_eq_right (mt And.symm h)]

/-- The part of `M` above the diagonal minus the part below it. -/
def upperSubLower (M : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i k => if (i : ℕ) < k then M i k else if (k : ℕ) < i then -M i k else 0

/-- `tr (M T)` for a symmetric `M` and a symmetric tridiagonal `T`. -/
theorem trace_mul_tridiagonal {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm) (h0 : a 0 = 0)
    (hN : a N = 0) : (M * tridiagonal N a b).trace
      = ∑ k ∈ range N, (entryExtend M k k * b k + 2 * (a k * entryExtend M (k - 1) k)) := by
  have diag : ∀ i : Fin N, (M * tridiagonal N a b) i i
      = b i * entryExtend M i i + a (i + 1) * entryExtend M i (i + 1)
        + a i * entryExtend M i ((i : ℕ) - 1) := by
    intro i
    rw [Matrix.mul_apply, ← sum_tridiagonalEntry_mul h0 hN i.2 fun j => entryExtend M i j]
    refine sum_congr rfl fun j _ => ?_
    rw [entryExtend_fin, tridiagonal, of_apply, tridiagonalEntry_comm, mul_comm]
  have shift : ∑ k ∈ range N, a (k + 1) * entryExtend M k (k + 1)
      = ∑ k ∈ range N, a k * entryExtend M (k - 1) k :=
    sum_range_shift (g := fun k => a k * entryExtend M (k - 1) k) (by simp [h0]) (by simp [hN])
  simp only [Matrix.trace, diag_apply, diag]
  rw [Fin.sum_univ_eq_sum_range fun i => b i * entryExtend M i i
    + a (i + 1) * entryExtend M i (i + 1) + a i * entryExtend M i (i - 1)]
  simp only [sum_add_distrib, shift, entryExtend_comm hM (_ : ℕ) (_ - 1), ← mul_sum]
  rw [two_mul, add_assoc]
  congr 1
  exact sum_congr rfl fun k _ => mul_comm _ _

/-- **The commutator of the triangular parts**: if the symmetric matrix `M` commutes with the
tridiagonal `L`, the commutator of `upperSubLower M` with `L` is again symmetric and
tridiagonal. -/
theorem commutator_upperSubLower_tridiagonal {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm)
    (hc : Commute M (tridiagonal N a b)) (h0 : a 0 = 0) (hN : a N = 0) :
    upperSubLower M * tridiagonal N a b - tridiagonal N a b * upperSubLower M
      = tridiagonal N (fun k => a k * (entryExtend M k k - entryExtend M (k - 1) (k - 1)))
          (fun k => 2 * (a (k + 1) * entryExtend M k (k + 1)
            - a k * entryExtend M (k - 1) k)) := by
  set m := entryExtend M with hm
  set P : ℕ → ℕ → ℝ := fun i k => if i < k then m i k else if k < i then -m i k else 0 with hP
  have mc : ∀ i k, m i k = m k i := entryExtend_comm hM
  have Pe : ∀ i k : Fin N, upperSubLower M i k = P i k := fun i k => by
    simp only [upperSubLower, of_apply, hP, hm, entryExtend_fin]
  have left : ∀ i k : Fin N, (tridiagonal N a b * upperSubLower M) i k
      = b i * P i k + a (i + 1) * P (i + 1) k + a i * P ((i : ℕ) - 1) k := by
    intro i k
    rw [Matrix.mul_apply, ← sum_tridiagonalEntry_mul h0 hN i.2 fun j => P j k]
    exact sum_congr rfl fun j _ => by rw [Pe, tridiagonal, of_apply]
  have right : ∀ i k : Fin N, (upperSubLower M * tridiagonal N a b) i k
      = b k * P i k + a (k + 1) * P i (k + 1) + a k * P i ((k : ℕ) - 1) := by
    intro i k
    rw [Matrix.mul_apply, ← sum_tridiagonalEntry_mul h0 hN k.2 fun j => P i j]
    exact sum_congr rfl fun j _ => by
      rw [Pe, tridiagonal, of_apply, tridiagonalEntry_comm, mul_comm]
  -- the entries of `M L = L M`
  have C : ∀ i k : Fin N, b k * m i k + a (k + 1) * m i (k + 1) + a k * m i ((k : ℕ) - 1)
      = b i * m i k + a (i + 1) * m (i + 1) k + a i * m ((i : ℕ) - 1) k := by
    intro i k
    have h := congrFun (congrFun hc.eq i) k
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    rw [← sum_tridiagonalEntry_mul h0 hN k.2 fun j => m i j,
      ← sum_tridiagonalEntry_mul h0 hN i.2 fun j => m j k]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (h.trans (sum_congr rfl fun j _ => ?_))
    · rw [hm, entryExtend_fin, tridiagonal, of_apply, tridiagonalEntry_comm, mul_comm]
    · rw [hm, entryExtend_fin, tridiagonal, of_apply]
  -- the entries on and above the diagonal
  have upper : ∀ i k : Fin N, (i : ℕ) ≤ k →
      (upperSubLower M * tridiagonal N a b - tridiagonal N a b * upperSubLower M) i k
        = tridiagonalEntry (fun k => a k * (m k k - m (k - 1) (k - 1)))
          (fun k => 2 * (a (k + 1) * m k (k + 1) - a k * m (k - 1) k)) i k := by
    intro i k hik
    have Cik := C i k
    obtain ⟨i, hi⟩ := i
    obtain ⟨k, hk⟩ := k
    simp only [Matrix.sub_apply, left, right] at hik Cik ⊢
    obtain rfl | rfl | h : k = i ∨ k = i + 1 ∨ i + 2 ≤ k := by omega
    · have d : P k k = 0 := by simp [hP]
      have up : P k (k + 1) = m k (k + 1) := by simp [hP]
      have down : P (k + 1) k = -m k (k + 1) := by simp [hP, mc (k + 1)]
      have low : a k * P k (k - 1) = -(a k * m (k - 1) k) := by
        rcases k with _ | j
        · simp [h0]
        · simp [hP, mc (j + 1)]
      have high : a k * P (k - 1) k = a k * m (k - 1) k := by
        rcases k with _ | j
        · simp [h0]
        · simp [hP]
      rw [d, up, down, low, high, tridiagonalEntry, ite_eq_left rfl]
      ring
    · have p0 : P i (i + 1) = m i (i + 1) := by simp [hP]
      have p1 : P i (i + 1 + 1) = m i (i + 1 + 1) := by
        simp only [hP]
        rw [ite_eq_left (by omega)]
      have p2 : P i (i + 1 - 1) = 0 := by simp [hP]
      have p3 : P (i + 1) (i + 1) = 0 := by simp [hP]
      have p4 : a i * P (i - 1) (i + 1) = a i * m (i - 1) (i + 1) := by
        simp only [hP]
        rw [ite_eq_left (by omega)]
      rw [p0, p1, p2, p3, p4, tridiagonalEntry, ite_eq_right (by omega : ¬ i + 1 = i),
        ite_eq_left rfl]
      simp only [add_tsub_cancel_right] at Cik ⊢
      linear_combination Cik
    · have lt : ∀ r s : ℕ, r < s → P r s = m r s := fun r s h => by
        simp only [hP]
        rw [ite_eq_left h]
      have p4 : a i * P (i - 1) k = a i * m (i - 1) k := by rw [lt _ _ (by omega)]
      rw [lt i k (by omega), lt i (k + 1) (by omega), lt i (k - 1) (by omega),
        lt (i + 1) k (by omega), p4, tridiagonalEntry, ite_eq_right (by omega : ¬ k = i),
        ite_eq_right (by omega : ¬ k = i + 1), ite_eq_right (by omega : ¬ i = k + 1)]
      linear_combination Cik
  -- both sides are symmetric
  have Lt : (tridiagonal N a b)ᵀ = tridiagonal N a b :=
    Matrix.ext fun i k => by simp [tridiagonal, tridiagonalEntry_comm (k : ℕ)]
  have Pt : (upperSubLower M)ᵀ = -upperSubLower M := by
    ext i k
    simp only [transpose_apply, Matrix.neg_apply, Pe, hP, mc (k : ℕ)]
    split_ifs <;> first | (exfalso; omega) | simp
  have sym : (upperSubLower M * tridiagonal N a b
      - tridiagonal N a b * upperSubLower M).IsSymm := by
    rw [IsSymm, transpose_sub, transpose_mul, transpose_mul, Lt, Pt, Matrix.mul_neg,
      Matrix.neg_mul, neg_sub_neg]
  ext i k
  rcases le_total (i : ℕ) k with h | h
  · exact upper i k h
  · rw [← sym.apply i k, upper k i h, tridiagonal, of_apply, tridiagonalEntry_comm]

end PhysicsMath.Mathematics

module

public import PhysicsMath.Mathematics.AnomalyTraces

/-!
# The antisymmetric square of a matrix

A matrix `M` acts on antisymmetric tensors of rank two by `Ψ ↦ M Ψ + Ψ Mᵀ`. In the basis
`e_i ⊗ e_j - e_j ⊗ e_i`, `i < j`, this is the matrix `antisymmSquare M`. It respects
commutators, and in dimension `n` the traces of its powers are
`tr = (n - 1) tr M`, `tr ²= (n - 2) tr M² + (tr M)²`, `tr ³ = (n - 4) tr M³ + 3 tr M tr M²`.
Pure mathematics; no physical assumption is used.

## Main definitions
- `OrderedPairs n`, `antisymmSquare M`

## Main results
- `antisymmSquare_apply`, `antisymmSquare_add`, `antisymmSquare_sub`, `antisymmSquare_smul`,
  `antisymmSquare_commutator`
- `trace_antisymmSquare`, `trace_antisymmSquare_pow_two`, `trace_antisymmSquare_pow_three`
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace PhysicsMath.Mathematics

/-- The labels `i < j` of the basis of the antisymmetric tensors. -/
abbrev OrderedPairs (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The matrix of `Ψ ↦ M Ψ + Ψ Mᵀ` on antisymmetric `Ψ`. -/
def antisymmSquare (M : Matrix (Fin n) (Fin n) R) :
    Matrix (OrderedPairs n) (OrderedPairs n) R :=
  of fun x y =>
    (M ⊗ₖ (1 : Matrix (Fin n) (Fin n) R) + (1 : Matrix (Fin n) (Fin n) R) ⊗ₖ M) x.1 y.1
      - (M ⊗ₖ (1 : Matrix (Fin n) (Fin n) R) + (1 : Matrix (Fin n) (Fin n) R) ⊗ₖ M) x.1 y.1.swap

/-- The vectors `e_i ⊗ e_j - e_j ⊗ e_i`. -/
private def emb : Matrix (Fin n × Fin n) (OrderedPairs n) R :=
  of fun a y => (if a = y.1 then 1 else 0) - (if a = y.1.swap then 1 else 0)

/-- The coordinates `(i, j)` with `i < j`. -/
private def proj : Matrix (OrderedPairs n) (Fin n × Fin n) R :=
  of fun x a => if a = x.1 then 1 else 0

private noncomputable def kron (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  M ⊗ₖ (1 : Matrix (Fin n) (Fin n) R) + (1 : Matrix (Fin n) (Fin n) R) ⊗ₖ M

private theorem kron_swap (M : Matrix (Fin n) (Fin n) R) (a b : Fin n × Fin n) :
    kron M a.swap b.swap = kron M a b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [kron, Prod.swap_prod_mk, Matrix.add_apply, kroneckerMap_apply]
  ring

private theorem kron_pow_swap (M : Matrix (Fin n) (Fin n) R) (k : ℕ) (a b : Fin n × Fin n) :
    (kron M ^ k) a.swap b.swap = (kron M ^ k) a b := by
  have h : (kron M).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) = kron M := by
    ext x y
    exact kron_swap M x y
  have hk : (kron M ^ k).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) = kron M ^ k := by
    induction k with
    | zero => rw [pow_zero, submatrix_one_equiv]
    | succ k ih =>
      rw [pow_succ, ← submatrix_mul_equiv _ _ _ (Equiv.prodComm (Fin n) (Fin n)), ih, h]
  exact congrFun (congrFun hk a) b

private theorem mul_emb (A : Matrix (Fin n × Fin n) (Fin n × Fin n) R) (a : Fin n × Fin n)
    (y : OrderedPairs n) : (A * emb : Matrix _ (OrderedPairs n) R) a y
      = A a y.1 - A a y.1.swap := by
  simp only [Matrix.mul_apply, emb, of_apply, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem proj_mul (A : Matrix (Fin n × Fin n) (OrderedPairs n) R) (x y : OrderedPairs n) :
    (proj * A : Matrix (OrderedPairs n) (OrderedPairs n) R) x y = A x.1 y := by
  simp only [Matrix.mul_apply, proj, of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private theorem swap_ne (x y : OrderedPairs n) : x.1 ≠ y.1.swap := fun h => by
  have hx := x.2
  rw [h] at hx
  exact lt_asymm y.2 hx

private theorem proj_mul_emb :
    (proj * emb : Matrix (OrderedPairs n) (OrderedPairs n) R) = 1 := by
  ext x y
  rw [proj_mul, Matrix.one_apply]
  simp only [emb, of_apply, ite_eq_right (swap_ne x y), sub_zero, Subtype.val_inj]

private theorem antisymmSquare_eq (M : Matrix (Fin n) (Fin n) R) :
    antisymmSquare M = proj * (kron M * emb) := by
  ext x y
  rw [proj_mul, mul_emb]
  simp only [antisymmSquare, of_apply, kron]

private theorem emb_mul_antisymmSquare (M : Matrix (Fin n) (Fin n) R) :
    (emb * antisymmSquare M : Matrix _ (OrderedPairs n) R) = kron M * emb := by
  ext a y
  set v : Fin n × Fin n → R := fun b => (kron M * emb : Matrix _ (OrderedPairs n) R) b y with hv
  have hanti : ∀ b, v b.swap = -v b := fun b => by
    have h1 := kron_swap M b y.1.swap
    have h2 := kron_swap M b y.1
    rw [Prod.swap_swap] at h1
    simp only [hv, mul_emb]
    rw [h1, h2, neg_sub]
  have hdiag : ∀ i, v (i, i) = 0 := fun i => by
    have h1 := kron_swap M (i, i) y.1
    simp only [Prod.swap_prod_mk] at h1
    simp only [hv, mul_emb, h1, sub_self]
  have hw : ∀ x : OrderedPairs n, antisymmSquare M x y = v x.1 := fun x => by
    rw [antisymmSquare_eq, proj_mul]
  have hsum : (emb * antisymmSquare M : Matrix _ (OrderedPairs n) R) a y
      = ∑ x : OrderedPairs n,
        ((if a = x.1 then 1 else 0) - (if a = x.1.swap then 1 else 0)) * v x.1 := by
    simp only [Matrix.mul_apply, emb, of_apply, hw]
  rw [hsum]
  rw [← show v a = (kron M * emb : Matrix _ (OrderedPairs n) R) a y from congrFun hv a]
  rcases lt_trichotomy a.1 a.2 with h | h | h
  · rw [Finset.sum_eq_single ⟨a, h⟩]
    · rw [ite_eq_left rfl, ite_eq_right (swap_ne ⟨a, h⟩ ⟨a, h⟩), sub_zero, one_mul]
    · intro x _ hx
      have h1 : a ≠ x.1 := fun e => hx (Subtype.ext e.symm)
      have h2 : a ≠ x.1.swap := swap_ne ⟨a, h⟩ x
      rw [ite_eq_right h1, ite_eq_right h2, sub_zero, zero_mul]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  · have e : a = (a.1, a.1) := Prod.ext rfl h.symm
    rw [e, hdiag]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h1 : (a.1, a.1) ≠ x.1 := fun e' => x.2.ne (by rw [← e'])
    have h2 : (a.1, a.1) ≠ x.1.swap := fun e' => x.2.ne (by
      have h3 := congrArg Prod.fst e'
      have h4 := congrArg Prod.snd e'
      rw [Prod.fst_swap] at h3
      rw [Prod.snd_swap] at h4
      exact h4.symm.trans h3)
    rw [ite_eq_right h1, ite_eq_right h2, sub_zero, zero_mul]
  · have hs : a.swap.1 < a.swap.2 := h
    rw [Finset.sum_eq_single ⟨a.swap, hs⟩]
    · have h1 : a ≠ a.swap := fun e => h.ne (congrArg Prod.fst e).symm
      rw [ite_eq_right h1, ite_eq_left (Prod.swap_swap a).symm, zero_sub, neg_one_mul]
      rw [hanti, neg_neg]
    · intro x _ hx
      have h1 : a ≠ x.1 := fun e => lt_asymm h (e ▸ x.2)
      have h2 : a ≠ x.1.swap := fun e =>
        hx (Subtype.ext (show x.1 = a.swap by simp only [e, Prod.swap_swap]))
      rw [ite_eq_right h1, ite_eq_right h2, sub_zero, zero_mul]
    · exact fun h' => absurd (Finset.mem_univ _) h'

private theorem antisymmSquare_pow (M : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    antisymmSquare M ^ k = proj * (kron M ^ k * emb) := by
  have h : ∀ k, (emb * antisymmSquare M ^ k : Matrix _ (OrderedPairs n) R)
      = kron M ^ k * emb := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.one_mul]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
        emb_mul_antisymmSquare, ← Matrix.mul_assoc]
  rw [← h, ← Matrix.mul_assoc, proj_mul_emb, Matrix.one_mul]

/-- A sum over the pairs `i < j` of a symmetric function that vanishes on the diagonal. -/
private theorem two_mul_sum_orderedPairs (f : Fin n × Fin n → R) (hs : ∀ a, f a.swap = f a)
    (h0 : ∀ i, f (i, i) = 0) : 2 * ∑ x : OrderedPairs n, f x.1 = ∑ a, f a := by
  have h1 : ∑ x : OrderedPairs n, f x.1 = ∑ a, if a.1 < a.2 then f a else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun a => by simp) f).symm
  have h2 : ∑ a : Fin n × Fin n, (if a.1 < a.2 then f a else 0)
      = ∑ a : Fin n × Fin n, if a.2 < a.1 then f a else 0 :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun a => by
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hs]
  rw [two_mul, h1]
  nth_rw 2 [h2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases lt_trichotomy a.1 a.2 with h | h | h
  · rw [ite_eq_left h, ite_eq_right (lt_asymm h), add_zero]
  · have e : a = (a.1, a.1) := Prod.ext rfl h.symm
    rw [ite_eq_right h.not_lt, ite_eq_right h.not_gt, add_zero, e, h0]
  · rw [ite_eq_right (lt_asymm h), ite_eq_left h, zero_add]

private theorem two_mul_trace_antisymmSquare_pow (M : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    2 * trace (antisymmSquare M ^ k)
      = trace (kron M ^ k) - ∑ a, (kron M ^ k) a a.swap := by
  have h : trace (antisymmSquare M ^ k)
      = ∑ x : OrderedPairs n, ((kron M ^ k) x.1 x.1 - (kron M ^ k) x.1 x.1.swap) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [diag_apply, antisymmSquare_pow, proj_mul, mul_emb]
  rw [h, two_mul_sum_orderedPairs (fun a => (kron M ^ k) a a - (kron M ^ k) a a.swap),
    Finset.sum_sub_distrib]
  · rfl
  · intro a
    have h1 := kron_pow_swap M k a a
    have h2 := kron_pow_swap M k a a.swap
    rw [Prod.swap_swap] at h2 ⊢
    rw [h1, h2]
  · intro i
    simp only [Prod.swap_prod_mk, sub_self]

/-- `∑_{a b} (A ⊗ B)_{(a,b),(b,a)} = tr (A B)`. -/
private theorem sum_kronecker_swap (A B : Matrix (Fin n) (Fin n) R) :
    ∑ a : Fin n × Fin n, (A ⊗ₖ B) a a.swap = trace (A * B) := by
  simp only [Fintype.sum_prod_type, trace, diag_apply, Matrix.mul_apply, kroneckerMap_apply,
    Prod.swap_prod_mk]

/-- The entries of the antisymmetric square. -/
theorem antisymmSquare_apply (M : Matrix (Fin n) (Fin n) R) (x y : OrderedPairs n) :
    antisymmSquare M x y
      = M x.1.1 y.1.1 * (if x.1.2 = y.1.2 then 1 else 0)
        + (if x.1.1 = y.1.1 then 1 else 0) * M x.1.2 y.1.2
        - (M x.1.1 y.1.2 * (if x.1.2 = y.1.1 then 1 else 0)
          + (if x.1.1 = y.1.2 then 1 else 0) * M x.1.2 y.1.1) := by
  simp only [antisymmSquare, of_apply, Matrix.add_apply, kroneckerMap_apply]
  simp only [Matrix.one_apply, Prod.fst_swap, Prod.snd_swap]

/-! ### The traces -/

theorem antisymmSquare_add (M N : Matrix (Fin n) (Fin n) R) :
    antisymmSquare (M + N) = antisymmSquare M + antisymmSquare N := by
  ext x y
  simp only [antisymmSquare, of_apply, Matrix.add_apply, add_kronecker, kronecker_add]
  ring

theorem antisymmSquare_sub (M N : Matrix (Fin n) (Fin n) R) :
    antisymmSquare (M - N) = antisymmSquare M - antisymmSquare N := by
  have h := antisymmSquare_add (M - N) N
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem antisymmSquare_smul {S : Type*} [Monoid S] [DistribMulAction S R] [IsScalarTower S R R]
    [SMulCommClass S R R] (c : S) (M : Matrix (Fin n) (Fin n) R) :
    antisymmSquare (c • M) = c • antisymmSquare M := by
  ext x y
  simp only [antisymmSquare, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_kronecker,
    kronecker_smul, ← smul_add, ← smul_sub]

private theorem kron_commutator (M N : Matrix (Fin n) (Fin n) R) :
    kron (M * N - N * M) = kron M * kron N - kron N * kron M := by
  have h1 : ∀ A B : Matrix (Fin n) (Fin n) R, (A - B) ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)
      = A ⊗ₖ 1 - B ⊗ₖ 1 := fun A B => by
    ext x y
    simp only [kroneckerMap_apply, Matrix.sub_apply, sub_mul]
  have h2 : ∀ A B : Matrix (Fin n) (Fin n) R, (1 : Matrix (Fin n) (Fin n) R) ⊗ₖ (A - B)
      = 1 ⊗ₖ A - 1 ⊗ₖ B := fun A B => by
    ext x y
    simp only [kroneckerMap_apply, Matrix.sub_apply, mul_sub]
  simp only [kron, h1, h2, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]
  abel

/-- **The antisymmetric square respects commutators**: it is a representation of the Lie algebra
of matrices. -/
theorem antisymmSquare_commutator (M N : Matrix (Fin n) (Fin n) R) :
    antisymmSquare (M * N - N * M)
      = antisymmSquare M * antisymmSquare N - antisymmSquare N * antisymmSquare M := by
  have h : ∀ A B : Matrix (Fin n) (Fin n) R,
      antisymmSquare A * antisymmSquare B = proj * (kron A * kron B * emb) := fun A B => by
    conv_lhs => rw [antisymmSquare_eq A]
    rw [Matrix.mul_assoc, Matrix.mul_assoc (kron A), emb_mul_antisymmSquare,
      ← Matrix.mul_assoc (kron A)]
  rw [h, h, antisymmSquare_eq, kron_commutator, Matrix.sub_mul, Matrix.mul_sub]

theorem trace_antisymmSquare [Invertible (2 : R)] (M : Matrix (Fin n) (Fin n) R) :
    trace (antisymmSquare M) = ((n : R) - 1) * trace M := by
  have h := two_mul_trace_antisymmSquare_pow M 1
  have h1 : trace (kron M) = 2 * n * trace M := by
    rw [kron, trace_kronecker_sum, Fintype.card_fin]
    ring
  have h2 : ∑ a, kron M a a.swap = 2 * trace M := by
    simp only [kron, Matrix.add_apply, Finset.sum_add_distrib, sum_kronecker_swap,
      Matrix.mul_one, Matrix.one_mul]
    ring
  rw [pow_one, pow_one, h1, h2] at h
  apply (isUnit_of_invertible (2 : R)).mul_left_cancel
  rw [h]
  ring

theorem trace_antisymmSquare_pow_two [Invertible (2 : R)] (M : Matrix (Fin n) (Fin n) R) :
    trace (antisymmSquare M ^ 2) = ((n : R) - 2) * trace (M ^ 2) + trace M ^ 2 := by
  have h := two_mul_trace_antisymmSquare_pow M 2
  have h1 : trace (kron M ^ 2) = 2 * n * trace (M ^ 2) + 2 * trace M ^ 2 := by
    rw [kron, trace_kronecker_sum_pow_two, Fintype.card_fin]
    ring
  have h2 : ∑ a, (kron M ^ 2) a a.swap = 4 * trace (M ^ 2) := by
    have e : kron M ^ 2 = (M ^ 2) ⊗ₖ 1 + M ⊗ₖ M + M ⊗ₖ M + 1 ⊗ₖ (M ^ 2) := by
      simp only [kron, pow_two, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one]
      abel
    simp only [e, Matrix.add_apply, Finset.sum_add_distrib, sum_kronecker_swap, Matrix.mul_one,
      Matrix.one_mul, ← pow_two]
    ring
  rw [h1, h2] at h
  apply (isUnit_of_invertible (2 : R)).mul_left_cancel
  rw [h]
  ring

theorem trace_antisymmSquare_pow_three [Invertible (2 : R)] (M : Matrix (Fin n) (Fin n) R) :
    trace (antisymmSquare M ^ 3)
      = ((n : R) - 4) * trace (M ^ 3) + 3 * trace M * trace (M ^ 2) := by
  have h := two_mul_trace_antisymmSquare_pow M 3
  have h1 : trace (kron M ^ 3) = 2 * n * trace (M ^ 3) + 6 * trace M * trace (M ^ 2) := by
    rw [kron, trace_kronecker_sum_pow_three, Fintype.card_fin]
    ring
  have h2 : ∑ a, (kron M ^ 3) a a.swap = 8 * trace (M ^ 3) := by
    have e : kron M ^ 3 = (M ^ 3) ⊗ₖ 1 + (M ^ 2) ⊗ₖ M + (M ^ 2) ⊗ₖ M + (M ^ 2) ⊗ₖ M
        + M ⊗ₖ (M ^ 2) + M ⊗ₖ (M ^ 2) + M ⊗ₖ (M ^ 2) + 1 ⊗ₖ (M ^ 3) := by
      simp only [kron, pow_succ, pow_zero, Matrix.one_mul, Matrix.add_mul, Matrix.mul_add,
        ← mul_kronecker_mul, Matrix.mul_one]
      abel
    have c1 : M ^ 2 * M = M ^ 3 := (pow_succ M 2).symm
    have c2 : M * M ^ 2 = M ^ 3 := (pow_succ' M 2).symm
    simp only [e, Matrix.add_apply, Finset.sum_add_distrib, sum_kronecker_swap, Matrix.mul_one,
      Matrix.one_mul, c1, c2]
    ring
  rw [h1, h2] at h
  apply (isUnit_of_invertible (2 : R)).mul_left_cancel
  rw [h]
  ring

end PhysicsMath.Mathematics

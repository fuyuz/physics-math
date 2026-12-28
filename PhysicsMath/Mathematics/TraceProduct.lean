module

public import PhysicsMath.Mathematics.TracePower

/-!
# The trace of a product of matrices as a sum over cycles

`tr (B_0 ⋯ B_{M-1})` is the sum over all cycles `f` of the products of the entries
`B_t (f t) (f (t+1))`. Applied to a power of a matrix with two diagonal matrices inserted, it
gives the expectation of a product of two observables at two times. Pure algebra; no physical
assumption is used.

## Main results
- `trace_prod_ofFn`: the trace of a product of `M` matrices
- `trace_diagonal_pow_diagonal_pow`: `tr (D A^m D' A^k)`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset

variable {m R : Type*} [Fintype m] [DecidableEq m] [CommSemiring R]

/-- The entries of a product of matrices, as a sum over the paths from `i` to `k`. -/
theorem prod_ofFn_apply_eq_sum_paths (n : ℕ) (B : Fin (n + 1) → Matrix m m R) (i k : m) :
    (List.ofFn B).prod i k
      = ∑ g : Fin n → m, ∏ t : Fin (n + 1),
          B t (Fin.cons (α := fun _ => m) i g t) (Fin.snoc (α := fun _ => m) g k t) := by
  induction n generalizing i with
  | zero => simp [Fin.snoc]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply,
      ← (Fin.consEquiv fun _ : Fin (n + 1) => m).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [ih _ j, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [Fin.prod_univ_succ (n := n + 1)]
    simp only [Fin.consEquiv_apply, ← Fin.cons_snoc_eq_snoc_cons, Fin.cons_zero, Fin.cons_succ]

/-- **The trace of a product is a sum over cycles.** -/
theorem trace_prod_ofFn (M : ℕ) [NeZero M] (B : Fin M → Matrix m m R) :
    (List.ofFn B).prod.trace = ∑ f : Fin M → m, ∏ t : Fin M, B t (f t) (f (t + 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  rw [trace, ← (Fin.consEquiv fun _ : Fin (n + 1) => m).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, prod_ofFn_apply_eq_sum_paths]
  refine sum_congr rfl fun g _ => prod_congr rfl fun t _ => ?_
  rw [Fin.consEquiv_apply]
  congr 1
  induction t using Fin.lastCases with
  | last => rw [Fin.snoc_last, Fin.last_add_one, Fin.cons_zero]
  | cast s => rw [Fin.snoc_castSucc, Fin.coeSucc_eq_succ, Fin.cons_succ]

/-- **A power with two diagonal insertions** as a sum over cycles: the functions `u` and `v` are
evaluated at the times `0` and `a + 1`. -/
theorem trace_diagonal_pow_diagonal_pow (A : Matrix m m R) (u v : m → R) (a b : ℕ) :
    (diagonal u * A ^ (a + 1) * diagonal v * A ^ (b + 1)).trace
      = ∑ f : Fin (a + 1 + (b + 1)) → m,
          (∏ t, A (f t) (f (t + 1))) * (u (f 0) * v (f (Fin.natAdd (a + 1) 0))) := by
  set w : Fin (a + 1 + (b + 1)) → m → R := fun t x =>
    (if t = 0 then u x else 1) * (if t = Fin.natAdd (a + 1) 0 then v x else 1) with hw
  have hne : Fin.natAdd (a + 1) (0 : Fin (b + 1)) ≠ 0 := fun h => by
    simpa using congrArg Fin.val h
  have hhead : ∀ (n : ℕ) (d : m → R),
      (List.ofFn fun t : Fin (n + 1) => (if t = 0 then diagonal d else 1) * A).prod
        = diagonal d * A ^ (n + 1) := by
    intro n d
    have htail : (fun i : Fin n => (if i.succ = 0 then diagonal d else 1) * A)
        = fun _ => A := funext fun i => by
      rw [ite_eq_right (Fin.succ_ne_zero i), Matrix.one_mul]
    rw [List.ofFn_succ, List.prod_cons, htail, List.ofFn_const, List.prod_replicate,
      ite_eq_left rfl, Matrix.mul_assoc, ← pow_succ']
  have hprod : (List.ofFn fun t => diagonal (w t) * A).prod
      = diagonal u * A ^ (a + 1) * diagonal v * A ^ (b + 1) := by
    have h1 : ∀ i : Fin (a + 1),
        diagonal (w (Fin.castLE (Nat.le_add_right (a + 1) (b + 1)) i)) * A
          = (if i = 0 then diagonal u else 1) * A := by
      intro i
      have h0 : Fin.castLE (Nat.le_add_right (a + 1) (b + 1)) i = 0 ↔ i = 0 := by
        rw [Fin.ext_iff, Fin.val_castLE, Fin.val_zero, Fin.val_eq_zero_iff]
      have h2 : Fin.castLE (Nat.le_add_right (a + 1) (b + 1)) i ≠ Fin.natAdd (a + 1) 0 :=
        fun h => by
          have h' := congrArg Fin.val h
          simp only [Fin.val_castLE, Fin.val_natAdd, Fin.val_zero, add_zero] at h'
          exact i.isLt.ne h'
      simp only [hw, h0, h2, ite_false, mul_one]
      split_ifs <;> simp
    have h2 : ∀ i : Fin (b + 1), diagonal (w (Fin.natAdd (a + 1) i)) * A
        = (if i = 0 then diagonal v else 1) * A := by
      intro i
      have h0 : Fin.natAdd (a + 1) i ≠ 0 := fun h => by
        have h' := congrArg Fin.val h
        simp at h'
      have h3 : Fin.natAdd (a + 1) i = Fin.natAdd (a + 1) 0 ↔ i = 0 := Fin.natAdd_inj _
      simp only [hw, h0, h3, ite_false, one_mul]
      split_ifs <;> simp
    rw [List.ofFn_add, List.prod_append]
    simp only [h1, h2, hhead, Matrix.mul_assoc]
  rw [← hprod, trace_prod_ofFn]
  refine sum_congr rfl fun f _ => ?_
  simp only [diagonal_mul]
  rw [prod_mul_distrib, mul_comm]
  congr 1
  simp only [hw, prod_mul_distrib, Fintype.prod_ite_eq']

end PhysicsMath.Mathematics

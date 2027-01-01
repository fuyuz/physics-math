module

public import PhysicsMath.QuantumMechanics.QuantumCircuits.DualUnitary
public import PhysicsMath.QuantumMechanics.QuantumCircuits.Gates

/-!
# The partial trace over one site, and what a dual-unitary gate does to it

The partial trace over the site `x` of an operator of a lattice system, `tr_x O ⊗ 1`, and one
exact identity: if `O` does not act on the second site `y` of a dual-unitary gate `g` on `(x, y)`,
then `tr_y (g† O g) = tr_x O`. The gates and operators are inputs; no new physical assumption is
used.

## Main definitions
- `siteTrace x O`: the partial trace over the site `x`, times `1`
- `siteBlock x O i j`: the block `⟨i| O |j⟩`, times `1`

## Main results
- `onPair_kronecker`, `siteTrace_onPair`: two-site operators
- `siteTrace_gate`: **`tr_y (g† O g) = tr_x O`**
- `siteTrace_apply`, `isSupportedOn_siteTrace`: matrix elements and support

## Not covered
Partial traces over several sites at once (`ManyBody.partialTrace`).

## References
- B. Bertini, P. Kos, T. Prosen, *Exact correlation functions for dual-unitary lattice models in
  1+1 dimensions*, Phys. Rev. Lett. **123**, 210601 (2019)
-/

@[expose] public section

open Matrix Finset
open scoped Kronecker

namespace PhysicsMath.QuantumMechanics.QuantumCircuits

open ManyBody Mathematics

variable {Λ α : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype α] [DecidableEq α]

/-! ### The partial trace over one site -/

/-- The operators of a site commute with every operator that does not act on the site. -/
theorem commute_onSite_of_notMem {x : Λ} {X : Finset Λ} {W : SiteOp Λ α}
    (hW : IsSupportedOn X W) (hx : x ∉ X) (m : Matrix α α ℂ) :
    Commute (onSite (Q := fun _ : Λ => α) x m) W :=
  (isSupportedOn_onSite (Q := fun _ : Λ => α) x m).commute hW (disjoint_singleton_left.2 hx)

theorem commute_onSite_of_ne {x y : Λ} (h : x ≠ y) (a b : Matrix α α ℂ) :
    Commute (onSite (Q := fun _ : Λ => α) x a) (onSite (Q := fun _ : Λ => α) y b) :=
  commute_onSite_of_notMem (isSupportedOn_onSite (Q := fun _ : Λ => α) y b)
    (notMem_singleton.2 h) a

/-- The **partial trace over the site `x`**, times the identity of this site:
`∑_{ij} E_ij O E_ji = (tr_x O) ⊗ 1`. -/
noncomputable def siteTrace (x : Λ) (O : SiteOp Λ α) : SiteOp Λ α :=
  ∑ i, ∑ j, onSite (Q := fun _ : Λ => α) x (single i j 1) * O
    * onSite (Q := fun _ : Λ => α) x (single j i 1)

/-- The block `⟨i| O |j⟩` of an operator with respect to the site `x`, times the identity. -/
noncomputable def siteBlock (x : Λ) (O : SiteOp Λ α) (i j : α) : SiteOp Λ α :=
  ∑ k, onSite (Q := fun _ : Λ => α) x (single k i 1) * O
    * onSite (Q := fun _ : Λ => α) x (single j k 1)

/-- The matrix units of a site. -/
theorem onSite_single_mul (x : Λ) (i j k l : α) :
    onSite (Q := fun _ : Λ => α) x (single i j 1) * onSite (Q := fun _ : Λ => α) x (single k l 1)
      = if j = k then onSite (Q := fun _ : Λ => α) x (single i l 1) else 0 := by
  rw [← map_mul]
  split_ifs with h
  · subst h
    rw [single_mul_single_same, one_mul]
  · rw [single_mul_single_of_ne _ _ _ _ h, map_zero]

/-- The diagonal matrix units of a site add up to the identity. -/
theorem sum_onSite_single (x : Λ) :
    ∑ i, onSite (Q := fun _ : Λ => α) x (single i i 1) = 1 := by
  rw [← map_sum, sum_single_one, map_one]

/-- An operator is the sum of the matrix units of a site times its blocks. -/
theorem sum_onSite_mul_siteBlock (x : Λ) (O : SiteOp Λ α) :
    ∑ i, ∑ j, onSite (Q := fun _ : Λ => α) x (single i j 1) * siteBlock x O i j = O := by
  have h : ∀ i j, onSite (Q := fun _ : Λ => α) x (single i j 1) * siteBlock x O i j
      = onSite (Q := fun _ : Λ => α) x (single i i 1) * O
        * onSite (Q := fun _ : Λ => α) x (single j j 1) := fun i j => by
    rw [siteBlock, mul_sum, sum_eq_single j]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, onSite_single_mul, ite_eq_left rfl]
    · intro k _ hk
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, onSite_single_mul, ite_eq_right hk.symm,
        Matrix.zero_mul, Matrix.zero_mul]
    · simp
  simp only [h, ← mul_sum, sum_onSite_single, mul_one]
  rw [← sum_mul, sum_onSite_single, one_mul]

/-- The blocks do not act on the site. -/
theorem commute_siteBlock (x : Λ) (O : SiteOp Λ α) (i j : α) (m : Matrix α α ℂ) :
    Commute (onSite (Q := fun _ : Λ => α) x m) (siteBlock x O i j) := by
  have h : ∀ a b : α,
      Commute (onSite (Q := fun _ : Λ => α) x (single a b 1)) (siteBlock x O i j) := by
    intro a b
    have h1 : onSite (Q := fun _ : Λ => α) x (single a b 1) * siteBlock x O i j
        = onSite (Q := fun _ : Λ => α) x (single a i 1) * O
          * onSite (Q := fun _ : Λ => α) x (single j b 1) := by
      rw [siteBlock, mul_sum, sum_eq_single b]
      · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, onSite_single_mul, ite_eq_left rfl]
      · intro k _ hk
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, onSite_single_mul, ite_eq_right hk.symm,
          Matrix.zero_mul, Matrix.zero_mul]
      · simp
    have h2 : siteBlock x O i j * onSite (Q := fun _ : Λ => α) x (single a b 1)
        = onSite (Q := fun _ : Λ => α) x (single a i 1) * O
          * onSite (Q := fun _ : Λ => α) x (single j b 1) := by
      rw [siteBlock, sum_mul, sum_eq_single a]
      · rw [Matrix.mul_assoc, onSite_single_mul, ite_eq_left rfl]
      · intro k _ hk
        rw [Matrix.mul_assoc, onSite_single_mul, ite_eq_right hk, Matrix.mul_zero]
      · simp
    exact h1.trans h2.symm
  conv => arg 1; rw [matrix_eq_sum_single m, map_sum]
  refine Commute.sum_left _ _ _ fun a _ => ?_
  rw [map_sum]
  refine Commute.sum_left _ _ _ fun b _ => ?_
  have e : single a b (m a b) = m a b • single a b (1 : ℂ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact (h a b).smul_left _

/-- The partial trace is the sum of the diagonal blocks. -/
theorem siteTrace_eq_sum_siteBlock (x : Λ) (O : SiteOp Λ α) :
    siteTrace x O = ∑ i, siteBlock x O i i := by
  rw [siteTrace, sum_comm]
  rfl

/-- The partial trace over `x` of `W · b_x` with `W` away from `x`, in the form used below. -/
theorem siteTrace_onSite (x : Λ) (m : Matrix α α ℂ) :
    siteTrace x (onSite (Q := fun _ : Λ => α) x m) = m.trace • 1 := by
  have h : ∀ i j : α, single i j (1 : ℂ) * m * single j i 1 = m j j • single i i 1 := by
    intro i j
    rw [single_mul_mul_single, one_mul, mul_one, smul_single, smul_eq_mul, mul_one]
  simp only [siteTrace, ← map_mul, h]
  rw [sum_comm]
  simp only [← smul_sum, map_smul, sum_onSite_single, ← sum_smul]
  rfl

/-- The trace of the partial trace is `d` times the trace. -/
theorem trace_siteTrace (x : Λ) (O : SiteOp Λ α) :
    (siteTrace x O).trace = Fintype.card α * O.trace := by
  have h : ∀ i j : α, (onSite (Q := fun _ : Λ => α) x (single i j 1) * O
        * onSite (Q := fun _ : Λ => α) x (single j i 1)).trace
      = (onSite (Q := fun _ : Λ => α) x (single j j 1) * O).trace := fun i j => by
    rw [trace_mul_cycle, onSite_single_mul, ite_eq_left rfl]
  simp only [siteTrace, trace_sum, h]
  rw [sum_const, card_univ, nsmul_eq_mul, ← trace_sum, ← sum_mul, sum_onSite_single, one_mul]

/-- The partial trace can be taken past a factor that commutes with the operators of the site. -/
theorem siteTrace_mul_of_commute {x : Λ} {W : SiteOp Λ α}
    (hW : ∀ m : Matrix α α ℂ, Commute (onSite (Q := fun _ : Λ => α) x m) W) (O : SiteOp Λ α) :
    siteTrace x (O * W) = siteTrace x O * W := by
  simp only [siteTrace, sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_assoc, (hW _).eq]

theorem siteTrace_mul_of_commute_left {x : Λ} {W : SiteOp Λ α}
    (hW : ∀ m : Matrix α α ℂ, Commute (onSite (Q := fun _ : Λ => α) x m) W) (O : SiteOp Λ α) :
    siteTrace x (W * O) = W * siteTrace x O := by
  simp only [siteTrace, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_assoc, (hW _).eq]
  simp only [Matrix.mul_assoc]

theorem siteTrace_sum {ι : Type*} (s : Finset ι) (x : Λ) (O : ι → SiteOp Λ α) :
    siteTrace x (∑ k ∈ s, O k) = ∑ k ∈ s, siteTrace x (O k) := by
  simp only [siteTrace, mul_sum, sum_mul]
  symm
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

theorem siteTrace_add (x : Λ) (O P : SiteOp Λ α) :
    siteTrace x (O + P) = siteTrace x O + siteTrace x P := by
  simp only [siteTrace, mul_add, add_mul, sum_add_distrib]

theorem siteTrace_smul (c : ℂ) (x : Λ) (O : SiteOp Λ α) :
    siteTrace x (c • O) = c • siteTrace x O := by
  simp only [siteTrace, Matrix.mul_smul, Matrix.smul_mul, smul_sum]

/-! ### A gate on two sites -/

/-- `a ⊗ b` on the sites `x`, `y` is the product of `a` on `x` and `b` on `y`. -/
theorem onPair_kronecker {x y : Λ} (h : x ≠ y) (a b : Matrix α α ℂ) :
    onPair h (a ⊗ₖ b)
      = onSite (Q := fun _ : Λ => α) x a * onSite (Q := fun _ : Λ => α) y b := by
  have hs : ∀ (z : Λ) (c : Matrix α α ℂ), onSite (Q := fun _ : Λ => α) z c
      = onSites {z} (Matrix.of fun i j => c (i ⟨z, mem_singleton_self z⟩)
          (j ⟨z, mem_singleton_self z⟩)) := fun z c => by
    ext σ τ
    rw [onSite_apply, onSites_apply]
    simp only [mem_singleton, of_apply]
  ext σ τ
  rw [hs x, hs y, onSites_mul_onSites_apply (disjoint_singleton.2 h), onPair_apply]
  simp only [mem_singleton, of_apply, kroneckerMap_apply]

private theorem onPair_eq_sum {x y : Λ} (h : x ≠ y) (N : Matrix (α × α) (α × α) ℂ) :
    onPair h N = ∑ p : α × α, ∑ q : α × α, N p q • (onSite (Q := fun _ : Λ => α) x
      (single p.1 q.1 1) * onSite (Q := fun _ : Λ => α) y (single p.2 q.2 1)) := by
  conv_lhs => rw [matrix_eq_sum_single N]
  simp only [map_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [← onPair_kronecker h, ← map_smul, single_kronecker_single, mul_one, smul_single,
    smul_eq_mul, mul_one]

/-- The partial trace over the second site of a two-site operator. -/
theorem siteTrace_onPair {x y : Λ} (h : x ≠ y) (N : Matrix (α × α) (α × α) ℂ) :
    siteTrace y (onPair h N) = onSite (Q := fun _ : Λ => α) x (traceSnd N) := by
  have hc : ∀ (a m : Matrix α α ℂ), Commute (onSite (Q := fun _ : Λ => α) y m)
      (onSite (Q := fun _ : Λ => α) x a) := fun a m => commute_onSite_of_ne h.symm m a
  have hN : N = ∑ p : α × α, ∑ q : α × α, N p q • (single p.1 q.1 1 ⊗ₖ single p.2 q.2 1) := by
    conv_lhs => rw [matrix_eq_sum_single N]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [single_kronecker_single, mul_one, smul_single, smul_eq_mul, mul_one]
  have key : ∀ a b : Matrix α α ℂ, siteTrace y (onPair h (a ⊗ₖ b))
      = onSite (Q := fun _ : Λ => α) x (traceSnd (a ⊗ₖ b)) := fun a b => by
    rw [onPair_kronecker, siteTrace_mul_of_commute_left (hc a), siteTrace_onSite,
      traceSnd_kronecker, map_smul, Matrix.mul_smul, Matrix.mul_one]
  have ht : traceSnd N = ∑ p : α × α, ∑ q : α × α,
      N p q • traceSnd (single p.1 q.1 (1 : ℂ) ⊗ₖ single p.2 q.2 (1 : ℂ)) := by
    conv_lhs => rw [hN]
    ext i j
    simp only [traceSnd_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_comm
  conv_lhs => rw [hN]
  rw [ht]
  simp only [map_sum, map_smul, siteTrace_sum, siteTrace_smul, key]

/-- An operator that commutes with the operators of `x` and of `y` commutes with every gate on
these two sites. -/
private theorem commute_onPair {x y : Λ} (h : x ≠ y) {W : SiteOp Λ α}
    (hx : ∀ m : Matrix α α ℂ, Commute (onSite (Q := fun _ : Λ => α) x m) W)
    (hy : ∀ m : Matrix α α ℂ, Commute (onSite (Q := fun _ : Λ => α) y m) W)
    (N : Matrix (α × α) (α × α) ℂ) : Commute (onPair h N) W := by
  rw [onPair_eq_sum h]
  exact Commute.sum_left _ _ _ fun p _ => Commute.sum_left _ _ _ fun q _ =>
    ((hx _).mul_left (hy _)).smul_left _

private theorem onPair_kronecker_one {x y : Λ} (h : x ≠ y) (a : Matrix α α ℂ) :
    onPair h (a ⊗ₖ (1 : Matrix α α ℂ)) = onSite (Q := fun _ : Λ => α) x a := by
  rw [onPair_kronecker, map_one, Matrix.mul_one]

/-- An operator that does not act on the second site, after a gate: a sum over its blocks. -/
private theorem conj_eq_sum {g : Gate Λ α} {O : SiteOp Λ α}
    (hO : ∀ m : Matrix α α ℂ, Commute (onSite (Q := fun _ : Λ => α) g.right m) O) :
    star g.op * O * g.op = ∑ i, ∑ j,
      onPair g.left_ne_right (star g.U * (single i j 1 ⊗ₖ (1 : Matrix α α ℂ)) * g.U)
        * siteBlock g.left O i j := by
  have hyx : ∀ a m : Matrix α α ℂ, Commute (onSite (Q := fun _ : Λ => α) g.right m)
      (onSite (Q := fun _ : Λ => α) g.left a) := fun a m =>
    commute_onSite_of_ne g.left_ne_right.symm m a
  have hblock : ∀ i j (m : Matrix α α ℂ),
      Commute (onSite (Q := fun _ : Λ => α) g.right m) (siteBlock g.left O i j) := fun i j m =>
    Commute.sum_right _ _ _ fun k _ => ((hyx _ m).mul_right (hO m)).mul_right (hyx _ m)
  conv_lhs => rw [← sum_onSite_mul_siteBlock g.left O]
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have hc : Commute g.op (siteBlock g.left O i j) :=
    commute_onPair _ (commute_siteBlock _ _ _ _) (hblock i j) _
  rw [map_mul, map_mul, map_star, onPair_kronecker_one, ← Gate.op]
  simp only [Matrix.mul_assoc]
  rw [hc.symm.eq]

/-- **The step of the induction**: for a dual-unitary gate on `(x, y)` and an operator `O` that
does not act on `y`, `tr_y (g† O g) = tr_x O`. -/
theorem siteTrace_gate {g : Gate Λ α} (hg : IsDualUnitary g.U) {O : SiteOp Λ α}
    (hO : ∀ m : Matrix α α ℂ, Commute (onSite (Q := fun _ : Λ => α) g.right m) O) :
    siteTrace g.right (star g.op * O * g.op) = siteTrace g.left O := by
  have hyx : ∀ a m : Matrix α α ℂ, Commute (onSite (Q := fun _ : Λ => α) g.right m)
      (onSite (Q := fun _ : Λ => α) g.left a) := fun a m =>
    commute_onSite_of_ne g.left_ne_right.symm m a
  have hblock : ∀ i j (m : Matrix α α ℂ),
      Commute (onSite (Q := fun _ : Λ => α) g.right m) (siteBlock g.left O i j) := fun i j m =>
    Commute.sum_right _ _ _ fun k _ => ((hyx _ m).mul_right (hO m)).mul_right (hyx _ m)
  rw [conj_eq_sum hO, siteTrace_sum, siteTrace_eq_sum_siteBlock]
  refine sum_congr rfl fun i _ => ?_
  rw [siteTrace_sum, sum_eq_single i]
  · rw [siteTrace_mul_of_commute (hblock i i), siteTrace_onPair,
      (isDualUnitary_iff _ g.U_mem).1 hg, trace_single_eq_same, one_smul, map_one,
      Matrix.one_mul]
  · intro j _ hj
    rw [siteTrace_mul_of_commute (hblock i j), siteTrace_onPair,
      (isDualUnitary_iff _ g.U_mem).1 hg, trace_single_eq_of_ne _ _ _ (Ne.symm hj), zero_smul,
      map_zero, Matrix.zero_mul]
  · simp

/-- A gate commutes with the partial trace over one of its sites of an operator that does not act
on the other. -/
theorem conj_siteTrace (g : Gate Λ α) {O : SiteOp Λ α}
    (hO : ∀ m : Matrix α α ℂ, Commute (onSite (Q := fun _ : Λ => α) g.right m) O) :
    star g.op * siteTrace g.left O * g.op = siteTrace g.left O := by
  have hc : Commute g.op (siteTrace g.left O) := by
    rw [siteTrace_eq_sum_siteBlock]
    refine commute_onPair _ (fun m => ?_) (fun m => ?_) _
    · exact Commute.sum_right _ _ _ fun i _ => commute_siteBlock _ _ _ _ _
    · refine Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun k _ => ?_
      have hyx := fun a => commute_onSite_of_ne (α := α) g.left_ne_right.symm m a
      exact ((hyx _).mul_right (hO m)).mul_right (hyx _)
  rw [Matrix.mul_assoc, ← hc.eq, ← Matrix.mul_assoc, g.star_op_mul_op, Matrix.one_mul]

/-! ### Matrix elements, supports and traces -/

/-- The matrix elements of the partial trace over one site. -/
theorem siteTrace_apply (x : Λ) (O : SiteOp Λ α) (σ τ : Λ → α) :
    siteTrace x O σ τ
      = if σ x = τ x then ∑ q, O (Function.update σ x q) (Function.update τ x q) else 0 := by
  have hl : ∀ (a : Matrix α α ℂ) (M : SiteOp Λ α) (s t : Λ → α),
      (onSite (Q := fun _ : Λ => α) x a * M) s t
        = ∑ q, a (s x) q * M (Function.update s x q) t := fun a M s t =>
    onSite_mulVec_apply (Q := fun _ : Λ => α) x a (fun s => M s t) s
  have ht : ∀ a : Matrix α α ℂ, (onSite (Q := fun _ : Λ => α) x a)ᵀ
      = onSite (Q := fun _ : Λ => α) x aᵀ := fun a => by
    ext s t
    simp only [transpose_apply, onSite_apply, eq_comm]
  have hr : ∀ (a : Matrix α α ℂ) (M : SiteOp Λ α) (s t : Λ → α),
      (M * onSite (Q := fun _ : Λ => α) x a) s t
        = ∑ q, M s (Function.update t x q) * a q (t x) := fun a M s t => by
    have h : (M * onSite (Q := fun _ : Λ => α) x a) s t
        = (onSite (Q := fun _ : Λ => α) x aᵀ * Mᵀ) t s := by
      rw [← ht, ← transpose_mul, transpose_apply]
    rw [h, hl]
    exact sum_congr rfl fun q _ => by rw [transpose_apply, transpose_apply, mul_comm]
  have h : ∀ i j, (onSite (Q := fun _ : Λ => α) x (single i j 1) * O
        * onSite (Q := fun _ : Λ => α) x (single j i 1)) σ τ
      = if i = σ x then (if i = τ x then O (Function.update σ x j) (Function.update τ x j) else 0)
        else 0 := by
    intro i j
    rw [hr, sum_eq_single j]
    · rw [hl, sum_eq_single j]
      · simp only [single_apply, ite_and, ite_true]
        split_ifs <;> simp
      · intro q _ hq
        rw [single_apply_of_col_ne _ _ (Ne.symm hq), zero_mul]
      · simp
    · intro q _ hq
      rw [single_apply_of_row_ne (Ne.symm hq), mul_zero]
    · simp
  simp only [siteTrace, Matrix.sum_apply, h, sum_ite_irrel, sum_const_zero, sum_ite_eq',
    mem_univ, ite_true]

/-- The partial trace over `x` of an operator on `X` is an operator on `X` without `x`. -/
theorem isSupportedOn_siteTrace {x : Λ} {X : Finset Λ} {O : SiteOp Λ α} (hx : x ∈ X)
    (hO : IsSupportedOn X O) : IsSupportedOn (X.erase x) (siteTrace x O) := by
  obtain ⟨a, rfl⟩ := hO
  set glue : Inside (fun _ : Λ => α) (X.erase x) → α → Inside (fun _ : Λ => α) X :=
    fun i q z => if h : z.1 = x then q else i ⟨z.1, mem_erase.2 ⟨h, z.2⟩⟩ with hglue
  refine ⟨Matrix.of fun i j => ∑ q, a (glue i q) (glue j q), ?_⟩
  ext σ τ
  have hres : ∀ (s : Λ → α) q, (fun z : {z // z ∈ X} => Function.update s x q z)
      = glue (fun z => s z) q := by
    intro s q
    funext ⟨z, hz⟩
    by_cases h : z = x
    · subst h
      simp [hglue]
    · simp [hglue, h]
  have hout : ∀ q, (∀ z ∉ X, Function.update σ x q z = Function.update τ x q z)
      ↔ ∀ z ∉ X, σ z = τ z := fun q => forall₂_congr fun z hz => by
    have h : z ≠ x := fun e => hz (e ▸ hx)
    rw [Function.update_of_ne h, Function.update_of_ne h]
  have herase : (∀ z ∉ X.erase x, σ z = τ z) ↔ σ x = τ x ∧ ∀ z ∉ X, σ z = τ z := by
    constructor
    · intro h
      exact ⟨h x (notMem_erase _ _), fun z hz => h z fun hc => hz (mem_of_mem_erase hc)⟩
    · intro h z hz
      by_cases hzx : z = x
      · rw [hzx]
        exact h.1
      · exact h.2 z fun hc => hz (mem_erase.2 ⟨hzx, hc⟩)
  rw [siteTrace_apply, onSites_apply]
  simp only [onSites_apply, hres, hout, herase, ite_and, of_apply, sum_ite_irrel,
    sum_const_zero]

/-- The trace of `a ⊗ 1`. -/
theorem trace_onSites (X : Finset Λ)
    (a : Matrix (Inside (fun _ : Λ => α) X) (Inside (fun _ : Λ => α) X) ℂ) :
    (onSites (Q := fun _ : Λ => α) X a).trace
      = a.trace * Fintype.card (Outside (fun _ : Λ => α) X) := by
  have h : (onSites (Q := fun _ : Λ => α) X a).trace
      = (a ⊗ₖ (1 : Matrix (Outside (fun _ : Λ => α) X) (Outside (fun _ : Λ => α) X) ℂ)).trace :=
    Equiv.sum_comp (splitConfig X)
      fun i => (a ⊗ₖ (1 : Matrix (Outside (fun _ : Λ => α) X) (Outside (fun _ : Λ => α) X) ℂ)) i i
  rw [h, trace_kronecker, trace_one]

/-- A traceless operator that acts on no site vanishes. -/
theorem eq_zero_of_isSupportedOn_empty [Nonempty α] {O : SiteOp Λ α}
    (hO : IsSupportedOn ∅ O) (htr : O.trace = 0) : O = 0 := by
  obtain ⟨a, rfl⟩ := hO
  have : Unique (Inside (fun _ : Λ => α) ∅) :=
    ⟨⟨fun z => absurd z.2 (notMem_empty _)⟩, fun f => funext fun z => absurd z.2 (notMem_empty _)⟩
  rw [trace_onSites, mul_eq_zero] at htr
  have h0 := htr.resolve_right (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have ha : a = 0 := by
    ext i j
    rw [Subsingleton.elim i default, Subsingleton.elim j default]
    simpa [Matrix.trace] using h0
  rw [ha, map_zero]

end PhysicsMath.QuantumMechanics.QuantumCircuits

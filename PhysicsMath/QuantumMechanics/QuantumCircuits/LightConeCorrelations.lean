module

public import PhysicsMath.QuantumMechanics.QuantumCircuits.Brickwork
public import PhysicsMath.QuantumMechanics.QuantumCircuits.DualUnitary

/-!
# Exact correlations in dual-unitary circuits: nothing stays inside the light cone

In the state of infinite temperature `tr(·)/d^N` the correlation of two observables of a circuit is
`C(t) = tr (a(t) b) / d^N`. For dual-unitary gates the whole operator `a(t)` of a traceless one-site
observable moves along one edge of the light cone: its partial trace over the site on the edge
vanishes for every `t`. Hence `C(t) = 0` for every observable `b` that does not act on that site.
The gates and the initial operator are inputs; no new physical assumption is used.

The induction is a single exact identity for one gate: if `O` does not act on the second site `y`
of a dual-unitary gate on `(x, y)`, then `tr_y (g† O g) = tr_x O` (`siteTrace_gate`). It is then
followed along a **light ray** `z₀, z₁, …` through the circuit: the gate of the layer `k` on the
ray joins `z_k` and `z_{k+1}`, and `z_{k+1}` has not been reached before.

## Main definitions
- `siteTrace x O`: the partial trace over the site `x`, times `1`
- `infiniteTempCorr a b`: `tr (a b) / d^N`
- `IsLightRay L z X V t`: a light ray through the layers `L`

## Main results
- `siteTrace_gate`: **the step**, `tr_y (g† O g) = tr_x O`
- `siteTrace_lightRay`: along a light ray `tr_{z_t} O(t) = tr_{z_0} O(0)`
- `infiniteTempCorr_eq_zero`: if `tr_z O = 0` then `⟨O b⟩ = 0` for `b` that does not act on `z`
- `isLightRay_right`, `isLightRay_left`: the two rays of a brickwork circuit
- `infiniteTempCorr_brickwork_eq_zero`: **the correlations vanish everywhere except on the edge
  of the light cone**
- `not_isSupportedOn_brickwork`: the edge of `a(t)` moves with the speed `1`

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
private noncomputable def siteBlock (x : Λ) (O : SiteOp Λ α) (i j : α) : SiteOp Λ α :=
  ∑ k, onSite (Q := fun _ : Λ => α) x (single k i 1) * O
    * onSite (Q := fun _ : Λ => α) x (single j k 1)

private theorem onSite_single_mul (x : Λ) (i j k l : α) :
    onSite (Q := fun _ : Λ => α) x (single i j 1) * onSite (Q := fun _ : Λ => α) x (single k l 1)
      = if j = k then onSite (Q := fun _ : Λ => α) x (single i l 1) else 0 := by
  rw [← map_mul]
  split_ifs with h
  · subst h
    rw [single_mul_single_same, one_mul]
  · rw [single_mul_single_of_ne _ _ _ _ h, map_zero]

private theorem sum_onSite_single (x : Λ) :
    ∑ i, onSite (Q := fun _ : Λ => α) x (single i i 1) = 1 := by
  rw [← map_sum, sum_single_one, map_one]

private theorem sum_onSite_mul_siteBlock (x : Λ) (O : SiteOp Λ α) :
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

private theorem commute_siteBlock (x : Λ) (O : SiteOp Λ α) (i j : α) (m : Matrix α α ℂ) :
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

private theorem siteTrace_eq_sum_siteBlock (x : Λ) (O : SiteOp Λ α) :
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

/-! ### The same gate with its sites in the other order, and layers -/

/-- The gate with its two sites named in the other order: the same operator. -/
def Gate.swap (g : Gate Λ α) : Gate Λ α where
  left := g.right
  right := g.left
  left_ne_right := g.left_ne_right.symm
  U := swapLegs g.U
  U_mem := swapLegs_mem_unitaryGroup g.U_mem

theorem Gate.op_swap (g : Gate Λ α) : g.swap.op = g.op := by
  ext σ τ
  rw [Gate.op, Gate.op, onPair_apply, onPair_apply]
  have e : (∀ z, z ≠ g.swap.left → z ≠ g.swap.right → σ z = τ z)
      ↔ ∀ z, z ≠ g.left → z ≠ g.right → σ z = τ z :=
    ⟨fun h z h1 h2 => h z h2 h1, fun h z h1 h2 => h z h2 h1⟩
  simp only [e]
  rfl

omit [Fintype Λ] in
theorem Gate.sites_swap (g : Gate Λ α) : g.swap.sites = g.sites := pair_comm _ _

omit [Fintype Λ] in
/-- A layer can be split at one of its gates into gates that do not touch it. -/
theorem IsLayer.exists_split {gs : List (Gate Λ α)} (hgs : IsLayer gs) {g : Gate Λ α}
    (hg : g ∈ gs) : ∃ pre post, gs = pre ++ g :: post ∧ IsLayer pre
      ∧ (∀ k ∈ pre, Disjoint k.sites g.sites) ∧ (∀ k ∈ post, Disjoint g.sites k.sites) := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  rw [IsLayer, List.pairwise_append, List.pairwise_cons] at hgs
  exact ⟨pre, post, rfl, hgs.1, fun k hk => hgs.2.2 k hk g List.mem_cons_self, hgs.2.1.1⟩

/-- Gates away from the site `x` commute with the partial trace over `x`. -/
theorem siteTrace_heisenberg_of_disjoint {x : Λ} {gs : List (Gate Λ α)}
    (h : ∀ g ∈ gs, x ∉ g.sites) (O : SiteOp Λ α) :
    siteTrace x (heisenberg gs O) = heisenberg gs (siteTrace x O) := by
  induction gs generalizing O with
  | nil => rfl
  | cons g gs ih =>
    have hc : ∀ m : Matrix α α ℂ, Commute (onSite (Q := fun _ : Λ => α) x m) g.op := fun m =>
      commute_onSite_of_notMem g.isSupportedOn_op (h g List.mem_cons_self) m
    have hc' : ∀ m : Matrix α α ℂ,
        Commute (onSite (Q := fun _ : Λ => α) x m) (star g.op) := fun m => by
      have h1 := (hc (star m)).star_star
      rwa [← map_star, star_star] at h1
    rw [heisenberg_cons, heisenberg_cons, ih fun k hk => h k (List.mem_cons_of_mem _ hk),
      siteTrace_mul_of_commute hc, siteTrace_mul_of_commute_left hc']

/-- **A layer moves the edge by one site**: if the dual-unitary gate `g` of the layer joins
`x = g.left` to `y = g.right`, and the operator does not act on `y`, then after the layer the
partial trace over `y` is the partial trace over `x` before, evolved by the layer. -/
theorem siteTrace_layer {L : List (Gate Λ α)} (hL : IsLayer L) {g : Gate Λ α}
    (hg : IsDualUnitary g.U) (hmem : g ∈ L ∨ g.swap ∈ L) {X : Finset Λ} {O : SiteOp Λ α}
    (hO : IsSupportedOn X O) (hy : g.right ∉ X) :
    siteTrace g.right (heisenberg L O) = heisenberg L (siteTrace g.left O) := by
  obtain ⟨h, hhL, hop, hsites⟩ : ∃ h ∈ L, h.op = g.op ∧ h.sites = g.sites := by
    rcases hmem with h | h
    · exact ⟨g, h, rfl, rfl⟩
    · exact ⟨g.swap, h, g.op_swap, g.sites_swap⟩
  obtain ⟨pre, post, rfl, hpre, h1, h2⟩ := hL.exists_split hhL
  have hx : g.left ∈ g.sites := mem_insert_self _ _
  have hy' : g.right ∈ g.sites := mem_insert_of_mem (mem_singleton_self _)
  have hpre_x : ∀ k ∈ pre, g.left ∉ k.sites := fun k hk hc =>
    Finset.disjoint_left.1 (h1 k hk) hc (hsites ▸ hx)
  have hpre_y : ∀ k ∈ pre, g.right ∉ k.sites := fun k hk hc =>
    Finset.disjoint_left.1 (h1 k hk) hc (hsites ▸ hy')
  have hpost_y : ∀ k ∈ post, g.right ∉ k.sites := fun k hk hc =>
    Finset.disjoint_left.1 (h2 k hk) (hsites ▸ hy') hc
  set Y : Finset Λ := {z | z ∈ X ∨ ∃ k ∈ pre, z ∈ k.sites} with hY
  have hsupp : IsSupportedOn Y (heisenberg pre O) := by
    refine isSupportedOn_heisenberg_layer hpre hO (fun z hz => ?_) fun k hk _ z hz => ?_
    · exact mem_filter.2 ⟨mem_univ _, Or.inl hz⟩
    · exact mem_filter.2 ⟨mem_univ _, Or.inr ⟨k, hk, hz⟩⟩
  have hcomm : ∀ m : Matrix α α ℂ,
      Commute (onSite (Q := fun _ : Λ => α) g.right m) (heisenberg pre O) := by
    refine commute_onSite_of_notMem hsupp ?_
    rw [hY, mem_filter, not_and, not_or]
    exact fun _ => ⟨hy, fun ⟨k, hk, hc⟩ => hpre_y k hk hc⟩
  have hsplit : ∀ W : SiteOp Λ α, heisenberg (pre ++ h :: post) W
      = heisenberg post (star g.op * heisenberg pre W * g.op) := fun W => by
    rw [heisenberg_append, heisenberg_cons, hop]
  rw [hsplit, hsplit, siteTrace_heisenberg_of_disjoint hpost_y, siteTrace_gate hg hcomm,
    ← siteTrace_heisenberg_of_disjoint hpre_x, conj_siteTrace g hcomm]

/-! ### Light rays -/

/-- The sites `z 0, z 1, …, z t` form a **light ray** through the circuit of the layers `L`: the
gate of the layer `k` on the ray joins `z k` (its first leg, matrix `V k`) and `z (k + 1)`, and
`z (k + 1)` has not been reached before. The sets `X k` contain everything that an operator on the
`X 0` can have reached after `k` layers. -/
structure IsLightRay (L : ℕ → List (Gate Λ α)) (z : ℕ → Λ) (X : ℕ → Finset Λ)
    (V : ℕ → Matrix (α × α) (α × α) ℂ) (t : ℕ) : Prop where
  /-- Every step of the circuit is a layer. -/
  isLayer : ∀ k < t, IsLayer (L k)
  /-- The gate of the layer on the ray. -/
  gate : ∀ k < t, ∃ g : Gate Λ α, (g ∈ L k ∨ g.swap ∈ L k) ∧ g.left = z k ∧ g.right = z (k + 1)
    ∧ g.U = V k
  /-- The sets grow. -/
  subset : ∀ k < t, X k ⊆ X (k + 1)
  /-- A gate that touches `X k` stays within `X (k + 1)`. -/
  grows : ∀ k < t, ∀ g ∈ L k, ¬Disjoint g.sites (X k) → g.sites ⊆ X (k + 1)
  /-- The ray runs ahead of the sets. -/
  ahead : ∀ k < t, z (k + 1) ∉ X k

variable {L : ℕ → List (Gate Λ α)} {z : ℕ → Λ} {X : ℕ → Finset Λ}
  {V : ℕ → Matrix (α × α) (α × α) ℂ} {t : ℕ}

omit [Fintype Λ] in
theorem IsLightRay.mono {s : ℕ} (h : IsLightRay L z X V t) (hs : s ≤ t) : IsLightRay L z X V s where
  isLayer k hk := h.isLayer k (by omega)
  gate k hk := h.gate k (by omega)
  subset k hk := h.subset k (by omega)
  grows k hk := h.grows k (by omega)
  ahead k hk := h.ahead k (by omega)

/-- The operator stays within the sets of the ray. -/
theorem IsLightRay.isSupportedOn (h : IsLightRay L z X V t) {O : SiteOp Λ α}
    (hO : IsSupportedOn (X 0) O) :
    IsSupportedOn (X t) (heisenberg ((List.range t).flatMap L) O) := by
  induction t with
  | zero => exact hO
  | succ t ih =>
    rw [List.range_succ, List.flatMap_append, heisenberg_append, List.flatMap_singleton]
    exact isSupportedOn_heisenberg_layer (h.isLayer t (by omega)) (ih (h.mono (by omega)))
      (h.subset t (by omega)) (h.grows t (by omega))

/-- **Along a light ray of dual-unitary gates** the partial trace over the site of the ray is
carried along: `tr_{z t} O(t) = C† (tr_{z 0} O) C`. -/
theorem siteTrace_lightRay (h : IsLightRay L z X V t) (hV : ∀ k < t, IsDualUnitary (V k))
    {O : SiteOp Λ α} (hO : IsSupportedOn (X 0) O) :
    siteTrace (z t) (heisenberg ((List.range t).flatMap L) O)
      = heisenberg ((List.range t).flatMap L) (siteTrace (z 0) O) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht := h.mono (Nat.le_succ t)
    obtain ⟨g, hg, hl, hr, hU⟩ := h.gate t (by omega)
    have hstep := siteTrace_layer (h.isLayer t (by omega)) (hU ▸ hV t (by omega)) hg
      (ht.isSupportedOn hO) (hr ▸ h.ahead t (by omega))
    rw [hl, hr, ih ht fun k hk => hV k (by omega)] at hstep
    simp only [List.range_succ, List.flatMap_append, heisenberg_append, List.flatMap_singleton]
    exact hstep

/-! ### Correlations in the state of infinite temperature -/

/-- The **correlation** `tr (a b) / d^N` in the state of infinite temperature. -/
noncomputable def infiniteTempCorr (a b : SiteOp Λ α) : ℂ :=
  (a * b).trace / Fintype.card (Λ → α)

/-- If the partial trace of `O` over the site `z` vanishes, `O` is not correlated with any
observable that does not act on `z`. -/
theorem infiniteTempCorr_eq_zero [Nonempty α] {z : Λ} {Y : Finset Λ} {O b : SiteOp Λ α}
    (h : siteTrace z O = 0) (hb : IsSupportedOn Y b) (hz : z ∉ Y) : infiniteTempCorr O b = 0 := by
  have h1 := trace_siteTrace z (O * b)
  rw [siteTrace_mul_of_commute (commute_onSite_of_notMem hb hz), h, Matrix.zero_mul,
    trace_zero, eq_comm, mul_eq_zero] at h1
  rw [infiniteTempCorr, h1.resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero), zero_div]

/-- An operator that does not act on the site `z` has `tr_z O = d O`. -/
theorem siteTrace_of_commute {z : Λ} {O : SiteOp Λ α}
    (h : ∀ m : Matrix α α ℂ, Commute (onSite (Q := fun _ : Λ => α) z m) O) :
    siteTrace z O = (Fintype.card α : ℂ) • O := by
  have h1 := siteTrace_onSite (α := α) z 1
  rw [map_one, trace_one] at h1
  have h2 := siteTrace_mul_of_commute h 1
  rwa [one_mul, h1, Matrix.smul_mul, Matrix.one_mul] at h2

/-! ### Brickwork circuits -/

variable {N : ℕ} (G : BrickGates α)

/-- The ray to the right: it starts on a site that is the first leg of its first gate. -/
theorem isLightRay_right (π t : ℕ) (x : Fin N) (hx : x.val % 2 = π % 2) (ht : x.val + t < N) :
    IsLightRay (fun k => (brickLayer G k (π + k) : List (Gate (Fin N) α)))
      (fun k => ⟨min (x.val + k) (N - 1), by omega⟩)
      (fun k => {y : Fin N | y.val ≤ x.val + k}) (fun k => G.U k (x.val + k)) t where
  isLayer k _ := isLayer_brickLayer G _ _
  gate k hk := by
    have h : x.val + k + 1 < N := by omega
    refine ⟨G.gate k (x.val + k) h, Or.inl ((mem_brickLayer G).2 ⟨_, h, by omega, rfl⟩), ?_, ?_,
      rfl⟩
    · exact Fin.ext (show x.val + k = min (x.val + k) (N - 1) by omega)
    · exact Fin.ext (show x.val + k + 1 = min (x.val + (k + 1)) (N - 1) by omega)
  subset k _ y hy := by
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    omega
  grows k _ g hg hd y hy := by
    obtain ⟨w, hw, -, rfl⟩ := (mem_brickLayer G).1 hg
    obtain ⟨y', hy', h⟩ := Finset.not_disjoint_iff.1 hd
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    rw [mem_sites_gate] at hy hy'
    omega
  ahead k hk := by
    simp only [mem_filter, mem_univ, true_and]
    omega

/-- The ray to the left: it starts on a site that is the second leg of its first gate. -/
theorem isLightRay_left (π t : ℕ) (x : Fin N) (hx : x.val % 2 = (π + 1) % 2) (ht : t ≤ x.val) :
    IsLightRay (fun k => (brickLayer G k (π + k) : List (Gate (Fin N) α)))
      (fun k => ⟨x.val - k, by omega⟩)
      (fun k => {y : Fin N | x.val - k ≤ y.val}) (fun k => swapLegs (G.U k (x.val - k - 1))) t where
  isLayer k _ := isLayer_brickLayer G _ _
  gate k hk := by
    have h : x.val - k - 1 + 1 < N := by omega
    refine ⟨(G.gate k (x.val - k - 1) h).swap,
      Or.inr ((mem_brickLayer G).2 ⟨_, h, by omega, rfl⟩), ?_, ?_, rfl⟩
    · exact Fin.ext (show x.val - k - 1 + 1 = x.val - k by omega)
    · exact Fin.ext (show x.val - k - 1 = x.val - (k + 1) by omega)
  subset k _ y hy := by
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    omega
  grows k _ g hg hd y hy := by
    obtain ⟨w, hw, -, rfl⟩ := (mem_brickLayer G).1 hg
    obtain ⟨y', hy', h⟩ := Finset.not_disjoint_iff.1 hd
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    rw [mem_sites_gate] at hy hy'
    omega
  ahead k hk := by
    simp only [mem_filter, mem_univ, true_and]
    omega

variable {G}

/-- The partial trace over the edge of the light cone of a one-site observable: `(tr a) 1`. -/
theorem siteTrace_edge_brickwork (hG : ∀ k x, IsDualUnitary (G.U k x)) (π t : ℕ) (x y : Fin N)
    (hx : x.val % 2 = π % 2) (hy : y.val = x.val + t) (a : Matrix α α ℂ) :
    siteTrace y (heisenberg (brickwork G π t) (onSite (Q := fun _ : Fin N => α) x a))
      = a.trace • 1 := by
  have ht : x.val + t < N := hy ▸ y.isLt
  have h := siteTrace_lightRay (isLightRay_right G π t x hx ht) (fun k _ => hG _ _)
    (O := onSite (Q := fun _ : Fin N => α) x a)
    ((isSupportedOn_onSite (Q := fun _ : Fin N => α) x a).mono (by simp))
  have e0 : (⟨min (x.val + 0) (N - 1), by omega⟩ : Fin N) = x :=
    Fin.ext (show min (x.val + 0) (N - 1) = x.val by omega)
  have et : (⟨min (x.val + t) (N - 1), by omega⟩ : Fin N) = y :=
    Fin.ext (show min (x.val + t) (N - 1) = y.val by omega)
  rw [e0, et, siteTrace_onSite, heisenberg_smul_one] at h
  exact h

/-- **Nothing stays inside the light cone**: for dual-unitary gates the correlation of a traceless
observable `a` of the site `x` (the first leg of its first gate) with an observable `b` vanishes
unless `b` acts on the site `x + t` on the right edge of the light cone. -/
theorem infiniteTempCorr_brickwork_eq_zero [Nonempty α] (hG : ∀ k x, IsDualUnitary (G.U k x))
    (π t : ℕ) (x y : Fin N) (hx : x.val % 2 = π % 2) (hy : y.val = x.val + t)
    {a : Matrix α α ℂ} (ha : a.trace = 0) {Y : Finset (Fin N)} {b : SiteOp (Fin N) α}
    (hb : IsSupportedOn Y b) (hyY : y ∉ Y) :
    infiniteTempCorr
      (heisenberg (brickwork G π t) (onSite (Q := fun _ : Fin N => α) x a)) b = 0 :=
  infiniteTempCorr_eq_zero
    (by rw [siteTrace_edge_brickwork hG π t x y hx hy, ha, zero_smul]) hb hyY

/-- The mirror image: if `x` is the second leg of its first gate, only the site `x - t` on the
left edge is correlated. -/
theorem infiniteTempCorr_brickwork_eq_zero_left [Nonempty α]
    (hG : ∀ k x, IsDualUnitary (G.U k x)) (π t : ℕ) (x y : Fin N)
    (hx : x.val % 2 = (π + 1) % 2) (hy : y.val + t = x.val) {a : Matrix α α ℂ}
    (ha : a.trace = 0) {Y : Finset (Fin N)} {b : SiteOp (Fin N) α} (hb : IsSupportedOn Y b)
    (hyY : y ∉ Y) :
    infiniteTempCorr
      (heisenberg (brickwork G π t) (onSite (Q := fun _ : Fin N => α) x a)) b = 0 := by
  have ht : t ≤ x.val := by omega
  have h := siteTrace_lightRay (isLightRay_left G π t x hx ht)
    (fun k _ => isDualUnitary_swapLegs (hG _ _)) (O := onSite (Q := fun _ : Fin N => α) x a)
    ((isSupportedOn_onSite (Q := fun _ : Fin N => α) x a).mono (by simp))
  have e0 : (⟨x.val - 0, by omega⟩ : Fin N) = x := Fin.ext (Nat.sub_zero _)
  have et : (⟨x.val - t, by omega⟩ : Fin N) = y :=
    Fin.ext (show x.val - t = y.val by omega)
  rw [e0, et, siteTrace_onSite, heisenberg_smul_one, ha, zero_smul] at h
  exact infiniteTempCorr_eq_zero h hb hyY

/-- **The edge of `a(t)` moves with the speed of the light cone**: for a traceless `a ≠ 0` the
operator `a(t)` cannot be written without the site `x + t`. -/
theorem not_isSupportedOn_brickwork (hG : ∀ k x, IsDualUnitary (G.U k x)) (π t : ℕ) (x y : Fin N)
    (hx : x.val % 2 = π % 2) (hy : y.val = x.val + t) {a : Matrix α α ℂ} (ha : a.trace = 0)
    (ha0 : a ≠ 0) {Y : Finset (Fin N)} (hyY : y ∉ Y) :
    ¬IsSupportedOn Y
      (heisenberg (brickwork G π t) (onSite (Q := fun _ : Fin N => α) x a)) := by
  intro hY
  obtain ⟨i, j, hij⟩ : ∃ i j, a i j ≠ 0 := by
    by_contra h
    exact ha0 (Matrix.ext fun i j => by simpa using not_exists.1 (not_exists.1 h i) j)
  have h := siteTrace_edge_brickwork hG π t x y hx hy a
  rw [ha, zero_smul, siteTrace_of_commute (commute_onSite_of_notMem hY hyY), smul_eq_zero] at h
  have : Nonempty α := ⟨i⟩
  have h0 := h.resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hU := circuitOp_mem_unitary (brickwork G π t : List (Gate (Fin N) α))
  have h1 : onSite (Q := fun _ : Fin N => α) x a = 0 := by
    rw [heisenberg_eq] at h0
    have h2 := congrArg (fun O => circuitOp (brickwork G π t) * O
      * star (circuitOp (brickwork G π t))) h0
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc,
      Unitary.mul_star_self_of_mem hU, Matrix.mul_one] at h2
    rwa [← Matrix.mul_assoc, Unitary.mul_star_self_of_mem hU, Matrix.one_mul] at h2
  set σ : Fin N → α := fun _ => i with hσ
  have h3 := congrFun (congrFun h1 (Function.update σ x i)) (Function.update σ x j)
  rw [onSite_apply, ite_eq_left fun z hz => by
    rw [Function.update_of_ne hz, Function.update_of_ne hz], Function.update_self,
    Function.update_self] at h3
  exact hij h3


end PhysicsMath.QuantumMechanics.QuantumCircuits

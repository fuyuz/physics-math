module

public import PhysicsMath.QuantumMechanics.ManyBody.Support

/-!
# Quantum circuits of two-site gates, and their strict light cone

A finite set `Λ` of sites, each a quantum system with the orthonormal basis `α`. The composition
of systems is the postulate of `QuantumMechanics/Composite`; the operators of the whole system are
the matrices of `QuantumMechanics/ManyBody/Support`. A *gate* is a unitary matrix `U` that acts on
two sites. Which gates are applied, and in which order, is an input that describes the system. No
new physical assumption is used.

A circuit is a list of gates. Read as an evolution of operators (Heisenberg's picture), the head of
the list acts first on the operator: `a ↦ g† a g`. Read as an evolution of state vectors
(Schrödinger's picture) the same circuit is `C = g₁ g₂ ⋯`, so the *last* gate of the list acts
first on the state, and `heisenberg gs a = C† a C`.

A *layer* is a list of gates on disjoint pairs of sites.

## Main definitions
- `Gate`, `Gate.op`: a two-site gate, and the operator of the system that it defines
- `heisenberg gs a`, `circuitOp gs`: the circuit on operators and on states
- `IsLayer gs`: the gates act on disjoint pairs of sites

## Main results
- `heisenberg_eq`: `heisenberg gs a = C† a C`
- `conj_of_disjoint`: a gate away from the support of an operator leaves it unchanged
- `isSupportedOn_heisenberg_layer`: after one layer the support has grown at most by the partners
  of the gates that touch it

## Not covered
Gates on more than two sites, and channels or measurements instead of unitary gates.

## References
- E. H. Lieb, D. W. Robinson, *The finite group velocity of quantum spin systems*,
  Commun. Math. Phys. **28**, 251 (1972)
-/

@[expose] public section

open Matrix Finset
open scoped Kronecker

namespace PhysicsMath.QuantumMechanics.QuantumCircuits

open ManyBody

variable {Λ α : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype α] [DecidableEq α]

/-- The operators of a system of sites with the local basis `α`. -/
abbrev SiteOp (Λ α : Type*) := ManyBody.Op (fun _ : Λ => α)

/-- The configurations of the two sites `x ≠ y` are pairs of local basis states. -/
def pairEquiv {x y : Λ} (h : x ≠ y) : Inside (fun _ : Λ => α) {x, y} ≃ α × α where
  toFun f := (f ⟨x, mem_insert_self _ _⟩, f ⟨y, mem_insert_of_mem (mem_singleton_self _)⟩)
  invFun p z := if z.1 = x then p.1 else p.2
  left_inv f := by
    funext ⟨z, hz⟩
    rcases mem_insert.1 hz with rfl | hz'
    · simp
    · obtain rfl := mem_singleton.1 hz'
      simp [h.symm]
  right_inv p := by simp [h.symm]

/-- The operator of the system that applies the two-site matrix `U` to the sites `x ≠ y` and
nothing to all other sites. -/
noncomputable def onPair {x y : Λ} (h : x ≠ y) : Matrix (α × α) (α × α) ℂ →⋆ₐ[ℂ] SiteOp Λ α :=
  (onSites (Q := fun _ : Λ => α) {x, y}).comp
    { toFun := fun a => a.submatrix (pairEquiv h) (pairEquiv h)
      map_one' := submatrix_one_equiv _
      map_mul' := fun a b => (submatrix_mul_equiv a b _ (pairEquiv h) _).symm
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one]
        rw [← submatrix_one_equiv (α := ℂ) (pairEquiv (α := α) h)]
        rfl
      map_star' := fun a => by simp only [star_eq_conjTranspose, conjTranspose_submatrix] }

/-- The matrix elements of a two-site operator. -/
theorem onPair_apply {x y : Λ} (h : x ≠ y) (U : Matrix (α × α) (α × α) ℂ) (σ τ : Λ → α) :
    onPair h U σ τ
      = if (∀ z, z ≠ x → z ≠ y → σ z = τ z) then U (σ x, σ y) (τ x, τ y) else 0 := by
  have e : (∀ z, z ∉ ({x, y} : Finset Λ) → σ z = τ z) ↔ ∀ z, z ≠ x → z ≠ y → σ z = τ z := by
    simp only [mem_insert, mem_singleton, not_or, and_imp]
  refine (onSites_apply {x, y} _ σ τ).trans ?_
  simp only [e]
  rfl

/-- A two-site operator is supported on its two sites. -/
theorem isSupportedOn_onPair {x y : Λ} (h : x ≠ y) (U : Matrix (α × α) (α × α) ℂ) :
    IsSupportedOn {x, y} (onPair h U) := ⟨_, rfl⟩

/-- A **two-site gate**: a unitary matrix `U` that acts on the sites `left ≠ right`. -/
structure Gate (Λ α : Type*) [Fintype α] [DecidableEq α] where
  /-- The first site of the gate: the first tensor factor of `U` acts on it. -/
  left : Λ
  /-- The second site of the gate. -/
  right : Λ
  /-- The two sites are different. -/
  left_ne_right : left ≠ right
  /-- The matrix of the gate on the two sites. -/
  U : Matrix (α × α) (α × α) ℂ
  /-- The time evolution of a closed system is unitary. -/
  U_mem : U ∈ unitaryGroup (α × α) ℂ

namespace Gate

/-- The two sites of a gate. -/
def sites (g : Gate Λ α) : Finset Λ := {g.left, g.right}

/-- The operator of the whole system that applies the gate. -/
noncomputable def op (g : Gate Λ α) : SiteOp Λ α := onPair g.left_ne_right g.U

theorem isSupportedOn_op (g : Gate Λ α) : IsSupportedOn g.sites g.op :=
  isSupportedOn_onPair _ _

/-- The operator of a gate is unitary. -/
theorem star_op_mul_op (g : Gate Λ α) : star g.op * g.op = 1 := by
  rw [op, ← map_star, ← map_mul, mem_unitaryGroup_iff'.1 g.U_mem, map_one]

theorem op_mul_star_op (g : Gate Λ α) : g.op * star g.op = 1 := by
  rw [op, ← map_star, ← map_mul, mem_unitaryGroup_iff.1 g.U_mem, map_one]

theorem op_mem_unitary (g : Gate Λ α) : g.op ∈ unitary (SiteOp Λ α) :=
  Unitary.mem_iff.2 ⟨g.star_op_mul_op, g.op_mul_star_op⟩

end Gate

/-- The **circuit on operators** (Heisenberg's picture): the gates act one after the other,
`a ↦ g† a g`, beginning with the head of the list. -/
noncomputable def heisenberg (gs : List (Gate Λ α)) (a : SiteOp Λ α) : SiteOp Λ α :=
  gs.foldl (fun b g => star g.op * b * g.op) a

/-- The **circuit on states** (Schrödinger's picture): the product `g₁ g₂ ⋯` of the gates. -/
noncomputable def circuitOp (gs : List (Gate Λ α)) : SiteOp Λ α := (gs.map Gate.op).prod

@[simp] theorem heisenberg_nil (a : SiteOp Λ α) : heisenberg [] a = a := rfl

@[simp] theorem heisenberg_cons (g : Gate Λ α) (gs : List (Gate Λ α)) (a : SiteOp Λ α) :
    heisenberg (g :: gs) a = heisenberg gs (star g.op * a * g.op) := rfl

theorem heisenberg_append (gs hs : List (Gate Λ α)) (a : SiteOp Λ α) :
    heisenberg (gs ++ hs) a = heisenberg hs (heisenberg gs a) :=
  List.foldl_append ..

@[simp] theorem circuitOp_nil : circuitOp ([] : List (Gate Λ α)) = 1 := rfl

@[simp] theorem circuitOp_cons (g : Gate Λ α) (gs : List (Gate Λ α)) :
    circuitOp (g :: gs) = g.op * circuitOp gs := List.prod_cons

theorem circuitOp_append (gs hs : List (Gate Λ α)) :
    circuitOp (gs ++ hs) = circuitOp gs * circuitOp hs := by
  simp [circuitOp]

/-- The two pictures agree: `heisenberg gs a = C† a C`. -/
theorem heisenberg_eq (gs : List (Gate Λ α)) (a : SiteOp Λ α) :
    heisenberg gs a = star (circuitOp gs) * a * circuitOp gs := by
  induction gs generalizing a with
  | nil => simp
  | cons g gs ih => rw [heisenberg_cons, ih, circuitOp_cons, star_mul]; noncomm_ring

/-- A circuit is unitary. -/
theorem circuitOp_mem_unitary (gs : List (Gate Λ α)) : circuitOp gs ∈ unitary (SiteOp Λ α) :=
  list_prod_mem fun x hx => by
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 hx
    exact g.op_mem_unitary

/-- The Heisenberg evolution preserves the trace. -/
theorem trace_heisenberg (gs : List (Gate Λ α)) (a : SiteOp Λ α) :
    (heisenberg gs a).trace = a.trace := by
  rw [heisenberg_eq, Matrix.trace_mul_cycle,
    Unitary.mul_star_self_of_mem (circuitOp_mem_unitary gs), one_mul]

/-- A multiple of the identity does not evolve. -/
theorem heisenberg_smul_one (gs : List (Gate Λ α)) (c : ℂ) :
    heisenberg gs (c • 1 : SiteOp Λ α) = c • 1 := by
  rw [heisenberg_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Unitary.star_mul_self_of_mem (circuitOp_mem_unitary gs)]

/-! ### The light cone -/

/-- A gate away from the support of an operator leaves the operator unchanged. -/
theorem conj_of_disjoint {g : Gate Λ α} {X : Finset Λ} {a : SiteOp Λ α} (ha : IsSupportedOn X a)
    (h : Disjoint g.sites X) : star g.op * a * g.op = a := by
  rw [mul_assoc, ← (g.isSupportedOn_op.commute ha h).eq, ← mul_assoc, g.star_op_mul_op, one_mul]

/-- After one gate the support has grown at most by the two sites of the gate. -/
theorem isSupportedOn_conj {g : Gate Λ α} {X : Finset Λ} {a : SiteOp Λ α}
    (ha : IsSupportedOn X a) : IsSupportedOn (X ∪ g.sites) (star g.op * a * g.op) := by
  have hg : IsSupportedOn (X ∪ g.sites) g.op := g.isSupportedOn_op.mono subset_union_right
  exact (hg.star.mul (ha.mono subset_union_left)).mul hg

/-- A **layer**: gates on disjoint pairs of sites, which can be applied at the same time. -/
def IsLayer (gs : List (Gate Λ α)) : Prop := gs.Pairwise fun g h => Disjoint g.sites h.sites

/-- **One layer spreads a support only by one gate**: if `a` is supported on `X`, and `Y` contains
`X` and the sites of all gates of the layer that touch `X`, then the evolved operator is supported
on `Y`. -/
theorem isSupportedOn_heisenberg_layer {gs : List (Gate Λ α)} (hgs : IsLayer gs)
    {X Y : Finset Λ} {a : SiteOp Λ α} (ha : IsSupportedOn X a) (hXY : X ⊆ Y)
    (hY : ∀ g ∈ gs, ¬Disjoint g.sites X → g.sites ⊆ Y) :
    IsSupportedOn Y (heisenberg gs a) := by
  induction gs generalizing X a with
  | nil => exact ha.mono hXY
  | cons g gs ih =>
    rw [IsLayer, List.pairwise_cons] at hgs
    rw [heisenberg_cons]
    by_cases h : Disjoint g.sites X
    · rw [conj_of_disjoint ha h]
      exact ih hgs.2 ha hXY fun k hk => hY k (List.mem_cons_of_mem _ hk)
    · have hg : g.sites ⊆ Y := hY g List.mem_cons_self h
      refine ih hgs.2 (isSupportedOn_conj ha) (union_subset hXY hg) fun k hk hd => ?_
      refine hY k (List.mem_cons_of_mem _ hk) fun hkX => hd ?_
      exact disjoint_union_right.2 ⟨hkX, (hgs.1 k hk).symm⟩

end PhysicsMath.QuantumMechanics.QuantumCircuits

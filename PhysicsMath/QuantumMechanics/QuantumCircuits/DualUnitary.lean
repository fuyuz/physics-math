module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PhysicsMath.Mathematics.MatrixPartialTraces

/-!
# Dual-unitary gates

A two-site gate `U` moves a system of two sites one step in time. Read sideways, its matrix
elements also move a system one step in space: `Ũ`, with the indices of space and time exchanged.
The gate is **dual-unitary** if both `U` and `Ũ` are unitary. Which gate acts is an input that
describes the system; no new physical assumption is used.

For a unitary gate this means: a one-site operator `a ⊗ 1` leaves nothing on its own site,
`tr₂ (U† (a ⊗ 1) U) = (tr a) 1`: everything that it carries moves on to the other site. The mirror
image, for `1 ⊗ a`, is an equivalent condition.

The indices of `U i o` are `i = (a, b)` for the outputs and `o = (c, d)` for the inputs.

## Main definitions
- `spaceTimeDual U`: the matrix `Ũ (b, d) (a, c) = U (a, b) (c, d)`
- `IsDualUnitary U`: `U` and `Ũ` are unitary
- `swapLegs U`: the gate seen from the other side
- `localGate v₁ v₂ w₁ w₂ U`: one-site unitaries after and before the gate
- `swapGate`: the gate that exchanges the two sites

## Main results
- `isDualUnitary_iff`, `isDualUnitary_iff_mirror`: **the two equivalent conditions on partial
  traces**
- `isDualUnitary_swapLegs`, `isDualUnitary_localGate`: invariance
- `isDualUnitary_swapGate`: the swap is dual-unitary; `not_isDualUnitary_one`: the unit gate is not

## Not covered
Dual-unitary gates in higher dimensions, and general constructions of such gates.

## References
- B. Bertini, P. Kos, T. Prosen, *Exact correlation functions for dual-unitary lattice models in
  1+1 dimensions*, Phys. Rev. Lett. **123**, 210601 (2019)
- S. Gopalakrishnan, A. Lamacraft, *Unitary circuits of finite depth and infinite width from
  quantum channels*, Phys. Rev. B **100**, 064309 (2019)
-/

@[expose] public section

open Matrix Finset
open scoped Kronecker

namespace PhysicsMath.QuantumMechanics.QuantumCircuits

open Mathematics

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The gate with the roles of space and time exchanged:
`Ũ (b, d) (a, c) = U (a, b) (c, d)`. -/
def spaceTimeDual (U : Matrix (α × α) (α × α) ℂ) : Matrix (α × α) (α × α) ℂ :=
  Matrix.of fun p q => U (q.1, p.1) (q.2, p.2)

/-- A gate is **dual-unitary** if it is unitary in the direction of time and in the direction of
space. -/
structure IsDualUnitary (U : Matrix (α × α) (α × α) ℂ) : Prop where
  /-- The gate is unitary. -/
  mem_unitary : U ∈ unitaryGroup (α × α) ℂ
  /-- The gate with space and time exchanged is unitary. -/
  dual_mem_unitary : spaceTimeDual U ∈ unitaryGroup (α × α) ℂ

variable (U : Matrix (α × α) (α × α) ℂ)

/-- The part of the evolved operator `U† (a ⊗ 1) U` that stays on the first site, in terms of
`Ũ† Ũ`. -/
private theorem traceSnd_conj_apply (a : Matrix α α ℂ) (c c' : α) :
    traceSnd (star U * (a ⊗ₖ (1 : Matrix α α ℂ)) * U) c c'
      = ∑ i, ∑ i', a i i' * (star (spaceTimeDual U) * spaceTimeDual U) (i, c) (i', c') := by
  have h : ∀ d, (star U * (a ⊗ₖ (1 : Matrix α α ℂ)) * U) (c, d) (c', d)
      = ∑ i, ∑ i', ∑ b, a i i' * (star (U (i, b) (c, d)) * U (i', b) (c', d)) := fun d => by
    simp only [Matrix.mul_apply, star_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, sum_mul]
    refine (sum_congr rfl fun _ _ => sum_comm).trans (sum_comm.trans ?_)
    exact sum_congr rfl fun i _ => sum_congr rfl fun i' _ => sum_congr rfl fun b _ => by ring
  simp only [traceSnd_apply, h, Matrix.mul_apply, star_apply, spaceTimeDual, of_apply,
    Fintype.sum_prod_type, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i' _ => ?_
  rw [sum_comm]

/-- The part of `U† (1 ⊗ a) U` that stays on the second site, in terms of `Ũ Ũ†`. -/
private theorem traceFst_conj_apply (a : Matrix α α ℂ) (d d' : α) :
    traceFst (star U * ((1 : Matrix α α ℂ) ⊗ₖ a) * U) d d'
      = ∑ q, ∑ q', a q q' * (spaceTimeDual U * star (spaceTimeDual U)) (q', d') (q, d) := by
  have h : ∀ c, (star U * ((1 : Matrix α α ℂ) ⊗ₖ a) * U) (c, d) (c, d')
      = ∑ q, ∑ q', ∑ p, a q q' * (U (p, q') (c, d') * star (U (p, q) (c, d))) := fun c => by
    simp only [Matrix.mul_apply, star_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_irrel,
      sum_const_zero, sum_ite_eq', mem_univ, ite_true, sum_mul]
    refine (sum_congr rfl fun _ _ => sum_comm).trans
      (sum_comm.trans (sum_congr rfl fun q _ => sum_comm.trans ?_))
    exact sum_congr rfl fun q' _ => sum_congr rfl fun p _ => by ring
  simp only [traceFst_apply, h, Matrix.mul_apply, star_apply, spaceTimeDual, of_apply,
    Fintype.sum_prod_type, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun q' _ => sum_comm

private theorem sum_single_mul (i i' : α) (f : α → α → ℂ) :
    ∑ j, ∑ j', Matrix.single i i' (1 : ℂ) j j' * f j j' = f i i' := by
  simp [Matrix.single_apply, ite_and]

private theorem trace_single_eq_one_apply (i i' : α) :
    (Matrix.single i i' (1 : ℂ)).trace = (1 : Matrix α α ℂ) i i' := by
  rcases eq_or_ne i i' with rfl | h
  · rw [trace_single_eq_same, Matrix.one_apply_eq]
  · rw [trace_single_eq_of_ne _ _ _ h, Matrix.one_apply_ne h]

/-- `Ũ† Ũ = 1` means that a one-site operator leaves nothing on the first site. -/
theorem star_spaceTimeDual_mul_self_eq_one_iff :
    star (spaceTimeDual U) * spaceTimeDual U = 1
      ↔ ∀ a : Matrix α α ℂ,
        traceSnd (star U * (a ⊗ₖ (1 : Matrix α α ℂ)) * U) = a.trace • 1 := by
  constructor
  · intro h a
    ext c c'
    rw [traceSnd_conj_apply, h]
    simp only [Matrix.one_apply, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero, sum_ite_eq,
      mem_univ, ite_true, sum_ite_irrel, sum_const_zero, Matrix.smul_apply, Matrix.trace,
      diag_apply, smul_eq_mul]
  · intro h
    ext ⟨i, c⟩ ⟨i', c'⟩
    have h1 := congrFun (congrFun (h (Matrix.single i i' 1)) c) c'
    rw [traceSnd_conj_apply, sum_single_mul i i'
      (fun j j' => (star (spaceTimeDual U) * spaceTimeDual U) (j, c) (j', c')),
      Matrix.smul_apply, trace_single_eq_one_apply, smul_eq_mul] at h1
    rw [h1]
    simp only [Matrix.one_apply, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl

/-- `Ũ Ũ† = 1` means that a one-site operator leaves nothing on the second site. -/
theorem spaceTimeDual_mul_star_eq_one_iff :
    spaceTimeDual U * star (spaceTimeDual U) = 1
      ↔ ∀ a : Matrix α α ℂ,
        traceFst (star U * ((1 : Matrix α α ℂ) ⊗ₖ a) * U) = a.trace • 1 := by
  constructor
  · intro h a
    ext d d'
    rw [traceFst_conj_apply, h]
    simp only [Matrix.one_apply, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, ite_true, sum_ite_irrel, sum_const_zero, Matrix.smul_apply, Matrix.trace,
      diag_apply, smul_eq_mul, eq_comm (a := d')]
  · intro h
    ext ⟨q', d'⟩ ⟨q, d⟩
    have h1 := congrFun (congrFun (h (Matrix.single q q' 1)) d) d'
    rw [traceFst_conj_apply, sum_single_mul q q'
      (fun j j' => (spaceTimeDual U * star (spaceTimeDual U)) (j', d') (j, d)),
      Matrix.smul_apply, trace_single_eq_one_apply, smul_eq_mul] at h1
    rw [h1]
    simp only [Matrix.one_apply, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero,
      eq_comm (a := q), eq_comm (a := d)]
    split_ifs <;> rfl

/-- **Dual unitarity**: a unitary gate is dual-unitary exactly if a one-site operator `a ⊗ 1`
leaves nothing on the first site: `tr₂ (U† (a ⊗ 1) U) = (tr a) 1`. -/
theorem isDualUnitary_iff (hU : U ∈ unitaryGroup (α × α) ℂ) :
    IsDualUnitary U ↔ ∀ a : Matrix α α ℂ,
      traceSnd (star U * (a ⊗ₖ (1 : Matrix α α ℂ)) * U) = a.trace • 1 := by
  rw [← star_spaceTimeDual_mul_self_eq_one_iff, ← mem_unitaryGroup_iff']
  exact ⟨fun h => h.dual_mem_unitary, fun h => ⟨hU, h⟩⟩

/-- **The mirror image**: equivalently `1 ⊗ a` leaves nothing on the second site. -/
theorem isDualUnitary_iff_mirror (hU : U ∈ unitaryGroup (α × α) ℂ) :
    IsDualUnitary U ↔ ∀ a : Matrix α α ℂ,
      traceFst (star U * ((1 : Matrix α α ℂ) ⊗ₖ a) * U) = a.trace • 1 := by
  rw [← spaceTimeDual_mul_star_eq_one_iff, ← mem_unitaryGroup_iff]
  exact ⟨fun h => h.dual_mem_unitary, fun h => ⟨hU, h⟩⟩

/-! ### The gate seen from the other side -/

/-- The gate with its two sites exchanged. -/
def swapLegs (U : Matrix (α × α) (α × α) ℂ) : Matrix (α × α) (α × α) ℂ :=
  U.submatrix Prod.swap Prod.swap

omit [Fintype α] [DecidableEq α] in
@[simp] theorem swapLegs_swapLegs : swapLegs (swapLegs U) = U := by
  ext i j
  simp [swapLegs]

theorem swapLegs_mem_unitaryGroup {U : Matrix (α × α) (α × α) ℂ}
    (hU : U ∈ unitaryGroup (α × α) ℂ) : swapLegs U ∈ unitaryGroup (α × α) ℂ := by
  rw [mem_unitaryGroup_iff'] at hU ⊢
  have h : star (swapLegs U) = swapLegs (star U) := rfl
  rw [h]
  change (star U).submatrix (Equiv.prodComm α α) (Equiv.prodComm α α)
    * U.submatrix (Equiv.prodComm α α) (Equiv.prodComm α α) = 1
  rw [submatrix_mul_equiv, hU, submatrix_one_equiv]

/-- Exchanging the sites keeps dual unitarity. -/
theorem isDualUnitary_swapLegs {U : Matrix (α × α) (α × α) ℂ} (h : IsDualUnitary U) :
    IsDualUnitary (swapLegs U) := by
  refine ⟨swapLegs_mem_unitaryGroup h.mem_unitary, ?_⟩
  have e : spaceTimeDual (swapLegs U) = (spaceTimeDual U)ᵀ := rfl
  rw [e]
  exact transpose_mem_unitaryGroup_iff.2 h.dual_mem_unitary

/-! ### One-site unitaries before and after the gate -/

/-- The gate with one-site unitaries before (`w₁`, `w₂`) and after (`v₁`, `v₂`). -/
def localGate (v₁ v₂ w₁ w₂ : Matrix α α ℂ) (U : Matrix (α × α) (α × α) ℂ) :
    Matrix (α × α) (α × α) ℂ :=
  (v₁ ⊗ₖ v₂) * U * (w₁ ⊗ₖ w₂)

variable {v₁ v₂ w₁ w₂ : Matrix α α ℂ}

theorem kronecker_mem_unitary (h₁ : v₁ ∈ unitaryGroup α ℂ) (h₂ : v₂ ∈ unitaryGroup α ℂ) :
    v₁ ⊗ₖ v₂ ∈ unitaryGroup (α × α) ℂ := by
  rw [mem_unitaryGroup_iff'] at h₁ h₂ ⊢
  rw [star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← star_eq_conjTranspose, ← star_eq_conjTranspose, h₁, h₂, one_kronecker_one]

theorem localGate_mem_unitaryGroup (hv₁ : v₁ ∈ unitaryGroup α ℂ) (hv₂ : v₂ ∈ unitaryGroup α ℂ)
    (hw₁ : w₁ ∈ unitaryGroup α ℂ) (hw₂ : w₂ ∈ unitaryGroup α ℂ)
    {U : Matrix (α × α) (α × α) ℂ} (hU : U ∈ unitaryGroup (α × α) ℂ) :
    localGate v₁ v₂ w₁ w₂ U ∈ unitaryGroup (α × α) ℂ :=
  mul_mem (mul_mem (kronecker_mem_unitary hv₁ hv₂) hU) (kronecker_mem_unitary hw₁ hw₂)

/-- `tr₂ ((w₁ ⊗ w₂)† X (w₁ ⊗ w₂)) = w₁† (tr₂ X) w₁`. -/
theorem traceSnd_conj_kronecker (hw₂ : w₂ ∈ unitaryGroup α ℂ)
    (X : Matrix (α × α) (α × α) ℂ) :
    traceSnd (star (w₁ ⊗ₖ w₂) * X * (w₁ ⊗ₖ w₂)) = star w₁ * traceSnd X * w₁ := by
  refine ext_iff_trace_mul_right.2 fun a => ?_
  have h : (w₁ ⊗ₖ w₂) * (a ⊗ₖ (1 : Matrix α α ℂ)) * star (w₁ ⊗ₖ w₂)
      = (w₁ * a * star w₁) ⊗ₖ 1 := by
    rw [star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, ← star_eq_conjTranspose, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff.1 hw₂]
  have hr : star w₁ * traceSnd X * w₁ * a = star w₁ * (traceSnd X * (w₁ * a)) := by
    simp only [Matrix.mul_assoc]
  rw [trace_traceSnd_mul, hr, trace_mul_comm (star w₁), Matrix.mul_assoc (traceSnd X),
    trace_traceSnd_mul, ← h]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (star (w₁ ⊗ₖ w₂))]
  simp only [Matrix.mul_assoc]

/-- `tr₁ ((w₁ ⊗ w₂)† X (w₁ ⊗ w₂)) = w₂† (tr₁ X) w₂`. -/
theorem traceFst_conj_kronecker (hw₁ : w₁ ∈ unitaryGroup α ℂ)
    (X : Matrix (α × α) (α × α) ℂ) :
    traceFst (star (w₁ ⊗ₖ w₂) * X * (w₁ ⊗ₖ w₂)) = star w₂ * traceFst X * w₂ := by
  refine ext_iff_trace_mul_right.2 fun a => ?_
  have h : (w₁ ⊗ₖ w₂) * ((1 : Matrix α α ℂ) ⊗ₖ a) * star (w₁ ⊗ₖ w₂)
      = 1 ⊗ₖ (w₂ * a * star w₂) := by
    rw [star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, ← star_eq_conjTranspose, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff.1 hw₁]
  have hr : star w₂ * traceFst X * w₂ * a = star w₂ * (traceFst X * (w₂ * a)) := by
    simp only [Matrix.mul_assoc]
  rw [trace_traceFst_mul, hr, trace_mul_comm (star w₂), Matrix.mul_assoc (traceFst X),
    trace_traceFst_mul, ← h]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (star (w₁ ⊗ₖ w₂))]
  simp only [Matrix.mul_assoc]

/-- The one-site unitaries after the gate only turn the operator on which it acts. -/
theorem star_localGate_conj (hv₂ : v₂ ∈ unitaryGroup α ℂ) (a : Matrix α α ℂ) :
    star (localGate v₁ v₂ w₁ w₂ U) * (a ⊗ₖ (1 : Matrix α α ℂ)) * localGate v₁ v₂ w₁ w₂ U
      = star (w₁ ⊗ₖ w₂) * (star U * ((star v₁ * a * v₁) ⊗ₖ 1) * U) * (w₁ ⊗ₖ w₂) := by
  have h : star (v₁ ⊗ₖ v₂) * (a ⊗ₖ (1 : Matrix α α ℂ)) * (v₁ ⊗ₖ v₂)
      = (star v₁ * a * v₁) ⊗ₖ 1 := by
    rw [star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, ← star_eq_conjTranspose, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.1 hv₂]
  have h' : ∀ Z, star (v₁ ⊗ₖ v₂) * ((a ⊗ₖ (1 : Matrix α α ℂ)) * ((v₁ ⊗ₖ v₂) * Z))
      = ((star v₁ * a * v₁) ⊗ₖ 1) * Z := fun Z => by
    rw [← h]
    simp only [Matrix.mul_assoc]
  rw [localGate, star_mul, star_mul]
  simp only [Matrix.mul_assoc, h']

/-- One-site unitaries before and after the gate keep dual unitarity. -/
theorem isDualUnitary_localGate (hv₁ : v₁ ∈ unitaryGroup α ℂ) (hv₂ : v₂ ∈ unitaryGroup α ℂ)
    (hw₁ : w₁ ∈ unitaryGroup α ℂ) (hw₂ : w₂ ∈ unitaryGroup α ℂ)
    {U : Matrix (α × α) (α × α) ℂ} (h : IsDualUnitary U) :
    IsDualUnitary (localGate v₁ v₂ w₁ w₂ U) := by
  rw [isDualUnitary_iff _ (localGate_mem_unitaryGroup hv₁ hv₂ hw₁ hw₂ h.mem_unitary)]
  intro a
  rw [star_localGate_conj U hv₂, traceSnd_conj_kronecker hw₂,
    (isDualUnitary_iff U h.mem_unitary).1 h, trace_mul_cycle, mem_unitaryGroup_iff.1 hv₁,
    one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, mem_unitaryGroup_iff'.1 hw₁]

/-! ### Examples -/

/-- The **swap** of the two sites. -/
def swapGate : Matrix (α × α) (α × α) ℂ := (1 : Matrix (α × α) (α × α) ℂ).submatrix Prod.swap id

theorem star_swapGate_conj (X : Matrix (α × α) (α × α) ℂ) :
    star swapGate * X * swapGate = swapLegs X := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [swapGate, swapLegs, Matrix.mul_apply, star_apply, submatrix_apply, Matrix.one_apply,
    id_eq, Fintype.sum_prod_type, Prod.swap_prod_mk, Prod.mk.injEq, ite_and, apply_ite star,
    star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true]

theorem swapGate_mem_unitaryGroup : swapGate (α := α) ∈ unitaryGroup (α × α) ℂ := by
  rw [mem_unitaryGroup_iff']
  have h := star_swapGate_conj (α := α) 1
  rw [Matrix.mul_one] at h
  rw [h]
  exact submatrix_one_equiv (Equiv.prodComm α α)

/-- Under the swap a one-site operator moves to the other site. -/
theorem star_swapGate_conj_kronecker (a b : Matrix α α ℂ) :
    star swapGate * (a ⊗ₖ b) * swapGate = b ⊗ₖ a := by
  rw [star_swapGate_conj]
  ext ⟨i, j⟩ ⟨k, l⟩
  exact mul_comm _ _

/-- **The swap is dual-unitary.** -/
theorem isDualUnitary_swapGate : IsDualUnitary (swapGate (α := α)) := by
  rw [isDualUnitary_iff _ swapGate_mem_unitaryGroup]
  intro a
  rw [star_swapGate_conj_kronecker, traceSnd_kronecker]

/-- **The unit gate is not dual-unitary** if a site has two states: the operator stays where it
is. -/
theorem not_isDualUnitary_one [Nontrivial α] :
    ¬IsDualUnitary (1 : Matrix (α × α) (α × α) ℂ) := by
  intro h
  obtain ⟨i, j, hij⟩ := exists_pair_ne α
  have h1 := (isDualUnitary_iff _ (one_mem _)).1 h (Matrix.single i i 1)
  rw [star_one, Matrix.one_mul, Matrix.mul_one, traceSnd_kronecker, trace_single_eq_same,
    one_smul, trace_one] at h1
  have h2 := congrFun (congrFun h1 j) j
  rw [Matrix.smul_apply, single_apply_of_row_ne hij, smul_zero, Matrix.one_apply_eq] at h2
  exact zero_ne_one h2

end PhysicsMath.QuantumMechanics.QuantumCircuits

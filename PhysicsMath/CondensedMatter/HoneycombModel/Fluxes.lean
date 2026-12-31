module

public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Tactic.Abel
public import PhysicsMath.CondensedMatter.HoneycombModel.Lattice

/-!
# The conserved fluxes of the honeycomb model

The hexagon of the cell `v` has, in order, the sites

`(v,0), (v,1), (v - (1,0), 0), (v + (-1,1), 1), (v + (-1,1), 0), (v + (0,1), 1)`,

and the link of the hexagon that leaves it at these sites has the kinds `x, y, z, x, y, z`. The
flux `W_v` is the product of the Pauli matrices of these kinds. It commutes with every link
operator, so with the Hamiltonian, and the fluxes commute with each other: every flux is a
conserved quantity (Kitaev). A Pauli matrix `σ^α_j` anticommutes with the two fluxes on both sides
of the link of the kind `α` at `j`, and commutes with all others.

That the fluxes are conserved and commute holds for all sides `L₁, L₂ ≥ 1`. That `W_v` is a
Hermitian involution and that the product of all fluxes is one are proved for `L₁, L₂ ≥ 2` (the
six sites of a hexagon are then different).

## Physical assumptions
Those of `Lattice`.

## Main definitions
- `flux v`: the operator `W_v`
- `flipBase α j`, `flipStep α`: the two cells whose fluxes `σ^α_j` flips
- `flipSign α j v`: `-1` if `σ^α_j` flips `W_v`, and `1` otherwise

## Main results
- `isHermitian_flux`, `flux_mul_self`: `W_v† = W_v`, `W_v² = 1`
- `flux_mul_pauliSite`: `W_v σ^α_j = ± σ^α_j W_v`
- `commute_flux_linkOp`, `commute_flux_honeycombHamiltonian`: **the fluxes are conserved**
- `commute_flux`: they commute with each other
- `noncommProd_flux`: `∏_v W_v = 1`

## Not covered
The values of the fluxes in the ground state (Lieb's theorem), and the two loops around the torus.

## References
- A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Phys. **321**, 2 (2006),
  doi 10.1016/j.aop.2005.10.005
- E. H. Lieb, *Flux Phase of the Half-Filled Band*, Phys. Rev. Lett. **73**, 2158 (1994),
  doi 10.1103/PhysRevLett.73.2158
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.HoneycombModel

open Matrix Finset Complex PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ToricCode

variable {L₁ L₂ : ℕ}

/-- The six sites of the hexagon of the cell `v`, in order. -/
def hexSite (v : Cell L₁ L₂) : Fin 6 → Site L₁ L₂ :=
  ![(v, 0), (v, 1), (v - (1, 0), 0), (v + (-1, 1), 1), (v + (-1, 1), 0), (v + (0, 1), 1)]

/-- The kind of the link that leaves the hexagon at its `k`-th site. -/
def hexKind : Fin 6 → Fin 3 := ![0, 1, 2, 0, 1, 2]

variable [NeZero L₁] [NeZero L₂]

/-- **The flux** `W_v = σˣ σʸ σᶻ σˣ σʸ σᶻ` of the hexagon of the cell `v`. -/
noncomputable def flux (v : Cell L₁ L₂) : QubitOp (Site L₁ L₂) :=
  ((List.finRange 6).map fun k => pauliSite (hexKind k) (hexSite v k)).prod

variable [Fact (1 < L₁)] [Fact (1 < L₂)]

omit [NeZero L₁] [NeZero L₂] in
/-- The six sites of a hexagon are different. -/
theorem hexSite_injective (v : Cell L₁ L₂) : Function.Injective (hexSite v) := by
  have h1 : (1 : ZMod L₁) ≠ 0 := one_ne_zero
  have h2 : (1 : ZMod L₂) ≠ 0 := one_ne_zero
  intro k l h
  fin_cases k <;> fin_cases l <;> first
    | rfl
    | (simp [hexSite, Prod.ext_iff, sub_eq_add_neg, h1, h2, h2.symm] at h)

private theorem commute_hex (v : Cell L₁ L₂) :
    (List.finRange 6).Pairwise fun k l =>
      Commute (pauliSite (hexKind k) (hexSite v k)) (pauliSite (hexKind l) (hexSite v l)) :=
  (List.nodup_finRange 6).imp fun h => commute_pauliSite ((hexSite_injective v).ne h) _ _

/-- A list of commuting Hermitian involutions has a Hermitian involution as its product. -/
private theorem isHermitian_prod_of_involution {m : Type*} [Fintype m] [DecidableEq m]
    (l : List (Matrix m m ℂ)) (hc : l.Pairwise Commute)
    (h : ∀ a ∈ l, a.IsHermitian ∧ a * a = 1) : l.prod.IsHermitian ∧ l.prod * l.prod = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.1 hc
    obtain ⟨hH, h1⟩ := ih hl fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨haH, ha1⟩ := h a List.mem_cons_self
    have hcomm : Commute a l.prod := Commute.list_prod_right l a ha
    rw [List.prod_cons]
    refine ⟨?_, ?_⟩
    · rw [IsHermitian, conjTranspose_mul, hH.eq, haH.eq, hcomm.eq]
    · rw [hcomm.symm.mul_mul_mul_comm, ha1, h1, one_mul]

private theorem flux_involution (v : Cell L₁ L₂) :
    (flux v).IsHermitian ∧ flux v * flux v = 1 := by
  refine isHermitian_prod_of_involution _ ?_ fun a ha => ?_
  · exact List.pairwise_map.2 (commute_hex v)
  · obtain ⟨k, _, rfl⟩ := List.mem_map.1 ha
    exact ⟨isHermitian_pauliSite _ _, pauliSite_mul_self _ _⟩

/-- **`W_v† = W_v`.** -/
theorem isHermitian_flux (v : Cell L₁ L₂) : (flux v).IsHermitian := (flux_involution v).1

/-- **`W_v² = 1`**: a flux takes the values `±1`. -/
theorem flux_mul_self (v : Cell L₁ L₂) : flux v * flux v = 1 := (flux_involution v).2

/-! ### The fluxes that a Pauli matrix flips -/

/-- The first of the two cells whose fluxes `σ^α_j` flips. -/
def flipBase (α : Fin 3) (j : Site L₁ L₂) : Cell L₁ L₂ :=
  if j.2 = 0 then j.1 + ![(1, -1), (0, 0), (0, 0)] α
  else j.1 + ![(0, -1), (0, -1), (0, 0)] α

/-- The step from the first to the second of these cells. -/
def flipStep (α : Fin 3) : Cell L₁ L₂ := ![(0, 1), (1, 0), (1, -1)] α

/-- `-1` at the cell `p` and `1` elsewhere. -/
def cellSign (v p : Cell L₁ L₂) : ℂ := if v = p then -1 else 1

/-- `-1` if `σ^α_j` flips the flux of the cell `v`, and `1` if it does not. -/
def flipSign (α : Fin 3) (j : Site L₁ L₂) (v : Cell L₁ L₂) : ℂ :=
  cellSign v (flipBase α j) * cellSign v (flipBase α j + flipStep α)

omit [NeZero L₁] [NeZero L₂] [Fact (1 < L₁)] [Fact (1 < L₂)] in
theorem cellSign_mul_self (v p : Cell L₁ L₂) : cellSign v p * cellSign v p = 1 := by
  unfold cellSign
  split_ifs <;> norm_num

omit [NeZero L₁] [NeZero L₂] [Fact (1 < L₁)] [Fact (1 < L₂)] in
theorem flipSign_mul_self (α : Fin 3) (j : Site L₁ L₂) (v : Cell L₁ L₂) :
    flipSign α j v * flipSign α j v = 1 := by
  rw [flipSign, mul_mul_mul_comm, cellSign_mul_self, cellSign_mul_self, one_mul]

omit [NeZero L₁] [NeZero L₂] [Fact (1 < L₁)] [Fact (1 < L₂)] in
private theorem prod_sign (v : Cell L₁ L₂) (α : Fin 3) (j : Site L₁ L₂) :
    ∏ k, (if hexSite v k = j ∧ hexKind k ≠ α then (-1 : ℂ) else 1) = flipSign α j v := by
  obtain ⟨u, s⟩ := j
  have h1 : ∀ a : Cell L₁ L₂, v - a = u ↔ v = u + a := fun a => sub_eq_iff_eq_add
  have h2 : ∀ a : Cell L₁ L₂, v + a = u ↔ v = u - a := fun a => eq_sub_iff_add_eq.symm
  have c1 : u - (-1, 1) = u + ((1, -1) : Cell L₁ L₂) := by
    ext <;> simp [sub_eq_add_neg]
  have c2 : u + (1, -1) + (0, 1) = u + ((1, 0) : Cell L₁ L₂) := by
    ext <;> simp
  have c3 : u - (0, 1) = u + ((0, -1) : Cell L₁ L₂) := by
    ext <;> simp [sub_eq_add_neg]
  have c4 : u + (0, -1) + (0, 1) = (u : Cell L₁ L₂) := by
    ext <;> simp
  have c5 : u + (0, -1) + (1, 0) = u + ((1, -1) : Cell L₁ L₂) := by
    ext <;> simp
  have c0 : u + ((0, 0) : Cell L₁ L₂) = u := add_zero u
  rw [Fin.prod_univ_six]
  fin_cases s <;> fin_cases α <;>
    simp [hexSite, hexKind, flipSign, flipBase, flipStep, cellSign, h1, h2, c1, c2, c3, c4, c5,
      c0] <;> split_ifs <;> ring

omit [Fact (1 < L₁)] [Fact (1 < L₂)] in
/-- **A Pauli matrix commutes or anticommutes with a flux**, according to `flipSign`. -/
theorem flux_mul_pauliSite (v : Cell L₁ L₂) (α : Fin 3) (j : Site L₁ L₂) :
    flux v * pauliSite α j = flipSign α j v • (pauliSite α j * flux v) := by
  have key : ∀ l : List (Fin 6),
      (l.map fun k => pauliSite (hexKind k) (hexSite v k)).prod * pauliSite α j
        = (l.map fun k => if hexSite v k = j ∧ hexKind k ≠ α then (-1 : ℂ) else 1).prod
          • (pauliSite α j * (l.map fun k => pauliSite (hexKind k) (hexSite v k)).prod) := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc, pauliSite_comm, smul_mul_assoc, smul_smul,
        mul_comm _ (ite _ _ _), mul_assoc]
  rw [flux, key, ← prod_sign, Fin.prod_univ_def]

/-! ### Conservation -/

omit [NeZero L₁] [NeZero L₂] [Fact (1 < L₁)] [Fact (1 < L₂)] in
/-- The two ends of a link of the kind `γ` flip the same fluxes with `σ^γ`. -/
theorem flipBase_link (γ : Fin 3) (u : Cell L₁ L₂) :
    flipBase γ (u + linkOffset γ, 1) = flipBase γ (u, 0) := by
  fin_cases γ <;> ext <;> simp [flipBase, linkOffset]

omit [Fact (1 < L₁)] [Fact (1 < L₂)] in
/-- **Every flux commutes with every link operator.** -/
theorem commute_flux_linkOp (v : Cell L₁ L₂) (γ : Fin 3) (u : Cell L₁ L₂) :
    Commute (flux v) (linkOp γ u) := by
  have h : flipSign γ (u + linkOffset γ, 1) v = flipSign γ (u, 0) v := by
    rw [flipSign, flipSign, flipBase_link]
  rw [commute_iff_eq, linkOp, ← mul_assoc, flux_mul_pauliSite, smul_mul_assoc, mul_assoc,
    flux_mul_pauliSite, h, mul_smul_comm, smul_smul, flipSign_mul_self, one_smul, mul_assoc]

omit [Fact (1 < L₁)] [Fact (1 < L₂)] in
/-- **The fluxes are conserved**: every flux commutes with the Hamiltonian. -/
theorem commute_flux_honeycombHamiltonian (J : Fin 3 → ℝ) (v : Cell L₁ L₂) :
    Commute (flux v) (honeycombHamiltonian J) := by
  refine (Commute.sum_right _ _ _ fun γ _ => ?_).neg_right
  exact (Commute.sum_right _ _ _ fun u _ => commute_flux_linkOp v γ u).smul_right _

/-- The six cells next to `w`. -/
def hexNeighbor (w : Cell L₁ L₂) : Fin 6 → Cell L₁ L₂ :=
  ![w + (1, 0), w + (1, -1), w + (0, -1), w + (-1, 0), w + (-1, 1), w + (0, 1)]

omit [NeZero L₁] [NeZero L₂] [Fact (1 < L₁)] [Fact (1 < L₂)] in
private theorem prod_flipSign_hex (v w : Cell L₁ L₂) :
    ∏ k, flipSign (hexKind k) (hexSite w k) v = 1 := by
  set n := hexNeighbor w with hn
  have h : ∀ k : Fin 6, flipSign (hexKind k) (hexSite w k) v
      = cellSign v (n k) * cellSign v (n (k + 1)) := by
    have e : ∀ k : Fin 6,
        (flipBase (hexKind k) (hexSite w k) = n k
          ∧ flipBase (hexKind k) (hexSite w k) + flipStep (hexKind k) = n (k + 1))
        ∨ (flipBase (hexKind k) (hexSite w k) = n (k + 1)
          ∧ flipBase (hexKind k) (hexSite w k) + flipStep (hexKind k) = n k) := by
      intro k
      fin_cases k <;> simp [hn, hexNeighbor, hexSite, hexKind, flipBase, flipStep, Prod.ext_iff,
        sub_eq_add_neg, add_assoc]
    intro k
    rcases e k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [flipSign, h2, h1]
    · rw [flipSign, h2, h1, mul_comm]
  calc _ = ∏ k : Fin 6, cellSign v (n k) * cellSign v (n k) := by
        simp only [h, Fin.prod_univ_six, Fin.reduceAdd]
        ring
    _ = 1 := prod_eq_one fun k _ => cellSign_mul_self v (n k)

omit [Fact (1 < L₁)] [Fact (1 < L₂)] in
/-- **The fluxes commute with each other.** -/
theorem commute_flux (v w : Cell L₁ L₂) : Commute (flux v) (flux w) := by
  have key : ∀ l : List (Fin 6),
      flux v * (l.map fun k => pauliSite (hexKind k) (hexSite w k)).prod
        = (l.map fun k => flipSign (hexKind k) (hexSite w k) v).prod
          • ((l.map fun k => pauliSite (hexKind k) (hexSite w k)).prod * flux v) := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← mul_assoc, flux_mul_pauliSite, smul_mul_assoc, mul_assoc, ih, mul_smul_comm,
        smul_smul, ← mul_assoc]
  have h := key (List.finRange 6)
  rwa [← Fin.prod_univ_def, prod_flipSign_hex, one_smul] at h

/-! ### The product of all fluxes -/

/-- The string of the flips of `W_v`. -/
private def fluxX (v : Cell L₁ L₂) : Site L₁ L₂ → ZMod 2 :=
  ∑ k, Pi.single (hexSite v k) (xBit (hexKind k))

/-- The string of the signs of `W_v`. -/
private def fluxZ (v : Cell L₁ L₂) : Site L₁ L₂ → ZMod 2 :=
  ∑ k, Pi.single (hexSite v k) (zBit (hexKind k))

/-- `W_v = - X^a Z^b`: the two factors `σʸ` give `i²`. -/
private theorem flux_eq_pauliOp (v : Cell L₁ L₂) : flux v = -pauliOp (fluxX v) (fluxZ v) := by
  have key : ∀ l : List (Fin 6), l.Nodup →
      (l.map fun k => pauliSite (hexKind k) (hexSite v k)).prod
        = (l.map fun k => pauliPhase (hexKind k)).prod
          • pauliOp (l.map fun k => Pi.single (hexSite v k) (xBit (hexKind k))).sum
              (l.map fun k => Pi.single (hexSite v k) (zBit (hexKind k))).sum := by
    intro l hl
    induction l with
    | nil => simp [pauliOp]
    | cons k l ih =>
      obtain ⟨hk, hl⟩ := List.nodup_cons.1 hl
      have h0 : (l.map fun m => Pi.single (hexSite v m) (xBit (hexKind m))).sum
          ⬝ᵥ Pi.single (M := fun _ => ZMod 2) (hexSite v k) (zBit (hexKind k)) = 0 := by
        have h : (l.map fun m => Pi.single (M := fun _ => ZMod 2) (hexSite v m)
            (xBit (hexKind m))).sum (hexSite v k) = 0 := by
          rw [Pi.list_sum_apply, List.map_map]
          refine List.sum_eq_zero fun x hx => ?_
          obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
          exact Pi.single_eq_of_ne ((hexSite_injective v).ne fun e => hk (by rwa [e])) _
        rw [dotProduct_single, h, zero_mul]
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [ih hl, pauliSite, smul_mul_smul_comm, pauliOp_mul, h0, AddChar.map_zero_eq_one,
        one_smul]
  rw [flux, key _ (List.nodup_finRange 6), ← Fin.prod_univ_def, ← Fin.sum_univ_def,
    ← Fin.sum_univ_def, ← fluxX, ← fluxZ]
  have hp : ∏ k, pauliPhase (hexKind k) = -1 := by
    simp [Fin.prod_univ_six, pauliPhase, hexKind]
  rw [hp, neg_smul, one_smul]

omit [NeZero L₁] [NeZero L₂] [Fact (1 < L₁)] [Fact (1 < L₂)] in
/-- The flips and the signs of `W_v` at the two sites of a cell. -/
private theorem fluxX_apply (v u : Cell L₁ L₂) (s : Fin 2) :
    fluxX v (u, s) = (if v = u then 1 else 0) + (if v = u + (1, -1) then 1 else 0) := by
  have h2 : ∀ a b : Cell L₁ L₂, b = v + a ↔ v = b - a := fun a b =>
    eq_comm.trans eq_sub_iff_add_eq.symm
  have c1 : u - (-1, 1) = u + ((1, -1) : Cell L₁ L₂) := by
    ext <;> simp [sub_eq_add_neg]
  fin_cases s <;>
    simp [fluxX, Fin.sum_univ_six, hexSite, hexKind, xBit, Pi.single_apply,
      Prod.ext_iff (α := Cell _ _), h2, c1] <;>
    exact if_congr eq_comm rfl rfl

omit [NeZero L₁] [NeZero L₂] [Fact (1 < L₁)] [Fact (1 < L₂)] in
private theorem fluxZ_apply (v u : Cell L₁ L₂) :
    fluxZ v (u, 0) = (if v = u + (1, 0) then 1 else 0) + (if v = u + (1, -1) then 1 else 0)
      ∧ fluxZ v (u, 1) = (if v = u then 1 else 0) + (if v = u + (0, -1) then 1 else 0) := by
  have h1 : ∀ a b : Cell L₁ L₂, b = v - a ↔ v = b + a := fun a b => eq_sub_iff_add_eq.trans eq_comm
  have h2 : ∀ a b : Cell L₁ L₂, b = v + a ↔ v = b - a := fun a b =>
    eq_comm.trans eq_sub_iff_add_eq.symm
  have c1 : u - (-1, 1) = u + ((1, -1) : Cell L₁ L₂) := by
    ext <;> simp [sub_eq_add_neg]
  have c2 : u - (0, 1) = u + ((0, -1) : Cell L₁ L₂) := by
    ext <;> simp [sub_eq_add_neg]
  constructor <;>
    simp [fluxZ, Fin.sum_univ_six, hexSite, hexKind, zBit, Pi.single_apply,
      Prod.ext_iff (α := Cell _ _), h1, h2, c1, c2]
  exact if_congr eq_comm rfl rfl

omit [Fact (1 < L₁)] [Fact (1 < L₂)] in
/-- The overlap of the flips of `W_w` with the signs of `W_v` counts how often `v` is next
to `w`. -/
private theorem fluxX_dotProduct_fluxZ (v w : Cell L₁ L₂) :
    fluxX w ⬝ᵥ fluxZ v = ((∑ g, if v = hexNeighbor w g then 1 else 0 : ℕ) : ZMod 2) := by
  have h : fluxX w ⬝ᵥ fluxZ v = fluxZ v (w, 0) + fluxZ v (w, 1) + fluxZ v (w + (-1, 1), 1)
      + fluxZ v (w + (-1, 1), 0) := by
    simp [fluxX, Fin.sum_univ_six, single_dotProduct, hexSite, hexKind, xBit]
  have c1 : w + (-1, 1) + (0, -1) = w + ((-1, 0) : Cell L₁ L₂) := by
    ext <;> simp [add_assoc]
  have c2 : w + (-1, 1) + (1, 0) = w + ((0, 1) : Cell L₁ L₂) := by
    ext <;> simp [add_assoc]
  have c3 : w + (-1, 1) + (1, -1) = (w : Cell L₁ L₂) := by
    ext <;> simp [add_assoc]
  rw [h, (fluxZ_apply v w).1, (fluxZ_apply v w).2, (fluxZ_apply v _).2, (fluxZ_apply v _).1, c1,
    c2, c3]
  have e : ∀ (g : Fin 6) (a : Cell L₁ L₂),
      ![w + (1, 0), w + (1, -1), w + (0, -1), w + (-1, 0), w + (-1, 1), w + (0, 1)] g = a →
        a = hexNeighbor w g := fun _ _ h => h.symm
  simp only [Fin.sum_univ_six, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [e 0 (w + (1, 0)) rfl, e 1 (w + (1, -1)) rfl, e 2 (w + (0, -1)) rfl,
    e 3 (w + (-1, 0)) rfl, e 4 (w + (-1, 1)) rfl, e 5 (w + (0, 1)) rfl]
  linear_combination CharTwo.add_self_eq_zero (if v = w then (1 : ZMod 2) else 0)

/-- **The product of all fluxes is one.** -/
theorem noncommProd_flux :
    (univ : Finset (Cell L₁ L₂)).noncommProd flux (fun v _ w _ _ => commute_flux v w) = 1 := by
  classical
  set c : Cell L₁ L₂ → Cell L₁ L₂ → ℕ := fun v w => ∑ g, if v = hexNeighbor w g then 1 else 0
    with hc
  -- the relation of neighbourhood is symmetric
  have hsymm : ∀ v w, c v w = c w v := by
    intro v w
    refine Fintype.sum_bijective (fun g : Fin 6 => g + 3) (Equiv.addRight 3).bijective _ _
      fun g => ?_
    have h : v = hexNeighbor w g ↔ w = hexNeighbor v (g + 3) := by
      fin_cases g <;>
        simp only [hexNeighbor, Fin.reduceAdd, Fin.reduceFinMk, Matrix.cons_val, Fin.zero_eta,
          Fin.mk_one] <;>
        constructor <;> rintro rfl <;> ext <;> simp [add_assoc]
    simp only [h]
  -- the product over a set of cells
  have key : ∀ s : Finset (Cell L₁ L₂), ∃ m : ℕ, 2 * m = ∑ v ∈ s, ∑ w ∈ s, c v w ∧
      s.noncommProd flux (fun v _ w _ _ => commute_flux v w)
        = ((-1 : ℂ) ^ (s.card + m)) • pauliOp (∑ v ∈ s, fluxX v) (∑ v ∈ s, fluxZ v) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, by simp, (noncommProd_empty _ _).trans ?_⟩
      simp [pauliOp]
    | insert a s ha ih =>
      obtain ⟨m, hm, hp⟩ := ih
      refine ⟨m + ∑ w ∈ s, c a w, ?_, ?_⟩
      · have h0 : c a a = 0 := by
          have h1 : (1 : ZMod L₁) ≠ 0 := one_ne_zero
          have h2 : (1 : ZMod L₂) ≠ 0 := one_ne_zero
          refine sum_eq_zero fun g _ => ite_eq_right ?_
          fin_cases g <;> simp [hexNeighbor, Prod.ext_iff, h1, h2]
        simp only [sum_insert ha, sum_add_distrib, h0, zero_add]
        rw [sum_congr rfl fun v _ => hsymm v a, mul_add, hm, two_mul]
        ring
      · have hsign : binSign ((∑ v ∈ s, fluxX v) ⬝ᵥ fluxZ a) = (-1 : ℂ) ^ ∑ w ∈ s, c a w := by
          have h : (∑ v ∈ s, fluxX v) ⬝ᵥ fluxZ a = ((∑ w ∈ s, c a w : ℕ) : ZMod 2) := by
            rw [sum_dotProduct, Nat.cast_sum]
            exact sum_congr rfl fun w _ => fluxX_dotProduct_fluxZ a w
          rw [h, ← nsmul_one, AddChar.map_nsmul_eq_pow, binSign_one]
        refine (noncommProd_insert_of_notMem _ _ _ _ ha).trans ?_
        rw [hp, flux_eq_pauliOp, mul_smul_comm, neg_mul,
          pauliOp_mul, hsign, card_insert_of_notMem ha, sum_insert ha, sum_insert ha, smul_neg,
          smul_smul, ← neg_smul]
        congr 1
        ring
  obtain ⟨m, hm, hp⟩ := key univ
  have h6 : ∀ v : Cell L₁ L₂, ∑ w, c v w = 6 := by
    intro v
    rw [sum_congr rfl fun w _ => hsymm v w]
    simp only [hc]
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hm' : m = 3 * (univ : Finset (Cell L₁ L₂)).card := by
    simp only [h6, sum_const, smul_eq_mul] at hm
    omega
  have h2 : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
  have hX : ∑ v : Cell L₁ L₂, fluxX v = 0 := by
    funext ⟨u, s⟩
    simp [fluxX_apply, sum_add_distrib, h2]
  have hZ : ∑ v : Cell L₁ L₂, fluxZ v = 0 := by
    funext ⟨u, s⟩
    fin_cases s <;> simp [(fluxZ_apply _ u).1, (fluxZ_apply _ u).2, sum_add_distrib, h2]
  rw [hp, hX, hZ, hm']
  have h4 : ∀ n : ℕ, (-1 : ℂ) ^ (n + 3 * n) = 1 := fun n => by
    rw [show n + 3 * n = 2 * (2 * n) by ring, pow_mul, neg_one_sq, one_pow]
  rw [h4, one_smul, pauliOp, xOp_zero, zOp_zero, mul_one]

end PhysicsMath.CondensedMatter.HoneycombModel

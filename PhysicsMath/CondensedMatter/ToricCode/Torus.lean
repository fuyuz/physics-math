module

public import PhysicsMath.CondensedMatter.ToricCode.GroundStates

/-!
# The toric code on the square lattice

The square lattice on a torus with `L₁ × L₂` vertices, with the edges `(v, 0)` from `v` to
`v + (1, 0)` and `(v, 1)` from `v` to `v + (0, 1)`; the face `v` is the square with the corner
`v` towards the lower left. There are `2 L₁ L₂` qubits.

The ground state is fourfold degenerate for every size, and no excited state is less than `4`
above it.

## Physical assumptions
None beyond the postulates of quantum mechanics. The lattice and the Hamiltonian describe the
system.

## Main definitions
- `torus L₁ L₂`: the complex
- `latticeLoopX k`, `latticeLoopY k`: the loops around the torus on the lattice
- `dualLoopX k`, `dualLoopY k`: the loops on the dual lattice; `dualLoopX` consists of edges in
  the first direction, and therefore runs around the second direction

## Main results
- `torus_prod_starOp`, `torus_prod_plaqOp`: `∏ A_v = 1`, `∏ B_p = 1`
- `torus_natCard_homology`, `torus_finrank_groundSpace`: **four ground states**
- `torus_gap`, `torus_exists_gap`: **the gap is 4**
- `latticeLoopX_add_mem` and its companions: parallel loops differ by a boundary

## References
- A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Phys. 303, 2 (2003)
- E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*,
  J. Math. Phys. 43, 4452 (2002)
- X.-G. Wen, *Mean-field theory of spin-liquid states with finite energy gap and topological
  orders*, Phys. Rev. B 44, 2664 (1991) (degeneracy on a torus as a sign of topological order)
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.CondensedMatter.ToricCode

open PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.ManyBody

variable {L₁ L₂ : ℕ}

/-- The vertices of the square lattice on the torus. They also label the faces. -/
abbrev TorusVertex (L₁ L₂ : ℕ) := ZMod L₁ × ZMod L₂

/-- The edges: a vertex and a direction. -/
abbrev TorusEdge (L₁ L₂ : ℕ) := TorusVertex L₁ L₂ × Fin 2

/-- The unit step in the direction `i`. -/
def torusStep (i : Fin 2) : TorusVertex L₁ L₂ := if i = 0 then (1, 0) else (0, 1)

variable [NeZero L₁] [NeZero L₂]

private theorem two_eq_zero_bit : (2 : ZMod 2) = 0 := by decide

/-- The square lattice on the torus. -/
def torus (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂] :
    Complex2 (TorusVertex L₁ L₂) (TorusEdge L₁ L₂) (TorusVertex L₁ L₂) where
  d1 := Matrix.of fun w e => (Pi.single e.1 1 + Pi.single (e.1 + torusStep e.2) 1 :
    TorusVertex L₁ L₂ → ZMod 2) w
  d2 := Matrix.of fun e p => (Pi.single (p, 0) 1 + Pi.single (p + (0, 1), 0) 1
    + Pi.single (p, 1) 1 + Pi.single (p + (1, 0), 1) 1 : TorusEdge L₁ L₂ → ZMod 2) e
  d1_mul_d2 := by
    ext w p
    have hp : ∀ u v : TorusVertex L₁ L₂, (w = u + v) = (u = w - v) := fun u v =>
      propext (by rw [eq_sub_iff_add_eq, eq_comm])
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, mul_add, Pi.add_apply,
      sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ite_true]
    simp only [torusStep, Fin.isValue, ite_true, one_ne_zero, ite_false, hp]
    have h1 : (p + (0, 1) = w - (1, 0)) = (p = w - (1, 0) - (0, 1)) :=
      propext (by rw [eq_sub_iff_add_eq (a := p)])
    have h2 : (p + (1, 0) = w - (0, 1)) = (p = w - (0, 1) - (1, 0)) :=
      propext (by rw [eq_sub_iff_add_eq (a := p)])
    simp only [eq_comm (a := w), h1, h2, sub_right_comm w (0, 1) (1, 0)]
    linear_combination ((if p = w then (1 : ZMod 2) else 0)
      + (if p = w - (0, 1) then 1 else 0) + (if p = w - (1, 0) then 1 else 0)
      + (if p = w - (1, 0) - (0, 1) then 1 else 0)) * two_eq_zero_bit

/-! ### The boundary maps -/

theorem torus_vecMul_d1 (g : TorusVertex L₁ L₂ → ZMod 2) (e : TorusEdge L₁ L₂) :
    (g ᵥ* (torus L₁ L₂).d1) e = g e.1 + g (e.1 + torusStep e.2) := by
  have h : (fun w => (torus L₁ L₂).d1 w e)
      = Pi.single e.1 1 + Pi.single (e.1 + torusStep e.2) 1 := rfl
  change g ⬝ᵥ (fun w => (torus L₁ L₂).d1 w e) = _
  rw [h, dotProduct_add, dotProduct_single_one, dotProduct_single_one]

theorem torus_vecMul_d2 (a : TorusEdge L₁ L₂ → ZMod 2) (p : TorusVertex L₁ L₂) :
    (a ᵥ* (torus L₁ L₂).d2) p
      = a (p, 0) + a (p + (0, 1), 0) + a (p, 1) + a (p + (1, 0), 1) := by
  have h : (fun e => (torus L₁ L₂).d2 e p) = Pi.single (p, 0) 1 + Pi.single (p + (0, 1), 0) 1
      + Pi.single (p, 1) 1 + Pi.single (p + (1, 0), 1) 1 := rfl
  change a ⬝ᵥ (fun e => (torus L₁ L₂).d2 e p) = _
  simp only [h, dotProduct_add, dotProduct_single_one]

theorem torus_d1_mulVec (b : TorusEdge L₁ L₂ → ZMod 2) (w : TorusVertex L₁ L₂) :
    ((torus L₁ L₂).d1 *ᵥ b) w
      = b (w, 0) + b (w - (1, 0), 0) + b (w, 1) + b (w - (0, 1), 1) := by
  have h : ∀ u v : TorusVertex L₁ L₂, (w = u + v) = (u = w - v) := fun u v =>
    propext (by rw [eq_sub_iff_add_eq, eq_comm])
  simp only [mulVec, dotProduct, torus, Matrix.of_apply, Pi.add_apply, Pi.single_apply,
    Fintype.sum_prod_type (f := fun e : TorusEdge L₁ L₂ => _), Fin.sum_univ_two, torusStep,
    Fin.isValue, ite_true, one_ne_zero, ite_false, h, add_mul, ite_mul, one_mul, zero_mul,
    sum_add_distrib]
  simp only [eq_comm (a := w), sum_ite_eq', mem_univ, ite_true]
  ring

theorem torus_d2_mulVec_zero (f : TorusVertex L₁ L₂ → ZMod 2) (v : TorusVertex L₁ L₂) :
    ((torus L₁ L₂).d2 *ᵥ f) (v, 0) = f v + f (v - (0, 1)) := by
  have h : ∀ p : TorusVertex L₁ L₂, (v = p + (0, 1)) = (p = v - (0, 1)) := fun p =>
    propext (by rw [eq_sub_iff_add_eq, eq_comm])
  simp only [mulVec, dotProduct, torus, Matrix.of_apply, Pi.add_apply, Pi.single_apply,
    Prod.mk.injEq, Fin.isValue, zero_ne_one, and_false, ite_false, add_zero, and_true, h,
    add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib]
  simp only [eq_comm (a := v), sum_ite_eq', mem_univ, ite_true]

theorem torus_d2_mulVec_one (f : TorusVertex L₁ L₂ → ZMod 2) (v : TorusVertex L₁ L₂) :
    ((torus L₁ L₂).d2 *ᵥ f) (v, 1) = f v + f (v - (1, 0)) := by
  have h : ∀ p : TorusVertex L₁ L₂, (v = p + (1, 0)) = (p = v - (1, 0)) := fun p =>
    propext (by rw [eq_sub_iff_add_eq, eq_comm])
  simp only [mulVec, dotProduct, torus, Matrix.of_apply, Pi.add_apply, Pi.single_apply,
    Prod.mk.injEq, Fin.isValue, one_ne_zero, and_false, ite_false, zero_add, and_true, h,
    add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib]
  simp only [eq_comm (a := v), sum_ite_eq', mem_univ, ite_true]

/-- Every edge has two ends: the product of all stars is trivial. -/
theorem torus_one_vecMul_d1 : (1 : TorusVertex L₁ L₂ → ZMod 2) ᵥ* (torus L₁ L₂).d1 = 0 :=
  funext fun e => by
    rw [torus_vecMul_d1]
    exact CharTwo.add_self_eq_zero (1 : ZMod 2)

/-- Every edge lies on two faces: the torus has no boundary. -/
theorem torus_d2_mulVec_one_eq_zero : (torus L₁ L₂).d2 *ᵥ 1 = 0 :=
  funext fun ⟨v, i⟩ => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [torus_d2_mulVec_zero]
      exact CharTwo.add_self_eq_zero (1 : ZMod 2)
    · rw [torus_d2_mulVec_one]
      exact CharTwo.add_self_eq_zero (1 : ZMod 2)

private theorem noncommProd_xOp {ι E : Type*} [Fintype E] [DecidableEq E] (s : Finset ι)
    (a : ι → E → ZMod 2) (h : (s : Set ι).Pairwise (Function.onFun Commute fun i => xOp (a i))) :
    s.noncommProd (fun i => xOp (a i)) h = xOp (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [noncommProd_insert_of_notMem _ _ _ _ hi, ih, xOp_mul, sum_insert hi]

private theorem noncommProd_zOp {ι E : Type*} [Fintype E] [DecidableEq E] (s : Finset ι)
    (b : ι → E → ZMod 2) (h : (s : Set ι).Pairwise (Function.onFun Commute fun i => zOp (b i))) :
    s.noncommProd (fun i => zOp (b i)) h = zOp (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [noncommProd_insert_of_notMem _ _ _ _ hi, ih, zOp_mul, sum_insert hi]

/-- **`∏_v A_v = 1`**. -/
theorem torus_prod_starOp :
    univ.noncommProd (torus L₁ L₂).starOp
      (fun v _ w _ _ => (torus L₁ L₂).star_commute_star v w) = 1 := by
  refine (noncommProd_xOp univ (fun v => (torus L₁ L₂).d1 v) _).trans ?_
  have h : ∑ v, (torus L₁ L₂).d1 v = 1 ᵥ* (torus L₁ L₂).d1 := by
    funext e
    exact (Finset.sum_apply e univ _).trans (sum_congr rfl fun v _ => (one_mul _).symm)
  rw [h, torus_one_vecMul_d1, xOp_zero]

/-- **`∏_p B_p = 1`**. -/
theorem torus_prod_plaqOp :
    univ.noncommProd (torus L₁ L₂).plaqOp
      (fun p _ q _ _ => (torus L₁ L₂).plaq_commute_plaq p q) = 1 := by
  refine (noncommProd_zOp univ (fun p e => (torus L₁ L₂).d2 e p) _).trans ?_
  have h : (∑ p, fun e => (torus L₁ L₂).d2 e p) = (torus L₁ L₂).d2 *ᵥ 1 := by
    funext e
    exact (Finset.sum_apply e univ _).trans (sum_congr rfl fun p _ => (mul_one _).symm)
  rw [h, torus_d2_mulVec_one_eq_zero, zOp_zero]

/-! ### Homology and degeneracy -/

private theorem eq_of_shift_invariant {α : Type*} (g : TorusVertex L₁ L₂ → α)
    (h1 : ∀ v, g (v + (1, 0)) = g v) (h2 : ∀ v, g (v + (0, 1)) = g v)
    (v : TorusVertex L₁ L₂) : g v = g 0 := by
  have key : ∀ (u : TorusVertex L₁ L₂), (∀ w, g (w + u) = g w) →
      ∀ (n : ℕ) w, g (w + n • u) = g w := by
    intro u hu n
    induction n with
    | zero => simp
    | succ n ih =>
      intro w
      rw [succ_nsmul, ← add_assoc, hu, ih]
  have hv : v = 0 + v.1.val • ((1, 0) : TorusVertex L₁ L₂) + v.2.val • (0, 1) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [key _ h2, key _ h1]

omit [NeZero L₁] [NeZero L₂] in
private theorem natCard_const {W : Submodule (ZMod 2) (TorusVertex L₁ L₂ → ZMod 2)}
    (hW : ∀ g, g ∈ W ↔ ∀ v, g v = g 0) : Nat.card W = 2 := by
  have e : W ≃ ZMod 2 :=
    { toFun := fun g => g.1 0
      invFun := fun c => ⟨fun _ => c, (hW _).2 fun _ => rfl⟩
      left_inv := fun g => Subtype.ext (funext fun v => ((hW _).1 g.2 v).symm)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_zmod]

/-- The torus is connected: only the constant sets of vertices have an empty coboundary. -/
theorem torus_eq_of_vecMul_d1_eq_zero {g : TorusVertex L₁ L₂ → ZMod 2}
    (h : g ᵥ* (torus L₁ L₂).d1 = 0) (v w : TorusVertex L₁ L₂) : g v = g w := by
  have hs : ∀ (v : TorusVertex L₁ L₂) i, g (v + torusStep i) = g v := fun v i => by
    have := congrFun h (v, i)
    rw [torus_vecMul_d1, Pi.zero_apply, CharTwo.add_eq_zero] at this
    exact this.symm
  have h0 := eq_of_shift_invariant g (fun v => hs v 0) fun v => hs v 1
  rw [h0 v, h0 w]

theorem torus_natCard_ker_coboundary :
    Nat.card (LinearMap.ker (torus L₁ L₂).d1.vecMulLinear) = 2 := by
  refine natCard_const fun g => ?_
  rw [LinearMap.mem_ker, vecMulLinear_apply]
  refine ⟨fun h v => torus_eq_of_vecMul_d1_eq_zero h v 0, fun h => funext fun e => ?_⟩
  rw [torus_vecMul_d1, h e.1, h (e.1 + _), Pi.zero_apply, CharTwo.add_self_eq_zero]

theorem torus_natCard_ker_boundary :
    Nat.card (LinearMap.ker (torus L₁ L₂).d2.mulVecLin) = 2 := by
  refine natCard_const fun f => ?_
  rw [LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro h
    refine eq_of_shift_invariant f (fun v => ?_) fun v => ?_
    · have := congrFun h (v + (1, 0), 1)
      rwa [torus_d2_mulVec_one, Pi.zero_apply, CharTwo.add_eq_zero, add_sub_cancel_right]
        at this
    · have := congrFun h (v + (0, 1), 0)
      rwa [torus_d2_mulVec_zero, Pi.zero_apply, CharTwo.add_eq_zero, add_sub_cancel_right]
        at this
  · intro h
    funext ⟨v, i⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [torus_d2_mulVec_zero, h v, h (v - _), Pi.zero_apply, CharTwo.add_self_eq_zero]
    · rw [torus_d2_mulVec_one, h v, h (v - _), Pi.zero_apply, CharTwo.add_self_eq_zero]

/-- The first homology of the torus over `ZMod 2` has four elements. -/
theorem torus_natCard_homology : Nat.card (torus L₁ L₂).Homology = 4 := by
  have h := (torus L₁ L₂).natCard_homology_mul
  have h1 := natCard_ker_mul_natCard_range (torus L₁ L₂).d1.vecMulLinear
  have h2 := natCard_ker_mul_natCard_range (torus L₁ L₂).d2.mulVecLin
  rw [torus_natCard_ker_coboundary, natCard_range_vecMulLinear, Nat.card_eq_fintype_card
    (α := TorusVertex L₁ L₂ → ZMod 2), Fintype.card_fun, ZMod.card] at h1
  rw [torus_natCard_ker_boundary, Nat.card_eq_fintype_card (α := TorusVertex L₁ L₂ → ZMod 2),
    Fintype.card_fun, ZMod.card] at h2
  have hE : Fintype.card (TorusEdge L₁ L₂)
      = Fintype.card (TorusVertex L₁ L₂) + Fintype.card (TorusVertex L₁ L₂) := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_two]
  rw [hE, pow_add] at h
  set n := 2 ^ Fintype.card (TorusVertex L₁ L₂)
  have hn : 0 < n * n := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  refine Nat.eq_of_mul_eq_mul_right hn ?_
  calc Nat.card (torus L₁ L₂).Homology * (n * n)
      = Nat.card (torus L₁ L₂).Homology
          * ((2 * Nat.card (LinearMap.range (torus L₁ L₂).d1.mulVecLin))
            * (2 * Nat.card (torus L₁ L₂).boundaries)) := by rw [h1, h2]
    _ = 4 * (Nat.card (torus L₁ L₂).Homology
          * (Nat.card (LinearMap.range (torus L₁ L₂).d1.mulVecLin)
            * Nat.card (torus L₁ L₂).boundaries)) := by ring
    _ = 4 * (n * n) := by rw [h]

/-- **On the torus the ground state is fourfold degenerate**, for every size. -/
theorem torus_finrank_groundSpace :
    Module.finrank ℂ (torus L₁ L₂).groundSpace = 4 := by
  rw [Complex2.finrank_groundSpace, torus_natCard_homology]

/-! ### The gap -/

private theorem even_hammingNorm {ι : Type*} [Fintype ι] (s : ι → ZMod 2) (h : s ⬝ᵥ 1 = 0) :
    Even (hammingNorm s) := by
  have h1 : ∑ i, s i = (hammingNorm s : ZMod 2) := by
    have key : ∀ x : ZMod 2, x = if x ≠ 0 then 1 else 0 := by decide
    conv_lhs => arg 2; ext i; rw [key (s i)]
    rw [sum_boole]
    rfl
  rw [dotProduct_one, h1, ZMod.natCast_eq_zero_iff_even] at h
  exact h

/-- On the torus, violated stars come in even numbers, and so do violated plaquettes. -/
theorem torus_even_of_isSyndrome {s t : TorusVertex L₁ L₂ → ZMod 2}
    (h : (torus L₁ L₂).IsSyndrome s t) : Even (hammingNorm s) ∧ Even (hammingNorm t) := by
  obtain ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ := h
  rw [mulVecLin_apply] at hb
  rw [vecMulLinear_apply] at ha
  constructor
  · refine even_hammingNorm s ?_
    rw [← hb, dotProduct_comm, dotProduct_mulVec, torus_one_vecMul_d1, zero_dotProduct]
  · refine even_hammingNorm t ?_
    rw [← ha, ← dotProduct_mulVec, torus_d2_mulVec_one_eq_zero, dotProduct_zero]

/-- **The gap**: every excited energy is at least `4` above the ground energy. -/
theorem torus_gap {s t : TorusVertex L₁ L₂ → ZMod 2} (h : (torus L₁ L₂).IsSyndrome s t)
    (h0 : (torus L₁ L₂).energy s t ≠ (torus L₁ L₂).groundEnergy) :
    (torus L₁ L₂).groundEnergy + 4 ≤ (torus L₁ L₂).energy s t := by
  have hne : hammingNorm s + hammingNorm t ≠ 0 := fun hc => by
    obtain ⟨hs, ht⟩ := Nat.add_eq_zero_iff.1 hc
    exact h0 (((torus L₁ L₂).energy_eq_groundEnergy_iff s t).2
      ⟨hammingNorm_eq_zero.1 hs, hammingNorm_eq_zero.1 ht⟩)
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := torus_even_of_isSyndrome h
  have h2 : 2 ≤ hammingNorm s + hammingNorm t := by omega
  have h3 : (2 : ℝ) ≤ hammingNorm s + hammingNorm t := by exact_mod_cast h2
  rw [Complex2.energy]
  linarith

/-- The gap is attained as soon as the lattice has two vertices in the first direction. -/
theorem torus_exists_gap [Fact (1 < L₁)] :
    ∃ s t, (torus L₁ L₂).IsSyndrome s t ∧
      (torus L₁ L₂).energy s t = (torus L₁ L₂).groundEnergy + 4 := by
  set b : TorusEdge L₁ L₂ → ZMod 2 := Pi.single (0, 0) 1 with hb
  refine ⟨(torus L₁ L₂).d1 *ᵥ b, 0, ⟨⟨b, rfl⟩, zero_mem _⟩, ?_⟩
  have h10 : ((1, 0) : TorusVertex L₁ L₂) ≠ 0 := fun h => one_ne_zero (Prod.ext_iff.1 h).1
  have hs : (torus L₁ L₂).d1 *ᵥ b = Pi.single 0 1 + Pi.single (1, 0) 1 := by
    rw [hb, mulVec_single_one]
    funext w
    change (Pi.single 0 1 + Pi.single (0 + torusStep 0) 1 : TorusVertex L₁ L₂ → ZMod 2) w = _
    rw [zero_add]
    rfl
  have h2 : hammingNorm ((torus L₁ L₂).d1 *ᵥ b) = 2 := by
    rw [hs, hammingNorm]
    refine Eq.trans ?_ (card_pair h10.symm)
    refine congrArg card (Finset.ext fun w => ?_)
    rw [mem_filter_univ, mem_insert, mem_singleton, Pi.add_apply, Pi.single_apply,
      Pi.single_apply]
    by_cases h0 : w = 0
    · subst h0
      simp [h10.symm]
    · by_cases h1 : w = (1, 0)
      · subst h1
        simp [h10]
      · simp [h0, h1]
  rw [Complex2.energy, h2, hammingNorm_zero]
  push_cast
  ring

/-! ### Loops around the torus -/

/-- The loop of the lattice in the first direction, at the height `k`. -/
def latticeLoopX (k : ZMod L₂) : TorusEdge L₁ L₂ → ZMod 2 :=
  fun e => if e.2 = 0 ∧ e.1.2 = k then 1 else 0

/-- The loop of the lattice in the second direction, at the position `k`. -/
def latticeLoopY (k : ZMod L₁) : TorusEdge L₁ L₂ → ZMod 2 :=
  fun e => if e.2 = 1 ∧ e.1.1 = k then 1 else 0

/-- The loop of the dual lattice that consists of the edges of the first direction at the position
`k`; it runs in the second direction. -/
def dualLoopX (k : ZMod L₁) : TorusEdge L₁ L₂ → ZMod 2 :=
  fun e => if e.2 = 0 ∧ e.1.1 = k then 1 else 0

/-- The loop of the dual lattice that consists of the edges of the second direction at the height
`k`; it runs in the first direction. -/
def dualLoopY (k : ZMod L₂) : TorusEdge L₁ L₂ → ZMod 2 :=
  fun e => if e.2 = 1 ∧ e.1.2 = k then 1 else 0

omit [NeZero L₁] [NeZero L₂] in
private theorem d1_latticeLoop_aux (k : ZMod L₁) (w : TorusVertex L₁ L₂) :
    (w - (0, 1)).1 = k ↔ w.1 = k := by simp

theorem d1_mulVec_latticeLoopX (k : ZMod L₂) :
    (torus L₁ L₂).d1 *ᵥ latticeLoopX k = 0 := by
  funext w
  have h : (w - (1, 0)).2 = w.2 := by simp
  simp only [torus_d1_mulVec, latticeLoopX, h, Fin.isValue, true_and, one_ne_zero, false_and,
    ite_false, CharTwo.add_self_eq_zero, Pi.zero_apply]

theorem d1_mulVec_latticeLoopY (k : ZMod L₁) :
    (torus L₁ L₂).d1 *ᵥ latticeLoopY k = 0 := by
  funext w
  simp only [torus_d1_mulVec, latticeLoopY, d1_latticeLoop_aux, Fin.isValue, true_and,
    zero_ne_one, false_and, ite_false, zero_add, CharTwo.add_self_eq_zero,
    Pi.zero_apply]

theorem dualLoopX_vecMul_d2 (k : ZMod L₁) : dualLoopX k ᵥ* (torus L₁ L₂).d2 = 0 := by
  funext p
  have h : (p + (0, 1)).1 = p.1 := by simp
  simp only [torus_vecMul_d2, dualLoopX, h, Fin.isValue, true_and, one_ne_zero, false_and,
    ite_false, CharTwo.add_self_eq_zero, Pi.zero_apply]

theorem dualLoopY_vecMul_d2 (k : ZMod L₂) : dualLoopY k ᵥ* (torus L₁ L₂).d2 = 0 := by
  funext p
  have h : (p + (1, 0)).2 = p.2 := by simp
  simp only [torus_vecMul_d2, dualLoopY, h, Fin.isValue, true_and, zero_ne_one, false_and,
    ite_false, zero_add, CharTwo.add_self_eq_zero, Pi.zero_apply]

theorem latticeLoopX_dotProduct_dualLoopX (k : ZMod L₂) (k' : ZMod L₁) :
    latticeLoopX k ⬝ᵥ dualLoopX k' = 1 := by
  have h : ∀ e : TorusEdge L₁ L₂, latticeLoopX k e * dualLoopX k' e
      = if e = ((k', k), 0) then 1 else 0 := by
    intro ⟨⟨x, y⟩, i⟩
    simp only [latticeLoopX, dualLoopX, Prod.mk.injEq, ite_and]
    split_ifs <;> simp
  simp only [dotProduct, h, sum_ite_eq', mem_univ, ite_true]

theorem latticeLoopY_dotProduct_dualLoopY (k : ZMod L₁) (k' : ZMod L₂) :
    latticeLoopY k ⬝ᵥ dualLoopY k' = 1 := by
  have h : ∀ e : TorusEdge L₁ L₂, latticeLoopY k e * dualLoopY k' e
      = if e = ((k, k'), 1) then 1 else 0 := by
    intro ⟨⟨x, y⟩, i⟩
    simp only [latticeLoopY, dualLoopY, Prod.mk.injEq, ite_and]
    split_ifs <;> simp
  simp only [dotProduct, h, sum_ite_eq', mem_univ, ite_true]

theorem latticeLoopX_dotProduct_dualLoopY (k k' : ZMod L₂) :
    (latticeLoopX k : TorusEdge L₁ L₂ → ZMod 2) ⬝ᵥ dualLoopY k' = 0 := by
  refine sum_eq_zero fun e _ => ?_
  simp only [latticeLoopX, dualLoopY, ite_and]
  split_ifs <;> first | omega | simp

theorem latticeLoopY_dotProduct_dualLoopX (k k' : ZMod L₁) :
    (latticeLoopY k : TorusEdge L₁ L₂ → ZMod 2) ⬝ᵥ dualLoopX k' = 0 := by
  refine sum_eq_zero fun e _ => ?_
  simp only [latticeLoopY, dualLoopX, ite_and]
  split_ifs <;> first | omega | simp

/-! ### Loops in the same class -/

private theorem mem_of_step {n : ℕ} [NeZero n] {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (W : Submodule (ZMod 2) M) (c : ZMod n → M) (h : ∀ k, c (k + 1) + c k ∈ W) (k : ZMod n) :
    c k + c 0 ∈ W := by
  have h2 : ∀ x : M, x + x = 0 := fun x => by
    rw [← two_smul (ZMod 2), two_eq_zero_bit, zero_smul]
  have key : ∀ m : ℕ, c m + c 0 ∈ W := by
    intro m
    induction m with
    | zero => rw [Nat.cast_zero, h2]; exact zero_mem _
    | succ m ih =>
      have := add_mem (h m) ih
      rwa [add_assoc, ← add_assoc (c m), h2, zero_add, ← Nat.cast_add_one] at this
  simpa using key k.val

theorem dualLoopX_add_mem (k : ZMod L₁) :
    dualLoopX k + dualLoopX 0 ∈ (torus L₁ L₂).coboundaries := by
  refine mem_of_step (torus L₁ L₂).coboundaries (dualLoopX (L₂ := L₂))
    (fun k => ⟨fun v => if v.1 = k + 1 then 1 else 0, ?_⟩) k
  funext ⟨v, i⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp [torus_vecMul_d1, torusStep, dualLoopX]
  · have h : (v + (0, 1)).1 = v.1 := by simp
    simp [torus_vecMul_d1, torusStep, dualLoopX, h, CharTwo.add_self_eq_zero]

theorem dualLoopY_add_mem (k : ZMod L₂) :
    dualLoopY k + dualLoopY 0 ∈ (torus L₁ L₂).coboundaries := by
  refine mem_of_step (torus L₁ L₂).coboundaries (dualLoopY (L₁ := L₁))
    (fun k => ⟨fun v => if v.2 = k + 1 then 1 else 0, ?_⟩) k
  funext ⟨v, i⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have h : (v + (1, 0)).2 = v.2 := by simp
    simp [torus_vecMul_d1, torusStep, dualLoopY, h, CharTwo.add_self_eq_zero]
  · simp [torus_vecMul_d1, torusStep, dualLoopY]

theorem latticeLoopX_add_mem (k : ZMod L₂) :
    latticeLoopX k + latticeLoopX 0 ∈ (torus L₁ L₂).boundaries := by
  refine mem_of_step (torus L₁ L₂).boundaries (latticeLoopX (L₁ := L₁))
    (fun k => ⟨fun p => if p.2 = k then 1 else 0, ?_⟩) k
  funext ⟨v, i⟩
  rw [mulVecLin_apply]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp [torus_d2_mulVec_zero, latticeLoopX, sub_eq_iff_eq_add, add_comm]
  · have h : (v - (1, 0)).2 = v.2 := by simp
    simp [torus_d2_mulVec_one, latticeLoopX, h, CharTwo.add_self_eq_zero]

theorem latticeLoopY_add_mem (k : ZMod L₁) :
    latticeLoopY k + latticeLoopY 0 ∈ (torus L₁ L₂).boundaries := by
  refine mem_of_step (torus L₁ L₂).boundaries (latticeLoopY (L₂ := L₂))
    (fun k => ⟨fun p => if p.1 = k then 1 else 0, ?_⟩) k
  funext ⟨v, i⟩
  rw [mulVecLin_apply]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have h : (v - (0, 1)).1 = v.1 := by simp
    simp [torus_d2_mulVec_zero, latticeLoopY, h, CharTwo.add_self_eq_zero]
  · simp [torus_d2_mulVec_one, latticeLoopY, sub_eq_iff_eq_add, add_comm]

end PhysicsMath.CondensedMatter.ToricCode

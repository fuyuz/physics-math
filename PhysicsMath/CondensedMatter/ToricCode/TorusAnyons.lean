module

public import PhysicsMath.CondensedMatter.ToricCode.Strings
public import PhysicsMath.CondensedMatter.ToricCode.Torus
public import PhysicsMath.Mathematics.AnticommutingPairs

/-!
# Loop operators and anyon statistics on the torus

The operators `Z` along the two loops of the lattice and `X` along the two loops of the dual
lattice commute with `H` and form two independent pairs of Pauli matrices. Hence every eigenspace
of every Hamiltonian that commutes with these four operators has a dimension divisible by four.

**Statistics.** Following Levin and Wen, take three hopping operators `t₁`, `t₂`, `t₃` that move a
particle between one site and three others. The products `t₂ t₃ t₁` and `t₁ t₃ t₂` move two
particles, that start on the first two of the three other sites, to the same final sites, but with
their roles exchanged. The exchange phase `θ` is defined by `t₂ t₃ t₁ = θ t₁ t₃ t₂`; phases of
the single hops cancel. For `e` particles (hops `Z`) and `m` particles (hops `X`) it is `+1`:
they are bosons. For the composite of an `e` at the vertex `v` and an `m` at the face `v`, whose
hop is the product of the two, it is `-1`: it is a **fermion**.

## Physical assumptions
None beyond the postulates of quantum mechanics.

## Main results
- `loopZ_mul_loopX`, `commute_hamiltonian_loop`: the algebra of the loop operators
- `four_dvd_finrank_eigenspace`: the degeneracy forced by the loop operators
- `torus_even_of_hasSyndrome`: there is no state with a single `e` or a single `m`
- `hop_exchange_e`, `hop_exchange_m`: `e` and `m` are bosons
- `hop_exchange_fermion`: `e m` is a fermion

## References
- A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Phys. 303, 2 (2003)
- M. Levin, X.-G. Wen, *Fermions, strings, and gauge fields in lattice spin models*,
  Phys. Rev. B 67, 245316 (2003)
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.CondensedMatter.ToricCode

open PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.ManyBody

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

/-! ### Loop operators -/

/-- `Z` along the loop of the lattice in the direction `i`. -/
noncomputable def loopZ (i : Fin 2) : QubitOp (TorusEdge L₁ L₂) :=
  zOp (if i = 0 then latticeLoopX 0 else latticeLoopY 0)

/-- `X` along the loop of the dual lattice that crosses the loop of `loopZ i` once. -/
noncomputable def loopX (i : Fin 2) : QubitOp (TorusEdge L₁ L₂) :=
  xOp (if i = 0 then dualLoopX 0 else dualLoopY 0)

theorem loopZ_mul_self (i : Fin 2) :
    (loopZ i : QubitOp (TorusEdge L₁ L₂)) * loopZ i = 1 := zOp_mul_self _

theorem loopX_mul_self (i : Fin 2) :
    (loopX i : QubitOp (TorusEdge L₁ L₂)) * loopX i = 1 := xOp_mul_self _

/-- **The algebra of two pairs of Pauli matrices**: `Z_i X_j = (-1)^(δ_ij) X_j Z_i`. -/
theorem loopZ_mul_loopX (i j : Fin 2) :
    (loopZ i : QubitOp (TorusEdge L₁ L₂)) * loopX j
      = (if i = j then (-1 : ℂ) else 1) • (loopX j * loopZ i) := by
  rw [loopZ, loopX, zOp_mul_xOp]
  congr 1
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals simp [dotProduct_comm (dualLoopX _), dotProduct_comm (dualLoopY _),
    latticeLoopX_dotProduct_dualLoopX, latticeLoopY_dotProduct_dualLoopY,
    latticeLoopX_dotProduct_dualLoopY, latticeLoopY_dotProduct_dualLoopX]

/-- The loop operators commute with the Hamiltonian, so they act on the ground space. -/
theorem commute_hamiltonian_loop (i : Fin 2) :
    Commute (torus L₁ L₂).hamiltonian (loopZ i) ∧
      Commute (torus L₁ L₂).hamiltonian (loopX i) := by
  constructor
  · refine (torus L₁ L₂).commute_hamiltonian_zOp ?_
    split_ifs
    exacts [d1_mulVec_latticeLoopX 0, d1_mulVec_latticeLoopY 0]
  · refine (torus L₁ L₂).commute_hamiltonian_xOp ?_
    split_ifs
    exacts [dualLoopX_vecMul_d2 0, dualLoopY_vecMul_d2 0]

/-- **The loop operators alone force a degeneracy**: every eigenspace of an operator that commutes
with the four of them has a dimension divisible by four. -/
theorem four_dvd_finrank_eigenspace (K : QubitOp (TorusEdge L₁ L₂))
    (hZ : ∀ i, Commute K (loopZ i)) (hX : ∀ i, Commute K (loopX i)) (μ : ℂ) :
    4 ∣ Module.finrank ℂ (Module.End.eigenspace K.mulVecLin μ) := by
  set W := Module.End.eigenspace K.mulVecLin μ with hW
  have hmaps : ∀ A : QubitOp (TorusEdge L₁ L₂), Commute K A → ∀ x ∈ W, A.mulVecLin x ∈ W := by
    intro A hA x hx
    rw [hW, Module.End.mem_eigenspace_iff, mulVecLin_apply] at hx ⊢
    rw [mulVecLin_apply, mulVec_mulVec, hA.eq, ← mulVec_mulVec, hx, mulVec_smul]
  let z : Fin 2 → Module.End ℂ W := fun i => (loopZ i).mulVecLin.restrict (hmaps _ (hZ i))
  let x : Fin 2 → Module.End ℂ W := fun i => (loopX i).mulVecLin.restrict (hmaps _ (hX i))
  have hz : ∀ i (w : W), (z i w : (TorusEdge L₁ L₂ → ZMod 2) → ℂ)
      = loopZ i *ᵥ (w : (TorusEdge L₁ L₂ → ZMod 2) → ℂ) := fun i w => rfl
  have hx : ∀ i (w : W), (x i w : (TorusEdge L₁ L₂ → ZMod 2) → ℂ)
      = loopX i *ᵥ (w : (TorusEdge L₁ L₂ → ZMod 2) → ℂ) := fun i w => rfl
  have hzx : ∀ i j, x j * z i = (if i = j then (-1 : ℂ) else 1) • (z i * x j) := by
    intro i j
    refine LinearMap.ext fun w => Subtype.ext ?_
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, Submodule.coe_smul, hz, hx,
      mulVec_mulVec, loopZ_mul_loopX, smul_mulVec, smul_smul]
    split_ifs <;> simp
  refine four_dvd_finrank_of_anticommuting_pairs (z₁ := z 0) (z₂ := z 1) (x₁ := x 0) (x₂ := x 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  iterate 4
    refine LinearMap.ext fun w => Subtype.ext ?_
    simp only [mul_apply_eq_comp, one_apply_eq_self, hz, hx, mulVec_mulVec, loopZ_mul_self,
      loopX_mul_self, one_mulVec]
  · rw [hzx, ite_eq_left rfl]
    exact neg_one_smul ℂ (z 0 * x 0)
  · rw [hzx, ite_eq_left rfl]
    exact neg_one_smul ℂ (z 1 * x 1)
  · refine LinearMap.ext fun w => Subtype.ext ?_
    simp only [mul_apply_eq_comp, hz, mulVec_mulVec, loopZ, zOp_mul, add_comm]
  · rw [commute_iff_eq, hzx, ite_eq_right (by decide), one_smul]
  · rw [commute_iff_eq, hzx, ite_eq_right (by decide), one_smul]

/-! ### Single anyons do not exist -/

/-- **No single anyon**: on the torus every state with a definite syndrome has an even number of
`e` particles and an even number of `m` particles. -/
theorem torus_even_of_hasSyndrome {ψ : (TorusEdge L₁ L₂ → ZMod 2) → ℂ}
    {s t : TorusVertex L₁ L₂ → ZMod 2} (h : (torus L₁ L₂).HasSyndrome ψ s t) (hψ : ψ ≠ 0) :
    Even (hammingNorm s) ∧ Even (hammingNorm t) :=
  torus_even_of_isSyndrome (h.isSyndrome _ hψ)

/-! ### Hopping operators -/

/-- The hop of the composite `e m` from the site `v` in the first direction: the `e` moves along
the edge `(v, 0)`, the `m` crosses the edge `(v + (1, 0), 1)`. -/
noncomputable def hopRight (v : TorusVertex L₁ L₂) : QubitOp (TorusEdge L₁ L₂) :=
  pauliOp (Pi.single (v + (1, 0), 1) 1) (Pi.single (v, 0) 1)

/-- The hop of the composite in the second direction. -/
noncomputable def hopUp (v : TorusVertex L₁ L₂) : QubitOp (TorusEdge L₁ L₂) :=
  pauliOp (Pi.single (v + (0, 1), 0) 1) (Pi.single (v, 1) 1)

/-- The hop of the composite against the first direction. -/
noncomputable def hopLeft (v : TorusVertex L₁ L₂) : QubitOp (TorusEdge L₁ L₂) :=
  pauliOp (Pi.single (v, 1) 1) (Pi.single (v - (1, 0), 0) 1)

/-- The ends of the three strings: each hop moves the vertex of the `e` and the face of the `m`
from `v` to the same neighbour. -/
theorem hop_ends (v : TorusVertex L₁ L₂) :
    ((torus L₁ L₂).d1 *ᵥ Pi.single (v, 0) 1 = Pi.single v 1 + Pi.single (v + (1, 0)) 1
      ∧ Pi.single (v + (1, 0), 1) 1 ᵥ* (torus L₁ L₂).d2
        = Pi.single v 1 + Pi.single (v + (1, 0)) 1)
    ∧ ((torus L₁ L₂).d1 *ᵥ Pi.single (v, 1) 1 = Pi.single v 1 + Pi.single (v + (0, 1)) 1
      ∧ Pi.single (v + (0, 1), 0) 1 ᵥ* (torus L₁ L₂).d2
        = Pi.single v 1 + Pi.single (v + (0, 1)) 1)
    ∧ ((torus L₁ L₂).d1 *ᵥ Pi.single (v - (1, 0), 0) 1
        = Pi.single v 1 + Pi.single (v - (1, 0)) 1
      ∧ Pi.single (v, 1) 1 ᵥ* (torus L₁ L₂).d2
        = Pi.single v 1 + Pi.single (v - (1, 0)) 1) := by
  have h1 : ∀ e : TorusEdge L₁ L₂, (torus L₁ L₂).d1 *ᵥ Pi.single e 1
      = Pi.single e.1 1 + Pi.single (e.1 + torusStep e.2) 1 := fun e => by
    rw [mulVec_single_one]
    rfl
  have h2 : ∀ e : TorusEdge L₁ L₂, Pi.single e 1 ᵥ* (torus L₁ L₂).d2
      = fun p => (torus L₁ L₂).d2 e p := fun e => single_one_vecMul _ _
  have h0 : ∀ (u w : TorusVertex L₁ L₂) (i : Fin 2),
      (torus L₁ L₂).d2 (u, i) w = (Pi.single (w, 0) 1 + Pi.single (w + (0, 1), 0) 1
        + Pi.single (w, 1) 1 + Pi.single (w + (1, 0), 1) 1 : TorusEdge L₁ L₂ → ZMod 2) (u, i) :=
    fun _ _ _ => rfl
  have hx : ∀ u w : TorusVertex L₁ L₂, (u = w + (1, 0)) = (w = u - (1, 0)) := fun u w =>
    propext (by rw [eq_sub_iff_add_eq, eq_comm])
  have hy : ∀ u w : TorusVertex L₁ L₂, (u = w + (0, 1)) = (w = u - (0, 1)) := fun u w =>
    propext (by rw [eq_sub_iff_add_eq, eq_comm])
  refine ⟨⟨h1 _, ?_⟩, ⟨h1 _, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [h2]
    funext p
    simp only [h0, Pi.add_apply, Pi.single_apply, Prod.mk.injEq, Fin.isValue, one_ne_zero,
      and_false, ite_false, zero_add, and_true, add_left_inj, eq_comm (a := v + (1, 0))]
    exact add_comm _ _
  · rw [h2]
    funext p
    simp only [h0, Pi.add_apply, Pi.single_apply, Prod.mk.injEq, Fin.isValue, zero_ne_one,
      and_false, ite_false, add_zero, and_true, add_left_inj, eq_comm (a := v + (0, 1))]
    exact add_comm _ _
  · rw [h1, add_comm]
    simp [torusStep]
  · rw [h2]
    funext p
    simp only [h0, Pi.add_apply, Pi.single_apply, Prod.mk.injEq, Fin.isValue, one_ne_zero,
      and_false, ite_false, zero_add, and_true, hx, eq_comm (a := p)]

/-- Three hops of `e` particles from a common site: the exchange phase is `+1`. -/
theorem hop_exchange_e {E : Type*} [Fintype E] [DecidableEq E] (b₁ b₂ b₃ : E → ZMod 2) :
    zOp b₂ * zOp b₃ * zOp b₁ = zOp b₁ * zOp b₃ * zOp b₂ := by
  simp only [zOp_mul]
  exact congrArg _ (by abel)

/-- Three hops of `m` particles from a common site: the exchange phase is `+1`. -/
theorem hop_exchange_m {E : Type*} [Fintype E] [DecidableEq E] (a₁ a₂ a₃ : E → ZMod 2) :
    xOp a₂ * xOp a₃ * xOp a₁ = xOp a₁ * xOp a₃ * xOp a₂ := by
  simp only [xOp_mul]
  exact congrArg _ (by abel)

/-- Reversing the order of three Pauli operators. -/
private theorem pauliOp_reverse {E : Type*} [Fintype E] [DecidableEq E]
    (a₁ b₁ a₂ b₂ a₃ b₃ : E → ZMod 2) :
    pauliOp a₂ b₂ * pauliOp a₃ b₃ * pauliOp a₁ b₁
      = binSign ((a₁ ⬝ᵥ b₂ + a₂ ⬝ᵥ b₁) + (a₁ ⬝ᵥ b₃ + a₃ ⬝ᵥ b₁) + (a₂ ⬝ᵥ b₃ + a₃ ⬝ᵥ b₂))
        • (pauliOp a₁ b₁ * pauliOp a₃ b₃ * pauliOp a₂ b₂) := by
  simp only [pauliOp_mul, smul_mul_assoc, smul_smul, ← AddChar.map_add_eq_mul]
  have ha : a₂ + a₃ + a₁ = a₁ + a₃ + a₂ := by abel
  have hb : b₂ + b₃ + b₁ = b₁ + b₃ + b₂ := by abel
  rw [ha, hb]
  refine congrArg (fun x => binSign x • _) ?_
  have h2 : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
  simp only [dotProduct_add]
  linear_combination (-1 : ZMod 2) * h2 (a₂ ⬝ᵥ b₁) - h2 (a₃ ⬝ᵥ b₁) - h2 (a₂ ⬝ᵥ b₃)

/-- **The composite `e m` is a fermion**: for its three hops from a common site the exchange phase
is `-1`. -/
theorem hop_exchange_fermion [Fact (1 < L₁)] [Fact (1 < L₂)] (v : TorusVertex L₁ L₂) :
    hopUp v * hopLeft v * hopRight v = -(hopRight v * hopLeft v * hopUp v) := by
  have hx : ((1, 0) : TorusVertex L₁ L₂) ≠ 0 := fun h => one_ne_zero (Prod.ext_iff.1 h).1
  have hy : ((0, 1) : TorusVertex L₁ L₂) ≠ 0 := fun h => one_ne_zero (Prod.ext_iff.1 h).2
  have h01 : (0 : Fin 2) ≠ 1 := zero_ne_one
  have hRU : (Pi.single (v + (1, 0), 1) 1 : TorusEdge L₁ L₂ → ZMod 2) ⬝ᵥ Pi.single (v, 1) 1
      = 0 := by
    rw [single_one_dotProduct, Pi.single_eq_of_ne]
    exact fun h => hx (add_eq_left.1 (Prod.ext_iff.1 h).1)
  have hUR : (Pi.single (v + (0, 1), 0) 1 : TorusEdge L₁ L₂ → ZMod 2) ⬝ᵥ Pi.single (v, 0) 1
      = 0 := by
    rw [single_one_dotProduct, Pi.single_eq_of_ne]
    exact fun h => hy (add_eq_left.1 (Prod.ext_iff.1 h).1)
  have hRL : (Pi.single (v + (1, 0), 1) 1 : TorusEdge L₁ L₂ → ZMod 2)
      ⬝ᵥ Pi.single (v - (1, 0), 0) 1 = 0 := by
    rw [single_one_dotProduct, Pi.single_eq_of_ne]
    exact fun h => h01 (Prod.ext_iff.1 h).2.symm
  have hLR : (Pi.single (v, 1) 1 : TorusEdge L₁ L₂ → ZMod 2) ⬝ᵥ Pi.single (v, 0) 1 = 0 := by
    rw [single_one_dotProduct, Pi.single_eq_of_ne]
    exact fun h => h01 (Prod.ext_iff.1 h).2.symm
  have hUL : (Pi.single (v + (0, 1), 0) 1 : TorusEdge L₁ L₂ → ZMod 2)
      ⬝ᵥ Pi.single (v - (1, 0), 0) 1 = 0 := by
    rw [single_one_dotProduct, Pi.single_eq_of_ne]
    refine fun h => hy ?_
    have h' := (Prod.ext_iff.1 (Prod.ext_iff.1 h).1).2
    simp only [Prod.snd_add, Prod.snd_sub, sub_zero, add_eq_left] at h'
    exact Prod.ext rfl h'
  have hLU : (Pi.single (v, 1) 1 : TorusEdge L₁ L₂ → ZMod 2) ⬝ᵥ Pi.single (v, 1) 1 = 1 := by
    rw [single_one_dotProduct, Pi.single_eq_same]
  rw [hopUp, hopLeft, hopRight, pauliOp_reverse, hRU, hUR, hRL, hLR, hUL, hLU]
  simp only [add_zero, zero_add, binSign_one, neg_one_smul]

end PhysicsMath.CondensedMatter.ToricCode

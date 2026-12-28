module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import PhysicsMath.CondensedMatter.ToricCode.Stabilizer

/-!
# Spectrum and ground states of the toric code

Every energy of `H = - ∑ A_v - ∑ B_p` is `E₀ + 2k`, where `E₀` is minus the number of terms and
`k` the number of stars and plaquettes with eigenvalue `-1`. The ground states satisfy every
term separately, `A_v ψ = ψ` and `B_p ψ = ψ` (the model is frustration free), and their space has
the dimension `|H₁|`, the number of homology classes of closed chains of edges. A basis is given
by the states `loopState γ`: the equal superposition of all configurations in one class of closed
loops on the dual lattice.

## Physical assumptions
None beyond the postulates of quantum mechanics. The complex and the Hamiltonian describe the
system.

## Main definitions
- `HasSyndrome ψ s t`: `A_v ψ = (-1)^(s v) ψ` and `B_p ψ = (-1)^(t p) ψ`
- `energy s t`, `groundEnergy`, `groundSpace`
- `loopState γ`

## Main results
- `hasEigenvalue_iff`: the spectrum consists of the energies of the syndromes
- `hamiltonian_mulVec_eq_groundEnergy_iff`: **no frustration**
- `finrank_groundSpace`: **the degeneracy is the number of homology classes**
- `basis_groundSpace`: the loop states of the classes form a basis

## References
- A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Phys. 303, 2 (2003)
- E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*,
  J. Math. Phys. 43, 4452 (2002)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.ToricCode

open PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.ManyBody

namespace Complex2

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq E]
  (C : Complex2 V E F)

/-! ### Syndromes and energies -/

/-- The state `ψ` has the syndrome `(s, t)`: it is a common eigenvector of all stars and
plaquettes, with the eigenvalues `(-1)^(s v)` and `(-1)^(t p)`. -/
structure HasSyndrome (ψ : (E → ZMod 2) → ℂ) (s : V → ZMod 2) (t : F → ZMod 2) : Prop where
  /-- The eigenvalues of the star operators. -/
  star : ∀ v, C.starOp v *ᵥ ψ = binSign (s v) • ψ
  /-- The eigenvalues of the plaquette operators. -/
  plaq : ∀ p, C.plaqOp p *ᵥ ψ = binSign (t p) • ψ

/-- The ground energy: minus the number of terms. -/
def groundEnergy (_ : Complex2 V E F) : ℝ := -(Fintype.card V + Fintype.card F)

/-- The energy of the syndrome `(s, t)`: two units for every violated term. -/
def energy (s : V → ZMod 2) (t : F → ZMod 2) : ℝ :=
  C.groundEnergy + 2 * (hammingNorm s + hammingNorm t)

omit [DecidableEq E] in
theorem energy_zero : C.energy 0 0 = C.groundEnergy := by
  simp [energy]

omit [DecidableEq E] in
/-- No syndrome has an energy below the ground energy. -/
theorem groundEnergy_le_energy (s : V → ZMod 2) (t : F → ZMod 2) :
    C.groundEnergy ≤ C.energy s t :=
  le_add_of_nonneg_right (mul_nonneg zero_le_two (add_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)))

omit [DecidableEq E] in
theorem energy_eq_groundEnergy_iff (s : V → ZMod 2) (t : F → ZMod 2) :
    C.energy s t = C.groundEnergy ↔ s = 0 ∧ t = 0 := by
  rw [energy, add_eq_left, mul_eq_zero, or_iff_right two_ne_zero, ← Nat.cast_add,
    Nat.cast_eq_zero, add_eq_zero, hammingNorm_eq_zero, hammingNorm_eq_zero]

private theorem sum_binSign {ι : Type*} [Fintype ι] (s : ι → ZMod 2) :
    ∑ i, binSign (s i) = (Fintype.card ι : ℂ) - 2 * hammingNorm s := by
  have h : ∀ i, binSign (s i) = 1 - 2 * if s i ≠ 0 then 1 else 0 := fun i => by
    rw [binSign_eq_ite]
    split_ifs <;> first | ring1 | contradiction
  simp only [h, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← mul_sum,
    sum_boole, hammingNorm]

theorem HasSyndrome.hamiltonian_mulVec {ψ : (E → ZMod 2) → ℂ} {s : V → ZMod 2}
    {t : F → ZMod 2} (h : C.HasSyndrome ψ s t) :
    C.hamiltonian *ᵥ ψ = (C.energy s t : ℂ) • ψ := by
  simp only [hamiltonian, sub_mulVec, neg_mulVec, sum_mulVec, h.star, h.plaq, ← sum_smul,
    sum_binSign, energy, groundEnergy]
  push_cast
  module

/-! ### Syndromes and sectors -/

variable [DecidableEq V] [DecidableEq F]

theorem hasSyndrome_sector_mulVec (s : V → ZMod 2) (t : F → ZMod 2) (φ : (E → ZMod 2) → ℂ) :
    C.HasSyndrome (C.sector s t *ᵥ φ) s t where
  star v := by rw [mulVec_mulVec, C.star_mul_sector, smul_mulVec]
  plaq p := by rw [mulVec_mulVec, C.plaq_mul_sector, smul_mulVec]

private theorem mul_eq_smul_of_isHermitian {A P : QubitOp E} {c : ℂ} (hA : A.IsHermitian)
    (hP : P.IsHermitian) (hc : star c = c) (h : A * P = c • P) : P * A = c • P := by
  have h' := congrArg conjTranspose h
  rwa [conjTranspose_mul, conjTranspose_smul, hA.eq, hP.eq, hc] at h'

private theorem sector_mulVec_eq_zero_of_eigen {A : QubitOp E} {s : V → ZMod 2}
    {t : F → ZMod 2} {ψ : (E → ZMod 2) → ℂ} {a b : ℂ} (hA : A.IsHermitian) (ha : star a = a)
    (h : A * C.sector s t = a • C.sector s t) (hψ : A *ᵥ ψ = b • ψ) (hab : a ≠ b) :
    C.sector s t *ᵥ ψ = 0 := by
  have h' := mul_eq_smul_of_isHermitian hA (C.isHermitian_sector s t) ha h
  have h1 : a • (C.sector s t *ᵥ ψ) = b • (C.sector s t *ᵥ ψ) := by
    rw [← smul_mulVec, ← h', ← mulVec_mulVec, hψ, mulVec_smul]
  rw [← sub_eq_zero, ← sub_smul] at h1
  exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hab)

theorem sum_sector_mulVec (ψ : (E → ZMod 2) → ℂ) : ∑ s, ∑ t, C.sector s t *ᵥ ψ = ψ := by
  simp only [← sum_mulVec, C.sum_sector, one_mulVec]

private theorem binSign_injective : Function.Injective (binSign : ZMod 2 → ℂ) := by
  intro x y h
  have h1 : binSign (x + y) = 1 := by rw [AddChar.map_add_eq_mul, h, binSign_mul_self]
  exact CharTwo.add_eq_zero.1 ((binSign_eq_one_iff _).1 h1)

/-- A state with the syndrome `(s, t)` lies in the sector of `(s, t)`. -/
theorem hasSyndrome_iff_sector_mulVec {ψ : (E → ZMod 2) → ℂ} {s : V → ZMod 2}
    {t : F → ZMod 2} : C.HasSyndrome ψ s t ↔ C.sector s t *ᵥ ψ = ψ := by
  refine ⟨fun h => ?_, fun h => h ▸ C.hasSyndrome_sector_mulVec s t ψ⟩
  have h0 : ∀ s' t', (s', t') ≠ (s, t) → C.sector s' t' *ᵥ ψ = 0 := by
    intro s' t' hne
    rcases not_and_or.1 (fun e => hne (Prod.ext_iff.2 e)) with hs | ht
    · obtain ⟨v, hv⟩ := Function.ne_iff.1 hs
      exact C.sector_mulVec_eq_zero_of_eigen (C.isHermitian_star v) (star_binSign _)
        (C.star_mul_sector v s' t') (h.star v) (binSign_injective.ne hv)
    · obtain ⟨p, hp⟩ := Function.ne_iff.1 ht
      exact C.sector_mulVec_eq_zero_of_eigen (C.isHermitian_plaq p) (star_binSign _)
        (C.plaq_mul_sector p s' t') (h.plaq p) (binSign_injective.ne hp)
  conv_rhs => rw [← C.sum_sector_mulVec ψ]
  rw [sum_eq_single s, sum_eq_single t]
  · exact fun t' _ ht => h0 _ _ fun e => ht (Prod.ext_iff.1 e).2
  · exact fun hc => absurd (mem_univ _) hc
  · exact fun s' _ hs => sum_eq_zero fun t' _ => h0 _ _ fun e => hs (Prod.ext_iff.1 e).1
  · exact fun hc => absurd (mem_univ _) hc

omit [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F] in
/-- A nonzero state can only have a syndrome that is a boundary and a coboundary. -/
theorem HasSyndrome.isSyndrome [Finite V] [Finite F] {ψ : (E → ZMod 2) → ℂ}
    {s : V → ZMod 2} {t : F → ZMod 2}
    (h : C.HasSyndrome ψ s t) (hψ : ψ ≠ 0) : C.IsSyndrome s t := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite F
  classical
  refine (C.sector_ne_zero_iff s t).1 fun h0 => hψ ?_
  rw [← C.hasSyndrome_iff_sector_mulVec.1 h, h0, zero_mulVec]

omit [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F] in
/-- Every syndrome occurs. -/
theorem IsSyndrome.exists_hasSyndrome [Finite V] [Finite F] {s : V → ZMod 2} {t : F → ZMod 2}
    (h : C.IsSyndrome s t) :
    ∃ ψ, ψ ≠ 0 ∧ C.HasSyndrome ψ s t := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite F
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ, C.sector s t *ᵥ φ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact (C.sector_ne_zero_iff s t).2 h
      (ext_of_mulVec_single fun σ => by rw [hc, zero_mulVec])
  exact ⟨_, hφ, C.hasSyndrome_sector_mulVec s t φ⟩

private theorem hamiltonian_mul_sector (s : V → ZMod 2) (t : F → ZMod 2) :
    C.hamiltonian * C.sector s t = (C.energy s t : ℂ) • C.sector s t := by
  refine ext_of_mulVec_single fun σ => ?_
  rw [← mulVec_mulVec, (C.hasSyndrome_sector_mulVec s t _).hamiltonian_mulVec, smul_mulVec]

private theorem sector_mulVec_eq_zero_of_energy {s : V → ZMod 2} {t : F → ZMod 2}
    {ψ : (E → ZMod 2) → ℂ} {μ : ℂ} (hψ : C.hamiltonian *ᵥ ψ = μ • ψ)
    (h : (C.energy s t : ℂ) ≠ μ) : C.sector s t *ᵥ ψ = 0 :=
  C.sector_mulVec_eq_zero_of_eigen C.isHermitian_hamiltonian (Complex.conj_ofReal _)
    (C.hamiltonian_mul_sector s t) hψ h

omit [DecidableEq V] [DecidableEq F] in
/-- **The spectrum**: the eigenvalues of `H` are the energies of the syndromes. -/
theorem hasEigenvalue_iff (μ : ℂ) :
    (∃ ψ, ψ ≠ 0 ∧ C.hamiltonian *ᵥ ψ = μ • ψ)
      ↔ ∃ s t, C.IsSyndrome s t ∧ μ = C.energy s t := by
  classical
  constructor
  · rintro ⟨ψ, hψ, h⟩
    by_contra hc
    push Not at hc
    refine hψ ?_
    rw [← C.sum_sector_mulVec ψ]
    refine sum_eq_zero fun s _ => sum_eq_zero fun t _ => ?_
    by_cases hs : C.IsSyndrome s t
    · exact C.sector_mulVec_eq_zero_of_energy h (hc s t hs).symm
    · rw [not_not.1 (mt (C.sector_ne_zero_iff s t).1 hs), zero_mulVec]
  · rintro ⟨s, t, hs, rfl⟩
    obtain ⟨ψ, hψ, h⟩ := hs.exists_hasSyndrome
    exact ⟨ψ, hψ, h.hamiltonian_mulVec⟩

/-! ### Ground states -/

omit [DecidableEq V] [DecidableEq F] in
/-- **No frustration**: a state has the ground energy iff it satisfies every term. -/
theorem hamiltonian_mulVec_eq_groundEnergy_iff (ψ : (E → ZMod 2) → ℂ) :
    C.hamiltonian *ᵥ ψ = (C.groundEnergy : ℂ) • ψ ↔ C.HasSyndrome ψ 0 0 := by
  classical
  refine ⟨fun h => ?_, fun h => C.energy_zero ▸ h.hamiltonian_mulVec⟩
  rw [C.hasSyndrome_iff_sector_mulVec]
  have h0 : ∀ s t, (s, t) ≠ (0, 0) → C.sector s t *ᵥ ψ = 0 := fun s t hne =>
    C.sector_mulVec_eq_zero_of_energy h fun e =>
      hne (Prod.ext_iff.2 ((C.energy_eq_groundEnergy_iff s t).1 (Complex.ofReal_injective e)))
  conv_rhs => rw [← C.sum_sector_mulVec ψ]
  rw [sum_eq_single 0, sum_eq_single 0]
  · exact fun t' _ ht => h0 _ _ fun e => ht (Prod.ext_iff.1 e).2
  · exact fun hc => absurd (mem_univ _) hc
  · exact fun s' _ hs => sum_eq_zero fun t' _ => h0 _ _ fun e => hs (Prod.ext_iff.1 e).1
  · exact fun hc => absurd (mem_univ _) hc

/-- The space of ground states. -/
noncomputable def groundSpace : Submodule ℂ ((E → ZMod 2) → ℂ) :=
  Module.End.eigenspace (C.hamiltonian.mulVecLin) (C.groundEnergy : ℂ)

omit [DecidableEq V] [DecidableEq F] in
theorem mem_groundSpace_iff {ψ : (E → ZMod 2) → ℂ} :
    ψ ∈ C.groundSpace ↔ C.HasSyndrome ψ 0 0 := by
  classical
  rw [groundSpace, Module.End.mem_eigenspace_iff, mulVecLin_apply,
    C.hamiltonian_mulVec_eq_groundEnergy_iff]

omit [DecidableEq V] [DecidableEq F] in
/-- **The degeneracy of the ground state is the number of homology classes.** -/
theorem finrank_groundSpace : Module.finrank ℂ C.groundSpace = Nat.card C.Homology := by
  classical
  classical
  have hP : LinearMap.IsProj C.groundSpace ((C.sector 0 0).mulVecLin) := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · rw [C.mem_groundSpace_iff, mulVecLin_apply]
      exact C.hasSyndrome_sector_mulVec 0 0 x
    · rw [C.mem_groundSpace_iff] at hx
      rw [mulVecLin_apply, C.hasSyndrome_iff_sector_mulVec.1 hx]
  have h := hP.trace
  rw [trace_mulVecLin_eq, C.trace_sector, ite_eq_left C.isSyndrome_zero] at h
  exact_mod_cast h.symm

/-! ### The loop states -/

omit [Fintype F] [DecidableEq V] [DecidableEq F] in
/-- The ground states as functions of the configuration: supported on closed loops of the dual
lattice, and invariant under adding the edges flipped by stars. -/
theorem hasSyndrome_zero_iff_apply [Finite F] (ψ : (E → ZMod 2) → ℂ) :
    C.HasSyndrome ψ 0 0
      ↔ (∀ σ, σ ᵥ* C.d2 ≠ 0 → ψ σ = 0) ∧ ∀ σ g, ψ (σ + g ᵥ* C.d1) = ψ σ := by
  have := Fintype.ofFinite F
  classical
  have hp : ∀ (p : F) (σ : E → ZMod 2),
      (C.plaqOp p *ᵥ ψ) σ = binSign ((σ ᵥ* C.d2) p) * ψ σ := fun p σ => by
    rw [plaqOp, zOp_mulVec, dotProduct_comm]
    rfl
  constructor
  · intro h
    refine ⟨fun σ hσ => ?_, fun σ g => ?_⟩
    · obtain ⟨p, hp0⟩ := Function.ne_iff.1 hσ
      have h1 := congrFun (h.plaq p) σ
      rw [hp, Pi.smul_apply, Pi.zero_apply, AddChar.map_zero_eq_one, one_smul] at h1
      have h2 : binSign ((σ ᵥ* C.d2) p) - 1 ≠ 0 :=
        sub_ne_zero.2 fun e => hp0 ((binSign_eq_one_iff _).1 e)
      exact (mul_eq_zero.1 (by rw [sub_mul, h1, one_mul, sub_self] :
        (binSign ((σ ᵥ* C.d2) p) - 1) * ψ σ = 0)).resolve_left h2
    · have h1 : xOp (g ᵥ* C.d1) *ᵥ ψ = ψ := by
        conv_lhs => rw [← C.hasSyndrome_iff_sector_mulVec.1 h]
        rw [mulVec_mulVec, sector, ← mul_assoc, C.xOp_mul_starProj, zero_dotProduct,
          AddChar.map_zero_eq_one, one_smul, ← sector, C.hasSyndrome_iff_sector_mulVec.1 h]
      exact (xOp_mulVec _ ψ σ).symm.trans (congrFun h1 σ)
  · intro ⟨h1, h2⟩
    refine ⟨fun v => funext fun σ => ?_, fun p => funext fun σ => ?_⟩
    · have hv : C.d1 v = Pi.single v 1 ᵥ* C.d1 := (single_one_vecMul _ _).symm
      rw [starOp, xOp_mulVec, hv, h2, Pi.zero_apply, AddChar.map_zero_eq_one, one_smul]
    · rw [hp, Pi.smul_apply, Pi.zero_apply, AddChar.map_zero_eq_one, one_smul]
      by_cases hσ : σ ᵥ* C.d2 = 0
      · rw [hσ, Pi.zero_apply, AddChar.map_zero_eq_one, one_mul]
      · rw [h1 σ hσ, mul_zero]

open Classical in
/-- The **loop state** of `γ`: the equal superposition of all configurations `γ + δg`, not
normalized. For a closed loop `γ` of the dual lattice these are the loops of its homology class. -/
noncomputable def loopState (γ : E → ZMod 2) : (E → ZMod 2) → ℂ :=
  fun σ => if σ + γ ∈ C.coboundaries then 1 else 0

omit [Fintype F] [DecidableEq E] [DecidableEq V] [DecidableEq F] in
theorem loopState_self (γ : E → ZMod 2) : C.loopState γ γ = 1 := by
  rw [loopState, add_self_binary, ite_eq_left (zero_mem _)]

omit [Fintype F] [DecidableEq E] [DecidableEq V] [DecidableEq F] in
theorem loopState_ne_zero (γ : E → ZMod 2) : C.loopState γ ≠ 0 := fun h => by
  simpa [loopState_self] using congrFun h γ

omit [Fintype F] [DecidableEq V] [DecidableEq F] in
theorem hasSyndrome_loopState [Finite F] {γ : E → ZMod 2} (hγ : γ ᵥ* C.d2 = 0) :
    C.HasSyndrome (C.loopState γ) 0 0 := by
  have := Fintype.ofFinite F
  classical
  rw [C.hasSyndrome_zero_iff_apply]
  refine ⟨fun σ hσ => ?_, fun σ g => ?_⟩
  · refine ite_eq_right fun hm => hσ ?_
    obtain ⟨g, hg⟩ := hm
    have h : (g ᵥ* C.d1) ᵥ* C.d2 = 0 := C.vecMul_d1_vecMul_d2 g
    rw [vecMulLinear_apply] at hg
    rw [hg, add_vecMul, hγ, add_zero] at h
    exact h
  · have h : g ᵥ* C.d1 ∈ C.coboundaries := ⟨g, rfl⟩
    simp only [loopState, add_right_comm σ, C.coboundaries.add_mem_iff_left h]

omit [Fintype F] [DecidableEq E] [DecidableEq V] [DecidableEq F] in
/-- Two loops of the same class give the same state. -/
theorem loopState_eq_iff (γ γ' : E → ZMod 2) :
    C.loopState γ = C.loopState γ' ↔ γ + γ' ∈ C.coboundaries := by
  constructor
  · intro h
    have h1 := congrFun h γ
    rw [loopState_self, loopState] at h1
    by_contra hc
    exact one_ne_zero (h1.trans (ite_eq_right hc))
  · intro h
    classical
    funext σ
    have h1 : σ + γ' = σ + γ + (γ + γ') := by
      rw [add_assoc σ, ← add_assoc γ, add_self_binary, zero_add]
    have h2 : σ + γ ∈ C.coboundaries ↔ σ + γ' ∈ C.coboundaries := by
      rw [h1, C.coboundaries.add_mem_iff_left h]
    exact ite_congr (propext h2) (fun _ => rfl) fun _ => rfl

/-! ### The basis of the ground space -/

omit [Fintype V] [Fintype F] [DecidableEq E] [DecidableEq V] [DecidableEq F] in
theorem mem_dual_cycles_iff {γ : E → ZMod 2} : γ ∈ C.dual.cycles ↔ γ ᵥ* C.d2 = 0 := by
  rw [LinearMap.mem_ker, mulVecLin_apply]
  exact Iff.of_eq (congrArg (· = 0) (mulVec_transpose C.d2 γ))

omit [Fintype F] [DecidableEq E] [DecidableEq V] [DecidableEq F] in
theorem dual_boundaries : C.dual.boundaries = C.coboundaries :=
  congrArg LinearMap.range (LinearMap.ext fun u => mulVec_transpose C.d1 u)

omit [Fintype F] [DecidableEq E] [DecidableEq V] [DecidableEq F] in
private theorem dual_mk_eq_iff (γ γ' : C.dual.cycles) :
    (Submodule.Quotient.mk γ : C.dual.Homology) = Submodule.Quotient.mk γ'
      ↔ (γ : E → ZMod 2) + γ' ∈ C.coboundaries := by
  rw [Submodule.Quotient.eq, Submodule.mem_comap, map_sub, sub_binary, C.dual_boundaries]
  simp only [Submodule.subtype_apply]

omit [DecidableEq V] [DecidableEq F] in
/-- **The four states, in general**: the loop states of the classes of closed dual loops form a
basis of the ground space. -/
theorem basis_groundSpace :
    ∃ b : Module.Basis C.dual.Homology ℂ C.groundSpace,
      ∀ h : C.dual.Homology, (b h : (E → ZMod 2) → ℂ) = C.loopState h.out.1 := by
  classical
  have hmem : ∀ h : C.dual.Homology, C.loopState h.out.1 ∈ C.groundSpace := fun h =>
    C.mem_groundSpace_iff.2 (C.hasSyndrome_loopState (C.mem_dual_cycles_iff.1 h.out.2))
  set v : C.dual.Homology → C.groundSpace := fun h => ⟨_, hmem h⟩ with hv
  have hout : ∀ h : C.dual.Homology, Submodule.Quotient.mk h.out = h := fun h => Quotient.out_eq h
  have hrep : ∀ h h' : C.dual.Homology,
      C.loopState h.out.1 h'.out.1 = if h' = h then 1 else 0 := fun h h' => by
    have hiff : (h'.out.1 + h.out.1 ∈ C.coboundaries) ↔ h' = h := by
      rw [← C.dual_mk_eq_iff, hout, hout]
    simp only [loopState, hiff]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc h'
    have h1 := congrFun (congrArg Subtype.val hc) h'.out.1
    simpa [hv, Finset.sum_apply, hrep, Submodule.coe_sum] using h1
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rintro ⟨ψ, hψ⟩ -
    rw [C.mem_groundSpace_iff, C.hasSyndrome_zero_iff_apply] at hψ
    have hsum : ∑ h : C.dual.Homology, ψ h.out.1 • v h = ⟨ψ, by
        rw [C.mem_groundSpace_iff, C.hasSyndrome_zero_iff_apply]
        exact hψ⟩ := by
      refine Subtype.ext (funext fun σ => ?_)
      simp only [hv, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      by_cases hσ : σ ᵥ* C.d2 = 0
      swap
      · rw [hψ.1 σ hσ]
        refine sum_eq_zero fun h _ => mul_eq_zero_of_right _ ?_
        exact ((C.mem_groundSpace_iff.1 (hmem h)) |> (C.hasSyndrome_zero_iff_apply _).1).1 σ hσ
      set h0 : C.dual.Homology := Submodule.Quotient.mk ⟨σ, C.mem_dual_cycles_iff.2 hσ⟩ with hh0
      have hco : σ + h0.out.1 ∈ C.coboundaries := by
        rw [add_comm]
        exact (C.dual_mk_eq_iff _ ⟨σ, C.mem_dual_cycles_iff.2 hσ⟩).1 (hout h0)
      have hval : ∀ h : C.dual.Homology, C.loopState h.out.1 σ = if h0 = h then 1 else 0 := by
        intro h
        have hiff : (σ + h.out.1 ∈ C.coboundaries) ↔ h0 = h := by
          rw [hh0, ← C.dual_mk_eq_iff ⟨σ, C.mem_dual_cycles_iff.2 hσ⟩, hout]
        simp only [loopState, hiff]
      simp only [hval, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
      obtain ⟨g, hg⟩ := hco
      rw [vecMulLinear_apply] at hg
      have h1 : σ = h0.out.1 + g ᵥ* C.d1 := by
        rw [hg, add_comm σ, ← add_assoc, add_self_binary, zero_add]
      conv_rhs => rw [h1]
      rw [hψ.2]
    rw [← hsum]
    exact Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)
  exact ⟨Module.Basis.mk hli hsp, fun h => by rw [Module.Basis.mk_apply]⟩

end Complex2

end PhysicsMath.CondensedMatter.ToricCode

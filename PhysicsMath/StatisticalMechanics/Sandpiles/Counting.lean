module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import PhysicsMath.StatisticalMechanics.Sandpiles.Stationary

/-!
# The number of recurrent configurations is the determinant

Two numbers of grains on the sites are equivalent if they differ by an integer combination of the
rows of the toppling matrix, that is, by topplings. Each class contains exactly one recurrent
configuration. Hence there are `det Δ` of them, and the entropy of the stationary state is
`log det Δ`.

## Physical assumptions
The rule of toppling of `Toppling.lean`, the random addition of grains of `Stationary.lean` and the
assumption that an avalanche is over before the next grain is added. These are inputs that describe
a model.

## Main definitions
- `rowLattice Δ`: the integer combinations of the rows of `Δ`

## Main results
- `addGrains_of_mem_rowLattice`: adding an element of the lattice to a recurrent configuration and
  relaxing gives the configuration again
- `existsUnique_isRecurrent`: every class contains exactly one recurrent configuration
- `card_recurrentConfigs`: **the number of recurrent configurations is `det Δ`**
- `entropy_uniformRecurrent`: the entropy of the stationary state is `log det Δ`

## References
- D. Dhar, *Self-organized critical state of sandpile automaton models*, Phys. Rev. Lett. **64**,
  1613 (1990)
- D. Dhar, *Theoretical studies of self-organized criticality*, Physica A **369**, 29 (2006)
- A. E. Holroyd, L. Levine, K. Mészáros, Y. Peres, J. Propp, D. B. Wilson, *Chip-Firing and
  Rotor-Routing on Directed Graphs*, Progress in Probability **60**, 331 (2008)
-/

@[expose] public section

open Finset Matrix
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.Sandpiles

variable {V : Type*} [Fintype V] [DecidableEq V] {Δ : Matrix V V ℤ} {hΔ : IsTopplingMatrix Δ}

/-- The integer combinations of the rows of the toppling matrix. -/
def rowLattice (Δ : Matrix V V ℤ) : Submodule ℤ (V → ℤ) := LinearMap.range Δ.vecMulLinear

omit [DecidableEq V] in
theorem mem_rowLattice {z : V → ℤ} : z ∈ rowLattice Δ ↔ ∃ k : V → ℤ, k ᵥ* Δ = z := Iff.rfl

omit [DecidableEq V] in
theorem vecMul_mem_rowLattice (k : V → ℤ) : k ᵥ* Δ ∈ rowLattice Δ := ⟨k, rfl⟩

/-- **The elements of the lattice act trivially** on the recurrent configurations. -/
theorem addGrains_of_mem_rowLattice {η : StableConfig Δ} (hη : IsRecurrent hΔ η) {ξ : V → ℕ}
    (hξ : grains ξ ∈ rowLattice Δ) : addGrains hΔ ξ η = η := by
  obtain ⟨k, hk⟩ := hξ
  replace hk : k ᵥ* Δ = grains ξ := hk
  -- numbers of grains with the same effect
  let E : (V → ℕ) → (V → ℕ) → Prop := fun a b => addGrains hΔ a = addGrains hΔ b
  have hadd : ∀ {a b c d}, E a b → E c d → E (a + c) (b + d) := fun {a b c d} h h' => by
    funext θ
    rw [← addGrains_addGrains, ← addGrains_addGrains, h, h']
  have hsum : ∀ (s : Finset V) (a b : V → V → ℕ) (n : V → ℕ), (∀ x, E (a x) (b x)) →
      E (∑ x ∈ s, n x • a x) (∑ x ∈ s, n x • b x) := fun s a b n h => by
    have hn : ∀ x (m : ℕ), E (m • a x) (m • b x) := fun x m => by
      induction m with
      | zero => simp only [zero_smul]; rfl
      | succ m ih =>
        rw [succ_nsmul, succ_nsmul]
        exact hadd ih (h x)
    induction s using Finset.induction with
    | empty => rfl
    | insert x s hx ih =>
      rw [sum_insert hx, sum_insert hx]
      exact hadd (hn x _) ih
  set D : V → V → ℕ := fun x => Pi.single x (Δ x x).toNat with hD
  set P : V → V → ℕ := fun x => ∑ y ∈ univ.erase x, Pi.single y (-Δ x y).toNat with hP
  have hDP : ∀ x, E (D x) (P x) := fun x => addGrains_diag x
  have hrow : ∀ x, Δ x = grains (D x) - grains (P x) := fun x => by
    funext z
    rcases eq_or_ne z x with rfl | hz
    · have := (hΔ.diag_pos z).le
      simp [grains, hD, hP, Finset.sum_apply, Pi.single_apply, this]
    · have : ((-Δ x z).toNat : ℤ) = -Δ x z :=
        Int.toNat_of_nonneg (neg_nonneg.2 (hΔ.offDiag_nonpos x z hz.symm))
      simp [grains, hD, hP, Finset.sum_apply, Pi.single_apply, hz, this]
  set kp : V → ℕ := fun x => (k x).toNat with hkp
  set km : V → ℕ := fun x => (-k x).toNat with hkm
  set Q : V → ℕ := (∑ x, kp x • P x) + ∑ x, km x • D x with hQ
  have hkey : ξ + Q = (∑ x, kp x • D x) + ∑ x, km x • P x := by
    funext z
    have hcast : ∀ (n : V → ℕ) (a : V → V → ℕ),
        (((∑ x, n x • a x) z : ℕ) : ℤ) = ∑ x, (n x : ℤ) * grains (a x) z := fun n a => by
      simp [Finset.sum_apply, grains]
    have h : (ξ z : ℤ) = ∑ x, ((kp x : ℤ) - km x) * (grains (D x) z - grains (P x) z) := by
      have := congrFun hk z
      rw [show (ξ z : ℤ) = grains ξ z from rfl, ← this]
      refine sum_congr rfl fun x _ => ?_
      have e : (kp x : ℤ) - km x = k x := by simp only [hkp, hkm]; omega
      rw [e]
      exact congrArg (k x * ·) (congrFun (hrow x) z)
    have goal : (ξ z : ℤ) + (((∑ x, kp x • P x) z : ℕ) + ((∑ x, km x • D x) z : ℕ))
        = ((∑ x, kp x • D x) z : ℕ) + ((∑ x, km x • P x) z : ℕ) := by
      simp only [hcast, h, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    exact_mod_cast goal
  have hE : E (ξ + Q) Q := by
    rw [hkey]
    exact hadd (hsum _ D P kp hDP) (hsum _ P D km fun x => (hDP x).symm)
  obtain ⟨θ, -, hθ⟩ := (bijOn_addGrains (hΔ := hΔ) Q).surjOn (mem_recurrentConfigs.2 hη)
  calc addGrains hΔ ξ η = addGrains hΔ (Q + ξ) θ := by rw [← hθ, addGrains_addGrains]
    _ = addGrains hΔ Q θ := by rw [add_comm, hE]
    _ = η := hθ

/-- Two recurrent configurations that differ by an element of the lattice are equal. -/
theorem IsRecurrent.eq_of_sub_mem {η θ : StableConfig Δ} (hη : IsRecurrent hΔ η)
    (hθ : IsRecurrent hΔ θ) (h : (θ : V → ℤ) - η ∈ rowLattice Δ) : θ = η := by
  obtain ⟨ξ, hξ⟩ := hθ η
  have hmem : grains ξ ∈ rowLattice Δ := by
    have e : (θ : V → ℤ) = η + grains ξ - odometer Δ (η + grains ξ) ᵥ* Δ := by
      rw [← hξ]
      rfl
    have e' : grains ξ = ((θ : V → ℤ) - η) + odometer Δ (η + grains ξ) ᵥ* Δ := by
      rw [e]
      abel
    rw [e']
    exact add_mem h (vecMul_mem_rowLattice _)
  rw [← hξ, addGrains_of_mem_rowLattice hη hmem]

/-- Every class of `ℤ ^ V` modulo the lattice contains a recurrent configuration. -/
theorem exists_isRecurrent_sub_mem (hΔ : IsTopplingMatrix Δ) (z : V → ℤ) :
    ∃ η : StableConfig Δ, IsRecurrent hΔ η ∧ (η : V → ℤ) - z ∈ rowLattice Δ := by
  -- far enough up, the class of `z` is above the full configuration
  set N : ℤ := (∑ x, |z x|) + ∑ x, Δ x x with hN
  set w : V → ℤ := z + Δ.det • fun _ => N with hw
  have hdet : (Δ.det • fun _ : V => N) ∈ rowLattice Δ := by
    refine ⟨(fun _ => N) ᵥ* Δ.adjugate, ?_⟩
    change ((fun _ => N) ᵥ* Δ.adjugate) ᵥ* Δ = _
    rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]
  have hle : ∀ x, Δ x x - 1 ≤ w x := fun x => by
    have h1 : |z x| ≤ ∑ y, |z y| :=
      single_le_sum (f := fun y => |z y|) (fun _ _ => abs_nonneg _) (mem_univ x)
    have h2 : Δ x x ≤ ∑ y, Δ y y :=
      single_le_sum (f := fun y => Δ y y) (fun y _ => (hΔ.diag_pos y).le) (mem_univ x)
    have h3 : 0 ≤ N := add_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
      (sum_nonneg fun y _ => (hΔ.diag_pos y).le)
    have h4 : N ≤ Δ.det * N := le_mul_of_one_le_left h3 hΔ.det_pos
    have h5 := neg_abs_le (z x)
    simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    omega
  set ξ : V → ℕ := fun x => (w x - (Δ x x - 1)).toNat with hξ
  have hsum : (maxConfig hΔ : V → ℤ) + grains ξ = w := by
    funext x
    have := hle x
    simp only [Pi.add_apply, coe_maxConfig, grains, hξ]
    omega
  refine ⟨addGrains hΔ ξ (maxConfig hΔ), isRecurrent_maxConfig.addGrains ξ, ?_⟩
  have e : (addGrains hΔ ξ (maxConfig hΔ) : V → ℤ) - z
      = (Δ.det • fun _ => N) - odometer Δ w ᵥ* Δ := by
    rw [coe_addGrains, hsum, stabilize, topple, hw]
    abel
  rw [e]
  exact sub_mem hdet (vecMul_mem_rowLattice _)

/-- **Every class contains exactly one recurrent configuration.** -/
theorem existsUnique_isRecurrent (hΔ : IsTopplingMatrix Δ) (z : V → ℤ) :
    ∃! η : StableConfig Δ, IsRecurrent hΔ η ∧ (η : V → ℤ) - z ∈ rowLattice Δ := by
  obtain ⟨η, hη, h⟩ := exists_isRecurrent_sub_mem hΔ z
  refine ⟨η, ⟨hη, h⟩, fun θ ⟨hθ, h'⟩ => hη.eq_of_sub_mem hθ ?_⟩
  have := sub_mem h' h
  rwa [sub_sub_sub_cancel_right] at this

/-- **The number of recurrent configurations is the determinant of the toppling matrix.** -/
theorem card_recurrentConfigs (hΔ : IsTopplingMatrix Δ) :
    ((recurrentConfigs hΔ).card : ℤ) = Δ.det := by
  have hquot : Nat.card ((V → ℤ) ⧸ rowLattice Δ) = Δ.det.natAbs := by
    have hinj : Function.Injective Δ.vecMulLinear := fun a b h => sub_eq_zero.1 <|
      eq_zero_of_vecMul_eq_zero hΔ.det_pos.ne' (by
        rw [sub_vecMul, sub_eq_zero]
        exact h)
    set f : (V → ℤ) ≃+ rowLattice Δ := (LinearEquiv.ofInjective _ hinj).toAddEquiv with hf
    have h := Submodule.natAbs_det_equiv (rowLattice Δ) f
    have e : (rowLattice Δ).subtype ∘ₗ AddMonoidHom.toIntLinearMap
        (f : (V → ℤ) →+ rowLattice Δ)
        = Δᵀ.mulVecLin := by
      refine LinearMap.ext fun v => ?_
      rw [mulVecLin_apply, mulVec_transpose]
      rfl
    rw [e, det_mulVecLin, det_transpose] at h
    exact h.symm
  have hbij : Function.Bijective fun η : recurrentConfigs hΔ =>
      (Submodule.Quotient.mk (η.1 : V → ℤ) : (V → ℤ) ⧸ rowLattice Δ) := by
    refine ⟨fun η θ h => Subtype.ext ?_, fun q => ?_⟩
    · exact (mem_recurrentConfigs.1 θ.2).eq_of_sub_mem (mem_recurrentConfigs.1 η.2)
        ((Submodule.Quotient.eq _).1 h)
    · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨η, hη, h⟩ := exists_isRecurrent_sub_mem hΔ z
      exact ⟨⟨η, mem_recurrentConfigs.2 hη⟩, (Submodule.Quotient.eq _).2 h⟩
  rw [← Nat.card_eq_finsetCard, Nat.card_eq_of_bijective _ hbij, hquot,
    Int.natAbs_of_nonneg hΔ.det_pos.le]

/-- **The entropy of the stationary state is `log det Δ`.** -/
theorem entropy_uniformRecurrent :
    entropy (uniformRecurrent hΔ) = Real.log Δ.det := by
  have hc : ((recurrentConfigs hΔ).card : ℝ) = (Δ.det : ℝ) := by
    exact_mod_cast card_recurrentConfigs hΔ
  have h0 : ((recurrentConfigs hΔ).card : ℝ) ≠ 0 := by
    exact_mod_cast recurrentConfigs_nonempty.card_pos.ne'
  rw [entropy, ← sum_subset (subset_univ (recurrentConfigs hΔ))
    fun η _ h => by rw [uniformRecurrent_of_notMem h, Real.negMulLog_zero],
    sum_congr rfl fun η h => by rw [uniformRecurrent_of_mem h], sum_const, nsmul_eq_mul,
    Real.negMulLog, Real.log_inv, ← hc]
  rw [neg_mul_neg, mul_inv_cancel_left₀ h0]

end PhysicsMath.StatisticalMechanics.Sandpiles

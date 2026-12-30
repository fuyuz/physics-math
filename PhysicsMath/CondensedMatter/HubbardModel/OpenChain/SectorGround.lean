module

public import PhysicsMath.CondensedMatter.HubbardModel.OpenChain.Multiplets
public import PhysicsMath.Mathematics.GaugedSectorGround

/-!
# The ground state of a sector and its spin

If the off-diagonal elements of a Hamiltonian in a sector `(N_↑, N_↓)` are nonpositive after a
change of signs and connect all basis states, the ground state of the sector is unique and has
amplitudes of these signs. A state of a known total spin whose amplitudes have the same signs
overlaps with it, which fixes the total spin of the ground state.

## Physical assumptions
Those of `HubbardModel/Basic.lean`.

## Main results
- `exists_spin_ground`: the ground state of a sector, and its spin from a test state
- `electronSpinSq_mulVec_nested`: basis states whose down electrons all sit at sites with an up
  electron, or the converse, have the total spin `|N_↑ - N_↓| / 2`
- `commute_diagonal_siteOccupation_electronSpin`: a function of the occupations of the sites does
  not act on the spin

## References
- E. H. Lieb, D. C. Mattis, *Theory of Ferromagnetism and the Ordering of Electronic Energy
  Levels*, Phys. Rev. 125, 164 (1962)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.Mathematics

variable {N a b : ℕ} {P : (Fin N → ℕ) → Prop} {H : HubbardOp N}

/-! ### Functions of the occupations -/

/-- A spin matrix at the sites does not change the site occupations, so it commutes with every
function of them. -/
theorem commute_diagonal_siteOccupation_spinBilinear (f : (Fin N → ℕ) → ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (diagonal fun S : ModeSet N => f (siteOccupation S)) (spinBilinear B) := by
  ext S T
  rw [diagonal_mul, mul_diagonal]
  rcases eq_or_ne (spinBilinear B S T) 0 with h | h
  · rw [h, mul_zero, zero_mul]
  have hocc : siteOccupation S = siteOccupation T := by
    funext x
    have h1 := congrFun (congrFun (commute_siteDensity_spinBilinear x B).eq S) T
    rw [siteDensity_eq_diagonal, diagonal_mul, mul_diagonal, mul_comm (spinBilinear B S T)] at h1
    exact_mod_cast mul_right_cancel₀ h h1
  rw [hocc, mul_comm]

/-- **Any interaction that depends only on the numbers of electrons at the sites conserves the
total spin.** -/
theorem commute_diagonal_siteOccupation_electronSpin (f : (Fin N → ℕ) → ℂ) (i : Fin 3) :
    Commute (diagonal fun S : ModeSet N => f (siteOccupation S)) (electronSpin i) :=
  commute_diagonal_siteOccupation_spinBilinear f _

theorem preservesSupport_electronSpinSq_sector (P : (Fin N → ℕ) → Prop) (a b : ℕ) :
    PreservesSupport (SpinSector P a b) (electronSpinSq N) := by
  classical
  intro S T hT hS
  by_contra h
  have hocc : siteOccupation S = siteOccupation T := by
    funext x
    have hc : Commute (electronSpinSq N) (siteDensity x) := by
      refine (Commute.sum_left _ _ _ fun i _ => ?_)
      have h := (commute_siteDensity_spinBilinear x ((2⁻¹ : ℂ) • pauliSigma i)).symm
      exact h.mul_left h
    have h1 := congrFun (congrFun hc.eq S) T
    rw [siteDensity_eq_diagonal, diagonal_mul, mul_diagonal, mul_comm (electronSpinSq N S T)] at h1
    exact_mod_cast (mul_right_cancel₀ h h1).symm
  refine h (preservesSupport_electronSpinSq (fun i k => i = a ∧ k = b) S T ⟨hT.1, hT.2.1⟩
    fun h' => hS ⟨h'.1, h'.2, hocc ▸ hT.2.2⟩)

/-! ### Basis states of a known spin -/

theorem isSupported_occupationKet {S : ModeSet N} (h : SpinSector P a b S) :
    IsSupported (SpinSector P a b) (occupationKet S) := fun T hT => by
  refine Pi.single_eq_of_ne (fun e => hT ?_) _
  rwa [e]

/-- **The total spin of a state in which the electrons of one spin are all paired** is
`|N_↑ - N_↓| / 2`. -/
theorem electronSpinSq_mulVec_nested {S : ModeSet N}
    (h : spinSet S 1 ⊆ spinSet S 0 ∨ spinSet S 0 ⊆ spinSet S 1) {j : ℝ}
    (hj : j = |((spinSet S 0).card : ℝ) - (spinSet S 1).card| / 2) :
    electronSpinSq N *ᵥ occupationKet S = ((j : ℂ) * (j + 1)) • occupationKet S := by
  have hz : electronSpin 2 *ᵥ occupationKet S
      = (2⁻¹ * (((spinSet S 0).card : ℂ) - (spinSet S 1).card)) • occupationKet S := by
    refine electronSpin_two_mulVec_of_sector fun T hT => Pi.single_eq_of_ne (fun e => hT ?_) _
    rw [e]
    exact ⟨rfl, rfl⟩
  have hop : ∀ σ τ : Fin 2, spinSet S τ ⊆ spinSet S σ → σ ≠ τ →
      (spinBilinear (Matrix.single σ τ 1) : HubbardOp N) *ᵥ occupationKet S = 0 := by
    intro σ τ hsub hne
    rw [spinBilinear_single, sum_mulVec]
    refine sum_eq_zero fun x _ => ?_
    rw [← mulVec_mulVec, electron_mulVec_ket]
    split_ifs with hx
    swap
    · rw [mulVec_zero]
    have hmem : mode (x, σ) ∈ S.erase (mode (x, τ)) := by
      refine mem_erase.2 ⟨fun e => hne (Prod.mk.inj (finProdFinEquiv.injective e)).2, ?_⟩
      exact mem_spinSet.1 (hsub (mem_spinSet.2 hx))
    rw [mulVec_smul, conjTranspose_electron_mulVec_ket, ite_eq_left hmem, smul_zero]
  rcases h with h | h
  · have hcard : ((spinSet S 1).card : ℝ) ≤ (spinSet S 0).card := by
      exact_mod_cast card_le_card h
    rw [abs_of_nonneg (sub_nonneg.2 hcard)] at hj
    rw [electronSpinSq_mulVec_of_raise (hop 0 1 h (by decide)) hz, hj]
    push_cast
    ring_nf
  · have hcard : ((spinSet S 0).card : ℝ) ≤ (spinSet S 1).card := by
      exact_mod_cast card_le_card h
    rw [abs_of_nonpos (sub_nonpos.2 hcard)] at hj
    have e : electronSpinSq N
        = spinRaise * spinLower + electronSpin 2 * electronSpin 2 - electronSpin 2 := by
      rw [spinRaise_mul_spinLower]
      abel
    have hl : (spinLower : HubbardOp N) *ᵥ occupationKet S = 0 := hop 1 0 h (by decide)
    rw [e, sub_mulVec, add_mulVec, ← mulVec_mulVec, hl, mulVec_zero, zero_add, ← mulVec_mulVec,
      hz, mulVec_smul, hz, smul_smul, ← sub_smul, hj]
    congr 1
    push_cast
    ring

/-! ### The ground state -/

/-- **The ground state of a sector**: unique, with the signs `s`, and of the spin of any
eigenstate of `S²` that overlaps with every vector of these signs. -/
theorem exists_spin_ground (hH : H.IsHermitian) (hc : ∀ i, Commute H (electronSpin i))
    (hp : PreservesSupport (SpinSector P a b) H) (hne : ∃ S, SpinSector P a b S)
    (s : ModeSet N → ℝ) (hs : ∀ S, s S * s S = 1)
    (hoff : ∀ S T, SpinSector P a b S → SpinSector P a b T → S ≠ T →
      (s S : ℂ) * H S T * s T ≤ 0)
    (hconn : ∀ S T, SpinSector P a b S → SpinSector P a b T → Relation.ReflTransGen
      (fun A B => SpinSector P a b A ∧ SpinSector P a b B ∧ A ≠ B ∧ H A B ≠ 0) S T)
    {j : ℝ} {φ : ModeSet N → ℂ} (hφ : electronSpinSq N *ᵥ φ = ((j : ℂ) * (j + 1)) • φ)
    (hover : ∀ ψ : ModeSet N → ℂ, (∀ S, SpinSector P a b S → 0 < (s S : ℂ) * ψ S) →
      star φ ⬝ᵥ ψ ≠ 0) :
    ∃ (E : ℝ) (ψ : ModeSet N → ℂ), IsLeastEnergy H (SpinSector P a b) E
      ∧ IsSpinState H P a b E j ψ ∧ (∀ S, SpinSector P a b S → 0 < (s S : ℂ) * ψ S)
      ∧ ∀ χ, IsSupported (SpinSector P a b) χ → H *ᵥ χ = (E : ℂ) • χ → ∃ c : ℂ, χ = c • ψ := by
  obtain ⟨E, ψ, hE, hψs, hψ, hpos, huniq⟩ := exists_gauged_ground hH hp hne s hs hoff hconn
  have hspin : electronSpinSq N *ᵥ ψ = (((j * (j + 1) : ℝ)) : ℂ) • ψ := by
    refine mulVec_eq_smul_of_unique_of_overlap isHermitian_electronSpinSq
      (preservesSupport_electronSpinSq_sector P a b) (commute_electronSpinSq_of_spin hc) hψs hψ
      huniq ?_ (hover ψ hpos)
    rw [hφ]
    push_cast
    rfl
  refine ⟨E, ψ, hE, ⟨fun h0 => ?_, hψs, hψ, by rw [hspin]; push_cast; rfl⟩, hpos, huniq⟩
  obtain ⟨S, hS⟩ := hne
  have := hpos S hS
  rw [h0, Pi.zero_apply, mul_zero] at this
  exact lt_irrefl _ this

end PhysicsMath.CondensedMatter.HubbardModel

module

public import PhysicsMath.CondensedMatter.HubbardModel.MottInsulator
public import PhysicsMath.CondensedMatter.QuantumSpins.LiebMattis

/-!
# Mott's gap and the spins of the Mott insulator

With `U` large compared with the hopping, adding or removing an electron at half filling costs
about `U`: the model is an insulator although the band of the free electrons is half filled. On a
connected bipartite lattice with equal sublattices the ground state of the spin Hamiltonian of
superexchange is a unique singlet.

`τ` is a bound of the hopping term, for example `2 ∑_{x,y} |t_xy|` (`abs_quadForm_kinetic_le`).

## Physical assumptions
Those of `HubbardModel/Basic.lean`.

## Main results
- `mott_charged_energies`: `U - τ ≤ E₀(N+1) ≤ U + τ` and `-τ ≤ E₀(N-1) ≤ τ`
- `mott_gap`: `E₀(N+1) + E₀(N-1) - 2 E₀(N) ≥ U - 2τ`
- `superexchange_ground_state`: the ground state of `-P T² P / U` is a unique singlet

## References
- P. W. Anderson, *New approach to the theory of superexchange interactions*, Phys. Rev. **115**, 2
  (1959)
- E. H. Lieb, *Two theorems on the Hubbard model*, Phys. Rev. Lett. **62**, 1201 (1989)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.QuantumSpins PhysicsMath.QuantumMechanics.ManyBody

variable {N : ℕ}

/-! ### Mott's gap -/

private theorem quadForm_interaction_nonneg (ψ : ModeSet N → ℂ) :
    0 ≤ quadForm (interaction N) ψ := by
  rw [quadForm_interaction]
  exact sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)

/-- With one electron more than there are sites, some site is doubly occupied. -/
private theorem sqNorm_le_quadForm_interaction {ψ : ModeSet N → ℂ}
    (hψ : IsSupported (fun S => S.card = N + 1) ψ) : sqNorm ψ ≤ quadForm (interaction N) ψ := by
  rw [quadForm_interaction, sqNorm_eq_sum]
  refine sum_le_sum fun S _ => ?_
  by_cases hS : ψ S = 0
  · rw [hS, map_zero, mul_zero]
  refine le_mul_of_one_le_left (Complex.normSq_nonneg _) ?_
  have hcard : S.card = N + 1 := by_contra fun h => hS (hψ S h)
  have : doubleCount S ≠ 0 := fun h => by
    have hdis : Disjoint (spinSet S 0) (spinSet S 1) :=
      disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 h)
    have h1 := card_le_univ (spinSet S 0 ∪ spinSet S 1)
    rw [card_union_of_disjoint hdis, ← card_eq_card_spinSet, hcard, Fintype.card_fin] at h1
    omega
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

/-- The energy of a basis state: the hopping adds at most `τ`. -/
private theorem energy_le_of_basis {t : Matrix (Fin N) (Fin N) ℝ} {U τ E : ℝ}
    (hτ : ∀ ψ : ModeSet N → ℂ, |quadForm (kinetic t) ψ| ≤ τ * sqNorm ψ) {n : ℕ}
    (hE : IsLeastEnergy (hubbard t U) (fun S => S.card = n) E) {S : ModeSet N}
    (hS : S.card = n) : E ≤ U * doubleCount S + τ := by
  have hsup : IsSupported (fun S : ModeSet N => S.card = n) (occupationKet S) := fun T hT => by
    rw [occupationKet, Pi.single_eq_of_ne]
    exact fun h => hT (h ▸ hS)
  have hn : sqNorm (occupationKet S) = 1 := by
    rw [sqNorm, star_occupationKet_dotProduct, occupationKet, Pi.single_eq_same, Complex.one_re]
  have hD : quadForm (interaction N) (occupationKet S) = doubleCount S := by
    rw [quadForm, interaction_mulVec_ket, dotProduct_smul, star_occupationKet_dotProduct,
      occupationKet, Pi.single_eq_same, smul_eq_mul, mul_one, Complex.natCast_re]
  have h := hE.le_quadForm _ hsup
  rw [quadForm_hubbard, hD, hn, mul_one] at h
  have h1 := (abs_le.1 (hτ (occupationKet S))).2
  rw [hn, mul_one] at h1
  linarith

/-- **The energies with one electron more and one less** than there are sites:
`U - τ ≤ E₀(N+1) ≤ U + τ` and `-τ ≤ E₀(N-1) ≤ τ`. -/
theorem mott_charged_energies {t : Matrix (Fin N) (Fin N) ℝ} {U τ Ep Em : ℝ} (hU : 0 ≤ U)
    (hτ : ∀ ψ : ModeSet N → ℂ, |quadForm (kinetic t) ψ| ≤ τ * sqNorm ψ) (x : Fin N)
    (hp : IsLeastEnergy (hubbard t U) (fun S => S.card = N + 1) Ep)
    (hm : IsLeastEnergy (hubbard t U) (fun S => S.card = N - 1) Em) :
    (U - τ ≤ Ep ∧ Ep ≤ U + τ) ∧ (-τ ≤ Em ∧ Em ≤ τ) := by
  set σ : Config fun _ : Fin N => Fin (1 + 1) := fun _ => 0 with hσ
  have h1 : mode (x, 1) ∉ singleState σ := by
    rw [mode_mem_singleState]
    exact one_ne_zero
  have h0 : mode (x, 0) ∈ singleState σ := (mode_mem_singleState (x, 0) σ).2 rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨g, hg, hgs, hHg⟩ := hp.exists_eigenvector
    refine le_of_mul_le_mul_right ?_ (sqNorm_pos hg)
    rw [← quadForm_of_mulVec_eq hHg, quadForm_hubbard, sub_mul]
    linarith [(abs_le.1 (hτ g)).1,
      mul_le_mul_of_nonneg_left (sqNorm_le_quadForm_interaction hgs) hU]
  · have hc : (insert (mode (x, 1)) (singleState σ)).card = N + 1 := by
      rw [card_insert_of_notMem h1, card_singleState]
    have hd : doubleCount (insert (mode (x, 1)) (singleState σ)) = 1 := by
      have h : spinSet (insert (mode (x, 1)) (singleState σ)) 0
          ∩ spinSet (insert (mode (x, 1)) (singleState σ)) 1 = {x} := by
        ext u
        simp only [mem_inter, mem_spinSet, mem_insert, mem_singleton, mode_mem_singleState,
          finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, hσ, zero_ne_one, one_ne_zero,
          and_false, or_false, and_true, or_true, true_and]
      rw [doubleCount, h, card_singleton]
    have h := energy_le_of_basis hτ hp hc
    rwa [hd, Nat.cast_one, mul_one] at h
  · obtain ⟨g, hg, hgs, hHg⟩ := hm.exists_eigenvector
    refine le_of_mul_le_mul_right ?_ (sqNorm_pos hg)
    rw [← quadForm_of_mulVec_eq hHg, quadForm_hubbard, neg_mul]
    linarith [(abs_le.1 (hτ g)).1, mul_nonneg hU (quadForm_interaction_nonneg g)]
  · have hc : ((singleState σ).erase (mode (x, 0))).card = N - 1 := by
      rw [card_erase_of_mem h0, card_singleState]
    have hd : doubleCount ((singleState σ).erase (mode (x, 0))) = 0 := by
      rw [doubleCount, card_eq_zero, eq_empty_iff_forall_notMem]
      intro u hu
      rw [mem_inter, mem_spinSet, mem_spinSet, mem_erase, mem_erase, mode_mem_singleState,
        mode_mem_singleState] at hu
      exact one_ne_zero hu.2.2
    have h := energy_le_of_basis hτ hm hc
    rwa [hd, Nat.cast_zero, mul_zero, zero_add] at h

/-- **Mott's gap**: adding and removing an electron at half filling costs about `U`,
`E₀(N+1) + E₀(N-1) - 2 E₀(N) ≥ U - 2τ`. It comes from the interaction and not from the bands. -/
theorem mott_gap {t : Matrix (Fin N) (Fin N) ℝ} (h0 : ∀ x, t x x = 0) {U τ E Ep Em : ℝ}
    (hU : 0 ≤ U) (hτ : ∀ ψ : ModeSet N → ℂ, |quadForm (kinetic t) ψ| ≤ τ * sqNorm ψ)
    (hE : IsLeastEnergy (hubbard t U) (fun S => S.card = N) E)
    (hp : IsLeastEnergy (hubbard t U) (fun S => S.card = N + 1) Ep)
    (hm : IsLeastEnergy (hubbard t U) (fun S => S.card = N - 1) Em) :
    U - 2 * τ ≤ Ep + Em - 2 * E := by
  have h12 : U - τ ≤ Ep ∧ -τ ≤ Em := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      obtain ⟨g, hg, hgs, -⟩ := hp.exists_eigenvector
      refine absurd (funext fun S => hgs S fun hS => ?_) hg
      have := card_le_univ S
      rw [hS, Fintype.card_fin] at this
      omega
    · have h' := mott_charged_energies hU hτ ⟨0, h⟩ hp hm
      exact ⟨h'.1.1, h'.2.1⟩
  obtain ⟨h1, h2⟩ := h12
  have h3 : E ≤ 0 := by
    set v : (Config fun _ : Fin N => Fin (1 + 1)) → ℂ := ket fun _ => 0 with hv
    set p := spinEmbedding N *ᵥ v with hp'
    have hpn : 0 < sqNorm p := by
      rw [hp', sqNorm_spinEmbedding_mulVec]
      exact sqNorm_pos fun h => one_ne_zero <| by
        have := congrFun h fun _ => 0
        rwa [hv, ket, Pi.single_eq_same] at this
    have h := hE.le_quadForm p (isSupported_spinEmbedding_mulVec v)
    have hK : quadForm (kinetic t) p = 0 := by
      rw [quadForm, hp', quadForm_kinetic_spinEmbedding h0, Complex.zero_re]
    have hD : quadForm (interaction N) p = 0 := by
      rw [quadForm, hp', (interaction_mulVec_trial h0 v).1, dotProduct_zero, Complex.zero_re]
    rw [quadForm_hubbard, hK, hD, mul_zero, add_zero] at h
    exact nonpos_of_mul_nonpos_left h hpn
  linarith

/-! ### The ground state of superexchange -/

/-- **The ground state of superexchange is a unique singlet** on a connected bipartite lattice
with sublattices of equal size (by the theorem of Lieb and Mattis). -/
theorem superexchange_ground_state {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm)
    (h0 : ∀ x, t x x = 0) {U : ℝ} (hU : 0 < U) {A : Finset (Fin N)}
    (hbip : ∀ x y, t x y ≠ 0 → (x ∈ A ↔ y ∉ A))
    (hG : (couplingGraph fun x y => t x y).Preconnected) (hA : Aᶜ.card = A.card) :
    ∃ E ψ, IsUniqueGroundState (superexchange t U) E ψ
      ∧ totalSpinSq 1 univ *ᵥ ψ = 0 := by
  set J : Fin N → Fin N → ℝ := fun x y => 2 * t x y ^ 2 / U with hJ
  have hJ0 : ∀ x y, J x y ≠ 0 ↔ t x y ≠ 0 := by
    intro x y
    simp [hJ, hU.ne']
  have hGJ : couplingGraph J = couplingGraph fun x y => t x y := by
    ext x y
    simp only [couplingGraph, SimpleGraph.fromRel_adj, hJ0]
  obtain ⟨E, ψ, h, hS, -⟩ := liebMattis (n := 1) (J := J) (A := A)
    (fun x y _ => div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hU.le)
    (fun x y _ h => hbip x y ((hJ0 x y).1 h)) (hGJ ▸ hG) hA
  set c : ℝ := ∑ x, ∑ y, t x y ^ 2 / (2 * U) with hc
  have hh : superexchange t U = heisenberg 1 J - (c : ℂ) • 1 :=
    superexchange_eq_heisenberg ht h0 U
  have hmul : ∀ v, superexchange t U *ᵥ v = heisenberg 1 J *ᵥ v - (c : ℂ) • v := fun v => by
    rw [hh, sub_mulVec, smul_mulVec, one_mulVec]
  refine ⟨E - c, ψ, ⟨h.normalized, ?_, ?_, fun v hv => h.unique v ?_⟩, hS⟩
  · rw [hmul, h.eigen, ← sub_smul, Complex.ofReal_sub]
  · have e : superexchange t U - ((E - c : ℝ) : ℂ) • 1 = heisenberg 1 J - (E : ℂ) • 1 := by
      rw [hh, Complex.ofReal_sub, sub_smul]
      abel
    rw [e]
    exact h.lowest
  · rw [hmul, Complex.ofReal_sub, sub_smul] at hv
    exact sub_left_injective hv

end PhysicsMath.CondensedMatter.HubbardModel

module

public import PhysicsMath.CondensedMatter.KondoEffect.ComparisonState

/-!
# Mattis: the ground state of a spin that is coupled to a band of electrons

The impurity is the site `0`, which holds exactly one electron and takes no part in the hopping.
The sites `1, …, N + 1` are an open chain of `N_e` electrons, and the impurity spin is coupled to
the spin of the electrons at the first site,

`H = H_chain + J S_0 · S_1`,

where `H_chain` is as in `HubbardModel/OpenChain/LiebMattis.lean`: hopping between neighbours and
any potential that depends on the occupations only. A band that couples to the impurity through one
orbital can be brought into this form by an orthogonal transformation of the orbitals: see
`Mathematics/Lanczos.lean`, which needs that orbital to be cyclic for the one-particle Hamiltonian
of the band (the orbitals that it does not reach decouple).

In every sector `(N_↑, N_↓)` the ground state is unique (Mattis). Its total spin, the impurity
included, is `|N_↑ - N_↓| / 2`, except that for a ferromagnetic coupling `J < 0` it is `1` for
`N_↑ = N_↓`. Hence:

* for `J > 0`, **however small**, and odd `N_e` the ground state is unique and **a singlet**: the
  electrons compensate the spin of the impurity;
* for `J < 0` and odd `N_e` it is a triplet;
* for even `N_e` it is a doublet.

At `J = 0` singlet and triplet have the same energy (`FreeSpin.lean`): the degeneracy of the free
spin is removed by any antiferromagnetic coupling.

The chain is finite. That in an infinite system the spin is compensated within a distance `ħv/T_K`
and at temperatures below `T_K` is not covered.

## Physical assumptions
Those of `HubbardModel/Basic.lean`. The Hamiltonian is an input that describes the system (one
orbital for the impurity, which is always singly occupied, and its exchange with one orbital of
the band).

## Main definitions
- `kondoSpin J a b`: the total spin of the ground state of a sector
- `groundSpin J n`: that of the ground states with `n` electrons, the impurity included

## Main results
- `kondo_sector_ground`: uniqueness, signs and spin of the ground state of a sector
- `kondo_multiplet`, `kondo_singlet`, `kondo_triplet`, `kondo_doublet`

## Not covered
Coupling to more than one orbital of the chain, a spin larger than `1/2`, several impurities,
and the thermodynamic limit.

## References
- D. C. Mattis, *Symmetry of Ground State in a Dilute Magnetic Metal Alloy*, Phys. Rev. Lett. 19,
  1478 (1967)
- E. H. Lieb, D. C. Mattis, *Theory of Ferromagnetism and the Ordering of Electronic Energy
  Levels*, Phys. Rev. 125, 164 (1962)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.KondoEffect

open PhysicsMath.CondensedMatter.HubbardModel PhysicsMath.Mathematics

variable {N a b n m : ℕ} {t : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ} {v : ModeSet (N + 2) → ℝ}
  {J : ℝ} {η : Fin (N + 2) → ℝ}

/-! ### The ground state of a sector -/

/-- The total spin of the ground state of the sector `(a, b)`. -/
noncomputable def kondoSpin (J : ℝ) (a b : ℕ) : ℝ :=
  if a = b then (if J < 0 then 1 else 0) else |(a : ℝ) - b| / 2

/-- The state `e₁ ∓ e₂` overlaps with every state of the signs `kondoSign`. -/
theorem overlap_unpaired (hη : ∀ x, η x * η x = 1) (hm : 1 ≤ m) (hm' : m ≤ N + 1)
    {ψ : ModeSet (N + 2) → ℂ}
    (hψ : ∀ S, SpinSector HasImpurity m m S → 0 < (kondoSign η J S : ℂ) * ψ S) :
    star (occupationKet (unpairedSet N m)
        - (if J < 0 then -1 else 1 : ℂ) • occupationKet (unpairedSetSwap N m)) ⬝ᵥ ψ ≠ 0 := by
  set c : ℂ := if J < 0 then -1 else 1 with hc
  have hsec := spinSector_unpaired (N := N) hm hm'
  have hstar : star c = c := by
    rw [hc]
    split_ifs <;> simp
  rw [star_sub, star_smul, sub_dotProduct, smul_dotProduct, hstar, smul_eq_mul,
    star_occupationKet_dotProduct, star_occupationKet_dotProduct]
  set s1 := kondoSign η J (unpairedSet N m) with hs1
  set s2 := kondoSign η J (unpairedSetSwap N m) with hs2
  have h1 := hψ _ hsec.1
  have h2 := hψ _ hsec.2
  rw [← hs1] at h1
  rw [← hs2] at h2
  have hrel : s1 * s2 = -(if J < 0 then -1 else 1) := by
    rw [hs1, hs2, ← flipSet_unpaired]
    exact kondoSign_flip hη (Or.inl ⟨canFlip_unpaired, rfl⟩)
  have hrel' : (s1 : ℂ) * s2 = -c := by
    rw [← Complex.ofReal_mul, hrel, hc]
    split_ifs <;> simp
  have hs11 : (s1 : ℂ) * s1 = 1 := by
    exact_mod_cast kondoSign_mul_self hη J (unpairedSet N m)
  intro h0
  have key : (s1 : ℂ) * ψ (unpairedSet N m) + s2 * ψ (unpairedSetSwap N m) = 0 := by
    linear_combination (s1 : ℂ) * h0 + (s1 : ℂ) * ψ (unpairedSetSwap N m) * hrel'
      - (s2 : ℂ) * ψ (unpairedSetSwap N m) * hs11
  exact (add_pos h1 h2).ne' key

/-- For `a ≠ b` there is a basis state of the sector with the spin `|a - b| / 2`: all electrons
of one spin are paired, and one of the unpaired electrons is the impurity. -/
theorem exists_nested_state (hab : a ≠ b) (ha : a ≤ N + 2) (hb : b ≤ N + 2) :
    ∃ S : ModeSet (N + 2), SpinSector HasImpurity a b S ∧
      (spinSet S 1 ⊆ spinSet S 0 ∨ spinSet S 0 ⊆ spinSet S 1) := by
  -- the sites below `k`, and those from `1` to `k`
  set low : ℕ → Finset (Fin (N + 2)) := fun k => univ.filter fun x => 0 ≤ x.val ∧ x.val < k
    with hlow
  set up : ℕ → Finset (Fin (N + 2)) := fun k => univ.filter fun x => 1 ≤ x.val ∧ x.val < k + 1
    with hup
  have hcl : ∀ k ≤ N + 2, (low k).card = k := fun k hk => by
    rw [hlow]
    exact (card_filter_val_bounds hk).trans (Nat.sub_zero k)
  have hcu : ∀ k ≤ N + 1, (up k).card = k := fun k hk => by
    rw [hup]
    exact (card_filter_val_bounds (by omega)).trans (Nat.add_sub_cancel k 1)
  have h0low : ∀ k, 0 < k → (0 : Fin (N + 2)) ∈ low k := fun k hk => by simpa [hlow] using hk
  have h0up : ∀ k, (0 : Fin (N + 2)) ∉ up k := fun k => by simp [hup]
  have hsub : ∀ k l, k < l → up k ⊆ low l := by
    intro k l hkl x hx
    simp only [hup, hlow, mem_filter, mem_univ, true_and] at hx ⊢
    omega
  rcases lt_or_gt_of_ne hab with h | h
  · refine ⟨pairSet (up a) (low b), ⟨?_, ?_, ?_⟩, Or.inr ?_⟩
    · rw [spinSet_pairSet_zero, hcu a (by omega)]
    · rw [spinSet_pairSet_one, hcl b hb]
    · simp [HasImpurity, siteOccupation, mode_mem_pairSet, h0up, h0low b (by omega)]
    · rw [spinSet_pairSet_zero, spinSet_pairSet_one]
      exact hsub a b h
  · refine ⟨pairSet (low a) (up b), ⟨?_, ?_, ?_⟩, Or.inl ?_⟩
    · rw [spinSet_pairSet_zero, hcl a ha]
    · rw [spinSet_pairSet_one, hcu b (by omega)]
    · simp [HasImpurity, siteOccupation, mode_mem_pairSet, h0up, h0low a (by omega)]
    · rw [spinSet_pairSet_zero, spinSet_pairSet_one]
      exact hsub b a h

/-- **Mattis: the ground state of a sector.** For `J ≠ 0` it is unique, its amplitudes have the
signs `kondoSign η J`, and its total spin is `kondoSpin J a b`. -/
theorem kondo_sector_ground (ht : IsOpenChain t 1)
    (hv : ∀ i, Commute (diagonal fun S => (v S : ℂ)) (electronSpin i)) (hJ : J ≠ 0)
    (hne : ∃ S : ModeSet (N + 2), SpinSector HasImpurity a b S) (hη : ∀ x, η x * η x = 1)
    (hpos : ∀ x y, IsChainBond 1 x y → 0 < t x y * (η x * η y)) :
    ∃ (E : ℝ) (ψ : ModeSet (N + 2) → ℂ),
      IsLeastEnergy (kondoHamiltonian t v J) (SpinSector HasImpurity a b) E
      ∧ IsSpinState (kondoHamiltonian t v J) HasImpurity a b E (kondoSpin J a b) ψ
      ∧ (∀ S, SpinSector HasImpurity a b S → 0 < (kondoSign η J S : ℂ) * ψ S)
      ∧ ∀ χ, IsSupported (SpinSector HasImpurity a b) χ →
          kondoHamiltonian t v J *ᵥ χ = (E : ℂ) • χ → ∃ c : ℂ, χ = c • ψ := by
  have hp : PreservesSupport (SpinSector HasImpurity a b) (kondoHamiltonian t v J) := by
    intro S T hT hS
    by_contra h
    have h' := kondoHamiltonian_apply_ne_zero ht h
    exact hS ⟨h'.1.trans hT.1, h'.2.1.trans hT.2.1, h'.2.2.trans hT.2.2⟩
  have main : ∀ (j : ℝ) (φ : ModeSet (N + 2) → ℂ),
      electronSpinSq (N + 2) *ᵥ φ = ((j : ℂ) * (j + 1)) • φ →
      (∀ ψ : ModeSet (N + 2) → ℂ,
        (∀ S, SpinSector HasImpurity a b S → 0 < (kondoSign η J S : ℂ) * ψ S) →
        star φ ⬝ᵥ ψ ≠ 0) → j = kondoSpin J a b →
      ∃ (E : ℝ) (ψ : ModeSet (N + 2) → ℂ),
        IsLeastEnergy (kondoHamiltonian t v J) (SpinSector HasImpurity a b) E
        ∧ IsSpinState (kondoHamiltonian t v J) HasImpurity a b E (kondoSpin J a b) ψ
        ∧ (∀ S, SpinSector HasImpurity a b S → 0 < (kondoSign η J S : ℂ) * ψ S)
        ∧ ∀ χ, IsSupported (SpinSector HasImpurity a b) χ →
            kondoHamiltonian t v J *ᵥ χ = (E : ℂ) • χ → ∃ c : ℂ, χ = c • ψ := by
    intro j φ hφ hover hj
    rw [← hj]
    exact exists_spin_ground (isHermitian_kondoHamiltonian ht.symm v J)
      (commute_kondoHamiltonian_electronSpin hv t J) hp hne (kondoSign η J)
      (kondoSign_mul_self hη J)
      (fun S T _ _ hST => kondoSign_offDiag_nonpos ht hη hpos hST)
      (fun S T hS hT => reflTransGen_kondoStep ht hJ hη hpos hS hT) hφ hover
  -- a basis state of the sector with nested spins
  have nested : ∀ S₀ : ModeSet (N + 2), SpinSector HasImpurity a b S₀ → a ≠ b →
      (spinSet S₀ 1 ⊆ spinSet S₀ 0 ∨ spinSet S₀ 0 ⊆ spinSet S₀ 1) →
      ∃ (E : ℝ) (ψ : ModeSet (N + 2) → ℂ),
        IsLeastEnergy (kondoHamiltonian t v J) (SpinSector HasImpurity a b) E
        ∧ IsSpinState (kondoHamiltonian t v J) HasImpurity a b E (kondoSpin J a b) ψ
        ∧ (∀ S, SpinSector HasImpurity a b S → 0 < (kondoSign η J S : ℂ) * ψ S)
        ∧ ∀ χ, IsSupported (SpinSector HasImpurity a b) χ →
            kondoHamiltonian t v J *ᵥ χ = (E : ℂ) • χ → ∃ c : ℂ, χ = c • ψ := by
    intro S₀ hS₀ hab hn
    refine main _ (occupationKet S₀) (electronSpinSq_mulVec_nested hn rfl) (fun ψ hψ => ?_) ?_
    · rw [star_occupationKet_dotProduct]
      exact right_ne_zero_of_mul (hψ S₀ hS₀).ne'
    · rw [kondoSpin, ite_eq_right hab, hS₀.1, hS₀.2.1]
  obtain ⟨S, hS⟩ := hne
  have haN : a ≤ N + 2 := hS.1 ▸ card_finset_fin_le _
  have hbN : b ≤ N + 2 := hS.2.1 ▸ card_finset_fin_le _
  have hone : 1 ≤ a + b := by
    by_cases h : mode (0, 0) ∈ S
    · have : 0 < a := hS.1 ▸ card_pos.2 ⟨0, mem_spinSet.2 h⟩
      omega
    · have : 0 < b := hS.2.1 ▸ card_pos.2 ⟨0, mem_spinSet.2 ((spinSector_down hS).2 h)⟩
      omega
  rcases eq_or_ne a b with hab | hab
  swap
  · obtain ⟨S₀, hS₀, hn⟩ := exists_nested_state (N := N) hab haN hbN
    exact nested S₀ hS₀ hab hn
  subst hab
  have ha1 : 1 ≤ a := by omega
  have haN1 : a ≤ N + 1 := by
    by_cases h : mode (0, 0) ∈ S
    · have h' : mode (0, 1) ∉ S := fun h1 => (spinSector_down hS).1 h1 h
      have h2 := card_le_card (show spinSet S 1 ⊆ univ.erase 0 from fun x hx =>
        mem_erase.2 ⟨fun e => h' (mem_spinSet.1 (e ▸ hx)), mem_univ _⟩)
      rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hS.2.1] at h2
    · have h2 := card_le_card (show spinSet S 0 ⊆ univ.erase 0 from fun x hx =>
        mem_erase.2 ⟨fun e => h (mem_spinSet.1 (e ▸ hx)), mem_univ _⟩)
      rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hS.1] at h2
  set c : ℂ := if J < 0 then -1 else 1 with hc
  refine main (if J < 0 then 1 else 0)
    (occupationKet (unpairedSet N a) - c • occupationKet (unpairedSetSwap N a)) ?_
    (fun ψ hψ => overlap_unpaired hη ha1 haN1 hψ) (by rw [kondoSpin, ite_eq_left rfl])
  refine electronSpinSq_mulVec_unpaired ha1 haN1 ?_
  rw [hc]
  split_ifs <;> simp


/-! ### All electron numbers -/

/-- The total spin of the ground states with `n` electrons, the impurity included. -/
noncomputable def groundSpin (J : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 1 then 1 / 2 else if J < 0 then 1 else 0

private theorem kondoSpin_eq_max (J : ℝ) (a b : ℕ) :
    kondoSpin J a b = max (|(a : ℝ) - b| / 2) (groundSpin J (a + b)) := by
  have hs : 0 ≤ groundSpin J (a + b) := by
    rw [groundSpin]
    split_ifs <;> norm_num
  by_cases h : a = b
  · subst h
    have h0 : (a + a) % 2 ≠ 1 := by omega
    rw [kondoSpin, ite_eq_left rfl, sub_self, abs_zero, zero_div, max_eq_right hs, groundSpin,
      ite_eq_right h0]
  · rw [kondoSpin, ite_eq_right h]
    have h1 : 1 ≤ |(a : ℤ) - b| := Int.one_le_abs (by omega)
    have h2 : (a + b) % 2 ≠ 1 → 2 ≤ |(a : ℤ) - b| := by
      intro h'
      rcases abs_cases ((a : ℤ) - b) with h'' | h'' <;> omega
    have r1 : (1 : ℝ) ≤ |(a : ℝ) - b| := by exact_mod_cast h1
    refine (max_eq_left ?_).symm
    rw [groundSpin]
    split_ifs with h3 h4
    · linarith
    · have r2 : (2 : ℝ) ≤ |(a : ℝ) - b| := by exact_mod_cast h2 h3
      linarith
    · positivity

/-- **The ground states with `N_e ≤ 2N + 2` electrons on the chain form one multiplet** of the
spin `groundSpin J (N_e + 1)`, the impurity included. -/
theorem kondo_multiplet (ht : IsOpenChain t 1)
    (hv : ∀ i, Commute (diagonal fun S => (v S : ℂ)) (electronSpin i)) (hJ : J ≠ 0)
    (hn : 1 ≤ n) (hn' : n ≤ 2 * N + 3) :
    ∃ (E : ℝ) (ψ : ℕ → ModeSet (N + 2) → ℂ),
      IsLeastEnergy (kondoHamiltonian t v J) (SpinShell HasImpurity n) E
      ∧ (∀ a ≤ n, |(a : ℝ) - (n - a : ℕ)| ≤ 2 * groundSpin J n →
          IsSpinState (kondoHamiltonian t v J) HasImpurity a (n - a) E (groundSpin J n) (ψ a))
      ∧ ∀ φ, IsSupported (SpinShell HasImpurity n) φ →
          kondoHamiltonian t v J *ᵥ φ = (E : ℂ) • φ → ∃ c : ℕ → ℂ, φ = ∑ a ∈ (range (n + 1)).filter
            (fun a : ℕ => |(a : ℝ) - (n - a : ℕ)| ≤ 2 * groundSpin J n), c a • ψ a := by
  obtain ⟨η, hη, hpos⟩ := ht.exists_siteSign
  refine ground_multiplet (isHermitian_kondoHamiltonian ht.symm v J)
    (commute_kondoHamiltonian_electronSpin hv t J) (fun S T h => ?_) ?_ ?_ fun a b hab hne => ?_
  · have h' := kondoHamiltonian_apply_ne_zero ht h
    exact ⟨h'.1, h'.2.1, by unfold HasImpurity; rw [h'.2.2]⟩
  · rw [groundSpin]
    split_ifs with h1 h2
    · rw [h1, Nat.cast_one]
    all_goals
      rw [show n % 2 = 0 by omega, Nat.cast_zero, zero_div]
    exact zero_le_one
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega]
      exact ⟨_, (spinSector_unpaired (N := N) (m := k) (by omega) (by omega)).1⟩
    · obtain ⟨S, hS, -⟩ := exists_nested_state (N := N) (a := (2 * k + 1 + 1) / 2)
        (b := (2 * k + 1) / 2) (by omega) (by omega) (by omega)
      exact ⟨S, hS⟩
  · obtain ⟨E, ψ, hE, hψ, -, huniq⟩ := kondo_sector_ground ht hv hJ hne hη hpos
    rw [kondoSpin_eq_max, hab] at hψ
    exact ⟨E, ψ, hE, hψ, huniq⟩

/-- **For `J > 0`, however small, and an odd number `2k + 1 ≤ 2N + 1` of electrons on the chain
the ground state is unique and a singlet**: the electrons compensate the spin of the impurity. It
overlaps with the state in which the impurity and the first electron form a singlet and the other
electrons sit in pairs. -/
theorem kondo_singlet (ht : IsOpenChain t 1)
    (hv : ∀ i, Commute (diagonal fun S => (v S : ℂ)) (electronSpin i)) (hJ : 0 < J) {k : ℕ}
    (hk : k ≤ N) :
    ∃ (E : ℝ) (ψ : ModeSet (N + 2) → ℂ),
      IsLeastEnergy (kondoHamiltonian t v J) (SpinShell HasImpurity (2 * k + 2)) E
      ∧ ψ ≠ 0 ∧ IsSupported (SpinShell HasImpurity (2 * k + 2)) ψ
      ∧ kondoHamiltonian t v J *ᵥ ψ = (E : ℂ) • ψ ∧ electronSpinSq (N + 2) *ᵥ ψ = 0
      ∧ (∀ φ, IsSupported (SpinShell HasImpurity (2 * k + 2)) φ →
          kondoHamiltonian t v J *ᵥ φ = (E : ℂ) • φ → ∃ c : ℂ, φ = c • ψ)
      ∧ star (occupationKet (unpairedSet N (k + 1))
          - occupationKet (unpairedSetSwap N (k + 1))) ⬝ᵥ ψ ≠ 0 := by
  obtain ⟨E, ψ, hE, hψ, hdec⟩ := kondo_multiplet ht hv hJ.ne' (n := 2 * k + 2) (by omega)
    (by omega)
  have h0 : groundSpin J (2 * k + 2) = 0 := by
    rw [groundSpin, ite_eq_right (by omega), ite_eq_right hJ.not_gt]
  have hfilter : ((range (2 * k + 2 + 1)).filter fun a : ℕ =>
      |(a : ℝ) - (2 * k + 2 - a : ℕ)| ≤ 2 * groundSpin J (2 * k + 2)) = {k + 1} := by
    ext a
    rw [mem_filter, mem_range, mem_singleton, h0, mul_zero, ← Nat.cast_zero (R := ℝ)]
    constructor
    · rintro ⟨ha, h⟩
      rw [abs_sub_natCast_le_iff (by omega)] at h
      omega
    · intro h
      exact ⟨by omega, (abs_sub_natCast_le_iff (by omega)).2 (by omega)⟩
  have hmem := mem_singleton_self (k + 1)
  rw [← hfilter, mem_filter, mem_range] at hmem
  have hψk := hψ (k + 1) (by omega) hmem.2
  rw [show 2 * k + 2 - (k + 1) = k + 1 by omega, h0] at hψk
  have huniq : ∀ φ, IsSupported (SpinShell HasImpurity (2 * k + 2)) φ →
      kondoHamiltonian t v J *ᵥ φ = (E : ℂ) • φ → ∃ c : ℂ, φ = c • ψ (k + 1) := by
    intro φ hφs hφ
    obtain ⟨c, hc⟩ := hdec φ hφs hφ
    rw [hfilter, sum_singleton] at hc
    exact ⟨c (k + 1), hc⟩
  have hshell : IsSupported (SpinShell HasImpurity (2 * k + 2)) (ψ (k + 1)) :=
    fun S hS => hψk.supported S fun h => hS (by
      have := h.shell
      rwa [show k + 1 + (k + 1) = 2 * k + 2 by omega] at this)
  refine ⟨E, ψ (k + 1), hE, hψk.ne_zero, hshell, hψk.energy, ?_, huniq, ?_⟩
  · rw [hψk.spin, Complex.ofReal_zero, zero_mul, zero_smul]
  -- the overlap, from the signs of the ground state of the sector
  obtain ⟨η, hη, hpos⟩ := ht.exists_siteSign
  have hk1 : k + 1 ≤ N + 1 := by omega
  obtain ⟨E', g, hE', hg, hgpos, hguniq⟩ := kondo_sector_ground (a := k + 1) (b := k + 1) ht hv
    hJ.ne' ⟨_, (spinSector_unpaired (by omega) hk1).1⟩ hη hpos
  have hEE : E' = E := by
    refine le_antisymm ?_ ?_
    · have h := hE'.le_quadForm _ hψk.supported
      rw [quadForm_of_mulVec_eq hψk.energy] at h
      exact le_of_mul_le_mul_right h (sqNorm_pos hψk.ne_zero)
    · have h := hE.le_quadForm g fun S hS => hg.supported S fun h => hS (by
        have := h.shell
        rwa [show k + 1 + (k + 1) = 2 * k + 2 by omega] at this)
      rw [quadForm_of_mulVec_eq hg.energy] at h
      exact le_of_mul_le_mul_right h (sqNorm_pos hg.ne_zero)
  obtain ⟨c, hc⟩ := hguniq _ hψk.supported (hEE ▸ hψk.energy)
  have hc0 : c ≠ 0 := fun h => hψk.ne_zero (by rw [hc, h, zero_smul])
  have h := overlap_unpaired (J := J) hη (by omega) hk1 hgpos
  rw [ite_eq_right hJ.not_gt, one_smul] at h
  rw [hc, dotProduct_smul, smul_eq_mul]
  exact mul_ne_zero hc0 h

/-- **For `J < 0` and an odd number `2k + 1` of electrons on the chain the ground states are a
triplet.** -/
theorem kondo_triplet (ht : IsOpenChain t 1)
    (hv : ∀ i, Commute (diagonal fun S => (v S : ℂ)) (electronSpin i)) (hJ : J < 0) {k : ℕ}
    (hk : k ≤ N) :
    ∃ (E : ℝ) (up zero down : ModeSet (N + 2) → ℂ),
      IsLeastEnergy (kondoHamiltonian t v J) (SpinShell HasImpurity (2 * k + 2)) E
      ∧ IsSpinState (kondoHamiltonian t v J) HasImpurity (k + 2) k E 1 up
      ∧ IsSpinState (kondoHamiltonian t v J) HasImpurity (k + 1) (k + 1) E 1 zero
      ∧ IsSpinState (kondoHamiltonian t v J) HasImpurity k (k + 2) E 1 down
      ∧ ∀ φ, IsSupported (SpinShell HasImpurity (2 * k + 2)) φ →
          kondoHamiltonian t v J *ᵥ φ = (E : ℂ) • φ →
            ∃ x y z : ℂ, φ = x • up + y • zero + z • down := by
  obtain ⟨E, ψ, hE, hψ, hdec⟩ := kondo_multiplet ht hv hJ.ne (n := 2 * k + 2) (by omega)
    (by omega)
  have h0 : groundSpin J (2 * k + 2) = 1 := by
    rw [groundSpin, ite_eq_right (by omega), ite_eq_left hJ]
  have hfilter : ((range (2 * k + 2 + 1)).filter fun a : ℕ =>
      |(a : ℝ) - (2 * k + 2 - a : ℕ)| ≤ 2 * groundSpin J (2 * k + 2)) = {k + 2, k + 1, k} := by
    ext a
    rw [mem_filter, mem_range, mem_insert, mem_insert, mem_singleton, h0, mul_one,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) from Nat.cast_two.symm]
    constructor
    · rintro ⟨ha, h⟩
      rw [abs_sub_natCast_le_iff (by omega)] at h
      omega
    · intro h
      exact ⟨by omega, (abs_sub_natCast_le_iff (by omega)).2 (by omega)⟩
  have hmem : ∀ a ∈ ({k + 2, k + 1, k} : Finset ℕ),
      IsSpinState (kondoHamiltonian t v J) HasImpurity a (2 * k + 2 - a) E 1 (ψ a) := by
    intro a ha
    rw [← hfilter, mem_filter, mem_range] at ha
    rw [← h0]
    exact hψ a (by omega) ha.2
  have h2 := hmem (k + 2) (by simp)
  have h1 := hmem (k + 1) (by simp)
  have h3 := hmem k (by simp)
  rw [show 2 * k + 2 - (k + 2) = k by omega] at h2
  rw [show 2 * k + 2 - (k + 1) = k + 1 by omega] at h1
  rw [show 2 * k + 2 - k = k + 2 by omega] at h3
  refine ⟨E, ψ (k + 2), ψ (k + 1), ψ k, hE, h2, h1, h3, fun φ hφs hφ => ?_⟩
  obtain ⟨c, hc⟩ := hdec φ hφs hφ
  rw [hfilter, sum_insert (by simp), sum_pair (by omega), ← add_assoc] at hc
  exact ⟨c (k + 2), c (k + 1), c k, hc⟩

/-- **For an even number `2k ≤ 2N + 2` of electrons on the chain the ground states are a
doublet.** -/
theorem kondo_doublet (ht : IsOpenChain t 1)
    (hv : ∀ i, Commute (diagonal fun S => (v S : ℂ)) (electronSpin i)) (hJ : J ≠ 0) {k : ℕ}
    (hk : k ≤ N + 1) :
    ∃ (E : ℝ) (up down : ModeSet (N + 2) → ℂ),
      IsLeastEnergy (kondoHamiltonian t v J) (SpinShell HasImpurity (2 * k + 1)) E
      ∧ IsSpinState (kondoHamiltonian t v J) HasImpurity (k + 1) k E (1 / 2) up
      ∧ IsSpinState (kondoHamiltonian t v J) HasImpurity k (k + 1) E (1 / 2) down
      ∧ ∀ φ, IsSupported (SpinShell HasImpurity (2 * k + 1)) φ →
          kondoHamiltonian t v J *ᵥ φ = (E : ℂ) • φ → ∃ x y : ℂ, φ = x • up + y • down := by
  obtain ⟨E, ψ, hE, hψ, hdec⟩ := kondo_multiplet ht hv hJ (n := 2 * k + 1) (by omega) (by omega)
  have h0 : groundSpin J (2 * k + 1) = 1 / 2 := by
    rw [groundSpin, ite_eq_left (by omega)]
  have hfilter : ((range (2 * k + 1 + 1)).filter fun a : ℕ =>
      |(a : ℝ) - (2 * k + 1 - a : ℕ)| ≤ 2 * groundSpin J (2 * k + 1)) = {k + 1, k} := by
    ext a
    rw [mem_filter, mem_range, mem_insert, mem_singleton, h0, mul_one_div_cancel two_ne_zero,
      ← Nat.cast_one (R := ℝ)]
    constructor
    · rintro ⟨ha, h⟩
      rw [abs_sub_natCast_le_iff (by omega)] at h
      omega
    · intro h
      exact ⟨by omega, (abs_sub_natCast_le_iff (by omega)).2 (by omega)⟩
  have hmem : ∀ a ∈ ({k + 1, k} : Finset ℕ),
      IsSpinState (kondoHamiltonian t v J) HasImpurity a (2 * k + 1 - a) E (1 / 2) (ψ a) := by
    intro a ha
    rw [← hfilter, mem_filter, mem_range] at ha
    rw [← h0]
    exact hψ a (by omega) ha.2
  have h1 := hmem (k + 1) (mem_insert_self _ _)
  have h2 := hmem k (mem_insert_of_mem (mem_singleton_self _))
  rw [show 2 * k + 1 - (k + 1) = k by omega] at h1
  rw [show 2 * k + 1 - k = k + 1 by omega] at h2
  refine ⟨E, ψ (k + 1), ψ k, hE, h1, h2, fun φ hφs hφ => ?_⟩
  obtain ⟨c, hc⟩ := hdec φ hφs hφ
  rw [hfilter, sum_pair (by omega)] at hc
  exact ⟨c (k + 1), c k, hc⟩

end PhysicsMath.CondensedMatter.KondoEffect

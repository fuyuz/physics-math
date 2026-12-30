module

public import PhysicsMath.CondensedMatter.HubbardModel.OpenChain.Hopping
public import PhysicsMath.CondensedMatter.HubbardModel.OpenChain.SectorGround

/-!
# Lieb and Mattis: electrons on an open chain are not ferromagnetic

Electrons on the sites `0, …, N - 1` of an open chain hop between neighbours,

`H = -∑_x t_x ∑_σ (c†_{xσ} c_{x+1,σ} + h.c.) + v(n)`,

and `v` is any real function of the occupations that does not act on the spin: energies of the
sites, interactions at a site of any sign and size, interactions between densities. In every
sector `(N_↑, N_↓)` the ground state is unique, its amplitudes have fixed signs, and its total
spin is `|N_↑ - N_↓| / 2` (Lieb and Mattis). So the ground state of a given number of electrons is
a singlet, or a doublet if the number is odd: **the spin is as small as it can be**.

This is in contrast to Nagaoka's theorem (`HubbardModel/Nagaoka.lean`), where one hole in a large
repulsion gives the largest spin, and to the ferromagnetism of flat bands: both need closed loops
of hops or a degenerate band, which an open chain with nearest-neighbour hopping does not have.

## Physical assumptions
Those of `HubbardModel/Basic.lean`. The Hamiltonian is an input that describes the system: one
orbital per site, hopping only between neighbours of an open chain, and a potential that depends
on the occupations only.

## Main definitions
- `chainHamiltonian t v`

## Main results
- `chain_sector_ground`: uniqueness, signs and spin of the ground state of a sector
- `lieb_mattis`: every ground state of `n` electrons has the spin `(n mod 2) / 2`
- `lieb_mattis_singlet`, `lieb_mattis_doublet`
- `commute_diagonal_siteOccupation_electronSpin` (in `SectorGround.lean`): the potentials allowed

## Not covered
Hopping to more distant sites, periodic boundary conditions, several orbitals per site, and the
ordering of the levels of different spin above the ground state.

## References
- E. H. Lieb, D. C. Mattis, *Theory of Ferromagnetism and the Ordering of Electronic Energy
  Levels*, Phys. Rev. 125, 164 (1962)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.Mathematics

variable {N lo a b n : ℕ} {t : Matrix (Fin N) (Fin N) ℝ} {v : ModeSet N → ℝ}

/-- The hopping term plus a potential `v` that is diagonal in the occupation numbers. -/
noncomputable def chainHamiltonian (t : Matrix (Fin N) (Fin N) ℝ) (v : ModeSet N → ℝ) :
    HubbardOp N :=
  kinetic t + diagonal fun S => (v S : ℂ)

theorem isHermitian_chainHamiltonian (ht : t.IsSymm) (v : ModeSet N → ℝ) :
    (chainHamiltonian t v).IsHermitian :=
  (isHermitian_kinetic ht).add (isHermitian_diagonal_of_self_adjoint _
    (funext fun _ => Complex.conj_ofReal _))

theorem commute_chainHamiltonian_electronSpin
    (hv : ∀ i, Commute (diagonal fun S => (v S : ℂ)) (electronSpin i))
    (t : Matrix (Fin N) (Fin N) ℝ) (i : Fin 3) :
    Commute (chainHamiltonian t v) (electronSpin i) :=
  (commute_kinetic_spinBilinear t _).add_left (hv i)

theorem chainHamiltonian_apply_of_ne (v : ModeSet N → ℝ) {S T : ModeSet N} (h : S ≠ T) :
    chainHamiltonian t v S T = kinetic t S T := by
  rw [chainHamiltonian, Matrix.add_apply, diagonal_apply_ne _ h, add_zero]

/-- The hopping along a chain on the sites `≥ lo` conserves the numbers of electrons of each spin
and the occupations of the sites below `lo`. -/
theorem chainHamiltonian_apply_ne_zero (ht : IsOpenChain t lo) {S T : ModeSet N}
    (h : chainHamiltonian t v S T ≠ 0) :
    (spinSet S 0).card = (spinSet T 0).card ∧ (spinSet S 1).card = (spinSet T 1).card
      ∧ ∀ z : Fin N, z.val < lo → siteOccupation S z = siteOccupation T z := by
  rcases eq_or_ne S T with rfl | hST
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩
  rw [chainHamiltonian_apply_of_ne v hST] at h
  have hstep := hopStep_of_kinetic_ne_zero ht hST h
  refine ⟨(hstep.spinSet 0).1, (hstep.spinSet 1).1, fun z hz => ?_⟩
  simp only [siteOccupation, ← mem_spinSet, (hstep.spinSet 0).2 z hz, (hstep.spinSet 1).2 z hz]

/-! ### The ground state of a sector -/

/-- **The ground state of a sector of an open chain** (`lo = 0`): it is unique, its amplitudes in
the ordering with all up electrons first are positive after the change of signs `η` of the
orbitals, and its total spin is `|a - b| / 2`. For positive hopping amplitudes `η = 1`. -/
theorem chain_sector_ground (ht : IsOpenChain t 0)
    (hv : ∀ i, Commute (diagonal fun S => (v S : ℂ)) (electronSpin i)) (ha : a ≤ N) (hb : b ≤ N)
    {η : Fin N → ℝ} (hη : ∀ x, η x * η x = 1)
    (hpos : ∀ x y, IsChainBond 0 x y → 0 < t x y * (η x * η y)) :
    ∃ (E : ℝ) (ψ : ModeSet N → ℂ),
      IsLeastEnergy (chainHamiltonian t v) (SpinSector (fun _ => True) a b) E
      ∧ IsSpinState (chainHamiltonian t v) (fun _ => True) a b E (|(a : ℝ) - b| / 2) ψ
      ∧ (∀ S, SpinSector (fun _ => True) a b S → 0 < (chainSign η S : ℂ) * ψ S)
      ∧ ∀ χ, IsSupported (SpinSector (fun _ => True) a b) χ →
          chainHamiltonian t v *ᵥ χ = (E : ℂ) • χ → ∃ c : ℂ, χ = c • ψ := by
  set first : ℕ → Finset (Fin N) := fun k => univ.filter fun x => x.val < k with hfirst
  have hcard : ∀ k ≤ N, (first k).card = k := fun k hk => by
    rw [hfirst, Fin.card_filter_val_lt, min_eq_right hk]
  set S₀ : ModeSet N := pairSet (first a) (first b) with hS₀
  have h0 : spinSet S₀ 0 = first a := spinSet_pairSet_zero _ _
  have h1 : spinSet S₀ 1 = first b := spinSet_pairSet_one _ _
  have hsec : SpinSector (fun _ => True) a b S₀ :=
    ⟨by rw [h0, hcard a ha], by rw [h1, hcard b hb], trivial⟩
  refine exists_spin_ground (isHermitian_chainHamiltonian ht.symm v)
    (commute_chainHamiltonian_electronSpin hv t) (fun S T hT hS => ?_) ⟨S₀, hsec⟩ (chainSign η)
    (chainSign_mul_self hη) (fun S T _ _ hST => ?_) (fun S T hS hT => ?_)
    (φ := occupationKet S₀) ?_ fun ψ hψ => ?_
  · by_contra h
    obtain ⟨e0, e1, -⟩ := chainHamiltonian_apply_ne_zero ht h
    exact hS ⟨e0.trans hT.1, e1.trans hT.2.1, trivial⟩
  · rw [chainHamiltonian_apply_of_ne v hST]
    exact chainSign_kinetic_nonpos ht hη hpos hST
  · have hstep := reflTransGen_hopStep (lo := 0) (S := S) (T := T)
      (fun σ => by
        fin_cases σ
        · exact hS.1.trans hT.1.symm
        · exact hS.2.1.trans hT.2.1.symm)
      (fun _ z hz => absurd hz (Nat.not_lt_zero _))
    -- hops stay in the sector
    induction hstep using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head A B hAB _ ih =>
      have hB : SpinSector (fun _ => True) a b B :=
        ⟨(hAB.spinSet 0).1.symm.trans hS.1, (hAB.spinSet 1).1.symm.trans hS.2.1, trivial⟩
      have hneg := chainSign_kinetic_neg ht hη hpos hAB
      have hne : A ≠ B := by
        obtain ⟨x, y, σ, -, -, hx, rfl⟩ := hAB
        exact fun e => hx (e ▸ mem_insert_self _ _)
      refine (ih hB).head ⟨hS, hB, hne, fun h => hneg.ne ?_⟩
      rw [chainHamiltonian_apply_of_ne v hne] at h
      rw [h, mul_zero, zero_mul]
  · refine electronSpinSq_mulVec_nested ?_ (by rw [h0, h1, hcard a ha, hcard b hb])
    rw [h0, h1]
    rcases le_total a b with h | h
    · exact Or.inr (monotone_filter_right _ fun x _ hx => lt_of_lt_of_le hx h)
    · exact Or.inl (monotone_filter_right _ fun x _ hx => lt_of_lt_of_le hx h)
  · rw [star_occupationKet_dotProduct]
    exact right_ne_zero_of_mul (hψ S₀ hsec).ne'

/-! ### All electron numbers -/

/-- **Lieb and Mattis: no ferromagnetism on an open chain.** For `n ≤ 2N` electrons there is a
ground state, and every one of them has the smallest total spin, `0` for even and `1/2` for odd
`n`. The ground states are combinations of the states `ψ a` with `N_↑ = a`, `|N_↑ - N_↓| ≤ 1`. -/
theorem lieb_mattis_multiplet (ht : IsOpenChain t 0)
    (hv : ∀ i, Commute (diagonal fun S => (v S : ℂ)) (electronSpin i)) (hn : n ≤ 2 * N) :
    ∃ (E : ℝ) (ψ : ℕ → ModeSet N → ℂ),
      IsLeastEnergy (chainHamiltonian t v) (SpinShell (fun _ => True) n) E
      ∧ (∀ a ≤ n, |(a : ℝ) - (n - a : ℕ)| ≤ 2 * (((n % 2 : ℕ) : ℝ) / 2) →
          IsSpinState (chainHamiltonian t v) (fun _ => True) a (n - a) E
            (((n % 2 : ℕ) : ℝ) / 2) (ψ a))
      ∧ ∀ φ, IsSupported (SpinShell (fun _ => True) n) φ →
          chainHamiltonian t v *ᵥ φ = (E : ℂ) • φ → ∃ c : ℕ → ℂ, φ = ∑ a ∈ (range (n + 1)).filter
            (fun a : ℕ => |(a : ℝ) - (n - a : ℕ)| ≤ 2 * (((n % 2 : ℕ) : ℝ) / 2)), c a • ψ a := by
  obtain ⟨η, hη, hpos⟩ := ht.exists_siteSign
  have hsector : ∀ a b : ℕ, (∃ S : ModeSet N, SpinSector (fun _ => True) a b S) →
      a ≤ N ∧ b ≤ N := by
    rintro a b ⟨S, h0, h1, -⟩
    exact ⟨h0 ▸ card_finset_fin_le _, h1 ▸ card_finset_fin_le _⟩
  refine ground_multiplet (isHermitian_chainHamiltonian ht.symm v)
    (commute_chainHamiltonian_electronSpin hv t) (fun S T h => ?_) le_rfl ?_ fun a b hab hne => ?_
  · obtain ⟨e0, e1, -⟩ := chainHamiltonian_apply_ne_zero ht h
    exact ⟨e0, e1, Iff.rfl⟩
  · have h1 : (n + 1) / 2 ≤ N := by omega
    have h2 : n / 2 ≤ N := by omega
    obtain ⟨E, ψ, -, hψ, -⟩ := chain_sector_ground ht hv h1 h2 hη hpos
    obtain ⟨S, hS⟩ := Function.ne_iff.1 hψ.ne_zero
    exact ⟨S, not_not.1 fun h => hS (hψ.supported S h)⟩
  · obtain ⟨ha, hb⟩ := hsector a b hne
    have hmax : max (|(a : ℝ) - b| / 2) (((n % 2 : ℕ) : ℝ) / 2) = |(a : ℝ) - b| / 2 := by
      refine max_eq_left (div_le_div_of_nonneg_right ?_ zero_le_two)
      have h : ((n % 2 : ℕ) : ℤ) ≤ |(a : ℤ) - b| := by
        rcases abs_cases ((a : ℤ) - b) with h | h <;> omega
      have := (Int.cast_le (R := ℝ)).2 h
      push_cast at this
      exact this
    rw [hmax]
    obtain ⟨E, ψ, hE, hψ, -, huniq⟩ := chain_sector_ground ht hv ha hb hη hpos
    exact ⟨E, ψ, hE, hψ, huniq⟩

/-- **The ground states of an open chain have the smallest spin.** -/
theorem lieb_mattis (ht : IsOpenChain t 0)
    (hv : ∀ i, Commute (diagonal fun S => (v S : ℂ)) (electronSpin i)) (hn : n ≤ 2 * N) :
    ∃ E : ℝ, IsLeastEnergy (chainHamiltonian t v) (SpinShell (fun _ => True) n) E ∧
      ∀ φ, IsSupported (SpinShell (fun _ => True) n) φ →
        chainHamiltonian t v *ᵥ φ = (E : ℂ) • φ →
          electronSpinSq N *ᵥ φ
            = (((n % 2 : ℕ) : ℂ) / 2 * (((n % 2 : ℕ) : ℂ) / 2 + 1)) • φ := by
  obtain ⟨E, ψ, hE, hψ, hdec⟩ := lieb_mattis_multiplet ht hv hn
  refine ⟨E, hE, fun φ hφs hφ => ?_⟩
  obtain ⟨c, rfl⟩ := hdec φ hφs hφ
  rw [mulVec_sum, smul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_filter, mem_range] at ha
  rw [mulVec_smul, (hψ a (by omega) ha.2).spin, smul_comm]
  congr 1
  push_cast
  rfl

/-- **An even number of electrons on an open chain has a unique ground state, a singlet.** -/
theorem lieb_mattis_singlet (ht : IsOpenChain t 0)
    (hv : ∀ i, Commute (diagonal fun S => (v S : ℂ)) (electronSpin i)) {k : ℕ} (hk : k ≤ N) :
    ∃ (E : ℝ) (ψ : ModeSet N → ℂ),
      IsLeastEnergy (chainHamiltonian t v) (SpinShell (fun _ => True) (2 * k)) E
      ∧ ψ ≠ 0 ∧ IsSupported (SpinShell (fun _ => True) (2 * k)) ψ
      ∧ chainHamiltonian t v *ᵥ ψ = (E : ℂ) • ψ ∧ electronSpinSq N *ᵥ ψ = 0
      ∧ ∀ φ, IsSupported (SpinShell (fun _ => True) (2 * k)) φ →
          chainHamiltonian t v *ᵥ φ = (E : ℂ) • φ → ∃ c : ℂ, φ = c • ψ := by
  obtain ⟨E, ψ, hE, hψ, hdec⟩ := lieb_mattis_multiplet ht hv (n := 2 * k) (by omega)
  have h0 : ((2 * k % 2 : ℕ) : ℝ) / 2 = 0 := by rw [Nat.mul_mod_right, Nat.cast_zero, zero_div]
  have hfilter : ((range (2 * k + 1)).filter
      fun a : ℕ => |(a : ℝ) - (2 * k - a : ℕ)| ≤ 2 * (((2 * k % 2 : ℕ) : ℝ) / 2)) = {k} := by
    ext a
    rw [mem_filter, mem_range, mem_singleton, h0, mul_zero, abs_nonpos_iff, sub_eq_zero,
      Nat.cast_inj]
    omega
  have hmem := mem_singleton_self k
  rw [← hfilter, mem_filter, mem_range] at hmem
  have hψk := hψ k (by omega) hmem.2
  refine ⟨E, ψ k, hE, hψk.ne_zero, fun S hS => hψk.supported S fun h => hS ?_, hψk.energy, ?_,
    fun φ hφs hφ => ?_⟩
  · have := h.shell
    rwa [show k + (2 * k - k) = 2 * k by omega] at this
  · rw [hψk.spin, h0, Complex.ofReal_zero, zero_mul, zero_smul]
  · obtain ⟨c, hc⟩ := hdec φ hφs hφ
    rw [hfilter, sum_singleton] at hc
    exact ⟨c k, hc⟩

/-- **An odd number of electrons on an open chain has a doublet as its ground state.** -/
theorem lieb_mattis_doublet (ht : IsOpenChain t 0)
    (hv : ∀ i, Commute (diagonal fun S => (v S : ℂ)) (electronSpin i)) {k : ℕ} (hk : k < N) :
    ∃ (E : ℝ) (up down : ModeSet N → ℂ),
      IsLeastEnergy (chainHamiltonian t v) (SpinShell (fun _ => True) (2 * k + 1)) E
      ∧ IsSpinState (chainHamiltonian t v) (fun _ => True) (k + 1) k E (1 / 2) up
      ∧ IsSpinState (chainHamiltonian t v) (fun _ => True) k (k + 1) E (1 / 2) down
      ∧ ∀ φ, IsSupported (SpinShell (fun _ => True) (2 * k + 1)) φ →
          chainHamiltonian t v *ᵥ φ = (E : ℂ) • φ → ∃ c d : ℂ, φ = c • up + d • down := by
  obtain ⟨E, ψ, hE, hψ, hdec⟩ := lieb_mattis_multiplet ht hv (n := 2 * k + 1) (by omega)
  have h0 : (((2 * k + 1) % 2 : ℕ) : ℝ) / 2 = 1 / 2 := by
    rw [Nat.mul_add_mod, Nat.one_mod, Nat.cast_one]
  have hfilter : ((range (2 * k + 1 + 1)).filter fun a : ℕ =>
      |(a : ℝ) - (2 * k + 1 - a : ℕ)| ≤ 2 * ((((2 * k + 1) % 2 : ℕ) : ℝ) / 2)) = {k + 1, k} := by
    ext a
    rw [mem_filter, mem_range, mem_insert, mem_singleton, h0, mul_one_div_cancel two_ne_zero,
      abs_le]
    constructor
    · rintro ⟨ha, h1, h2⟩
      have e : ((2 * k + 1 - a : ℕ) : ℝ) = 2 * k + 1 - a := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [e] at h1 h2
      have h3 : (2 * k : ℝ) ≤ 2 * a := by linarith
      have h4 : (2 * a : ℝ) ≤ 2 * k + 2 := by linarith
      have h3' : 2 * k ≤ 2 * a := by exact_mod_cast h3
      have h4' : 2 * a ≤ 2 * k + 2 := by exact_mod_cast h4
      omega
    · rintro (rfl | rfl)
      · rw [show 2 * k + 1 - (k + 1) = k by omega]
        push_cast
        refine ⟨by omega, by linarith, by linarith⟩
      · rw [show 2 * a + 1 - a = a + 1 by omega]
        push_cast
        refine ⟨by omega, by linarith, by linarith⟩
  have hmem : ∀ a ∈ ({k + 1, k} : Finset ℕ),
      IsSpinState (chainHamiltonian t v) (fun _ => True) a (2 * k + 1 - a) E (1 / 2) (ψ a) := by
    intro a ha
    rw [← hfilter, mem_filter, mem_range] at ha
    rw [← h0]
    exact hψ a (by omega) ha.2
  have hup := hmem (k + 1) (mem_insert_self _ _)
  have hdown := hmem k (mem_insert_of_mem (mem_singleton_self _))
  rw [show 2 * k + 1 - (k + 1) = k by omega] at hup
  rw [show 2 * k + 1 - k = k + 1 by omega] at hdown
  refine ⟨E, ψ (k + 1), ψ k, hE, hup, hdown, fun φ hφs hφ => ?_⟩
  obtain ⟨c, hc⟩ := hdec φ hφs hφ
  rw [hfilter, sum_pair (by omega)] at hc
  exact ⟨c (k + 1), c k, hc⟩

end PhysicsMath.CondensedMatter.HubbardModel

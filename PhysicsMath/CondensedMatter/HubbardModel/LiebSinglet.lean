module

public import PhysicsMath.CondensedMatter.HubbardModel.LiebRepulsion
public import PhysicsMath.CondensedMatter.HubbardModel.SinglyOccupied

/-!
# Lieb's theorem at half filling: the ground state is a singlet

On a connected bipartite lattice with sublattices of equal size, `U > 0` and `N_↑ = N_↓ = N/2`, the
ground state of the Hubbard model is a spin singlet (Lieb). So the spins compensate each other
for every `U > 0`, and not only for large `U`, where the model is an antiferromagnet; that they
are ordered in a large system is not proved.

The attractive model that the particle-hole transformation leads to has a ground state that is
positive on the configurations of pairs. These are the images of the states with one electron on
every site, with the signs of Marshall of the Heisenberg antiferromagnet. Hence the ground state
overlaps with the singlet of Lieb and Mattis.

## Physical assumptions
Those of `HubbardModel/Basic.lean`.

## Main results
- `lieb_repulsion_singlet`

## Not covered
Sublattices of different size, where the total spin of the ground state is `||A| - |B|| / 2`.

## References
- E. H. Lieb, Phys. Rev. Lett. **62**, 1201 (1989)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.QuantumSpins PhysicsMath.QuantumMechanics.ManyBody

variable {N n : ℕ} {ε : Fin N → ℝ}

/-! ### The spin -/

/-- The sites whose electron points up. -/
private def upSites (σ : Config fun _ : Fin N => Fin (1 + 1)) : Finset (Fin N) :=
  univ.filter fun x => σ x = 0

private theorem mem_upSites (σ : Config fun _ : Fin N => Fin (1 + 1)) (x : Fin N) :
    x ∈ upSites σ ↔ σ x = 0 := by
  rw [upSites, mem_filter, and_iff_right (mem_univ x)]

/-- The pair state: the sites of `α` are doubly occupied, the others are empty. -/
private def pairKet (α : Finset (Fin N)) : ModeSet N → ℂ := ofPairs (Matrix.single α α 1)

private theorem star_pairKet_dotProduct (α : Finset (Fin N)) (W : PairState N) :
    star (pairKet α) ⬝ᵥ ofPairs W = W α α := by
  rw [pairKet, star_ofPairs_dotProduct, conjTranspose_single, star_one, trace_single_mul,
    one_smul]

private theorem pairKet_ne_zero (α : Finset (Fin N)) : pairKet α ≠ 0 := fun h => by
  have h1 := star_pairKet_dotProduct α (Matrix.single α α 1)
  rw [single_apply_same, ← pairKet, h, dotProduct_zero] at h1
  exact zero_ne_one h1

private theorem occupationKet_flipDown_singleState (σ : Config fun _ : Fin N => Fin (1 + 1)) :
    ∃ s : ℂ, s ≠ 0 ∧ occupationKet (flipDown (singleState σ)) = s • pairKet (upSites σ) := by
  have h : flipDown (singleState σ) = pairSet (upSites σ) (upSites σ) := by
    have h0 : spinSet (singleState σ) 0 = upSites σ := by
      ext x
      rw [mem_spinSet, mode_mem_singleState, mem_upSites, eq_comm]
    have h1 : (spinSet (singleState σ) 1)ᶜ = upSites σ := by
      ext x
      rw [mem_compl, mem_spinSet, mode_mem_singleState, mem_upSites]
      exact (by decide : ∀ a : Fin 2, ¬(1 : Fin 2) = a ↔ a = 0) (σ x)
    rw [flipDown, h0, h1]
  have hs : exchangeSign (upSites σ) (upSites σ) ≠ 0 := fun h => by
    have := exchangeSign_mul_self (upSites σ) (upSites σ)
    rw [h, zero_mul] at this
    exact zero_ne_one this
  refine ⟨(exchangeSign (upSites σ) (upSites σ))⁻¹, inv_ne_zero hs, ?_⟩
  rw [h, eq_inv_smul_iff₀ hs]
  funext S
  rw [pairKet, ofPairs_apply, Pi.smul_apply, occupationKet, Pi.single_apply, smul_eq_mul]
  by_cases hS : S = pairSet (upSites σ) (upSites σ)
  · rw [ite_eq_left hS, mul_one, hS, spinSet_pairSet_zero, spinSet_pairSet_one,
      single_apply_same, mul_one]
  · rw [ite_eq_right hS, mul_zero, single_apply_of_ne, mul_zero]
    rintro ⟨h0, h1⟩
    exact hS ((pairSet_spinSet S).symm.trans (by rw [← h0, ← h1]))

/-- A pair hops: `P†_x P_y` moves the doubly occupied site `y` to the empty site `x`. -/
private theorem pairHop_pairKet {x y : Fin N} {α : Finset (Fin N)} (hy : y ∈ α) (hx : x ∉ α) :
    ((electron (x, 0))ᴴ * electron (y, 0)) *ᵥ (((electron (x, 1))ᴴ * electron (y, 1))
        *ᵥ pairKet α) = pairKet (insert x (α.erase y)) := by
  set E : PairState N := (annihilate x)ᴴ * annihilate y with hE
  obtain ⟨c, hc, hEc⟩ : ∃ c : ℂ, c * c = 1
      ∧ E *ᵥ Pi.single α 1 = c • Pi.single (insert x (α.erase y)) 1 := by
    have hxy : x ≠ y := fun h => hx (h ▸ hy)
    have hsq : ∀ (i : Fin N) (S : Finset (Fin N)), jwSign i S * jwSign i S = 1 := jwSign_mul_self
    refine ⟨jwSign x (α.erase y) * jwSign y (α.erase y), ?_, ?_⟩
    · rw [mul_mul_mul_comm, hsq, hsq, one_mul]
    have h1 : annihilate y *ᵥ Pi.single α 1
        = jwSign y (α.erase y) • Pi.single (α.erase y) (1 : ℂ) := by
      funext S
      rw [annihilate_mulVec, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne S (α.erase y) with rfl | hS
      · have h : flipSite y (α.erase y) = α := by
          rw [flipSite, ite_eq_right (notMem_erase _ _), insert_erase hy]
        rw [ite_eq_right (notMem_erase _ _), h, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hS, mul_zero]
        split_ifs with hyS
        · rfl
        rw [Pi.single_eq_of_ne, mul_zero]
        intro h
        refine hS ?_
        rw [← h, flipSite, ite_eq_right hyS, erase_insert hyS]
    have h2 : (annihilate x)ᴴ *ᵥ Pi.single (α.erase y) 1
        = jwSign x (α.erase y) • Pi.single (insert x (α.erase y)) (1 : ℂ) := by
      have hx' : x ∉ α.erase y := fun h => hx (mem_of_mem_erase h)
      funext S
      rw [conjTranspose_annihilate_mulVec, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne S (insert x (α.erase y)) with rfl | hS
      · have h : flipSite x (insert x (α.erase y)) = α.erase y := by
          rw [flipSite, ite_eq_left (mem_insert_self _ _), erase_insert hx']
        have hj : jwSign x (insert x (α.erase y)) = jwSign x (α.erase y) := by
          rw [jwSign, jwSign, filter_insert, ite_eq_right (lt_irrefl x)]
        rw [ite_eq_left (mem_insert_self _ _), h, hj, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hS, mul_zero]
        split_ifs with hxS
        swap
        · rfl
        rw [Pi.single_eq_of_ne, mul_zero]
        intro h
        refine hS ?_
        rw [← h, flipSite, ite_eq_left hxS, insert_erase hxS]
    rw [hE, ← mulVec_mulVec, h1, mulVec_smul, h2, smul_smul, mul_comm]
  have hW : E * (Matrix.single α α 1 * Eᵀ)
      = Matrix.single (insert x (α.erase y)) (insert x (α.erase y)) 1 := by
    rw [single_eq_single_vecMulVec_single, single_eq_single_vecMulVec_single, vecMulVec_mul,
      vecMul_transpose, mul_vecMulVec, hEc, smul_vecMulVec, vecMulVec_smul, smul_smul, hc,
      one_smul]
  rw [pairKet, hop_one_mulVec_ofPairs, hop_zero_mulVec_ofPairs, ← hE, hW, pairKet]

/-- **The signs of Marshall**: two spins exchanged, the phase of the particle-hole transformation
changes by `ε_x ε_y`. -/
private theorem phase_exchange (hε : ∀ x, ε x = 1 ∨ ε x = -1)
    {d : (Config fun _ : Fin N => Fin (1 + 1)) → ℂ}
    (hd : ∀ σ, particleHole ε *ᵥ occupationKet (singleState σ) = d σ • pairKet (upSites σ))
    {σ : Config fun _ : Fin N => Fin (1 + 1)} {x y : Fin N} (hx : σ x = (1 : Fin 2))
    (hy : σ y = (0 : Fin 2)) :
    d (Function.update (Function.update σ y (1 : Fin 2)) x (0 : Fin 2))
      = ε x * ε y * d σ := by
  have hxy : x ≠ y := fun h => by
    rw [h, hy] at hx
    exact zero_ne_one hx
  set σ' := Function.update (Function.update σ y (1 : Fin 2)) x (0 : Fin 2) with hσ'
  set X : HubbardOp N := (electron (x, 0))ᴴ * electron (x, 1)
    * ((electron (y, 1))ᴴ * electron (y, 0)) with hX
  set P : HubbardOp N := (electron (x, 0))ᴴ * electron (y, 0)
    * ((electron (x, 1))ᴴ * electron (y, 1)) with hP
  have hXσ : X *ᵥ occupationKet (singleState σ) = occupationKet (singleState σ') := by
    have h : (Function.update σ y (1 : Fin 2)) x = (1 : Fin 2) := by
      rw [Function.update_of_ne hxy, hx]
    rw [hX, ← mulVec_mulVec, hop_mulVec_singleState, ite_eq_left hy, hop_mulVec_singleState,
      ite_eq_left h]
  -- `X = c†_{x↑} c†_{x↓} c_{y↓} c_{y↑}` up to the order of the factors
  have hreorder : (electron (x, 0))ᴴ * electron (x, 1) * ((electron (y, 1))ᴴ * electron (y, 0))
      = (electron (x, 0))ᴴ * (electron (x, 1) * (electron (y, 1))ᴴ) * electron (y, 0) := by
    simp only [Matrix.mul_assoc]
  have hconj : particleHole ε * X * (particleHole ε)ᴴ = ((ε x : ℂ) * ε y) • P := by
    have hs : ∀ z, particleHole ε * electron (z, 1) * (particleHole ε)ᴴ
        = (-((-1 : ℂ) ^ N * ε z)) • (electron (z, 1))ᴴ := particleHole_conj_down hε
    have hs' : ∀ z, particleHole ε * (electron (z, 1))ᴴ * (particleHole ε)ᴴ
        = (-((-1 : ℂ) ^ N * ε z)) • electron (z, 1) := fun z => by
      rw [particleHole_conj_create ε (z, 1) _ _ (hs z), conjTranspose_conjTranspose, star_neg,
        star_mul', star_pow, star_neg, star_one, Complex.star_def, Complex.conj_ofReal]
    have hu' : ∀ z, particleHole ε * (electron (z, 0))ᴴ * (particleHole ε)ᴴ
        = (-1 : ℂ) ^ N • (electron (z, 0))ᴴ := fun z => by
      rw [particleHole_conj_create ε (z, 0) _ _ (particleHole_conj_up ε z), star_pow, star_neg,
        star_one]
    have hsign : (-1 : ℂ) ^ N * (-((-1) ^ N * ε x)) * (-((-1) ^ N * ε y)) * (-1) ^ N
        = ε x * ε y := by
      have h1 : ((-1 : ℂ) ^ N) * (-1) ^ N = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      linear_combination ((ε x : ℂ) * ε y * ((-1) ^ N * (-1) ^ N + 1)) * h1
    have hcar : electron (x, 1) * (electron (y, 1))ᴴ
        = -((electron (y, 1))ᴴ * electron (x, 1)) := by
      rw [isAnticommuting_electron.annihilate_mul_create,
        ite_eq_right fun h => hxy (Prod.mk.inj h).1, zero_sub]
    have hP' : (electron (x, 0))ᴴ * electron (x, 1) * ((electron (y, 1))ᴴ * electron (y, 0))
        = (electron (x, 0))ᴴ * electron (x, 1) * (electron (y, 1))ᴴ * electron (y, 0) := by
      simp only [Matrix.mul_assoc]
    have himg : particleHole ε * X * (particleHole ε)ᴴ
        = ((ε x : ℂ) * ε y) • ((electron (x, 0))ᴴ * (electron (x, 1))ᴴ * electron (y, 1)
          * electron (y, 0)) := by
      rw [hX, hP']
      simp only [particleHole_conj_mul, hu', hs, hs', particleHole_conj_up, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      rw [← hsign]
      congr 1
      ring
    have hcomm : (electron (x, 1))ᴴ * electron (y, 1) * electron (y, 0)
        = electron (y, 0) * ((electron (x, 1))ᴴ * electron (y, 1)) := by
      have h := isAnticommuting_electron.bilinear_commutator_annihilate (x, 1) (y, 1) (y, 0)
      rw [ite_eq_right fun e => hxy (Prod.mk.inj e).1.symm, sub_eq_zero] at h
      exact h
    rw [himg, hP]
    refine congrArg _ ?_
    rw [Matrix.mul_assoc ((electron (x, 0))ᴴ * (electron (x, 1))ᴴ), Matrix.mul_assoc
      (electron (x, 0))ᴴ, ← Matrix.mul_assoc (electron (x, 1))ᴴ, hcomm]
    simp only [Matrix.mul_assoc]
  have hmem : y ∈ upSites σ ∧ x ∉ upSites σ := by
    rw [mem_upSites, mem_upSites, hx]
    exact ⟨hy, one_ne_zero⟩
  have hup : upSites σ' = insert x ((upSites σ).erase y) := by
    ext u
    rw [mem_insert, mem_erase, mem_upSites, mem_upSites, hσ']
    rcases eq_or_ne u x with rfl | hux
    · rw [Function.update_self]
      simp
    rw [Function.update_of_ne hux]
    rcases eq_or_ne u y with rfl | huy
    · rw [Function.update_self]
      simp [hux]
    rw [Function.update_of_ne huy]
    simp [hux, huy]
  have h : particleHole ε *ᵥ occupationKet (singleState σ')
      = (ε x * ε y * d σ : ℂ) • pairKet (upSites σ') := by
    rw [← hXσ, mulVec_mulVec, particleHole_intertwine, hconj, ← mulVec_mulVec, hd, smul_mulVec,
      mulVec_smul, hP, ← mulVec_mulVec, pairHop_pairKet hmem.1 hmem.2, hup, smul_smul]
  rw [hd] at h
  exact smul_left_injective ℂ (pairKet_ne_zero _) h

/-- **Lieb's theorem, the spin**: on a connected bipartite lattice with sublattices of equal size
and `U > 0`, the ground state with `N_↑ = N_↓ = N/2` is a spin singlet. -/
theorem lieb_repulsion_singlet {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm)
    (hb : IsBipartiteHopping t ε) (hG : (couplingGraph fun x y => t x y).Preconnected) {U : ℝ}
    (hU : 0 < U) (hN : N = 2 * n) (hA : (univ.filter fun x => ε x = 1).card = n)
    {E : ℝ} {ψ : ModeSet N → ℂ}
    (hE : IsLeastEnergy (hubbard t U)
      (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = n) E)
    (hψ : IsSupported (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = n) ψ)
    (hψE : hubbard t U *ᵥ ψ = (E : ℂ) • ψ) :
    electronSpinSq N *ᵥ ψ = 0 := by
  have hn : n ≤ N := by omega
  have hNn : N - n = n := by omega
  obtain ⟨E', φ, hE', hφ0, hφs, hφE, hun, -, W, hW, hWpos⟩ :=
    lieb_attraction ht hG (neg_lt_zero.2 hU) hn
  have h := repulsion_of_attraction ht hb hn U hE' hφ0 hφs hφE hun
  simp only [hNn] at h
  obtain ⟨hg, hg0, hgs, hgE, hgun⟩ := h
  set g := (particleHole ε)ᴴ *ᵥ φ with hgd
  have hEE : E = E' + U * n := by
    have h1 : ∀ (F F' : ℝ), IsLeastEnergy (hubbard t U)
        (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = n) F →
        IsLeastEnergy (hubbard t U)
          (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = n) F' → F ≤ F' := by
      intro F F' hF hF'
      obtain ⟨v, hv, hvs, hvE⟩ := hF'.exists_eigenvector
      have h := hF.le_quadForm v hvs
      rw [quadForm_of_mulVec_eq hvE] at h
      exact le_of_mul_le_mul_right h (sqNorm_pos hv)
    exact le_antisymm (h1 _ _ hE hg) (h1 _ _ hg hE)
  -- `ψ` is a multiple of `g`
  obtain ⟨c, rfl⟩ := hgun ψ hψ (hEE ▸ hψE)
  rw [mulVec_smul]
  suffices electronSpinSq N *ᵥ g = 0 by rw [this, smul_zero]
  -- the singlet of Lieb and Mattis
  set A := univ.filter fun x : Fin N => ε x = 1 with hAd
  have hAc : Aᶜ.card = A.card := by
    rw [card_compl, Fintype.card_fin, hA]
    omega
  set J : Fin N → Fin N → ℝ := fun x y => t x y ^ 2 with hJ
  have hGJ : couplingGraph J = couplingGraph fun x y => t x y := by
    ext x y
    simp [couplingGraph, hJ]
  obtain ⟨-, χ, -, hχS, hχpos, hχ0⟩ := liebMattis (n := 1) (J := J) (A := A)
    (fun x y _ => sq_nonneg _) (fun x y _ h => by
      have h' := hb.hop x y fun h0 => h (by simp [hJ, h0])
      simp only [hAd, mem_filter, mem_univ, true_and]
      rcases hb.sign x with hx | hx <;> rcases hb.sign y with hy | hy <;>
        first
          | (norm_num [hx, hy]; done)
          | (rw [hx, hy] at h'; norm_num at h')) (by rw [hGJ]; exact hG) hAc
  rw [hA, mul_one] at hχpos hχ0
  -- the phases of the particle-hole transformation
  have hdex : ∀ σ : Config fun _ : Fin N => Fin (1 + 1), ∃ d : ℂ, d ≠ 0 ∧
      particleHole ε *ᵥ occupationKet (singleState σ) = d • pairKet (upSites σ) := by
    intro σ
    obtain ⟨d, hd, h⟩ := exists_particleHole_ket hb.sign (singleState σ)
    obtain ⟨s, hs, h'⟩ := occupationKet_flipDown_singleState σ
    exact ⟨d * s, mul_ne_zero hd hs, by rw [h, h', smul_smul]⟩
  choose d hd0 hd using hdex
  -- the signs of Marshall
  set m : (Config fun _ : Fin N => Fin (1 + 1)) → ℂ :=
    fun σ => ∏ z, (-(ε z : ℂ)) ^ (σ z : ℕ) with hm
  have hε2 : ∀ z, (-(ε z : ℂ)) * -(ε z : ℂ) = 1 := fun z => by
    rcases hb.sign z with h | h <;> simp [h]
  have hmm : ∀ σ, m σ * m σ = 1 := fun σ => by
    rw [hm]
    dsimp only
    rw [← prod_mul_distrib]
    exact prod_eq_one fun z _ => by rw [← mul_pow, hε2, one_pow]
  have hmreal : ∀ σ, star (m σ) = m σ := fun σ => by
    simp [hm, star_prod]
  have hmarshall : ∀ σ, marshallSign A σ = m σ := by
    intro σ
    rw [marshallSign, ← prod_pow_eq_pow_sum, hm, hAd, prod_filter]
    refine prod_congr rfl fun z _ => ?_
    rcases hb.sign z with h | h
    · rw [ite_eq_left h, h, Complex.ofReal_one]
    · rw [ite_eq_right (by rw [h]; norm_num), h, Complex.ofReal_neg, Complex.ofReal_one,
        neg_neg, one_pow]
  have hdown : ∀ σ : Config fun _ : Fin N => Fin (1 + 1),
      sectorSum σ = (upSites σ)ᶜ.card := by
    intro σ
    have h : ∀ z, (σ z : ℕ) = if z ∈ (upSites σ)ᶜ then 1 else 0 := fun z => by
      simp only [mem_compl, mem_upSites]
      exact (by decide : ∀ a : Fin 2, (a : ℕ) = if ¬a = 0 then 1 else 0) (σ z)
    rw [sectorSum, sum_congr rfl fun z _ => h z, sum_boole, filter_univ_mem, Nat.cast_id]
  have hcard : ∀ σ : Config fun _ : Fin N => Fin (1 + 1),
      sectorSum σ = n ↔ (upSites σ).card = n := by
    intro σ
    rw [hdown, card_compl, Fintype.card_fin]
    have := card_le_univ (upSites σ)
    rw [Fintype.card_fin] at this
    omega
  -- `d σ m σ` is constant on the sector
  have hconst : ∀ (k : ℕ) (σ τ : Config fun _ : Fin N => Fin (1 + 1)),
      (upSites τ \ upSites σ).card = k → (upSites σ).card = (upSites τ).card →
      d σ * m σ = d τ * m τ := by
    intro k
    induction k with
    | zero =>
      intro σ τ hk hc
      have hsub : upSites τ ⊆ upSites σ := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hk)
      have he := eq_of_subset_of_card_le hsub hc.le
      have : σ = τ := funext fun z => by
        have hz : σ z = 0 ↔ τ z = 0 := by
          rw [← mem_upSites, ← mem_upSites, he]
        exact (by decide : ∀ a b : Fin 2, (a = 0 ↔ b = 0) → a = b) _ _ hz
      rw [this]
    | succ k ih =>
      intro σ τ hk hc
      obtain ⟨x, hx⟩ := card_pos.1 (by rw [hk]; exact k.succ_pos)
      have hk' : (upSites σ \ upSites τ).card = k + 1 := by rw [card_sdiff_comm hc, hk]
      obtain ⟨y, hy⟩ := card_pos.1 (by rw [hk']; exact k.succ_pos)
      rw [mem_sdiff] at hx hy
      have hσx : σ x = (1 : Fin 2) :=
        (by decide : ∀ a : Fin 2, ¬a = 0 → a = 1) _ fun h => hx.2 ((mem_upSites σ x).2 h)
      have hσy : σ y = (0 : Fin 2) := (mem_upSites σ y).1 hy.1
      have hxy : x ≠ y := fun h => hx.2 (h ▸ hy.1)
      set σ' := Function.update (Function.update σ y (1 : Fin 2)) x (0 : Fin 2) with hσ'
      have hup : upSites σ' = insert x ((upSites σ).erase y) := by
        ext u
        rw [mem_insert, mem_erase, mem_upSites, mem_upSites, hσ']
        rcases eq_or_ne u x with rfl | hux
        · rw [Function.update_self]
          simp
        rw [Function.update_of_ne hux]
        rcases eq_or_ne u y with rfl | huy
        · rw [Function.update_self]
          simp [hux]
        rw [Function.update_of_ne huy]
        simp [hux, huy]
      have hm' : m σ' = ε x * ε y * m σ := by
        have hsplit : ∀ f : Fin N → ℂ, ∏ z, f z = f x * (f y * ∏ z ∈ (univ.erase x).erase y, f z) :=
          fun f => by
            rw [mul_prod_erase _ f (mem_erase.2 ⟨hxy.symm, mem_univ _⟩),
              mul_prod_erase _ f (mem_univ _)]
        have hrest : ∏ z ∈ (univ.erase x).erase y, (-(ε z : ℂ)) ^ (σ' z : ℕ)
            = ∏ z ∈ (univ.erase x).erase y, (-(ε z : ℂ)) ^ (σ z : ℕ) := by
          refine prod_congr rfl fun z hz => ?_
          rw [mem_erase, mem_erase] at hz
          rw [hσ', Function.update_of_ne hz.2.1, Function.update_of_ne hz.1]
        have h1 : σ' x = (0 : Fin 2) := Function.update_self _ _ _
        have h2 : σ' y = (1 : Fin 2) := by
          rw [hσ', Function.update_of_ne hxy.symm, Function.update_self]
        rw [hm]
        dsimp only
        rw [hsplit, hsplit fun z => (-(ε z : ℂ)) ^ (σ z : ℕ), hrest, h1, h2, hσx, hσy]
        simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
        linear_combination ((ε y : ℂ) * ∏ z ∈ (univ.erase x).erase y, (-(ε z : ℂ)) ^ (σ z : ℕ))
          * hε2 x
      have hstep : d σ' * m σ' = d σ * m σ := by
        have h := phase_exchange hb.sign hd hσx hσy
        rw [← hσ'] at h
        rw [h, hm']
        have h1 : ((ε x : ℂ) * ε y) * (ε x * ε y) = 1 := by
          have := congrArg₂ (· * ·) (hε2 x) (hε2 y)
          simp only [neg_mul_neg, mul_one] at this
          rw [mul_mul_mul_comm]
          exact this
        linear_combination (d σ * m σ) * h1
      rw [← hstep]
      refine ih σ' τ ?_ ?_
      · have he : upSites τ \ upSites σ' = (upSites τ \ upSites σ).erase x := by
          ext u
          rw [hup, mem_sdiff, mem_insert, mem_erase, mem_erase, mem_sdiff]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨fun h => h2 (Or.inl h), h1, fun h => h2 (Or.inr ⟨fun e => ?_, h⟩)⟩
            exact hy.2 (e ▸ h1)
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h2, fun h => h.elim h1 fun h => h3 h.2⟩
        rw [he, card_erase_of_mem (mem_sdiff.2 hx), hk, Nat.add_sub_cancel]
      · rw [hup, card_insert_of_notMem fun h => hx.2 (mem_of_mem_erase h),
          card_erase_add_one hy.1, hc]
  -- the overlap
  set f := spinEmbedding N *ᵥ χ with hf
  have hfS : electronSpinSq N *ᵥ f = 0 := by
    rw [hf, mulVec_mulVec, electronSpinSq_mul_spinEmbedding, ← mulVec_mulVec, hχS, mulVec_zero]
  have hVf : particleHole ε *ᵥ f = ∑ σ, (χ σ * d σ) • pairKet (upSites σ) := by
    have hfs : f = ∑ σ, χ σ • occupationKet (singleState σ) := by
      have hχs : χ = ∑ σ, χ σ • ket σ := by
        funext τ
        simp [ket, Finset.sum_apply, Pi.single_apply]
      rw [hf]
      conv_lhs => rw [hχs]
      simp only [mulVec_sum, mulVec_smul, spinEmbedding_mulVec_ket]
    rw [hfs]
    simp only [mulVec_sum, mulVec_smul, hd, smul_smul]
  refine mulVec_eq_zero_of_unique_of_overlap isHermitian_electronSpinSq
    (preservesSupport_electronSpinSq fun a b => a = n ∧ b = n)
    (commute_hubbard_electronSpinSq t U) hgs hgE hgun hfS ?_
  have hoverlap : star f ⬝ᵥ g = ∑ σ, star (χ σ * d σ) * W (upSites σ) (upSites σ) := by
    have h : star f ⬝ᵥ g = star (particleHole ε *ᵥ f) ⬝ᵥ φ := by
      rw [hgd, dotProduct_mulVec, star_mulVec (particleHole ε)]
    rw [h, hVf, hW, star_sum, sum_dotProduct]
    refine sum_congr rfl fun σ _ => ?_
    rw [star_smul, smul_dotProduct, star_pairKet_dotProduct, smul_eq_mul]
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ : Config fun _ : Fin N => Fin (1 + 1), (upSites σ).card = n := by
    refine ⟨fun z => if z ∈ A then (0 : Fin 2) else (1 : Fin 2), ?_⟩
    rw [← hA]
    refine congrArg card (Finset.ext fun z => ?_)
    rw [mem_upSites]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false one_ne_zero h
  -- every term is a positive multiple of the same number
  have hterm : ∀ σ, star (χ σ * d σ) * W (upSites σ) (upSites σ)
      = star (d σ₀ * m σ₀) * ((m σ * χ σ) * W (upSites σ) (upSites σ)) := by
    intro σ
    by_cases hσ : sectorSum σ = n
    swap
    · rw [hχ0 σ hσ]
      simp
    have hr : star (m σ * χ σ) = m σ * χ σ := by
      have h := hχpos σ hσ
      rw [hmarshall] at h
      exact (IsSelfAdjoint.of_nonneg h.le).star_eq
    have hc := hconst _ σ₀ σ rfl (by rw [hσ₀, (hcard σ).1 hσ])
    rw [← mul_assoc]
    refine congrArg (· * _) ?_
    rw [hc, ← hr]
    simp only [star_mul', hmreal]
    linear_combination (-(star (χ σ) * star (d σ))) * hmm σ
  rw [hoverlap, sum_congr rfl fun σ _ => hterm σ, ← mul_sum]
  refine mul_ne_zero (star_ne_zero.2 (mul_ne_zero (hd0 _) fun h => ?_)) (ne_of_gt ?_)
  · have := hmm σ₀
    rw [h, mul_zero] at this
    exact zero_ne_one this
  have hpos : ∀ σ, sectorSum σ = n → 0 < (m σ * χ σ) * W (upSites σ) (upSites σ) := by
    intro σ hσ
    have h := hχpos σ hσ
    rw [hmarshall] at h
    exact mul_pos h (hWpos _ ((hcard σ).1 hσ))
  refine sum_pos' (fun σ _ => ?_) ⟨σ₀, mem_univ _, hpos σ₀ ((hcard σ₀).2 hσ₀)⟩
  by_cases hσ : sectorSum σ = n
  · exact (hpos σ hσ).le
  · rw [hχ0 σ hσ, mul_zero, zero_mul]

end PhysicsMath.CondensedMatter.HubbardModel

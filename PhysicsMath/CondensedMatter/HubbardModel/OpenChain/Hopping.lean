module

public import PhysicsMath.CondensedMatter.HubbardModel.PairRepresentation
public import PhysicsMath.CondensedMatter.HubbardModel.Symmetry

/-!
# Hopping between neighbouring sites of an open chain

With all up electrons ordered before all down electrons, and the sites in their order, an electron
that hops to a neighbouring site passes no other electron of its spin. So after the basis states
have been multiplied by signs, the matrix elements of the hopping term of an open chain are all
of one sign, and hops connect all basis states with the same numbers of electrons.

## Physical assumptions
Those of `HubbardModel/Basic.lean`.

## Main definitions
- `IsOpenChain t lo`: `t` couples neighbouring sites of the chain of the sites `x ≥ lo`
- `chainSign η S`: the sign of the basis state `S`
- `HopStep lo S T`: one electron of `T` hops to a neighbouring empty site

## Main results
- `hop_mulVec_occupationKet`: the sign of a hop
- `IsOpenChain.exists_siteSign`: signs of the orbitals that make all hopping amplitudes positive
- `chainSign_kinetic_nonpos`, `chainSign_kinetic_neg`
- `reflTransGen_hopStep`: hops connect the basis states

## References
- E. H. Lieb, D. C. Mattis, *Theory of Ferromagnetism and the Ordering of Electronic Energy
  Levels*, Phys. Rev. 125, 164 (1962)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics

variable {N lo : ℕ}

/-! ### The chain -/

/-- `t` is the hopping matrix of an open chain on the sites `x ≥ lo`: the neighbours are coupled,
and no other two sites are. The diagonal entries, energies of the sites, are arbitrary. -/
structure IsOpenChain (t : Matrix (Fin N) (Fin N) ℝ) (lo : ℕ) : Prop where
  /-- The amplitudes are symmetric. -/
  symm : t.IsSymm
  /-- Neighbouring sites of the chain are coupled. -/
  neighbour : ∀ x y : Fin N, lo ≤ x.val → y.val = x.val + 1 → t x y ≠ 0
  /-- Only neighbouring sites of the chain are coupled. -/
  zero : ∀ x y : Fin N, x ≠ y →
    ¬(lo ≤ x.val ∧ lo ≤ y.val ∧ (y.val = x.val + 1 ∨ x.val = y.val + 1)) → t x y = 0

/-- The sites `x` and `y` of the chain on the sites `≥ lo` are neighbours. -/
def IsChainBond (lo : ℕ) (x y : Fin N) : Prop :=
  lo ≤ x.val ∧ lo ≤ y.val ∧ (y.val = x.val + 1 ∨ x.val = y.val + 1)

theorem IsChainBond.ne {x y : Fin N} (h : IsChainBond lo x y) : x ≠ y := fun e => by
  have := h.2.2
  rw [e] at this
  omega

theorem IsChainBond.symm {x y : Fin N} (h : IsChainBond lo x y) : IsChainBond lo y x :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-! ### The signs -/

/-- The sign of the basis state `S`: that of the ordering with all up electrons first, times the
signs `η` of the occupied orbitals. -/
def chainSign (η : Fin N → ℝ) (S : ModeSet N) : ℝ :=
  (exchangeSign (spinSet S 0) (spinSet S 1)).re * ∏ j ∈ S, η (finProdFinEquiv.symm j).1

theorem ofReal_re_exchangeSign (α β : Finset (Fin N)) :
    ((exchangeSign α β).re : ℂ) = exchangeSign α β :=
  Complex.conj_eq_iff_re.1 (star_exchangeSign α β)

theorem chainSign_mul_self {η : Fin N → ℝ} (hη : ∀ x, η x * η x = 1) (S : ModeSet N) :
    chainSign η S * chainSign η S = 1 := by
  have h1 : (exchangeSign (spinSet S 0) (spinSet S 1)).re
      * (exchangeSign (spinSet S 0) (spinSet S 1)).re = 1 := by
    have h := exchangeSign_mul_self (spinSet S 0) (spinSet S 1)
    rw [← ofReal_re_exchangeSign] at h
    exact_mod_cast h
  rw [chainSign, mul_mul_mul_comm, h1, one_mul, ← prod_mul_distrib]
  exact prod_eq_one fun j _ => hη _

/-! ### The sign of a hop -/

private theorem annihilate_hop_single {x y : Fin N} (h : IsChainBond lo x y)
    (α : Finset (Fin N)) :
    ((annihilate x)ᴴ * annihilate y) *ᵥ Pi.single α 1
      = if y ∈ α ∧ x ∉ α then Pi.single (insert x (α.erase y)) 1 else 0 := by
  have hxy := h.ne
  rw [← mulVec_mulVec, annihilate_mulVec_single]
  by_cases hy : y ∈ α
  swap
  · rw [ite_eq_right hy, mulVec_zero, ite_eq_right fun h' => hy h'.1]
  rw [ite_eq_left hy, mulVec_smul, conjTranspose_annihilate_mulVec_single]
  have hx' : x ∈ α.erase y ↔ x ∈ α := by simp [hxy]
  by_cases hx : x ∈ α
  · rw [ite_eq_left (hx'.2 hx), smul_zero, ite_eq_right fun h' => h'.2 hx]
  rw [ite_eq_right (mt hx'.1 hx), ite_eq_left ⟨hy, hx⟩, smul_smul]
  have hs : jwSign x (α.erase y) = jwSign y α := by
    refine congrArg ((-1 : ℂ) ^ ·) (congrArg card (Finset.ext fun z => ?_))
    have hz : z ∈ α → z ≠ x := fun hz e => hx (e ▸ hz)
    simp only [mem_filter, mem_erase, Fin.lt_def, ne_eq, Fin.ext_iff] at hz ⊢
    have := h.2.2
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h2, by have := hz h2; omega⟩
    · rintro ⟨h1, h2⟩
      have := hz h1
      exact ⟨⟨by omega, h1⟩, by omega⟩
  rw [hs, jwSign_mul_self, one_smul]

private theorem mul_single_of_mulVec {A : PairState N} {α α' : Finset (Fin N)}
    (h : A *ᵥ Pi.single α 1 = Pi.single α' 1) (β : Finset (Fin N)) :
    A * Matrix.single α β 1 = Matrix.single α' β 1 := by
  ext γ δ
  rcases eq_or_ne δ β with rfl | hδ
  · rw [mul_single_apply_same, mul_one]
    have := congrFun h γ
    rw [mulVec_single_one, col_apply] at this
    rw [this, Matrix.single_apply, Pi.single_apply]
    simp [eq_comm]
  · rw [mul_single_apply_of_ne _ _ _ _ _ hδ, Matrix.single_apply_of_col_ne _ _ hδ.symm]

private theorem ofPairs_single (α β : Finset (Fin N)) :
    ofPairs (Matrix.single α β 1) = exchangeSign α β • occupationKet (pairSet α β) := by
  funext S
  rw [ofPairs_apply, Pi.smul_apply, occupationKet, Pi.single_apply, smul_eq_mul,
    Matrix.single_apply]
  have h : S = pairSet α β ↔ α = spinSet S 0 ∧ β = spinSet S 1 := by
    constructor
    · rintro rfl
      exact ⟨(spinSet_pairSet_zero α β).symm, (spinSet_pairSet_one α β).symm⟩
    · rintro ⟨rfl, rfl⟩
      exact (pairSet_spinSet S).symm
  simp only [h]
  split_ifs with h1
  · rw [h1.1, h1.2]
  · rw [mul_zero, mul_zero]

private theorem occupationKet_eq_ofPairs (T : ModeSet N) :
    occupationKet T = exchangeSign (spinSet T 0) (spinSet T 1)
      • ofPairs (Matrix.single (spinSet T 0) (spinSet T 1) 1) := by
  rw [ofPairs_single, smul_smul, exchangeSign_mul_self, one_smul, pairSet_spinSet]

/-- The basis state after the electron of spin `σ` at `y` has moved to `x`. -/
def hopSet (x y : Fin N) (σ : Fin 2) (T : ModeSet N) : ModeSet N :=
  insert (mode (x, σ)) (T.erase (mode (y, σ)))

private theorem spinSet_hopSet_same (x y : Fin N) (σ : Fin 2) (T : ModeSet N) :
    spinSet (hopSet x y σ T) σ = insert x ((spinSet T σ).erase y) := by
  ext z
  simp [hopSet, finProdFinEquiv.injective.eq_iff]

private theorem spinSet_hopSet_ne (x y : Fin N) {σ τ : Fin 2} (h : τ ≠ σ) (T : ModeSet N) :
    spinSet (hopSet x y σ T) τ = spinSet T τ := by
  ext z
  simp [hopSet, finProdFinEquiv.injective.eq_iff, h]

/-- **A hop to a neighbouring site has no sign** in the ordering with all up electrons first. -/
theorem hop_mulVec_occupationKet {x y : Fin N} (h : IsChainBond lo x y) (σ : Fin 2)
    (T : ModeSet N) :
    ((electron (x, σ))ᴴ * electron (y, σ)) *ᵥ occupationKet T
      = if mode (y, σ) ∈ T ∧ mode (x, σ) ∉ T then
          (exchangeSign (spinSet T 0) (spinSet T 1)
            * exchangeSign (spinSet (hopSet x y σ T) 0) (spinSet (hopSet x y σ T) 1))
            • occupationKet (hopSet x y σ T)
        else 0 := by
  set α := spinSet T 0 with hα
  set β := spinSet T 1 with hβ
  rw [occupationKet_eq_ofPairs T, ← hα, ← hβ, mulVec_smul]
  have h01 : σ = 0 ∨ σ = 1 := by
    revert σ
    decide
  rcases h01 with rfl | rfl
  · have hc : mode (y, 0) ∈ T ∧ mode (x, 0) ∉ T ↔ y ∈ α ∧ x ∉ α := by
      rw [hα, mem_spinSet, mem_spinSet]
    rw [hop_zero_mulVec_ofPairs]
    by_cases hyx : y ∈ α ∧ x ∉ α
    · have hs := annihilate_hop_single h α
      rw [ite_eq_left hyx] at hs
      have e : pairSet (insert x (α.erase y)) β = hopSet x y 0 T := by
        rw [← pairSet_spinSet (hopSet x y 0 T), spinSet_hopSet_same,
          spinSet_hopSet_ne x y (show (1 : Fin 2) ≠ 0 by decide)]
      rw [ite_eq_left (hc.2 hyx), mul_single_of_mulVec hs, ofPairs_single, smul_smul, e,
        spinSet_hopSet_same, spinSet_hopSet_ne x y (show (1 : Fin 2) ≠ 0 by decide)]
    · have hs := annihilate_hop_single h α
      rw [ite_eq_right hyx] at hs
      have h0 : (annihilate x)ᴴ * annihilate y * Matrix.single α β 1 = 0 := by
        ext γ δ
        rcases eq_or_ne δ β with rfl | hδ
        · rw [mul_single_apply_same, mul_one]
          have := congrFun hs γ
          rwa [mulVec_single_one, col_apply] at this
        · rw [mul_single_apply_of_ne _ _ _ _ _ hδ, Matrix.zero_apply]
      rw [ite_eq_right (mt hc.1 hyx), h0, map_zero, smul_zero]
  · have hc : mode (y, 1) ∈ T ∧ mode (x, 1) ∉ T ↔ y ∈ β ∧ x ∉ β := by
      rw [hβ, mem_spinSet, mem_spinSet]
    rw [hop_one_mulVec_ofPairs]
    by_cases hyx : y ∈ β ∧ x ∉ β
    · have hs := annihilate_hop_single h β
      rw [ite_eq_left hyx] at hs
      have h1 : Matrix.single α β 1 * ((annihilate x)ᴴ * annihilate y)ᵀ
          = Matrix.single α (insert x (β.erase y)) (1 : ℂ) := by
        rw [← transpose_transpose (Matrix.single α β (1 : ℂ)), ← transpose_mul, transpose_single,
          mul_single_of_mulVec hs, transpose_single]
      have e : pairSet α (insert x (β.erase y)) = hopSet x y 1 T := by
        rw [← pairSet_spinSet (hopSet x y 1 T), spinSet_hopSet_same,
          spinSet_hopSet_ne x y (show (0 : Fin 2) ≠ 1 by decide)]
      rw [ite_eq_left (hc.2 hyx), h1, ofPairs_single, smul_smul, e, spinSet_hopSet_same,
        spinSet_hopSet_ne x y (show (0 : Fin 2) ≠ 1 by decide)]
    · have hs := annihilate_hop_single h β
      rw [ite_eq_right hyx] at hs
      have h0 : Matrix.single α β 1 * ((annihilate x)ᴴ * annihilate y)ᵀ = 0 := by
        have h2 : (annihilate x)ᴴ * annihilate y * Matrix.single β α 1 = 0 := by
          ext γ δ
          rcases eq_or_ne δ α with rfl | hδ
          · rw [mul_single_apply_same, mul_one]
            have := congrFun hs γ
            rwa [mulVec_single_one, col_apply] at this
          · rw [mul_single_apply_of_ne _ _ _ _ _ hδ, Matrix.zero_apply]
        rw [← transpose_transpose (Matrix.single α β (1 : ℂ)), ← transpose_mul, transpose_single,
          h2, transpose_zero]
      rw [ite_eq_right (mt hc.1 hyx), h0, map_zero, smul_zero]

/-! ### The signs of the orbitals -/

/-- There are signs `η x` of the orbitals with `t x y η x η y > 0` on every bond, so the signs of
the hopping amplitudes of an open chain do not matter. -/
theorem IsOpenChain.exists_siteSign {t : Matrix (Fin N) (Fin N) ℝ} (ht : IsOpenChain t lo) :
    ∃ η : Fin N → ℝ, (∀ x, η x * η x = 1) ∧
      ∀ x y, IsChainBond lo x y → 0 < t x y * (η x * η y) := by
  set τ : ℕ → ℝ := fun i =>
    if h : i + 1 < N then (if 0 < t ⟨i, by omega⟩ ⟨i + 1, h⟩ then 1 else -1) else 1 with hτ
  have hτ2 : ∀ i, τ i * τ i = 1 := fun i => by
    rw [hτ]
    dsimp only
    split_ifs <;> norm_num
  set η : ℕ → ℝ := fun n => ∏ i ∈ range n, τ i with hη
  have hη2 : ∀ n, η n * η n = 1 := fun n => by
    rw [hη]
    dsimp only
    rw [← prod_mul_distrib]
    exact prod_eq_one fun i _ => hτ2 i
  refine ⟨fun x => η x.val, fun x => hη2 _, fun x y h => ?_⟩
  have up : ∀ x y : Fin N, lo ≤ x.val → y.val = x.val + 1 →
      0 < t x y * (η x.val * η y.val) := by
    intro x y hx hy
    have hb : x.val + 1 < N := hy ▸ y.2
    have e : η x.val * η y.val = τ x.val := by
      have h1 : η y.val = η x.val * τ x.val := by rw [hy, hη]; exact prod_range_succ _ _
      rw [h1, ← mul_assoc, hη2, one_mul]
    have hne := ht.neighbour x y hx hy
    have hy' : y = ⟨x.val + 1, hb⟩ := Fin.ext hy
    rw [e, hτ]
    dsimp only
    rw [dite_eq_left hb, Fin.eta, ← hy']
    split_ifs with hpos
    · rwa [mul_one]
    · rw [mul_neg_one]
      exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) hne)
  rcases h.2.2 with h1 | h1
  · exact up x y h.1 h1
  · rw [ht.symm.apply y x, mul_comm (η x.val)]
    exact up y x h.2.1 h1

/-! ### The hopping term -/

/-- One electron of `T` hops to an empty neighbouring site, which gives `S`. -/
def HopStep (lo : ℕ) (S T : ModeSet N) : Prop :=
  ∃ x y σ, IsChainBond lo x y ∧ mode (y, σ) ∈ T ∧ mode (x, σ) ∉ T ∧ S = hopSet x y σ T

private theorem chainSign_hop {η : Fin N → ℝ} (hη : ∀ x, η x * η x = 1) {x y : Fin N} {σ : Fin 2}
    {T : ModeSet N} (hy : mode (y, σ) ∈ T) (hx : mode (x, σ) ∉ T) :
    chainSign η (hopSet x y σ T) * (exchangeSign (spinSet T 0) (spinSet T 1)
        * exchangeSign (spinSet (hopSet x y σ T) 0) (spinSet (hopSet x y σ T) 1)).re
      * chainSign η T = η x * η y := by
  have hx' : mode (x, σ) ∉ T.erase (mode (y, σ)) := fun h' => hx (mem_of_mem_erase h')
  have hmode : ∀ z : Fin N, (finProdFinEquiv.symm (mode (z, σ))).1 = z := fun z => by
    rw [mode, Equiv.symm_apply_apply]
  have hprod : (∏ j ∈ hopSet x y σ T, η (finProdFinEquiv.symm j).1)
      * ∏ j ∈ T, η (finProdFinEquiv.symm j).1 = η x * η y := by
    rw [hopSet, prod_insert hx', ← mul_prod_erase T _ hy, hmode, hmode]
    set c := ∏ j ∈ T.erase (mode (y, σ)), η (finProdFinEquiv.symm j).1 with hc
    have hc2 : c * c = 1 := by
      rw [hc, ← prod_mul_distrib]
      exact prod_eq_one fun j _ => hη _
    linear_combination (η x * η y) * hc2
  have he : ∀ α β : Finset (Fin N), (exchangeSign α β).re * (exchangeSign α β).re = 1 := by
    intro α β
    have h := exchangeSign_mul_self α β
    rw [← ofReal_re_exchangeSign] at h
    exact_mod_cast h
  rw [← ofReal_re_exchangeSign (spinSet T 0),
    ← ofReal_re_exchangeSign (spinSet (hopSet x y σ T) 0), ← Complex.ofReal_mul,
    Complex.ofReal_re, chainSign, chainSign]
  set e := (exchangeSign (spinSet T 0) (spinSet T 1)).re with hee
  set e' := (exchangeSign (spinSet (hopSet x y σ T) 0) (spinSet (hopSet x y σ T) 1)).re with hee'
  have h1 : e * e = 1 := he _ _
  have h2 : e' * e' = 1 := he _ _
  linear_combination hprod
    + ((∏ j ∈ hopSet x y σ T, η (finProdFinEquiv.symm j).1)
        * ∏ j ∈ T, η (finProdFinEquiv.symm j).1) * (h1 * e' * e' + h2)

private theorem hop_apply {x y : Fin N} (h : IsChainBond lo x y) (σ : Fin 2) (S T : ModeSet N) :
    ((electron (x, σ))ᴴ * electron (y, σ)) S T
      = if mode (y, σ) ∈ T ∧ mode (x, σ) ∉ T ∧ S = hopSet x y σ T then
          exchangeSign (spinSet T 0) (spinSet T 1)
            * exchangeSign (spinSet (hopSet x y σ T) 0) (spinSet (hopSet x y σ T) 1)
        else 0 := by
  have h1 := congrFun (hop_mulVec_occupationKet h σ T) S
  rw [occupationKet, mulVec_single_one, col_apply] at h1
  rw [h1]
  by_cases h2 : mode (y, σ) ∈ T ∧ mode (x, σ) ∉ T
  swap
  · rw [ite_eq_right h2, ite_eq_right fun h' => h2 ⟨h'.1, h'.2.1⟩, Pi.zero_apply]
  rw [ite_eq_left h2, Pi.smul_apply, occupationKet, smul_eq_mul]
  by_cases h3 : S = hopSet x y σ T
  · rw [ite_eq_left ⟨h2.1, h2.2, h3⟩, h3, Pi.single_eq_same, mul_one]
  · rw [ite_eq_right fun h' => h3 h'.2.2, Pi.single_eq_of_ne h3, mul_zero]

variable {t : Matrix (Fin N) (Fin N) ℝ} {η : Fin N → ℝ}

/-- One term of the hopping term, after the change of signs, between different states. -/
private theorem chainSign_term_nonneg (ht : IsOpenChain t lo) (hη : ∀ x, η x * η x = 1)
    (hpos : ∀ x y, IsChainBond lo x y → 0 < t x y * (η x * η y)) {S T : ModeSet N} (hST : S ≠ T)
    (x y : Fin N) (σ : Fin 2) :
    0 ≤ (chainSign η S : ℂ) * ((t x y : ℂ) * ((electron (x, σ))ᴴ * electron (y, σ)) S T)
      * chainSign η T := by
  by_cases hxy : x = y
  · subst hxy
    rw [← density, density_eq_diagonal, diagonal_apply_ne _ hST]
    simp
  by_cases hb : IsChainBond lo x y
  swap
  · rw [ht.zero x y hxy hb]
    simp
  rw [hop_apply hb]
  split_ifs with h
  swap
  · simp
  obtain ⟨hy, hx, rfl⟩ := h
  have h1 := chainSign_hop hη hy hx
  have hre : ((exchangeSign (spinSet T 0) (spinSet T 1)
      * exchangeSign (spinSet (hopSet x y σ T) 0) (spinSet (hopSet x y σ T) 1)).re : ℂ)
      = exchangeSign (spinSet T 0) (spinSet T 1)
        * exchangeSign (spinSet (hopSet x y σ T) 0) (spinSet (hopSet x y σ T) 1) :=
    Complex.conj_eq_iff_re.1 (by rw [map_mul, ← Complex.star_def, star_exchangeSign,
      star_exchangeSign])
  have h2 : 0 ≤ t x y * (chainSign η (hopSet x y σ T) * (exchangeSign (spinSet T 0) (spinSet T 1)
      * exchangeSign (spinSet (hopSet x y σ T) 0) (spinSet (hopSet x y σ T) 1)).re
        * chainSign η T) := h1 ▸ (hpos x y hb).le
  refine le_of_le_of_eq (Complex.zero_le_real.2 h2) ?_
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, hre]
  ring

private theorem chainSign_kinetic_eq (S T : ModeSet N) :
    (chainSign η S : ℂ) * kinetic t S T * chainSign η T
      = -∑ x, ∑ y, ∑ σ, (chainSign η S : ℂ)
        * ((t x y : ℂ) * ((electron (x, σ))ᴴ * electron (y, σ)) S T) * chainSign η T := by
  rw [kinetic_eq_sum, Matrix.neg_apply, mul_neg, neg_mul]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_sum, sum_mul]

/-- **After the change of signs no off-diagonal element of the hopping term is positive.** -/
theorem chainSign_kinetic_nonpos (ht : IsOpenChain t lo) (hη : ∀ x, η x * η x = 1)
    (hpos : ∀ x y, IsChainBond lo x y → 0 < t x y * (η x * η y)) {S T : ModeSet N}
    (hST : S ≠ T) : (chainSign η S : ℂ) * kinetic t S T * chainSign η T ≤ 0 := by
  rw [chainSign_kinetic_eq, neg_nonpos]
  exact sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun σ _ =>
    chainSign_term_nonneg ht hη hpos hST x y σ

/-- The matrix element of a hop is negative after the change of signs. -/
theorem chainSign_kinetic_neg (ht : IsOpenChain t lo) (hη : ∀ x, η x * η x = 1)
    (hpos : ∀ x y, IsChainBond lo x y → 0 < t x y * (η x * η y)) {S T : ModeSet N}
    (h : HopStep lo S T) : (chainSign η S : ℂ) * kinetic t S T * chainSign η T < 0 := by
  obtain ⟨x, y, σ, hb, hy, hx, rfl⟩ := h
  have hST : hopSet x y σ T ≠ T := fun e => hx (e ▸ mem_insert_self _ _)
  have hnn := chainSign_term_nonneg ht hη hpos hST
  have h0 : 0 < (chainSign η (hopSet x y σ T) : ℂ)
      * ((t x y : ℂ) * ((electron (x, σ))ᴴ * electron (y, σ)) (hopSet x y σ T) T)
      * chainSign η T := by
    refine lt_of_le_of_ne (hnn x y σ) (Ne.symm ?_)
    have h1 : ∀ R : ModeSet N, (chainSign η R : ℂ) ≠ 0 := fun R =>
      Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul_eq_one (chainSign_mul_self hη R))
    have h2 : t x y ≠ 0 := left_ne_zero_of_mul (hpos x y hb).ne'
    refine mul_ne_zero (mul_ne_zero (h1 _) (mul_ne_zero (Complex.ofReal_ne_zero.2 h2) ?_)) (h1 _)
    rw [hop_apply hb, ite_eq_left ⟨hy, hx, rfl⟩]
    exact mul_ne_zero (exchangeSign_ne_zero _ _) (exchangeSign_ne_zero _ _)
  rw [chainSign_kinetic_eq, neg_neg_iff_pos]
  refine sum_pos' (fun x _ => sum_nonneg fun y _ => sum_nonneg fun σ _ => hnn x y σ)
    ⟨x, mem_univ x, sum_pos' (fun y _ => sum_nonneg fun σ _ => hnn x y σ)
      ⟨y, mem_univ y, sum_pos' (fun σ _ => hnn x y σ) ⟨σ, mem_univ σ, h0⟩⟩⟩

/-- A nonzero element of the hopping term between different states is a hop along a bond. -/
theorem hopStep_of_kinetic_ne_zero (ht : IsOpenChain t lo) {S T : ModeSet N} (hST : S ≠ T)
    (h : kinetic t S T ≠ 0) : HopStep lo S T := by
  rw [kinetic_eq_sum, Matrix.neg_apply, neg_ne_zero] at h
  simp only [Matrix.sum_apply, Matrix.smul_apply] at h
  obtain ⟨x, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨y, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨σ, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases hxy : x = y
  · subst hxy
    rw [← density, density_eq_diagonal, diagonal_apply_ne _ hST, smul_zero] at h
    exact absurd rfl h
  by_cases hb : IsChainBond lo x y
  swap
  · rw [ht.zero x y hxy hb, Complex.ofReal_zero, zero_smul] at h
    exact absurd rfl h
  rw [hop_apply hb] at h
  split_ifs at h with h1
  · exact ⟨x, y, σ, hb, h1⟩
  · rw [smul_zero] at h
    exact absurd rfl h

/-- A hop changes neither the numbers of electrons of each spin nor the occupations of the sites
below `lo`. -/
theorem HopStep.spinSet {S T : ModeSet N} (h : HopStep lo S T) (τ : Fin 2) :
    (spinSet S τ).card = (spinSet T τ).card
      ∧ ∀ z : Fin N, z.val < lo → (z ∈ spinSet S τ ↔ z ∈ spinSet T τ) := by
  obtain ⟨x, y, σ, hb, hy, hx, rfl⟩ := h
  by_cases hτ : τ = σ
  swap
  · rw [spinSet_hopSet_ne x y hτ]
    exact ⟨rfl, fun _ _ => Iff.rfl⟩
  subst hτ
  rw [spinSet_hopSet_same]
  have hy' : y ∈ HubbardModel.spinSet T τ := mem_spinSet.2 hy
  have hx' : x ∉ (HubbardModel.spinSet T τ).erase y := fun h' =>
    hx (mem_spinSet.1 (mem_of_mem_erase h'))
  refine ⟨by rw [card_insert_of_notMem hx', card_erase_add_one hy'], fun z hz => ?_⟩
  have h1 : z ≠ x := fun e => absurd hb.1 (by rw [← e]; omega)
  have h2 : z ≠ y := fun e => absurd hb.2.1 (by rw [← e]; omega)
  simp [h1, h2]

theorem HopStep.symm {S T : ModeSet N} (h : HopStep lo S T) : HopStep lo T S := by
  obtain ⟨x, y, σ, hb, hy, hx, rfl⟩ := h
  have hne : mode (x, σ) ≠ mode (y, σ) := fun e => hx (e ▸ hy)
  refine ⟨y, x, σ, hb.symm, mem_insert_self _ _, ?_, ?_⟩
  · rw [hopSet, mem_insert, mem_erase]
    rintro (h | ⟨h, -⟩)
    · exact hne h.symm
    · exact h rfl
  · have hx' : mode (x, σ) ∉ T.erase (mode (y, σ)) := fun h' => hx (mem_of_mem_erase h')
    rw [hopSet, hopSet, erase_insert hx', insert_erase hy]

/-! ### Connectivity -/

/-- Every electron of the chain has its left neighbour occupied by the same spin. -/
private def IsCompressed (lo : ℕ) (S : ModeSet N) : Prop :=
  ∀ (x y : Fin N) (σ : Fin 2), lo ≤ x.val → y.val = x.val + 1 → mode (y, σ) ∈ S →
    mode (x, σ) ∈ S

private theorem exists_compressed (S : ModeSet N) :
    ∃ C, Relation.ReflTransGen (HopStep lo) S C ∧ IsCompressed lo C := by
  induction h : ∑ j ∈ S, (finProdFinEquiv.symm j).1.val using Nat.strong_induction_on
    generalizing S with
  | _ k ih =>
    by_cases hc : IsCompressed lo S
    · exact ⟨S, .refl, hc⟩
    simp only [IsCompressed, not_forall] at hc
    obtain ⟨x, y, σ, hx, hxy, hy, hxS⟩ := hc
    have hb : IsChainBond lo x y := ⟨hx, by omega, Or.inl hxy⟩
    have hstep : HopStep lo (hopSet x y σ S) S := ⟨x, y, σ, hb, hy, hxS, rfl⟩
    have hx' : mode (x, σ) ∉ S.erase (mode (y, σ)) := fun h' => hxS (mem_of_mem_erase h')
    have hmode : ∀ z : Fin N, (finProdFinEquiv.symm (mode (z, σ))).1 = z := fun z => by
      rw [mode, Equiv.symm_apply_apply]
    have hlt : ∑ j ∈ hopSet x y σ S, (finProdFinEquiv.symm j).1.val < k := by
      rw [← h, hopSet, sum_insert hx', ← add_sum_erase S _ hy, hmode, hmode]
      omega
    obtain ⟨C, hC, hCc⟩ := ih _ hlt (hopSet x y σ S) rfl
    exact ⟨C, hC.head hstep.symm, hCc⟩

/-- A compressed state has the electrons of the chain at its first sites. -/
private theorem IsCompressed.mem_of_le {S : ModeSet N} (h : IsCompressed lo S) {σ : Fin 2}
    {x y : Fin N} (hx : lo ≤ x.val) (hxy : x.val ≤ y.val) (hy : y ∈ spinSet S σ) :
    x ∈ spinSet S σ := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hxy
  induction k generalizing y with
  | zero => rwa [show x = y from Fin.ext (by omega)]
  | succ k ih =>
    have hz : x.val + k < N := by omega
    refine ih (y := ⟨x.val + k, hz⟩) (Nat.le_add_right _ _) ?_ rfl
    exact mem_spinSet.2 (h _ y σ (by dsimp only; omega) (by dsimp only; omega) (mem_spinSet.1 hy))

private theorem IsCompressed.eq {S T : ModeSet N} (hS : IsCompressed lo S)
    (hT : IsCompressed lo T) (hcard : ∀ σ, (spinSet S σ).card = (spinSet T σ).card)
    (hlo : ∀ σ, ∀ z : Fin N, z.val < lo → (z ∈ spinSet S σ ↔ z ∈ spinSet T σ)) : S = T := by
  have h : ∀ σ, spinSet S σ = spinSet T σ := by
    intro σ
    refine eq_of_subset_of_card_le (fun a ha => ?_) (hcard σ).ge
    by_contra haT
    have hsub : ¬spinSet T σ ⊆ spinSet S σ := fun h => by
      exact haT (eq_of_subset_of_card_le h (hcard σ).le ▸ ha)
    obtain ⟨b, hbT, hbS⟩ := not_subset.1 hsub
    have hla : lo ≤ a.val := not_lt.1 fun h => haT ((hlo σ a h).1 ha)
    have hlb : lo ≤ b.val := not_lt.1 fun h => hbS ((hlo σ b h).2 hbT)
    rcases le_total a.val b.val with hab | hab
    · exact haT (hT.mem_of_le hla hab hbT)
    · exact hbS (hS.mem_of_le hlb hab ha)
  rw [← pairSet_spinSet S, ← pairSet_spinSet T, h, h]

/-- **Hops connect the basis states** with the same numbers of electrons of each spin and the same
occupations of the sites below `lo`. -/
theorem reflTransGen_hopStep {S T : ModeSet N}
    (hcard : ∀ σ, (spinSet S σ).card = (spinSet T σ).card)
    (hlo : ∀ σ, ∀ z : Fin N, z.val < lo → (z ∈ spinSet S σ ↔ z ∈ spinSet T σ)) :
    Relation.ReflTransGen (HopStep lo) S T := by
  have inv : ∀ {A B : ModeSet N}, Relation.ReflTransGen (HopStep lo) A B → ∀ σ,
      (spinSet A σ).card = (spinSet B σ).card
        ∧ ∀ z : Fin N, z.val < lo → (z ∈ spinSet A σ ↔ z ∈ spinSet B σ) := by
    intro A B h σ
    induction h with
    | refl => exact ⟨rfl, fun _ _ => Iff.rfl⟩
    | tail _ hbc ih =>
      exact ⟨ih.1.trans (hbc.spinSet σ).1, fun z hz => (ih.2 z hz).trans ((hbc.spinSet σ).2 z hz)⟩
  obtain ⟨C, hC, hCc⟩ := exists_compressed (lo := lo) S
  obtain ⟨D, hD, hDc⟩ := exists_compressed (lo := lo) T
  have hCD : C = D := by
    refine hCc.eq hDc (fun σ => ?_) fun σ z hz => ?_
    · rw [← (inv hC σ).1, ← (inv hD σ).1, hcard]
    · rw [← (inv hC σ).2 z hz, ← (inv hD σ).2 z hz, hlo σ z hz]
  have rev : Relation.ReflTransGen (HopStep lo) D T := by
    have h := Relation.reflTransGen_swap.2 hD
    exact Relation.ReflTransGen.mono (fun _ _ h => HopStep.symm h) _ _ h
  exact hC.trans (hCD ▸ rev)

end PhysicsMath.CondensedMatter.HubbardModel

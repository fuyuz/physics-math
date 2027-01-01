module

public import PhysicsMath.Mathematics.CurrentMaps
public import PhysicsMath.StatisticalMechanics.IsingModel.InfiniteVolume

/-!
# The Ising model in a finite region as a finite graph with a ghost

The inequalities of `Mathematics/CurrentInequalities.lean` and of the files it imports concern a
finite graph without boundary conditions. The model in the region `Λ` with the spins outside held at
`+1` is such a graph: its vertices are the sites of `Λ` and one *ghost*, which stands for all sites
outside, its edges are the bonds that touch `Λ`, and an edge from every site of `Λ` to the ghost
carries a magnetic field `h`. The global spin flip fixes the ghost spin to `+1`.

With free boundary conditions the bonds that leave `Λ` have no coupling. The correlation
`⟨σ_x σ_y⟩` in this state is `twoPoint Λ β x y`.

## Physical assumptions
- The nearest-neighbour ferromagnetic Ising model; its Gibbs state is the canonical distribution,
  which follows from the principle of maximum entropy. A magnetic field `h` multiplies the energy
  by `-∑ h σ_x`, with the inverse temperature included in `h`.

## Main definitions
- `twoPoint`: the two-point function with free boundary conditions
- `latticeCorr`: the correlations of the graph of `Λ`
- `innerCoupling` (`Mathematics/RandomCurrents.lean`): the couplings of the bonds inside a set of
  sites

## Main results
- `latticeCorr_eq_expectation`, `latticeCorr_ghost_eq`: without field they are the correlations
  and mean spins with plus boundary conditions
- `latticeCorr_inner`: the couplings inside `S ⊆ Λ` give the free state of `S`
- `twoPoint_translate`, `twoPoint_mono_region`, `twoPoint_mono_beta`

## References
- H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Commun. Math. Phys. **343**, 725 (2016), arXiv:1502.03050
-/

@[expose] public section

open Real Finset PhysicsMath.Mathematics
open scoped NNReal symmDiff

namespace PhysicsMath.StatisticalMechanics.IsingModel

variable {d : ℕ} {Λ S : Finset (Site d)} {β : ℝ} {x y : Site d}

/-- The **two-point function** `⟨σ_x σ_y⟩` with free boundary conditions on `S`, at inverse
temperature `β`. It vanishes if `x` or `y` is outside `S`. -/
noncomputable def twoPoint (S : Finset (Site d)) (β : ℝ) (x y : Site d) : ℝ :=
  expectation S 0 (fun _ => β) fun σ => spin S 0 σ x * spin S 0 σ y

/-- The vertex of the graph of `Λ` for the site `x`: the ghost `none` if `x` is outside. -/
def latticeVertex (Λ : Finset (Site d)) (x : Site d) : Option Λ :=
  if h : x ∈ Λ then some ⟨x, h⟩ else none

/-- The edges of the graph of `Λ`: the bonds that touch `Λ`, and one edge from each site to the
ghost. -/
abbrev LatticeEdge (Λ : Finset (Site d)) := bonds Λ ⊕ Λ

/-- The ends of the edges of the graph of `Λ`. -/
def latticeEnds (Λ : Finset (Site d)) : LatticeEdge Λ → Option Λ × Option Λ :=
  Sum.elim (fun b => (latticeVertex Λ b.1.1, latticeVertex Λ b.1.head)) fun x => (some x, none)

/-- The couplings `K b` of the bonds and the field `h`. -/
def latticeCoupling (Λ : Finset (Site d)) (K : Bond d → ℝ≥0) (h : ℝ≥0) : LatticeEdge Λ → ℝ≥0 :=
  Sum.elim (fun b => K b.1) fun _ => h

/-- The correlation of two vertices of the graph of `Λ`. -/
noncomputable def latticeCorr (Λ : Finset (Site d)) (K : Bond d → ℝ≥0) (h : ℝ≥0)
    (u v : Option Λ) : ℝ :=
  currentCorr (latticeEnds Λ) (latticeCoupling Λ K h) ({u} ∆ {v})

/-- The coupling `β` on the bonds with both ends in `S`, and zero elsewhere. -/
noncomputable def insideCoupling (S : Finset (Site d)) (β : ℝ) : Bond d → ℝ≥0 :=
  fun b => if b.1 ∈ S ∧ b.head ∈ S then β.toNNReal else 0

theorem latticeVertex_of_mem (hx : x ∈ Λ) : latticeVertex Λ x = some ⟨x, hx⟩ := dite_eq_left hx

theorem latticeVertex_of_notMem (hx : x ∉ Λ) : latticeVertex Λ x = none := dite_eq_right hx

theorem latticeCorr_nonneg (K : Bond d → ℝ≥0) (h : ℝ≥0) (u v : Option Λ) :
    0 ≤ latticeCorr Λ K h u v := currentCorr_nonneg _ _ _

theorem latticeCorr_le_one (K : Bond d → ℝ≥0) (h : ℝ≥0) (u v : Option Λ) :
    latticeCorr Λ K h u v ≤ 1 := currentCorr_le_one _ _ _

@[simp] theorem latticeCorr_self (K : Bond d → ℝ≥0) (h : ℝ≥0) (u : Option Λ) :
    latticeCorr Λ K h u u = 1 := by simp [latticeCorr]

theorem latticeCorr_mono {K K' : Bond d → ℝ≥0} {h h' : ℝ≥0} (hK : ∀ b, K b ≤ K' b) (hh : h ≤ h')
    (u v : Option Λ) : latticeCorr Λ K h u v ≤ latticeCorr Λ K' h' u v :=
  currentCorr_mono _ (fun e => by cases e <;> simp [latticeCoupling, hK, hh]) _

theorem spin_eq_signValue_siteChar (σ : Config Λ) (x : Site d) :
    spin Λ 1 σ x = signValue (siteChar Λ x σ) := by
  by_cases hx : x ∈ Λ
  · exact spin_of_mem hx σ
  · rw [spin_of_notMem hx]; simp [siteChar, hx]

/-- The spin configurations of the graph, given by the ghost spin and the configuration relative
to it. -/
private def ghostEquiv (Λ : Finset (Site d)) : ℤˣ × Config Λ ≃ (Option Λ → ℤˣ) where
  toFun p o := o.elim p.1 fun x => p.1 * p.2 x
  invFun τ := (τ none, fun x => τ none * τ (some x))
  left_inv p := by
    refine Prod.ext rfl (funext fun x => ?_)
    simp [← mul_assoc, Int.units_mul_self]
  right_inv τ := by
    funext o
    cases o <;> simp [← mul_assoc, Int.units_mul_self]

/-- The spin of a vertex relative to the ghost: trivial for the ghost itself. -/
private def vertexChar (u : Option Λ) : Config Λ →* ℤˣ :=
  u.elim 1 fun z => Pi.evalMonoidHom (fun _ : Λ => ℤˣ) z

private theorem ghostEquiv_apply (p : ℤˣ × Config Λ) (u : Option Λ) :
    ghostEquiv Λ p u = p.1 * vertexChar u p.2 := by
  cases u <;> simp [ghostEquiv, vertexChar]

private theorem vertexChar_latticeVertex (x : Site d) :
    vertexChar (latticeVertex Λ x) = siteChar Λ x := by
  by_cases hx : x ∈ Λ
  · rw [latticeVertex_of_mem hx]; simp [vertexChar, siteChar, hx]
  · rw [latticeVertex_of_notMem hx]; simp [vertexChar, siteChar, hx]

private theorem latticeCorr_eq_vertexChar (K : Bond d → ℝ≥0) (u v : Option Λ) :
    latticeCorr Λ K 0 u v = expectation Λ 1 (fun b => K b)
      fun σ => signValue (vertexChar u σ) * signValue (vertexChar v σ) := by
  have hfac : ∀ b, bondFactor Λ 1 b = 1 := fun b => by simp [bondFactor]
  have hprod : ∀ (p : ℤˣ × Config Λ) (a b : Option Λ),
      ghostEquiv Λ p a * ghostEquiv Λ p b = vertexChar a p.2 * vertexChar b p.2 := fun p a b => by
    rw [ghostEquiv_apply, ghostEquiv_apply, mul_mul_mul_comm, Int.units_mul_self, one_mul]
  have hw : ∀ p : ℤˣ × Config Λ,
      characterWeight (fun e => (latticeCoupling Λ K 0 e : ℝ))
          (fun e => setChar (edgeSet (latticeEnds Λ) e)) (ghostEquiv Λ p)
        = characterWeight (fun b : bonds Λ => (K b.1 : ℝ) * bondFactor Λ 1 b.1)
          (fun b => bondChar Λ b.1) p.2 := by
    intro p
    unfold characterWeight
    rw [Fintype.sum_sum_type]
    simp only [latticeCoupling, Sum.elim_inl, Sum.elim_inr, NNReal.coe_zero, zero_mul,
      sum_const_zero, add_zero, hfac, mul_one]
    refine congrArg _ (sum_congr rfl fun b _ => ?_)
    rw [edgeSet, setChar_pair]
    simp only [latticeEnds, Sum.elim_inl, hprod, vertexChar_latticeVertex, bondChar,
      MonoidHom.mul_apply]
  have hf : ∀ p : ℤˣ × Config Λ, signValue (setChar ({u} ∆ {v}) (ghostEquiv Λ p))
      = signValue (vertexChar u p.2) * signValue (vertexChar v p.2) := fun p => by
    rw [setChar_pair, hprod, map_mul]
  have hsum : ∀ F : Config Λ → ℝ, ∑ p : ℤˣ × Config Λ, F p.2
      = (Fintype.card ℤˣ : ℝ) * ∑ σ, F σ := fun F => by
    rw [Fintype.sum_prod_type]
    change ∑ _s : ℤˣ, ∑ σ, F σ = _
    rw [sum_const, card_univ, nsmul_eq_mul]
  unfold latticeCorr currentCorr expectation characterExpect
  rw [← (ghostEquiv Λ).sum_comp, ← (ghostEquiv Λ).sum_comp]
  simp only [hw, hf]
  rw [hsum fun σ => signValue (vertexChar u σ) * signValue (vertexChar v σ)
      * characterWeight (fun b : bonds Λ => (K b.1 : ℝ) * bondFactor Λ 1 b.1)
        (fun b => bondChar Λ b.1) σ,
    hsum fun σ => characterWeight (fun b : bonds Λ => (K b.1 : ℝ) * bondFactor Λ 1 b.1)
      (fun b => bondChar Λ b.1) σ,
    mul_div_mul_left _ _ (by exact_mod_cast Fintype.card_ne_zero)]

/-- **Without magnetic field the correlations of the graph are those with plus boundary
conditions**, the ghost standing for the fixed spins. -/
theorem latticeCorr_eq_expectation (K : Bond d → ℝ≥0) (x y : Site d) :
    latticeCorr Λ K 0 (latticeVertex Λ x) (latticeVertex Λ y)
      = expectation Λ 1 (fun b => K b) fun σ => spin Λ 1 σ x * spin Λ 1 σ y := by
  rw [latticeCorr_eq_vertexChar]
  simp only [vertexChar_latticeVertex, spin_eq_signValue_siteChar]

/-- The correlation with the ghost is the mean spin with plus boundary conditions. -/
theorem latticeCorr_ghost_eq (K : Bond d → ℝ≥0) (x : Site d) :
    latticeCorr Λ K 0 (latticeVertex Λ x) none = magnetizationAt Λ 1 (fun b => K b) x := by
  rw [latticeCorr_eq_vertexChar]
  simp only [vertexChar_latticeVertex, magnetizationAt, spin_eq_signValue_siteChar]
  simp [vertexChar]

/-- Couplings inside `S` only: the free state of `S` computed in the plus state. -/
private theorem twoPoint_eq_expectation_inside (hβ : 0 ≤ β) (hx : x ∈ S) (hy : y ∈ S) :
    twoPoint S β x y
      = expectation S 1 (fun b => (insideCoupling S β b : ℝ))
          fun σ => spin S 1 σ x * spin S 1 σ y := by
  have hspin : ∀ (η : ℝ) (σ : Config S) (z : Site d), z ∈ S →
      spin S η σ z = signValue (siteChar S z σ) := fun η σ z hz => spin_of_mem hz σ
  have hw : ∀ σ : Config S,
      characterWeight (fun b : bonds S => β * bondFactor S 0 b.1) (fun b => bondChar S b.1) σ
        = characterWeight (fun b : bonds S => (insideCoupling S β b.1 : ℝ) * bondFactor S 1 b.1)
          (fun b => bondChar S b.1) σ := by
    intro σ
    unfold characterWeight
    refine congrArg _ (sum_congr rfl fun b _ => ?_)
    have h1 : bondFactor S 1 b.1 = 1 := by simp [bondFactor]
    by_cases hb : b.1.1 ∈ S ∧ b.1.head ∈ S
    · simp [bondFactor, insideCoupling, hb, Real.coe_toNNReal β hβ]
    · simp [bondFactor, insideCoupling, hb]
  unfold twoPoint expectation characterExpect
  simp only [hw, hspin 0 _ x hx, hspin 0 _ y hy, hspin 1 _ x hx, hspin 1 _ y hy]

/-- **Spins that no coupling reaches drop out**: with couplings only inside `S ⊆ Λ`, the region
`Λ` gives the same correlations as `S`. -/
private theorem expectation_inside_region (hS : S ⊆ Λ) (β : ℝ) (hx : x ∈ S) (hy : y ∈ S) :
    expectation Λ 1 (fun b => (insideCoupling S β b : ℝ))
        (fun σ => spin Λ 1 σ x * spin Λ 1 σ y)
      = expectation S 1 (fun b => (insideCoupling S β b : ℝ))
          fun σ => spin S 1 σ x * spin S 1 σ y := by
  set res : Config Λ →* Config S :=
    MonoidHom.mk' (fun σ z => σ ⟨z.1, hS z.2⟩) fun _ _ => rfl with hres
  have hsurj : Function.Surjective res := fun τ => by
    refine ⟨fun z => if h : z.1 ∈ S then τ ⟨z.1, h⟩ else 1, funext fun z => ?_⟩
    change (if h : z.1 ∈ S then τ ⟨z.1, h⟩ else 1) = τ z
    rw [dite_eq_left z.2]
  have hspin : ∀ (σ : Config Λ) (z : Site d), z ∈ S → spin Λ 1 σ z = spin S 1 (res σ) z :=
    fun σ z hz => by
      rw [spin, spin, dite_eq_left hz, dite_eq_left (hS hz)]
      rfl
  have hw : ∀ σ : Config Λ,
      characterWeight (fun b : bonds Λ => (insideCoupling S β b.1 : ℝ) * bondFactor Λ 1 b.1)
          (fun b => bondChar Λ b.1) σ
        = characterWeight (fun b : bonds S => (insideCoupling S β b.1 : ℝ) * bondFactor S 1 b.1)
          (fun b => bondChar S b.1) (res σ) := by
    intro σ
    rw [characterWeight_eq_exp fun b => (insideCoupling S β b : ℝ),
      characterWeight_eq_exp fun b => (insideCoupling S β b : ℝ)]
    refine congrArg _ ?_
    rw [← sum_subset (bonds_mono hS) fun b _ hb => ?_]
    · refine sum_congr rfl fun b _ => ?_
      by_cases h : b.1 ∈ S ∧ b.head ∈ S
      · rw [hspin σ _ h.1, hspin σ _ h.2]
      · simp [insideCoupling, h]
    · have h : ¬(b.1 ∈ S ∧ b.head ∈ S) := fun h => hb (mem_bonds.mpr (.inl h.1))
      simp [insideCoupling, h]
  set c := (univ.filter fun σ => res σ = 1).card with hc
  have hsum : ∀ F : Config S → ℝ, ∑ σ, F (res σ) = c * ∑ τ, F τ := fun F => by
    rw [← sum_fiberwise univ res, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [sum_congr rfl (g := fun _ => F τ) fun σ hσ => by rw [(mem_filter.mp hσ).2], sum_const,
      nsmul_eq_mul, hc, MonoidHom.card_fiber_eq_of_mem_range res (hsurj τ) ⟨1, map_one res⟩]
  have hc0 : (c : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, hc]
    have h1 : (1 : Config Λ) ∈ univ.filter (fun σ => res σ = 1) :=
      mem_filter.mpr ⟨mem_univ _, map_one res⟩
    exact (card_pos.mpr ⟨1, h1⟩).ne'
  unfold expectation characterExpect
  simp only [hw, hspin _ x hx, hspin _ y hy]
  rw [hsum fun τ => spin S 1 τ x * spin S 1 τ y
      * characterWeight (fun b : bonds S => (insideCoupling S β b.1 : ℝ) * bondFactor S 1 b.1)
        (fun b => bondChar S b.1) τ,
    hsum fun τ => characterWeight
      (fun b : bonds S => (insideCoupling S β b.1 : ℝ) * bondFactor S 1 b.1)
      (fun b => bondChar S b.1) τ, mul_div_mul_left _ _ hc0]

/-- **The couplings inside `S ⊆ Λ` give the free state of `S`.** -/
theorem latticeCorr_inner (hS : S ⊆ Λ) (hβ : 0 ≤ β) (hx : x ∈ S) (hy : y ∈ S) :
    latticeCorr Λ (insideCoupling S β) 0 (latticeVertex Λ x) (latticeVertex Λ y)
      = twoPoint S β x y := by
  rw [latticeCorr_eq_expectation, expectation_inside_region hS β hx hy,
    twoPoint_eq_expectation_inside hβ hx hy]

theorem twoPoint_of_notMem_left (hx : x ∉ S) (β : ℝ) (y : Site d) : twoPoint S β x y = 0 := by
  simp [twoPoint, expectation, characterExpect, spin_of_notMem hx]

theorem twoPoint_of_notMem_right (hy : y ∉ S) (β : ℝ) (x : Site d) : twoPoint S β x y = 0 := by
  simp [twoPoint, expectation, characterExpect, spin_of_notMem hy]

theorem twoPoint_comm (S : Finset (Site d)) (β : ℝ) (x y : Site d) :
    twoPoint S β x y = twoPoint S β y x := by
  simp only [twoPoint, mul_comm]

theorem twoPoint_self (hx : x ∈ S) (β : ℝ) : twoPoint S β x x = 1 := by
  have h : ∀ σ : Config S, spin S 0 σ x * spin S 0 σ x = 1 := fun σ => by
    rw [spin_of_mem hx]
    rcases signValue_eq_or (siteChar S x σ) with h | h <;> rw [h] <;> norm_num
  simp only [twoPoint, expectation, h, characterExpect_const]

theorem twoPoint_nonneg (hβ : 0 ≤ β) (S : Finset (Site d)) (x y : Site d) :
    0 ≤ twoPoint S β x y := by
  by_cases hx : x ∈ S
  swap
  · rw [twoPoint_of_notMem_left hx]
  by_cases hy : y ∈ S
  swap
  · rw [twoPoint_of_notMem_right hy]
  rw [← latticeCorr_inner subset_rfl hβ hx hy]
  exact latticeCorr_nonneg _ _ _ _

theorem twoPoint_le_one (hβ : 0 ≤ β) (S : Finset (Site d)) (x y : Site d) :
    twoPoint S β x y ≤ 1 := by
  by_cases hx : x ∈ S
  swap
  · rw [twoPoint_of_notMem_left hx]; exact zero_le_one
  by_cases hy : y ∈ S
  swap
  · rw [twoPoint_of_notMem_right hy]; exact zero_le_one
  rw [← latticeCorr_inner subset_rfl hβ hx hy]
  exact latticeCorr_le_one _ _ _ _

/-- **The two-point function increases with the region.** -/
theorem twoPoint_mono_region {S Λ : Finset (Site d)} (hS : S ⊆ Λ) (hβ : 0 ≤ β) (x y : Site d) :
    twoPoint S β x y ≤ twoPoint Λ β x y := by
  by_cases hx : x ∈ S
  swap
  · rw [twoPoint_of_notMem_left hx]; exact twoPoint_nonneg hβ _ _ _
  by_cases hy : y ∈ S
  swap
  · rw [twoPoint_of_notMem_right hy]; exact twoPoint_nonneg hβ _ _ _
  rw [← latticeCorr_inner hS hβ hx hy, ← latticeCorr_inner subset_rfl hβ (hS hx) (hS hy)]
  refine latticeCorr_mono (fun b => ?_) le_rfl _ _
  unfold insideCoupling
  split_ifs with h1 h2
  exacts [le_rfl, absurd ⟨hS h1.1, hS h1.2⟩ h2, zero_le, le_rfl]

/-- **The two-point function increases with the inverse temperature.** -/
theorem twoPoint_mono_beta {β' : ℝ} (hβ : 0 ≤ β) (h : β ≤ β') (S : Finset (Site d))
    (x y : Site d) : twoPoint S β x y ≤ twoPoint S β' x y := by
  by_cases hx : x ∈ S
  swap
  · rw [twoPoint_of_notMem_left hx, twoPoint_of_notMem_left hx]
  by_cases hy : y ∈ S
  swap
  · rw [twoPoint_of_notMem_right hy, twoPoint_of_notMem_right hy]
  rw [← latticeCorr_inner subset_rfl hβ hx hy,
    ← latticeCorr_inner subset_rfl (hβ.trans h) hx hy]
  refine latticeCorr_mono (fun b => ?_) le_rfl _ _
  unfold insideCoupling
  split
  exacts [Real.toNNReal_le_toNNReal h, le_rfl]

/-- The two-point function depends continuously on the inverse temperature. -/
theorem continuous_twoPoint (S : Finset (Site d)) (x y : Site d) :
    Continuous fun β => twoPoint S β x y := by
  unfold twoPoint expectation characterExpect characterWeight
  refine Continuous.div (by fun_prop) (by fun_prop) fun β => ?_
  exact (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'

/-- **Translation invariance** of the two-point function. -/
theorem twoPoint_translate (S : Finset (Site d)) (β : ℝ) (x y v : Site d) :
    twoPoint (S.map (addRightEmbedding v)) β (x + v) (y + v) = twoPoint S β x y := by
  set T := S.map (addRightEmbedding v) with hT
  have hmem : ∀ z, z + v ∈ T ↔ z ∈ S := fun z => by
    rw [hT]
    exact mem_map' (addRightEmbedding v)
  have hmemT : ∀ z : S, z.1 + v ∈ T := fun z => (hmem _).mpr z.2
  let ε : S ≃ T := Equiv.ofBijective (fun z => ⟨z.1 + v, hmemT z⟩)
    ⟨fun a b h => Subtype.ext (add_right_cancel (congrArg Subtype.val h)), fun w => by
      obtain ⟨z, hz, h⟩ := mem_map.mp w.2
      exact ⟨⟨z, hz⟩, Subtype.ext h⟩⟩
  set e : Config T ≃ Config S := Equiv.arrowCongr ε.symm (Equiv.refl _) with he
  have hspin : ∀ (σ : Config T) (z : Site d), spin T 0 σ (z + v) = spin S 0 (e σ) z := by
    intro σ z
    by_cases hz : z ∈ S
    · rw [spin, spin, dite_eq_left hz, dite_eq_left ((hmem z).mpr hz)]
      rfl
    · rw [spin_of_notMem hz, spin_of_notMem (mt (hmem z).mp hz)]
  set τ : Bond d → Bond d := fun b => (b.1 + v, b.2) with hτ
  have hhead : ∀ b : Bond d, (τ b).head = b.head + v := fun b => by
    simp only [hτ, Bond.head]
    exact add_right_comm _ _ _
  have hbonds : bonds T = (bonds S).map ⟨τ, fun a b h => by
      simp only [hτ, Prod.mk.injEq] at h
      exact Prod.ext (add_right_cancel h.1) h.2⟩ := by
    ext b
    obtain ⟨z, hz⟩ : ∃ z, b = τ z :=
      ⟨(b.1 - v, b.2), by simp [hτ]⟩
    rw [mem_map, hz, mem_bonds, hhead]
    change (z.1 + v ∈ T ∨ z.head + v ∈ T) ↔ ∃ a ∈ bonds S, τ a = τ z
    rw [hmem, hmem, ← mem_bonds]
    refine ⟨fun h => ⟨z, h, rfl⟩, ?_⟩
    rintro ⟨a, ha, h⟩
    simp only [hτ, Prod.mk.injEq] at h
    rwa [Prod.ext (add_right_cancel h.1) h.2] at ha
  have hw : ∀ σ : Config T,
      characterWeight (fun b : bonds T => β * bondFactor T 0 b.1) (fun b => bondChar T b.1) σ
        = characterWeight (fun b : bonds S => β * bondFactor S 0 b.1) (fun b => bondChar S b.1)
          (e σ) := fun σ => by
    rw [characterWeight_eq_exp fun _ => β, characterWeight_eq_exp fun _ => β, hbonds, sum_map]
    refine congrArg _ (sum_congr rfl fun b _ => ?_)
    change β * (spin T 0 σ (b.1 + v) * spin T 0 σ (τ b).head) = _
    rw [hhead, hspin, hspin]
  unfold twoPoint expectation characterExpect
  simp only [hw, hspin]
  rw [← e.sum_comp fun τ => spin S 0 τ x * spin S 0 τ y * characterWeight
      (fun b : bonds S => β * bondFactor S 0 b.1) (fun b => bondChar S b.1) τ,
    ← e.sum_comp fun τ => characterWeight
      (fun b : bonds S => β * bondFactor S 0 b.1) (fun b => bondChar S b.1) τ]

end PhysicsMath.StatisticalMechanics.IsingModel

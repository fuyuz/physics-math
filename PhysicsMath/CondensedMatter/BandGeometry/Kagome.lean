module

public import PhysicsMath.CondensedMatter.Electrons.Graphene
public import PhysicsMath.Mathematics.LineGraphMatrix

/-!
# The kagome lattice: a flat band from the geometry of a lattice

The sites of the kagome lattice are the bonds of the honeycomb lattice, and two of them are joined
if the bonds share an atom: it is the line graph of the honeycomb lattice. For every line graph
the hopping matrix is `Bᵀ B - 2` with the incidence matrix `B`
(`Mathematics/LineGraphMatrix.lean`), so no energy lies below `-2` and the states whose sum
vanishes at every vertex of the original graph have exactly this energy (Mielke). Such a state can
live on the six bonds of one hexagon, with alternating signs: it does not spread, and the band is
flat.

The bond `(x, j)` joins the atom `A` of the cell `x` to the atom `B` of the cell `x + v_j`,
`v = (0, e₁, e₂)`. For each momentum the three energies are `-2` and `1 ± |f|`,
`f = 1 + e^{iθ₁} + e^{iθ₂}`. The flat band touches the next one at `θ = 0` and only there.

## Physical assumptions
Non-interacting electrons, one orbital per site of the kagome lattice, hopping `1` between nearest
neighbours (with this sign the flat band is the lowest one). The hopping operator is an input.

## Main definitions
- `honeycombGraph`, `honeycombBond`
- `kagomeHopping`: the hopping operator on the sites `(x, j)`
- `blochWave`, `kagomeBloch`
- `hexagonState`

## Main results
- `lineGraph_adj_honeycombBond`, `mem_kagomeNeighbors`: the kagome lattice is the line graph
- `kagomeHopping_blochWave`: the Bloch matrix
- `charpoly_kagomeBloch`: **the bands are `-2` and `1 ± |f|`**
- `neg_two_le_kagome_band`, `kagome_band_eq_neg_two_iff`: the flat band is the lowest one and is
  touched exactly at `θ = 0`
- `kagomeHopping_eq_neg_two_of_vertex_sums`
- `kagomeHopping_hexagonState`: **a localized state**

## Not covered
Interactions (see `HubbardModel/FlatBand` for the ferromagnetism), the finite crystal with its
extra states, spin–orbit coupling.

## References
- A. Mielke, *Ferromagnetic ground states for the Hubbard model on line graphs*, J. Phys. A
  **24**, L73 (1991)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.BandGeometry

open Matrix Complex Polynomial Finset
open PhysicsMath.CondensedMatter.Electrons
open scoped ComplexConjugate Real

/-- The cell of the atom `B` at the end of the bond `j`, relative to the atom `A`. -/
def bondShift : Fin 3 → ℤ × ℤ := ![(0, 0), (1, 0), (0, 1)]

theorem bondShift_injective : Function.Injective bondShift := by decide

/-- The honeycomb lattice: atoms `A` (`inl x`) and `B` (`inr y`) of the cells, joined if
`y - x` is one of the three shifts. -/
def honeycombGraph : SimpleGraph ((ℤ × ℤ) ⊕ (ℤ × ℤ)) :=
  SimpleGraph.fromRel fun u v => ∃ x j, u = Sum.inl x ∧ v = Sum.inr (x + bondShift j)

/-- The bond `j` of the cell `x`. -/
def honeycombBond (p : (ℤ × ℤ) × Fin 3) : honeycombGraph.edgeSet :=
  ⟨s(Sum.inl p.1, Sum.inr (p.1 + bondShift p.2)),
    ⟨Sum.inl_ne_inr, Or.inl ⟨p.1, p.2, rfl, rfl⟩⟩⟩

/-- Every bond of the honeycomb lattice is exactly one `(x, j)`. -/
theorem honeycombBond_bijective : Function.Bijective honeycombBond := by
  constructor
  · rintro ⟨x, i⟩ ⟨y, j⟩ h
    have h' := congrArg Subtype.val h
    simp only [honeycombBond, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      and_self, or_false] at h'
    obtain ⟨rfl, h2⟩ := h'
    rw [bondShift_injective (add_left_cancel h2)]
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨-, ⟨x, j, hu, hv⟩ | ⟨x, j, hv, hu⟩⟩ := he
      all_goals
        obtain rfl : u = _ := hu
        obtain rfl : v = _ := hv
      · exact ⟨(x, j), rfl⟩
      · exact ⟨(x, j), Subtype.ext Sym2.eq_swap⟩

/-- Two bonds are joined in the line graph exactly if they differ and share the atom `A` or the
atom `B`. -/
theorem lineGraph_adj_honeycombBond (p q : (ℤ × ℤ) × Fin 3) :
    honeycombGraph.lineGraph.Adj (honeycombBond p) (honeycombBond q)
      ↔ p ≠ q ∧ (p.1 = q.1 ∨ p.1 + bondShift p.2 = q.1 + bondShift q.2) := by
  rw [SimpleGraph.lineGraph_adj_iff_exists, honeycombBond_bijective.1.ne_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨v, hp, hq⟩
    rw [honeycombBond, Sym2.mem_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with h | h
    · exact Or.inl (Sum.inl.inj h)
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact Or.inr (Sum.inr.inj h)
  · rintro (h | h)
    · exact ⟨Sum.inl p.1, Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
    · exact ⟨Sum.inr (p.1 + bondShift p.2), Sym2.mem_mk_right _ _,
        h ▸ Sym2.mem_mk_right _ _⟩

/-- The four neighbours of a site of the kagome lattice. -/
def kagomeNeighbors (p : (ℤ × ℤ) × Fin 3) : Finset ((ℤ × ℤ) × Fin 3) :=
  (univ.erase p.2).image (fun j => (p.1, j))
    ∪ (univ.erase p.2).image (fun j => (p.1 + bondShift p.2 - bondShift j, j))

/-- They are the neighbours in the line graph of the honeycomb lattice. -/
theorem mem_kagomeNeighbors (p q : (ℤ × ℤ) × Fin 3) :
    q ∈ kagomeNeighbors p
      ↔ honeycombGraph.lineGraph.Adj (honeycombBond p) (honeycombBond q) := by
  obtain ⟨x, i⟩ := p
  obtain ⟨y, j⟩ := q
  have same : ∀ h : i = j, x = y ∨ x + bondShift i = y + bondShift j → x = y := by
    rintro rfl (h | h)
    exacts [h, add_right_cancel h]
  simp only [lineGraph_adj_honeycombBond, kagomeNeighbors, mem_union, mem_image, mem_erase,
    mem_univ, and_true, Prod.mk.injEq, ne_eq]
  constructor
  · rintro (⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩)
    · exact ⟨fun h => hk h.2.symm, Or.inl rfl⟩
    · exact ⟨fun h => hk h.2.symm, Or.inr (sub_add_cancel _ _).symm⟩
  · rintro ⟨hne, h⟩
    have hij : j ≠ i := fun e => hne ⟨same e.symm h, e.symm⟩
    rcases h with h | h
    · exact Or.inl ⟨j, hij, h, rfl⟩
    · exact Or.inr ⟨j, hij, by rw [h, add_sub_cancel_right], rfl⟩

/-- The hopping operator of the kagome lattice. -/
def kagomeHopping (ψ : (ℤ × ℤ) × Fin 3 → ℂ) (p : (ℤ × ℤ) × Fin 3) : ℂ :=
  ∑ q ∈ kagomeNeighbors p, ψ q

/-- The neighbours across the two triangles that meet at the site. -/
theorem kagomeHopping_apply (ψ : (ℤ × ℤ) × Fin 3 → ℂ) (x : ℤ × ℤ) (i : Fin 3) :
    kagomeHopping ψ (x, i) = ∑ j ∈ univ.erase i, ψ (x, j)
      + ∑ j ∈ univ.erase i, ψ (x + bondShift i - bondShift j, j) := by
  rw [kagomeHopping, kagomeNeighbors, sum_union, sum_image, sum_image]
  · exact fun a _ b _ h => (Prod.ext_iff.1 h).2
  · exact fun a _ b _ h => (Prod.ext_iff.1 h).2
  · rw [disjoint_left]
    rintro q hq hq'
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hq
    obtain ⟨k, -, h⟩ := mem_image.1 hq'
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 h
    have : bondShift i = bondShift k := by
      rw [← sub_eq_zero]
      simpa [add_sub_assoc] using h1
    exact (mem_erase.1 hj).1 (bondShift_injective this).symm

/-! ### Bloch waves and bands -/

/-- The momentum phases `(0, θ₁, θ₂)` of the three shifts. -/
def bondPhase (θ₁ θ₂ : ℝ) : Fin 3 → ℝ := ![0, θ₁, θ₂]

/-- The wave `ψ(x, j) = e^{iθ·x} u_j`. -/
noncomputable def blochWave (θ₁ θ₂ : ℝ) (u : Fin 3 → ℂ) (p : (ℤ × ℤ) × Fin 3) : ℂ :=
  exp ((θ₁ * p.1.1 + θ₂ * p.1.2 : ℝ) * I) * u p.2

/-- The **Bloch matrix** of the kagome lattice. -/
noncomputable def kagomeBloch (θ₁ θ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    if i = j then 0 else 1 + exp ((bondPhase θ₁ θ₂ i - bondPhase θ₁ θ₂ j : ℝ) * I)

/-- **Bloch's reduction**: on a wave the hopping operator acts as the Bloch matrix. -/
theorem kagomeHopping_blochWave (θ₁ θ₂ : ℝ) (u : Fin 3 → ℂ) (x : ℤ × ℤ) (i : Fin 3) :
    kagomeHopping (blochWave θ₁ θ₂ u) (x, i)
      = blochWave θ₁ θ₂ (kagomeBloch θ₁ θ₂ *ᵥ u) (x, i) := by
  have phase : ∀ j : Fin 3, blochWave θ₁ θ₂ u (x + bondShift i - bondShift j, j)
      = exp ((θ₁ * x.1 + θ₂ * x.2 : ℝ) * I)
        * (exp ((bondPhase θ₁ θ₂ i - bondPhase θ₁ θ₂ j : ℝ) * I) * u j) := by
    intro j
    have shift : ∀ k, bondPhase θ₁ θ₂ k = θ₁ * (bondShift k).1 + θ₂ * (bondShift k).2 := by
      intro k
      fin_cases k <;> simp [bondPhase, bondShift]
    rw [blochWave, ← mul_assoc, ← Complex.exp_add, shift, shift]
    congr 2
    push_cast [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring
  have row : (kagomeBloch θ₁ θ₂ *ᵥ u) i = ∑ j ∈ univ.erase i,
      (1 + exp ((bondPhase θ₁ θ₂ i - bondPhase θ₁ θ₂ j : ℝ) * I)) * u j := by
    rw [mulVec, dotProduct, ← sum_erase (a := i) _ (by simp [kagomeBloch])]
    refine sum_congr rfl fun j hj => ?_
    simp [kagomeBloch, (mem_erase.1 hj).1.symm]
  rw [kagomeHopping_apply, sum_congr rfl fun j _ => phase j]
  simp only [blochWave]
  rw [row, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- **The three bands of the kagome lattice**: `-2`, `1 + |f|` and `1 - |f|`. -/
theorem charpoly_kagomeBloch (θ₁ θ₂ : ℝ) :
    (kagomeBloch θ₁ θ₂).charpoly = (X + 2) * (X - C (1 + (‖structureFactor θ₁ θ₂‖ : ℂ)))
      * (X - C (1 - (‖structureFactor θ₁ θ₂‖ : ℂ))) := by
  have e : ∀ a b : ℝ, exp ((a - b : ℝ) * I) = exp (a * I) * conj (exp (b * I)) := by
    intro a b
    rw [← Complex.exp_conj, map_mul, conj_ofReal, conj_I, ← Complex.exp_add]
    push_cast
    ring_nf
  have unit : ∀ a : ℝ, conj (exp (a * I)) = (exp (a * I))⁻¹ := fun a =>
    (inv_eq_conj (norm_exp_ofReal_mul_I a)).symm
  have z : exp (((0 : ℝ) : ℂ) * I) = 1 := by simp
  have F : (‖structureFactor θ₁ θ₂‖ : ℂ) ^ 2
      = (1 + exp (θ₁ * I) + exp (θ₂ * I))
        * (1 + (exp (θ₁ * I))⁻¹ + (exp (θ₂ * I))⁻¹) := by
    rw [← mul_conj', structureFactor, map_add, map_add, map_one, unit, unit]
  have h : (X + 2 : ℂ[X]) * (X - C (1 + (‖structureFactor θ₁ θ₂‖ : ℂ)))
        * (X - C (1 - (‖structureFactor θ₁ θ₂‖ : ℂ)))
      = X ^ 3 - C (3 + (‖structureFactor θ₁ θ₂‖ : ℂ) ^ 2) * X
        + C (2 - 2 * (‖structureFactor θ₁ θ₂‖ : ℂ) ^ 2) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
    ring
  rw [h]
  refine Polynomial.funext fun x => ?_
  rw [eval_charpoly, det_fin_three]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, F, kagomeBloch, bondPhase,
    Matrix.sub_apply, Matrix.scalar_apply, diagonal_apply, of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq, ite_true, ite_false, e, unit, z]
  have h1 := Complex.exp_ne_zero (θ₁ * I)
  have h2 := Complex.exp_ne_zero (θ₂ * I)
  field_simp
  ring

private theorem sq_norm_structureFactor (θ₁ θ₂ : ℝ) :
    ‖structureFactor θ₁ θ₂‖ ^ 2
      = 3 + 2 * (Real.cos θ₁ + Real.cos θ₂ + Real.cos (θ₁ - θ₂)) := by
  rw [← normSq_eq_norm_sq, normSq_apply, Real.cos_sub]
  simp only [structureFactor, add_re, add_im, one_re, one_im, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im, zero_add]
  linear_combination Real.sin_sq_add_cos_sq θ₁ + Real.sin_sq_add_cos_sq θ₂

/-- The dispersive bands lie above the flat one. -/
theorem neg_two_le_kagome_band (θ₁ θ₂ : ℝ) : -2 ≤ 1 - ‖structureFactor θ₁ θ₂‖ := by
  have h : ‖structureFactor θ₁ θ₂‖ ^ 2 ≤ 3 ^ 2 := by
    rw [sq_norm_structureFactor]
    linear_combination 2 * Real.cos_le_one θ₁ + 2 * Real.cos_le_one θ₂
      + 2 * Real.cos_le_one (θ₁ - θ₂)
  have := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 h
  linarith

/-- **The flat band touches the next one exactly at `θ = 0`** modulo `2π`. -/
theorem kagome_band_eq_neg_two_iff (θ₁ θ₂ : ℝ) :
    1 - ‖structureFactor θ₁ θ₂‖ = -2 ↔ Real.cos θ₁ = 1 ∧ Real.cos θ₂ = 1 := by
  have h : 1 - ‖structureFactor θ₁ θ₂‖ = -2 ↔ ‖structureFactor θ₁ θ₂‖ ^ 2 = 3 ^ 2 := by
    rw [sq_eq_sq₀ (norm_nonneg _) (by norm_num)]
    constructor <;> intro h <;> linarith
  rw [h, sq_norm_structureFactor]
  constructor
  · intro h
    have a := Real.cos_le_one θ₁
    have b := Real.cos_le_one θ₂
    have c := Real.cos_le_one (θ₁ - θ₂)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨a, b⟩
    have s : ∀ t, Real.cos t = 1 → Real.sin t = 0 := fun t ht => by
      exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [Real.sin_sq, ht, one_pow, sub_self])
    rw [Real.cos_sub, a, b, s _ a, s _ b]
    ring

/-! ### Localized states -/

/-- A state whose sum vanishes around every atom of the honeycomb lattice has the energy
`-2`. -/
theorem kagomeHopping_eq_neg_two_of_vertex_sums {ψ : (ℤ × ℤ) × Fin 3 → ℂ}
    (hA : ∀ x, ∑ j, ψ (x, j) = 0) (hB : ∀ y, ∑ j, ψ (y - bondShift j, j) = 0) :
    kagomeHopping ψ = (-2 : ℂ) • ψ := by
  funext ⟨x, i⟩
  rw [kagomeHopping_apply, sum_erase_eq_sub (mem_univ i), sum_erase_eq_sub (mem_univ i),
    hA, hB, add_sub_cancel_right, Pi.smul_apply, smul_eq_mul]
  ring

/-- The state on the six bonds of one hexagon, with alternating signs. -/
def hexagonState : (ℤ × ℤ) × Fin 3 → ℂ :=
  Pi.single ((0, 0), 1) 1 - Pi.single ((1, -1), 2) 1 + Pi.single ((1, -1), 0) 1
    - Pi.single ((0, -1), 1) 1 + Pi.single ((0, -1), 2) 1 - Pi.single ((0, 0), 0) 1

theorem hexagonState_ne_zero : hexagonState ≠ 0 := by
  intro h
  have := congrFun h ((0, 0), 1)
  simp [hexagonState] at this

/-- **A localized state of the flat band**: alternating signs around a hexagon. -/
theorem kagomeHopping_hexagonState : kagomeHopping hexagonState = (-2 : ℂ) • hexagonState := by
  have sA : ∀ (a x : ℤ × ℤ) (k : Fin 3),
      ∑ j, (Pi.single (a, k) (1 : ℂ) : (ℤ × ℤ) × Fin 3 → ℂ) (x, j)
        = if x = a then 1 else 0 := by
    intro a x k
    simp [Pi.single_apply, Prod.mk.injEq, ite_and]
  have sB : ∀ (a y : ℤ × ℤ) (k : Fin 3),
      ∑ j, (Pi.single (a, k) (1 : ℂ) : (ℤ × ℤ) × Fin 3 → ℂ) (y - bondShift j, j)
        = if y = a + bondShift k then 1 else 0 := by
    intro a y k
    rw [Fintype.sum_eq_single k fun j hj => by simp [hj]]
    simp [Pi.single_apply, sub_eq_iff_eq_add]
  refine kagomeHopping_eq_neg_two_of_vertex_sums (fun x => ?_) fun y => ?_
  · simp only [hexagonState, Pi.add_apply, Pi.sub_apply, sum_add_distrib, sum_sub_distrib, sA]
    ring
  · simp only [hexagonState, Pi.add_apply, Pi.sub_apply, sum_add_distrib, sum_sub_distrib, sB]
    have e : ((1, -1) : ℤ × ℤ) + bondShift 2 = (0, 0) + bondShift 1
        ∧ ((0, -1) : ℤ × ℤ) + bondShift 1 = (1, -1) + bondShift 0
        ∧ ((0, -1) : ℤ × ℤ) + bondShift 2 = (0, 0) + bondShift 0 := by decide
    rw [e.1, e.2.1, e.2.2]
    ring

end PhysicsMath.CondensedMatter.BandGeometry

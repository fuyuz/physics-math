module

public import PhysicsMath.StatisticalMechanics.IsingModel.Sharpness.Graph

/-!
# The inequality of Simon and Lieb

For a finite set `S` of sites containing `w` and a site `z` outside `S`, every correlation between
`w` and `z` passes through the boundary of `S`:
`⟨σ_w σ_z⟩_Λ ≤ ∑_{x ∈ S, y ∉ S, x ~ y} tanh β ⟨σ_w σ_x⟩_S ⟨σ_y σ_z⟩_Λ`,
where `⟨·⟩_S` is the state with free boundary conditions on `S`. It follows from the switching
lemma for random currents. In the sum each pair `(x, y)` is the bond `b` between them.

The quantity `φ_β(S)` of Duminil-Copin and Tassion is the sum of the coefficients with `w = 0`.

## Physical assumptions
- The nearest-neighbour ferromagnetic Ising model.

## Main definitions
- `boundaryBonds`: the bonds with exactly one end in `S`
- `insideEnd`, `outsideEnd`: their two ends
- `phi`: `φ_β(S)`

## Main results
- `simon_lieb_twoPoint`: the inequality with free boundary conditions on `Λ`
- `simon_lieb_lattice`: the same in the graph with a ghost, which contains the case of plus
  boundary conditions on `Λ`

## References
- B. Simon, *Correlation inequalities and the decay of correlations in ferromagnets*, Commun. Math.
  Phys. **77**, 111 (1980); E. H. Lieb, *A refinement of Simon's correlation inequality*, Commun.
  Math. Phys. **77**, 127 (1980)
- H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Commun. Math. Phys. **343**, 725 (2016), arXiv:1502.03050
-/

@[expose] public section

open Real Finset PhysicsMath.Mathematics
open scoped NNReal symmDiff

namespace PhysicsMath.StatisticalMechanics.IsingModel

variable {d : ℕ} {Λ S : Finset (Site d)} {β : ℝ}

/-- The bonds with exactly one end in `S`. -/
def boundaryBonds (S : Finset (Site d)) : Finset (Bond d) :=
  (bonds S).filter fun b => ¬(b.1 ∈ S ↔ b.head ∈ S)

/-- The end in `S` of a boundary bond. -/
def insideEnd (S : Finset (Site d)) (b : Bond d) : Site d := if b.1 ∈ S then b.1 else b.head

/-- The end outside `S` of a boundary bond. -/
def outsideEnd (S : Finset (Site d)) (b : Bond d) : Site d := if b.1 ∈ S then b.head else b.1

theorem mem_boundaryBonds {b : Bond d} : b ∈ boundaryBonds S ↔ ¬(b.1 ∈ S ↔ b.head ∈ S) := by
  rw [boundaryBonds, mem_filter, mem_bonds]
  exact ⟨fun h => h.2, fun h => ⟨by tauto, h⟩⟩

theorem insideEnd_mem {b : Bond d} (hb : b ∈ boundaryBonds S) : insideEnd S b ∈ S := by
  rw [mem_boundaryBonds] at hb
  unfold insideEnd
  split_ifs with h
  exacts [h, by tauto]

theorem outsideEnd_notMem {b : Bond d} (hb : b ∈ boundaryBonds S) : outsideEnd S b ∉ S := by
  rw [mem_boundaryBonds] at hb
  unfold outsideEnd
  split_ifs with h
  exacts [by tauto, h]

/-- `φ_β(S) = ∑_{x ∈ S, y ∉ S, x ~ y} tanh β ⟨σ_0 σ_x⟩_S`: how strongly the origin is correlated
with the boundary of `S`, seen from the outside. -/
noncomputable def phi (β : ℝ) (S : Finset (Site d)) : ℝ :=
  ∑ b ∈ boundaryBonds S, tanh β * twoPoint S β 0 (insideEnd S b)

theorem phi_nonneg (hβ : 0 ≤ β) (S : Finset (Site d)) : 0 ≤ phi β S :=
  sum_nonneg fun _ _ => mul_nonneg (tanh_nonneg_of_nonneg hβ) (twoPoint_nonneg hβ _ _ _)

/-- The vertices of the graph of `Λ` for the sites of `S`. -/
private def vertexSet (Λ S : Finset (Site d)) : Finset (Option Λ) :=
  univ.filter fun o => ∃ z : Λ, o = some z ∧ z.1 ∈ S

private theorem latticeVertex_mem_vertexSet (hS : S ⊆ Λ) (x : Site d) :
    latticeVertex Λ x ∈ vertexSet Λ S ↔ x ∈ S := by
  by_cases hx : x ∈ Λ
  · simp [vertexSet, latticeVertex_of_mem hx]
  · simp [vertexSet, latticeVertex_of_notMem hx, mt (@hS x) hx]

private theorem none_notMem_vertexSet : (none : Option Λ) ∉ vertexSet Λ S := by
  simp [vertexSet]

/-- **The inequality of Simon and Lieb** for the graph of `Λ` with arbitrary bond couplings `K`
that are equal to `β` inside `S`. The vertex `v` may be the ghost. -/
theorem simon_lieb_lattice (hS : S ⊆ Λ) (hβ : 0 ≤ β) (K : Bond d → ℝ≥0)
    (hK : ∀ b : Bond d, b.1 ∈ S → b.head ∈ S → K b = β.toNNReal) {w : Site d} (hw : w ∈ S)
    (v : Option Λ) (hv : ∀ x ∈ S, v ≠ latticeVertex Λ x) :
    latticeCorr Λ K 0 (latticeVertex Λ w) v
      ≤ ∑ b ∈ boundaryBonds S, tanh (K b) * twoPoint S β w (insideEnd S b)
          * latticeCorr Λ K 0 (latticeVertex Λ (outsideEnd S b)) v := by
  have hvS : v ∉ vertexSet Λ S := by
    rw [vertexSet, mem_filter]
    rintro ⟨-, z, rfl, hz⟩
    exact hv z.1 hz (latticeVertex_of_mem z.2).symm
  have h := simon_lieb (ends := latticeEnds Λ) (J := latticeCoupling Λ K 0)
    ((latticeVertex_mem_vertexSet hS w).mpr hw) hvS
  refine h.trans ?_
  -- The couplings inside `S`.
  have hin : innerCoupling (latticeEnds Λ) (vertexSet Λ S) (latticeCoupling Λ K 0)
      = latticeCoupling Λ (insideCoupling S β) 0 := by
    funext e
    cases e with
    | inl b =>
      have hiff : (.inl b : LatticeEdge Λ) ∈ innerEdges (latticeEnds Λ) (vertexSet Λ S)
          ↔ b.1.1 ∈ S ∧ b.1.head ∈ S := by
        rw [innerEdges, mem_filter]
        simp only [latticeEnds, Sum.elim_inl, mem_univ, true_and, latticeVertex_mem_vertexSet hS]
      unfold innerCoupling restrictCoupling
      simp only [hiff, latticeCoupling, Sum.elim_inl, insideCoupling]
      split_ifs with h
      exacts [hK _ h.1 h.2, rfl]
    | inr x =>
      unfold innerCoupling restrictCoupling
      simp [latticeCoupling]
  have hfield : ∀ x : Λ, tanh ((latticeCoupling Λ K 0 (.inr x) : ℝ≥0) : ℝ) = 0 := fun x => by
    simp [latticeCoupling]
  rw [hin, sum_filter, Fintype.sum_sum_type,
    sum_eq_zero (s := (univ : Finset Λ)) fun x _ => by rw [hfield]; simp, add_zero]
  -- The bonds that leave `S`.
  have hsub : boundaryBonds S ⊆ bonds Λ := (filter_subset _ _).trans (bonds_mono hS)
  have hterm : ∀ b : bonds Λ,
      (if Crosses (latticeEnds Λ) (vertexSet Λ S) (.inl b) then
        tanh (latticeCoupling Λ K 0 (.inl b))
          * currentCorr (latticeEnds Λ) (latticeCoupling Λ (insideCoupling S β) 0)
            ({latticeVertex Λ w} ∆ {innerEnd (latticeEnds Λ) (vertexSet Λ S) (.inl b)})
          * currentCorr (latticeEnds Λ) (latticeCoupling Λ K 0)
            ({outerEnd (latticeEnds Λ) (vertexSet Λ S) (.inl b)} ∆ {v})
      else 0)
      = if b.1 ∈ boundaryBonds S then
          tanh (K b.1) * twoPoint S β w (insideEnd S b.1)
            * latticeCorr Λ K 0 (latticeVertex Λ (outsideEnd S b.1)) v
        else 0 := by
    intro b
    have hiff : Crosses (latticeEnds Λ) (vertexSet Λ S) (.inl b) ↔ b.1 ∈ boundaryBonds S := by
      simp [Crosses, latticeEnds, latticeVertex_mem_vertexSet hS, mem_boundaryBonds]
    by_cases hb : b.1 ∈ boundaryBonds S
    swap
    · rw [ite_eq_right (mt hiff.mp hb), ite_eq_right hb]
    have hin' : innerEnd (latticeEnds Λ) (vertexSet Λ S) (.inl b)
        = latticeVertex Λ (insideEnd S b.1) := by
      simp only [innerEnd, latticeEnds, Sum.elim_inl, latticeVertex_mem_vertexSet hS, insideEnd]
      split <;> rfl
    have hout : outerEnd (latticeEnds Λ) (vertexSet Λ S) (.inl b)
        = latticeVertex Λ (outsideEnd S b.1) := by
      simp only [outerEnd, latticeEnds, Sum.elim_inl, latticeVertex_mem_vertexSet hS, outsideEnd]
      split <;> rfl
    rw [ite_eq_left (hiff.mpr hb), ite_eq_left hb, hin', hout,
      ← latticeCorr_inner hS hβ hw (insideEnd_mem hb)]
    rfl
  rw [sum_congr rfl fun b _ => hterm b,
    sum_coe_sort (bonds Λ) fun b => if b ∈ boundaryBonds S then
      tanh (K b) * twoPoint S β w (insideEnd S b)
        * latticeCorr Λ K 0 (latticeVertex Λ (outsideEnd S b)) v else 0,
    sum_ite_mem, inter_eq_right.mpr hsub]

/-- **The inequality of Simon and Lieb** with free boundary conditions on `Λ`. -/
theorem simon_lieb_twoPoint (hS : S ⊆ Λ) (hβ : 0 ≤ β) {w z : Site d} (hw : w ∈ S) (hz : z ∉ S) :
    twoPoint Λ β w z
      ≤ ∑ b ∈ boundaryBonds S,
          tanh β * twoPoint S β w (insideEnd S b) * twoPoint Λ β (outsideEnd S b) z := by
  have hsum : 0 ≤ ∑ b ∈ boundaryBonds S,
      tanh β * twoPoint S β w (insideEnd S b) * twoPoint Λ β (outsideEnd S b) z :=
    sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (tanh_nonneg_of_nonneg hβ)
      (twoPoint_nonneg hβ _ _ _)) (twoPoint_nonneg hβ _ _ _)
  by_cases hzΛ : z ∈ Λ
  swap
  · rwa [twoPoint_of_notMem_right hzΛ]
  rw [← latticeCorr_inner subset_rfl hβ (hS hw) hzΛ]
  have hne : ∀ x ∈ S, latticeVertex Λ z ≠ latticeVertex Λ x := fun x hx h => by
    rw [latticeVertex_of_mem hzΛ, latticeVertex_of_mem (hS hx), Option.some.injEq,
      Subtype.mk.injEq] at h
    exact hz (h ▸ hx)
  refine (simon_lieb_lattice hS hβ (insideCoupling Λ β) (fun b h1 h2 => ?_) hw _ hne).trans
    (sum_le_sum fun b hb => ?_)
  · exact ite_eq_left ⟨hS h1, hS h2⟩
  by_cases hout : outsideEnd S b ∈ Λ
  · have hin : insideEnd S b ∈ Λ := hS (insideEnd_mem hb)
    have hK : insideCoupling Λ β b = β.toNNReal := by
      refine ite_eq_left ?_
      unfold insideEnd at hin
      unfold outsideEnd at hout
      split_ifs at hin hout
      exacts [⟨hin, hout⟩, ⟨hout, hin⟩]
    rw [hK, Real.coe_toNNReal β hβ, latticeCorr_inner subset_rfl hβ hout hzΛ]
  · have hK : insideCoupling Λ β b = 0 := by
      refine ite_eq_right fun h => hout ?_
      unfold outsideEnd
      split
      exacts [h.2, h.1]
    rw [hK, NNReal.coe_zero, tanh_zero, zero_mul, zero_mul]
    exact mul_nonneg (mul_nonneg (tanh_nonneg_of_nonneg hβ) (twoPoint_nonneg hβ _ _ _))
      (twoPoint_nonneg hβ _ _ _)

end PhysicsMath.StatisticalMechanics.IsingModel

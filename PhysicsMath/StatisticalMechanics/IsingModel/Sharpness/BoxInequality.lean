module

public import PhysicsMath.StatisticalMechanics.IsingModel.Sharpness.Critical
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The differential inequality in a box with a magnetic field

The magnetization in the box `[-n, n]^d` with free boundary conditions and a magnetic field `h`
satisfies the differential inequality of Duminil-Copin and Tassion, which follows from the random
currents. It is used in `SquareRoot.lean`.

## Physical assumptions
- The nearest-neighbour ferromagnetic Ising model; a magnetic field `h` multiplies the energy by
  `-∑ h σ_x`, with the inverse temperature included in `h`.

## Main definitions
- `fieldMagnetization d n β h`: the mean spin at the origin in the box

## References
- H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Commun. Math. Phys. **343**, 725 (2016), arXiv:1502.03050
-/

@[expose] public section

open Real Finset Filter Topology MeasureTheory PhysicsMath.Mathematics
open scoped NNReal symmDiff

namespace PhysicsMath.StatisticalMechanics.IsingModel

variable {d n m : ℕ} {β : ℝ} {h : ℝ≥0}

/-- The mean spin at the origin in the box `[-n, n]^d` with free boundary conditions and the
magnetic field `h`. -/
noncomputable def fieldMagnetization (d n : ℕ) (β : ℝ) (h : ℝ≥0) : ℝ :=
  latticeCorr (box d n) (insideCoupling (box d n) β) h (latticeVertex (box d n) 0) none

/-- The origin lies in every box. -/
theorem zero_mem_box (d n : ℕ) : (0 : Site d) ∈ box d n :=
  mem_box.mpr fun _ => by simp

/-- A box with its origin moved to `y` inside a larger graph: the correlation of `y` with the ghost
is at most that of the origin in any couplings that dominate the translated ones. -/
theorem box_embedding_le {y : Site d} (hy : y ∈ box d n)
    (hsub : ∀ z ∈ box d n, z - y ∈ box d m) (J' : LatticeEdge (box d m) → ℝ≥0)
    (hbond : ∀ b : bonds (box d m), b.1.1 + y ∈ box d n → b.1.head + y ∈ box d n →
      β.toNNReal ≤ J' (.inl b))
    (hfield : ∀ x : box d m, x.1 + y ∈ box d n → h ≤ J' (.inr x)) :
    latticeCorr (box d n) (insideCoupling (box d n) β) h (latticeVertex (box d n) y) none
      ≤ currentCorr (latticeEnds (box d m)) J'
        ({latticeVertex (box d m) 0} ∆ {none}) := by
  classical
  set φ : Option (box d n) → Option (box d m) :=
    Option.map fun z => ⟨z.1 - y, hsub z.1 z.2⟩ with hφdef
  have hφ : Function.Injective φ := Option.map_injective fun a b hab =>
    Subtype.ext (sub_left_injective (congrArg Subtype.val hab))
  have hbmem : ∀ b : bonds (box d n), ((b.1.1 - y, b.1.2) : Bond d) ∈ bonds (box d m) := by
    intro b
    have hhead : Bond.head (b.1.1 - y, b.1.2) = b.1.head - y := by
      simp only [Bond.head]; exact sub_add_eq_add_sub _ _ _
    rw [mem_bonds, hhead]
    exact (mem_bonds.mp b.2).imp (hsub _) (hsub _)
  set ψ : LatticeEdge (box d n) → LatticeEdge (box d m) :=
    Sum.map (fun b => ⟨(b.1.1 - y, b.1.2), hbmem b⟩) fun x => ⟨x.1 - y, hsub x.1 x.2⟩ with hψdef
  have hψ : Function.Injective ψ := by
    refine Sum.map_injective.mpr ⟨fun a b hab => ?_, fun a b hab => ?_⟩
    · have := Prod.ext_iff.mp (congrArg Subtype.val hab)
      exact Subtype.ext (Prod.ext (sub_left_injective this.1) this.2)
    · exact Subtype.ext (sub_left_injective (congrArg Subtype.val hab))
  set J := latticeCoupling (box d n) (insideCoupling (box d n) β) h with hJ
  have hvert : ∀ z ∈ box d n, φ (latticeVertex (box d n) z) = latticeVertex (box d m) (z - y) :=
    fun z hz => by
      rw [latticeVertex_of_mem hz, latticeVertex_of_mem (hsub z hz)]
      rfl
  have hinner : ∀ b : bonds (box d n), J (.inl b) ≠ 0 → b.1.1 ∈ box d n ∧ b.1.head ∈ box d n :=
    fun b hb => by
      by_contra hc
      exact hb (by simp [hJ, latticeCoupling, insideCoupling, hc])
  have hmain := currentCorr_le_of_embedding (latticeEnds (box d n)) (latticeEnds (box d m)) J J'
    φ hφ ψ (univ.filter fun e => J e ≠ 0) hψ.injOn (fun e he => ?_) (fun e he => ?_)
    (fun e he => by simpa using he) (latticeVertex (box d n) y) none
  · rw [hvert y hy, sub_self] at hmain
    exact hmain
  · have he' := (mem_filter.mp he).2
    cases e with
    | inl b =>
      have hb := hinner b he'
      have hhead : Bond.head (b.1.1 - y, b.1.2) = b.1.head - y := by
        simp only [Bond.head]; exact sub_add_eq_add_sub _ _ _
      simp only [hψdef, Sum.map_inl, latticeEnds, Sum.elim_inl, hhead, hvert _ hb.1,
        hvert _ hb.2]
    | inr x =>
      simp only [hψdef, Sum.map_inr, latticeEnds, Sum.elim_inr, hφdef, Option.map_some,
        Option.map_none]
  · have he' := (mem_filter.mp he).2
    cases e with
    | inl b =>
      have hb := hinner b he'
      have hhead : Bond.head (b.1.1 - y, b.1.2) = b.1.head - y := by
        simp only [Bond.head]; exact sub_add_eq_add_sub _ _ _
      have hJb : J (.inl b) = β.toNNReal := by
        simp only [hJ, latticeCoupling, Sum.elim_inl, insideCoupling, ite_eq_left hb]
      rw [hJb]
      refine hbond _ ?_ ?_
      · change b.1.1 - y + y ∈ box d n
        rw [sub_add_cancel]; exact hb.1
      · change Bond.head (b.1.1 - y, b.1.2) + y ∈ box d n
        rw [hhead, sub_add_cancel]; exact hb.2
    | inr x =>
      refine hfield _ ?_
      change x.1 - y + y ∈ box d n
      rw [sub_add_cancel]; exact x.2

/-- A translate of the box inside a larger one gives a smaller correlation. -/
private theorem latticeCorr_le_fieldMagnetization {y : Site d} (hy : y ∈ box d n)
    (hsub : ∀ z ∈ box d n, z - y ∈ box d m) :
    latticeCorr (box d n) (insideCoupling (box d n) β) h (latticeVertex (box d n) y) none
      ≤ fieldMagnetization d m β h := by
  refine box_embedding_le hy hsub _ (fun b _ _ => ?_) fun x _ => le_rfl
  have hb : b.1.1 ∈ box d m ∧ b.1.head ∈ box d m → _ := fun hc =>
    (ite_eq_left hc : insideCoupling (box d m) β b.1 = β.toNNReal)
  refine (hb ?_).ge
  rename_i h1 h2
  have key : ∀ z : Site d, z + y ∈ box d n → z ∈ box d m := fun z hz => by
    simpa using hsub _ hz
  exact ⟨key _ h1, key _ h2⟩

theorem fieldMagnetization_mono (hnm : n ≤ m) :
    fieldMagnetization d n β h ≤ fieldMagnetization d m β h :=
  latticeCorr_le_fieldMagnetization (zero_mem_box d n) fun z hz => by
    rw [sub_zero]; exact box_mono hnm hz

theorem fieldMagnetization_nonneg : 0 ≤ fieldMagnetization d n β h := latticeCorr_nonneg _ _ _ _

theorem fieldMagnetization_le_one : fieldMagnetization d n β h ≤ 1 := latticeCorr_le_one _ _ _ _

theorem fieldMagnetization_pos (hh : h ≠ 0) : 0 < fieldMagnetization d n β h := by
  have he := currentCorr_pos_of_edge (latticeEnds (box d n))
    (latticeCoupling (box d n) (insideCoupling (box d n) β) h) (.inr ⟨0, zero_mem_box d n⟩) hh
  unfold fieldMagnetization latticeCorr
  rwa [latticeVertex_of_mem (zero_mem_box d n)]

/-! ### The differential inequality in the box -/

/-- The truncated correlation of the origin with the site `x`. -/
noncomputable def fieldCov (d n : ℕ) (β : ℝ) (h : ℝ≥0) (x : Site d) : ℝ :=
  latticeCorr (box d n) (insideCoupling (box d n) β) h (latticeVertex (box d n) 0)
      (latticeVertex (box d n) x)
    - fieldMagnetization d n β h
      * latticeCorr (box d n) (insideCoupling (box d n) β) h (latticeVertex (box d n) x) none

private theorem fieldCov_nonneg (x : Site d) : 0 ≤ fieldCov d n β h x := by
  have htr := characterExpect_mul_le
    (K := fun e => (latticeCoupling (box d n) (insideCoupling (box d n) β) h e : ℝ))
    (χ := fun e => setChar (edgeSet (latticeEnds (box d n)) e)) (fun e => NNReal.coe_nonneg _)
    (setChar ({latticeVertex (box d n) 0} ∆ {none}))
    (setChar ({latticeVertex (box d n) x} ∆ {none}))
  have hmul : ∀ σ : Option (box d n) → ℤˣ,
      signValue (setChar ({latticeVertex (box d n) 0} ∆ {none}) σ)
        * signValue (setChar ({latticeVertex (box d n) x} ∆ {none}) σ)
        = signValue (setChar ({latticeVertex (box d n) 0} ∆ {latticeVertex (box d n) x}) σ) := by
    intro σ
    rw [← map_mul, setChar_pair, setChar_pair, setChar_pair, mul_mul_mul_comm,
      Int.units_mul_self, mul_one]
  simp only [hmul] at htr
  exact sub_nonneg.mpr htr

/-- The derivative of the magnetization with respect to `β`. -/
noncomputable def fieldDeriv (d n : ℕ) (β : ℝ) (h : ℝ≥0) : ℝ :=
  ∑ e ∈ (univ.filter fun b : bonds (box d n) =>
      b.1.1 ∈ box d n ∧ b.1.head ∈ box d n).image
      (Sum.inl : bonds (box d n) → LatticeEdge (box d n)),
    (currentCorr (latticeEnds (box d n))
        (latticeCoupling (box d n) (insideCoupling (box d n) β) h)
        (({latticeVertex (box d n) 0} ∆ {none}) ∆ edgeSet (latticeEnds (box d n)) e)
      - currentCorr (latticeEnds (box d n))
          (latticeCoupling (box d n) (insideCoupling (box d n) β) h)
          ({latticeVertex (box d n) 0} ∆ {none})
        * currentCorr (latticeEnds (box d n))
          (latticeCoupling (box d n) (insideCoupling (box d n) β) h)
          (edgeSet (latticeEnds (box d n)) e))

private theorem couplingAt_bonds (t : ℝ) :
    couplingAt ((univ.filter fun b : bonds (box d n) =>
        b.1.1 ∈ box d n ∧ b.1.head ∈ box d n).image Sum.inl)
      (latticeCoupling (box d n) (fun _ => 0) h) t
      = latticeCoupling (box d n) (insideCoupling (box d n) t) h := by
  funext e
  cases e with
  | inl b => simp [couplingAt, latticeCoupling, insideCoupling]
  | inr x => simp [couplingAt, latticeCoupling]

/-- The magnetization in the box is differentiable in `β`, with the derivative `fieldDeriv`. -/
theorem hasDerivAt_fieldMagnetization {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => fieldMagnetization d n s h) (fieldDeriv d n t h) t := by
  have hder := hasDerivAt_currentCorr (ends := latticeEnds (box d n))
    ((univ.filter fun b : bonds (box d n) =>
      b.1.1 ∈ box d n ∧ b.1.head ∈ box d n).image Sum.inl)
    (latticeCoupling (box d n) (fun _ => 0) h)
    ({latticeVertex (box d n) 0} ∆ {none}) ht
  simp only [couplingAt_bonds] at hder
  exact hder

/-- The correlations in the box are continuous in `β`. -/
theorem continuous_fieldCorr (A : Finset (Option (box d n))) :
    Continuous fun t => currentCorr (latticeEnds (box d n))
      (latticeCoupling (box d n) (insideCoupling (box d n) t) h) A := by
  refine continuous_currentCorr _ _ (fun e => ?_) _
  cases e with
  | inl b =>
    simp only [latticeCoupling, Sum.elim_inl, insideCoupling]
    split
    exacts [continuous_real_toNNReal, continuous_const]
  | inr x => exact continuous_const

private theorem continuous_fieldDeriv : Continuous fun t => fieldDeriv d n t h :=
  continuous_finsetSum _ fun _ _ => (continuous_fieldCorr _).sub
    ((continuous_fieldCorr _).mul (continuous_fieldCorr _))

/-- The edges of the lattice with both ends in `Λ`. -/
private def insideEdges (Λ : Finset (Site d)) : Finset (LatticeEdge Λ) :=
  (univ.filter fun b : bonds Λ => b.1.1 ∈ Λ ∧ b.1.head ∈ Λ).image Sum.inl

/-- The sites of `Λ` outside of the cluster `C`. -/
private def outsideCluster (Λ : Finset (Site d)) (C : Finset (Option Λ)) : Finset (Site d) :=
  Λ.filter fun x => latticeVertex Λ x ∉ C

/-- **The bound for one cluster** of the ghost vertex that does not contain the origin: `1/β` is at
most the sum over the crossing edges inside `Λ` plus the two-point functions at the bonds that
leave `Λ`. The two-point functions of the sites outside of the cluster are current correlations. -/
private theorem one_div_le_crossing_add_boundary (hβ : 0 < β)
    (hφ : ∀ S : Finset (Site d), (0 : Site d) ∈ S → 1 ≤ phi β S) {Λ : Finset (Site d)}
    (h0 : (0 : Site d) ∈ Λ) {C : Finset (Option Λ)}
    (hC : C ∈ separating (none : Option Λ) (latticeVertex Λ 0)) :
    1 / β ≤ (∑ e ∈ insideEdges Λ with Crosses (latticeEnds Λ) C e,
          currentCorr (latticeEnds Λ) (innerCoupling (latticeEnds Λ) Cᶜ
              (latticeCoupling Λ (insideCoupling Λ β) h))
            ({latticeVertex Λ 0} ∆ {innerEnd (latticeEnds Λ) Cᶜ e}))
        + ∑ b ∈ boundaryBonds Λ, (if insideEnd Λ b ∈ outsideCluster Λ C then
            twoPoint (outsideCluster Λ C) β 0 (insideEnd Λ b) else 0)
      ∧ ∀ x ∈ outsideCluster Λ C, twoPoint (outsideCluster Λ C) β 0 x
          = currentCorr (latticeEnds Λ) (innerCoupling (latticeEnds Λ) Cᶜ
              (latticeCoupling Λ (insideCoupling Λ β) h))
            ({latticeVertex Λ 0} ∆ {latticeVertex Λ x}) := by
  set ends := latticeEnds Λ with hends
  set J := latticeCoupling Λ (insideCoupling Λ β) h with hJ
  set F : Finset (LatticeEdge Λ) := insideEdges Λ with hF
  set o := latticeVertex Λ 0 with ho
  set out : Finset (Bond d) := (boundaryBonds Λ) with hout
  set S : Finset (Option Λ) → Finset (Site d) := fun C => outsideCluster Λ C with hS
  set bdry : Finset (Option Λ) → ℝ := fun C =>
    ∑ b ∈ out, if insideEnd Λ b ∈ S C then twoPoint (S C) β 0 (insideEnd Λ b) else 0 with hbdry
  obtain ⟨hg, hoC⟩ := mem_separating.mp hC
  have hSΛ : S C ⊆ Λ := filter_subset _ _
  have h0S : (0 : Site d) ∈ S C := mem_filter.mpr ⟨h0, hoC⟩
  have hmem : ∀ x, latticeVertex Λ x ∈ Cᶜ ↔ x ∈ S C := fun x => by
    by_cases hx : x ∈ Λ
    · simp [hS, outsideCluster, hx]
    · simp [hS, outsideCluster, hx, latticeVertex_of_notMem hx, hg]
  have hin : innerCoupling ends Cᶜ J = latticeCoupling Λ (insideCoupling (S C) β) 0 := by
    funext e
    cases e with
    | inl b =>
      have hiff : (.inl b : LatticeEdge Λ) ∈ innerEdges ends Cᶜ
          ↔ b.1.1 ∈ S C ∧ b.1.head ∈ S C := by
        rw [innerEdges, mem_filter]
        simp only [hends, latticeEnds, Sum.elim_inl, mem_univ, true_and, hmem]
      unfold innerCoupling restrictCoupling
      simp only [hiff, hJ, latticeCoupling, Sum.elim_inl, insideCoupling]
      split_ifs with h1 h2
      exacts [rfl, absurd ⟨hSΛ h1.1, hSΛ h1.2⟩ h2, rfl]
    | inr x =>
      have hnot : (.inr x : LatticeEdge Λ) ∉ innerEdges ends Cᶜ := fun hx => by
        rw [innerEdges, mem_filter] at hx
        exact mem_compl.mp hx.2.2 hg
      unfold innerCoupling restrictCoupling
      rw [ite_eq_right hnot]
      rfl
  have htp : ∀ x ∈ S C, twoPoint (S C) β 0 x
      = currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {latticeVertex Λ x}) := by
    intro x hx
    rw [hin, ← latticeCorr_inner hSΛ hβ.le h0S hx]
    rfl
  refine ⟨?_, htp⟩
  have hcross : ∀ b : bonds Λ, b.1.1 ∈ Λ → b.1.head ∈ Λ →
      (Crosses ends C (.inl b) ↔ b.1 ∈ boundaryBonds (S C)) := fun b _ _ => by
    rw [mem_boundaryBonds, ← hmem, ← hmem]
    simp only [Crosses, hends, latticeEnds, Sum.elim_inl, mem_compl]
    tauto
  -- The sum over the edges is the part of `φ` inside the box.
  have hsum : ∑ e ∈ F with Crosses ends C e,
        currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {innerEnd ends Cᶜ e})
      = ∑ b ∈ boundaryBonds (S C) with b.1 ∈ Λ ∧ Bond.head b ∈ Λ,
          twoPoint (S C) β 0 (insideEnd (S C) b) := by
    have hsub : (boundaryBonds (S C)).filter (fun b => b.1 ∈ Λ ∧ Bond.head b ∈ Λ) ⊆ bonds Λ :=
      fun b hb => mem_bonds.mpr (.inl (mem_filter.mp hb).2.1)
    have hterm : ∀ b : bonds Λ,
        (if b.1.1 ∈ Λ ∧ b.1.head ∈ Λ then
          (if Crosses ends C (.inl b) then
            currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {innerEnd ends Cᶜ (.inl b)})
          else 0) else 0)
        = if b.1 ∈ (boundaryBonds (S C)).filter (fun b => b.1 ∈ Λ ∧ Bond.head b ∈ Λ) then
            twoPoint (S C) β 0 (insideEnd (S C) b.1) else 0 := by
      intro b
      by_cases hbΛ : b.1.1 ∈ Λ ∧ b.1.head ∈ Λ
      swap
      · rw [ite_eq_right hbΛ, ite_eq_right fun hc : b.1 ∈ (boundaryBonds (S C)).filter
          (fun b => b.1 ∈ Λ ∧ Bond.head b ∈ Λ) => hbΛ (mem_filter.mp hc).2]
      rw [ite_eq_left hbΛ]
      have hiff := hcross b hbΛ.1 hbΛ.2
      by_cases hb : b.1 ∈ boundaryBonds (S C)
      swap
      · rw [ite_eq_right (mt hiff.mp hb), ite_eq_right fun hc => hb (mem_filter.mp hc).1]
      have he : innerEnd ends Cᶜ (.inl b) = latticeVertex Λ (insideEnd (S C) b.1) := by
        simp only [innerEnd, hends, latticeEnds, Sum.elim_inl, hmem, insideEnd]
        split <;> rfl
      rw [ite_eq_left (hiff.mpr hb), ite_eq_left (mem_filter.mpr ⟨hb, hbΛ⟩), he,
        htp _ (insideEnd_mem hb)]
    rw [sum_filter, hF, insideEdges, sum_image fun a _ b _ hab => Sum.inl_injective hab, sum_filter,
      sum_congr rfl fun b _ => hterm b,
      sum_coe_sort (bonds Λ) fun b =>
        if b ∈ (boundaryBonds (S C)).filter (fun b => b.1 ∈ Λ ∧ Bond.head b ∈ Λ) then
          twoPoint (S C) β 0 (insideEnd (S C) b) else 0,
      sum_ite_mem, inter_eq_right.mpr hsub]
  -- The rest of `φ` consists of bonds that leave the box.
  have hrest : ∑ b ∈ boundaryBonds (S C) with ¬(b.1 ∈ Λ ∧ Bond.head b ∈ Λ),
        twoPoint (S C) β 0 (insideEnd (S C) b) ≤ bdry C := by
    have hsame : ∀ b ∈ (boundaryBonds (S C)).filter (fun b => ¬(b.1 ∈ Λ ∧ Bond.head b ∈ Λ)),
        b ∈ out ∧ insideEnd Λ b = insideEnd (S C) b ∧ insideEnd Λ b ∈ S C := by
      intro b hb
      obtain ⟨hb, hnot⟩ := mem_filter.mp hb
      have hin' := insideEnd_mem hb
      have hinΛ := hSΛ hin'
      have h1 := mem_boundaryBonds.mp hb
      have hbΛ : ¬(b.1 ∈ Λ ↔ b.head ∈ Λ) := fun hiff => by
        refine hnot ?_
        unfold insideEnd at hinΛ
        split_ifs at hinΛ
        exacts [⟨hinΛ, hiff.mp hinΛ⟩, ⟨hiff.mpr hinΛ, hinΛ⟩]
      have heq : insideEnd Λ b = insideEnd (S C) b := by
        unfold insideEnd at hinΛ ⊢
        by_cases hbS : b.1 ∈ S C
        · rw [ite_eq_left hbS, ite_eq_left (hSΛ hbS)]
        · rw [ite_eq_right hbS] at hinΛ ⊢
          exact ite_eq_right fun hc => hbΛ (iff_of_true hc hinΛ)
      exact ⟨mem_boundaryBonds.mpr hbΛ, heq, heq ▸ hin'⟩
    rw [hbdry]
    dsimp only
    refine le_trans (le_of_eq (sum_congr rfl fun b hb => ?_))
      (sum_le_sum_of_subset_of_nonneg (fun b hb => (hsame b hb).1) fun b _ _ => ?_)
    · obtain ⟨-, heq, hmemS⟩ := hsame b hb
      rw [ite_eq_left hmemS, heq]
    · split
      exacts [twoPoint_nonneg hβ.le _ _ _, le_rfl]
  have hphi := hφ (S C) h0S
  rw [phi, ← mul_sum,
    ← sum_filter_add_sum_filter_not (boundaryBonds (S C)) (fun b => b.1 ∈ Λ ∧ Bond.head b ∈ Λ)]
    at hphi
  rw [hsum, div_le_iff₀ hβ]
  have hnn : ∀ P : Bond d → Prop, [DecidablePred P] →
      0 ≤ ∑ b ∈ boundaryBonds (S C) with P b, twoPoint (S C) β 0 (insideEnd (S C) b) :=
    fun P _ => sum_nonneg fun _ _ => twoPoint_nonneg hβ.le _ _ _
  refine hphi.trans ((mul_le_mul (tanh_le_self hβ.le) (add_le_add_right hrest _)
    (add_nonneg (hnn _) (hnn _)) hβ.le).trans_eq (mul_comm _ _))

/-- **The boundary terms** of the clusters are bounded by the truncated correlations of the origin
with the sites of the boundary of the box. -/
private theorem sum_boundary_mul_clusterProb_le
    (htp : ∀ C ∈ separating (none : Option (box d (n + 1))) (latticeVertex (box d (n + 1)) 0),
      ∀ x ∈ outsideCluster (box d (n + 1)) C, twoPoint (outsideCluster (box d (n + 1)) C) β 0 x
        = currentCorr (latticeEnds (box d (n + 1)))
            (innerCoupling (latticeEnds (box d (n + 1))) Cᶜ
              (latticeCoupling (box d (n + 1)) (insideCoupling (box d (n + 1)) β) h))
            ({latticeVertex (box d (n + 1)) 0} ∆ {latticeVertex (box d (n + 1)) x})) :
    ∑ C ∈ separating (none : Option (box d (n + 1))) (latticeVertex (box d (n + 1)) 0),
        (∑ b ∈ boundaryBonds (box d (n + 1)),
          (if insideEnd (box d (n + 1)) b ∈ outsideCluster (box d (n + 1)) C then
            twoPoint (outsideCluster (box d (n + 1)) C) β 0 (insideEnd (box d (n + 1)) b) else 0))
          * clusterProb (latticeEnds (box d (n + 1)))
              (latticeCoupling (box d (n + 1)) (insideCoupling (box d (n + 1)) β) h) none C
      ≤ 2 * d * ∑ x ∈ box d (n + 1) \ box d n, fieldCov d (n + 1) β h x := by
  set N := n + 1 with hN
  set Λ := box d N with hΛ
  set ends := latticeEnds Λ with hends
  set J := latticeCoupling Λ (insideCoupling Λ β) h with hJ
  set o := latticeVertex Λ 0 with ho
  set out : Finset (Bond d) := (boundaryBonds Λ) with hout
  set S : Finset (Option Λ) → Finset (Site d) := fun C => outsideCluster Λ C with hS
  set bdry : Finset (Option Λ) → ℝ := fun C =>
    ∑ b ∈ out, if insideEnd Λ b ∈ S C then twoPoint (S C) β 0 (insideEnd Λ b) else 0 with hbdry
  have hle : ∀ b ∈ out, ∑ C ∈ separating (none : Option Λ) o,
        (if insideEnd Λ b ∈ S C then twoPoint (S C) β 0 (insideEnd Λ b) else 0)
          * clusterProb ends J none C
      ≤ fieldCov d N β h (insideEnd Λ b) := by
    intro b hb
    set x := insideEnd Λ b with hx
    have hxΛ : x ∈ Λ := insideEnd_mem hb
    have hmain := sum_clusterProb_mul_corr_le (ends := ends) (J := J) none o
      (latticeVertex Λ x)
    refine le_trans (le_of_eq ?_) hmain
    rw [sum_filter]
    refine sum_congr rfl fun C hC => ?_
    have hiff : x ∈ S C ↔ latticeVertex Λ x ∉ C := by simp [hS, outsideCluster, hxΛ]
    by_cases hxS : x ∈ S C
    · rw [ite_eq_left hxS, ite_eq_left (hiff.mp hxS), htp C hC x hxS]
    · rw [ite_eq_right hxS, ite_eq_right (mt hiff.mpr hxS), zero_mul]
  have hcomm : ∑ C ∈ separating (none : Option Λ) o, bdry C * clusterProb ends J none C
      = ∑ b ∈ out, ∑ C ∈ separating (none : Option Λ) o,
        (if insideEnd Λ b ∈ S C then twoPoint (S C) β 0 (insideEnd Λ b) else 0)
          * clusterProb ends J none C := by
    simp only [hbdry, sum_mul]
    exact Finset.sum_comm
  rw [hcomm]
  refine (sum_le_sum hle).trans ?_
  set f : Site d → ℝ := fun x => if x ∈ box d N \ box d n then fieldCov d N β h x else 0 with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => by
    simp only [hf]; split
    exacts [fieldCov_nonneg x, le_rfl]
  have h1 : ∑ b ∈ out, fieldCov d N β h (insideEnd Λ b) = ∑ b ∈ out, f (insideEnd Λ b) :=
    sum_congr rfl fun b hb => by
      have := insideEnd_box_mem (L := n) hb
      simp only [hf]
      exact (ite_eq_left this).symm
  rw [h1]
  refine (sum_boundaryBonds_le _ f hf0).trans_eq ?_
  rw [hf, sum_ite_mem, inter_eq_right.mpr sdiff_subset]

/-- The differential inequality in a box of side `2n`, with the boundary terms. -/
theorem one_sub_sq_div_le (hβ : 0 < β)
    (hφ : ∀ S : Finset (Site d), (0 : Site d) ∈ S → 1 ≤ phi β S) :
    (1 - fieldMagnetization d (n + 1) β h ^ 2) / β
      ≤ fieldMagnetization d (2 * (n + 1)) β h * fieldDeriv d (n + 1) β h
        + 2 * d * ∑ x ∈ box d (n + 1) \ box d n, fieldCov d (n + 1) β h x := by
  set N := n + 1 with hN
  set Λ := box d N with hΛ
  set ends := latticeEnds Λ with hends
  set J := latticeCoupling Λ (insideCoupling Λ β) h with hJ
  set F : Finset (LatticeEdge Λ) := insideEdges Λ with hF
  set o := latticeVertex Λ 0 with ho
  have h0 : (0 : Site d) ∈ Λ := zero_mem_box d N
  -- The mean spins at the ends of the bonds are at most that of the origin in the double box.
  have hineq := sum_clusterProb_le_deriv (ends := ends) (J := J) none o F
    (c := fieldMagnetization d (2 * N) β h) fieldMagnetization_nonneg fun e he v hv => by
      obtain ⟨b, hb, rfl⟩ := mem_image.mp (show e ∈ insideEdges Λ from he)
      have hb := (mem_filter.mp hb).2
      have hend : ∀ y ∈ Λ, currentCorr ends J ({latticeVertex Λ y} ∆ {none})
          ≤ fieldMagnetization d (2 * N) β h := fun y hy =>
        latticeCorr_le_fieldMagnetization hy fun z hz => mem_box.mpr fun i => by
          have h1 := mem_box.mp hz i
          have h2 := mem_box.mp hy i
          have h3 := abs_sub (z i) (y i)
          rw [Pi.sub_apply]
          push_cast
          lia
      rcases hv with rfl | rfl
      exacts [hend _ hb.1, hend _ hb.2]
  -- The bonds that leave the box.
  set out : Finset (Bond d) := (boundaryBonds Λ) with hout
  set S : Finset (Option Λ) → Finset (Site d) := outsideCluster Λ with hS
  set bdry : Finset (Option Λ) → ℝ := fun C =>
    ∑ b ∈ out, if insideEnd Λ b ∈ S C then twoPoint (S C) β 0 (insideEnd Λ b) else 0 with hbdry
  have hcluster := fun C (hC : C ∈ separating (none : Option Λ) o) =>
    one_div_le_crossing_add_boundary (h := h) hβ hφ h0 hC
  -- The boundary terms are truncated correlations of the origin with the sites of the boundary.
  have hbound : ∑ C ∈ separating (none : Option Λ) o, bdry C * clusterProb ends J none C
      ≤ 2 * d * ∑ x ∈ box d N \ box d n, fieldCov d N β h x :=
    sum_boundary_mul_clusterProb_le fun C hC => (hcluster C hC).2
  have hsum := sum_le_sum fun C (hC : C ∈ separating (none : Option Λ) o) =>
    mul_le_mul_of_nonneg_right (hcluster C hC).1 (clusterProb_nonneg (ends := ends) (J := J) none C)
  simp only [add_mul] at hsum
  rw [sum_add_distrib, ← mul_sum, sum_clusterProb] at hsum
  have h2 := hsum.trans (add_le_add hineq hbound)
  rw [one_div, inv_mul_eq_div] at h2
  exact h2

end PhysicsMath.StatisticalMechanics.IsingModel

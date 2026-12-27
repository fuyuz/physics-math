module

public import PhysicsMath.StatisticalMechanics.IsingModel.Sharpness.Critical
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The mean field square root bound

For every `β ≥ β_c` the spontaneous magnetization satisfies `m⁺_d(β) ≥ √(1 - β_c²/β²)`, so it
grows at least like `(β - β_c)^{1/2}`, the mean field behaviour. This is the proof of
Duminil-Copin and Tassion: free boundary conditions and a magnetic field `h` in the box
`[-n, n]^d`, the differential inequality of the random currents, the concavity of the
magnetization in the field (Griffiths, Hurst and Sherman) to remove the boundary terms, and then
`n → ∞` followed by `h → 0`.

Not covered: the continuity of the magnetization at `β_c` (known: Aizenman, Duminil-Copin and
Sidoravicius for `d = 3`; the bound here is only from below), an upper bound of the same order and
the critical exponents, the exact value of `β_c(3)`, and the uniqueness of Gibbs measures on the
infinite lattice.

## Physical assumptions
- The nearest-neighbour ferromagnetic Ising model; a magnetic field `h` multiplies the energy by
  `-∑ h σ_x`, with the inverse temperature included in `h`.

## Main results
- `sqrt_le_spontaneousMagnetization`: `√((β² - β_c²)/β²) ≤ m⁺_d(β)` for `β ≥ β_c`

## References
- H. Duminil-Copin, V. Tassion, Commun. Math. Phys. **343**, 725 (2016), arXiv:1502.03050
- R. B. Griffiths, C. A. Hurst, S. Sherman, J. Math. Phys. **11**, 790 (1970)
- M. Aizenman, D. J. Barsky, R. Fernández, J. Stat. Phys. **47**, 343 (1987)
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

private theorem zero_mem_box (d n : ℕ) : (0 : Site d) ∈ box d n :=
  mem_box.mpr fun _ => by simp

/-- A box with its origin moved to `y` inside a larger graph: the correlation of `y` with the ghost
is at most that of the origin in any couplings that dominate the translated ones. -/
private theorem box_embedding_le {y : Site d} (hy : y ∈ box d n)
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
private noncomputable def fieldCov (d n : ℕ) (β : ℝ) (h : ℝ≥0) (x : Site d) : ℝ :=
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
private noncomputable def fieldDeriv (d n : ℕ) (β : ℝ) (h : ℝ≥0) : ℝ :=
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

private theorem hasDerivAt_fieldMagnetization {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => fieldMagnetization d n s h) (fieldDeriv d n t h) t := by
  have hder := hasDerivAt_currentCorr (ends := latticeEnds (box d n))
    ((univ.filter fun b : bonds (box d n) =>
      b.1.1 ∈ box d n ∧ b.1.head ∈ box d n).image Sum.inl)
    (latticeCoupling (box d n) (fun _ => 0) h)
    ({latticeVertex (box d n) 0} ∆ {none}) ht
  simp only [couplingAt_bonds] at hder
  exact hder

private theorem continuous_fieldCorr (A : Finset (Option (box d n))) :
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

/-- The differential inequality in a box of side `2n`, with the boundary terms. -/
private theorem one_sub_sq_div_le (hβ : 0 < β)
    (hφ : ∀ S : Finset (Site d), (0 : Site d) ∈ S → 1 ≤ phi β S) :
    (1 - fieldMagnetization d (n + 1) β h ^ 2) / β
      ≤ fieldMagnetization d (2 * (n + 1)) β h * fieldDeriv d (n + 1) β h
        + 2 * d * ∑ x ∈ box d (n + 1) \ box d n, fieldCov d (n + 1) β h x := by
  set N := n + 1 with hN
  set Λ := box d N with hΛ
  set ends := latticeEnds Λ with hends
  set J := latticeCoupling Λ (insideCoupling Λ β) h with hJ
  set F : Finset (LatticeEdge Λ) :=
    (univ.filter fun b : bonds Λ => b.1.1 ∈ Λ ∧ b.1.head ∈ Λ).image Sum.inl with hF
  set o := latticeVertex Λ 0 with ho
  have h0 : (0 : Site d) ∈ Λ := zero_mem_box d N
  -- The mean spins at the ends of the bonds are at most that of the origin in the double box.
  have hineq := sum_clusterProb_le_deriv (ends := ends) (J := J) none o F
    (c := fieldMagnetization d (2 * N) β h) fieldMagnetization_nonneg fun e he v hv => by
      obtain ⟨b, hb, rfl⟩ := mem_image.mp he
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
  set S : Finset (Option Λ) → Finset (Site d) := fun C =>
    Λ.filter fun x => latticeVertex Λ x ∉ C with hS
  set bdry : Finset (Option Λ) → ℝ := fun C =>
    ∑ b ∈ out, if insideEnd Λ b ∈ S C then twoPoint (S C) β 0 (insideEnd Λ b) else 0 with hbdry
  have hcluster : ∀ C ∈ separating (none : Option Λ) o,
      1 / β ≤ (∑ e ∈ F with Crosses ends C e,
          currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {innerEnd ends Cᶜ e}))
        + bdry C
      ∧ ∀ x ∈ S C, twoPoint (S C) β 0 x
          = currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {latticeVertex Λ x}) := by
    intro C hC
    obtain ⟨hg, hoC⟩ := mem_separating.mp hC
    have hSΛ : S C ⊆ Λ := filter_subset _ _
    have h0S : (0 : Site d) ∈ S C := mem_filter.mpr ⟨h0, hoC⟩
    have hmem : ∀ x, latticeVertex Λ x ∈ Cᶜ ↔ x ∈ S C := fun x => by
      by_cases hx : x ∈ Λ
      · simp [hS, hx]
      · simp [hS, hx, latticeVertex_of_notMem hx, hg]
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
      rw [sum_filter, hF, sum_image fun a _ b _ hab => Sum.inl_injective hab, sum_filter,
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
  -- The boundary terms are truncated correlations of the origin with the sites of the boundary.
  have hbound : ∑ C ∈ separating (none : Option Λ) o, bdry C * clusterProb ends J none C
      ≤ 2 * d * ∑ x ∈ box d N \ box d n, fieldCov d N β h x := by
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
      have hiff : x ∈ S C ↔ latticeVertex Λ x ∉ C := by simp [hS, hxΛ]
      by_cases hxS : x ∈ S C
      · rw [ite_eq_left hxS, ite_eq_left (hiff.mp hxS), (hcluster C hC).2 x hxS]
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
  have hsum := sum_le_sum fun C (hC : C ∈ separating (none : Option Λ) o) =>
    mul_le_mul_of_nonneg_right (hcluster C hC).1 (clusterProb_nonneg (ends := ends) (J := J) none C)
  simp only [add_mul] at hsum
  rw [sum_add_distrib, ← mul_sum, sum_clusterProb] at hsum
  have h2 := hsum.trans (add_le_add hineq hbound)
  rw [one_div, inv_mul_eq_div] at h2
  exact h2

/-! ### Concavity in the field -/

/-- The fields on the outer shell of the box set to `t`. -/
private noncomputable def shellCoupling (d n : ℕ) (β : ℝ) (h : ℝ≥0) (t : ℝ) :
    LatticeEdge (box d (n + 1)) → ℝ≥0 :=
  couplingAt ((univ.filter fun x : box d (n + 1) => x.1 ∉ box d n).image Sum.inr)
    (latticeCoupling (box d (n + 1)) (insideCoupling (box d (n + 1)) β) h) t

private theorem shellCoupling_self :
    shellCoupling d n β h h
      = latticeCoupling (box d (n + 1)) (insideCoupling (box d (n + 1)) β) h := by
  funext e
  cases e with
  | inl b => simp [shellCoupling, couplingAt, latticeCoupling]
  | inr x => simp [shellCoupling, couplingAt, latticeCoupling]

/-- **Removing the boundary terms** with the inequality of Griffiths, Hurst and Sherman: the
truncated correlations with the outer shell add up to at most the change of the magnetization with
the size of the box, divided by the field. -/
private theorem mul_sum_fieldCov_le (hh : h ≠ 0) :
    (h : ℝ) * ∑ x ∈ box d (n + 1) \ box d n, fieldCov d (n + 1) β h x
      ≤ fieldMagnetization d (n + 1) β h - fieldMagnetization d n β h := by
  set Λ := box d (n + 1) with hΛ
  set ends := latticeEnds Λ with hends
  set o := latticeVertex Λ 0 with ho
  set T : Finset Λ := univ.filter fun x => x.1 ∉ box d n with hT
  set G : Finset (LatticeEdge Λ) := T.image Sum.inr with hG
  set J := latticeCoupling Λ (insideCoupling Λ β) h with hJ
  set c : ℝ → Finset (Option Λ) → ℝ := fun t A => currentCorr ends (couplingAt G J t) A with hc
  set k : ℝ → ℝ := fun t => c t ({o} ∆ {none}) with hk
  set k' : ℝ → ℝ := fun t =>
    ∑ x ∈ T, (c t ({o} ∆ {some x}) - c t ({o} ∆ {none}) * c t ({some x} ∆ {none})) with hk'
  have hedge : ∀ x : Λ, edgeSet ends (.inr x) = ({some x} ∆ {none} : Finset (Option Λ)) :=
    fun x => rfl
  have hinj : Set.InjOn (Sum.inr : Λ → LatticeEdge Λ) T := fun a _ b _ hab =>
    Sum.inr_injective hab
  have hthrough : ∀ a z : Option Λ,
      (({a} : Finset (Option Λ)) ∆ {none}) ∆ ({z} ∆ {none}) = {a} ∆ {z} := fun a z => by
    rw [symmDiff_comm ({z} : Finset (Option Λ)), symmDiff_assoc, symmDiff_symmDiff_cancel_left]
  have hder : ∀ t, 0 < t → ∀ A : Finset (Option Λ), HasDerivAt (fun s => c s A)
      (∑ z ∈ T, (c t (A ∆ ({some z} ∆ {none})) - c t A * c t ({some z} ∆ {none}))) t := by
    intro t ht A
    have h1 := hasDerivAt_currentCorr (ends := ends) G J A ht
    rwa [hG, sum_image hinj] at h1
  have hk1 : ∀ t, 0 < t → HasDerivAt k (k' t) t := fun t ht => by
    refine (hder t ht _).congr_deriv (sum_congr rfl fun z _ => ?_)
    rw [hthrough]
  -- The derivative decreases, by the inequality of Griffiths, Hurst and Sherman.
  have hk2 : AntitoneOn k' (Set.Ioi 0) := by
    have hD : ∀ t, 0 < t → ∃ D, HasDerivAt k' D t ∧ D ≤ 0 := by
      intro t ht
      have h1 := HasDerivAt.fun_sum (u := T) fun x (_ : x ∈ T) =>
        (hder t ht ({o} ∆ {some x})).sub
          ((hder t ht ({o} ∆ {none})).mul (hder t ht ({some x} ∆ {none})))
      refine ⟨_, h1, sum_nonpos fun x _ => ?_⟩
      rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_nonpos fun z _ => ?_
      have hghs := griffiths_hurst_sherman (ends := ends) (couplingAt G J t) o (some x) (some z)
        none
      rw [hthrough, hthrough]
      change _ ≤ _ at hghs
      simp only [hc]
      nlinarith [hghs]
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0) (f' := fun t => deriv k' t)
      (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
    · obtain ⟨D, hD, -⟩ := hD t ht
      exact hD.continuousAt.continuousWithinAt
    · rw [interior_Ioi] at ht ⊢
      obtain ⟨D, hD, -⟩ := hD t ht
      exact (hD.deriv ▸ hD).hasDerivWithinAt
    · rw [interior_Ioi] at ht
      obtain ⟨D, hD, hD0⟩ := hD t ht
      rwa [hD.deriv]
  -- The smaller box is contained in the box with a weaker field on the shell.
  have hsmall : ∀ s : ℝ, fieldMagnetization d n β h ≤ k s := by
    intro s
    refine box_embedding_le (m := n + 1) (zero_mem_box d n)
      (fun z hz => by rw [sub_zero]; exact box_mono (Nat.le_succ n) hz) _ (fun b h1 h2 => ?_)
      fun x hx => ?_
    · rw [add_zero] at h1 h2
      have hb : b.1.1 ∈ Λ ∧ b.1.head ∈ Λ :=
        ⟨box_mono (Nat.le_succ n) h1, box_mono (Nat.le_succ n) h2⟩
      have : (.inl b : LatticeEdge Λ) ∉ G := by simp [hG]
      unfold couplingAt
      rw [ite_eq_right this]
      exact (ite_eq_left hb : insideCoupling Λ β b.1 = β.toNNReal).ge
    · rw [add_zero] at hx
      have : (.inr x : LatticeEdge Λ) ∉ G := fun hc => by
        obtain ⟨y, hy, heq⟩ := mem_image.mp hc
        rw [Sum.inr_injective heq] at hy
        exact (mem_filter.mp hy).2 hx
      unfold couplingAt
      rw [ite_eq_right this]
      exact le_rfl
  have hhpos : (0 : ℝ) < h := by
    exact_mod_cast pos_iff_ne_zero.mpr hh
  have hself : couplingAt G J h = J := shellCoupling_self
  have hkh : k h = fieldMagnetization d (n + 1) β h := by
    simp only [hk, hc, hself]
    rfl
  have hmain : ∀ s ∈ Set.Ioo (0 : ℝ) h,
      (h - s) * k' h ≤ fieldMagnetization d (n + 1) β h - fieldMagnetization d n β h := by
    intro s hs
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope k k' hs.2
      (fun t ht => (hk1 t (hs.1.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => hk1 t (hs.1.trans ht.1))
    have hle := hk2 (hs.1.trans hξ.1) hhpos hξ.2.le
    rw [hslope, le_div_iff₀ (sub_pos.mpr hs.2)] at hle
    rw [mul_comm]
    exact hle.trans (by rw [hkh]; exact sub_le_sub_left (hsmall s) _)
  have hlim : (h : ℝ) * k' h
      ≤ fieldMagnetization d (n + 1) β h - fieldMagnetization d n β h := by
    have ht : Tendsto (fun s : ℝ => (h - s) * k' h) (𝓝[>] 0) (𝓝 ((h - 0) * k' h)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (((tendsto_const_nhds.sub tendsto_id).mul tendsto_const_nhds))
    rw [sub_zero] at ht
    exact le_of_tendsto ht (by filter_upwards [Ioo_mem_nhdsGT hhpos] with s hs using hmain s hs)
  refine le_trans (le_of_eq (congrArg _ ?_)) hlim
  -- The derivative at `h` is the sum over the shell.
  simp only [hk', hc, hself]
  refine (sum_bij (fun x _ => x.1) (fun x hx => ?_) (fun a _ b _ hab => Subtype.ext hab)
    (fun x hx => ?_) fun x _ => ?_).symm
  · exact mem_sdiff.mpr ⟨x.2, (mem_filter.mp hx).2⟩
  · replace hx := Finset.mem_sdiff.mp hx
    exact ⟨⟨x, hx.1⟩, mem_filter.mpr ⟨mem_univ _, hx.2⟩, rfl⟩
  · unfold fieldCov fieldMagnetization latticeCorr
    rw [latticeVertex_of_mem x.2]

/-! ### The limits -/

/-- The magnetization with field in a large box with free boundary conditions is at most that in a
fixed box with plus boundary conditions. -/
private theorem fieldMagnetization_le_plus {L : ℕ} (hL : L ≤ n) :
    fieldMagnetization d n β h
      ≤ latticeCorr (box d L) (fun _ => β.toNNReal) h (latticeVertex (box d L) 0) none := by
  classical
  set Λ := box d n with hΛ
  set Λ' := box d L with hΛ'
  have hsub : Λ' ⊆ Λ := box_mono hL
  set f : Option Λ → Option Λ' := fun u => u.elim none fun x => latticeVertex Λ' x.1 with hf
  have hfsurj : Function.Surjective f := fun u => by
    cases u with
    | none => exact ⟨none, rfl⟩
    | some x => exact ⟨some ⟨x.1, hsub x.2⟩, latticeVertex_of_mem x.2⟩
  have hfv : ∀ z, f (latticeVertex Λ z) = latticeVertex Λ' z := fun z => by
    by_cases hz : z ∈ Λ
    · rw [latticeVertex_of_mem hz]; rfl
    · rw [latticeVertex_of_notMem hz, latticeVertex_of_notMem (mt (@hsub z) hz)]
      rfl
  set J := latticeCoupling Λ (insideCoupling Λ β) h with hJ
  set ends₂ : LatticeEdge Λ → Option Λ' × Option Λ' :=
    fun e => (f (latticeEnds Λ e).1, f (latticeEnds Λ e).2) with hends₂
  have h1 := currentCorr_le_identify (latticeEnds Λ) J f hfsurj (latticeVertex Λ 0) none
  rw [hfv, show f none = none from rfl] at h1
  change _ ≤ currentCorr ends₂ J ({latticeVertex Λ' 0} ∆ {none}) at h1
  refine h1.trans ?_
  -- Loops carry no weight; the other edges are edges of the smaller box.
  set s : Finset (LatticeEdge Λ) := univ.filter fun e => J e ≠ 0 ∧ (ends₂ e).1 ≠ (ends₂ e).2
    with hs
  set J₂ : LatticeEdge Λ → ℝ≥0 := fun e => if e ∈ s then J e else 0 with hJ₂
  have hloops : currentCorr ends₂ J (({latticeVertex Λ' 0} : Finset (Option Λ')) ∆ {none})
      = currentCorr ends₂ J₂ ({latticeVertex Λ' 0} ∆ {none}) := by
    have hw : ∀ σ : Option Λ' → ℤˣ,
        characterWeight (fun e => (J e : ℝ)) (fun e => setChar (edgeSet ends₂ e)) σ
          = exp (∑ e, ((J e : ℝ) - J₂ e))
            * characterWeight (fun e => (J₂ e : ℝ)) (fun e => setChar (edgeSet ends₂ e)) σ := by
      intro σ
      unfold characterWeight
      rw [← exp_add, ← sum_add_distrib]
      refine congrArg _ (sum_congr rfl fun e _ => ?_)
      by_cases he : e ∈ s
      · simp [hJ₂, he]
      have h2 : J e = 0 ∨ (ends₂ e).1 = (ends₂ e).2 := by
        by_contra hc
        rw [not_or] at hc
        exact he (mem_filter.mpr ⟨mem_univ _, hc.1, hc.2⟩)
      rcases h2 with h2 | h2
      · simp [hJ₂, he, h2]
      · have : setChar (edgeSet ends₂ e) σ = 1 := by
          rw [edgeSet, setChar_pair, h2, Int.units_mul_self]
        simp [hJ₂, he, this]
    unfold currentCorr characterExpect
    simp only [hw, mul_left_comm _ (exp _), ← mul_sum]
    rw [mul_div_mul_left _ _ (exp_pos _).ne']
  rw [hloops]
  have h0' : (0 : Site d) ∈ Λ' := zero_mem_box d L
  set J' := latticeCoupling Λ' (fun _ => β.toNNReal) h with hJ'
  -- A bond that is not a loop touches the smaller box.
  have hbond : ∀ b : bonds Λ, (.inl b : LatticeEdge Λ) ∈ s → b.1 ∈ bonds Λ' := by
    intro b hb
    have h2 := (mem_filter.mp hb).2.2
    simp only [hends₂, latticeEnds, Sum.elim_inl, hfv] at h2
    by_contra hc
    rw [mem_bonds, not_or] at hc
    exact h2 (by rw [latticeVertex_of_notMem hc.1, latticeVertex_of_notMem hc.2])
  have hfield : ∀ x : Λ, (.inr x : LatticeEdge Λ) ∈ s → x.1 ∈ Λ' := by
    intro x hx
    have h2 := (mem_filter.mp hx).2.2
    simp only [hends₂, latticeEnds, Sum.elim_inr] at h2
    by_contra hc
    exact h2 (latticeVertex_of_notMem hc)
  set ψ : LatticeEdge Λ → LatticeEdge Λ' := Sum.elim
    (fun b => if hb : b.1 ∈ bonds Λ' then .inl ⟨b.1, hb⟩ else .inr ⟨0, h0'⟩)
    (fun x => if hx : x.1 ∈ Λ' then .inr ⟨x.1, hx⟩ else .inr ⟨0, h0'⟩) with hψ
  have hψl : ∀ b : bonds Λ, ∀ hb : (.inl b : LatticeEdge Λ) ∈ s,
      ψ (.inl b) = .inl ⟨b.1, hbond b hb⟩ := fun b hb => dite_eq_left (hbond b hb)
  have hψr : ∀ x : Λ, ∀ hx : (.inr x : LatticeEdge Λ) ∈ s,
      ψ (.inr x) = .inr ⟨x.1, hfield x hx⟩ := fun x hx => dite_eq_left (hfield x hx)
  have hinj : Set.InjOn ψ s := by
    intro a ha b hb hab
    rw [mem_coe] at ha hb
    rcases a with a | a <;> rcases b with b | b
    · rw [hψl a ha, hψl b hb] at hab
      simp only [Sum.inl.injEq, Subtype.mk.injEq] at hab
      rw [Subtype.ext hab]
    · rw [hψl a ha, hψr b hb] at hab; exact absurd hab (by simp)
    · rw [hψr a ha, hψl b hb] at hab; exact absurd hab (by simp)
    · rw [hψr a ha, hψr b hb] at hab
      simp only [Sum.inr.injEq, Subtype.mk.injEq] at hab
      rw [Subtype.ext hab]
  have hmain := currentCorr_le_of_embedding ends₂ (latticeEnds Λ') J₂ J' id Function.injective_id
    ψ s hinj (fun e he => ?_) (fun e he => ?_) (fun e he => ite_eq_right he)
    (latticeVertex Λ' 0) none
  · exact hmain
  · rcases e with b | x
    · rw [hψl b he]
      simp only [latticeEnds, Sum.elim_inl, hends₂, hfv, id]
    · rw [hψr x he]
      simp only [latticeEnds, Sum.elim_inr, hends₂, id]
      exact Prod.ext (latticeVertex_of_mem (hfield x he)).symm rfl
  · rw [hJ₂]
    dsimp only
    rw [ite_eq_left he]
    rcases e with b | x
    · rw [hψl b he]
      simp only [hJ, hJ', latticeCoupling, Sum.elim_inl, insideCoupling]
      split
      exacts [le_rfl, zero_le]
    · rw [hψr x he]
      simp only [hJ, hJ', latticeCoupling, Sum.elim_inr, le_refl]

/-- **The square root bound with a magnetic field**, in the limit of large boxes. -/
private theorem sq_mul_one_sub_le {β₀ : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β) (hh : h ≠ 0)
    (hφ : ∀ S : Finset (Site d), (0 : Site d) ∈ S → 1 ≤ phi β₀ S) {M : ℝ → ℝ}
    (hM : ∀ t, 0 ≤ t → Tendsto (fun n => fieldMagnetization d n t h) atTop (𝓝 (M t)))
    (hMpos : ∀ t, 0 ≤ t → 0 < M t) :
    β ^ 2 * (1 - M β ^ 2) ≤ β₀ ^ 2 := by
  have hhpos : (0 : ℝ) < h := by
    exact_mod_cast pos_iff_ne_zero.mpr hh
  set a : ℕ → ℝ → ℝ := fun n t => fieldMagnetization d (n + 1) t h with ha
  set b : ℕ → ℝ → ℝ := fun n t => fieldMagnetization d (2 * (n + 1)) t h with hb
  set err : ℕ → ℝ → ℝ := fun n t =>
    2 * d * ((fieldMagnetization d (n + 1) t h - fieldMagnetization d n t h) / h) with herr
  set e : ℕ → ℝ → ℝ := fun n t => 2 * t * (1 - a n t / b n t) + 2 * t ^ 2 * err n t with he
  set g : ℕ → ℝ → ℝ := fun n t => t ^ 2 * (1 - a n t ^ 2) with hg
  have hbpos : ∀ n t, 0 < b n t := fun n t => fieldMagnetization_pos hh
  have herr0 : ∀ n t, 0 ≤ t → 0 ≤ err n t := fun n t ht =>
    mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr
      (fieldMagnetization_mono (Nat.le_succ n))) hhpos.le)
  have hcont : ∀ m, Continuous fun t => fieldMagnetization d m t h := fun m =>
    continuous_fieldCorr _
  have hecont : ∀ n, Continuous (e n) := fun n => by
    simp only [he, herr, ha, hb]
    exact ((continuous_const.mul continuous_id).mul (continuous_const.sub
      ((hcont _).div (hcont _) fun t => (hbpos n t).ne'))).add
      ((continuous_const.mul (continuous_pow 2)).mul
        (continuous_const.mul (((hcont _).sub (hcont _)).div_const _)))
  -- The differential inequality for `g`.
  have hstep : ∀ n, g n β - g n β₀ ≤ ∫ t in β₀..β, e n t := by
    intro n
    set g' : ℝ → ℝ := fun t =>
      2 * t * (1 - a n t ^ 2) - t ^ 2 * (2 * a n t * fieldDeriv d (n + 1) t h) with hg'
    have hder : ∀ t, 0 < t → HasDerivAt (g n) (g' t) t := fun t ht => by
      have h1 := (hasDerivAt_pow 2 t).mul
        (((hasDerivAt_fieldMagnetization (d := d) (n := n + 1) (h := h) ht).pow 2).const_sub 1)
      refine h1.congr_deriv ?_
      simp only [hg', ha, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hβ
      (fun t ht => (hder t (hβ₀.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (hder t (hβ₀.trans ht.1)).hasDerivWithinAt)
      (hecont n).integrableOn_Icc fun t ht => ?_
    have ht0 : 0 < t := hβ₀.trans ht.1
    have hdi := one_sub_sq_div_le (d := d) (n := n) (h := h) ht0 fun S hS =>
      (hφ S hS).trans (phi_mono hβ₀.le ht.1.le S)
    have hcov := mul_sum_fieldCov_le (d := d) (n := n) (β := t) hh
    have hsum : 2 * d * ∑ x ∈ box d (n + 1) \ box d n, fieldCov d (n + 1) t h x ≤ err n t := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [le_div_iff₀ hhpos, mul_comm]
      exact hcov
    have hmono : a n t ≤ b n t := fieldMagnetization_mono (by lia)
    have ha0 : 0 ≤ a n t := fieldMagnetization_nonneg
    have ha1 : a n t ≤ 1 := fieldMagnetization_le_one
    set r := a n t / b n t with hr
    have hr0 : 0 ≤ r := div_nonneg ha0 (hbpos n t).le
    have hr1 : r ≤ 1 := (div_le_one (hbpos n t)).mpr hmono
    have hab : a n t = r * b n t := (div_mul_cancel₀ _ (hbpos n t).ne').symm
    set D := fieldDeriv d (n + 1) t h with hD
    have h1 : (1 - a n t ^ 2) / t - err n t ≤ b n t * D := by
      have := hdi.trans (add_le_add_right hsum _)
      simp only [ha, hb, hD]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg t)) hr0)
    have h3 : 2 * t ^ 2 * r * ((1 - a n t ^ 2) / t - err n t)
        = 2 * t * r * (1 - a n t ^ 2) - 2 * t ^ 2 * r * err n t := by
      have := ht0.ne'
      field_simp
    have h4 : 2 * t ^ 2 * r * (b n t * D) = t ^ 2 * (2 * a n t * D) := by
      rw [hab]; ring
    rw [h3, h4] at h2
    have h5 : 0 ≤ 1 - a n t ^ 2 := sub_nonneg.mpr (pow_le_one₀ ha0 ha1)
    have h6 : 2 * t * (1 - r) * (1 - a n t ^ 2) ≤ 2 * t * (1 - r) :=
      mul_le_of_le_one_right (mul_nonneg (by positivity) (sub_nonneg.mpr hr1))
        (by linarith [sq_nonneg (a n t)])
    have h7 : 2 * t ^ 2 * r * err n t ≤ 2 * t ^ 2 * err n t :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hr1) (herr0 n t ht0.le)
    simp only [hg', he, ← hr, ← hD]
    nlinarith
  -- The limit of large boxes.
  have hlim : ∀ t, 0 ≤ t → Tendsto (fun n => e n t) atTop (𝓝 0) := by
    intro t ht
    have h1 : Tendsto (fun n => a n t) atTop (𝓝 (M t)) :=
      (hM t ht).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => b n t) atTop (𝓝 (M t)) :=
      (hM t ht).comp (tendsto_atTop_mono (fun n => show n ≤ 2 * (n + 1) by lia) tendsto_id)
    have h3 := (((h1.sub (hM t ht)).div_const (h : ℝ)).const_mul (2 * d : ℝ)).const_mul (2 * t ^ 2)
    have h4 := ((h1.div h2 (hMpos t ht).ne').const_sub 1).const_mul (2 * t)
    have h5 := h4.add h3
    rw [div_self (hMpos t ht).ne', sub_self, sub_self, zero_div, mul_zero, mul_zero, mul_zero,
      add_zero] at h5
    exact h5
  have hint : Tendsto (fun n => ∫ t in β₀..β, e n t) atTop (𝓝 (∫ _t in β₀..β, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 2 * β + 2 * β ^ 2 * (2 * d * (1 / h)))
      (Eventually.of_forall fun n => (hecont n).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun t ht => ?_)
      intervalIntegrable_const (Eventually.of_forall fun t ht => ?_)
    all_goals
      rw [Set.uIoc_of_le hβ] at ht
      have ht0 : 0 < t := hβ₀.trans ht.1
    · have hmono : a n t ≤ b n t := fieldMagnetization_mono (by lia)
      have ha0 : 0 ≤ a n t := fieldMagnetization_nonneg
      have hr0 : 0 ≤ a n t / b n t := div_nonneg ha0 (hbpos n t).le
      have hr1 : a n t / b n t ≤ 1 := (div_le_one (hbpos n t)).mpr hmono
      have h1 : err n t ≤ 2 * d * (1 / h) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hhpos.le) (by positivity)
        have h2 : fieldMagnetization d (n + 1) t h ≤ 1 := fieldMagnetization_le_one
        have h3 : 0 ≤ fieldMagnetization d n t h := fieldMagnetization_nonneg
        linarith
      have h2 : 0 ≤ e n t := add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hr1))
        (mul_nonneg (by positivity) (herr0 n t ht0.le))
      rw [Real.norm_eq_abs, abs_of_nonneg h2]
      refine add_le_add ?_ (mul_le_mul (by gcongr; exact ht.2) h1 (herr0 n t ht0.le)
        (by positivity))
      calc 2 * t * (1 - a n t / b n t) ≤ 2 * t * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 2 * β := by linarith [ht.2]
    · exact hlim t ht0.le
  rw [intervalIntegral.integral_zero] at hint
  have hgβ : Tendsto (fun n => g n β - g n β₀) atTop
      (𝓝 (β ^ 2 * (1 - M β ^ 2) - β₀ ^ 2 * (1 - M β₀ ^ 2))) := by
    have h1 : ∀ t, 0 ≤ t → Tendsto (fun n => g n t) atTop (𝓝 (t ^ 2 * (1 - M t ^ 2))) :=
      fun t ht => ((((hM t ht).comp (tendsto_add_atTop_nat 1)).pow 2).const_sub 1).const_mul _
    exact (h1 β (hβ₀.le.trans hβ)).sub (h1 β₀ hβ₀.le)
  have h := le_of_tendsto_of_tendsto' hgβ hint hstep
  have h0 : β₀ ^ 2 * (1 - M β₀ ^ 2) ≤ β₀ ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) (by linarith [sq_nonneg (M β₀)])
  linarith

/-- **The mean field square root bound**: if `φ_{β₀}(S) ≥ 1` for every finite `S ∋ 0`, then
`β² (1 - m²) ≤ β₀²` for `m = ⟨σ_0⟩⁺` in every box, `β ≥ β₀`. -/
theorem sq_mul_one_sub_magnetization_le {β₀ : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β)
    (hφ : ∀ S : Finset (Site d), (0 : Site d) ∈ S → 1 ≤ phi β₀ S) (L : ℕ) :
    β ^ 2 * (1 - magnetization (box d L) 1 β ^ 2) ≤ β₀ ^ 2 := by
  have hβ0 : 0 ≤ β := hβ₀.le.trans hβ
  set P : ℝ≥0 → ℝ := fun h =>
    latticeCorr (box d L) (fun _ => β.toNNReal) h (latticeVertex (box d L) 0) none with hP
  -- With a field.
  have hfield : ∀ h : ℝ≥0, h ≠ 0 → β ^ 2 * (1 - P h ^ 2) ≤ β₀ ^ 2 := by
    intro h hh
    set M : ℝ → ℝ := fun t => ⨆ n, fieldMagnetization d n t h with hMdef
    have hbdd : ∀ t, BddAbove (Set.range fun n => fieldMagnetization d n t h) := fun t =>
      ⟨1, Set.forall_mem_range.mpr fun _ => fieldMagnetization_le_one⟩
    have hM : ∀ t, 0 ≤ t → Tendsto (fun n => fieldMagnetization d n t h) atTop (𝓝 (M t)) :=
      fun t ht => tendsto_atTop_ciSup (fun _ _ hnm => fieldMagnetization_mono hnm) (hbdd t)
    have hMpos : ∀ t, 0 ≤ t → 0 < M t := fun t _ =>
      (fieldMagnetization_pos (n := 0) hh).trans_le (le_ciSup (hbdd t) 0)
    have h1 := sq_mul_one_sub_le hβ₀ hβ hh hφ hM hMpos
    have h2 : M β ≤ P h := le_of_tendsto (hM β hβ0) (by
      filter_upwards [eventually_ge_atTop L] with n hn
      exact fieldMagnetization_le_plus hn)
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (sq_nonneg _)) h1
    exact pow_le_pow_left₀ (hMpos β hβ0).le h2 2
  -- The field tends to zero.
  have hcont : Continuous P := by
    refine continuous_currentCorr _ _ (fun e => ?_) _
    cases e with
    | inl b => exact continuous_const
    | inr x => exact continuous_id
  have h0 : P 0 = magnetization (box d L) 1 β := by
    simp only [hP]
    rw [latticeCorr_ghost_eq, magnetization, Real.coe_toNNReal β hβ0]
  have hlim : Tendsto (fun k : ℕ => β ^ 2 * (1 - P ((k : ℝ≥0) + 1)⁻¹ ^ 2)) atTop
      (𝓝 (β ^ 2 * (1 - P 0 ^ 2))) := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ≥0) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
    exact ((((hcont.tendsto 0).comp h1).pow 2).const_sub 1).const_mul _
  rw [← h0]
  exact le_of_tendsto' hlim fun k => hfield _ (by positivity)

/-- **The mean field lower bound for the spontaneous magnetization**:
`m⁺_d(β) ≥ √((β² - β_c²)/β²)` for `β ≥ β_c`. -/
theorem sqrt_le_spontaneousMagnetization (hd : 2 ≤ d) (hβ : criticalInverseTemperature d ≤ β) :
    √((β ^ 2 - criticalInverseTemperature d ^ 2) / β ^ 2) ≤ spontaneousMagnetization d β := by
  have hc := criticalInverseTemperature_pos hd
  have hβpos : 0 < β := hc.trans_le hβ
  refine le_ciInf fun L => ?_
  have h := sq_mul_one_sub_magnetization_le hc hβ (fun S hS =>
    one_le_phi_criticalInverseTemperature hd hS) L
  rw [sqrt_le_left (magnetization_nonneg _ hβpos.le), div_le_iff₀ (pow_pos hβpos 2)]
  linarith

end PhysicsMath.StatisticalMechanics.IsingModel

module

public import PhysicsMath.Mathematics.PlanarContours
public import PhysicsMath.StatisticalMechanics.Percolation.Lattice

/-!
# Percolation in two and more dimensions: the Peierls argument

If the cluster of the origin of `ℤ²` is finite, the bonds that leave it are closed and contain a
closed path of the dual lattice around the origin (`Mathematics/PlanarContours.lean`, also used
for the Ising model). There are at most `n 4ⁿ` such paths of length `n`, each closed with
probability `(1 - p)^n`. So there is percolation for `p` near `1`: `p_c < 1` for every `d ≥ 2`,
while `p_c = 1` on the line.

## Physical assumptions
- Bond percolation (`Percolation/Basic.lean`) on the nearest-neighbour bonds of `ℤ^d`.

## Main results
- `one_sub_le_theta_square`: `1 - 4q/(1 - 4q)² ≤ θ(p)` for `q = 1 - p < 1/4`
- `criticalProbability_latticeGraph_le`: `p_c ≤ 15/16` for `d ≥ 2`
- `criticalProbability_latticeGraph_mem_Ioo`: `0 < p_c < 1` for `d ≥ 2`, two phases

Not covered: the value `p_c = 1/2` of the square lattice (H. Kesten, *The critical probability of
bond percolation on the square lattice equals 1/2*, Commun. Math. Phys. **74**, 41 (1980)).

## References
- S. R. Broadbent, J. M. Hammersley, *Percolation processes. I. Crystals and mazes*,
  Proc. Camb. Philos. Soc. **53**, 629 (1957)
-/

@[expose] public section

open MeasureTheory SimpleGraph Finset unitInterval Set PhysicsMath.Mathematics
open PhysicsMath.Mathematics.PlanarContours

namespace PhysicsMath.StatisticalMechanics.Percolation

variable {d : ℕ} {p : I} {ω : Set (Sym2 (Fin 2 → ℤ))}

/-- The bond of the square lattice that the contour argument calls `b`. -/
def squareBond (b : Edge) : Sym2 (Fin 2 → ℤ) := s(b.1, b.1 + e b.2)

theorem squareBond_injective : Function.Injective squareBond := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · dsimp only at h1 h2
    subst h1
    have := congrFun (add_left_cancel h2) i
    by_cases hij : i = j
    · rw [hij]
    · simp [e, hij] at this
  · dsimp only at h1 h2
    rw [h1] at h2
    have := congrFun h2 i
    simp only [e, Pi.add_apply, Pi.single_apply, ite_true] at this
    split_ifs at this <;> omega

private theorem adj_squareBond (b : Edge) : (latticeGraph 2).Adj b.1 (b.1 + e b.2) :=
  latticeGraph_adj_add_step b.1 b.2

/-- A finite cluster of the origin is surrounded by a contour of closed bonds. -/
private theorem exists_closed_contour (h : (cluster (latticeGraph 2) ω 0).Finite) :
    ∃ C : Finset Edge, C ∈ contours C.card ∧ ∀ b ∈ C, squareBond b ∉ ω := by
  classical
  set K := h.toFinset with hK
  have hmemK : ∀ x, x ∈ K ↔ x ∈ cluster (latticeGraph 2) ω 0 := fun x => h.mem_toFinset
  -- The sign that is `-1` on the cluster, and the bonds across which it changes.
  set sgn : Point → ℤˣ := fun x => if x ∈ K then -1 else 1 with hsgn
  set D : Finset Edge := (univ.biUnion fun i => K.image (fun x => (x, i)) ∪
      K.image (fun x => (x - e i, i))).filter fun b => sgn b.1 * sgn (b.1 + e b.2) = -1 with hD
  have hsign : ∀ b, bondSign D b = sgn b.1 * sgn (b.1 + e b.2) := fun b => by
    unfold bondSign
    split_ifs with hb
    · exact (mem_filter.1 hb).2.symm
    rcases Int.units_eq_one_or (sgn b.1 * sgn (b.1 + e b.2)) with h' | h'
    · exact h'.symm
    refine (hb ?_).elim
    rw [hD]
    refine mem_filter.2 ⟨mem_biUnion.2 ⟨b.2, mem_univ _, mem_union.2 ?_⟩, h'⟩
    by_cases h1 : b.1 ∈ K
    · exact Or.inl (mem_image.2 ⟨b.1, h1, rfl⟩)
    by_cases h2 : b.1 + e b.2 ∈ K
    · exact Or.inr (mem_image.2 ⟨_, h2, by simp⟩)
    simp only [hsgn, ite_eq_right h1, ite_eq_right h2, mul_one] at h'
    exact absurd h' (by decide)
  have hclosed : ∀ b ∈ D, squareBond b ∉ ω := fun b hb hopen => by
    have hadj : (openGraph (latticeGraph 2) ω).Adj b.1 (b.1 + e b.2) :=
      openGraph_adj.2 ⟨adj_squareBond b, hopen⟩
    have hiff : b.1 ∈ K ↔ b.1 + e b.2 ∈ K := by
      rw [hmemK, hmemK]
      exact ⟨fun h => Reachable.trans h hadj.reachable,
        fun h => Reachable.trans h hadj.symm.reachable⟩
    have := (mem_filter.1 hb).2
    simp only [hsgn, hiff] at this
    split_ifs at this <;> exact absurd this (by decide)
  have heven : IsEvenBondSet D := fun q => by
    have h1 : q ≠ q + e 1 := fun h => by simpa using congrFun h 1
    have h0 : q ≠ q + e 0 := fun h => by simpa using congrFun h 0
    have hcomm : q + e 0 + e 1 = q + e 1 + e 0 := add_right_comm _ _ _
    rw [plaquette, prod_insert (by simp [h1]), prod_insert (by simp), prod_insert (by simp [h0]),
      Finset.prod_singleton]
    simp only [hsign, hcomm]
    generalize sgn q = a
    generalize sgn (q + e 0) = b
    generalize sgn (q + e 1) = c
    generalize sgn (q + e 1 + e 0) = f
    rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;>
    rcases Int.units_eq_one_or f with rfl | rfl <;> decide
  -- `insideSign D` times `sgn` is constant on the ray from the origin.
  have hstep : ∀ x : Point, insideSign D (x + e 0) * sgn (x + e 0) = insideSign D x * sgn x :=
    fun x => by
      have h := insideSign_mul_insideSign heven (x, 0)
      rw [hsign] at h
      dsimp only at h
      revert h
      generalize insideSign D x = a
      generalize insideSign D (x + e 0) = b
      generalize sgn x = c
      generalize sgn (x + e 0) = f
      rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;>
      rcases Int.units_eq_one_or c with rfl | rfl <;>
      rcases Int.units_eq_one_or f with rfl | rfl <;> decide
  have hline : ∀ n : ℕ, insideSign D (n • e 0) * sgn (n • e 0) = insideSign D 0 * sgn 0 :=
    fun n => by
    induction n with
    | zero => rw [zero_nsmul]
    | succ n ih => rw [succ_nsmul, hstep, ih]
  have h0 : insideSign D 0 = -1 := by
    set M : ℕ := (D.image (fun b => b.1) ∪ K).sup fun x => univ.sup fun i => (x i).natAbs with hM
    have hbound : ∀ x ∈ D.image (fun b => b.1) ∪ K, ∀ i, |x i| ≤ (M : ℤ) := fun x hx i => by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (le_sup (f := fun j => (x j).natAbs) (mem_univ i)).trans
        (le_sup (f := fun x : Point => univ.sup fun j => (x j).natAbs) hx)
    have hfar : ¬∀ i, |((M + 1) • e 0 : Point) i| ≤ (M : ℤ) := fun h => by
      have := h 0
      simp [abs_le] at this
    have hout : insideSign D ((M + 1) • e 0) = 1 :=
      insideSign_eq_one_of_outside heven (N := M) (fun b hb => Or.inl
        (hbound _ (mem_union_left _ (mem_image_of_mem _ hb)))) hfar
    have hsgnfar : sgn ((M + 1) • e 0) = 1 := ite_eq_right fun hmem =>
      hfar (hbound _ (mem_union_right _ hmem))
    have hsgn0 : sgn 0 = -1 := ite_eq_left ((hmemK 0).2 (Reachable.refl _))
    have := hline (M + 1)
    rw [hout, hsgnfar, one_mul, hsgn0] at this
    rcases Int.units_eq_one_or (insideSign D 0) with ha | ha
    · rw [ha] at this
      exact absurd this (by decide)
    · exact ha
  obtain ⟨C, hCD, -, -, hC⟩ := exists_contour heven h0
  exact ⟨C, hC, fun b hb => hclosed b (hCD hb)⟩

/-- **Peierls' bound** for the square lattice: `θ(p) ≥ 1 - 4q/(1 - 4q)²` with `q = 1 - p`. -/
theorem one_sub_le_theta_square (hq : 4 * (1 - (p : ℝ)) < 1) :
    1 - 4 * (1 - (p : ℝ)) / (1 - 4 * (1 - p)) ^ 2 ≤ theta (latticeGraph 2) p 0 := by
  classical
  set q : ℝ := 1 - p with hqdef
  have hq0 : 0 ≤ q := sub_nonneg.2 p.2.2
  set μ := bondMeasure (latticeGraph 2) p with hμ
  set closed : Finset Edge → Set (Set (Sym2 (Fin 2 → ℤ))) :=
    fun C => {ω | ∀ b ∈ C, squareBond b ∉ ω} with hclosed
  set level : ℕ → Set (Set (Sym2 (Fin 2 → ℤ))) :=
    fun n => ⋃ C ∈ (contours n).filter (fun C => C.card = n), closed C with hlevel
  have hlevel_le : ∀ n, μ.real (level n) ≤ n * (4 * q) ^ n := fun n => by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (q ^ n) fun C hC => ?_).trans ?_
    · have himg : closed C = {ω | ∀ a ∈ C.image squareBond, a ∉ ω} := by
        exact Set.ext fun ω => (Finset.forall_mem_image (f := squareBond) (s := C)
          (p := fun a => a ∉ ω)).symm
      have hsub : (C.image squareBond : Set (Sym2 (Fin 2 → ℤ))) ⊆ (latticeGraph 2).edgeSet := by
        intro a ha
        obtain ⟨b, -, rfl⟩ := mem_image.1 ha
        exact adj_squareBond b
      rw [himg, hμ, bondMeasure, setBernoulli_real_forall_notMem hsub,
        Finset.card_image_of_injective _ squareBond_injective, (mem_filter.1 hC).2]
    · rw [nsmul_eq_mul, mul_pow, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 n)
      exact_mod_cast (card_filter_le _ _).trans (card_contours_le n)
  have hser := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 4 * q)
    (by rwa [Real.norm_of_nonneg (by positivity)])
  have hcover : (percolationEvent (latticeGraph 2) 0)ᶜ ⊆ ⋃ n, level n := fun ω hω => by
    obtain ⟨C, hC, hcl⟩ := exists_closed_contour (Set.not_infinite.1 hω)
    exact mem_iUnion.2 ⟨C.card, mem_iUnion₂.2 ⟨C, mem_filter.2 ⟨hC, rfl⟩, hcl⟩⟩
  have hsummable : Summable fun n => μ.real (level n) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) hlevel_le hser.summable
  have hunion : μ.real (⋃ n, level n) ≤ 4 * q / (1 - 4 * q) ^ 2 := by
    refine le_trans ?_ ((hsummable.tsum_le_tsum hlevel_le hser.summable).trans_eq hser.tsum_eq)
    have h := measure_iUnion_le (μ := μ) level
    have htop : ∑' n, μ (level n) = ENNReal.ofReal (∑' n, μ.real (level n)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hsummable]
      exact tsum_congr fun n => (ofReal_measureReal (measure_ne_top _ _)).symm
    rw [htop] at h
    exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun _ => measureReal_nonneg) h
  have hcompl := (measureReal_mono (μ := μ) hcover).trans hunion
  rw [probReal_compl_eq_one_sub (measurableSet_percolationEvent _ _)] at hcompl
  rw [theta, ← hμ]
  linarith

/-- **Percolation in the plane** for `p > 15/16`. -/
theorem theta_square_pos (h : 15 / 16 ≤ (p : ℝ)) : 0 < theta (latticeGraph 2) p 0 := by
  have h1 : (p : ℝ) ≤ 1 := p.2.2
  refine lt_of_lt_of_le ?_ (one_sub_le_theta_square (by linarith))
  have h2 : 0 ≤ 1 - (p : ℝ) := by linarith
  have h3 : 0 < (1 - 4 * (1 - (p : ℝ))) ^ 2 := by
    have : 0 < 1 - 4 * (1 - (p : ℝ)) := by linarith
    positivity
  rw [sub_pos, div_lt_one h3]
  nlinarith

/-- **`p_c ≤ 15/16` in two and more dimensions.** -/
theorem criticalProbability_latticeGraph_le (hd : 2 ≤ d) :
    criticalProbability (latticeGraph d) 0 ≤ 15 / 16 := by
  refine (criticalProbability_latticeGraph_anti hd).trans
    (csSup_le ⟨_, 0, theta_zero _ _, rfl⟩ ?_)
  rintro _ ⟨q, hq, rfl⟩
  by_contra h
  exact (theta_square_pos (le_of_not_ge h)).ne' hq

/-- **Two phases in two and more dimensions**: `0 < p_c < 1`. -/
theorem criticalProbability_latticeGraph_mem_Ioo (hd : 2 ≤ d) :
    criticalProbability (latticeGraph d) 0 ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨lt_of_lt_of_le ?_ (inv_le_criticalProbability_latticeGraph (by omega) 0),
    (criticalProbability_latticeGraph_le hd).trans_lt (by norm_num)⟩
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact inv_pos.2 (by linarith)

end PhysicsMath.StatisticalMechanics.Percolation

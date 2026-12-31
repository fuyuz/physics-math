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
  -- the bonds that leave the cluster
  set D : Finset Edge := boundaryBonds K with hD
  have hclosed : ∀ b ∈ D, squareBond b ∉ ω := fun b hb hopen => by
    have hadj : (openGraph (latticeGraph 2) ω).Adj b.1 (b.1 + e b.2) :=
      openGraph_adj.2 ⟨adj_squareBond b, hopen⟩
    refine mem_boundaryBonds.1 hb ?_
    rw [hmemK, hmemK]
    exact ⟨fun h => Reachable.trans h hadj.reachable,
      fun h => Reachable.trans h hadj.symm.reachable⟩
  have heven : IsEvenBondSet D := isEvenBondSet_boundaryBonds K
  have h0 : insideSign D 0 = -1 := by
    rw [insideSign_boundaryBonds, setSign, ite_eq_left ((hmemK 0).2 (Reachable.refl _))]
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

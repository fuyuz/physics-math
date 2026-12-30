module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# When zero is in the interior of a convex hull

For a finite set `s` of vectors in a nontrivial Euclidean space, zero lies in the interior of the
convex hull of `s` exactly if no nonzero vector makes an angle of at least a right one with all of
`s`. Pure mathematics; no physical assumption is used.

## Main results
- `zero_mem_interior_convexHull_iff`
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A convex set with zero outside its interior lies on one side of a hyperplane through zero. -/
theorem exists_ne_zero_inner_nonpos_of_zero_notMem_interior [Nontrivial E] {K : Set E}
    (hK : Convex ℝ K) (h0 : (0 : E) ∉ interior K) :
    ∃ u ≠ (0 : E), ∀ x ∈ K, ⟪x, u⟫_ℝ ≤ 0 := by
  rcases (interior K).eq_empty_or_nonempty with hi | hi
  · rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · obtain ⟨u, hu⟩ := exists_ne (0 : E)
      exact ⟨u, hu, fun x hx => (Set.notMem_empty x hx).elim⟩
    have hspan : affineSpan ℝ K ≠ ⊤ := fun h =>
      (hK.interior_nonempty_iff_affineSpan_eq_top.2 h).ne_empty hi
    have hv : vectorSpan ℝ K ≠ ⊤ := fun h => hspan
      ((AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E ⟨x₀, hx₀⟩).2 h)
    have hperp : (vectorSpan ℝ K)ᗮ ≠ ⊥ := fun h => hv (Submodule.orthogonal_eq_bot_iff.1 h)
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hperp
    have hc : ∀ x ∈ K, ⟪x, u⟫_ℝ = ⟪x₀, u⟫_ℝ := by
      intro x hx
      have h := Submodule.inner_right_of_mem_orthogonal (vsub_mem_vectorSpan ℝ hx hx₀) hu
      rwa [vsub_eq_sub, inner_sub_left, sub_eq_zero] at h
    rcases le_total ⟪x₀, u⟫_ℝ 0 with h | h
    · exact ⟨u, hu0, fun x hx => (hc x hx).trans_le h⟩
    · refine ⟨-u, neg_ne_zero.2 hu0, fun x hx => ?_⟩
      rw [inner_neg_right, hc x hx]
      exact neg_nonpos.2 h
  · obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK.interior isOpen_interior h0
    rw [map_zero] at hf
    refine ⟨(InnerProductSpace.toDual ℝ E).symm f, fun h => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy⟩ := hi
      have h1 := hf y hy
      rw [LinearIsometryEquiv.map_eq_zero_iff] at h
      simp [h] at h1
    · have hcl : x ∈ closure (interior K) := by
        rw [hK.closure_interior_eq_closure_of_nonempty_interior hi]
        exact subset_closure hx
      have h1 : f x ≤ 0 :=
        closure_minimal (fun y hy => (hf y hy).le) (isClosed_le f.continuous continuous_const) hcl
      rwa [real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- **Zero is in the interior of the convex hull** of a set exactly if the only vector `u` with
`⟪x, u⟫ ≤ 0` for all `x` in the set is zero. -/
theorem zero_mem_interior_convexHull_iff [Nontrivial E] (s : Set E) :
    (0 : E) ∈ interior (convexHull ℝ s) ↔ ∀ u, (∀ x ∈ s, ⟪x, u⟫_ℝ ≤ 0) → u = 0 := by
  constructor
  · intro h u hu
    have hsub : convexHull ℝ s ⊆ {x | ⟪x, u⟫_ℝ ≤ 0} :=
      convexHull_min hu (convex_halfSpace_le
        ⟨fun a b => inner_add_left a b u, fun c a => real_inner_smul_left a u c⟩ 0)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior 0 h
    by_contra hu0
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have hmem : (ε / (2 * ‖u‖)) • u ∈ Metric.ball (0 : E) ε := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      have : ε / (2 * ‖u‖) * ‖u‖ = ε / 2 := by field_simp
      linarith
    have h1 := hsub (interior_subset (hball hmem))
    rw [Set.mem_ofPred_eq, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
    have h2 : 0 < ε / (2 * ‖u‖) * ‖u‖ ^ 2 := by positivity
    exact absurd h1 (not_le.2 h2)
  · intro h
    by_contra h0
    obtain ⟨u, hu0, hu⟩ :=
      exists_ne_zero_inner_nonpos_of_zero_notMem_interior (convex_convexHull ℝ s) h0
    exact hu0 (h u fun x hx => hu x (subset_convexHull ℝ s hx))

end PhysicsMath.Mathematics

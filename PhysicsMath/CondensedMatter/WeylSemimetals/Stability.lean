module

public import PhysicsMath.CondensedMatter.WeylSemimetals.Node
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# A Weyl point cannot be gapped by a small perturbation

A Dirac point of graphene disappears when a small mass term opens a gap
(`Electrons/Graphene.lean`). A Weyl point cannot: in three dimensions the three components of `d`
are as many as the components of the momentum. Let `d(s, k)` be a continuously differentiable
family with a Weyl point at `q` for `s = 0`. Then for small `|s|` there is exactly one zero `q(s)`
near `q`; it moves continuously with `s`, it is again a Weyl point, and it has the same
chirality. So a small perturbation cannot open a gap at a single Weyl point. That Weyl points
disappear only when two of opposite chirality meet is not proved here.

## Physical assumptions
Non-interacting electrons in a two-band Bloch Hamiltonian `d₀ + d·σ`; the perturbation keeps the
translations of the lattice and is given by the dependence of `d` on the parameter `s`.

## Main results
- `exists_node_of_small_perturbation`

## Not covered
Perturbations which couple different momenta (disorder, interactions) or further bands; the
annihilation of two nodes.

## References
- N. P. Armitage, E. J. Mele, A. Vishwanath, *Weyl and Dirac semimetals in three-dimensional
  solids*, Rev. Mod. Phys. **90**, 015001 (2018)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.WeylSemimetals

open Set Metric Filter Topology

/-- **A Weyl point is stable**: a `C¹` perturbation moves it, but neither removes it nor changes its
chirality. -/
theorem exists_node_of_small_perturbation {d : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hd : ContDiff ℝ 1 fun p : ℝ × (Fin 3 → ℝ) => d p.1 p.2) {q : Fin 3 → ℝ}
    (hq : IsWeylPoint (d 0) q) :
    ∃ δ > 0, ∃ ρ > 0, ∃ qf : ℝ → Fin 3 → ℝ, qf 0 = q ∧ ContinuousOn qf (Ioo (-δ) δ) ∧
      ∀ s ∈ Ioo (-δ) δ, qf s ∈ ball q ρ ∧ IsWeylPoint (d s) (qf s)
        ∧ chirality (d s) (qf s) = chirality (d 0) q
        ∧ ∀ k ∈ ball q ρ, d s k = 0 → k = qf s := by
  set f : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ := fun p => d p.1 p.2 with hf
  set a : ℝ × (Fin 3 → ℝ) := (0, q) with ha
  -- the derivative in `k`
  set J : ℝ × (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ :=
    fun p => fderiv ℝ f p ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ) with hJ
  have hfd : Differentiable ℝ f := hd.differentiable one_ne_zero
  have hJd (s : ℝ) (k : Fin 3 → ℝ) : fderiv ℝ (d s) k = J (s, k) :=
    ((hfd (s, k)).hasFDerivAt.comp k (hasFDerivAt_prodMk_right s k)).fderiv
  have hdet : (J a).det ≠ 0 := by
    rw [← hJd 0 q]
    exact hq.det_ne_zero
  have hfa : f a = 0 := hq.zero
  -- the implicit function theorem
  have cdf : ContDiffAt ℝ 1 f a := hd.contDiffAt
  have hinv : (fderiv ℝ f a ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)).IsInvertible :=
    ⟨(J a).toContinuousLinearEquivOfDetNeZero hdet, rfl⟩
  set φ := cdf.implicitFunction one_ne_zero hinv with hφ
  have hφ0 : φ 0 = q := cdf.implicitFunction_apply_self one_ne_zero hinv
  have hφc : ContDiffAt ℝ 1 φ 0 := cdf.contDiffAt_implicitFunction one_ne_zero hinv
  -- a ball around `(0, q)` on which the zeros are those of `φ` and the sign of the determinant
  -- is that at `(0, q)`
  have hJc : Continuous fun p => (J p).det :=
    ContinuousLinearMap.continuous_det.comp
      ((hd.continuous_fderiv one_ne_zero).clm_comp continuous_const)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((cdf.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv).and
      (continuousAt_const.eventually_lt (hJc.mul continuous_const).continuousAt
        (mul_self_pos.2 hdet)))
  -- the zero for small `s`
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), d s (φ s) = 0 ∧ ContinuousAt φ s ∧ φ s ∈ ball q ρ := by
    refine (cdf.eventually_apply_implicitFunction one_ne_zero hinv).mono (fun s h => h.trans hfa)
      |>.and (((hφc.eventually (by simp)).mono fun s h => h.continuousAt).and ?_)
    exact hφc.continuousAt.eventually_mem (hφ0 ▸ ball_mem_nhds q hρ)
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  have hIoo : ∀ s ∈ Ioo (-min δ ρ) (min δ ρ), s ∈ ball (0 : ℝ) δ ∧ s ∈ ball (0 : ℝ) ρ := by
    intro s hs
    rw [← mem_inter_iff, Real.ball_eq_Ioo, Real.ball_eq_Ioo, zero_sub, zero_add, zero_sub,
      zero_add]
    exact ⟨Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) hs,
      Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) hs⟩
  refine ⟨min δ ρ, lt_min hδ hρ, ρ, hρ, φ, hφ0,
    fun s hs => (hsub s (hIoo s hs).1).2.1.continuousWithinAt, fun s hs => ?_⟩
  obtain ⟨hzero, -, hmem⟩ := hsub s (hIoo s hs).1
  have hW (k : Fin 3 → ℝ) (hk : k ∈ ball q ρ) : (s, k) ∈ ball a ρ := by
    rw [ha, ← ball_prod_same]
    exact ⟨(hIoo s hs).2, hk⟩
  have hpos : 0 < (fderiv ℝ (d s) (φ s)).det * (fderiv ℝ (d 0) q).det := by
    rw [hJd, hJd]
    exact (hball _ (hW _ hmem)).2
  refine ⟨hmem, ⟨hzero, left_ne_zero_of_mul hpos.ne'⟩, ?_, fun k hk h0 => ?_⟩
  · rcases lt_or_gt_of_ne hq.det_ne_zero with h | h
    · rw [chirality, chirality, sign_neg (neg_of_mul_pos_left hpos h.le), sign_neg h]
    · rw [chirality, chirality, sign_pos (pos_of_mul_pos_left hpos h.le), sign_pos h]
  · exact (((hball _ (hW k hk)).1).1 (h0.trans hfa.symm)).symm

end PhysicsMath.CondensedMatter.WeylSemimetals

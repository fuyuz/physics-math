module

public import PhysicsMath.CondensedMatter.WeylSemimetals.Node
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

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
  set g : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ := fun p => d p.1 p.2 with hg
  set F : ℝ × (Fin 3 → ℝ) → ℝ × (Fin 3 → ℝ) := fun p => (p.1, g p) with hF
  have hFc : ContDiff ℝ 1 F := contDiff_fst.prodMk hd
  -- the derivative in `k`
  set J : ℝ × (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ :=
    fun p => (fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)) with hJ
  have hgd : Differentiable ℝ g := hd.differentiable one_ne_zero
  have hJd : ∀ p : ℝ × (Fin 3 → ℝ), fderiv ℝ (d p.1) p.2 = J p := by
    intro p
    exact ((hgd (p.1, p.2)).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  set a : ℝ × (Fin 3 → ℝ) := (0, q) with ha
  have hdet : (J a).det ≠ 0 := by
    rw [← hJd a]
    exact hq.det_ne_zero
  have hFa : F a = (0, 0) := Prod.ext rfl hq.zero
  -- the inverse function theorem for `(s, k) ↦ (s, d(s, k))`
  set L : ℝ × (Fin 3 → ℝ) →L[ℝ] ℝ × (Fin 3 → ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).prod (fderiv ℝ g a) with hL
  have hLi : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨t, w⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (LinearMap.mem_ker.1 h)
    change t = 0 at h1
    subst h1
    have h3 : J a w = 0 := h2
    have h4 : w = 0 := by
      by_contra h0
      exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun hb =>
        h0 ((Submodule.eq_bot_iff _).1 hb w (LinearMap.mem_ker.2 h3)))
    rw [h4, Prod.mk_zero_zero]
  set e' : (ℝ × (Fin 3 → ℝ)) ≃L[ℝ] ℝ × (Fin 3 → ℝ) :=
    (LinearEquiv.ofInjectiveEndo L.toLinearMap hLi).toContinuousLinearEquiv with he'
  have hF' : HasFDerivAt F (e' : ℝ × (Fin 3 → ℝ) →L[ℝ] ℝ × (Fin 3 → ℝ)) a := by
    have h : HasFDerivAt F L a := hasFDerivAt_fst.prodMk (hgd a).hasFDerivAt
    exact h.congr_fderiv (ContinuousLinearMap.ext fun x => rfl)
  set e := hFc.contDiffAt.toOpenPartialHomeomorph F hF' one_ne_zero with he
  have hecoe : ⇑e = F := rfl
  have hasrc : a ∈ e.source :=
    hFc.contDiffAt.mem_toOpenPartialHomeomorph_source hF' one_ne_zero
  -- a ball on which the sign of the determinant is that at `a`
  have hJc : Continuous fun p => (J p).det :=
    ContinuousLinearMap.continuous_det.comp
      ((hd.continuous_fderiv one_ne_zero).clm_comp continuous_const)
  set W := e.source ∩ {p | 0 < (J p).det * (J a).det} with hW
  have hWo : IsOpen W :=
    e.open_source.inter (isOpen_lt continuous_const (hJc.mul continuous_const))
  have haW : a ∈ W := ⟨hasrc, mul_self_pos.2 hdet⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hWo a haW
  have hmem : ∀ s k, s ∈ Ioo (-ρ) ρ → k ∈ ball q ρ → (s, k) ∈ W := by
    intro s k hs hk
    refine hball ?_
    rw [ha, ← ball_prod_same]
    refine ⟨?_, hk⟩
    rwa [Real.ball_eq_Ioo, zero_sub, zero_add]
  -- the zero for small `s`
  have hsymm0 : e.symm (0, 0) = a := by
    rw [← hFa, ← hecoe]
    exact e.left_inv hasrc
  have h00 : ((0, 0) : ℝ × (Fin 3 → ℝ)) ∈ e.target := by
    rw [← hFa, ← hecoe]
    exact e.map_source hasrc
  have hι : Continuous fun s : ℝ => ((s, 0) : ℝ × (Fin 3 → ℝ)) :=
    continuous_id.prodMk continuous_const
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), (s, (0 : Fin 3 → ℝ)) ∈ e.target ∧ e.symm (s, 0) ∈ ball a ρ := by
    refine (hι.continuousAt.eventually_mem (e.open_target.mem_nhds h00)).and ?_
    have hc : ContinuousAt (fun s : ℝ => e.symm (s, 0)) 0 :=
      (e.continuousAt_symm h00).comp (f := fun s : ℝ => ((s, 0) : ℝ × (Fin 3 → ℝ)))
        hι.continuousAt
    refine hc.eventually_mem ?_
    rw [hsymm0]
    exact ball_mem_nhds a hρ
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hsub
  refine ⟨min δ ρ, lt_min hδ hρ, ρ, hρ, fun s => (e.symm (s, 0)).2, ?_, ?_, fun s hs => ?_⟩
  · change (e.symm (0, 0)).2 = q
    rw [hsymm0]
  · refine continuous_snd.comp_continuousOn (e.continuousOn_symm.comp hι.continuousOn ?_)
    intro s hs
    exact (hsub s (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) hs)).1
  · have hsδ := Ioo_subset_Ioo (neg_le_neg (min_le_left δ ρ)) (min_le_left δ ρ) hs
    have hsρ := Ioo_subset_Ioo (neg_le_neg (min_le_right δ ρ)) (min_le_right δ ρ) hs
    obtain ⟨ht, hb⟩ := hsub s hsδ
    set p := e.symm (s, 0) with hp
    have hFp : F p = (s, 0) := by
      rw [← hecoe]
      exact e.right_inv ht
    obtain ⟨hp1, hp2⟩ := Prod.ext_iff.1 hFp
    change p.1 = s at hp1
    change d p.1 p.2 = 0 at hp2
    have hpW := hball hb
    have hpq : p.2 ∈ ball q ρ := by
      rw [ha, ← ball_prod_same] at hb
      exact hb.2
    have hpos : 0 < (fderiv ℝ (d s) p.2).det * (fderiv ℝ (d 0) q).det := by
      rw [← hp1, hJd p, hJd a]
      exact hpW.2
    have hweyl : IsWeylPoint (d s) p.2 :=
      ⟨hp1 ▸ hp2, left_ne_zero_of_mul hpos.ne'⟩
    refine ⟨hpq, hweyl, ?_, fun k hk h0 => ?_⟩
    · rcases lt_or_gt_of_ne hq.det_ne_zero with h | h
      · rw [chirality, chirality, sign_neg (neg_of_mul_pos_left hpos h.le), sign_neg h]
      · rw [chirality, chirality, sign_pos (pos_of_mul_pos_left hpos h.le), sign_pos h]
    · have hk' := (hmem s k hsρ hk).1
      have e1 : F (s, k) = (s, 0) := Prod.ext rfl h0
      have e2 : e.symm (s, 0) = (s, k) := by
        rw [← e1, ← hecoe]
        exact e.left_inv hk'
      change k = p.2
      rw [hp, e2]

end PhysicsMath.CondensedMatter.WeylSemimetals

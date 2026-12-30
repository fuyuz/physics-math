module

public import PhysicsMath.Elasticity.Frames.Planar

/-!
# Joints added with as many bars as there are dimensions

A joint that is added to a frame with `d` bars whose directions are linearly independent keeps the
frame rigid and without state of self-stress (Henneberg's construction). Hence in the plane there
are rigid frames without self-stress, with `2 N - 3` bars, for every number `N ≥ 2` of joints:
Laman's condition of `Planar.lean` can be fulfilled with equality.

## Physical assumptions
Those of `Frames/Basic.lean`.

## Main definitions
- `Frame.addJoint`, `Frame.reindex`

## Main results
- `Frame.surjective_compat_addJoint`, `Frame.IsRigid.addJoint`
- `exists_isostatic_planar`: isostatic frames of every size in the plane

## References
- G. Laman, *On graphs and rigidity of plane skeletal structures*, J. Eng. Math. **4**, 331 (1970)
-/

@[expose] public section

open Module PhysicsMath.Mathematics
open scoped InnerProductSpace

namespace PhysicsMath.Elasticity.Frames.Frame

variable {E ι ι' β β' κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (F : Frame E ι β)

/-- The frame with a new joint at `q`, joined to the joints `j k` by new bars. -/
def addJoint (q : E) (j : κ → ι) (h : ∀ k, F.pos (j k) ≠ q) : Frame E (Option ι) (β ⊕ κ) where
  pos o := o.elim q F.pos
  src := Sum.elim (some ∘ F.src) (some ∘ j)
  tgt := Sum.elim (some ∘ F.tgt) fun _ => none
  ne := by
    rintro (b | k)
    exacts [F.ne b, h k]

variable {q : E} {j : κ → ι} {h : ∀ k, F.pos (j k) ≠ q}

/-- As many independent directions as there are dimensions: a vector orthogonal to none of them
can be prescribed. -/
private theorem surjective_inner_dir [FiniteDimensional ℝ E] [Fintype κ]
    (hi : LinearIndependent ℝ fun k => q - F.pos (j k)) (hc : Fintype.card κ = finrank ℝ E) :
    Function.Surjective (LinearMap.pi fun k =>
      innerₗ E ((F.addJoint q j h).dir (.inr k))) := by
  have span := hi.span_eq_top_of_card_eq_finrank' hc
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_fintype_fun_eq_card, hc])).1 ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have h0 : ∀ k, ⟪q - F.pos (j k), w⟫_ℝ = 0 := fun k => by
    have h1 : ⟪‖q - F.pos (j k)‖⁻¹ • (q - F.pos (j k)), w⟫_ℝ = 0 := congrFun hw k
    rw [real_inner_smul_left] at h1
    exact (mul_eq_zero.1 h1).resolve_left
      (inv_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 (h k).symm)))
  have h2 : innerₗ E w = 0 := LinearMap.ext_on_range span fun k => by
    rw [innerₗ_apply_apply, real_inner_comm, h0, LinearMap.zero_apply]
  exact inner_self_eq_zero.1 (LinearMap.congr_fun h2 w)

/-- **Adding a joint with `d` independent bars creates no state of self-stress.** -/
theorem surjective_compat_addJoint [FiniteDimensional ℝ E] [Fintype κ]
    (hi : LinearIndependent ℝ fun k => q - F.pos (j k)) (hc : Fintype.card κ = finrank ℝ E)
    (hs : Function.Surjective F.compat) :
    Function.Surjective (F.addJoint q j h).compat := by
  intro g
  obtain ⟨u, hu⟩ := hs (g ∘ Sum.inl)
  obtain ⟨w, hw⟩ := F.surjective_inner_dir (h := h) hi hc fun k =>
    g (.inr k) + ⟪(F.addJoint q j h).dir (.inr k), u (j k)⟫_ℝ
  refine ⟨fun o => o.elim w u, funext fun b => ?_⟩
  rcases b with b | k
  · exact congrFun hu b
  · have h1 : ⟪(F.addJoint q j h).dir (.inr k), w⟫_ℝ
        = g (.inr k) + ⟪(F.addJoint q j h).dir (.inr k), u (j k)⟫_ℝ := congrFun hw k
    have h2 : (F.addJoint q j h).compat (fun o => o.elim w u) (.inr k)
        = ⟪(F.addJoint q j h).dir (.inr k), w - u (j k)⟫_ℝ := rfl
    rw [h2, inner_sub_right, h1, add_sub_cancel_right]

/-- **Adding a joint with `d` independent bars keeps a frame rigid.** -/
theorem IsRigid.addJoint [FiniteDimensional ℝ E] [Fintype κ] {F : Frame E ι β} (hr : F.IsRigid)
    {q : E} {j : κ → ι} {h : ∀ k, F.pos (j k) ≠ q}
    (hi : LinearIndependent ℝ fun k => q - F.pos (j k)) (hc : Fintype.card κ = finrank ℝ E) :
    (F.addJoint q j h).IsRigid := by
  intro u hu
  have hold : u ∘ some ∈ LinearMap.ker F.compat := funext fun b => congrFun hu (.inl b)
  obtain ⟨⟨a, Ω⟩, hm⟩ := hr hold
  have hm' : ∀ i, a + Ω.1 (F.pos i) = u (some i) := fun i => congrFun hm i
  set w := u none - (a + Ω.1 q) with hw
  have h0 : w = 0 := by
    have hsurj := F.surjective_inner_dir (h := h) hi hc
    have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_fintype_fun_eq_card, hc])).2 hsurj
    refine inj (funext fun k => ?_)
    rw [map_zero, LinearMap.pi_apply, innerₗ_apply_apply, Pi.zero_apply]
    have h1 : ⟪(F.addJoint q j h).dir (.inr k), u none - u (some (j k))⟫_ℝ = 0 :=
      congrFun hu (.inr k)
    have h2 : ⟪(F.addJoint q j h).dir (.inr k), Ω.1 (q - F.pos (j k))⟫_ℝ = 0 := by
      have e : (F.addJoint q j h).dir (.inr k)
          = ‖q - F.pos (j k)‖⁻¹ • (q - F.pos (j k)) := rfl
      rw [e, real_inner_smul_left, inner_apply_self_of_mem_skewMaps Ω.2, mul_zero]
    have e : w = (u none - u (some (j k))) - Ω.1 (q - F.pos (j k)) := by
      rw [hw, ← hm', map_sub]
      abel
    rw [e, inner_sub_right, h1, h2, sub_zero]
  refine ⟨(a, Ω), funext fun o => ?_⟩
  cases o with
  | none => exact (sub_eq_zero.1 h0).symm
  | some i => exact hm' i

/-- The same frame with other names for the joints and bars. -/
def reindex (eι : ι' ≃ ι) (eβ : β' ≃ β) : Frame E ι' β' where
  pos := F.pos ∘ eι
  src b := eι.symm (F.src (eβ b))
  tgt b := eι.symm (F.tgt (eβ b))
  ne b := by simpa using F.ne (eβ b)

theorem compat_reindex (eι : ι' ≃ ι) (eβ : β' ≃ β) (u : ι' → E) :
    (F.reindex eι eβ).compat u = F.compat (u ∘ eι.symm) ∘ eβ := by
  funext b
  simp [compat_apply, dir, edge, reindex]

theorem surjective_compat_reindex (eι : ι' ≃ ι) (eβ : β' ≃ β)
    (hs : Function.Surjective F.compat) : Function.Surjective (F.reindex eι eβ).compat := by
  intro g
  obtain ⟨u, hu⟩ := hs (g ∘ eβ.symm)
  refine ⟨u ∘ eι, ?_⟩
  rw [compat_reindex, Function.comp_assoc, eι.self_comp_symm, Function.comp_id, hu,
    Function.comp_assoc, eβ.symm_comp_self, Function.comp_id]

theorem IsRigid.reindex {F : Frame E ι β} (hr : F.IsRigid) (eι : ι' ≃ ι) (eβ : β' ≃ β) :
    (F.reindex eι eβ).IsRigid := by
  intro u hu
  have h1 : u ∘ eι.symm ∈ LinearMap.ker F.compat := by
    funext b
    have := congrFun hu (eβ.symm b)
    rw [compat_reindex, Function.comp_apply, eβ.apply_symm_apply] at this
    exact this
  obtain ⟨m, hm⟩ := hr h1
  refine ⟨m, funext fun i => ?_⟩
  have := congrFun hm (eι i)
  rwa [Function.comp_apply, eι.symm_apply_apply] at this

end Frame

/-- A new point for a joint off the line through two points, different from finitely many
others. -/
private theorem exists_apex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (h2 : finrank ℝ E = 2) {p₀ p₁ : E} (h : p₀ ≠ p₁) {s : Set E}
    (hs : s.Finite) : ∃ q ∉ s, LinearIndependent ℝ ![q - p₀, q - p₁] := by
  have hv : p₁ - p₀ ≠ 0 := sub_ne_zero.2 h.symm
  have hne : ℝ ∙ (p₁ - p₀) ≠ ⊤ := fun htop => by
    have := finrank_span_singleton (K := ℝ) hv
    rw [htop, finrank_top, h2] at this
    exact absurd this (by norm_num)
  obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.2 hne)
  have hw0 : w ≠ 0 := fun h => hw (h ▸ zero_mem _)
  have inj : Function.Injective fun t : ℝ => p₀ + t • w := fun x y hxy =>
    smul_left_injective ℝ hw0 (add_left_cancel hxy)
  obtain ⟨t, ht⟩ := ((hs.preimage inj.injOn).union (Set.finite_singleton 0)).exists_notMem
  rw [Set.mem_union, not_or, Set.mem_singleton_iff] at ht
  refine ⟨p₀ + t • w, ht.1, ?_⟩
  have e0 : p₀ + t • w - p₀ = t • w := by abel
  have e1 : p₀ + t • w - p₁ = t • w - (p₁ - p₀) := by abel
  rw [e0, e1, LinearIndependent.pair_iff]
  intro x y hxy
  have h1 : ((x + y) * t) • w = y • (p₁ - p₀) := by
    rw [← sub_eq_zero, ← hxy]
    module
  have h3 : x + y = 0 := by
    by_contra h3
    refine hw (Submodule.mem_span_singleton.2 ⟨((x + y) * t)⁻¹ * y, ?_⟩)
    rw [mul_smul, ← h1, inv_smul_smul₀ (mul_ne_zero h3 ht.2)]
  rw [h3, zero_mul, zero_smul, eq_comm, smul_eq_zero] at h1
  have hy := h1.resolve_right hv
  exact ⟨by rwa [hy, add_zero] at h3, hy⟩

/-- **Isostatic frames of every size**: in the plane there is for every `N ≥ 2` a rigid frame
without state of self-stress with `N` joints at different points and `2 N - 3` bars. -/
theorem exists_isostatic_planar (N : ℕ) (hN : 2 ≤ N) :
    ∃ F : Frame (EuclideanSpace ℝ (Fin 2)) (Fin N) (Fin (2 * N - 3)),
      Function.Injective F.pos ∧ F.IsRigid ∧ LinearMap.ker F.forces = ⊥ := by
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  suffices H : ∃ F : Frame (EuclideanSpace ℝ (Fin 2)) (Fin N) (Fin (2 * N - 3)),
      Function.Injective F.pos ∧ F.IsRigid ∧ Function.Surjective F.compat by
    obtain ⟨F, h1, h3, h4⟩ := H
    exact ⟨F, h1, h3, F.ker_forces_eq_bot_iff_surjective.2 h4⟩
  induction N, hN using Nat.le_induction with
  | base =>
    have hp : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h => by
      simpa using congrArg (fun v => v 0) h
    let F : Frame (EuclideanSpace ℝ (Fin 2)) (Fin 2) (Fin (2 * 2 - 3)) :=
      { pos := ![0, EuclideanSpace.single 0 1]
        src := fun _ => 0
        tgt := fun _ => 1
        ne := fun _ => hp.symm }
    have inj : Function.Injective F.pos := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> first | rfl | exact (hp hxy.symm).elim | exact (hp hxy).elim
    have surj : Function.Surjective F.compat := by
      intro g
      refine ⟨![0, g 0 • F.dir 0], funext fun b => ?_⟩
      obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
      have h1 : F.compat ![0, g 0 • F.dir 0] 0 = ⟪F.dir 0, g 0 • F.dir 0 - 0⟫_ℝ := rfl
      rw [h1, sub_zero, real_inner_smul_right, real_inner_self_eq_norm_sq, F.norm_dir]
      ring
    have h1 := F.compat.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 surj, finrank_top, finrank_fintype_fun_eq_card,
      finrank_pi_fintype, Finset.sum_const, h2] at h1
    refine ⟨F, inj, F.isRigid_of_finrank_ker_le h2 (i := 0) (j := 1) hp.symm ?_, surj⟩
    simp only [Fintype.card_fin, Finset.card_univ, smul_eq_mul] at h1
    omega
  | succ N hN ih =>
    obtain ⟨F, inj, hr, hs⟩ := ih
    have h01 : F.pos ⟨0, by omega⟩ ≠ F.pos ⟨1, by omega⟩ := fun h => by
      simpa using inj h
    obtain ⟨q, hq, hi⟩ := exists_apex h2 h01 (Set.finite_range F.pos)
    let j : Fin 2 → Fin N := ![⟨0, by omega⟩, ⟨1, by omega⟩]
    have hj : ∀ k, F.pos (j k) ≠ q := fun k h => hq ⟨_, h⟩
    have hi' : LinearIndependent ℝ fun k => q - F.pos (j k) := by
      have e : (fun k => q - F.pos (j k))
          = ![q - F.pos ⟨0, by omega⟩, q - F.pos ⟨1, by omega⟩] := by
        funext k
        fin_cases k <;> rfl
      rwa [e]
    have hc : Fintype.card (Fin 2) = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [h2, Fintype.card_fin]
    have eβ : Fin (2 * (N + 1) - 3) ≃ Fin (2 * N - 3) ⊕ Fin 2 :=
      (finCongr (by omega)).trans finSumFinEquiv.symm
    refine ⟨(F.addJoint q j hj).reindex (finSuccEquiv N) eβ, ?_,
      (hr.addJoint hi' hc).reindex _ _,
      (F.addJoint q j hj).surjective_compat_reindex _ _ (F.surjective_compat_addJoint hi' hc hs)⟩
    refine Function.Injective.comp (g := (F.addJoint q j hj).pos) (fun x y hxy => ?_)
      (finSuccEquiv N).injective
    cases x <;> cases y
    · rfl
    · exact (hq ⟨_, hxy.symm⟩).elim
    · exact (hq ⟨_, hxy⟩).elim
    · exact congrArg some (inj hxy)

end PhysicsMath.Elasticity.Frames

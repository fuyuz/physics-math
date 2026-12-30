module

public import PhysicsMath.Elasticity.Frames.Planar

/-!
# The square of bars, and why counting is not enough

A square of four bars in the plane has one mechanism and no state of self-stress. One diagonal
makes it rigid. With both diagonals it has one state of self-stress. A frame can have
`2 N - 3` bars, as many as a rigid frame without self-stress, and still have a mechanism and a
self-stress: the square with both diagonals and one more joint on a single bar.

## Physical assumptions
Those of `Frames/Basic.lean`.

## Main definitions
- `square4`, `square5`, `square6`, `pendantSquare`

## Main results
- `square4_zeroModes`, `square4_not_isRigid`
- `square5_isRigid`, `square5_ker_forces`
- `square6_isRigid`, `square6_selfStress`
- `pendantSquare_count`, `pendantSquare_not_isRigid`, `pendantSquare_selfStress`

## References
- C. R. Calladine, *Buckminster Fuller's "Tensegrity" structures and Clerk Maxwell's rules for the
  construction of stiff frames*, Int. J. Solids Struct. **14**, 161 (1978)
-/

@[expose] public section

open Module
open scoped InnerProductSpace

namespace PhysicsMath.Elasticity.Frames

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem finrank_plane : finrank ℝ Plane = 2 := finrank_euclideanSpace_fin

/-- The corners of the unit square. -/
noncomputable def corners : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]]

/-- The four sides of the unit square. -/
noncomputable def square4 : Frame (EuclideanSpace ℝ (Fin 2)) (Fin 4) (Fin 4) where
  pos := corners
  src := ![0, 1, 2, 3]
  tgt := ![1, 2, 3, 0]
  ne b h := by
    fin_cases b <;>
      first
      | simpa [corners] using congrArg (fun v => v 0) h
      | simpa [corners] using congrArg (fun v => v 1) h

/-- The square with one diagonal. -/
noncomputable def square5 : Frame (EuclideanSpace ℝ (Fin 2)) (Fin 4) (Fin 5) where
  pos := corners
  src := ![0, 1, 2, 3, 0]
  tgt := ![1, 2, 3, 0, 2]
  ne b h := by
    fin_cases b <;>
      first
      | simpa [corners] using congrArg (fun v => v 0) h
      | simpa [corners] using congrArg (fun v => v 1) h

/-- The square with both diagonals. -/
noncomputable def square6 : Frame (EuclideanSpace ℝ (Fin 2)) (Fin 4) (Fin 6) where
  pos := corners
  src := ![0, 1, 2, 3, 0, 1]
  tgt := ![1, 2, 3, 0, 2, 3]
  ne b h := by
    fin_cases b <;>
      first
      | simpa [corners] using congrArg (fun v => v 0) h
      | simpa [corners] using congrArg (fun v => v 1) h

/-- A state of self-stress vanishes if tensions per length `s` that are in balance vanish. -/
private theorem ker_forces_eq_bot {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι]
    (F : Frame Plane ι β)
    (h : ∀ s : β → ℝ, (∀ u : ι → Plane, ∑ b, s b * ⟪F.edge b, u (F.tgt b) - u (F.src b)⟫_ℝ = 0)
      → s = 0) : LinearMap.ker F.forces = ⊥ := by
  refine LinearMap.ker_eq_bot'.2 fun t ht => ?_
  have h0 := h (fun b => t b * ‖F.edge b‖⁻¹) fun u => by
    have h1 := F.sum_inner_forces t u
    simp only [ht, Pi.zero_apply, inner_zero_left, Finset.sum_const_zero] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Frame.compat_apply, Frame.dir, real_inner_smul_left, mul_assoc]
  refine funext fun b => ?_
  exact (mul_eq_zero.1 (congrFun h0 b)).resolve_right
    (inv_ne_zero (norm_ne_zero_iff.2 (F.edge_ne_zero b)))

/-- The square has no state of self-stress. -/
theorem square4_ker_forces : LinearMap.ker square4.forces = ⊥ := by
  refine ker_forces_eq_bot square4 fun s hs => ?_
  have h1 := hs (Pi.single 1 !₂[1, 0])
  have h2 := hs (Pi.single 1 !₂[0, 1])
  have h3 := hs (Pi.single 3 !₂[1, 0])
  have h4 := hs (Pi.single 3 !₂[0, 1])
  simp [square4, corners, Frame.edge, Fin.sum_univ_four, PiLp.inner_apply, Fin.sum_univ_two,
    Pi.single_apply] at h1 h2 h3 h4
  funext b
  fin_cases b <;> simp <;> linarith

/-- The square with one diagonal has no state of self-stress. -/
theorem square5_ker_forces : LinearMap.ker square5.forces = ⊥ := by
  refine ker_forces_eq_bot square5 fun s hs => ?_
  have h1 := hs (Pi.single 1 !₂[1, 0])
  have h2 := hs (Pi.single 1 !₂[0, 1])
  have h3 := hs (Pi.single 3 !₂[1, 0])
  have h4 := hs (Pi.single 3 !₂[0, 1])
  have h5 := hs (Pi.single 2 !₂[1, 0])
  simp [square5, corners, Frame.edge, Fin.sum_univ_five, PiLp.inner_apply, Fin.sum_univ_two,
    Pi.single_apply] at h1 h2 h3 h4 h5
  funext b
  fin_cases b <;> simp <;> linarith

/-- **The square of bars** has four zero modes: the three rigid motions and one mechanism. -/
theorem square4_zeroModes : finrank ℝ (LinearMap.ker square4.compat) = 4 := by
  have h := square4.maxwell_calladine
  rw [square4_ker_forces, finrank_bot, finrank_plane, Fintype.card_fin] at h
  omega

private theorem corners_ne : corners 0 ≠ corners 1 := fun h => by
  simpa [corners] using congrArg (fun v => v 0) h

/-- The square of bars is not rigid. -/
theorem square4_not_isRigid : ¬square4.IsRigid := fun h => by
  have h1 := square4_zeroModes
  rw [h.ker_eq, square4.finrank_range_rigidMotion_of_ne finrank_plane (i := 0) (j := 1)
    corners_ne] at h1
  omega

private theorem square5_zeroModes : finrank ℝ (LinearMap.ker square5.compat) = 3 := by
  have h := square5.maxwell_calladine
  rw [square5_ker_forces, finrank_bot, finrank_plane, Fintype.card_fin, Fintype.card_fin] at h
  omega

/-- **One diagonal makes the square rigid.** -/
theorem square5_isRigid : square5.IsRigid :=
  square5.isRigid_of_finrank_ker_le finrank_plane (i := 0) (j := 1) corners_ne
    square5_zeroModes.le

/-- The square with both diagonals is rigid. -/
theorem square6_isRigid : square6.IsRigid :=
  square5_isRigid.of_bars rfl Fin.castSucc (fun b => by fin_cases b <;> rfl)
    (fun b => by fin_cases b <;> rfl)

/-- **The square with both diagonals has exactly one state of self-stress.** -/
theorem square6_selfStress : finrank ℝ (LinearMap.ker square6.forces) = 1 := by
  have h := square6.maxwell_calladine
  rw [square6_isRigid.ker_eq, square6.finrank_range_rigidMotion_of_ne finrank_plane
    (i := 0) (j := 1) corners_ne, finrank_plane, Fintype.card_fin, Fintype.card_fin] at h
  omega

/-- The square with both diagonals and a fifth joint at `(2, 0)` on one bar: five joints and
`2 · 5 - 3 = 7` bars. -/
noncomputable def pendantSquare : Frame (EuclideanSpace ℝ (Fin 2)) (Fin 5) (Fin 7) where
  pos := ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[2, 0]]
  src := ![0, 1, 2, 3, 0, 1, 1]
  tgt := ![1, 2, 3, 0, 2, 3, 4]
  ne b h := by
    fin_cases b <;>
      first
      | simpa using congrArg (fun v => v 0) h
      | simpa using congrArg (fun v => v 1) h

/-- The frame has the number of bars of an isostatic frame, `2 N - 3`. -/
theorem pendantSquare_count : Fintype.card (Fin 7) = 2 * Fintype.card (Fin 5) - 3 := by
  simp

/-- Nevertheless it has a state of self-stress. -/
theorem pendantSquare_selfStress : LinearMap.ker pendantSquare.forces ≠ ⊥ := by
  intro h
  have surj := pendantSquare.ker_forces_eq_bot_iff_surjective.1 h
  have surj6 : Function.Surjective square6.compat := by
    intro g
    obtain ⟨u, hu⟩ := surj (Fin.snoc g 0)
    refine ⟨fun i => u i.castSucc, funext fun b => ?_⟩
    have h1 := congrFun hu b.castSucc
    rw [Fin.snoc_castSucc] at h1
    have e : square6.compat (fun i => u i.castSucc) b = pendantSquare.compat u b.castSucc := by
      have pos : ∀ i : Fin 4, pendantSquare.pos i.castSucc = square6.pos i := fun i => by
        fin_cases i <;> rfl
      have src : pendantSquare.src b.castSucc = (square6.src b).castSucc := by
        fin_cases b <;> rfl
      have tgt : pendantSquare.tgt b.castSucc = (square6.tgt b).castSucc := by
        fin_cases b <;> rfl
      simp only [Frame.compat_apply, Frame.dir, Frame.edge, src, tgt, pos]
    rw [e, h1]
  have h1 := square6_selfStress
  rw [(square6.ker_forces_eq_bot_iff_surjective.2 surj6), finrank_bot] at h1
  exact zero_ne_one h1

/-- And it is not rigid: **counting joints and bars does not decide.** -/
theorem pendantSquare_not_isRigid : ¬pendantSquare.IsRigid := fun hr => by
  have h := pendantSquare.maxwell_calladine
  rw [hr.ker_eq, pendantSquare.finrank_range_rigidMotion_of_ne finrank_plane (i := 0) (j := 1)
    (fun h => by simpa [pendantSquare] using congrArg (fun v => v 0) h), finrank_plane,
    Fintype.card_fin, Fintype.card_fin] at h
  refine pendantSquare_selfStress (Submodule.finrank_eq_zero.1 ?_)
  omega

end PhysicsMath.Elasticity.Frames

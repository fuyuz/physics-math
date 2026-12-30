module

public import PhysicsMath.SoftMatter.Jamming.Forces

/-!
# A disc held by three fixed discs

A disc of radius one at the origin touches three fixed discs of radius one whose centres are at
the distance two in directions that differ by `120°`. It is jammed.

## Physical assumptions
Those of `Jamming/Basic.lean`.

## Main definitions
- `threeDiscs`

## Main results
- `isJammed_threeDiscs`
- `card_contacts_threeDiscs`: it has `d + 1 = 3` contacts

## References
- R. Connelly, *Rigidity of packings*, Eur. J. Combin. **29**, 1862 (2008)
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.SoftMatter.Jamming

open Packing

/-- The centres of the three fixed discs. -/
noncomputable def threeCentres : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[2, 0], !₂[-1, √3], !₂[-1, -√3]]

theorem norm_threeCentres (k : Fin 3) : ‖threeCentres k‖ = 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h : ‖threeCentres k‖ ^ 2 = 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases k <;> simp [threeCentres, h3] <;> norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) two_pos.le).1 h

/-- A free disc at the origin between three fixed discs, all of radius one. -/
noncomputable def threeDiscs : Packing (EuclideanSpace ℝ (Fin 2)) Unit (Fin 3) where
  center _ := 0
  wall := threeCentres
  radius _ := 1
  radius_pos _ := one_pos
  le_dist_free i j h := absurd (Subsingleton.elim i j) h
  le_dist_wall _ k := by
    rw [zero_sub, norm_neg, norm_threeCentres]
    norm_num

theorem touchingWall_threeDiscs (k : Fin 3) : threeDiscs.TouchingWall () k := by
  change ‖(0 : EuclideanSpace ℝ (Fin 2)) - threeCentres k‖ = 1 + 1
  rw [zero_sub, norm_neg, norm_threeCentres]
  norm_num

/-- **The disc is jammed.** -/
theorem isJammed_threeDiscs : threeDiscs.IsJammed := by
  refine threeDiscs.isJammed_iff.2 fun u hu => ?_
  have h : ∀ k, ⟪-threeCentres k, u ()⟫_ℝ ≥ 0 := fun k => by
    have h := hu.wall () k (touchingWall_threeDiscs k)
    change 0 ≤ ⟪(0 : EuclideanSpace ℝ (Fin 2)) - threeCentres k, u ()⟫_ℝ at h
    rwa [zero_sub] at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [threeCentres, PiLp.inner_apply, Fin.sum_univ_two] at h0 h1 h2
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hx : u () 0 = 0 := by linarith
  have hy : u () 1 = 0 := by
    rw [hx] at h1 h2
    have h4 : √3 * u () 1 = 0 := by nlinarith
    exact (mul_eq_zero.1 h4).resolve_left h3.ne'
  funext i
  ext j
  fin_cases j
  exacts [hx, hy]

/-- The disc has `d + 1 = 3` contacts, the smallest number with which a single disc can be
held. -/
theorem card_contacts_threeDiscs : Nat.card {k // threeDiscs.TouchingWall () k} = 3 := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv touchingWall_threeDiscs), Nat.card_fin]

end PhysicsMath.SoftMatter.Jamming

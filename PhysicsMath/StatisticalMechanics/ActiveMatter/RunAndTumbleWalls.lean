module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhysicsMath.StatisticalMechanics.ActiveMatter.RunAndTumbleStationary

/-!
# Run and tumble between two walls: particles stick, and push

A run-and-tumble particle without a force between walls at `0` and `ℓ`. At a wall it waits until it
turns. So besides the densities `R`, `L` in between there are the probabilities `a` to wait at the
right wall and `b` at the left one. In the stationary state the fraction `(v/γ)/(ℓ + v/γ)` of the
particles is at the walls and the density between them is constant.

A waiting particle pushes against the wall with its force of self-propulsion, which is `v` for the
mobility `1`. The mean force on a wall is `D` times the density between the walls, with
`D = v²/(2γ)`: the law of the ideal gas with the temperature `D`, but with the density in the
middle, which is smaller than the mean density `1/ℓ`.

## Physical assumptions
The equations of run and tumble between the walls, and the balance at the walls: particles arrive at
the rate `v R(ℓ)` resp. `v L(0)`, turn at the rate `γ`, and leave at once
(`IsWalledRunAndTumble`).

## Main results
- `IsWalledRunAndTumble.eq`: the stationary state
- `isWalledRunAndTumble`: it exists
- `IsWalledRunAndTumble.wall_fraction`, `IsWalledRunAndTumble.wall_force`

## References
- J. Tailleur, M. E. Cates, *Statistical Mechanics of Interacting Run-and-Tumble Bacteria*,
  Phys. Rev. Lett. **100**, 218103 (2008)
-/

@[expose] public section

open Set

namespace PhysicsMath.StatisticalMechanics.ActiveMatter

variable {v γ ℓ a b : ℝ} {R L : ℝ → ℝ}

/-- **The stationary state of run and tumble between two walls**: densities `R`, `L` on `[0, ℓ]`,
and the probabilities `a`, `b` to wait at the right and at the left wall. -/
structure IsWalledRunAndTumble (v γ ℓ : ℝ) (R L : ℝ → ℝ) (a b : ℝ) : Prop where
  /-- `(v R)' = -γ (R - L)`. -/
  right : ∀ x ∈ Icc 0 ℓ,
    HasDerivWithinAt (fun y => v * R y) (-(γ * (R x - L x))) (Icc 0 ℓ) x
  /-- `(v L)' = -γ (R - L)`. -/
  left : ∀ x ∈ Icc 0 ℓ,
    HasDerivWithinAt (fun y => v * L y) (-(γ * (R x - L x))) (Icc 0 ℓ) x
  /-- As many particles arrive at the right wall as turn there. -/
  arrive_right : v * R ℓ = γ * a
  /-- The particles that turn at the right wall leave it to the left. -/
  leave_right : v * L ℓ = γ * a
  /-- As many particles arrive at the left wall as turn there. -/
  arrive_left : v * L 0 = γ * b
  /-- The particles that turn at the left wall leave it to the right. -/
  leave_left : v * R 0 = γ * b
  /-- The particle is somewhere. -/
  total : (∫ x in 0..ℓ, (R x + L x)) + a + b = 1

/-- **The stationary state between two walls**: the densities are constant and equal, and so are
the probabilities to wait at the walls. -/
theorem IsWalledRunAndTumble.eq (h : IsWalledRunAndTumble v γ ℓ R L a b) (hv : 0 < v)
    (hγ : 0 < γ) (hℓ : 0 ≤ ℓ) :
    (∀ x ∈ Icc 0 ℓ, R x = 1 / (2 * (ℓ + v / γ)) ∧ L x = 1 / (2 * (ℓ + v / γ)))
      ∧ a = v / γ / (2 * (ℓ + v / γ)) ∧ b = v / γ / (2 * (ℓ + v / γ)) := by
  have h0 : (0 : ℝ) ∈ Icc 0 ℓ := ⟨le_rfl, hℓ⟩
  have hℓℓ : ℓ ∈ Icc 0 ℓ := ⟨hℓ, le_rfl⟩
  have const : ∀ φ : ℝ → ℝ, (∀ x ∈ Icc 0 ℓ, HasDerivWithinAt φ 0 (Icc 0 ℓ) x) →
      ∀ x ∈ Icc 0 ℓ, φ x = φ 0 := fun φ hφ =>
    constant_of_has_deriv_right_zero (fun x hx => (hφ x hx).continuousWithinAt) fun x hx =>
      (hφ x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)
  have hflux : ∀ x ∈ Icc 0 ℓ, v * R x - v * L x = 0 := fun x hx => by
    rw [const (fun y => v * R y - v * L y)
      (fun y hy => ((h.right y hy).sub (h.left y hy)).congr_deriv (sub_self _)) x hx,
      h.leave_left, h.arrive_left, sub_self]
  have hRL : ∀ x ∈ Icc 0 ℓ, R x = L x := fun x hx =>
    mul_left_cancel₀ hv.ne' (sub_eq_zero.1 (hflux x hx))
  have hR : ∀ x ∈ Icc 0 ℓ, R x = R 0 := fun x hx => by
    refine mul_left_cancel₀ hv.ne' (const (fun y => v * R y) (fun y hy => ?_) x hx)
    exact (h.right y hy).congr_deriv (by rw [hRL y hy, sub_self, mul_zero, neg_zero])
  have ha : a = v * R 0 / γ := by
    rw [eq_div_iff hγ.ne', mul_comm, ← h.arrive_right, hR ℓ hℓℓ]
  have hb : b = v * R 0 / γ := by
    rw [eq_div_iff hγ.ne', mul_comm, ← h.leave_left]
  have hint : ∫ x in 0..ℓ, (R x + L x) = ℓ * (2 * R 0) := by
    rw [intervalIntegral.integral_congr (g := fun _ => 2 * R 0) fun x hx => ?_,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [uIcc_of_le hℓ] at hx
    simp only
    rw [← hRL x hx, hR x hx]
    ring
  have hden : 0 < ℓ + v / γ := add_pos_of_nonneg_of_pos hℓ (div_pos hv hγ)
  have hc : R 0 = 1 / (2 * (ℓ + v / γ)) := by
    have := h.total
    rw [hint, ha, hb] at this
    rw [eq_div_iff (mul_ne_zero two_ne_zero hden.ne'), ← this]
    ring
  have hwall : v * R 0 / γ = v / γ / (2 * (ℓ + v / γ)) := by
    rw [hc]
    ring
  exact ⟨fun x hx => ⟨(hR x hx).trans hc, (hRL x hx).symm.trans ((hR x hx).trans hc)⟩,
    ha.trans hwall, hb.trans hwall⟩

/-- The stationary state between two walls exists. -/
theorem isWalledRunAndTumble (hv : 0 < v) (hγ : 0 < γ) (hℓ : 0 ≤ ℓ) :
    IsWalledRunAndTumble v γ ℓ (fun _ => 1 / (2 * (ℓ + v / γ)))
      (fun _ => 1 / (2 * (ℓ + v / γ))) (v / γ / (2 * (ℓ + v / γ)))
      (v / γ / (2 * (ℓ + v / γ))) := by
  have hden : ℓ + v / γ ≠ 0 := (add_pos_of_nonneg_of_pos hℓ (div_pos hv hγ)).ne'
  have hwall : v * (1 / (2 * (ℓ + v / γ))) = γ * (v / γ / (2 * (ℓ + v / γ))) := by
    rw [mul_div_assoc', mul_div_assoc', mul_div_cancel₀ _ hγ.ne', mul_one]
  have hd : ∀ x ∈ Icc 0 ℓ, HasDerivWithinAt (fun _ : ℝ => v * (1 / (2 * (ℓ + v / γ))))
      (-(γ * (1 / (2 * (ℓ + v / γ)) - 1 / (2 * (ℓ + v / γ))))) (Icc 0 ℓ) x := fun x _ => by
    rw [sub_self, mul_zero, neg_zero]
    exact hasDerivWithinAt_const x _ _
  refine ⟨hd, hd, hwall, hwall, hwall, hwall, ?_⟩
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have := hγ.ne'
  field_simp
  ring

/-- **The fraction of the particles at the walls** is `(v/γ)/(ℓ + v/γ)`. -/
theorem IsWalledRunAndTumble.wall_fraction (h : IsWalledRunAndTumble v γ ℓ R L a b) (hv : 0 < v)
    (hγ : 0 < γ) (hℓ : 0 ≤ ℓ) : a + b = v / γ / (ℓ + v / γ) := by
  obtain ⟨-, ha, hb⟩ := h.eq hv hγ hℓ
  rw [ha, hb, ← add_div, ← two_mul, mul_div_mul_left _ _ two_ne_zero]

/-- **The pressure of a self-propelled particle on a wall**: the mean force `v a` on the right wall
and `v b` on the left wall are `D = v²/(2γ)` times the density `R + L` anywhere between the
walls. -/
theorem IsWalledRunAndTumble.wall_force (h : IsWalledRunAndTumble v γ ℓ R L a b) (hv : 0 < v)
    (hγ : 0 < γ) (hℓ : 0 ≤ ℓ) {x : ℝ} (hx : x ∈ Icc 0 ℓ) :
    v * a = v ^ 2 / (2 * γ) * (R x + L x) ∧ v * b = v ^ 2 / (2 * γ) * (R x + L x) := by
  obtain ⟨hRL, ha, hb⟩ := h.eq hv hγ hℓ
  have e : v * (v / γ / (2 * (ℓ + v / γ))) = v ^ 2 / (2 * γ) * (R x + L x) := by
    rw [(hRL x hx).1, (hRL x hx).2]
    generalize ℓ + v / γ = X
    ring
  exact ⟨ha ▸ e, hb ▸ e⟩

end PhysicsMath.StatisticalMechanics.ActiveMatter

module

public import PhysicsMath.Astrophysics.StellarStructure.MaximumMass
public import PhysicsMath.Astrophysics.StellarStructure.Polytrope

/-!
# The polytrope of index one

For `n = 1`, that is `P = K ρ²`, the equation of Lane and Emden is solved by `θ = sin ξ/ξ`, with
the surface at `ξ₁ = π`. So stars in equilibrium with a density that does not increase outwards
exist for every `K`, `G` and central density. They satisfy the hypotheses of the theorem on the
maximum mass, with `K ρ_c^{2/3}` for its constant.

## Physical assumptions
- Those of `Polytrope.lean` and `MaximumMass.lean`.

## Main results
- `polytropeOne`: the solution with a surface
- `polytropeOne_totalMass_sq_le`
-/

@[expose] public section

open Set
open scoped Real

namespace PhysicsMath.Astrophysics.StellarStructure

/-- The solution `sin ξ/ξ` of index `1`. -/
noncomputable def polytropeOne : LaneEmdenSolution 1 where
  ξ₁ := π
  ξ₁_pos := Real.pi_pos
  θ := Real.sinc
  w ξ := ξ * Real.cos ξ - Real.sin ξ
  continuousOn_θ := Real.continuous_sinc.continuousOn
  continuousOn_w := by fun_prop
  θ_nonneg ξ hξ := by
    rcases eq_or_ne ξ 0 with rfl | h
    · simp
    rw [Real.sinc_of_ne_zero h]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hξ.1 hξ.2) hξ.1
  θ_surface := by rw [Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
  w_zero := by simp
  solves ξ hξ := isLaneEmden_one ξ hξ.1

/-- The polytrope of index `1` satisfies the hypotheses of `Star.totalMass_sq_le` with the
constant `K ρ_c^{2/3}`, so the theorem is not empty. -/
theorem polytropeOne_totalMass_sq_le {K G ρc : ℝ} (hK : 0 < K) (hG : 0 < G) (hρ : 0 < ρc) :
    (polytropeOne.star one_pos hK hG hρ).totalMass ^ 2
      ≤ 2520 / π * (K * ρc ^ (2 / 3 : ℝ) / G) ^ 3 := by
  set s := polytropeOne.star one_pos hK hG hρ with hs
  have ha : AntitoneOn s.density (Icc 0 s.R) := polytropeOne.antitoneOn_density_star _ _ _ _
  refine s.totalMass_sq_le (polytropeOne.isInEquilibrium_star _ _ _ _) hG
    (mul_pos hK (Real.rpow_pos_of_pos hρ _)) ha fun r hr => ?_
  have h0 : (0 : ℝ) ∈ Icc 0 s.R := left_mem_Icc.2 s.R_pos.le
  have hρr := s.density_nonneg r hr
  have hρ0 : s.density 0 = ρc := by
    simp [hs, LaneEmdenSolution.star, polytropeOne]
  have hle : s.density r ≤ ρc := hρ0 ▸ ha h0 hr hr.1
  have he : s.pressure r = K * s.density r ^ (1 + 1 / 1 : ℝ) :=
    polytropeOne.pressure_star_eq _ _ _ _ hr
  have e : s.density r ^ (1 + 1 / 1 : ℝ)
      = s.density r ^ (2 / 3 : ℝ) * s.density r ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_add_of_nonneg hρr (by norm_num) (by norm_num)]
    norm_num
  rw [he, e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hρr hle (by norm_num)) hK.le) (Real.rpow_nonneg hρr _)

end PhysicsMath.Astrophysics.StellarStructure

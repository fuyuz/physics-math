module

public import PhysicsMath.StatisticalMechanics.Percolation.Tree

/-!
# Critical exponents of percolation on the tree

With two successors at every site `θ(p) = (2p - 1)/p²` above `p_c = 1/2`, and the mean cluster
size is `1/(1 - 2p)` below: the critical exponents are `β = 1` and `γ = 1`, those of mean-field
theory.

## Physical assumptions
- Bond percolation on the tree with two successors at every site (`Percolation/Tree.lean`).

## Main results
- `theta_tree_two`: `θ(p) = (2p - 1)/p²` for `p ≥ 1/2`
- `tendsto_theta_tree_two_div`: `θ(p)/(p - p_c) → 8`, the exponent `β = 1`
- `tendsto_meanClusterSize_tree_two_mul`: `χ(p) (p_c - p) → 1/2`, the exponent `γ = 1`

## References
- S. R. Broadbent, J. M. Hammersley, Proc. Camb. Philos. Soc. **53**, 629 (1957)
-/

@[expose] public section

open Filter Topology Set unitInterval
open scoped ENNReal

namespace PhysicsMath.StatisticalMechanics.Percolation

variable {p : I}

/-! ### Two successors -/

/-- **The percolation probability with two successors**: `θ(p) = (2p - 1)/p²` for `p ≥ 1/2`. -/
theorem theta_tree_two (h : 1 / 2 ≤ (p : ℝ)) :
    theta (treeGraph 2) p [] = (2 * p - 1) / (p : ℝ) ^ 2 := by
  have hp0 : 0 < (p : ℝ) := lt_of_lt_of_le (by norm_num) h
  set x : ℝ := (2 * p - 1) / (p : ℝ) ^ 2 with hx
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (sq_nonneg _)
  have hx1 : x ≤ 1 := (div_le_one (pow_pos hp0 2)).2 (by nlinarith [sq_nonneg ((p : ℝ) - 1)])
  have hpx : (p : ℝ) ^ 2 * x = 2 * p - 1 := by rw [hx, mul_div_cancel₀ _ (pow_pos hp0 2).ne']
  have hfix : x ≤ 1 - (1 - p * x) ^ 2 := by
    refine le_of_eq ?_
    linear_combination x * hpx
  refine le_antisymm ?_ (le_theta_tree_of_le hx1 hfix)
  set t := theta (treeGraph 2) p [] with ht
  have heq : t = 1 - (1 - p * t) ^ 2 := theta_tree_eq 2 p
  have h2 : t * ((p : ℝ) ^ 2 * (t - x)) = 0 := by linear_combination heq - t * hpx
  rcases mul_eq_zero.1 h2 with h0 | h0
  · exact h0.le.trans hx0
  · exact (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (pow_pos hp0 2).ne')).le

/-- One half, the critical probability of the tree with two successors. -/
noncomputable def treeHalf : I := ⟨1 / 2, by norm_num, by norm_num⟩

@[simp]
theorem coe_treeHalf : (treeHalf : ℝ) = 1 / 2 := (rfl)

/-- **The exponent `β = 1`**: `θ(p)/(p - p_c) → 8` from above. -/
theorem tendsto_theta_tree_two_div :
    Tendsto (fun p : I => theta (treeGraph 2) p [] / ((p : ℝ) - 1 / 2))
      (𝓝[>] treeHalf) (𝓝 8) := by
  have hc : Tendsto (fun p : I => 2 / (p : ℝ) ^ 2) (𝓝[>] treeHalf) (𝓝 (2 / (1 / 2) ^ 2)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.div
      (continuous_subtypeVal.tendsto' _ _ coe_treeHalf |>.pow 2) (by norm_num))
  rw [show (2 : ℝ) / (1 / 2) ^ 2 = 8 by norm_num] at hc
  refine hc.congr' (eventually_nhdsWithin_of_forall fun p hp => ?_)
  have h : 1 / 2 < (p : ℝ) := coe_treeHalf ▸ Subtype.coe_lt_coe.2 hp
  have h1 : (p : ℝ) - 1 / 2 ≠ 0 := by linarith
  have h2 : (p : ℝ) ≠ 0 := by linarith
  dsimp only
  rw [theta_tree_two h.le, eq_div_iff h1]
  field_simp

/-- **The exponent `γ = 1`**: `χ(p) (p_c - p) → 1/2` from below. -/
theorem tendsto_meanClusterSize_tree_two_mul :
    Tendsto (fun p : I => (meanClusterSize (treeGraph 2) p []).toReal * (1 / 2 - (p : ℝ)))
      (𝓝[<] treeHalf) (𝓝 (1 / 2)) := by
  refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun p hp => ?_)
  have h : (p : ℝ) < 1 / 2 := coe_treeHalf ▸ Subtype.coe_lt_coe.2 hp
  have h2 : ((2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal p = ENNReal.ofReal (2 * p) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, Nat.cast_ofNat]
  dsimp only
  rw [meanClusterSize_tree, h2, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by
    have := p.2.1; positivity), ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith)]
  have h3 : (1 : ℝ) - 2 * p ≠ 0 := by linarith
  field_simp

end PhysicsMath.StatisticalMechanics.Percolation

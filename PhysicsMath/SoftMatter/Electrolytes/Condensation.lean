module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The condensation of counterions on a charged line (Manning)

A counterion of the charge `q` in the field of a long line with the charge `ρ` per length of the
opposite sign has the energy `(|qρ|/(2πε)) ln r`, so its probability density in the plane around
the line is proportional to `r^{-2ξ}` with `ξ = |qρ|/(4πεT)`. In a cylindrical cell `a < r < R`
the weight of the distance is therefore `r^{1 - 2ξ}`. In the limit of a large cell the ion is lost
for `ξ ≤ 1` and stays at a finite distance for `ξ > 1`.

## Physical assumptions
- A single counterion without interaction with other ions (dilute limit), a line of the charge
  `ρ` and the radius `a` in a solvent of the permittivity `ε`, and the **Boltzmann distribution**
  in the potential of the line (**inputs**; `k_B = 1`).

## Main definitions
- `manningParameter`: `ξ`
- `boundProbability`: the probability of `r < d` in the cell of the radius `R`

## Main results
- `tendsto_boundProbability_of_le`: for `ξ ≤ 1` it tends to `0` for every `d`
- `tendsto_boundProbability_of_lt`: for `ξ > 1` it tends to `1 - (a/d)^{2ξ - 2}`
- `tendsto_boundProbability_bound`: which tends to `1` for large `d`

## Not covered
The condensed fraction of many counterions.

## References
- G. S. Manning, *Limiting Laws and Counterion Condensation in Polyelectrolyte Solutions I.
  Colligative Properties*, J. Chem. Phys. **51**, 924 (1969)
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.SoftMatter.Electrolytes

variable {a d ξ : ℝ}

/-- **The parameter of Manning**, `ξ = |qρ|/(4πεT)`. -/
noncomputable def manningParameter (q ρ ε T : ℝ) : ℝ :=
  |q * ρ| / (4 * π * ε * T)

/-- The probability that the counterion in the cell `a < r < R` is closer to the axis than `d`:
`∫_a^d r^{1-2ξ} dr / ∫_a^R r^{1-2ξ} dr`. It is a probability for `d` between `a` and `R`. -/
noncomputable def boundProbability (ξ a d R : ℝ) : ℝ :=
  (∫ r in a..d, r ^ (1 - 2 * ξ)) / ∫ r in a..R, r ^ (1 - 2 * ξ)

private theorem zero_notMem_uIcc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (0 : ℝ) ∉ uIcc a b :=
  fun h => (lt_min ha hb).not_ge h.1

private theorem integral_weight {R : ℝ} (ha : 0 < a) (hR : 0 < R) (hξ : ξ ≠ 1) :
    ∫ r in a..R, r ^ (1 - 2 * ξ)
      = (R ^ (2 - 2 * ξ) - a ^ (2 - 2 * ξ)) / (2 - 2 * ξ) := by
  rw [integral_rpow (Or.inr ⟨fun h => hξ (by linarith), zero_notMem_uIcc ha hR⟩),
    show 1 - 2 * ξ + 1 = 2 - 2 * ξ by ring]

private theorem integral_weight_one {R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ∫ r in a..R, r ^ (1 - 2 * (1 : ℝ)) = log R - log a := by
  have h : (1 - 2 * (1 : ℝ)) = -1 := by norm_num
  simp only [h, rpow_neg_one]
  rw [integral_inv (zero_notMem_uIcc ha hR), log_div hR.ne' ha.ne']

/-- **Below the threshold the ion is lost**: for `ξ ≤ 1` the probability to be within any fixed
distance tends to zero as the cell grows. -/
theorem tendsto_boundProbability_of_le (ha : 0 < a) (hξ : ξ ≤ 1) (d : ℝ) :
    Tendsto (boundProbability ξ a d) atTop (𝓝 0) := by
  refine Tendsto.div_atTop tendsto_const_nhds ?_
  rcases hξ.eq_or_lt with rfl | h
  · refine (tendsto_atTop_add_const_right _ (-log a) tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [integral_weight_one ha hR, sub_eq_add_neg]
  · have h2 : 0 < 2 - 2 * ξ := by linarith
    refine ((tendsto_atTop_add_const_right _ (-(a ^ (2 - 2 * ξ)))
      (tendsto_rpow_atTop h2)).atTop_div_const h2).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    simp only [← sub_eq_add_neg]
    exact (integral_weight ha hR h.ne).symm

/-- **Above the threshold the ion stays bound**: for `ξ > 1` the probability to be closer than
`d` tends to `1 - (a/d)^{2ξ-2}` as the cell grows. -/
theorem tendsto_boundProbability_of_lt (ha : 0 < a) (hd : 0 < d) (hξ : 1 < ξ) :
    Tendsto (boundProbability ξ a d) atTop (𝓝 (1 - (a / d) ^ (2 * ξ - 2))) := by
  have h2 : 2 - 2 * ξ < 0 := by linarith
  have hlim : Tendsto (fun R : ℝ => (R ^ (2 - 2 * ξ) - a ^ (2 - 2 * ξ)) / (2 - 2 * ξ)) atTop
      (𝓝 ((0 - a ^ (2 - 2 * ξ)) / (2 - 2 * ξ))) := by
    have h := tendsto_rpow_neg_atTop (y := 2 * ξ - 2) (by linarith)
    rw [neg_sub] at h
    exact (h.sub_const _).div_const _
  have ha' : 0 < a ^ (2 - 2 * ξ) := rpow_pos_of_pos ha _
  have h3 : (0 - a ^ (2 - 2 * ξ)) / (2 - 2 * ξ) ≠ 0 :=
    div_ne_zero (by linarith) h2.ne
  have hval : (∫ r in a..d, r ^ (1 - 2 * ξ)) / ((0 - a ^ (2 - 2 * ξ)) / (2 - 2 * ξ))
      = 1 - (a / d) ^ (2 * ξ - 2) := by
    have h4 : (a / d) ^ (2 * ξ - 2) = d ^ (2 - 2 * ξ) / a ^ (2 - 2 * ξ) := by
      rw [div_rpow ha.le hd.le, show 2 * ξ - 2 = -(2 - 2 * ξ) by ring, rpow_neg ha.le,
        rpow_neg hd.le, inv_div_inv]
    have := h2.ne
    have := ha'.ne'
    rw [integral_weight ha hd hξ.ne', h4, zero_sub, div_div_div_cancel_right₀ h2.ne, div_neg,
      sub_div, div_self ha'.ne', neg_sub]
  rw [← hval]
  refine tendsto_const_nhds.div (hlim.congr' ?_) h3
  filter_upwards [eventually_gt_atTop 0] with R hR using (integral_weight ha hR hξ.ne').symm

/-- For `ξ > 1` the limit of the bound probability tends to `1` for large distances: in the limit
of the infinite cell the ion is at a finite distance with certainty. -/
theorem tendsto_boundProbability_bound (a : ℝ) (hξ : 1 < ξ) :
    Tendsto (fun d => 1 - (a / d) ^ (2 * ξ - 2)) atTop (𝓝 1) := by
  have h : 0 < 2 * ξ - 2 := by linarith
  have h1 : Tendsto (fun d => a / d) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 := (h1.rpow_const (p := 2 * ξ - 2) (Or.inr h.le)).const_sub 1
  rwa [zero_rpow h.ne', sub_zero] at h2

end PhysicsMath.SoftMatter.Electrolytes

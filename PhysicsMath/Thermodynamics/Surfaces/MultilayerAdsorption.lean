module

public import Mathlib.Analysis.SpecificLimits.Normed
public import PhysicsMath.StatisticalMechanics.GrandCanonical.Examples.SingleSite

/-!
# Adsorption in many layers: Brunauer, Emmett and Teller

A site of the surface holds any number `m = 0, 1, 2, …` of particles, stacked on each other, with
the weight `1` for `m = 0` and `c y^m` for `m ≥ 1`. The partition function is `1 + c y/(1-y)`, the
mean number of particles `c y / ((1-y)(1 + (c-1) y))`. It diverges for `y → 1`, where the vapour
condenses.

## Physical assumptions
- Independent sites with a stack of particles of any height, without interaction between stacks.
  The first particle binds with a strength different from that of the further ones, which all bind
  as in the liquid: the weights `c y^m`, an input that describes the system and an approximation.
  `y` is the pressure of the vapour over its saturation pressure, `0 ≤ y < 1`.
- The weights are those of the grand canonical distribution of one site.

## Main results
- `hasSum_stackWeight`, `hasSum_mul_stackWeight`: partition function and mean number
- `meanLayers_eq`, `tendsto_meanLayers_atTop`
- `bet_line`: `y/(θ(1-y)) = 1/c + (c-1) y/c`
- `meanNumber_single_layer`: with one layer it is Langmuir's isotherm

## Not covered
Lateral interaction, a finite number of layers and porous surfaces.

## References
- S. Brunauer, P. H. Emmett, E. Teller, *Adsorption of Gases in Multimolecular Layers*, J. Am.
  Chem. Soc. **60**, 309 (1938)
-/

@[expose] public section

open Real Filter Set PhysicsMath.StatisticalMechanics.GrandCanonical
open PhysicsMath.StatisticalMechanics.GrandCanonical.Examples.SingleSite
open PhysicsMath.StatisticalMechanics.Canonical
open scoped Topology

namespace PhysicsMath.Thermodynamics.Surfaces

variable {c y : ℝ}

/-- The weight of a stack of `m` particles: `1` for the empty site and `c y^m` for `m ≥ 1`. -/
def stackWeight (c y : ℝ) (m : ℕ) : ℝ := if m = 0 then 1 else c * y ^ m

/-- **The partition function of a site** is `1 + c y/(1-y)`. -/
theorem hasSum_stackWeight (c : ℝ) (hy : |y| < 1) :
    HasSum (stackWeight c y) (1 + c * y / (1 - y)) := by
  have h : HasSum (fun m : ℕ => stackWeight c y (m + 1)) (c * y / (1 - y)) := by
    have h := (hasSum_geometric_of_abs_lt_one hy).mul_left (c * y)
    rw [← div_eq_mul_inv] at h
    refine h.congr_fun fun m => ?_
    rw [stackWeight, ite_eq_right m.succ_ne_zero, pow_succ']
    ring
  exact h.zero_add

/-- The sum `∑ m w_m = c y/(1-y)²`. -/
theorem hasSum_mul_stackWeight (c : ℝ) (hy : |y| < 1) :
    HasSum (fun m : ℕ => m * stackWeight c y m) (c * (y / (1 - y) ^ 2)) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := y)
    (by rwa [norm_eq_abs])).mul_left c
  refine h.congr_fun fun m => ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [stackWeight, ite_eq_right hm]
  ring

/-- The mean number of particles on a site, `θ = ∑ m w_m / ∑ w_m`. -/
noncomputable def meanLayers (c y : ℝ) : ℝ := (∑' m : ℕ, m * stackWeight c y m)
  / ∑' m, stackWeight c y m

private theorem partition_pos (hc : 0 < c) (hy : y ∈ Ico (0 : ℝ) 1) :
    0 < 1 + (c - 1) * y := by
  have h : 1 + (c - 1) * y = (1 - y) + c * y := by ring
  rw [h]
  exact add_pos_of_pos_of_nonneg (sub_pos.2 hy.2) (mul_nonneg hc.le hy.1)

/-- **The isotherm of Brunauer, Emmett and Teller** `θ = c y/((1-y)(1 + (c-1) y))`. -/
theorem meanLayers_eq (hc : 0 < c) (hy : y ∈ Ico (0 : ℝ) 1) :
    meanLayers c y = c * y / ((1 - y) * (1 + (c - 1) * y)) := by
  have hy1 : |y| < 1 := by
    rw [abs_of_nonneg hy.1]
    exact hy.2
  have h1 : (1 : ℝ) - y ≠ 0 := (sub_pos.2 hy.2).ne'
  have h2 := (partition_pos hc hy).ne'
  have hZ : 1 + c * y / (1 - y) = (1 + (c - 1) * y) / (1 - y) := by
    field_simp
    ring
  rw [meanLayers, (hasSum_mul_stackWeight c hy1).tsum_eq, (hasSum_stackWeight c hy1).tsum_eq, hZ]
  field_simp

/-- **The amount adsorbed diverges** as the vapour approaches saturation, `y → 1`. -/
theorem tendsto_meanLayers_atTop (hc : 0 < c) :
    Tendsto (meanLayers c) (𝓝[<] 1) atTop := by
  have hmem : ∀ᶠ y in 𝓝[<] (1 : ℝ), y ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT one_pos
  have hnum : Tendsto (fun y : ℝ => c * y / (1 + (c - 1) * y)) (𝓝[<] 1) (𝓝 1) := by
    have h : ContinuousAt (fun y : ℝ => c * y / (1 + (c - 1) * y)) 1 :=
      (continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
        (by simpa using hc.ne')
    have e : c * 1 / (1 + (c - 1) * 1) = 1 := by
      rw [mul_one, mul_one, add_sub_cancel, div_self hc.ne']
    have h' := h.tendsto
    rw [e] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun y : ℝ => (1 - y)⁻¹) (𝓝[<] 1) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun y : ℝ => 1 - y) (𝓝 1) (𝓝 (1 - 1)) := tendsto_id.const_sub 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : y < 1)
      exact sub_pos.2 hy
  refine (hnum.pos_mul_atTop one_pos hinv).congr' ?_
  filter_upwards [hmem] with y hy
  rw [meanLayers_eq hc hy, ← div_eq_mul_inv, div_div, mul_comm (1 + _)]

/-- **The straight line of Brunauer, Emmett and Teller**: `y/(θ (1-y)) = 1/c + (c-1) y/c`, from
which `c` and the number of sites are read off measurements. -/
theorem bet_line (hc : 0 < c) (hy : y ∈ Ioo (0 : ℝ) 1) :
    y / (meanLayers c y * (1 - y)) = 1 / c + (c - 1) / c * y := by
  have h0 := hy.1.ne'
  have h1 : (1 : ℝ) - y ≠ 0 := (sub_pos.2 hy.2).ne'
  have h2 := (partition_pos hc (Ioo_subset_Ico_self hy)).ne'
  have := hc.ne'
  rw [meanLayers_eq hc (Ioo_subset_Ico_self hy)]
  field_simp

/-- **With one layer only it is Langmuir's isotherm** `c y/(1 + c y)`: the occupation of the site
of `SingleSite.lean` whose weight `e^{-β (ε - μ)}` is `c y`. -/
theorem meanNumber_single_layer {β ε μ : ℝ} (h : exp (-β * (ε - μ)) = c * y) :
    meanEnergy number (grandCanonical (energy ε) number β μ)
      = (∑ m ∈ Finset.range 2, m * stackWeight c y m)
        / ∑ m ∈ Finset.range 2, stackWeight c y m := by
  have h1 : exp (β * (ε - μ)) = (c * y)⁻¹ := by
    rw [← h, ← exp_neg, neg_mul, neg_neg]
  have h0 : c * y ≠ 0 := h ▸ (exp_pos _).ne'
  have h2 : 1 + c * y ≠ 0 := h ▸ (add_pos one_pos (exp_pos _)).ne'
  have e : (c * y)⁻¹ + 1 = (1 + c * y) / (c * y) := by
    rw [add_div, div_self h0, one_div]
  rw [meanNumber_site, h1, e, one_div_div]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, stackWeight, ↓reduceIte, one_ne_zero,
    pow_one, Nat.cast_zero, Nat.cast_one, zero_mul, zero_add, one_mul]

end PhysicsMath.Thermodynamics.Surfaces

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PhysicsMath.Astrophysics.StellarStructure.Basic

/-!
# The pressure at the centre of a star

Hydrostatic equilibrium bounds the central pressure by the mass and the radius alone. If the
density does not increase outwards, there are sharper bounds from both sides,

`½ (4π/3)^{1/3} G ρ̄^{4/3} M^{2/3} ≤ P(0) ≤ ½ (4π/3)^{1/3} G ρ(0)^{4/3} M^{2/3}`,

with the mean density `ρ̄ = 3M/(4πR³)`. Both are equalities for a star of constant density.

## Physical assumptions
- Hydrostatic equilibrium, `Star.IsInEquilibrium` (see `Hydrostatics.lean`), with `G ≥ 0`.

## Main results
- `Star.central_pressure_ge`: `P(0) ≥ G M²/(8π R⁴)`
- `Star.central_pressure_ge_of_antitoneOn`: `P(0) ≥ 3 G M²/(8π R⁴)`, and in terms of the mean
  density `Star.central_pressure_ge_meanDensity`
- `Star.central_pressure_le`: `P(0) ≤ ½ (4π/3)^{1/3} G ρ(0)^{4/3} M^{2/3}`

## References
- S. Chandrasekhar, *An Introduction to the Study of Stellar Structure*, ch. III
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace PhysicsMath.Astrophysics.StellarStructure

namespace Star

variable (s : Star) {G : ℝ}

/-- The mean density `ρ̄ = M / (4π R³/3)`. -/
noncomputable def meanDensity : ℝ := s.totalMass / (4 * π / 3 * s.R ^ 3)

/-- `m²/r⁴` is continuous up to the centre, where it vanishes. -/
theorem continuousOn_mass_sq_div :
    ContinuousOn (fun r => s.mass r ^ 2 / r ^ 4) (Icc 0 s.R) := by
  intro r hr
  rcases hr.1.eq_or_lt with rfl | h0
  · obtain ⟨B, hB⟩ := s.exists_mass_le
    have hlim : Tendsto (fun r : ℝ => B ^ 2 * r ^ 2) (𝓝[Icc 0 s.R] 0) (𝓝 0) := by
      have h : Continuous fun r : ℝ => B ^ 2 * r ^ 2 := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have h0' : s.mass 0 ^ 2 / (0 : ℝ) ^ 4 = 0 := by simp
    rw [ContinuousWithinAt, h0']
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards with r
      positivity
    filter_upwards [self_mem_nhdsWithin] with r hr
    rcases hr.1.eq_or_lt with rfl | h0
    · simp
    rw [div_le_iff₀ (pow_pos h0 4)]
    exact (pow_le_pow_left₀ (s.mass_nonneg hr) (hB r hr) 2).trans_eq (by ring)
  · exact ((s.continuousOn_mass r hr).pow 2).div (continuous_pow 4).continuousWithinAt
      (pow_ne_zero 4 h0.ne')

/-- `P + k G m²/(8π r⁴)` does not increase outwards if `(k - 1) ρ r³ ≤ k m/(2π)`. -/
private theorem antitoneOn_pressure_add (h : s.IsInEquilibrium G) (hG : 0 ≤ G) (k : ℝ)
    (hk : ∀ r ∈ Ioo 0 s.R, (k - 1) * (s.density r * r ^ 3) ≤ k * s.mass r / (2 * π)) :
    AntitoneOn (fun r => s.pressure r + k * G / (8 * π) * (s.mass r ^ 2 / r ^ 4))
      (Icc 0 s.R) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (s.continuousOn_pressure.add (continuousOn_const.mul s.continuousOn_mass_sq_div))
    (f' := fun r => G * s.mass r / r ^ 5
      * ((k - 1) * (s.density r * r ^ 3) - k * s.mass r / (2 * π))) (fun r hr => ?_) fun r hr => ?_
  · rw [interior_Icc] at hr ⊢
    have hr0 : r ≠ 0 := hr.1.ne'
    refine (((h r hr).add ((((s.hasDerivAt_mass hr).fun_pow 2).fun_div (hasDerivAt_pow 4 r)
      (pow_ne_zero 4 hr0)).const_mul (k * G / (8 * π)))).congr_deriv ?_).hasDerivWithinAt
    have := Real.pi_pos.ne'
    push_cast
    field_simp
    ring
  · rw [interior_Icc] at hr
    have hm := s.mass_nonneg (Ioo_subset_Icc_self hr)
    have := hr.1
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 (hk r hr))

private theorem le_central_pressure_of_antitoneOn_add {c : ℝ}
    (h : AntitoneOn (fun r => s.pressure r + c * (s.mass r ^ 2 / r ^ 4)) (Icc 0 s.R)) :
    c * (s.totalMass ^ 2 / s.R ^ 4) ≤ s.pressure 0 := by
  have h' := h (left_mem_Icc.2 s.R_pos.le) (right_mem_Icc.2 s.R_pos.le) s.R_pos.le
  simpa [s.pressure_surface, totalMass] using h'

/-- **The central pressure of a star** is at least `G M²/(8π R⁴)`. -/
theorem central_pressure_ge (h : s.IsInEquilibrium G) (hG : 0 ≤ G) :
    G * s.totalMass ^ 2 / (8 * π * s.R ^ 4) ≤ s.pressure 0 := by
  have hk := s.antitoneOn_pressure_add h hG 1 fun r hr => by
    have := s.mass_nonneg (Ioo_subset_Icc_self hr)
    rw [sub_self, zero_mul, one_mul]
    positivity
  refine le_of_eq_of_le ?_ (s.le_central_pressure_of_antitoneOn_add hk)
  ring

/-- If the density does not increase outwards, the central pressure is at least
`3 G M²/(8π R⁴)`. -/
theorem central_pressure_ge_of_antitoneOn (h : s.IsInEquilibrium G) (hG : 0 ≤ G)
    (ha : AntitoneOn s.density (Icc 0 s.R)) :
    3 * G * s.totalMass ^ 2 / (8 * π * s.R ^ 4) ≤ s.pressure 0 := by
  have hk := s.antitoneOn_pressure_add h hG 3 fun r hr => by
    have h1 := s.le_mass_of_antitoneOn ha (Ioo_subset_Icc_self hr)
    have := Real.pi_pos
    rw [le_div_iff₀ (by positivity)]
    linear_combination 3 * h1
  refine le_of_eq_of_le ?_ (s.le_central_pressure_of_antitoneOn_add hk)
  ring

private theorem rpow_bound_eq {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    (4 * π / 3 * a) ^ (4 / 3 : ℝ) * x ^ (2 / 3 : ℝ) * (3 / (8 * π))
      = 1 / 2 * (4 * π / 3) ^ (1 / 3 : ℝ) * a ^ (4 / 3 : ℝ) * x ^ (2 / 3 : ℝ) := by
  have hc : (0 : ℝ) < 4 * π / 3 := by positivity
  have h : (4 * π / 3) ^ (4 / 3 : ℝ) = 4 * π / 3 * (4 * π / 3) ^ (1 / 3 : ℝ) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hc, Real.rpow_one]
  rw [Real.mul_rpow hc.le ha, h]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- The lower bound `central_pressure_ge_of_antitoneOn` in terms of the mean density:
`½ (4π/3)^{1/3} G ρ̄^{4/3} M^{2/3} ≤ P(0)`. -/
theorem central_pressure_ge_meanDensity (h : s.IsInEquilibrium G) (hG : 0 ≤ G)
    (ha : AntitoneOn s.density (Icc 0 s.R)) :
    1 / 2 * (4 * π / 3) ^ (1 / 3 : ℝ) * G * s.meanDensity ^ (4 / 3 : ℝ)
      * s.totalMass ^ (2 / 3 : ℝ) ≤ s.pressure 0 := by
  refine le_of_eq_of_le ?_ (s.central_pressure_ge_of_antitoneOn h hG ha)
  have hR := s.R_pos
  have hπ := Real.pi_pos
  have hρ : 0 ≤ s.meanDensity := div_nonneg s.totalMass_nonneg (by positivity)
  have hM : s.totalMass = 4 * π / 3 * s.meanDensity * s.R ^ 3 := by
    rw [meanDensity]
    field_simp
  have h2 : (s.R ^ 3) ^ (2 / 3 : ℝ) = s.R ^ 2 := by
    rw [← Real.rpow_natCast_mul hR.le, ← Real.rpow_natCast s.R 2]
    norm_num
  have h3 : (4 * π / 3 * s.meanDensity) ^ (4 / 3 : ℝ) * (4 * π / 3 * s.meanDensity) ^ (2 / 3 : ℝ)
      = (4 * π / 3 * s.meanDensity) ^ 2 := by
    rw [← Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num),
      ← Real.rpow_natCast _ 2]
    norm_num
  have key := rpow_bound_eq hρ s.totalMass
  have hpow : s.totalMass ^ (2 / 3 : ℝ)
      = (4 * π / 3 * s.meanDensity) ^ (2 / 3 : ℝ) * s.R ^ 2 := by
    conv_lhs => rw [hM]
    rw [Real.mul_rpow (by positivity) (by positivity), h2]
  calc 1 / 2 * (4 * π / 3) ^ (1 / 3 : ℝ) * G * s.meanDensity ^ (4 / 3 : ℝ)
        * s.totalMass ^ (2 / 3 : ℝ)
      = G * ((4 * π / 3 * s.meanDensity) ^ (4 / 3 : ℝ) * s.totalMass ^ (2 / 3 : ℝ)
          * (3 / (8 * π))) := by
        rw [key]
        ring
    _ = G * ((4 * π / 3 * s.meanDensity) ^ 2 * s.R ^ 2 * (3 / (8 * π))) := by
        rw [hpow, ← mul_assoc ((4 * π / 3 * s.meanDensity) ^ (4 / 3 : ℝ)), h3]
    _ = 3 * G * s.totalMass ^ 2 / (8 * π * s.R ^ 4) := by
        conv_rhs => rw [hM]
        field_simp

/-- If the density does not increase outwards, the central pressure is at most
`½ (4π/3)^{1/3} G ρ(0)^{4/3} M^{2/3}`. -/
theorem central_pressure_le (h : s.IsInEquilibrium G) (hG : 0 ≤ G)
    (ha : AntitoneOn s.density (Icc 0 s.R)) :
    s.pressure 0 ≤ 1 / 2 * (4 * π / 3) ^ (1 / 3 : ℝ) * G * s.density 0 ^ (4 / 3 : ℝ)
      * s.totalMass ^ (2 / 3 : ℝ) := by
  have h00 : (0 : ℝ) ∈ Icc 0 s.R := left_mem_Icc.2 s.R_pos.le
  have hρ0 := s.density_nonneg 0 h00
  rcases hρ0.eq_or_lt with h0 | h0
  · -- no matter: the pressure is constant
    have hzero : ∀ r ∈ Icc 0 s.R, s.density r = 0 := fun r hr =>
      le_antisymm (h0 ▸ ha h00 hr hr.1) (s.density_nonneg r hr)
    have hmono : MonotoneOn s.pressure (Icc 0 s.R) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) s.continuousOn_pressure
        (f' := fun _ => 0) (fun r hr => ?_) fun _ _ => le_rfl
      rw [interior_Icc] at hr ⊢
      exact ((h r hr).congr_deriv (by simp [hzero r (Ioo_subset_Icc_self hr)])).hasDerivWithinAt
    have := hmono h00 (right_mem_Icc.2 s.R_pos.le) s.R_pos.le
    rw [s.pressure_surface] at this
    refine this.trans ?_
    rw [← h0, Real.zero_rpow (by norm_num), mul_zero, zero_mul]
  -- otherwise `m > 0` away from the centre
  set a := 4 * π / 3 * s.density 0 with haa
  have ha0 : 0 < a := by positivity
  have hm : ∀ r ∈ Ioc 0 s.R, 0 < s.mass r := by
    intro r hr
    have hcont : ContinuousWithinAt s.density (Icc 0 s.R) 0 := s.continuousOn_density 0 h00
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hcont (Ioi_mem_nhds h0))
    set t := min r (δ / 2) with ht
    have ht0 : 0 < t := lt_min hr.1 (half_pos hδ)
    have htR : t ∈ Icc 0 s.R := ⟨ht0.le, (min_le_left _ _).trans hr.2⟩
    have hρt : 0 < s.density t := hball ⟨by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos ht0]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ), htR⟩
    refine lt_of_lt_of_le ?_ ((s.le_mass_of_antitoneOn ha htR).trans
      (s.monotoneOn_mass htR (Ioc_subset_Icc_self hr) (min_le_left _ _)))
    positivity
  set c := G * a ^ (4 / 3 : ℝ) * (3 / (8 * π)) with hc
  have hmono : MonotoneOn (fun r => s.pressure r + c * s.mass r ^ (2 / 3 : ℝ)) (Icc 0 s.R) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (s.continuousOn_pressure.add (continuousOn_const.mul
        (s.continuousOn_mass.rpow_const fun _ _ => Or.inr (by norm_num))))
      (f' := fun r => -(G * s.mass r * s.density r / r ^ 2)
        + c * (4 * π * r ^ 2 * s.density r * (2 / 3) * s.mass r ^ (2 / 3 - 1 : ℝ)))
      (fun r hr => ?_) fun r hr => ?_
    · rw [interior_Icc] at hr ⊢
      exact ((h r hr).add (((s.hasDerivAt_mass hr).rpow_const (p := 2 / 3)
        (Or.inl (hm r (Ioo_subset_Ioc_self hr)).ne')).const_mul c)).hasDerivWithinAt
    rw [interior_Icc] at hr
    have hmr := hm r (Ioo_subset_Ioc_self hr)
    have hρr := s.density_nonneg r (Ioo_subset_Icc_self hr)
    have hr0 := hr.1
    set q := s.mass r ^ (1 / 3 : ℝ) with hq
    have hq0 : 0 < q := Real.rpow_pos_of_pos hmr _
    have hq3 : s.mass r = q ^ 3 := by
      rw [hq, ← Real.rpow_mul_natCast hmr.le]
      norm_num
    have hneg : s.mass r ^ (2 / 3 - 1 : ℝ) = q⁻¹ := by
      rw [hq, ← Real.rpow_neg hmr.le]
      norm_num
    -- `m^{4/3} ≤ a^{4/3} r⁴`
    have hkey : q ^ 4 ≤ a ^ (4 / 3 : ℝ) * r ^ 4 := by
      have h1 := Real.rpow_le_rpow hmr.le
        (s.mass_le_of_antitoneOn ha (Ioo_subset_Icc_self hr)) (show (0 : ℝ) ≤ 4 / 3 by norm_num)
      have h2 : (r ^ 3) ^ (4 / 3 : ℝ) = r ^ 4 := by
        rw [← Real.rpow_natCast_mul hr0.le, ← Real.rpow_natCast r 4]
        norm_num
      have h3 : s.mass r ^ (4 / 3 : ℝ) = q ^ 4 := by
        rw [hq, ← Real.rpow_mul_natCast hmr.le]
        norm_num
      rwa [← haa, Real.mul_rpow ha0.le (by positivity), h2, h3] at h1
    have heq : -(G * s.mass r * s.density r / r ^ 2)
          + c * (4 * π * r ^ 2 * s.density r * (2 / 3) * s.mass r ^ (2 / 3 - 1 : ℝ))
        = G * s.density r / (r ^ 2 * q) * (a ^ (4 / 3 : ℝ) * r ^ 4 - q ^ 4) := by
      rw [hneg, hq3, hc]
      have := Real.pi_pos.ne'
      field_simp
      ring
    rw [heq]
    exact mul_nonneg (div_nonneg (mul_nonneg hG hρr) (by positivity)) (sub_nonneg.2 hkey)
  have h' := hmono h00 (right_mem_Icc.2 s.R_pos.le) s.R_pos.le
  simp only [mass_zero, Real.zero_rpow (show (2 / 3 : ℝ) ≠ 0 by norm_num), mul_zero, add_zero,
    s.pressure_surface, zero_add] at h'
  refine h'.trans_eq ?_
  have key := rpow_bound_eq hρ0 s.totalMass
  rw [← haa] at key
  rw [hc, ← totalMass]
  linear_combination G * key

end Star

end PhysicsMath.Astrophysics.StellarStructure

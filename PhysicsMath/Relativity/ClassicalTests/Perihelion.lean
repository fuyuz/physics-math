module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.Mathematics.InverseSqrtExpansion
public import PhysicsMath.Relativity.ClassicalTests.BoundOrbit
public import PhysicsMath.Relativity.ClassicalTests.Arcseconds

/-!
# The advance of the perihelion

The radius of a bound orbit is a periodic function of the angle with the period
`Φ = 2 ∫₀^π dt/√(1 - r_s (3 m - d cos t))`, `m = (u₁ + u₂)/2`, `d = (u₂ - u₁)/2`: the orbit is
at its pericentre exactly at the angles `Φ/2 + n Φ`. Newton's ellipses have `Φ = 2π`. With
`1/u₁ = a (1 + e)`, `1/u₂ = a (1 - e)`, `m = 1/(a (1 - e²))`, and

`Φ - 2π ≥ 3 π r_s m = 6 π G M/(c² a (1 - e²))`

for every orbit, with a ratio that tends to `1` as `r_s → 0`.

## Physical assumptions
- Bodies move on timelike geodesics (`General/Postulates.lean`).

## Inputs
For Mercury: `r_s = 2953.25 m`, `a = 5.7909·10¹⁰ m`, `e = 0.20563`, the period `87.969` days.
No other planets: their perturbations are much larger than the effect and are not treated.

## Main results
- `IsBoundOrbit.exists_periodic`, `IsBoundOrbit.radius_eq_min_iff`
- `IsBoundOrbit.isClosedOrbit_iff`: the orbit closes exactly if `Φ/2π` is rational
- `three_pi_le_orbitPeriod_sub`, `orbitPeriod_sub_le`, `tendsto_advance_ratio`
- `tendsto_orbitPeriod_circle`, `tendsto_two_pi_div_sqrt_atTop`: orbits near a circle
- `mercury_advance`: between `42.9''` and `43.1''` per century

## References
- A. Einstein, *Die Grundlage der allgemeinen Relativitätstheorie*, Ann. Phys. 354, 769 (1916)
- G. M. Clemence, *The Relativity Effect in Planetary Motions*, Rev. Mod. Phys. 19, 361 (1947)
- C. M. Will, *The Confrontation between General Relativity and Experiment*, Living Rev.
  Relativ. 17, 4 (2014)
- A. Prša et al., *Nominal values for selected solar and planetary quantities: IAU 2015
  Resolution B3*, Astron. J. 152, 41 (2016): `G M` of the sun, which gives `r_s`
- E. M. Standish, J. G. Williams, *Keplerian elements for approximate positions of the major
  planets* (JPL): the orbit of Mercury
-/

@[expose] public section

open Real Set Filter intervalIntegral MeasureTheory PhysicsMath.Mathematics
open PhysicsMath.Relativity.General PhysicsMath.Relativity.BlackHoles
open scoped Topology

namespace PhysicsMath.Relativity.ClassicalTests

variable {rs u₁ u₂ t : ℝ} {hrs : 0 ≤ rs} {y x : ℝ → Fin 4 → ℝ} {τ : ℝ → ℝ} {s : Set ℝ}

/-- The **period in the angle** `Φ = 2 ∫₀^π dt/√(1 - r_s (3 m - d cos t))` of the radius. -/
noncomputable def orbitPeriod (rs u₁ u₂ : ℝ) : ℝ :=
  2 * ∫ a in (0 : ℝ)..π, boundWeight rs u₁ u₂ a

/-- Without the relativistic term the period is `2π`, as for the ellipses of Newton's theory. -/
theorem orbitPeriod_zero (u₁ u₂ : ℝ) : orbitPeriod 0 u₁ u₂ = 2 * π := by
  simp [orbitPeriod, boundWeight, boundLapse]

theorem boundWeight_neg (rs u₁ u₂ t : ℝ) : boundWeight rs u₁ u₂ (-t) = boundWeight rs u₁ u₂ t := by
  simp only [boundWeight, boundLapse, boundInverseRadius, cos_neg]

theorem boundAngle_neg (rs u₁ u₂ t : ℝ) : boundAngle rs u₁ u₂ (-t) = -boundAngle rs u₁ u₂ t := by
  have h := integral_comp_neg (a := (0 : ℝ)) (b := t) (boundWeight rs u₁ u₂)
  simp only [boundWeight_neg, neg_zero] at h
  rw [boundAngle, boundAngle, h, integral_symm]

namespace IsBoundData

variable (h : IsBoundData rs u₁ u₂)
include h

private theorem weight_integrable (a b : ℝ) :
    IntervalIntegrable (boundWeight rs u₁ u₂) volume a b :=
  h.continuous_boundWeight.intervalIntegrable a b

theorem integral_weight_two_pi :
    ∫ a in (0 : ℝ)..(2 * π), boundWeight rs u₁ u₂ a = orbitPeriod rs u₁ u₂ := by
  have h1 := Function.Periodic.intervalIntegral_add_eq (boundWeight_periodic rs u₁ u₂) 0 (-π)
  have e : -π + 2 * π = π := by ring
  rw [zero_add, e] at h1
  have h2 := integral_add_adjacent_intervals (h.weight_integrable (-π) 0)
    (h.weight_integrable 0 π)
  have h3 := integral_comp_neg (a := (0 : ℝ)) (b := π) (boundWeight rs u₁ u₂)
  simp only [boundWeight_neg, neg_zero] at h3
  rw [h1, ← h2, ← h3, orbitPeriod]
  ring

theorem boundAngle_add_two_pi (t : ℝ) :
    boundAngle rs u₁ u₂ (t + 2 * π) = boundAngle rs u₁ u₂ t + orbitPeriod rs u₁ u₂ := by
  have h1 := Function.Periodic.intervalIntegral_add_eq_add (boundWeight_periodic rs u₁ u₂) 0 t
    h.weight_integrable
  rw [zero_add] at h1
  rw [boundAngle, boundAngle, h1, h.integral_weight_two_pi]

theorem boundAngle_strictMono : StrictMono (boundAngle rs u₁ u₂) := by
  refine strictMono_of_deriv_pos fun t => ?_
  rw [show boundAngle rs u₁ u₂ = fun t => ∫ a in (0 : ℝ)..t, boundWeight rs u₁ u₂ a from rfl,
    h.continuous_boundWeight.deriv_integral]
  exact zero_lt_one.trans_le (h.one_le_boundWeight t)

theorem orbitPeriod_pos : 0 < orbitPeriod rs u₁ u₂ := by
  have h1 := h.boundAngle_add_two_pi 0
  have h2 := h.boundAngle_strictMono (show (0 : ℝ) < 0 + 2 * π by
    rw [zero_add]
    exact two_pi_pos)
  linarith

theorem surjective_boundAngle : Function.Surjective (boundAngle rs u₁ u₂) := by
  have hc : Continuous (boundAngle rs u₁ u₂) :=
    continuous_primitive h.weight_integrable 0
  have h0 : boundAngle rs u₁ u₂ 0 = 0 := integral_same
  have hstep : ∀ n : ℕ, boundAngle rs u₁ u₂ (n * (2 * π)) = n * orbitPeriod rs u₁ u₂ := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have e : ((n + 1 : ℕ) : ℝ) * (2 * π) = n * (2 * π) + 2 * π := by
        push_cast
        ring
      rw [e, h.boundAngle_add_two_pi, ih]
      push_cast
      ring
  intro p
  obtain ⟨n, hn⟩ := exists_nat_ge (|p| / orbitPeriod rs u₁ u₂)
  rw [div_le_iff₀ h.orbitPeriod_pos] at hn
  have hn0 : 0 ≤ (n : ℝ) * (2 * π) := mul_nonneg n.cast_nonneg two_pi_pos.le
  have h1 : boundAngle rs u₁ u₂ (-(n * (2 * π))) = -(n * orbitPeriod rs u₁ u₂) := by
    rw [boundAngle_neg, hstep]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (neg_le_self hn0) hc.continuousOn
    (show p ∈ Icc (boundAngle rs u₁ u₂ (-(n * (2 * π)))) (boundAngle rs u₁ u₂ (n * (2 * π))) by
      rw [h1, hstep]
      exact abs_le.1 hn)
  exact ⟨t, ht⟩

/-- The half period: `φ(π + 2πn) = Φ/2 + nΦ`. -/
theorem boundAngle_pi_add (n : ℤ) : boundAngle rs u₁ u₂ (π + n * (2 * π))
    = orbitPeriod rs u₁ u₂ / 2 + n * orbitPeriod rs u₁ u₂ := by
  have hper : Function.Periodic
      (fun t => boundAngle rs u₁ u₂ t - t / (2 * π) * orbitPeriod rs u₁ u₂) (2 * π) := fun t => by
    have := pi_ne_zero
    simp only [h.boundAngle_add_two_pi]
    field_simp
    ring
  have h1 := hper.int_mul n π
  have h2 : boundAngle rs u₁ u₂ π = orbitPeriod rs u₁ u₂ / 2 := by
    rw [orbitPeriod, boundAngle]
    ring
  simp only [h2] at h1
  have := pi_ne_zero
  have e : (π + n * (2 * π)) / (2 * π) * orbitPeriod rs u₁ u₂
      = π / (2 * π) * orbitPeriod rs u₁ u₂ + n * orbitPeriod rs u₁ u₂ := by
    field_simp
  have e2 : π / (2 * π) * orbitPeriod rs u₁ u₂ = orbitPeriod rs u₁ u₂ / 2 := by
    field_simp
  rw [e, e2] at h1
  linarith

/-- **The advance is at least `3 π r_s m`**, `m = (u₁ + u₂)/2`: that is,
`Φ - 2π ≥ 6 π G M/(c² a (1 - e²))`, for every bound orbit. -/
theorem three_pi_le_orbitPeriod_sub :
    3 * π * rs * ((u₁ + u₂) / 2) ≤ orbitPeriod rs u₁ u₂ - 2 * π := by
  set g : ℝ → ℝ := fun a => 1 + rs * (3 * ((u₁ + u₂) / 2) - (u₂ - u₁) / 2 * cos a) / 2 with hg
  have hle : ∀ a, g a ≤ boundWeight rs u₁ u₂ a := fun a => by
    have e : rs * (3 * ((u₁ + u₂) / 2) - (u₂ - u₁) / 2 * cos a) = 1 - boundLapse rs u₁ u₂ a := by
      unfold boundLapse boundInverseRadius
      ring
    have h0 : 0 ≤ 1 - boundLapse rs u₁ u₂ a := sub_nonneg.2 (h.boundLapse_le_one a)
    have h1 : 1 - boundLapse rs u₁ u₂ a < 1 := by linarith [h.boundLapse_pos a]
    have h2 := le_inv_sqrt_one_sub h0 h1
    rw [sub_sub_cancel] at h2
    simp only [hg, e, boundWeight]
    linarith [sq_nonneg (1 - boundLapse rs u₁ u₂ a)]
  have hgc : Continuous g := by
    rw [hg]
    fun_prop
  have h1 := integral_mono_on pi_pos.le (hgc.intervalIntegrable _ _)
    (h.weight_integrable 0 π) fun a _ => hle a
  have h2 : ∫ a in (0 : ℝ)..π, g a = π + 3 * π * rs * ((u₁ + u₂) / 2) / 2 := by
    have e : g = fun a => (1 + 3 * rs * ((u₁ + u₂) / 2) / 2)
        - rs * ((u₂ - u₁) / 2) / 2 * cos a := by
      funext a
      simp only [hg]
      ring
    rw [e, intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegrable_cos.const_mul _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_cos, sin_pi, sin_zero, smul_eq_mul]
    ring
  rw [h2] at h1
  unfold orbitPeriod
  linarith

/-- **An upper bound for the advance**: for `r_s m ≤ 1/8`,
`Φ - 2π ≤ 3 π r_s m + 19 π (r_s m)²`. -/
theorem orbitPeriod_sub_le (hsmall : rs * ((u₁ + u₂) / 2) ≤ 1 / 8) :
    orbitPeriod rs u₁ u₂ - 2 * π
      ≤ 3 * π * rs * ((u₁ + u₂) / 2) + 19 * π * (rs * ((u₁ + u₂) / 2)) ^ 2 := by
  set m := (u₁ + u₂) / 2 with hm
  set d := (u₂ - u₁) / 2 with hd
  have hd0 : 0 ≤ d := by
    have := h.lt
    rw [hd]
    linarith
  have hdm : d ≤ m := by
    have := h.pos
    rw [hd, hm]
    linarith
  set g : ℝ → ℝ := fun a => 1 + rs * (3 * m - d * cos a) / 2 + (rs * (3 * m - d * cos a)) ^ 2
    with hg
  have hle : ∀ a, boundWeight rs u₁ u₂ a ≤ g a := fun a => by
    have e : rs * (3 * m - d * cos a) = 1 - boundLapse rs u₁ u₂ a := by
      unfold boundLapse boundInverseRadius
      rw [hm, hd]
      ring
    have h0 : 0 ≤ 1 - boundLapse rs u₁ u₂ a := sub_nonneg.2 (h.boundLapse_le_one a)
    have h1 : 1 - boundLapse rs u₁ u₂ a ≤ 1 / 2 := by
      rw [← e]
      have h2 : d * (-cos a) ≤ d * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [neg_one_le_cos a]) hd0
      have h3 : rs * (3 * m - d * cos a) ≤ rs * (4 * m) :=
        mul_le_mul_of_nonneg_left (by linarith) h.rs_pos.le
      linarith
    have h2 := inv_sqrt_one_sub_le_sq h0 h1
    rw [sub_sub_cancel] at h2
    simp only [hg, e, boundWeight]
    exact h2
  have hgc : Continuous g := by
    rw [hg]
    fun_prop
  have h1 := integral_mono_on pi_pos.le (h.weight_integrable 0 π)
    (hgc.intervalIntegrable _ _) fun a _ => hle a
  have h2 : ∫ a in (0 : ℝ)..π, g a
      = π + 3 * π * rs * m / 2 + rs ^ 2 * (9 * m ^ 2 * π + d ^ 2 * π / 2) := by
    have e : g = fun a => (1 + 3 * rs * m / 2 + 9 * rs ^ 2 * m ^ 2)
        - (rs * d / 2 + 6 * rs ^ 2 * m * d) * cos a + rs ^ 2 * d ^ 2 * cos a ^ 2 := by
      funext a
      simp only [hg]
      ring
    have hi : IntervalIntegrable (fun a => rs ^ 2 * d ^ 2 * cos a ^ 2) volume 0 π :=
      (by fun_prop : Continuous fun a => rs ^ 2 * d ^ 2 * cos a ^ 2).intervalIntegrable _ _
    rw [e, intervalIntegral.integral_add (intervalIntegrable_const.sub
      (intervalIntegrable_cos.const_mul _)) hi,
      intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegrable_cos.const_mul _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos,
      integral_cos_sq, sin_pi, sin_zero, smul_eq_mul]
    ring
  rw [h2] at h1
  have h3 : d ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hd0 hdm 2
  have h4 : rs ^ 2 * (d ^ 2 * π) ≤ rs ^ 2 * (m ^ 2 * π) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 pi_pos.le) (sq_nonneg _)
  have h5 : 0 ≤ rs ^ 2 * (m ^ 2 * π) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) pi_pos.le)
  unfold orbitPeriod
  nlinarith

end IsBoundData

/-- **The advance to first order**: for fixed turning radii the ratio of `Φ - 2π` to
`3 π r_s m` tends to `1` as `r_s → 0`. -/
theorem tendsto_advance_ratio (h₁ : 0 < u₁) (h₁₂ : u₁ < u₂) :
    Tendsto (fun rs => (orbitPeriod rs u₁ u₂ - 2 * π) / (3 * π * rs * ((u₁ + u₂) / 2)))
      (𝓝[>] 0) (𝓝 1) := by
  set m := (u₁ + u₂) / 2 with hm
  have hm0 : 0 < m := by
    rw [hm]
    linarith
  have hsmall : ∀ᶠ rs : ℝ in 𝓝[>] 0, IsBoundData rs u₁ u₂ ∧ rs * m ≤ 1 / 8 := by
    have h1 : ∀ᶠ rs : ℝ in 𝓝 0, rs * (u₁ + 2 * u₂) < 1 := by
      have h : Continuous fun rs : ℝ => rs * (u₁ + 2 * u₂) := by fun_prop
      exact (h.tendsto 0).eventually_lt_const (by rw [zero_mul]; exact one_pos)
    have h2 : ∀ᶠ rs : ℝ in 𝓝 0, rs * m < 1 / 8 := by
      have h : Continuous fun rs : ℝ => rs * m := by fun_prop
      exact (h.tendsto 0).eventually_lt_const (by rw [zero_mul]; norm_num)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1,
      mem_nhdsWithin_of_mem_nhds h2] with rs h0 h1 h2
    exact ⟨⟨h0, h₁, h₁₂, h1⟩, h2.le⟩
  have hup : Tendsto (fun rs : ℝ => 1 + 19 / 3 * (rs * m)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun rs : ℝ => 1 + 19 / 3 * (rs * m) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hsmall] with rs h
    have h0 := h.1.rs_pos
    rw [le_div_iff₀ (mul_pos (mul_pos (mul_pos three_pos pi_pos) h0) hm0), one_mul]
    exact h.1.three_pi_le_orbitPeriod_sub
  · filter_upwards [hsmall] with rs h
    have h0 := h.1.rs_pos
    rw [div_le_iff₀ (mul_pos (mul_pos (mul_pos three_pos pi_pos) h0) hm0)]
    refine (h.1.orbitPeriod_sub_le h.2).trans_eq ?_
    rw [← hm]
    ring

/-! ### Orbits near a circle -/

/-- **Orbits near the circle of radius `R > 3 r_s`**: `Φ → 2π/√(1 - 3 r_s/R)`. -/
theorem tendsto_orbitPeriod_circle {R : ℝ} (hR : 0 < R) (hR3 : 3 * rs < R) :
    Tendsto (fun p : ℝ × ℝ => orbitPeriod rs p.1 p.2) (𝓝 (R⁻¹, R⁻¹))
      (𝓝 (2 * π / √(1 - 3 * rs / R))) := by
  have h3 : 3 * rs / R < 1 := (div_lt_one hR).2 hR3
  have h0 : 0 < 1 - 3 * rs / R := sub_pos.2 h3
  have hlap : ∀ a, boundLapse rs R⁻¹ R⁻¹ a = 1 - 3 * rs / R := fun a => by
    unfold boundLapse boundInverseRadius
    ring
  have hcont : Continuous fun z : (ℝ × ℝ) × ℝ => boundLapse rs z.1.1 z.1.2 z.2 := by
    unfold boundLapse boundInverseRadius
    fun_prop
  set c := (1 - 3 * rs / R) / 2 with hc
  have hc0 : 0 < c := half_pos h0
  have hnear : ∀ᶠ p in 𝓝 ((R⁻¹, R⁻¹) : ℝ × ℝ), ∀ a ∈ Icc (0 : ℝ) π,
      c < boundLapse rs p.1 p.2 a := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun a _ => ?_
    refine (hcont.tendsto _).eventually_const_lt ?_
    change c < boundLapse rs R⁻¹ R⁻¹ a
    rw [hlap, hc]
    linarith
  have h := continuousAt_of_dominated_interval (μ := volume) (a := 0) (b := π)
    (F := fun (p : ℝ × ℝ) a => boundWeight rs p.1 p.2 a) (x₀ := (R⁻¹, R⁻¹))
    (bound := fun _ => (√c)⁻¹)
    (by
      refine Eventually.of_forall fun p => ?_
      refine Measurable.aestronglyMeasurable ?_
      have : Continuous fun a => boundLapse rs p.1 p.2 a :=
        hcont.comp (continuous_const.prodMk continuous_id)
      exact this.sqrt.measurable.inv)
    (by
      filter_upwards [hnear] with p hp
      refine Eventually.of_forall fun a ha => ?_
      rw [uIoc_of_le pi_pos.le] at ha
      rw [norm_of_nonneg (show 0 ≤ boundWeight rs p.1 p.2 a from inv_nonneg.2 (sqrt_nonneg _))]
      exact inv_anti₀ (sqrt_pos.2 hc0) (sqrt_le_sqrt (hp a (Ioc_subset_Icc_self ha)).le))
    intervalIntegrable_const
    (by
      refine Eventually.of_forall fun a _ => ?_
      have : Continuous fun p : ℝ × ℝ => boundLapse rs p.1 p.2 a :=
        hcont.comp (continuous_id.prodMk continuous_const)
      refine this.sqrt.continuousAt.inv₀ (sqrt_pos.2 ?_).ne'
      rw [hlap]
      exact h0)
  have hval : 2 * π / √(1 - 3 * rs / R) = orbitPeriod rs R⁻¹ R⁻¹ := by
    have e : boundWeight rs R⁻¹ R⁻¹ = fun _ => (√(1 - 3 * rs / R))⁻¹ := by
      funext a
      rw [boundWeight, hlap]
    rw [orbitPeriod, e, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  rw [hval]
  exact h.tendsto.const_mul 2

/-- The limit diverges at the innermost stable orbit `R = 3 r_s`. -/
theorem tendsto_two_pi_div_sqrt_atTop (hrs : 0 < rs) :
    Tendsto (fun R => 2 * π / √(1 - 3 * rs / R)) (𝓝[>] (3 * rs)) atTop := by
  have h3 : 3 * rs ≠ 0 := by positivity
  have h : Tendsto (fun R => √(1 - 3 * rs / R)) (𝓝[>] (3 * rs)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun R => √(1 - 3 * rs / R)) (3 * rs) :=
        (continuousAt_const.sub (continuousAt_const.div continuousAt_id h3)).sqrt
      have e : √(1 - 3 * rs / (3 * rs)) = 0 := by rw [div_self h3, sub_self, sqrt_zero]
      exact e ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with R (hR : 3 * rs < R)
      have hR0 : 0 < R := lt_trans (by positivity) hR
      exact sqrt_pos.2 (sub_pos.2 ((div_lt_one hR0).2 hR))
  refine ((tendsto_inv_nhdsGT_zero.comp h).const_mul_atTop two_pi_pos).congr fun R => ?_
  rw [Function.comp_apply, ← div_eq_mul_inv]

/-! ### The orbit in the plane -/

namespace IsBoundOrbit

variable (hy : IsBoundOrbit rs hrs u₁ u₂ y τ) (h : IsBoundData rs u₁ u₂)
include hy h

/-- **The radius is a periodic function of the angle** with the period `Φ`. -/
theorem exists_periodic : ∃ ρ : ℝ → ℝ, Function.Periodic ρ (orbitPeriod rs u₁ u₂)
    ∧ ∀ l, y l 1 = ρ (y l 3) := by
  set A := boundAngle rs u₁ u₂ with hA
  set B := Function.invFun A with hB
  have hAB : ∀ p, A (B p) = p := Function.rightInverse_invFun h.surjective_boundAngle
  have hBA : ∀ t, B (A t) = t :=
    Function.leftInverse_invFun h.boundAngle_strictMono.injective
  refine ⟨fun p => (boundInverseRadius u₁ u₂ (B p))⁻¹, fun p => ?_, fun l => ?_⟩
  · have e : B (p + orbitPeriod rs u₁ u₂) = B p + 2 * π := by
      apply h.boundAngle_strictMono.injective
      rw [← hA, hAB, hA, h.boundAngle_add_two_pi, ← hA, hAB]
    simp only [e, boundInverseRadius_periodic u₁ u₂ (B p)]
  · change y l 1 = (boundInverseRadius u₁ u₂ (B (y l 3)))⁻¹
    rw [hy.angle, ← hA, hBA, hy.radius]

/-- **The pericentres** are exactly at the angles `Φ/2 + nΦ`: successive ones are separated by
`Φ`. -/
theorem radius_eq_min_iff (l : ℝ) : y l 1 = u₂⁻¹
    ↔ ∃ n : ℤ, y l 3 = orbitPeriod rs u₁ u₂ / 2 + n * orbitPeriod rs u₁ u₂ := by
  have hd : (u₂ - u₁) / 2 ≠ 0 := (div_pos (sub_pos.2 h.lt) two_pos).ne'
  have key : y l 1 = u₂⁻¹ ↔ cos (τ l) = -1 := by
    rw [hy.radius, inv_inj, boundInverseRadius]
    constructor
    · intro h1
      refine mul_left_cancel₀ hd ?_
      linear_combination -h1
    · intro h1
      rw [h1]
      ring
  rw [key, cos_eq_neg_one_iff]
  refine exists_congr fun n => ?_
  rw [hy.angle, ← h.boundAngle_pi_add, h.boundAngle_strictMono.injective.eq_iff, eq_comm]

/-- After a proper time `Λ` the body is at the same radius and the angle has advanced by `Φ`. -/
theorem exists_period : ∃ Λ > 0, ∀ l,
    y (l + Λ) 1 = y l 1 ∧ y (l + Λ) 3 = y l 3 + orbitPeriod rs u₁ u₂ := by
  obtain ⟨Λ, hΛ, hτ⟩ := hy.periodic
  refine ⟨Λ, hΛ, fun l => ⟨?_, ?_⟩⟩
  · rw [hy.radius, hy.radius, hτ, boundInverseRadius_periodic u₁ u₂ (τ l)]
  · rw [hy.angle, hy.angle, hτ, h.boundAngle_add_two_pi]

end IsBoundOrbit

/-- The orbit in the plane is **closed**: after some proper time `T > 0` the body is at the same
radius and the angle has advanced by a multiple of `2π`, at every starting point. -/
def IsClosedOrbit (x : ℝ → Fin 4 → ℝ) : Prop :=
  ∃ T > 0, ∃ n : ℤ, ∀ l, x (l + T) 1 = x l 1 ∧ x (l + T) 3 = x l 3 + n * (2 * π)

/-- **The orbit closes exactly if `Φ/2π` is rational.** -/
theorem IsBoundOrbit.isClosedOrbit_iff (hy : IsBoundOrbit rs hrs u₁ u₂ y τ)
    (h : IsBoundData rs u₁ u₂) :
    IsClosedOrbit y ↔ ∃ q : ℚ, orbitPeriod rs u₁ u₂ / (2 * π) = q := by
  set Φ := orbitPeriod rs u₁ u₂ with hΦ
  have hΦ0 : 0 < Φ := h.orbitPeriod_pos
  obtain ⟨Λ, hΛ, hper⟩ := hy.exists_period h
  constructor
  · rintro ⟨T, hT, n, hn⟩
    -- start at a pericentre
    obtain ⟨l, hl⟩ : ∃ l, y l 3 = Φ / 2 := by
      obtain ⟨l, hl⟩ := hy.surj π
      refine ⟨l, ?_⟩
      have h1 := h.boundAngle_pi_add 0
      rw [Int.cast_zero, zero_mul, add_zero, zero_mul, add_zero, ← hΦ] at h1
      rw [hy.angle, hl, h1]
    have hmin : y l 1 = u₂⁻¹ := (hy.radius_eq_min_iff h l).2 ⟨0, by
      rw [hl, ← hΦ, Int.cast_zero, zero_mul, add_zero]⟩
    obtain ⟨k, hk⟩ := (hy.radius_eq_min_iff h (l + T)).1 ((hn l).1.trans hmin)
    rw [(hn l).2, hl, ← hΦ] at hk
    have hk' : (n : ℝ) * (2 * π) = k * Φ := by linear_combination hk
    have hmono : y l 3 < y (l + T) 3 := by
      rw [hy.angle, hy.angle]
      exact h.boundAngle_strictMono (hy.strictMono (lt_add_of_pos_right l hT))
    have hk0 : (k : ℝ) ≠ 0 := by
      intro h0
      rw [(hn l).2, hk', h0, zero_mul, add_zero] at hmono
      exact lt_irrefl _ hmono
    refine ⟨n / k, ?_⟩
    push_cast
    rw [div_eq_div_iff two_pi_pos.ne' hk0]
    linear_combination -hk'
  · rintro ⟨q, hq⟩
    have hiter : ∀ (N : ℕ) l, y (l + N * Λ) 1 = y l 1 ∧ y (l + N * Λ) 3 = y l 3 + N * Φ := by
      intro N l
      induction N with
      | zero => simp
      | succ N ih =>
        have e : l + ((N + 1 : ℕ) : ℝ) * Λ = l + N * Λ + Λ := by
          push_cast
          ring
        rw [e, (hper _).1, (hper _).2, ih.1, ih.2]
        refine ⟨rfl, ?_⟩
        push_cast
        ring
    refine ⟨q.den * Λ, mul_pos (Nat.cast_pos.2 q.pos) hΛ, q.num, fun l => ?_⟩
    have h1 : (q.den : ℝ) * Φ = q.num * (2 * π) := by
      rw [Rat.cast_def, div_eq_div_iff two_pi_pos.ne' (Nat.cast_ne_zero.2 q.den_nz)] at hq
      linear_combination hq
    refine ⟨(hiter q.den l).1, ?_⟩
    rw [(hiter q.den l).2, h1]

/-! ### Mercury -/

/-- **The perihelion of Mercury advances by `43''` in a century**: with `r_s = 2953.25 m`,
`a = 5.7909·10¹⁰ m`, `e = 0.20563` and the period `87.969` days, the sum of the advances
`Φ - 2π` in `36525` days is between `42.9''` and `43.1''`. -/
theorem mercury_advance :
    let rs : ℝ := 2953.25
    let a : ℝ := 5.7909e10
    let e : ℝ := 0.20563
    let Φ := orbitPeriod rs (a * (1 + e))⁻¹ (a * (1 - e))⁻¹
    42.9 ≤ arcseconds ((Φ - 2 * π) * (36525 / 87.969))
      ∧ arcseconds ((Φ - 2 * π) * (36525 / 87.969)) ≤ 43.1 := by
  intro rs a e Φ
  set u₁ := (a * (1 + e))⁻¹ with hu1
  set u₂ := (a * (1 - e))⁻¹ with hu2
  have h : IsBoundData rs u₁ u₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hu1, hu2, rs, a, e] <;> norm_num
  have hm : rs * ((u₁ + u₂) / 2) ≤ 1 / 8 := by
    simp only [hu1, hu2, rs, a, e]
    norm_num
  have hlo := h.three_pi_le_orbitPeriod_sub
  have hhi := h.orbitPeriod_sub_le hm
  set K : ℝ := 36525 / 87.969 * 648000 with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    norm_num
  have harc : arcseconds ((Φ - 2 * π) * (36525 / 87.969)) = (Φ - 2 * π) * K / π := by
    rw [arcseconds, hK]
    ring
  have h1 : 42.9 ≤ 3 * (rs * ((u₁ + u₂) / 2)) * K := by
    simp only [hu1, hu2, rs, a, e, hK]
    norm_num
  have h2 : (3 * (rs * ((u₁ + u₂) / 2)) + 19 * (rs * ((u₁ + u₂) / 2)) ^ 2 * 4) * K ≤ 43.1 := by
    simp only [hu1, hu2, rs, a, e, hK]
    norm_num
  rw [harc, le_div_iff₀ pi_pos, div_le_iff₀ pi_pos]
  set q := rs * ((u₁ + u₂) / 2) with hq
  have hlo' : 3 * π * q ≤ Φ - 2 * π := by
    refine le_of_eq_of_le ?_ hlo
    rw [hq]
    ring
  have hhi' : Φ - 2 * π ≤ π * (3 * q + 19 * q ^ 2 * 4) := by
    refine hhi.trans ?_
    have h3 : 19 * π * q ^ 2 ≤ π * (19 * q ^ 2 * 4) := by
      have : 0 ≤ π * q ^ 2 := mul_nonneg pi_pos.le (sq_nonneg _)
      linarith
    have e2 : 3 * π * rs * ((u₁ + u₂) / 2) = π * (3 * q) := by
      rw [hq]
      ring
    linarith
  constructor
  · calc 42.9 * π ≤ 3 * q * K * π := mul_le_mul_of_nonneg_right h1 pi_pos.le
      _ = 3 * π * q * K := by ring
      _ ≤ (Φ - 2 * π) * K := mul_le_mul_of_nonneg_right hlo' hK0
  · calc (Φ - 2 * π) * K ≤ π * (3 * q + 19 * q ^ 2 * 4) * K :=
          mul_le_mul_of_nonneg_right hhi' hK0
      _ = (3 * q + 19 * q ^ 2 * 4) * K * π := by ring
      _ ≤ 43.1 * π := mul_le_mul_of_nonneg_right h2 pi_pos.le

end PhysicsMath.Relativity.ClassicalTests

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.WindowMean
public import PhysicsMath.ParticlePhysics.Axions.Cosmology

/-!
# The oscillating axion field dilutes like cold matter

For a homogeneous field with `φ̈ + 3 H φ̇ + m² φ = 0`, `H = p/t`, the combination `t^{3p} ρ`,
proportional to `a³ ρ`, with `ρ = (φ̇² + m² φ²)/2` tends to a positive constant for every solution
that is not zero: the oscillating field **dilutes like cold matter**, and its mean pressure is
small compared with `ρ`. This is why an axion field that starts away from its minimum can be the
dark matter (Preskill, Wise, Wilczek; Abbott, Sikivie; Dine, Fischler).

The axion is a **hypothetical** particle; none has been observed.

## Physical assumptions
Those of `Cosmology.lean`: a homogeneous field with a quadratic potential and a constant mass in a
universe with `a ∝ t^p`, without back-reaction (inputs).

## Main results
- `tendsto_cube_mul_fieldEnergy`: `t^{3p} ρ` tends to a positive constant
- `tendsto_mean_pressure_div_energy`

## Not covered
The dependence of the axion mass on the temperature; the abundance; inhomogeneities.

## References
- J. Preskill, M. B. Wise, F. Wilczek, *Cosmology of the invisible axion*, Phys. Lett. B **120**,
  127 (1983), doi 10.1016/0370-2693(83)90637-8
- L. F. Abbott, P. Sikivie, *A cosmological bound on the invisible axion*, Phys. Lett. B **120**,
  133 (1983), doi 10.1016/0370-2693(83)90638-X
- M. Dine, W. Fischler, *The not-so-harmless axion*, Phys. Lett. B **120**, 137 (1983),
  doi 10.1016/0370-2693(83)90639-1
-/

@[expose] public section

open Real Set Filter MeasureTheory PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.ParticlePhysics.Axions

variable {p m t : ℝ} {φ φ' : ℝ → ℝ}

/-! ### The oscillating field -/

/-- `N = u² + (u̇/m)²`. -/
private noncomputable def modulusSq (p m : ℝ) (φ φ' : ℝ → ℝ) (t : ℝ) : ℝ :=
  rescaledField p φ t ^ 2 + (rescaledVelocity p φ φ' t / m) ^ 2

/-- `N` changes by factors that are bounded: `|N'| ≤ K N/t²` with `K = |ν(ν - 1)|/m`. -/
private theorem modulusSq_bounds (h : IsHomogeneousField p m φ φ') (hm : 0 < m) {s : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    modulusSq p m φ φ' s * exp (-(|3 * p / 2 * (3 * p / 2 - 1)| / m / s))
        ≤ modulusSq p m φ φ' t
      ∧ modulusSq p m φ φ' t
        ≤ modulusSq p m φ φ' s * exp (|3 * p / 2 * (3 * p / 2 - 1)| / m / s) := by
  have ht : 0 < t := hs.trans_le hst
  set c := 3 * p / 2 * (3 * p / 2 - 1) with hc
  set K := |c| / m with hK
  have hK0 : 0 ≤ K := div_nonneg (abs_nonneg _) hm.le
  have hN : ∀ x, 0 < x → HasDerivAt (modulusSq p m φ φ')
      (2 * (c / m / x ^ 2) * (rescaledField p φ x * (rescaledVelocity p φ φ' x / m))) x :=
    fun x hx => by
      obtain ⟨hu, hw⟩ := h.rescaled hx
      refine ((hu.fun_pow 2).add ((hw.div_const m).fun_pow 2)).congr_deriv ?_
      have := hm.ne'
      have := hx.ne'
      simp only [hc]
      push_cast
      field_simp
      ring
  have hbound : ∀ x, 0 < x → |2 * (c / m / x ^ 2)
      * (rescaledField p φ x * (rescaledVelocity p φ φ' x / m))|
        ≤ K / x ^ 2 * modulusSq p m φ φ' x := fun x hx => by
    set a := rescaledField p φ x
    set b := rescaledVelocity p φ φ' x / m
    have hab : |2 * (a * b)| ≤ a ^ 2 + b ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]
    have h1 : 2 * (c / m / x ^ 2) * (a * b) = c / m / x ^ 2 * (2 * (a * b)) := by ring
    rw [h1, abs_mul, abs_div, abs_div, abs_of_pos hm, abs_of_pos (pow_pos hx 2), ← hK]
    exact mul_le_mul_of_nonneg_left hab (div_nonneg hK0 (sq_nonneg x))
  have hexp : ∀ (κ : ℝ) x, 0 < x → HasDerivAt (fun x => modulusSq p m φ φ' x * exp (κ / x))
      (exp (κ / x) * (2 * (c / m / x ^ 2)
        * (rescaledField p φ x * (rescaledVelocity p φ φ' x / m))
          - κ / x ^ 2 * modulusSq p m φ φ' x)) x := fun κ x hx => by
    refine ((hN x hx).mul
      ((hasDerivAt_const x κ).fun_div (hasDerivAt_id' x) hx.ne').exp).congr_deriv ?_
    ring
  have hnn : ∀ x, 0 ≤ modulusSq p m φ φ' x := fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)
  constructor
  · -- `N e^{-K/x}` grows
    have hmono : MonotoneOn (fun x => modulusSq p m φ φ' x * exp (-K / x)) (Ioi 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
        (fun x hx => (hexp (-K) x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hexp (-K) x (by rwa [interior_Ioi] at hx)).hasDerivWithinAt)
        fun x hx => mul_nonneg (exp_pos _).le ?_
      rw [interior_Ioi] at hx
      have h1 := (abs_le.1 (hbound x hx)).1
      rw [neg_div]
      linarith
    have h1 := hmono hs ht hst
    rw [← neg_div]
    exact h1.trans (mul_le_of_le_one_right (hnn t)
      (exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hK0) ht.le)))
  · -- `N e^{K/x}` falls
    have hanti : AntitoneOn (fun x => modulusSq p m φ φ' x * exp (K / x)) (Ioi 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
        (fun x hx => (hexp K x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hexp K x (by rwa [interior_Ioi] at hx)).hasDerivWithinAt)
        fun x hx => mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_
      rw [interior_Ioi] at hx
      have h1 := (abs_le.1 (hbound x hx)).2
      linarith
    have h1 : modulusSq p m φ φ' t * exp (K / t) ≤ modulusSq p m φ φ' s * exp (K / s) :=
      hanti hs ht hst
    exact (le_mul_of_one_le_right (hnn t) (one_le_exp (div_nonneg hK0 ht.le))).trans h1

/-- The amplitudes of `cos (m t)` and `sin (m t)` tend to limits, not both zero unless the field
vanishes. -/
private theorem exists_tendsto_amps (h : IsHomogeneousField p m φ φ') (hm : 0 < m)
    (hne : ∃ t₀, 0 < t₀ ∧ (φ t₀ ≠ 0 ∨ φ' t₀ ≠ 0)) :
    ∃ C S, 0 < C ^ 2 + S ^ 2 ∧ Tendsto (cosAmp p m φ φ') atTop (𝓝 C)
      ∧ Tendsto (sinAmp p m φ φ') atTop (𝓝 S) := by
  set c := 3 * p / 2 * (3 * p / 2 - 1) with hc
  set K := |c| / m with hK
  have hK0 : 0 ≤ K := div_nonneg (abs_nonneg _) hm.le
  have hsum : ∀ t, cosAmp p m φ φ' t ^ 2 + sinAmp p m φ φ' t ^ 2 = modulusSq p m φ φ' t := by
    intro t
    rw [modulusSq, rescaledField_eq (m := m) (φ' := φ') t, rescaledVelocity_eq (m := m) t]
    linear_combination (-(cosAmp p m φ φ' t ^ 2 + sinAmp p m φ φ' t ^ 2))
      * sin_sq_add_cos_sq (m * t)
  set B := modulusSq p m φ φ' 1 * exp K with hB
  have hupper : ∀ t, 1 ≤ t → modulusSq p m φ φ' t ≤ B := fun t ht => by
    have h1 := (modulusSq_bounds h hm (s := 1) (t := t) one_pos ht).2
    rwa [← hc, ← hK, div_one] at h1
  have hlim : ∀ (F g : ℝ → ℝ), (∀ t, 0 < t → HasDerivAt F (g t) t)
      → (∀ t, 1 < t → |g t| ≤ |c| / m * (√B + 1) * t ^ (-2 : ℝ))
      → ∃ L, Tendsto F atTop (𝓝 L) := by
    intro F g hF hg
    have hFm : AEStronglyMeasurable g (volume.restrict (Ioi 1)) := by
      refine (measurable_deriv F).aestronglyMeasurable.congr ?_
      exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        (hF t (lt_trans one_pos ht)).deriv
    have hi : IntegrableOn g (Ioi 1) :=
      Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
        one_pos).const_mul (|c| / m * (√B + 1))) hFm
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => hg t ht)
    exact ⟨_, tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
      (fun t ht => hF t (lt_trans one_pos ht)) hi⟩
  have hg : ∀ (w : ℝ → ℝ), (∀ t, |w t| ≤ 1) → ∀ t, 1 < t →
      |w t / m * (c / t ^ 2 * rescaledField p φ t)| ≤ |c| / m * (√B + 1) * t ^ (-2 : ℝ) := by
    intro w hw t ht
    have ht0 : 0 < t := lt_trans one_pos ht
    have hu : |rescaledField p φ t| ≤ √B + 1 := by
      refine le_trans (abs_le_sqrt ?_) (le_add_of_nonneg_right zero_le_one)
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans (hupper t ht.le)
    have h2 : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
      rw [rpow_neg ht0.le, rpow_two]
    rw [h2, abs_mul, abs_mul, abs_div, abs_div, abs_of_pos hm, abs_of_pos (pow_pos ht0 2)]
    have h3 : |w t| / m * (|c| / t ^ 2 * |rescaledField p φ t|)
        ≤ 1 / m * (|c| / t ^ 2 * (√B + 1)) :=
      mul_le_mul (div_le_div_of_nonneg_right (hw t) hm.le)
        (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity) (by positivity)
    refine h3.trans_eq ?_
    ring
  obtain ⟨C, hC⟩ := hlim _ _ (fun t ht => (hasDerivAt_amps h hm.ne' ht).1) fun t ht => by
    rw [abs_neg]
    exact hg (fun t => sin (m * t)) (fun t => abs_sin_le_one _) t ht
  obtain ⟨S, hS⟩ := hlim _ _ (fun t ht => (hasDerivAt_amps h hm.ne' ht).2)
    (hg (fun t => cos (m * t)) fun t => abs_cos_le_one _)
  refine ⟨C, S, ?_, hC, hS⟩
  obtain ⟨t₀, ht₀, h0⟩ := hne
  have hN0 : 0 < modulusSq p m φ φ' t₀ := by
    have hr := rpow_pos_of_pos ht₀ (3 * p / 2)
    rcases eq_or_ne (φ t₀) 0 with h1 | h1
    · have h2 : φ' t₀ ≠ 0 := h0.resolve_left (not_not_intro h1)
      refine add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero
        (div_ne_zero ?_ hm.ne'))
      rw [rescaledVelocity, h1, mul_zero, add_zero]
      exact mul_ne_zero hr.ne' h2
    · exact add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero (mul_ne_zero hr.ne' h1))
        (sq_nonneg _)
  have hlow : ∀ᶠ t in atTop, modulusSq p m φ φ' t₀ * exp (-(K / t₀))
      ≤ cosAmp p m φ φ' t ^ 2 + sinAmp p m φ φ' t ^ 2 := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [hsum]
    exact (modulusSq_bounds h hm ht₀ ht).1
  exact lt_of_lt_of_le (mul_pos hN0 (exp_pos _))
    (ge_of_tendsto ((hC.pow 2).add (hS.pow 2)) hlow)

/-- The limits of `t^{3p/2} φ̇` and of `u = t^{3p/2} φ`. -/
private theorem exists_asymptotics (h : IsHomogeneousField p m φ φ') (hm : 0 < m)
    (hne : ∃ t₀, 0 < t₀ ∧ (φ t₀ ≠ 0 ∨ φ' t₀ ≠ 0)) :
    ∃ C S, 0 < C ^ 2 + S ^ 2
      ∧ Tendsto (fun t => rescaledField p φ t - (C * cos (m * t) + S * sin (m * t))) atTop (𝓝 0)
      ∧ Tendsto (fun t => t ^ (3 * p / 2) * φ' t
          - m * (-(C * sin (m * t)) + S * cos (m * t))) atTop (𝓝 0) := by
  obtain ⟨C, S, hpos, hC, hS⟩ := exists_tendsto_amps h hm hne
  have hC0 := tendsto_sub_nhds_zero_iff.2 hC
  have hS0 := tendsto_sub_nhds_zero_iff.2 hS
  have small : ∀ (F G w z : ℝ → ℝ), Tendsto F atTop (𝓝 0) → Tendsto G atTop (𝓝 0)
      → (∀ t, |w t| ≤ 1) → (∀ t, |z t| ≤ 1)
      → Tendsto (fun t => F t * w t + G t * z t) atTop (𝓝 0) := by
    intro F G w z hF hG hw hz
    have key : ∀ (F w : ℝ → ℝ), Tendsto F atTop (𝓝 0) → (∀ t, |w t| ≤ 1)
        → Tendsto (fun t => F t * w t) atTop (𝓝 0) := fun F w hF hw =>
      hF.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨1, fun t => hw t⟩)
    simpa using (key F w hF hw).add (key G z hG hz)
  have hu : Tendsto (fun t => rescaledField p φ t - (C * cos (m * t) + S * sin (m * t)))
      atTop (𝓝 0) := by
    refine (small _ _ _ _ hC0 hS0 (fun t => abs_cos_le_one (m * t))
      fun t => abs_sin_le_one (m * t)).congr fun t => ?_
    rw [rescaledField_eq (m := m) (φ' := φ') t]
    ring
  refine ⟨C, S, hpos, hu, ?_⟩
  have hw : Tendsto (fun t => rescaledVelocity p φ φ' t
      - m * (-(C * sin (m * t)) + S * cos (m * t))) atTop (𝓝 0) := by
    have h1 := (small _ _ (fun t => -sin (m * t)) _ hC0 hS0
      (fun t => (abs_neg _).trans_le (abs_sin_le_one _))
      fun t => abs_cos_le_one (m * t)).const_mul m
    rw [mul_zero] at h1
    refine h1.congr fun t => ?_
    have h2 := rescaledVelocity_eq (p := p) (m := m) (φ := φ) (φ' := φ') t
    rw [div_eq_iff hm.ne'] at h2
    rw [h2]
    ring
  have hbdd : IsBoundedUnder (· ≤ ·) atTop fun t => ‖rescaledField p φ t‖ := by
    refine isBoundedUnder_of_eventually_le (a := |C| + |S| + 1) ?_
    filter_upwards [hu.abs.eventually_le_const (u := 1) (by simp)] with t ht
    have h1 : |C * cos (m * t) + S * sin (m * t)| ≤ |C| + |S| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
      · exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
      · exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
    have h2 := abs_sub_abs_le_abs_sub (rescaledField p φ t)
      (C * cos (m * t) + S * sin (m * t))
    rw [Real.norm_eq_abs]
    linarith
  have hfr : Tendsto (fun t => 3 * p / 2 / t * rescaledField p φ t) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_id).zero_mul_isBoundedUnder_le hbdd
  have h3 := hw.sub hfr
  rw [sub_zero] at h3
  refine h3.congr fun t => ?_
  rw [rescaledVelocity, rescaledField]
  ring

private theorem rpow_cube (ht : 0 < t) : t ^ (3 * p) = (t ^ (3 * p / 2)) ^ 2 := by
  rw [sq, ← rpow_add ht]
  ring_nf

/-- **The oscillating field dilutes like cold matter**: `t^{3p} ρ`, proportional to `a³ ρ`, tends
to a positive constant for every solution that is not zero. -/
theorem tendsto_cube_mul_fieldEnergy (h : IsHomogeneousField p m φ φ') (hm : 0 < m)
    (hne : ∃ t₀, 0 < t₀ ∧ (φ t₀ ≠ 0 ∨ φ' t₀ ≠ 0)) :
    ∃ L, 0 < L ∧ Tendsto (fun t => t ^ (3 * p) * fieldEnergy m φ φ' t) atTop (𝓝 L) := by
  obtain ⟨C, S, hpos, hu, hw⟩ := exists_asymptotics h hm hne
  refine ⟨m ^ 2 * (C ^ 2 + S ^ 2) / 2, by positivity, ?_⟩
  set A : ℝ → ℝ := fun t => C * cos (m * t) + S * sin (m * t) with hA
  set B : ℝ → ℝ := fun t => -(C * sin (m * t)) + S * cos (m * t) with hB
  have hbdd : ∀ F : ℝ → ℝ, (∀ t, ‖F t‖ ≤ |C| + |S|)
      → IsBoundedUnder (· ≤ ·) atTop fun t => ‖F t‖ := fun F hF => isBoundedUnder_of ⟨_, hF⟩
  have htri : ∀ a b x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → ‖a * x + b * y‖ ≤ |a| + |b| :=
    fun a b x y hx hy => by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
      · exact mul_le_of_le_one_right (abs_nonneg _) hx
      · exact mul_le_of_le_one_right (abs_nonneg _) hy
  have hAb := hbdd A fun t => htri _ _ _ _ (abs_cos_le_one _) (abs_sin_le_one _)
  have hBb := hbdd B fun t => by
    have h1 := htri (-C) S (sin (m * t)) (cos (m * t)) (abs_sin_le_one _) (abs_cos_le_one _)
    rwa [abs_neg, neg_mul] at h1
  -- `x² - y² → 0` for `x - y → 0` with a bounded `y`
  have sq_close : ∀ x y : ℝ → ℝ, Tendsto (fun t => x t - y t) atTop (𝓝 0)
      → IsBoundedUnder (· ≤ ·) atTop (fun t => ‖y t‖)
      → Tendsto (fun t => x t ^ 2 - y t ^ 2) atTop (𝓝 0) := fun x y hxy hy => by
    have h1 := (hxy.pow 2).add ((hxy.zero_mul_isBoundedUnder_le hy).const_mul 2)
    rw [zero_pow two_ne_zero, mul_zero, add_zero] at h1
    exact h1.congr fun t => by ring
  have h1 := sq_close _ _ hu hAb
  have h2 := sq_close (fun t => t ^ (3 * p / 2) * φ' t) (fun t => m * B t) hw (by
    obtain ⟨b, hb⟩ := hBb
    refine isBoundedUnder_of_eventually_le (a := |m| * b) ?_
    filter_upwards [eventually_map.1 hb] with t ht
    rw [norm_mul, Real.norm_eq_abs m]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _))
  have h3 := ((h2.add (h1.const_mul (m ^ 2))).div_const 2).add_const
    (m ^ 2 * (C ^ 2 + S ^ 2) / 2)
  rw [mul_zero, add_zero, zero_div, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [fieldEnergy, rpow_cube ht, rescaledField]
  simp only [hB]
  linear_combination (-(m ^ 2 * (C ^ 2 + S ^ 2)) / 2) * sin_sq_add_cos_sq (m * t)

/-- **The mean pressure is small**: the mean of `p` over half a period `π/m` of the oscillation of
the field, divided by `ρ`, tends to zero. -/
theorem tendsto_mean_pressure_div_energy (h : IsHomogeneousField p m φ φ') (hp : 0 ≤ p)
    (hm : 0 < m) (hne : ∃ t₀, 0 < t₀ ∧ (φ t₀ ≠ 0 ∨ φ' t₀ ≠ 0)) :
    Tendsto (fun t => (m / π * ∫ s in t..t + π / m, fieldPressure m φ φ' s)
      / fieldEnergy m φ φ' t) atTop (𝓝 0) := by
  obtain ⟨L, hL, hE⟩ := tendsto_cube_mul_fieldEnergy h hm hne
  obtain ⟨C, S, -, hu, hw⟩ := exists_asymptotics h hm hne
  set g : ℝ → ℝ := fun s => m ^ 2 / 2 * ((S ^ 2 - C ^ 2) * cos (2 * m * s)
    - 2 * C * S * sin (2 * m * s)) with hg
  have hgc : Continuous g := by
    simp only [hg]
    fun_prop
  have hPc : ContinuousOn (fieldPressure m φ φ') (Ioi 0) := fun s hs =>
    ((((h.equation s hs).continuousAt.pow 2).sub
      (((h.velocity s hs).continuousAt.pow 2).const_mul _)).div_const _).continuousWithinAt
  have herr : Tendsto (fun s => s ^ (3 * p) * fieldPressure m φ φ' s - g s) atTop (𝓝 0) := by
    set A : ℝ → ℝ := fun t => C * cos (m * t) + S * sin (m * t) with hA
    set B : ℝ → ℝ := fun t => m * (-(C * sin (m * t)) + S * cos (m * t)) with hB
    have sq_close : ∀ (x y : ℝ → ℝ) (b : ℝ), Tendsto (fun t => x t - y t) atTop (𝓝 0)
        → (∀ t, |y t| ≤ b) → Tendsto (fun t => x t ^ 2 - y t ^ 2) atTop (𝓝 0) :=
      fun x y b hxy hy => by
        have h1 := (hxy.pow 2).add ((hxy.zero_mul_isBoundedUnder_le
          (isBoundedUnder_of ⟨b, fun t => hy t⟩)).const_mul 2)
        rw [zero_pow two_ne_zero, mul_zero, add_zero] at h1
        exact h1.congr fun t => by ring
    have htri : ∀ a b x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |a * x + b * y| ≤ |a| + |b| :=
      fun a b x y hx hy => by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
        · exact mul_le_of_le_one_right (abs_nonneg _) hx
        · exact mul_le_of_le_one_right (abs_nonneg _) hy
    have h1 := sq_close _ A _ hu fun t => htri _ _ _ _ (abs_cos_le_one _) (abs_sin_le_one _)
    have h2 := sq_close _ B (|m| * (|C| + |S|)) hw fun t => by
      rw [hB, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h3 := htri (-C) S (sin (m * t)) (cos (m * t)) (abs_sin_le_one _) (abs_cos_le_one _)
      rwa [abs_neg, neg_mul] at h3
    have h3 := (h2.sub (h1.const_mul (m ^ 2))).div_const 2
    rw [mul_zero, sub_zero, zero_div] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h4 : g t = (B t ^ 2 - m ^ 2 * A t ^ 2) / 2 := by
      simp only [hg, hA, hB, mul_assoc 2 m t, cos_two_mul', sin_two_mul]
      ring
    rw [h4, fieldPressure, rpow_cube ht, rescaledField]
    ring
  have hT : 0 < π / m := div_pos pi_pos hm
  have hg0 : ∀ t, ∫ s in t..t + π / m, g s = 0 := fun t => by
    have hd : ∀ s, HasDerivAt (fun s => m / 4 * ((S ^ 2 - C ^ 2) * sin (2 * m * s)
        + 2 * C * S * cos (2 * m * s))) (g s) s := fun s => by
      have h2 : HasDerivAt (fun s => 2 * m * s) (2 * m) s := by
        simpa using (hasDerivAt_id' s).const_mul (2 * m)
      refine (((h2.sin.const_mul (S ^ 2 - C ^ 2)).add
        (h2.cos.const_mul (2 * C * S))).const_mul (m / 4)).congr_deriv ?_
      simp only [hg]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (hgc.intervalIntegrable _ _)]
    have h3 : 2 * m * (t + π / m) = 2 * m * t + 2 * π := by
      field_simp
    rw [h3, sin_add_two_pi, cos_add_two_pi, sub_self]
  set G := m ^ 2 / 2 * (|S ^ 2 - C ^ 2| + |2 * C * S|) with hG
  have hgb : ∀ s, |g s| ≤ G := fun s => by
    rw [hg, hG, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m ^ 2 / 2)]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) (by positivity)
      <;> rw [abs_mul]
    · exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    · exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  have hmain : Tendsto (fun t => t ^ (3 * p) * ∫ s in t..t + π / m, fieldPressure m φ φ' s)
      atTop (𝓝 0) :=
    tendsto_rpow_mul_integral_window (by linarith) hT hPc hgc hg0 hgb herr
  have h1 := (hmain.const_mul (m / π)).div hE hL.ne'
  rw [mul_zero, zero_div] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have := (rpow_pos_of_pos ht (3 * p)).ne'
  rw [Pi.div_apply]
  field_simp

end PhysicsMath.ParticlePhysics.Axions

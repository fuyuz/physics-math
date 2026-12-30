module

public import PhysicsMath.QuantumMechanics.PotentialScattering.EffectiveRange

/-!
# Repulsive potentials and the variational principle

For `U ≥ 0` the scattering length satisfies `0 ≤ a_s < a`, grows with the potential and is at
most `∫₀^a U r² dr`, the value of Born's approximation. It is the minimum of an energy: for
`R ≥ a` and all `φ` with `φ(R) = 1`,

`∫₀^R r² (φ'² + U φ²) dr ≥ a_s / (1 - a_s/R)`,

with equality for the normalized solution of zero energy. This is the energy of two particles in
a large ball and the starting point of the theory of dilute gases.

## Physical assumptions
Those of `RegularSolution.lean`.

## Main results
- `repulsive_bounds`: `u ≥ r`, `u' ≥ 1` and `u ≤ r u'`
- `exists_isScatteringLength_of_nonneg`, `scatteringLength_mono`,
  `scatteringLength_le_born`
- `variational_principle`, `variational_principle_eq`, `variational_principle_radial`

## Not covered
Potentials with a hard core.

## References
- E. H. Lieb, J. Yngvason, *Ground State Energy of the Low Density Bose Gas*, Phys. Rev. Lett.
  **80**, 2504 (1998)
- L. Spruch, L. Rosenberg, *Upper Bounds on Scattering Lengths for Static Potentials*,
  Phys. Rev. **116**, 1034 (1959)
-/

@[expose] public section

open Set Real MeasureTheory Filter
open scoped Topology

namespace PhysicsMath.QuantumMechanics.PotentialScattering

open Mathematics

namespace ShortRangePotential

variable {P Q : ShortRangePotential}

private theorem inside_bounds (hU : ∀ r ∈ Icc 0 P.range, 0 ≤ P.U r) :
    ∀ r ∈ Icc 0 P.range, r ≤ P.inside 0 r ∧ 1 ≤ P.dinside 0 r
      ∧ P.inside 0 r ≤ r * P.dinside 0 r := by
  obtain ⟨hs, h0, h1⟩ := P.inside_spec 0
  set v := P.inside 0
  set w := P.dinside 0
  have hW : ∀ r ∈ Icc 0 P.range, 0 ≤ P.extension r := fun r hr => by
    rw [P.extension_of_le hr.2]
    exact hU r hr
  have hw : ∀ r, HasDerivAt w (P.extension r * v r) r := fun r => by
    have := hs.hasDerivAt_deriv (P.continuous_extension.sub continuous_const) r
    rwa [sub_zero] at this
  have mono : ∀ (f f' : ℝ → ℝ), (∀ r, HasDerivAt f (f' r) r) →
      (∀ r ∈ Icc 0 P.range, 0 ≤ f' r) → MonotoneOn f (Icc 0 P.range) := fun f f' hf hf' =>
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun r _ => (hf r).continuousAt.continuousWithinAt) (fun r _ => (hf r).hasDerivWithinAt)
      fun r hr => hf' r (interior_subset hr)
  have zero_mem : (0 : ℝ) ∈ Icc 0 P.range := ⟨le_rfl, P.range_pos.le⟩
  have hprod : ∀ r ∈ Icc 0 P.range, 0 ≤ v r * w r := by
    intro r hr
    have m := mono (fun r => v r * w r) (fun r => w r * w r + v r * (P.extension r * v r))
      (fun r => (hs.hasDerivAt r).mul (hw r)) fun x hx => by
        have : v x * (P.extension x * v x) = P.extension x * v x ^ 2 := by ring
        rw [this]
        exact add_nonneg (mul_self_nonneg _) (mul_nonneg (hW x hx) (sq_nonneg _))
    have := m zero_mem hr hr.1
    simpa [h0] using this
  have hsq : MonotoneOn (fun r => v r ^ 2) (Icc 0 P.range) :=
    mono _ (fun r => 2 * (v r * w r)) (fun r => by
      refine ((hs.hasDerivAt r).fun_pow 2).congr_deriv ?_
      simp [mul_assoc]) fun r hr => mul_nonneg zero_le_two (hprod r hr)
  have hvpos : ∀ r ∈ Ioc 0 P.range, 0 < v r := by
    intro r hr
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < v t := by
      have h3 := (hasDerivAt_iff_tendsto_slope.1 (hs.hasDerivAt 0)).mono_left
        (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht => ne_of_gt ht))
      rw [h1] at h3
      filter_upwards [h3.eventually_const_lt one_pos, self_mem_nhdsWithin] with t ht (t0 : 0 < t)
      rw [slope_def_field, h0, sub_zero, sub_zero] at ht
      exact (div_pos_iff_of_pos_right t0).1 ht
    obtain ⟨p, hvp, hp⟩ := (h2.and (Ioo_mem_nhdsGT hr.1)).exists
    have hne : ∀ t ∈ Icc p r, v t ≠ 0 := fun t ht h => by
      have := hsq ⟨hp.1.le, hp.2.le.trans hr.2⟩ ⟨hp.1.le.trans ht.1, ht.2.trans hr.2⟩ ht.1
      simp only [h, zero_pow two_ne_zero] at this
      exact (pow_pos hvp 2).not_ge this
    by_contra hneg
    obtain ⟨t, ht, hvt⟩ := intermediate_value_Icc' hp.2.le hs.continuous.continuousOn
      ⟨not_lt.1 hneg, hvp.le⟩
    exact hne t ht hvt
  have hv0 : ∀ r ∈ Icc 0 P.range, 0 ≤ v r := fun r hr => by
    rcases hr.1.eq_or_lt with h | h
    · rw [← h, h0]
    · exact (hvpos r ⟨h, hr.2⟩).le
  have hwm : MonotoneOn w (Icc 0 P.range) :=
    mono w _ hw fun r hr => mul_nonneg (hW r hr) (hv0 r hr)
  have hw1 : ∀ r ∈ Icc 0 P.range, 1 ≤ w r := fun r hr => by
    have := hwm zero_mem hr hr.1
    rwa [h1] at this
  intro r hr
  refine ⟨?_, hw1 r hr, ?_⟩
  · have m := mono (fun r => v r - r) (fun r => w r - 1)
      (fun r => (hs.hasDerivAt r).sub (hasDerivAt_id' r))
      (fun x hx => sub_nonneg.2 (hw1 x hx)) zero_mem hr hr.1
    simp only [h0, sub_zero] at m
    linarith
  · have m := mono (fun r => r * w r - v r) (fun r => r * (P.extension r * v r))
      (fun r => by
        refine (((hasDerivAt_id' r).mul (hw r)).sub (hs.hasDerivAt r)).congr_deriv ?_
        ring)
      (fun x hx => mul_nonneg hx.1 (mul_nonneg (hW x hx) (hv0 x hx))) zero_mem hr hr.1
    simp only [zero_mul, h0, sub_zero] at m
    linarith

/-- **For a repulsive potential** the zero-energy solution is convex: `u ≥ r`, `u' ≥ 1` and
`u ≤ r u'` inside the range. -/
theorem repulsive_bounds (hU : ∀ r ∈ Icc 0 P.range, 0 ≤ P.U r) :
    ∀ r ∈ Icc 0 P.range, r ≤ P.u 0 r ∧ 1 ≤ P.du 0 r ∧ P.u 0 r ≤ r * P.du 0 r := by
  intro r hr
  rw [(P.u_eq_inside 0 hr).1, (P.u_eq_inside 0 hr).2]
  exact inside_bounds hU r hr

private theorem le_u_zero (hU : ∀ r ∈ Icc 0 P.range, 0 ≤ P.U r) {r : ℝ} (hr : 0 ≤ r) :
    r ≤ P.u 0 r := by
  rcases le_total r P.range with h | h
  · exact (repulsive_bounds hU r ⟨hr, h⟩).1
  · have m := repulsive_bounds hU P.range ⟨P.range_pos.le, le_rfl⟩
    rw [(P.u_zero_outside h).1]
    have := mul_le_mul_of_nonneg_right m.2.1 (sub_nonneg.2 h)
    linarith [m.1]

/-- **A repulsive potential has a scattering length**, between `0` and its range. -/
theorem exists_isScatteringLength_of_nonneg (hU : ∀ r ∈ Icc 0 P.range, 0 ≤ P.U r) :
    ∃ a, P.IsScatteringLength a ∧ 0 ≤ a ∧ a < P.range := by
  have m := repulsive_bounds hU P.range ⟨P.range_pos.le, le_rfl⟩
  have hw : 0 < P.du 0 P.range := zero_lt_one.trans_le m.2.1
  have hv : 0 < P.u 0 P.range := P.range_pos.trans_le m.1
  refine ⟨_, (P.isScatteringLength_iff).2 ⟨hw.ne', rfl⟩, ?_, ?_⟩
  · exact sub_nonneg.2 ((div_le_iff₀ hw).2 m.2.2)
  · exact sub_lt_self _ (div_pos hv hw)

private theorem isScatteringLength_form (hU : ∀ r ∈ Icc 0 P.range, 0 ≤ P.U r) {a : ℝ}
    (h : P.IsScatteringLength a) :
    ∃ c > 0, ∀ r, P.range ≤ r → P.u 0 r = c * (r - a) ∧ P.du 0 r = c := by
  obtain ⟨hc, ha⟩ := (P.isScatteringLength_iff).1 h
  have m := repulsive_bounds hU P.range ⟨P.range_pos.le, le_rfl⟩
  refine ⟨P.du 0 P.range, zero_lt_one.trans_le m.2.1, fun r hr => ?_⟩
  have o := P.u_zero_outside hr
  refine ⟨?_, o.2⟩
  rw [o.1, ha]
  field_simp
  ring

/-- **The scattering length grows with the repulsion.** -/
theorem scatteringLength_mono {R a b : ℝ} (hP : P.range ≤ R) (hQ : Q.range ≤ R)
    (h0 : ∀ r ∈ Icc 0 P.range, 0 ≤ P.U r) (h1 : ∀ r ∈ Icc 0 R, P.U r ≤ Q.U r)
    (ha : P.IsScatteringLength a) (hb : Q.IsScatteringLength b) : a ≤ b := by
  have h0' : ∀ r ∈ Icc 0 Q.range, 0 ≤ Q.U r := fun r hr => by
    refine le_trans ?_ (h1 r ⟨hr.1, hr.2.trans hQ⟩)
    rcases le_or_gt r P.range with h | h
    · exact h0 r ⟨hr.1, h⟩
    · rw [P.eq_zero r h]
  obtain ⟨c, hc, eP⟩ := isScatteringLength_form h0 ha
  obtain ⟨d, hd, eQ⟩ := isScatteringLength_form h0' hb
  have hR : 0 ≤ R := P.range_pos.le.trans hP
  have w := P.integral_mul_u_u Q 0 0 hR
  simp only [sub_zero] at w
  rw [(eP R hP).1, (eP R hP).2, (eQ R hQ).1, (eQ R hQ).2] at w
  have nonneg : 0 ≤ ∫ r in (0 : ℝ)..R, (Q.U r - P.U r) * (P.u 0 r * Q.u 0 r) :=
    intervalIntegral.integral_nonneg hR fun r hr => mul_nonneg (sub_nonneg.2 (h1 r hr))
      (mul_nonneg (hr.1.trans (le_u_zero h0 hr.1)) (hr.1.trans (le_u_zero h0' hr.1)))
  have e : c * (R - a) * d - c * (d * (R - b)) = c * d * (b - a) := by ring
  rw [w, e] at nonneg
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right nonneg (mul_pos hc hd))

/-- **Born's approximation is an upper bound**: `a_s ≤ ∫₀^a U r² dr`. -/
theorem scatteringLength_le_born (hU : ∀ r ∈ Icc 0 P.range, 0 ≤ P.U r) {a : ℝ}
    (ha : P.IsScatteringLength a) : a ≤ ∫ r in (0 : ℝ)..P.range, P.U r * r ^ 2 := by
  obtain ⟨c, hc, e⟩ := isScatteringLength_form hU ha
  have hR := P.range_pos.le
  obtain ⟨hs, h0, -⟩ := P.inside_spec 0
  have hwm : ∀ r ∈ Icc 0 P.range, P.du 0 r ≤ c := by
    intro r hr
    have m : MonotoneOn (P.dinside 0) (Icc 0 P.range) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        hs.continuous_deriv.continuousOn (fun x _ => (hs.hasDerivAt_deriv
          (P.continuous_extension.sub continuous_const) x).hasDerivWithinAt) fun x hx => ?_
      have hx' := interior_subset hx
      rw [sub_zero, P.extension_of_le hx'.2, ← (P.u_eq_inside 0 hx').1, smul_eq_mul]
      exact mul_nonneg (hU x hx') (hx'.1.trans (le_u_zero hU hx'.1))
    have := m hr ⟨hR, le_rfl⟩ hr.2
    rwa [← (P.u_eq_inside 0 hr).2, ← (P.u_eq_inside 0 ⟨hR, le_rfl⟩).2, (e _ le_rfl).2] at this
  have d : ∀ r, HasDerivAt (fun r => r * P.dinside 0 r - P.inside 0 r)
      (r * (P.extension r * P.inside 0 r)) r := fun r => by
    have h2 := hs.hasDerivAt_deriv (P.continuous_extension.sub continuous_const) r
    rw [sub_zero, smul_eq_mul] at h2
    exact (((hasDerivAt_id' r).mul h2).sub (hs.hasDerivAt r)).congr_deriv (by ring)
  have hcont : Continuous fun r => r * (P.extension r * P.inside 0 r) :=
    continuous_id.mul (P.continuous_extension.mul hs.continuous)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := P.range)
    (fun r _ => d r) (hcont.intervalIntegrable _ _)
  have hmem : P.range ∈ Icc 0 P.range := ⟨hR, le_rfl⟩
  rw [zero_mul, h0, sub_zero, sub_zero, ← (P.u_eq_inside 0 hmem).1,
    ← (P.u_eq_inside 0 hmem).2, (e _ le_rfl).1, (e _ le_rfl).2] at hi
  have eint : ∫ r in (0 : ℝ)..P.range, r * (P.extension r * P.inside 0 r)
      = c * a := by rw [hi]; ring
  have bound : ∫ r in (0 : ℝ)..P.range, r * (P.extension r * P.inside 0 r)
      ≤ ∫ r in (0 : ℝ)..P.range, c * (P.extension r * r ^ 2) := by
    refine intervalIntegral.integral_mono_on hR (hcont.intervalIntegrable _ _)
      ((continuous_const.mul (P.continuous_extension.mul (continuous_pow 2))).intervalIntegrable
        _ _) fun r hr => ?_
    have h2 := (repulsive_bounds hU r hr).2.2.trans
      (mul_le_mul_of_nonneg_left (hwm r hr) hr.1)
    rw [(P.u_eq_inside 0 hr).1] at h2
    have h3 : 0 ≤ P.extension r := by
      rw [P.extension_of_le hr.2]
      exact hU r hr
    calc r * (P.extension r * P.inside 0 r) = P.extension r * r * P.inside 0 r := by ring
      _ ≤ P.extension r * r * (r * c) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg h3 hr.1)
      _ = c * (P.extension r * r ^ 2) := by ring
  have eU : ∫ r in (0 : ℝ)..P.range, P.extension r * r ^ 2
      = ∫ r in (0 : ℝ)..P.range, P.U r * r ^ 2 := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hR] at hr
    simp only [P.extension_of_le hr.2]
  rw [eint, intervalIntegral.integral_const_mul, eU] at bound
  exact le_of_mul_le_mul_left bound hc

/-! ### The variational principle -/

private theorem energy_eq {R a c : ℝ} (hR : P.range ≤ R) (haR : a < R) (hc : 0 < c)
    (e : ∀ r, P.range ≤ r → P.u 0 r = c * (r - a) ∧ P.du 0 r = c) {v w : ℝ → ℝ}
    (hv : ∀ r, HasDerivAt v (w r) r) (hw : Continuous w) (h0 : v 0 = 0) (h1 : v R = R) :
    (∫ r in (0 : ℝ)..R, (w r ^ 2 + P.U r * v r ^ 2)) - R
      = R * a / (R - a) + ∫ r in (0 : ℝ)..R,
        ((w r - R / P.u 0 R * P.du 0 r) ^ 2
          + P.U r * (v r - R / P.u 0 R * P.u 0 r) ^ 2) := by
  have hR0 : 0 ≤ R := P.range_pos.le.trans hR
  set t := R / P.u 0 R with ht
  have huR : P.u 0 R = c * (R - a) := (e R hR).1
  have huR0 : P.u 0 R ≠ 0 := by
    rw [huR]
    exact (mul_pos hc (sub_pos.2 haR)).ne'
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  have hu := P.continuous_u 0
  have hdu := P.continuous_du 0
  have hUint : IntervalIntegrable P.U volume 0 R := by
    have := (P.isRegularCoefficient 0).intervalIntegrable 0 R
    simpa only [sub_zero] using this
  have hUi : ∀ f : ℝ → ℝ, Continuous f →
      IntervalIntegrable (fun r => P.U r * f r) volume 0 R := fun f hf =>
    hUint.mul_continuousOn hf.continuousOn
  obtain ⟨s, hs, he⟩ := (P.isRegular 0).solution.equation
  -- integration by parts against the solution
  have parts : ∀ (f f' : ℝ → ℝ), (∀ r, HasDerivAt f (f' r) r) → Continuous f' → f 0 = 0 →
      ∫ r in (0 : ℝ)..R, (P.du 0 r * f' r + P.U r * (P.u 0 r * f r)) = P.du 0 R * f R := by
    intro f f' hf hf' hf0
    have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
    have hint : IntervalIntegrable
        (fun r => P.du 0 r * f' r + P.U r * (P.u 0 r * f r)) volume 0 R :=
      ((hdu.mul hf').intervalIntegrable _ _).add (hUi _ (hu.mul hfc))
    have := integral_eq_of_hasDerivAt_off_countable_of_le (fun r => P.du 0 r * f r)
      (fun r => P.du 0 r * f' r + P.U r * (P.u 0 r * f r)) hR0 hs
      (hdu.mul hfc).continuousOn (fun r hr => by
        refine ((he r hr.2).mul (hf r)).congr_deriv ?_
        rw [smul_eq_mul, sub_zero]
        ring) hint
    rw [this, hf0, mul_zero, sub_zero]
  have cross := parts (fun r => v r - t * P.u 0 r) (fun r => w r - t * P.du 0 r)
    (fun r => (hv r).sub ((P.hasDerivAt_u 0 r).const_mul t)) (hw.sub (continuous_const.mul hdu))
    (by simp [h0])
  have self := parts (P.u 0) (P.du 0) (P.hasDerivAt_u 0) hdu (P.u_zero 0)
  have hend : v R - t * P.u 0 R = 0 := by
    rw [ht, div_mul_cancel₀ _ huR0, h1, sub_self]
  rw [hend, mul_zero] at cross
  have i1 : IntervalIntegrable (fun r => P.du 0 r * P.du 0 r + P.U r * (P.u 0 r * P.u 0 r))
      volume 0 R := ((hdu.mul hdu).intervalIntegrable _ _).add (hUi _ (hu.mul hu))
  have i2 : IntervalIntegrable (fun r => P.du 0 r * (w r - t * P.du 0 r)
      + P.U r * (P.u 0 r * (v r - t * P.u 0 r))) volume 0 R :=
    ((hdu.mul (hw.sub (continuous_const.mul hdu))).intervalIntegrable _ _).add
      (hUi _ (hu.mul (hvc.sub (continuous_const.mul hu))))
  have i3 : IntervalIntegrable (fun r => (w r - t * P.du 0 r) ^ 2
      + P.U r * (v r - t * P.u 0 r) ^ 2) volume 0 R :=
    (((hw.sub (continuous_const.mul hdu)).pow 2).intervalIntegrable _ _).add
      (hUi _ ((hvc.sub (continuous_const.mul hu)).pow 2))
  have split : ∫ r in (0 : ℝ)..R, (w r ^ 2 + P.U r * v r ^ 2)
      = t ^ 2 * (∫ r in (0 : ℝ)..R, (P.du 0 r * P.du 0 r + P.U r * (P.u 0 r * P.u 0 r)))
        + 2 * t * (∫ r in (0 : ℝ)..R, (P.du 0 r * (w r - t * P.du 0 r)
          + P.U r * (P.u 0 r * (v r - t * P.u 0 r))))
        + ∫ r in (0 : ℝ)..R, ((w r - t * P.du 0 r) ^ 2 + P.U r * (v r - t * P.u 0 r) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
      ← intervalIntegral.integral_add ((i1.const_mul _).add (i2.const_mul _)) i3]
    exact intervalIntegral.integral_congr fun r _ => by ring
  have main : t ^ 2 * (P.du 0 R * P.u 0 R) - R = R * a / (R - a) := by
    have hRa : R - a ≠ 0 := (sub_pos.2 haR).ne'
    rw [ht, huR, (e R hR).2]
    field_simp
    ring
  rw [split, cross, self, ← main]
  ring

/-- **The variational principle for the scattering length** of a repulsive potential: for all
`v = r φ` with `v(0) = 0` and `v(R) = R`,
`∫₀^R (v'² + U v²) dr - R ≥ a_s/(1 - a_s/R)`. -/
theorem variational_principle (hU : ∀ r ∈ Icc 0 P.range, 0 ≤ P.U r) {R a : ℝ}
    (hR : P.range ≤ R) (ha : P.IsScatteringLength a) {v w : ℝ → ℝ}
    (hv : ∀ r, HasDerivAt v (w r) r) (hw : Continuous w) (h0 : v 0 = 0) (h1 : v R = R) :
    a / (1 - a / R) ≤ (∫ r in (0 : ℝ)..R, (w r ^ 2 + P.U r * v r ^ 2)) - R := by
  obtain ⟨c, hc, e⟩ := isScatteringLength_form hU ha
  have haR : a < R := by
    obtain ⟨b, hb, -, hbR⟩ := exists_isScatteringLength_of_nonneg hU
    rw [ha.unique P hb]
    exact hbR.trans_le hR
  have hR0 : 0 < R := P.range_pos.trans_le hR
  have ea : a / (1 - a / R) = R * a / (R - a) := by
    have : R - a ≠ 0 := (sub_pos.2 haR).ne'
    field_simp
  rw [ea, energy_eq hR haR hc e hv hw h0 h1]
  refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg hR0.le fun r hr => ?_)
  refine add_nonneg (sq_nonneg _) (mul_nonneg ?_ (sq_nonneg _))
  rcases le_or_gt r P.range with h | h
  · exact hU r ⟨hr.1, h⟩
  · rw [P.eq_zero r h]

/-- The minimum is attained by the solution of zero energy, `v = R u₀/u₀(R)`. -/
theorem variational_principle_eq (hU : ∀ r ∈ Icc 0 P.range, 0 ≤ P.U r) {R a : ℝ}
    (hR : P.range ≤ R) (ha : P.IsScatteringLength a) :
    (∫ r in (0 : ℝ)..R, ((R / P.u 0 R * P.du 0 r) ^ 2
        + P.U r * (R / P.u 0 R * P.u 0 r) ^ 2)) - R = a / (1 - a / R) := by
  obtain ⟨c, hc, e⟩ := isScatteringLength_form hU ha
  have haR : a < R := by
    obtain ⟨b, hb, -, hbR⟩ := exists_isScatteringLength_of_nonneg hU
    rw [ha.unique P hb]
    exact hbR.trans_le hR
  have ea : a / (1 - a / R) = R * a / (R - a) := by
    have : R - a ≠ 0 := (sub_pos.2 haR).ne'
    have : R ≠ 0 := (P.range_pos.trans_le hR).ne'
    field_simp
  have huR : P.u 0 R ≠ 0 := by
    rw [(e R hR).1]
    exact (mul_pos hc (sub_pos.2 haR)).ne'
  rw [ea, energy_eq hR haR hc e
    (v := fun r => R / P.u 0 R * P.u 0 r) (w := fun r => R / P.u 0 R * P.du 0 r)
    (fun r => (P.hasDerivAt_u 0 r).const_mul _) (continuous_const.mul (P.continuous_du 0))
    (by simp) (div_mul_cancel₀ _ huR)]
  simp

/-- The variational principle in terms of the radial function `φ` of the wave in space:
`∫₀^R r² (φ'² + U φ²) dr ≥ a_s/(1 - a_s/R)` for `φ(R) = 1`. -/
theorem variational_principle_radial (hU : ∀ r ∈ Icc 0 P.range, 0 ≤ P.U r) {R a : ℝ}
    (hR : P.range ≤ R) (ha : P.IsScatteringLength a) {φ φ' : ℝ → ℝ}
    (hφ : ∀ r, HasDerivAt φ (φ' r) r) (hφ' : Continuous φ') (h1 : φ R = 1) :
    a / (1 - a / R) ≤ ∫ r in (0 : ℝ)..R, r ^ 2 * (φ' r ^ 2 + P.U r * φ r ^ 2) := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have hR0 : 0 ≤ R := P.range_pos.le.trans hR
  have h := variational_principle hU hR ha (v := fun r => r * φ r)
    (w := fun r => φ r + r * φ' r)
    (fun r => by simpa using (hasDerivAt_id' r).fun_mul (hφ r))
    (hφc.add (continuous_id.mul hφ')) (by simp) (by simp [h1])
  refine h.trans_eq ?_
  have hUint : IntervalIntegrable P.U volume 0 R := by
    have := (P.isRegularCoefficient 0).intervalIntegrable 0 R
    simpa only [sub_zero] using this
  have i1 : IntervalIntegrable (fun r => r ^ 2 * (φ' r ^ 2 + P.U r * φ r ^ 2)) volume 0 R := by
    have := ((continuous_pow 2).mul (hφ'.pow 2)).intervalIntegrable (μ := volume) 0 R
    refine (this.add (hUint.mul_continuousOn (g := fun r => r ^ 2 * φ r ^ 2)
      ((continuous_pow 2).mul (hφc.pow 2)).continuousOn)).congr fun r _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply]
    ring
  have c2 : Continuous fun r => φ r ^ 2 + 2 * r * φ r * φ' r := by fun_prop
  have i2 := c2.intervalIntegrable (μ := volume) 0 R
  have hb : ∫ r in (0 : ℝ)..R, (φ r ^ 2 + 2 * r * φ r * φ' r) = R := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => r * φ r ^ 2)
      (fun r _ => by
        refine ((hasDerivAt_id' r).fun_mul ((hφ r).fun_pow 2)).congr_deriv ?_
        simp
        ring) i2, h1]
    simp
  have e : ∫ r in (0 : ℝ)..R, ((φ r + r * φ' r) ^ 2 + P.U r * (r * φ r) ^ 2)
      = ∫ r in (0 : ℝ)..R, (r ^ 2 * (φ' r ^ 2 + P.U r * φ r ^ 2)
        + (φ r ^ 2 + 2 * r * φ r * φ' r)) :=
    intervalIntegral.integral_congr fun r _ => by ring
  rw [e, intervalIntegral.integral_add i1 i2, hb, add_sub_cancel_right]

end ShortRangePotential

end PhysicsMath.QuantumMechanics.PotentialScattering

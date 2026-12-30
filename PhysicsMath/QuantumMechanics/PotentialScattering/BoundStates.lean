module

public import PhysicsMath.QuantumMechanics.PotentialScattering.ScatteringLength

/-!
# Bound s-states, and the universality of weakly bound states

A bound s-state of energy `-ħ²κ²/2m` is a regular solution that tends to zero: it joins `e^{-κr}`
at the edge of the potential. It obeys an identity like Bethe's formula, from which a weakly
bound state has `κ ≈ 1/a_s`: its energy `-ħ²/(2m a_s²)` does not depend on the shape of the
potential.

## Physical assumptions
Those of `RegularSolution.lean`. A bound state is a regular solution of negative energy that
tends to zero.

## Main definitions
- `ShortRangePotential.IsBoundState P κ`

## Main results
- `isBoundState_iff_tendsto`, `boundState_identity`
- `exists_abs_sub_inv_le`: `|κ - 1/a_s| ≤ C κ²`, uniformly in the potential

## Not covered
Bound states of higher angular momentum. The existence of a weakly bound state for a potential
just strong enough is only contained in the count of the states of `Oscillation.lean`.

## References
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §133
- H. A. Bethe, *Theory of the Effective Range in Nuclear Scattering*, Phys. Rev. **76**, 38 (1949)
-/

@[expose] public section

open Set Real MeasureTheory Filter
open scoped Topology

namespace PhysicsMath.QuantumMechanics.PotentialScattering

open Mathematics

namespace ShortRangePotential

variable (P : ShortRangePotential)

/-- **A bound s-state** with the decay constant `κ` (energy `-ħ²κ²/2m`): the regular solution
joins the decaying exponential at the edge of the potential. -/
def IsBoundState (κ : ℝ) : Prop :=
  0 < κ ∧ P.du (-κ ^ 2) P.range = -κ * P.u (-κ ^ 2) P.range

theorem u_neg_outside {κ r : ℝ} (hκ : κ ≠ 0) (hr : P.range ≤ r) :
    P.u (-κ ^ 2) r = P.u (-κ ^ 2) P.range * cosh (κ * (r - P.range))
      + P.du (-κ ^ 2) P.range * (sinh (κ * (r - P.range)) / κ) :=
  ((P.isRegular _).solution.eqOn_Ici
    (isSecondOrderSolution_real_cosh P.range (P.u (-κ ^ 2) P.range) (P.du (-κ ^ 2) P.range) hκ)
    (P.isRegularCoefficient _) (b := P.range)
    (fun x hx => by rw [P.eq_zero x hx, zero_sub, neg_neg]) (by simp) (by simp)).1 hr

/-- A bound state is a regular solution that tends to zero. -/
theorem isBoundState_iff_tendsto {κ : ℝ} (hκ : 0 < κ) :
    P.IsBoundState κ ↔ Tendsto (P.u (-κ ^ 2)) atTop (𝓝 0) := by
  set α := P.u (-κ ^ 2) P.range with hα
  set β := P.du (-κ ^ 2) P.range with hβ
  have E : ∀ r, P.range ≤ r → P.u (-κ ^ 2) r
      = (α + β / κ) / 2 * rexp (κ * (r - P.range))
        + (α - β / κ) / 2 * rexp (-(κ * (r - P.range))) := fun r hr => by
    rw [P.u_neg_outside hκ.ne' hr, ← hα, ← hβ, cosh_eq, sinh_eq]
    ring
  have hx : Tendsto (fun r => κ * (r - P.range)) atTop atTop :=
    Tendsto.const_mul_atTop hκ (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hdecay : Tendsto (fun r => (α - β / κ) / 2 * rexp (-(κ * (r - P.range)))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp hx).const_mul ((α - β / κ) / 2)
  have key : Tendsto (P.u (-κ ^ 2)) atTop (𝓝 0) ↔ α + β / κ = 0 := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hne
      have h1 : Tendsto (fun r => (α + β / κ) / 2 * rexp (κ * (r - P.range))) atTop (𝓝 0) := by
        have := h.sub hdecay
        rw [sub_zero] at this
        refine this.congr' ?_
        filter_upwards [eventually_ge_atTop P.range] with r hr
        rw [E r hr, add_sub_cancel_right]
      have h2 := h1.div_atTop (tendsto_exp_atTop.comp hx)
      have h3 : Tendsto (fun _ : ℝ => (α + β / κ) / 2) atTop (𝓝 0) :=
        h2.congr fun r => mul_div_cancel_right₀ _ (exp_ne_zero _)
      exact hne (by simpa using tendsto_nhds_unique tendsto_const_nhds h3)
    · refine hdecay.congr' ?_
      filter_upwards [eventually_ge_atTop P.range] with r hr
      rw [E r hr, h]
      ring
  rw [key, IsBoundState, ← hα, ← hβ, and_iff_right hκ]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h]
    field_simp
    ring
  · field_simp at h
    linear_combination h

variable {P}

theorem IsBoundState.u_ne_zero {κ : ℝ} (h : P.IsBoundState κ) : P.u (-κ ^ 2) P.range ≠ 0 :=
  fun h0 => (P.u_du_ne_zero (-κ ^ 2) P.range).elim (fun h1 => h1 h0)
    fun h1 => h1 (by rw [h.2, h0, mul_zero])

/-- **The exact relation** between a bound state and the scattering length:
`κ a_s - 1 = κ² ∫₀^a (e^{-κr} (a_s - r) - u_κ ũ₀) dr`, where `u_κ = e^{-κr}` and `ũ₀ = a_s - r`
outside the range. -/
theorem boundState_identity {a κ : ℝ} (h : P.IsScatteringLength a) (hb : P.IsBoundState κ) :
    κ * a - 1 = κ ^ 2 * ∫ r in (0 : ℝ)..P.range,
      (rexp (-(κ * r)) * (a - r)
        - (rexp (-(κ * P.range)) / P.u (-κ ^ 2) P.range * P.u (-κ ^ 2) r)
          * (-(P.u 0 r) / P.du 0 P.range)) := by
  obtain ⟨hc, -⟩ := (P.isScatteringLength_iff).1 h
  have eu0 := h.u_range_eq
  set N := rexp (-(κ * P.range)) / P.u (-κ ^ 2) P.range with hN
  have hu : κ ^ 2 * ∫ r in (0 : ℝ)..P.range,
        N * P.u (-κ ^ 2) r * (-(P.u 0 r) / P.du 0 P.range)
      = rexp (-(κ * P.range)) * (1 + κ * (P.range - a)) := by
    have w := P.integral_mul_u_u P (-κ ^ 2) 0 P.range_pos.le
    have e : ∀ r, ((P.U r - 0) - (P.U r - -κ ^ 2)) * (P.u (-κ ^ 2) r * P.u 0 r)
        = -κ ^ 2 * (P.u (-κ ^ 2) r * P.u 0 r) := fun r => by ring
    simp only [e, intervalIntegral.integral_const_mul] at w
    have e' : ∀ r, N * P.u (-κ ^ 2) r * (-(P.u 0 r) / P.du 0 P.range)
        = -(N / P.du 0 P.range) * (P.u (-κ ^ 2) r * P.u 0 r) := fun r => by ring
    simp only [e', intervalIntegral.integral_const_mul]
    have : κ ^ 2 * (-(N / P.du 0 P.range) * ∫ r in (0 : ℝ)..P.range, P.u (-κ ^ 2) r * P.u 0 r)
        = N / P.du 0 P.range * (-κ ^ 2 * ∫ r in (0 : ℝ)..P.range,
          P.u (-κ ^ 2) r * P.u 0 r) := by ring
    rw [this, w, hb.2, eu0, hN]
    have := hb.u_ne_zero
    field_simp
    ring
  have hv : κ ^ 2 * ∫ r in (0 : ℝ)..P.range, rexp (-(κ * r)) * (a - r)
      = rexp (-(κ * P.range)) * (1 + κ * (P.range - a)) + (κ * a - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    have d : ∀ r, HasDerivAt (fun r => rexp (-(κ * r)) * (1 - κ * (a - r)))
        (κ ^ 2 * (rexp (-(κ * r)) * (a - r))) r := by
      intro r
      have i : HasDerivAt (fun r => -(κ * r)) (-κ) r := by
        simpa using ((hasDerivAt_id' r).const_mul κ).fun_neg
      have j : HasDerivAt (fun r => 1 - κ * (a - r)) κ r := by
        simpa using (((hasDerivAt_id' r).const_sub a).const_mul κ).const_sub 1
      exact (i.exp.mul j).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => d r)
      (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, neg_zero, exp_zero, sub_zero]
    ring
  have hu_c : Continuous (P.u (-κ ^ 2)) := P.continuous_u _
  have hu0_c : Continuous (P.u 0) := P.continuous_u _
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), mul_sub, hv, hu]
  ring

/-- Inside the range the regular solution is bounded by its values at the edge. -/
private theorem abs_u_le_norm_mul_exp {P : ShortRangePotential} {M : ℝ}
    (hU : ∀ r ∈ Icc 0 P.range, |P.U r| ≤ M) {e : ℝ} (he : |e| ≤ 1) {r : ℝ}
    (hr : r ∈ Icc 0 P.range) :
    |P.u e r| ≤ ‖(P.u e P.range, P.du e P.range)‖ * rexp (max 1 (M + 1) * P.range) := by
  have hW : ∀ x ∈ Icc 0 P.range, |P.extension x - e| ≤ M + 1 := fun x hx => by
    rw [P.extension_of_le hx.2]
    exact (abs_sub _ _).trans (add_le_add (hU x hx) he)
  have h1 := norm_le_mul_exp_of_end (P.inside_spec e).1
    (P.continuous_extension.sub continuous_const) hW r hr
  rw [← (P.u_eq_inside e hr).1, ← (P.u_eq_inside e hr).2,
    ← (P.u_eq_inside e P.range_mem_Icc).1, ← (P.u_eq_inside e P.range_mem_Icc).2] at h1
  refine (norm_fst_le (P.u e r, P.du e r)).trans (h1.trans ?_)
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hr.1) (zero_le_one.trans (le_max_left _ _))

/-- The integrand of `boundState_identity` is bounded in terms of the depth and the range. -/
private theorem abs_boundState_integrand_le {P : ShortRangePotential} {M κ a : ℝ}
    (hU : ∀ r ∈ Icc 0 P.range, |P.U r| ≤ M) (hb : P.IsBoundState κ)
    (hs : P.IsScatteringLength a) (hκ1 : κ ≤ 1) {r : ℝ} (hr : r ∈ Icc 0 P.range) :
    |rexp (-(κ * r)) * (a - r)
        - (rexp (-(κ * P.range)) / P.u (-κ ^ 2) P.range * P.u (-κ ^ 2) r)
          * (-(P.u 0 r) / P.du 0 P.range)|
      ≤ (P.range + 1) * (1 + rexp (max 1 (M + 1) * P.range) ^ 2) * (1 + |a|) := by
  set B := rexp (max 1 (M + 1) * P.range) with hB
  have hB0 : 0 < B := exp_pos _
  have hκ0 : 0 < κ := hb.1
  have hE : ∀ x, 0 ≤ x → rexp (-(κ * x)) ≤ 1 := fun x hx =>
    exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ0.le hx))
  set N := rexp (-(κ * P.range)) / P.u (-κ ^ 2) P.range with hN
  have hu1 : |N * P.u (-κ ^ 2) r| ≤ B := by
    have he : |(-κ ^ 2)| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (sq_nonneg κ)]
      exact pow_le_one₀ hκ0.le hκ1
    have h2 : ‖(P.u (-κ ^ 2) P.range, P.du (-κ ^ 2) P.range)‖ ≤ |P.u (-κ ^ 2) P.range| := by
      rw [Prod.norm_def, hb.2, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos hκ0]
      exact max_le le_rfl (mul_le_of_le_one_left (abs_nonneg _) hκ1)
    have h3 := (abs_u_le_norm_mul_exp hU he hr).trans (mul_le_mul_of_nonneg_right h2 hB0.le)
    have hne := abs_pos.2 hb.u_ne_zero
    rw [abs_mul, hN, abs_div, abs_of_pos (exp_pos _), div_mul_eq_mul_div, div_le_iff₀ hne]
    calc rexp (-(κ * P.range)) * |P.u (-κ ^ 2) r|
        ≤ 1 * (|P.u (-κ ^ 2) P.range| * B) :=
          mul_le_mul (hE _ P.range_pos.le) h3 (abs_nonneg _) zero_le_one
      _ = B * |P.u (-κ ^ 2) P.range| := by ring
  have hu2 : |-(P.u 0 r) / P.du 0 P.range| ≤ (|a| + P.range + 1) * B := by
    obtain ⟨hc, -⟩ := (P.isScatteringLength_iff).1 hs
    have h2 : ‖(P.u 0 P.range, P.du 0 P.range)‖ ≤ |P.du 0 P.range| * (|a| + P.range + 1) := by
      rw [Prod.norm_def, hs.u_range_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have h4 : |P.range - a| ≤ |a| + P.range + 1 := by
        have := abs_sub P.range a
        rw [abs_of_pos P.range_pos] at this
        linarith
      refine max_le (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)) ?_
      exact le_mul_of_one_le_right (abs_nonneg _)
        (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) P.range_pos.le))
    rw [abs_div, abs_neg, div_le_iff₀ (abs_pos.2 hc)]
    calc |P.u 0 r| ≤ |P.du 0 P.range| * (|a| + P.range + 1) * B :=
          (abs_u_le_norm_mul_exp hU (by simp) hr).trans (mul_le_mul_of_nonneg_right h2 hB0.le)
      _ = (|a| + P.range + 1) * B * |P.du 0 P.range| := by ring
  have h1 : |rexp (-(κ * r)) * (a - r)| ≤ |a| + P.range := by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have h2 := abs_sub a r
    rw [abs_of_nonneg hr.1] at h2
    calc rexp (-(κ * r)) * |a - r| ≤ 1 * (|a| + P.range) :=
          mul_le_mul (hE _ hr.1) (h2.trans (by linarith [hr.2])) (abs_nonneg _) zero_le_one
      _ = |a| + P.range := one_mul _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul (N * P.u (-κ ^ 2) r)]
  refine (add_le_add h1 (mul_le_mul hu1 hu2 (abs_nonneg _) hB0.le)).trans ?_
  have ha0 := abs_nonneg a
  have hR := P.range_pos.le
  have e : (P.range + 1) * (1 + B ^ 2) * (1 + |a|)
      - (|a| + P.range + B * ((|a| + P.range + 1) * B))
      = 1 + P.range * |a| + B ^ 2 * (P.range * |a|) := by ring
  have : 0 ≤ 1 + P.range * |a| + B ^ 2 * (P.range * |a|) := by positivity
  linarith

/-- If `|κa - 1| ≤ Dκ² (1 + |a|)` with `Dκ ≤ 1/2` and `κ ≤ 1`, then `a` is positive and close
to `1/κ`. -/
private theorem pos_and_abs_sub_inv_le {κ a D : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hD0 : 0 ≤ D)
    (hDκ : D * κ ≤ 1 / 2) (hI : |κ * a - 1| ≤ D * κ ^ 2 * (1 + |a|)) :
    0 < a ∧ |κ - 1 / a| ≤ 4 * D * κ ^ 2 := by
  have hDκ2 : D * κ ^ 2 ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hκ1 (mul_nonneg hD0 hκ0.le)]
  have hDκa : D * κ ^ 2 * |a| ≤ κ * |a| / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hDκ (mul_nonneg hκ0.le (abs_nonneg a))]
  have hI' := abs_le.1 hI
  have ha : 0 < a := by
    by_contra h0
    rw [not_lt] at h0
    rw [abs_of_nonpos h0] at hI' hDκa
    nlinarith [hI'.1, mul_nonpos_of_nonneg_of_nonpos hκ0.le h0]
  rw [abs_of_pos ha] at hI hI' hDκa
  have hlo : 1 / 3 ≤ κ * a := by nlinarith [hI'.1]
  refine ⟨ha, ?_⟩
  have e : κ - 1 / a = (κ * a - 1) / a := by field_simp
  rw [e, abs_div, abs_of_pos ha, div_le_iff₀ ha]
  refine hI.trans ?_
  have h1 : 1 + a ≤ 4 * a := by
    have : 1 ≤ 3 * a := by nlinarith [mul_le_mul_of_nonneg_right hκ1 ha.le]
    linarith
  calc D * κ ^ 2 * (1 + a) ≤ D * κ ^ 2 * (4 * a) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hD0 (sq_nonneg κ))
    _ = 4 * D * κ ^ 2 * a := by ring

/-- **A weakly bound state is the same for all potentials**: for potentials of range `R` with
`|U| ≤ M` there is a constant `C` such that a bound state with a small decay constant `κ` has
`a_s > 0` and `|κ - 1/a_s| ≤ C κ²`. So its energy is `-ħ²/(2m a_s²)` in leading order. -/
theorem exists_abs_sub_inv_le (R M : ℝ) :
    ∃ C κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : ShortRangePotential, P.range = R → (∀ r ∈ Icc 0 R, |P.U r| ≤ M) →
      ∀ κ a, κ ≤ κ₀ → P.IsBoundState κ → P.IsScatteringLength a →
        0 < a ∧ |κ - 1 / a| ≤ C * κ ^ 2 := by
  rcases le_or_gt R 0 with hR | hR
  · exact ⟨0, 1, one_pos, fun P hPR => absurd (hPR ▸ P.range_pos) (not_lt.2 hR)⟩
  set D := R * ((R + 1) * (1 + rexp (max 1 (M + 1) * R) ^ 2)) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨4 * D, min 1 (1 / (2 * (D + 1))), lt_min one_pos (by positivity), ?_⟩
  intro P hPR hU κ a hκ hb hs
  have hκ0 : 0 < κ := hb.1
  have hκ1 : κ ≤ 1 := hκ.trans (min_le_left _ _)
  have hDκ : D * κ ≤ 1 / 2 := by
    have h1 : κ * (2 * (D + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (hκ.trans (min_le_right _ _))
    nlinarith
  refine pos_and_abs_sub_inv_le hκ0 hκ1 hD0.le hDκ ?_
  rw [← hPR] at hU
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := P.range)
    (C := (P.range + 1) * (1 + rexp (max 1 (M + 1) * P.range) ^ 2) * (1 + |a|))
    (f := fun r => rexp (-(κ * r)) * (a - r)
      - (rexp (-(κ * P.range)) / P.u (-κ ^ 2) P.range * P.u (-κ ^ 2) r)
          * (-(P.u 0 r) / P.du 0 P.range)) (fun r hr => by
        rw [uIoc_of_le P.range_pos.le] at hr
        exact abs_boundState_integrand_le hU hb hs hκ1 (Ioc_subset_Icc_self hr))
  rw [sub_zero, abs_of_pos P.range_pos, Real.norm_eq_abs] at h1
  rw [boundState_identity hs hb, abs_mul, abs_of_nonneg (sq_nonneg κ)]
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg κ)).trans_eq ?_
  rw [hD, hPR]
  ring

end ShortRangePotential

end PhysicsMath.QuantumMechanics.PotentialScattering

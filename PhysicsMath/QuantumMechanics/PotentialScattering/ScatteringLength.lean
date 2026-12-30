module

public import PhysicsMath.QuantumMechanics.PotentialScattering.RegularSolution

/-!
# The scattering length, and the comparison of two potentials

At zero energy the regular solution is linear outside the range. If it is not constant there, it
is a multiple of `r - a_s`, and `a_s` is the **scattering length**; if it is constant, there is a
**resonance at zero energy**. For two potentials the Wronskian of the regular solutions gives

`k A₁ A₂ sin(δ₁ - δ₂) = ∫₀^R (U₂ - U₁) u₁ u₂ dr`.

## Physical assumptions
Those of `RegularSolution.lean`.

## Main definitions
- `ShortRangePotential.IsScatteringLength P a`
- `ShortRangePotential.IsZeroEnergyResonance P`

## Main results
- `isScatteringLength_iff`: `a_s = a - u₀(a)/u₀'(a)`, if `u₀'(a) ≠ 0`
- `exists_isScatteringLength_iff`: there is a scattering length unless there is a resonance
- `integral_mul_u_u`: the Wronskian of two regular solutions
- `two_potential_identity`: the formula above

## Not covered
Resonances in higher angular momenta, and the sign of the difference of the phases when the
solutions have nodes (for the continuous phase see `ContinuousPhase.lean`).

## References
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §132 and §133
- E. Feenberg, *The Scattering of Slow Electrons by Neutral Atoms*, Phys. Rev. **40**, 40 (1932)
-/

@[expose] public section

open Set Real MeasureTheory

namespace PhysicsMath.QuantumMechanics.PotentialScattering

open Mathematics

namespace ShortRangePotential

variable (P Q : ShortRangePotential)

/-- **The scattering length**: at zero energy the regular solution is a multiple of `r - a`
outside the range. -/
def IsScatteringLength (a : ℝ) : Prop :=
  ∃ c ≠ 0, ∀ r, P.range ≤ r → P.u 0 r = c * (r - a)

/-- **A resonance at zero energy**: the regular solution of zero energy is constant outside the
range. -/
def IsZeroEnergyResonance : Prop := P.du 0 P.range = 0

theorem u_zero_outside {r : ℝ} (hr : P.range ≤ r) :
    P.u 0 r = P.u 0 P.range + P.du 0 P.range * (r - P.range) ∧ P.du 0 r = P.du 0 P.range := by
  have E := (P.isRegular 0).solution.eqOn_Ici
    (isSecondOrderSolution_real_affine P.range (P.u 0 P.range) (P.du 0 P.range))
    (P.isRegularCoefficient _) (b := P.range) (fun x hx => by rw [P.eq_zero x hx, sub_zero])
    (by simp) (by simp)
  exact ⟨E.1 hr, E.2 hr⟩

theorem isScatteringLength_iff {a : ℝ} :
    P.IsScatteringLength a ↔
      P.du 0 P.range ≠ 0 ∧ a = P.range - P.u 0 P.range / P.du 0 P.range := by
  constructor
  · rintro ⟨c, hc, h⟩
    have h1 := h P.range le_rfl
    have h2 := h (P.range + 1) (by linarith)
    rw [(P.u_zero_outside (by linarith : P.range ≤ P.range + 1)).1] at h2
    have e : P.du 0 P.range = c := by linear_combination h2 - h1
    refine ⟨e ▸ hc, ?_⟩
    rw [e, h1]
    field_simp
    ring
  · rintro ⟨hc, rfl⟩
    refine ⟨_, hc, fun r hr => ?_⟩
    rw [(P.u_zero_outside hr).1]
    field_simp
    ring

/-- At the edge `u₀ = u₀'(a) (a - a_s)`. -/
theorem IsScatteringLength.u_range_eq {a : ℝ} (h : P.IsScatteringLength a) :
    P.u 0 P.range = P.du 0 P.range * (P.range - a) := by
  obtain ⟨hc, ea⟩ := (P.isScatteringLength_iff).1 h
  rw [ea]
  field_simp
  ring

theorem exists_isScatteringLength_iff :
    (∃ a, P.IsScatteringLength a) ↔ ¬P.IsZeroEnergyResonance := by
  refine ⟨fun ⟨a, h⟩ => ((P.isScatteringLength_iff).1 h).1, fun h => ?_⟩
  exact ⟨_, (P.isScatteringLength_iff).2 ⟨h, rfl⟩⟩

theorem IsScatteringLength.unique {a b : ℝ} (ha : P.IsScatteringLength a)
    (hb : P.IsScatteringLength b) : a = b := by
  rw [((P.isScatteringLength_iff).1 ha).2, ((P.isScatteringLength_iff).1 hb).2]

/-! ### Two potentials -/

/-- The derivative of the Wronskian of the regular solutions of two potentials, integrated. -/
theorem integral_mul_u_u (e₁ e₂ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ r in (0 : ℝ)..R, ((Q.U r - e₂) - (P.U r - e₁)) * (P.u e₁ r * Q.u e₂ r)
      = P.u e₁ R * Q.du e₂ R - P.du e₁ R * Q.u e₂ R := by
  obtain ⟨s, hs, he⟩ := (P.isRegular e₁).solution.equation
  obtain ⟨t, ht, he'⟩ := (Q.isRegular e₂).solution.equation
  have hint : IntervalIntegrable
      (fun r => ((Q.U r - e₂) - (P.U r - e₁)) * (P.u e₁ r * Q.u e₂ r)) volume 0 R :=
    (((Q.isRegularCoefficient e₂).intervalIntegrable 0 R).sub
      ((P.isRegularCoefficient e₁).intervalIntegrable 0 R)).mul_continuousOn
      ((P.continuous_u e₁).mul (Q.continuous_u e₂)).continuousOn
  have key := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun r => P.u e₁ r * Q.du e₂ r - P.du e₁ r * Q.u e₂ r) _ hR (hs.union ht)
    (((P.continuous_u e₁).mul (Q.continuous_du e₂)).sub
      ((P.continuous_du e₁).mul (Q.continuous_u e₂))).continuousOn
    (fun r hr => by
      have h := hr.2
      rw [mem_union, not_or] at h
      refine (((P.hasDerivAt_u e₁ r).mul (he' r h.2)).sub
        ((he r h.1).mul (Q.hasDerivAt_u e₂ r))).congr_deriv ?_
      rw [smul_eq_mul, smul_eq_mul]
      ring) hint
  rw [key]
  simp

variable {P Q}

/-- The derivative of a solution that is `A sin(kr + δ)` outside the range. -/
theorem du_of_phase {k A δ : ℝ} (h : ∀ r, P.range ≤ r → P.u (k ^ 2) r = A * sin (k * r + δ))
    {r : ℝ} (hr : P.range ≤ r) : P.du (k ^ 2) r = A * k * cos (k * r + δ) := by
  have h1 : HasDerivAt (fun r => A * sin (k * r + δ)) (A * k * cos (k * r + δ)) r := by
    refine ((((hasDerivAt_id' r).const_mul k).add_const δ).sin.const_mul A).congr_deriv ?_
    ring
  have h2 : HasDerivWithinAt (P.u (k ^ 2)) (A * k * cos (k * r + δ)) (Ici r) r :=
    h1.hasDerivWithinAt.congr (fun x hx => h x (hr.trans hx)) (h r hr)
  exact (uniqueDiffWithinAt_Ici r).eq_deriv _ (P.hasDerivAt_u _ r).hasDerivWithinAt h2

/-- **The identity of two potentials**: `k A₁ A₂ sin(δ₁ - δ₂) = ∫₀^R (U₂ - U₁) u₁ u₂`. -/
theorem two_potential_identity {k A₁ A₂ δ₁ δ₂ R : ℝ}
    (h₁ : ∀ r, P.range ≤ r → P.u (k ^ 2) r = A₁ * sin (k * r + δ₁))
    (h₂ : ∀ r, Q.range ≤ r → Q.u (k ^ 2) r = A₂ * sin (k * r + δ₂))
    (hP : P.range ≤ R) (hQ : Q.range ≤ R) :
    k * A₁ * A₂ * sin (δ₁ - δ₂)
      = ∫ r in (0 : ℝ)..R, (Q.U r - P.U r) * (P.u (k ^ 2) r * Q.u (k ^ 2) r) := by
  have key := P.integral_mul_u_u Q (k ^ 2) (k ^ 2) (P.range_pos.le.trans hP)
  simp only [sub_sub_sub_cancel_right] at key
  rw [key, h₁ R hP, h₂ R hQ, du_of_phase h₁ hP, du_of_phase h₂ hQ,
    show δ₁ - δ₂ = (k * R + δ₁) - (k * R + δ₂) by ring, sin_sub (k * R + δ₁)]
  ring

/-- More attraction raises the phase as long as the solutions have the same sign. -/
theorem sin_sub_nonneg_of_le {k A₁ A₂ δ₁ δ₂ R : ℝ} (hk : 0 < k) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (h₁ : ∀ r, P.range ≤ r → P.u (k ^ 2) r = A₁ * sin (k * r + δ₁))
    (h₂ : ∀ r, Q.range ≤ r → Q.u (k ^ 2) r = A₂ * sin (k * r + δ₂))
    (hP : P.range ≤ R) (hQ : Q.range ≤ R) (hU : ∀ r ∈ Icc 0 R, P.U r ≤ Q.U r)
    (hu : ∀ r ∈ Icc 0 R, 0 ≤ P.u (k ^ 2) r * Q.u (k ^ 2) r) : 0 ≤ sin (δ₁ - δ₂) := by
  refine nonneg_of_mul_nonneg_right (a := k * A₁ * A₂) ?_ (by positivity)
  rw [two_potential_identity h₁ h₂ hP hQ]
  exact intervalIntegral.integral_nonneg (P.range_pos.le.trans hP) fun r hr =>
    mul_nonneg (sub_nonneg.2 (hU r hr)) (hu r hr)

end ShortRangePotential

end PhysicsMath.QuantumMechanics.PotentialScattering

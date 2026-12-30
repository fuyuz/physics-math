module

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.Relativity.CosmicStrings.NambuGoto

/-!
# Loops of cosmic string (Kibble and Turok)

A closed loop is a motion `(a(σ - t) + b(σ + t))/2` with `a` and `b` of period `L`, which is to
say that `a'` and `b'` have the period `L` and the mean zero: this is the frame in which the loop is
at rest. Such a loop oscillates with the period `L/2`, and the mean of the square of its velocity
over the loop and a period is exactly `1/2`. A point of the string moves with the speed of light
exactly where `a'(σ - t) = -b'(σ + t)`, at a **cusp**. If `a'` and `b'` run over great circles of a
space of dimension at most three, there always are cusps. A circle at rest collapses to a point.

## Physical assumptions
The action of Nambu and Goto (`NambuGoto.lean`). The loop does not cross itself or, if it does,
passes through itself; gravitational radiation is neglected.

## Main results
- `leftRight_periodic`, `leftRight_half_period`
- `integral_norm_velocity_sq`: the mean square velocity is `1/2`
- `norm_velocity_eq_one_iff`: cusps
- `exists_cusp_of_greatCircles`
- `circle_leftRight`: the circular loop is `R cos(t/R) e^(iσ/R)`

## Not covered
Self-intersections, the radiation of loops, and the behaviour near a cusp.

## References
- T. W. B. Kibble, N. Turok, *Self-intersection of cosmic strings*, Phys. Lett. B **116**, 141
  (1982), doi 10.1016/0370-2693(82)90993-5
-/

@[expose] public section

open Real InnerProductSpace MeasureTheory Set Module
open scoped ContDiff

namespace PhysicsMath.Relativity.CosmicStrings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b : ℝ → E} {L t σ : ℝ}

/-- The loop closes: it has the period `L` in `σ`. -/
theorem leftRight_periodic (ha : Function.Periodic a L) (hb : Function.Periodic b L) (t σ : ℝ) :
    leftRight a b t (σ + L) = leftRight a b t σ := by
  rw [leftRight, leftRight, add_sub_right_comm, add_right_comm, ha, hb]

/-- **The loop oscillates with the period `L/2`**: after half the length it has the same shape, with
the points moved by half the period of the parameter. -/
theorem leftRight_half_period (hb : Function.Periodic b L) (t σ : ℝ) :
    leftRight a b (t + L / 2) (σ + L / 2) = leftRight a b t σ := by
  have h1 : σ + L / 2 - (t + L / 2) = σ - t := by ring
  have h2 : σ + L / 2 + (t + L / 2) = σ + t + L := by ring
  rw [leftRight, leftRight, h1, h2, hb]

/-- `‖ẋ‖² = (1 - a'·b')/2`. -/
theorem norm_velocity_sq (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (ha1 : ∀ u, ‖deriv a u‖ = 1) (hb1 : ∀ u, ‖deriv b u‖ = 1) (t σ : ℝ) :
    ‖velocity (leftRight a b) t σ‖ ^ 2 = (1 - ⟪deriv a (σ - t), deriv b (σ + t)⟫_ℝ) / 2 := by
  rw [velocity_leftRight ha hb, norm_smul, mul_pow, norm_sub_sq_real, ha1, hb1, real_inner_comm,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  ring

/-- **A point of the loop moves with the speed of light exactly where `a'(σ - t) = -b'(σ + t)`.** -/
theorem norm_velocity_eq_one_iff (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (ha1 : ∀ u, ‖deriv a u‖ = 1) (hb1 : ∀ u, ‖deriv b u‖ = 1) (t σ : ℝ) :
    ‖velocity (leftRight a b) t σ‖ = 1 ↔ deriv a (σ - t) = -deriv b (σ + t) := by
  have h := norm_add_sq_real (deriv a (σ - t)) (deriv b (σ + t))
  rw [ha1, hb1] at h
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg (velocity (leftRight a b) t σ)) two_ne_zero,
    norm_velocity_sq ha hb ha1 hb1, ← add_eq_zero_iff_eq_neg, ← norm_eq_zero,
    ← sq_eq_zero_iff, h]
  constructor <;> intro h' <;> linarith

/-- **The mean square velocity of a loop is `1/2`**: the mean of `‖ẋ‖²` over the length `L` of the
loop and a period `L/2` of its motion. -/
theorem integral_norm_velocity_sq [CompleteSpace E] (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (hap : Function.Periodic a L) (hbp : Function.Periodic b L) (ha1 : ∀ u, ‖deriv a u‖ = 1)
    (hb1 : ∀ u, ‖deriv b u‖ = 1) :
    ∫ t in (0)..(L / 2), ∫ σ in (0)..L, ‖velocity (leftRight a b) t σ‖ ^ 2
      = 1 / 2 * (L / 2 * L) := by
  have had := ha.differentiable one_ne_zero
  have hbd := hb.differentiable one_ne_zero
  have ha' := ha.continuous_deriv le_rfl
  have hb' := hb.continuous_deriv le_rfl
  have hap' : Function.Periodic (deriv a) L := fun u => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f u) (funext hap)
  have hbp' : Function.Periodic (deriv b) L := fun u => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f u) (funext hbp)
  -- shift the inner variable to `u = σ - t`
  have hshift : ∀ t, ∫ σ in (0)..L, ⟪deriv a (σ - t), deriv b (σ + t)⟫_ℝ
      = ∫ u in (0)..L, ⟪deriv a u, deriv b (u + 2 * t)⟫_ℝ := by
    intro t
    have hp : Function.Periodic (fun u => ⟪deriv a u, deriv b (u + 2 * t)⟫_ℝ) L := fun u => by
      simp only [add_right_comm u L, hap' u, hbp' (u + 2 * t)]
    have h1 : ∀ σ, ⟪deriv a (σ - t), deriv b (σ + t)⟫_ℝ
        = (fun u => ⟪deriv a u, deriv b (u + 2 * t)⟫_ℝ) (σ - t) := fun σ => by
      have e : σ - t + 2 * t = σ + t := by ring
      simp only [e]
    simp only [h1]
    rw [intervalIntegral.integral_comp_sub_right
      (fun u => ⟪deriv a u, deriv b (u + 2 * t)⟫_ℝ) t, zero_sub]
    have h2 := hp.intervalIntegral_add_eq (-t) 0
    rwa [zero_add, neg_add_eq_sub] at h2
  have hcross : ∫ t in (0)..(L / 2), ∫ σ in (0)..L, ⟪deriv a (σ - t), deriv b (σ + t)⟫_ℝ = 0 := by
    simp only [hshift]
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap]
    · have h0 : ∀ u, ∫ t in (0)..(L / 2), ⟪deriv a u, deriv b (u + 2 * t)⟫_ℝ = 0 := by
        intro u
        have hd : ∀ t : ℝ, HasDerivAt (fun t => (2 : ℝ)⁻¹ * ⟪deriv a u, b (u + 2 * t)⟫_ℝ)
            ⟪deriv a u, deriv b (u + 2 * t)⟫_ℝ t := by
          intro t
          have h1 := (hbd (u + 2 * t)).hasDerivAt.scomp t
            (((hasDerivAt_id t).const_mul 2).const_add u)
          refine (((innerSL ℝ (deriv a u)).hasFDerivAt.comp_hasDerivAt t h1).const_mul
            (2 : ℝ)⁻¹).congr_deriv ?_
          rw [mul_one, innerSL_apply_apply, real_inner_smul_right, inv_mul_cancel_left₀ two_ne_zero]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
          (by exact (by fun_prop : Continuous fun t => ⟪deriv a u, deriv b (u + 2 * t)⟫_ℝ)
            |>.intervalIntegrable _ _), mul_div_cancel₀ L two_ne_zero, hbp, mul_zero, add_zero,
          sub_self]
      simp only [h0, intervalIntegral.integral_zero]
    · exact (by fun_prop : Continuous fun p : ℝ × ℝ => ⟪deriv a p.2, deriv b (p.2 + 2 * p.1)⟫_ℝ)
        |>.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
        |>.mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hc : ∀ t, Continuous fun σ => ⟪deriv a (σ - t), deriv b (σ + t)⟫_ℝ := fun t => by fun_prop
  have hin : ∀ t, ∫ σ in (0)..L, ‖velocity (leftRight a b) t σ‖ ^ 2
      = L / 2 - 2⁻¹ * ∫ σ in (0)..L, ⟪deriv a (σ - t), deriv b (σ + t)⟫_ℝ := by
    intro t
    simp only [norm_velocity_sq had hbd ha1 hb1]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
      ((hc t).intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one]
    ring
  have hF : Continuous fun t => ∫ σ in (0)..L, ⟪deriv a (σ - t), deriv b (σ + t)⟫_ℝ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
  simp only [hin]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((hF.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, hcross, mul_zero, sub_zero, sub_zero, smul_eq_mul]
  ring

/-- **Loops whose `a'` and `b'` run over great circles have cusps**: in a space of dimension at most
three, if `a'` takes all unit values of a plane `P` and `b'` all unit values of a plane `Q`, there
is a point of the worldsheet that moves with the speed of light. -/
theorem exists_cusp_of_greatCircles [FiniteDimensional ℝ E] (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b) (ha1 : ∀ u, ‖deriv a u‖ = 1) (hb1 : ∀ u, ‖deriv b u‖ = 1)
    (hE : finrank ℝ E ≤ 3) {P Q : Submodule ℝ E} (hP : finrank ℝ P = 2) (hQ : finrank ℝ Q = 2)
    (haP : ∀ n ∈ P, ‖n‖ = 1 → ∃ u, deriv a u = n) (hbQ : ∀ n ∈ Q, ‖n‖ = 1 → ∃ v, deriv b v = n) :
    ∃ t σ, ‖velocity (leftRight a b) t σ‖ = 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have hle : finrank ℝ (P ⊔ Q : Submodule ℝ E) ≤ 3 := (Submodule.finrank_le _).trans hE
  have hne : P ⊓ Q ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at h
    omega
  obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).1 hne
  set n := ‖m‖⁻¹ • m with hn
  have hn1 : ‖n‖ = 1 := by
    rw [hn, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hm0)]
  obtain ⟨u, hu⟩ := haP n (P.smul_mem _ (Submodule.mem_inf.1 hm).1) hn1
  obtain ⟨v, hv⟩ := hbQ (-n) (Q.neg_mem (Q.smul_mem _ (Submodule.mem_inf.1 hm).2))
    (by rw [norm_neg, hn1])
  refine ⟨(v - u) / 2, (u + v) / 2, (norm_velocity_eq_one_iff ha hb ha1 hb1 _ _).2 ?_⟩
  have e1 : (u + v) / 2 - (v - u) / 2 = u := by ring
  have e2 : (u + v) / 2 + (v - u) / 2 = v := by ring
  rw [e1, e2, hu, hv, neg_neg]

/-! ### The circle -/

/-- The circle `R e^(iu/R)` in the plane `ℂ`. -/
noncomputable def circleCurve (R u : ℝ) : ℂ := R * Complex.exp ((u / R : ℝ) * Complex.I)

theorem hasDerivAt_circleCurve {R : ℝ} (hR : R ≠ 0) (u : ℝ) :
    HasDerivAt (circleCurve R) (Complex.I * Complex.exp ((u / R : ℝ) * Complex.I)) u := by
  have h := ((((hasDerivAt_id u).div_const R).ofReal_comp).mul_const Complex.I).cexp.const_mul
    (R : ℂ)
  refine h.congr_deriv ?_
  have : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR
  simp only [id_eq, Complex.ofReal_div, Complex.ofReal_one]
  field_simp

theorem norm_deriv_circleCurve {R : ℝ} (hR : R ≠ 0) (u : ℝ) : ‖deriv (circleCurve R) u‖ = 1 := by
  rw [(hasDerivAt_circleCurve hR u).deriv, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_exp_ofReal_mul_I]

theorem contDiff_circleCurve (R : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (circleCurve R) :=
  contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp (contDiff_id.div_const R)).mul
    contDiff_const).cexp)

/-- **The circular loop** is `R cos(t/R) e^(iσ/R)`: its radius oscillates and vanishes at
`t = π R/2`, when the loop collapses to a point. -/
theorem circle_leftRight (R t σ : ℝ) :
    leftRight (circleCurve R) (circleCurve R) t σ = (cos (t / R) : ℂ) * circleCurve R σ := by
  have h1 : (((σ - t) / R : ℝ) : ℂ) * Complex.I
      = ((σ / R : ℝ) : ℂ) * Complex.I + -((t / R : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h2 : (((σ + t) / R : ℝ) : ℂ) * Complex.I
      = ((σ / R : ℝ) : ℂ) * Complex.I + ((t / R : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [leftRight, circleCurve, circleCurve, circleCurve, h1, h2, Complex.exp_add, Complex.exp_add,
    Complex.real_smul, Complex.ofReal_cos, Complex.cos]
  push_cast
  ring

/-- The circular loop is a motion of a string. -/
theorem isStringMotion_circle {R : ℝ} (hR : R ≠ 0) :
    IsStringMotion (leftRight (circleCurve R) (circleCurve R)) :=
  isStringMotion_leftRight (contDiff_circleCurve R) (contDiff_circleCurve R)
    (norm_deriv_circleCurve hR) (norm_deriv_circleCurve hR)

/-- The circle has the period `2πR` in its parameter. -/
theorem circleCurve_periodic {R : ℝ} (hR : R ≠ 0) :
    Function.Periodic (circleCurve R) (2 * π * R) := by
  intro u
  have h : (((u + 2 * π * R) / R : ℝ) : ℂ) * Complex.I
      = ((u / R : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I := by
    have : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR
    push_cast
    field_simp
  rw [circleCurve, circleCurve, h, Complex.exp_periodic]

end PhysicsMath.Relativity.CosmicStrings

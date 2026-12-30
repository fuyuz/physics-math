module

public import PhysicsMath.Astrophysics.RadiativeTransfer.PlaneAtmosphere

/-!
# The operator `Λ` of a plane atmosphere

The mean intensity `ΛS = ½∫₀¹ (I(τ, μ) + I(τ, -μ)) dμ` of a source function `S` in a plane
atmosphere (`PlaneAtmosphere.lean`). `Λ` is linear and monotone, and on `1` and `τ` it is given by
the integral exponential functions `E_n`.

## Physical assumptions
- The equation of transfer `μ ∂I/∂τ = I - S` with an isotropic source function and no light from
  outside is an input that describes the system.

## Main results
- `lambdaOp_const`, `lambdaOp_id`: `Λ1 = 1 - E₂/2`, `Λτ = τ + E₃/2`
- `lambdaOp_mono`: `Λ` is monotone; `abs_lambdaOp_le`
- `lambdaOp_eq_integral_intensity`: `ΛS = ½∫_{-1}^1 I dμ`

## References
- K. Schwarzschild, *Über das Gleichgewicht der Sonnenatmosphäre*, Nachr. Ges. Wiss. Göttingen,
  Math.-Phys. Kl., 41 (1906)
- E. A. Milne, *Radiative Equilibrium in the Outer Layers of a Star*, Mon. Not. R. Astron. Soc.
  81, 361 (1921)
-/

@[expose] public section

open Real MeasureTheory Set PhysicsMath.Mathematics
open scoped Interval

namespace PhysicsMath.Astrophysics.RadiativeTransfer

variable {S T : ℝ → ℝ} {a b a' b' τ μ : ℝ}


theorem outward_add_mono (h : SourceGrowth S a b) (h' : SourceGrowth T a' b') (hτ : 0 ≤ τ)
    (hμ : μ ∈ Icc (0 : ℝ) 1) :
    outward (fun t => S t + T t) τ μ = outward S τ μ + outward T τ μ := by
  simp only [outward, add_mul]
  exact integral_add (integrableOn_outward h hτ hμ) (integrableOn_outward h' hτ hμ)

theorem inward_add (h : Continuous S) (h' : Continuous T) (τ μ : ℝ) :
    inward (fun t => S t + T t) τ μ = inward S τ μ + inward T τ μ := by
  simp only [inward, add_mul]
  exact intervalIntegral.integral_add
    (((h.comp (by fun_prop)).mul
      (by fun_prop : Continuous fun s : ℝ => exp (-s))).intervalIntegrable
      _ _)
    (((h'.comp (by fun_prop)).mul
      (by fun_prop : Continuous fun s : ℝ => exp (-s))).intervalIntegrable
      _ _)

theorem outward_const_mul (c : ℝ) (S : ℝ → ℝ) (τ μ : ℝ) :
    outward (fun t => c * S t) τ μ = c * outward S τ μ := by
  simp only [outward, mul_assoc, integral_const_mul]

theorem inward_const_mul (c : ℝ) (S : ℝ → ℝ) (τ μ : ℝ) :
    inward (fun t => c * S t) τ μ = c * inward S τ μ := by
  simp only [inward, mul_assoc, intervalIntegral.integral_const_mul]

theorem lambdaOp_add (h : SourceGrowth S a b) (h' : SourceGrowth T a' b') (hτ : 0 ≤ τ) :
    lambdaOp (fun t => S t + T t) τ = lambdaOp S τ + lambdaOp T τ := by
  have e : ∫ μ in (0 : ℝ)..1, (outward (fun t => S t + T t) τ μ + inward (fun t => S t + T t) τ μ)
      = (∫ μ in (0 : ℝ)..1, (outward S τ μ + inward S τ μ))
        + ∫ μ in (0 : ℝ)..1, (outward T τ μ + inward T τ μ) := by
    rw [← intervalIntegral.integral_add
      ((intervalIntegrable_outward h hτ).add (intervalIntegrable_inward h hτ))
      ((intervalIntegrable_outward h' hτ).add (intervalIntegrable_inward h' hτ))]
    refine intervalIntegral.integral_congr fun μ hμ => ?_
    rw [uIcc_of_le zero_le_one] at hμ
    simp only [outward_add_mono h h' hτ hμ, inward_add h.continuous h'.continuous]
    ring
  simp only [lambdaOp, e, add_div]

theorem lambdaOp_const_mul (c : ℝ) (S : ℝ → ℝ) (τ : ℝ) :
    lambdaOp (fun t => c * S t) τ = c * lambdaOp S τ := by
  simp only [lambdaOp, outward_const_mul, inward_const_mul, ← mul_add,
    intervalIntegral.integral_const_mul, mul_div_assoc]

theorem lambdaOp_sub (h : SourceGrowth S a b) (h' : SourceGrowth T a' b') (hτ : 0 ≤ τ) :
    lambdaOp (fun t => S t - T t) τ = lambdaOp S τ - lambdaOp T τ := by
  have e : (fun t => S t - T t) = fun t => S t + -1 * T t := by
    funext t
    ring
  rw [e, lambdaOp_add h (h'.const_mul (-1)) hτ, lambdaOp_const_mul]
  ring

/-- `Λ` is monotone. -/
theorem lambdaOp_mono (h : SourceGrowth S a b) (h' : SourceGrowth T a' b') (hτ : 0 ≤ τ)
    (hST : ∀ t, 0 ≤ t → S t ≤ T t) : lambdaOp S τ ≤ lambdaOp T τ := by
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((intervalIntegrable_outward h hτ).add (intervalIntegrable_inward h hτ))
    ((intervalIntegrable_outward h' hτ).add (intervalIntegrable_inward h' hτ)) fun μ hμ => ?_
  have hμ' := Ioo_subset_Icc_self hμ
  refine add_le_add ?_ ?_
  · refine setIntegral_mono_on (integrableOn_outward h hτ hμ') (integrableOn_outward h' hτ hμ')
      measurableSet_Ioi fun s hs => ?_
    exact mul_le_mul_of_nonneg_right
      (hST _ (add_nonneg hτ (mul_nonneg hμ.1.le (le_of_lt hs)))) (exp_pos _).le
  · refine intervalIntegral.integral_mono_on (div_nonneg hτ hμ.1.le)
      (((h.continuous.comp (by fun_prop)).mul
        (by fun_prop : Continuous fun s : ℝ => exp (-s))).intervalIntegrable _ _)
      (((h'.continuous.comp (by fun_prop)).mul
        (by fun_prop : Continuous fun s : ℝ => exp (-s))).intervalIntegrable _ _) fun s hs => ?_
    refine mul_le_mul_of_nonneg_right (hST _ (sub_nonneg.2 ?_)) (exp_pos _).le
    rw [mul_comm]
    exact (le_div_iff₀ hμ.1).1 hs.2

theorem outward_const (c τ μ : ℝ) : outward (fun _ => c) τ μ = c := by
  rw [outward, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

theorem inward_const (c τ μ : ℝ) : inward (fun _ => c) τ μ = c * (1 - exp (-(τ / μ))) := by
  rw [inward, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg
    fun s => exp s, integral_exp, neg_zero, exp_zero]

theorem outward_id (τ μ : ℝ) : outward (fun t => t) τ μ = τ + μ :=
  integral_majorant τ μ

theorem inward_id (hμ : 0 < μ) (τ : ℝ) :
    inward (fun t => t) τ μ = τ - μ + μ * exp (-(τ / μ)) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s => -(τ - μ * s - μ) * exp (-s)) ((τ - μ * s) * exp (-s)) s :=
    fun s => by
      have h := ((((hasDerivAt_id s).const_mul μ).const_sub τ).sub_const μ).neg.mul
        (hasDerivAt_neg s).exp
      refine h.congr_deriv ?_
      simp only [Pi.neg_apply, id_eq]
      ring
  have hc : Continuous fun s : ℝ => (τ - μ * s) * exp (-s) := by fun_prop
  rw [inward, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable _ _), mul_div_cancel₀ _ hμ.ne', mul_zero, sub_zero, neg_zero, exp_zero]
  ring

theorem intervalIntegrable_exp_neg_div (hτ : 0 ≤ τ) :
    IntervalIntegrable (fun μ : ℝ => exp (-(τ / μ))) volume 0 1 := by
  simpa [neg_div] using intervalIntegrable_pow_mul_exp_neg_div 0 hτ

theorem integral_exp_neg_div (τ : ℝ) :
    ∫ μ in (0 : ℝ)..1, exp (-(τ / μ)) = integralExpE 2 τ := by
  simp [integralExpE, neg_div]

theorem integral_mul_exp_neg_div (τ : ℝ) :
    ∫ μ in (0 : ℝ)..1, μ * exp (-(τ / μ)) = integralExpE 3 τ := by
  simp [integralExpE, neg_div]

/-- `Λ1 = 1 - E₂/2`. -/
theorem lambdaOp_const (c : ℝ) (hτ : 0 ≤ τ) :
    lambdaOp (fun _ => c) τ = c * (1 - integralExpE 2 τ / 2) := by
  have e : ∀ μ : ℝ, c + c * (1 - exp (-(τ / μ))) = 2 * c - c * exp (-(τ / μ)) := fun μ => by ring
  simp only [lambdaOp, outward_const, inward_const, e]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((intervalIntegrable_exp_neg_div hτ).const_mul c), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_exp_neg_div]
  simp only [sub_zero, smul_eq_mul, one_mul]
  ring

/-- `Λτ = τ + E₃/2`. -/
theorem lambdaOp_id (hτ : 0 ≤ τ) : lambdaOp (fun t => t) τ = τ + integralExpE 3 τ / 2 := by
  have h3 : IntervalIntegrable (fun μ : ℝ => μ * exp (-(τ / μ))) volume 0 1 := by
    simpa [neg_div] using intervalIntegrable_pow_mul_exp_neg_div 1 hτ
  have e : ∫ μ in (0 : ℝ)..1, (outward (fun t => t) τ μ + inward (fun t => t) τ μ)
      = ∫ μ in (0 : ℝ)..1, (2 * τ + μ * exp (-(τ / μ))) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun μ hμ => ?_)
    rw [uIoc_of_le zero_le_one] at hμ
    rw [outward_id, inward_id hμ.1]
    ring
  rw [lambdaOp, e, intervalIntegral.integral_add intervalIntegrable_const h3,
    intervalIntegral.integral_const, integral_mul_exp_neg_div]
  simp only [sub_zero, smul_eq_mul, one_mul]
  ring

theorem lambdaOp_id_add (h : SourceGrowth S a b) (hτ : 0 ≤ τ) :
    lambdaOp (fun t => t + S t) τ = τ + integralExpE 3 τ / 2 + lambdaOp S τ := by
  rw [lambdaOp_add sourceGrowth_id h hτ, lambdaOp_id hτ]

/-- `|ΛS| ≤ M` for a source function with `|S| ≤ M`. -/
theorem abs_lambdaOp_le {M : ℝ} (h : SourceGrowth S M 0) (hτ : 0 ≤ τ) : |lambdaOp S τ| ≤ M := by
  have hM : 0 ≤ M := h.a_nonneg
  have h2 : ‖∫ μ in (0 : ℝ)..1, (outward S τ μ + inward S τ μ)‖ ≤ 2 * M * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun μ hμ => ?_
    rw [uIoc_of_le zero_le_one] at hμ
    have h1 := abs_outward_le h hτ (Ioc_subset_Icc_self hμ)
    have h3 := abs_inward_le' h hτ hμ.1
    rw [Real.norm_eq_abs]
    linarith [abs_add_le (outward S τ μ) (inward S τ μ)]
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h2
  rw [lambdaOp, abs_div, abs_two, div_le_iff₀ two_pos]
  linarith

/-- The mean intensity is the average of the intensity over all directions,
`ΛS = ½∫_{-1}^1 I dμ`. -/
theorem lambdaOp_eq_integral_intensity (h : SourceGrowth S a b) (hτ : 0 ≤ τ) :
    lambdaOp S τ = (∫ μ in (-1 : ℝ)..1, intensity S τ μ) / 2 := by
  have h1 : EqOn (intensity S τ) (outward S τ) (Ι (0 : ℝ) 1) := fun μ hμ => by
    rw [uIoc_of_le zero_le_one] at hμ
    rw [intensity, ite_eq_left hμ.1]
  have h2 : ∀ᵐ μ : ℝ, μ ∈ Ι (0 : ℝ) 1 → intensity S τ (-μ) = inward S τ μ :=
    ae_of_all _ fun μ hμ => by
      rw [uIoc_of_le zero_le_one] at hμ
      rw [intensity, ite_eq_right (not_lt.2 (neg_nonpos.2 hμ.1.le)),
        ite_eq_left (neg_lt_zero.2 hμ.1),
        neg_neg]
  have i1 : IntervalIntegrable (intensity S τ) volume 0 1 :=
    (intervalIntegrable_outward h hτ).congr h1.symm
  have i2 : IntervalIntegrable (fun μ => intensity S τ (-μ)) volume 0 1 :=
    (intervalIntegrable_inward h hτ).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 (h2.mono fun μ hμ hm => (hμ hm).symm))
  have i3 : IntervalIntegrable (intensity S τ) volume (-1) 0 := by
    have := (IntervalIntegrable.iff_comp_neg (by simp)).1 i2
    simpa using this.symm
  rw [lambdaOp, ← intervalIntegral.integral_add_adjacent_intervals i3 i1,
    intervalIntegral.integral_add (intervalIntegrable_outward h hτ)
      (intervalIntegrable_inward h hτ)]
  have e1 : ∫ μ in (0 : ℝ)..1, intensity S τ μ = ∫ μ in (0 : ℝ)..1, outward S τ μ :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun μ hμ => h1 hμ)
  have e2 : ∫ μ in (-1 : ℝ)..0, intensity S τ μ = ∫ μ in (0 : ℝ)..1, inward S τ μ := by
    rw [← intervalIntegral.integral_congr_ae h2,
      intervalIntegral.integral_comp_neg fun μ => intensity S τ μ, neg_zero]
  rw [e1, e2, add_comm]

end PhysicsMath.Astrophysics.RadiativeTransfer

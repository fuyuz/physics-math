module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.IntegralExponentials

/-!
# A plane atmosphere

A plane atmosphere fills the half space below a surface. The optical depth `τ ≥ 0` is measured
inwards, `μ ∈ [-1, 1]` is the cosine of the angle of a ray with the outward normal, so that `μ > 0`
is light on its way out. The intensity obeys the equation of transfer `μ ∂I/∂τ = I - S`, where the
source function `S(τ)` does not depend on the direction, and no light falls on the surface.

The intensities that belong to a source function `S` are, without any singularity at `μ = 0`,
`outward S τ μ = ∫₀^∞ S(τ + μs) e^{-s} ds` (the intensity `I(τ, μ)`) and
`inward S τ μ = ∫₀^{τ/μ} S(τ - μs) e^{-s} ds` (the intensity `I(τ, -μ)`), for `0 < μ ≤ 1`. The
mean intensity is `J = ½∫_{-1}^1 I dμ = ΛS`.

## Physical assumptions
- The **equation of transfer** `μ ∂I/∂τ = I - S` with an isotropic source function and no light
  from outside is an input that describes the system.

## Main definitions
- `outward`, `inward`, `intensity`, `lambdaOp` (the operator `Λ`, studied in
  `LambdaOperator.lean`)
- `SourceGrowth S a b`: `S` is continuous and `|S τ| ≤ a + bτ` for `τ ≥ 0`

## Main results
- `hasDerivAt_intensity`: the intensity solves the equation of transfer, `inward_zero`
- `eq_outward_of_hasDerivAt`, `eq_inward_of_hasDerivAt`: they are the only such solutions that
  grow more slowly than `e^{τ/μ}`

## References
- K. Schwarzschild, *Über das Gleichgewicht der Sonnenatmosphäre*, Nachr. Ges. Wiss. Göttingen,
  Math.-Phys. Kl., 41 (1906)
- E. A. Milne, *Radiative Equilibrium in the Outer Layers of a Star*, Mon. Not. R. Astron. Soc.
  81, 361 (1921)
-/

@[expose] public section

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology Interval

namespace PhysicsMath.Astrophysics.RadiativeTransfer

/-- The intensity `I(τ, μ)` of the light on its way out, `∫₀^∞ S(τ + μs) e^{-s} ds`. -/
noncomputable def outward (S : ℝ → ℝ) (τ μ : ℝ) : ℝ := ∫ s in Ioi 0, S (τ + μ * s) * exp (-s)

/-- The intensity `I(τ, -μ)` of the light on its way in, `∫₀^{τ/μ} S(τ - μs) e^{-s} ds`. -/
noncomputable def inward (S : ℝ → ℝ) (τ μ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..τ / μ, S (τ - μ * s) * exp (-s)

/-- The **mean intensity** `ΛS(τ) = ½∫₀¹ (I(τ, μ) + I(τ, -μ)) dμ` of the source function `S`. -/
noncomputable def lambdaOp (S : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (∫ μ in (0 : ℝ)..1, (outward S τ μ + inward S τ μ)) / 2

/-- The intensity in the direction `μ ∈ [-1, 1]`; at `μ = 0` it is the source function. -/
noncomputable def intensity (S : ℝ → ℝ) (τ μ : ℝ) : ℝ :=
  if 0 < μ then outward S τ μ else if μ < 0 then inward S τ (-μ) else S τ

/-- A continuous source function that grows at most linearly into the depth. -/
structure SourceGrowth (S : ℝ → ℝ) (a b : ℝ) : Prop where
  continuous : Continuous S
  bound : ∀ t, 0 ≤ t → |S t| ≤ a + b * t

variable {S T : ℝ → ℝ} {a b a' b' τ μ : ℝ}

namespace SourceGrowth

theorem a_nonneg (h : SourceGrowth S a b) : 0 ≤ a := by
  simpa using (abs_nonneg _).trans (h.bound 0 le_rfl)

theorem b_nonneg (h : SourceGrowth S a b) : 0 ≤ b := by
  by_contra hb
  rw [not_le] at hb
  have ha := h.a_nonneg
  have hnb : 0 < -b := neg_pos.2 hb
  have ht : 0 ≤ (a + 1) / -b := by positivity
  have h1 : b * ((a + 1) / -b) = -(a + 1) := by
    have := hb.ne
    field_simp
  linarith [(abs_nonneg _).trans (h.bound _ ht)]

theorem add (h : SourceGrowth S a b) (h' : SourceGrowth T a' b') :
    SourceGrowth (fun t => S t + T t) (a + a') (b + b') :=
  ⟨h.continuous.add h'.continuous, fun t ht => (abs_add_le _ _).trans
    ((add_le_add (h.bound t ht) (h'.bound t ht)).trans_eq (by ring))⟩

theorem const_mul (h : SourceGrowth S a b) (c : ℝ) :
    SourceGrowth (fun t => c * S t) (|c| * a) (|c| * b) :=
  ⟨continuous_const.mul h.continuous, fun t ht => by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (h.bound t ht) (abs_nonneg c)).trans_eq (by ring)⟩

theorem sub (h : SourceGrowth S a b) (h' : SourceGrowth T a' b') :
    SourceGrowth (fun t => S t - T t) (a + a') (b + b') :=
  ⟨h.continuous.sub h'.continuous, fun t ht => (abs_sub _ _).trans
    ((add_le_add (h.bound t ht) (h'.bound t ht)).trans_eq (by ring))⟩

end SourceGrowth

theorem sourceGrowth_const (c : ℝ) : SourceGrowth (fun _ => c) |c| 0 :=
  ⟨continuous_const, fun t _ => by simp⟩

theorem sourceGrowth_id : SourceGrowth (fun t => t) 0 1 :=
  ⟨continuous_id, fun t ht => by simp [abs_of_nonneg ht]⟩

/-! ### Elementary integrals -/

theorem integrableOn_exp_neg' : IntegrableOn (fun s : ℝ => exp (-s)) (Ioi 0) :=
  (exp_neg_integrableOn_Ioi 0 one_pos).congr_fun (fun s _ => by simp) measurableSet_Ioi

theorem integrableOn_mul_exp_neg : IntegrableOn (fun s : ℝ => s * exp (-s)) (Ioi 0) := by
  refine (Real.GammaIntegral_convergent two_pos).congr_fun (fun s _ => ?_) measurableSet_Ioi
  norm_num [mul_comm]

theorem integral_mul_exp_neg_Ioi : ∫ s in Ioi (0 : ℝ), s * exp (-s) = 1 := by
  have h := (Real.Gamma_eq_integral two_pos).symm
  rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
    Nat.factorial_one, Nat.cast_one] at h
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_) h
  norm_num [mul_comm]

/-- The integrable majorant of the integrand of `outward`. -/
theorem integrableOn_majorant (a b : ℝ) :
    IntegrableOn (fun s : ℝ => (a + b * s) * exp (-s)) (Ioi 0) := by
  refine ((integrableOn_exp_neg'.const_mul a).add (integrableOn_mul_exp_neg.const_mul b)).congr
    (ae_of_all _ fun s => ?_)
  simp only [Pi.add_apply]
  ring

theorem integral_majorant (a b : ℝ) : ∫ s in Ioi (0 : ℝ), (a + b * s) * exp (-s) = a + b := by
  have e : ∀ s : ℝ, (a + b * s) * exp (-s) = a * exp (-s) + b * (s * exp (-s)) := fun s => by ring
  simp only [e]
  rw [integral_add (integrableOn_exp_neg'.const_mul a) (integrableOn_mul_exp_neg.const_mul b),
    integral_const_mul, integral_const_mul, integral_exp_neg_Ioi_zero, integral_mul_exp_neg_Ioi,
    mul_one, mul_one]

/-! ### The two intensities -/

theorem norm_outward_integrand_le (h : SourceGrowth S a b) (hτ : 0 ≤ τ) (hμ : μ ∈ Icc (0 : ℝ) 1)
    {s : ℝ} (hs : 0 ≤ s) : ‖S (τ + μ * s) * exp (-s)‖ ≤ (a + b * τ + b * s) * exp (-s) := by
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  have hμs : μ * s ≤ s := mul_le_of_le_one_left hs hμ.2
  have := mul_le_mul_of_nonneg_left hμs h.b_nonneg
  linarith [h.bound _ (add_nonneg hτ (mul_nonneg hμ.1 hs)), mul_add b τ (μ * s)]

theorem integrableOn_outward (h : SourceGrowth S a b) (hτ : 0 ≤ τ) (hμ : μ ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun s => S (τ + μ * s) * exp (-s)) (Ioi 0) := by
  have hc : Continuous fun s => S (τ + μ * s) * exp (-s) :=
    (h.continuous.comp (by fun_prop)).mul (by fun_prop)
  exact (integrableOn_majorant (a + b * τ) b).mono' hc.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
      norm_outward_integrand_le h hτ hμ (le_of_lt hs))

theorem abs_outward_le (h : SourceGrowth S a b) (hτ : 0 ≤ τ) (hμ : μ ∈ Icc (0 : ℝ) 1) :
    |outward S τ μ| ≤ a + b * τ + b := by
  rw [← integral_majorant (a + b * τ) b, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (integrableOn_majorant _ _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
      norm_outward_integrand_le h hτ hμ (le_of_lt hs))

theorem continuousOn_outward (h : SourceGrowth S a b) (hτ : 0 ≤ τ) :
    ContinuousOn (outward S τ) (Icc 0 1) := by
  refine continuousOn_of_dominated (bound := fun s => (a + b * τ + b * s) * exp (-s))
    (fun μ _ => ?_) (fun μ hμ => ?_) (integrableOn_majorant _ _) (ae_of_all _ fun s => ?_)
  · exact ((h.continuous.comp (by fun_prop)).mul (by fun_prop :
      Continuous fun s : ℝ => exp (-s))).aestronglyMeasurable
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
      norm_outward_integrand_le h hτ hμ (le_of_lt hs)
  · exact ((h.continuous.comp (by fun_prop)).mul continuous_const).continuousOn

theorem abs_inward_le (h : SourceGrowth S a b) (hτ : 0 ≤ τ) (hμ : 0 < μ) :
    |inward S τ μ| ≤ (a + b * τ) * (1 - exp (-(τ / μ))) := by
  have hx : 0 ≤ τ / μ := div_nonneg hτ hμ.le
  have e : ∫ s in (0 : ℝ)..τ / μ, (a + b * τ) * exp (-s) = (a + b * τ) * (1 - exp (-(τ / μ))) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg fun s => exp s,
      integral_exp, neg_zero, exp_zero]
  rw [← e, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hx (ae_of_all _ fun s hs => ?_)
    ((by fun_prop : Continuous fun s : ℝ => (a + b * τ) * exp (-s)).intervalIntegrable _ _)
  have hμs : μ * s ≤ τ := by
    rw [mul_comm]
    exact (le_div_iff₀ hμ).1 hs.2
  have h0 : 0 ≤ μ * s := mul_nonneg hμ.le hs.1.le
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  have := mul_le_mul_of_nonneg_left (show τ - μ * s ≤ τ by linarith) h.b_nonneg
  linarith [h.bound _ (sub_nonneg.2 hμs)]

theorem abs_inward_le' (h : SourceGrowth S a b) (hτ : 0 ≤ τ) (hμ : 0 < μ) :
    |inward S τ μ| ≤ a + b * τ :=
  (abs_inward_le h hτ hμ).trans (mul_le_of_le_one_right
    (add_nonneg h.a_nonneg (mul_nonneg h.b_nonneg hτ)) (sub_le_self _ (exp_pos _).le))

theorem continuousOn_inward (h : Continuous S) (τ : ℝ) : ContinuousOn (inward S τ) (Ioc 0 1) := by
  have hf : Continuous (Function.uncurry fun μ s : ℝ => S (τ - μ * s) * exp (-s)) :=
    (h.comp (by fun_prop)).mul (by fun_prop)
  have hg := intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
    (a₀ := (0 : ℝ)) hf
  have hp : ContinuousOn (fun μ : ℝ => (μ, τ / μ)) (Ioc 0 1) :=
    continuousOn_id.prodMk (continuousOn_const.div continuousOn_id fun μ hμ => hμ.1.ne')
  exact hg.comp_continuousOn hp

@[simp]
theorem inward_zero (S : ℝ → ℝ) (μ : ℝ) : inward S 0 μ = 0 := by
  rw [inward, zero_div, intervalIntegral.integral_same]

theorem intervalIntegrable_of_continuousOn_Ioc {f : ℝ → ℝ} {C : ℝ}
    (hf : ContinuousOn f (Ioc 0 1)) (hb : ∀ μ ∈ Ioc (0 : ℝ) 1, |f μ| ≤ C) :
    IntervalIntegrable f volume 0 1 := by
  refine (intervalIntegrable_const (c := C)).mono_fun' ?_ ?_
  · rw [uIoc_of_le zero_le_one]
    exact hf.aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le zero_le_one]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun μ hμ => by
      dsimp only
      rw [Real.norm_eq_abs]
      exact hb μ hμ

theorem intervalIntegrable_outward (h : SourceGrowth S a b) (hτ : 0 ≤ τ) :
    IntervalIntegrable (outward S τ) volume 0 1 :=
  intervalIntegrable_of_continuousOn_Ioc ((continuousOn_outward h hτ).mono Ioc_subset_Icc_self)
    fun _ hμ => abs_outward_le h hτ (Ioc_subset_Icc_self hμ)

theorem intervalIntegrable_inward (h : SourceGrowth S a b) (hτ : 0 ≤ τ) :
    IntervalIntegrable (inward S τ) volume 0 1 :=
  intervalIntegrable_of_continuousOn_Ioc (continuousOn_inward h.continuous τ)
    fun _ hμ => abs_inward_le' h hτ hμ.1

/-! ### The equation of transfer -/

theorem integrableOn_mul_exp_neg_div (h : SourceGrowth S a b) (hμ : 0 < μ) (τ : ℝ) :
    IntegrableOn (fun t => S t * exp (-t / μ)) (Ioi τ) := by
  have hc : Continuous fun t => S t * exp (-t / μ) := h.continuous.mul (by fun_prop)
  have h0 : IntegrableOn (fun t => S t * exp (-t / μ)) (Ioi 0) := by
    have h2 : IntegrableOn (fun x => (a + b * μ * (μ⁻¹ * x)) * exp (-(μ⁻¹ * x))) (Ioi 0) := by
      have := (integrableOn_Ioi_comp_mul_left_iff (fun s => (a + b * μ * s) * exp (-s)) 0
        (inv_pos.2 hμ)).2 (by
          rw [mul_zero]
          exact integrableOn_majorant _ _)
      exact this
    refine h2.mono' hc.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
    have e1 : -t / μ = -(μ⁻¹ * t) := by ring
    have e2 : b * μ * (μ⁻¹ * t) = b * t := by
      have := hμ.ne'
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (h.bound t (le_of_lt ht)) (exp_pos _).le
  rcases le_total 0 τ with hτ | hτ
  · exact h0.mono_set (Ioi_subset_Ioi hτ)
  · rw [← Ioc_union_Ioi_eq_Ioi hτ]
    exact (hc.integrableOn_Ioc).union h0

/-- `I(τ, μ) = μ⁻¹ e^{τ/μ} ∫_τ^∞ S(t) e^{-t/μ} dt`. -/
theorem outward_eq (hμ : 0 < μ) (S : ℝ → ℝ) (τ : ℝ) :
    outward S τ μ = μ⁻¹ * exp (τ / μ) * ∫ t in Ioi τ, S t * exp (-t / μ) := by
  set g : ℝ → ℝ := fun t => S t * exp (-t / μ) with hg
  have e : ∀ s : ℝ, S (τ + μ * s) * exp (-s) = exp (τ / μ) * g (μ * s + τ) := fun s => by
    have e1 : -s = τ / μ + -(μ * s + τ) / μ := by
      have := hμ.ne'
      field_simp
      ring
    rw [hg]
    dsimp only
    rw [e1, exp_add, add_comm (μ * s)]
    ring
  rw [outward]
  simp only [e]
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun x => g (x + τ)) 0 hμ, mul_zero,
    smul_eq_mul]
  have e2 : ∫ x in Ioi (0 : ℝ), g (x + τ) = ∫ t in Ioi τ, g t := by
    have h := (measurePreserving_add_right volume τ).setIntegral_preimage_emb
      (measurableEmbedding_addRight τ) g (Ioi τ)
    simpa [preimage_add_const_Ioi] using h
  rw [e2]
  ring

/-- `I(τ, -μ) = μ⁻¹ e^{-τ/μ} ∫₀^τ S(t) e^{t/μ} dt`. -/
theorem inward_eq (hμ : 0 < μ) (S : ℝ → ℝ) (τ : ℝ) :
    inward S τ μ = μ⁻¹ * exp (-τ / μ) * ∫ t in (0 : ℝ)..τ, S t * exp (t / μ) := by
  set g : ℝ → ℝ := fun t => S t * exp (t / μ) with hg
  have e : ∀ s : ℝ, S (τ - μ * s) * exp (-s) = exp (-τ / μ) * g (τ - μ * s) := fun s => by
    have e1 : -s = -τ / μ + (τ - μ * s) / μ := by
      have := hμ.ne'
      field_simp
      ring
    rw [hg]
    dsimp only
    rw [e1, exp_add]
    ring
  rw [inward]
  simp only [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_mul g hμ.ne',
    mul_zero, sub_zero, mul_div_cancel₀ _ hμ.ne', sub_self, smul_eq_mul]
  ring

theorem hasDerivAt_outward (h : SourceGrowth S a b) (hμ : 0 < μ) (τ : ℝ) :
    HasDerivAt (fun τ => outward S τ μ) ((outward S τ μ - S τ) / μ) τ := by
  set g : ℝ → ℝ := fun t => S t * exp (-t / μ) with hg
  have hc : Continuous g := h.continuous.mul (by fun_prop)
  have e : (fun τ => outward S τ μ)
      = fun τ => μ⁻¹ * exp (τ / μ) * ((∫ t in Ioi 0, g t) - ∫ t in (0 : ℝ)..τ, g t) := by
    funext x
    rw [outward_eq hμ, ← intervalIntegral.integral_Ioi_sub_Ioi'
      (integrableOn_mul_exp_neg_div h hμ 0) (integrableOn_mul_exp_neg_div h hμ x), sub_sub_cancel]
  have hx : outward S τ μ
      = μ⁻¹ * exp (τ / μ) * ((∫ t in Ioi 0, g t) - ∫ t in (0 : ℝ)..τ, g t) := congrFun e τ
  have hd := ((((hasDerivAt_id τ).div_const μ).exp.const_mul μ⁻¹).mul
    ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 τ)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_sub (∫ t in Ioi 0, g t)))
  rw [e]
  refine hd.congr_deriv ?_
  have h1 : exp (τ / μ) * exp (-τ / μ) = 1 := by
    rw [← exp_add, neg_div, add_neg_cancel, exp_zero]
  have hgτ : g τ = S τ * exp (-τ / μ) := rfl
  simp only [id_eq, hgτ, hx]
  linear_combination -(μ⁻¹ * S τ) * h1

theorem hasDerivAt_inward (h : Continuous S) (hμ : 0 < μ) (τ : ℝ) :
    HasDerivAt (fun τ => inward S τ μ) ((S τ - inward S τ μ) / μ) τ := by
  set g : ℝ → ℝ := fun t => S t * exp (t / μ) with hg
  have hc : Continuous g := h.mul (by fun_prop)
  have e : (fun τ => inward S τ μ)
      = fun τ => μ⁻¹ * exp (-τ / μ) * ∫ t in (0 : ℝ)..τ, g t := funext (inward_eq hμ S)
  have hd := ((((hasDerivAt_neg τ).div_const μ).exp.const_mul μ⁻¹).mul
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 τ)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt))
  rw [e]
  refine hd.congr_deriv ?_
  have h1 : exp (-τ / μ) * exp (τ / μ) = 1 := by
    rw [← exp_add, neg_div, neg_add_cancel, exp_zero]
  have hgτ : g τ = S τ * exp (τ / μ) := rfl
  rw [congrFun e τ, hgτ]
  linear_combination μ⁻¹ * S τ * h1

/-- **The intensity solves the equation of transfer** `μ ∂I/∂τ = I - S` in every direction. -/
theorem hasDerivAt_intensity (h : SourceGrowth S a b) (μ τ : ℝ) :
    ∃ d, (μ ≠ 0 → HasDerivAt (fun τ => intensity S τ μ) d τ) ∧ μ * d = intensity S τ μ - S τ := by
  rcases lt_trichotomy μ 0 with hμ | rfl | hμ
  · have hμ' : 0 < -μ := neg_pos.2 hμ
    have e : (fun τ => intensity S τ μ) = fun τ => inward S τ (-μ) := by
      funext x
      rw [intensity, ite_eq_right hμ.not_gt, ite_eq_left hμ]
    refine ⟨(S τ - inward S τ (-μ)) / -μ, fun _ => ?_, ?_⟩
    · rw [e]
      exact hasDerivAt_inward h.continuous hμ' τ
    · rw [congrFun e τ]
      have := hμ.ne
      field_simp
      ring
  · exact ⟨0, fun h0 => absurd rfl h0, by simp [intensity]⟩
  · have e : (fun τ => intensity S τ μ) = fun τ => outward S τ μ := by
      funext x
      rw [intensity, ite_eq_left hμ]
    refine ⟨(outward S τ μ - S τ) / μ, fun _ => ?_, ?_⟩
    · rw [e]
      exact hasDerivAt_outward h hμ τ
    · rw [congrFun e τ, mul_div_cancel₀ _ hμ.ne']

/-! ### Uniqueness -/

/-- A solution of `μ D' = D` for `τ ≥ 0` is a multiple of `e^{τ/μ}`. -/
theorem mul_exp_neg_div_eq_of_hasDerivAt {D : ℝ → ℝ} (hμ : μ ≠ 0)
    (hD : ∀ τ, 0 ≤ τ → HasDerivAt D (D τ / μ) τ) (hτ : 0 ≤ τ) : D τ * exp (-τ / μ) = D 0 := by
  have hd : ∀ x, 0 ≤ x → HasDerivAt (fun x => D x * exp (-x / μ)) 0 x := fun x hx =>
    ((hD x hx).mul ((hasDerivAt_neg x).div_const μ).exp).congr_deriv (by
      field_simp
      ring)
  have h := constant_of_has_deriv_right_zero (a := 0) (b := τ)
    (f := fun x => D x * exp (-x / μ))
    (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hd x hx.1).hasDerivWithinAt) τ ⟨hτ, le_rfl⟩
  simpa using h

/-- **The outgoing intensity is the only solution** of `μ I' = I - S` that grows more slowly than
`e^{τ/μ}`. -/
theorem eq_outward_of_hasDerivAt {I : ℝ → ℝ} (h : SourceGrowth S a b) (hμ : μ ∈ Ioc (0 : ℝ) 1)
    (hI : ∀ τ, 0 ≤ τ → HasDerivAt I ((I τ - S τ) / μ) τ)
    (hg : Tendsto (fun τ => I τ * exp (-τ / μ)) atTop (𝓝 0)) (hτ : 0 ≤ τ) :
    I τ = outward S τ μ := by
  have hD : ∀ x, 0 ≤ x → HasDerivAt (fun x => I x - outward S x μ)
      ((I x - outward S x μ) / μ) x := fun x hx =>
    ((hI x hx).sub (hasDerivAt_outward h hμ.1 x)).congr_deriv (by ring)
  have ho : Tendsto (fun x => outward S x μ * exp (-x / μ)) atTop (𝓝 0) := by
    have hx : Tendsto (fun x : ℝ => x / μ) atTop atTop := tendsto_id.atTop_div_const hμ.1
    have h0 := tendsto_exp_neg_atTop_nhds_zero.comp hx
    have h1 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx
    have h2 := (h0.const_mul (a + b)).add (h1.const_mul (b * μ))
    rw [mul_zero, mul_zero, add_zero] at h2
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun x hx0 => ?_) h2
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (abs_outward_le h hx0 (Ioc_subset_Icc_self hμ))
      (exp_pos _).le).trans_eq ?_
    simp only [Function.comp_apply, pow_one, neg_div]
    have := hμ.1.ne'
    field_simp
    ring
  have h0 := hg.sub ho
  rw [sub_zero] at h0
  have hc : Tendsto (fun _ : ℝ => I 0 - outward S 0 μ) atTop (𝓝 0) := by
    refine h0.congr' ((eventually_ge_atTop 0).mono fun x hx => ?_)
    rw [← sub_mul]
    exact mul_exp_neg_div_eq_of_hasDerivAt hμ.1.ne' hD hx
  have h00 := tendsto_nhds_unique tendsto_const_nhds hc
  have h3 := mul_exp_neg_div_eq_of_hasDerivAt hμ.1.ne' hD hτ
  rw [h00, mul_eq_zero, or_iff_left (exp_ne_zero _)] at h3
  exact sub_eq_zero.1 h3

/-- **The incoming intensity is the only solution** of `-μ I' = I - S` with no light from
outside. -/
theorem eq_inward_of_hasDerivAt {I : ℝ → ℝ} (h : Continuous S) (hμ : 0 < μ)
    (hI : ∀ τ, 0 ≤ τ → HasDerivAt I ((S τ - I τ) / μ) τ) (h0 : I 0 = 0) (hτ : 0 ≤ τ) :
    I τ = inward S τ μ := by
  have hD : ∀ x, 0 ≤ x → HasDerivAt (fun x => I x - inward S x μ)
      ((I x - inward S x μ) / -μ) x := fun x hx =>
    ((hI x hx).sub (hasDerivAt_inward h hμ x)).congr_deriv (by
      rw [div_neg]
      ring)
  have h3 := mul_exp_neg_div_eq_of_hasDerivAt (neg_ne_zero.2 hμ.ne') hD hτ
  rw [h0, inward_zero, sub_zero, mul_eq_zero, or_iff_left (exp_ne_zero _)] at h3
  exact sub_eq_zero.1 h3

end PhysicsMath.Astrophysics.RadiativeTransfer

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Order.Compact
public import PhysicsMath.Mathematics.FermiIntegrals

/-!
# The tail of the Fermi function

`∫_x^∞ f = log(1 + e^{-x})`, strict monotonicity of `f`, and the maximum of `x log(1 + e^{-x})`.
Pure analysis; no physical assumption is used.

## Main results
- `strictAnti_fermi`, `fermi_sub_mul_sub_pos`
- `integrableOn_fermi_Ioi`, `integral_fermi_Ioi`
- `exists_max_mul_log_one_add_exp_neg`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real MeasureTheory Set Filter
open scoped Topology

theorem strictAnti_fermi : StrictAnti fermi := fun a _ h =>
  inv_strictAnti₀ (add_pos (exp_pos a) one_pos) (add_lt_add_left (exp_lt_exp.2 h) 1)

/-- `(f x - f y)(y - x) > 0` for `x ≠ y`. -/
theorem fermi_sub_mul_sub_pos {x y : ℝ} (h : x ≠ y) : 0 < (fermi x - fermi y) * (y - x) := by
  rcases h.lt_or_gt with h | h
  · exact mul_pos (sub_pos.2 (strictAnti_fermi h)) (sub_pos.2 h)
  · exact mul_pos_of_neg_of_neg (sub_neg.2 (strictAnti_fermi h)) (sub_neg.2 h)

theorem integrableOn_fermi_Ioi (x : ℝ) : IntegrableOn fermi (Ioi x) := by
  refine (exp_neg_integrableOn_Ioi x one_pos).mono' continuous_fermi.aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (fermi_pos y).le, neg_one_mul]
  exact fermi_le_exp_neg y

/-- `∫_x^∞ dy/(e^y + 1) = log(1 + e^{-x})`. -/
theorem integral_fermi_Ioi (x : ℝ) : ∫ y in Ioi x, fermi y = log (1 + exp (-x)) := by
  have d : ∀ y, HasDerivAt (fun y => -log (1 + exp (-y))) (fermi y) y := by
    intro y
    have h := (((hasDerivAt_neg y).exp.const_add 1).log
      (add_pos one_pos (exp_pos (-y))).ne').neg
    refine h.congr_deriv ?_
    have h1 : exp y + 1 ≠ 0 := by positivity
    have h2 : 1 + exp y ≠ 0 := by positivity
    rw [fermi, exp_neg]
    field_simp
  have lim : Tendsto (fun y => -log (1 + exp (-y))) atTop (𝓝 0) := by
    have h : Tendsto (fun y : ℝ => 1 + exp (-y)) atTop (𝓝 1) := by
      simpa using tendsto_exp_neg_atTop_nhds_zero.const_add 1
    simpa using (h.log one_ne_zero).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => d y) (integrableOn_fermi_Ioi x) lim,
    zero_sub, neg_neg]

/-- **The function `x log(1 + e^{-x})` has a greatest value**, at a positive point, and this value
is at most `1/e`. -/
theorem exists_max_mul_log_one_add_exp_neg :
    ∃ x₀, 0 < x₀ ∧ (∀ x, x * log (1 + exp (-x)) ≤ x₀ * log (1 + exp (-x₀))) ∧
      x₀ * log (1 + exp (-x₀)) ≤ exp (-1) := by
  set g := fun x : ℝ => x * log (1 + exp (-x)) with hg
  have logpos : ∀ x : ℝ, 0 < log (1 + exp (-x)) := fun x =>
    log_pos (lt_add_of_pos_right 1 (exp_pos _))
  have le : ∀ x : ℝ, 0 ≤ x → g x ≤ x * exp (-x) := fun x hx => by
    refine mul_le_mul_of_nonneg_left ?_ hx
    have h := log_le_sub_one_of_pos (add_pos one_pos (exp_pos (-x)))
    rwa [add_sub_cancel_left] at h
  have g1 : 0 < g 1 := mul_pos one_pos (logpos 1)
  have cont : Continuous g :=
    continuous_id.mul (Continuous.log (by fun_prop) fun x => (add_pos one_pos (exp_pos _)).ne')
  have tail : ∀ᶠ x in cocompact ℝ ⊓ 𝓟 (Ici 0), g x ≤ g 1 := by
    have h : ∀ᶠ x : ℝ in atTop, x * exp (-x) < g 1 := by
      have := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simp only [pow_one] at this
      exact this.eventually_lt_const g1
    rw [eventually_inf_principal, cocompact_eq_atBot_atTop, eventually_sup]
    refine ⟨?_, (h.and (eventually_ge_atTop 0)).mono fun x hx _ => (le x hx.2).trans hx.1.le⟩
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx h0
    exact absurd (mem_Ici.1 h0) hx.not_ge
  obtain ⟨x₀, hx₀, hmax⟩ := cont.continuousOn.exists_isMaxOn' isClosed_Ici
    (mem_Ici.2 zero_le_one) tail
  have pos : 0 < g x₀ := g1.trans_le (hmax (mem_Ici.2 zero_le_one))
  have x0 : 0 < x₀ := pos_of_mul_pos_left pos (logpos x₀).le
  refine ⟨x₀, x0, fun x => ?_, ?_⟩
  · rcases le_total 0 x with hx | hx
    · exact hmax hx
    · exact (mul_nonpos_of_nonpos_of_nonneg hx (logpos x).le).trans pos.le
  · refine (le x₀ x0.le).trans ?_
    have h := add_one_le_exp (x₀ - 1)
    rw [sub_add_cancel] at h
    refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring

end PhysicsMath.Mathematics

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.ParticlePhysics.Partons.SumRules

/-!
# Densities that satisfy all sum rules

`u = 6(1-x)² + t`, `d = 3(1-x)² + t`, `ū = d̄ = s = s̄ = t` with the sea `t = (1-x)⁷/(10x)`, and
`g = 7(1-x)⁴/(8x)`. The number of the sea quarks and that of the gluons are infinite; their
momenta are finite. These densities are not fitted to any measurement; they only show that the
conditions `IsProton` are consistent.

## Main results
- `isProton_exampleProton`
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Partons

open MeasureTheory Set

/-- The sea, `x t(x) = (1-x)⁷/10`. -/
noncomputable def exampleSea (x : ℝ) : ℝ := (1 - x) ^ 7 / (10 * x)

/-- An example of the densities of a proton. -/
noncomputable def exampleProton : PartonDensities where
  u x := 6 * (1 - x) ^ 2 + exampleSea x
  ubar := exampleSea
  d x := 3 * (1 - x) ^ 2 + exampleSea x
  dbar := exampleSea
  s := exampleSea
  sbar := exampleSea
  g x := 7 / 8 * (1 - x) ^ 4 / x

private theorem integrable_cont {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (Ioo 0 1) :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

private theorem integral_one_sub_pow (n : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ n = 1 / (n + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x => x ^ n)]
  simp

private theorem integral_x_one_sub_sq :
    ∫ x in Ioo (0 : ℝ) 1, x * (1 - x) ^ 2 = 1 / 12 := by
  have e : ∀ x : ℝ, x * (1 - x) ^ 2 = (1 - x) ^ 2 - (1 - x) ^ 3 := fun x => by ring
  simp only [e]
  rw [integral_sub (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop)),
    integral_one_sub_pow, integral_one_sub_pow]
  norm_num

/-- A density `c (1-x)ⁿ/x` with `c ≥ 0` is a parton density. -/
private theorem isPartonDensity_of_momentum {f F : ℝ → ℝ} (hf : Measurable f)
    (h0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f x) (hF : Continuous F)
    (hfF : ∀ x ∈ Ioo (0 : ℝ) 1, x * f x = F x) : IsPartonDensity f :=
  ⟨hf, h0, (integrable_cont hF).congr_fun (fun x hx => (hfF x hx).symm) measurableSet_Ioo⟩

private theorem x_mul_exampleSea {x : ℝ} (hx : x ≠ 0) :
    x * exampleSea x = (1 - x) ^ 7 / 10 := by
  rw [exampleSea]
  field_simp

private theorem exampleSea_nonneg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 ≤ exampleSea x := by
  have := hx.1
  have : 0 ≤ 1 - x := sub_nonneg.2 hx.2.le
  unfold exampleSea
  positivity

private theorem isPartonDensity_sea : IsPartonDensity exampleSea :=
  isPartonDensity_of_momentum (by unfold exampleSea; fun_prop) (fun _ => exampleSea_nonneg)
    (F := fun x => (1 - x) ^ 7 / 10) (by fun_prop) fun _ hx => x_mul_exampleSea hx.1.ne'

private theorem isPartonDensity_valence (c : ℝ) (hc : 0 ≤ c) :
    IsPartonDensity fun x => c * (1 - x) ^ 2 + exampleSea x := by
  refine isPartonDensity_of_momentum (by unfold exampleSea; fun_prop)
    (fun x hx => add_nonneg (mul_nonneg hc (sq_nonneg _)) (exampleSea_nonneg hx))
    (F := fun x => c * (x * (1 - x) ^ 2) + (1 - x) ^ 7 / 10) (by fun_prop) fun x hx => ?_
  rw [mul_add, x_mul_exampleSea hx.1.ne']
  ring

/-- **The conditions on the densities of a proton are consistent.** -/
theorem isProton_exampleProton : IsProton exampleProton where
  u := isPartonDensity_valence 6 (by norm_num)
  ubar := isPartonDensity_sea
  d := isPartonDensity_valence 3 (by norm_num)
  dbar := isPartonDensity_sea
  s := isPartonDensity_sea
  sbar := isPartonDensity_sea
  g := by
    refine isPartonDensity_of_momentum (by unfold exampleProton; fun_prop) (fun x hx => ?_)
      (F := fun x => 7 / 8 * (1 - x) ^ 4) (by fun_prop) fun x hx => ?_
    · have := hx.1
      have : 0 ≤ 1 - x := sub_nonneg.2 hx.2.le
      simp only [exampleProton]
      positivity
    · have := hx.1.ne'
      simp only [exampleProton]
      field_simp
  integrable_u := by
    simp only [exampleProton, add_sub_cancel_right]
    exact integrable_cont (by fun_prop)
  integrable_d := by
    simp only [exampleProton, add_sub_cancel_right]
    exact integrable_cont (by fun_prop)
  integrable_s := by
    simp only [exampleProton, sub_self]
    exact integrableOn_zero
  number_u := by
    simp only [exampleProton, add_sub_cancel_right, integral_const_mul, integral_one_sub_pow]
    norm_num
  number_d := by
    simp only [exampleProton, add_sub_cancel_right, integral_const_mul, integral_one_sub_pow]
    norm_num
  number_s := by simp [exampleProton]
  momentum := by
    have e1 : ∀ x ∈ Ioo (0 : ℝ) 1, x * (exampleProton.u x + exampleProton.ubar x
        + exampleProton.d x + exampleProton.dbar x + exampleProton.s x + exampleProton.sbar x)
        = 9 * (x * (1 - x) ^ 2) + 6 / 10 * (1 - x) ^ 7 := by
      intro x hx
      have := hx.1.ne'
      simp only [exampleProton, exampleSea]
      field_simp
      ring
    have e2 : ∀ x ∈ Ioo (0 : ℝ) 1, x * exampleProton.g x = 7 / 8 * (1 - x) ^ 4 := by
      intro x hx
      have := hx.1.ne'
      simp only [exampleProton]
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioo e1, setIntegral_congr_fun measurableSet_Ioo e2,
      integral_add (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_x_one_sub_sq,
      integral_one_sub_pow, integral_one_sub_pow]
    norm_num

end PhysicsMath.ParticlePhysics.Partons

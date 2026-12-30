module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import PhysicsMath.Mathematics.BoseFunction

/-!
# The function `1/(eˣ - 1)` and its moments above a threshold

Pure analysis; no physical assumption is used.

## Main results
- `bose_eq_boseFunction`
- `strictAntiOn_bose`, `bose_le`
- `integrableOn_pow_mul_bose`: `Eᵏ/(e^{(E - μ)/T} - 1)` is integrable above `E_g > μ`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real MeasureTheory Set

/-- The mean number of photons `1/(e^x - 1)` of a mode, with `x = (E - μ)/T`. -/
noncomputable def bose (x : ℝ) : ℝ := (exp x - 1)⁻¹

theorem bose_pos {x : ℝ} (hx : 0 < x) : 0 < bose x :=
  inv_pos.2 (sub_pos.2 (one_lt_exp_iff.2 hx))

/-- `1/(eˣ - 1)` is the Bose function of order `0` at `e^{-x}`. -/
theorem bose_eq_boseFunction {x : ℝ} (hx : 0 < x) : bose x = boseFunction 0 (exp (-x)) := by
  have r1 : exp (-x) < 1 := exp_lt_one_iff.2 (neg_neg_of_pos hx)
  have e : (fun n : ℕ => exp (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ (0 : ℝ))
      = fun n => exp (-x) * exp (-x) ^ n := by
    funext n
    rw [rpow_zero, div_one, pow_succ']
  have h1 : exp x - 1 ≠ 0 := (sub_pos.2 (one_lt_exp_iff.2 hx)).ne'
  have h2 := (exp_pos x).ne'
  rw [bose, boseFunction, e, tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le r1, exp_neg]
  field_simp

theorem strictAntiOn_bose : StrictAntiOn bose (Ioi 0) := fun _ hx _ _ h =>
  inv_strictAnti₀ (sub_pos.2 (one_lt_exp_iff.2 hx)) (sub_lt_sub_right (exp_lt_exp.2 h) 1)

/-- `1/(e^x - 1) ≤ e^{-x}/(1 - e^{-x₀})` for `x ≥ x₀ > 0`. -/
theorem bose_le {x x₀ : ℝ} (h₀ : 0 < x₀) (h : x₀ ≤ x) :
    bose x ≤ exp (-x) / (1 - exp (-x₀)) := by
  have hx : 0 < x := h₀.trans_le h
  have a : 0 < 1 - exp (-x₀) := sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos h₀))
  have b : 1 - exp (-x₀) ≤ 1 - exp (-x) :=
    sub_le_sub_left (exp_le_exp.2 (neg_le_neg h)) 1
  have e : bose x = exp (-x) / (1 - exp (-x)) := by
    have h1 : exp x - 1 ≠ 0 := (sub_pos.2 (one_lt_exp_iff.2 hx)).ne'
    have h2 := (exp_pos x).ne'
    rw [bose, exp_neg]
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_left (exp_pos _).le a b

theorem measurable_bose : Measurable bose := (measurable_exp.sub_const 1).inv

/-- All moments of the distribution above a threshold `E_g > μ` are finite. -/
theorem integrableOn_pow_mul_bose {Eg T μ : ℝ} (k : ℕ) (hEg : 0 ≤ Eg) (hT : 0 < T) (hμ : μ < Eg) :
    IntegrableOn (fun E => E ^ k * bose ((E - μ) / T)) (Ioi Eg) := by
  have x0 : 0 < (Eg - μ) / T := div_pos (sub_pos.2 hμ) hT
  have base : IntegrableOn (fun E : ℝ => E ^ (k : ℝ) * exp (-T⁻¹ * E ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by
      have := Nat.cast_nonneg (α := ℝ) k
      linarith) one_pos (inv_pos.2 hT)
  refine ((base.mono_set (Ioi_subset_Ioi hEg)).const_mul
    (exp (μ / T) / (1 - exp (-((Eg - μ) / T))))).mono' ?_ ?_
  · have m := measurable_bose
    exact (by fun_prop : Measurable fun E => E ^ k * bose ((E - μ) / T)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun E (hE : Eg < E) => ?_)
    have E0 : 0 ≤ E := hEg.trans hE.le
    have le : (Eg - μ) / T ≤ (E - μ) / T :=
      div_le_div_of_nonneg_right (sub_le_sub_right hE.le μ) hT.le
    rw [norm_of_nonneg (mul_nonneg (pow_nonneg E0 k) (bose_pos (x0.trans_le le)).le)]
    refine (mul_le_mul_of_nonneg_left (bose_le x0 le) (pow_nonneg E0 k)).trans_eq ?_
    have e : exp (-((E - μ) / T)) = exp (μ / T) * exp (-T⁻¹ * E) := by
      rw [← exp_add]
      ring_nf
    rw [e, rpow_natCast, rpow_one]
    ring

/-- The integral of a positive function over a ray is positive. -/
theorem setIntegral_Ioi_pos_of_pos {Eg : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi Eg))
    (h : ∀ E ∈ Ioi Eg, 0 < f E) : 0 < ∫ E in Ioi Eg, f E := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ fun E hE => (h E hE).le)) hf).2 ?_
  have : Function.support f ∩ Ioi Eg = Ioi Eg :=
    inter_eq_right.2 fun E hE => (h E hE).ne'
  rw [this]
  simp

end PhysicsMath.Mathematics

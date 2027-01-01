module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import PhysicsMath.Mathematics.Tanhc
public import PhysicsMath.Relativity.BlackHoles.Ringdown.PoschlTeller

/-!
# A potential that is negative can have a growing mode

The stability of `Stability.lean` needs `V ≥ 0`. For the well `V = -α² s(s+1)/cosh²(αx)`, `s > 0`,
the field `e^{αst} cosh^{-s}(αx)` solves `∂_t² u - ∂_x² u + V u = 0`: it is square integrable at
each time and grows without bound.

## Physical assumptions
None: an example of a potential.

## Main results
- `isLineMode_growing`, `isPotentialWave_growing`
- `integrable_growing_sq`, `tendsto_growing`

## Not covered
The criterion `∫ V < 0` for the existence of a growing mode in a general potential.
-/

@[expose] public section

open Filter Set Complex MeasureTheory PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.Relativity.BlackHoles

variable {α : ℝ}

/-- `cosh^{-s}(αx)` belongs to the frequency `iαs` of the well `-α² s(s+1)/cosh²(αx)`. -/
theorem isLineMode_growing (α s : ℝ) :
    IsLineMode (poschlTellerPotential α (-(α ^ 2 * (s * (s + 1))))) (I * α * s)
      (fun x => ((Real.cosh (α * x) ^ (-s) : ℝ) : ℂ))
      fun x => ((-(α * s) * (Real.tanh (α * x) * Real.cosh (α * x) ^ (-s)) : ℝ) : ℂ) := by
  have hl : ∀ x : ℝ, HasDerivAt (fun x => α * x) α x := fun x => by
    simpa using (hasDerivAt_id x).const_mul α
  have hp : ∀ x : ℝ, HasDerivAt (fun x => Real.cosh (α * x) ^ (-s))
      (-(α * s) * (Real.tanh (α * x) * Real.cosh (α * x) ^ (-s))) x := by
    intro x
    have hc := Real.cosh_pos (α * x)
    refine (((Real.hasDerivAt_cosh _).comp x (hl x)).rpow_const (p := -s)
      (Or.inl hc.ne')).congr_deriv ?_
    rw [Function.comp_apply, Real.rpow_sub_one hc.ne', Real.tanh_eq_sinh_div_cosh]
    ring
  refine ⟨fun x => (hp x).ofReal_comp, fun x => ?_⟩
  have hc := (Real.cosh_pos (α * x)).ne'
  have ht : HasDerivAt (fun x => Real.tanh (α * x)) ((1 - Real.tanh (α * x) ^ 2) * α) x :=
    (hasDerivAt_tanh_one_sub_sq _).comp x (hl x)
  have d := ((ht.mul (hp x)).const_mul (-(α * s))).ofReal_comp
  refine d.congr_deriv ?_
  have e : (1 - Real.tanh (α * x) ^ 2) = (Real.cosh (α * x) ^ 2)⁻¹ := by
    have h := Real.cosh_sq_sub_sinh_sq (α * x)
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination h
  have e2 : Real.tanh (α * x) ^ 2 = 1 - (Real.cosh (α * x) ^ 2)⁻¹ := by
    linear_combination -e
  have key : -(α * s) * ((1 - Real.tanh (α * x) ^ 2) * α * Real.cosh (α * x) ^ (-s)
        + Real.tanh (α * x)
          * (-(α * s) * (Real.tanh (α * x) * Real.cosh (α * x) ^ (-s))))
      = (poschlTellerPotential α (-(α ^ 2 * (s * (s + 1)))) x + (α * s) ^ 2)
        * Real.cosh (α * x) ^ (-s) := by
    rw [e, poschlTellerPotential]
    linear_combination (α ^ 2 * s ^ 2 * Real.cosh (α * x) ^ (-s)) * e2
  rw [key]
  have hw : -(I * α * s : ℂ) ^ 2 = ((α * s) ^ 2 : ℝ) := by
    push_cast
    linear_combination (-((α : ℂ) * s) ^ 2) * I_sq
  rw [sub_eq_add_neg, hw]
  push_cast
  ring

/-- **A well is unstable**: for `s > 0`, `e^{αst} cosh^{-s}(αx)` solves the wave equation with the
potential `-α² s(s+1)/cosh²(αx)`. -/
theorem isPotentialWave_growing (α s : ℝ) :
    IsPotentialWave (poschlTellerPotential α (-(α ^ 2 * (s * (s + 1)))))
      fun p : ℝ × ℝ => Real.exp (α * s * p.1) * Real.cosh (α * p.2) ^ (-s) := by
  have h := ((isLineMode_growing α s).isPotentialWave
    (continuous_poschlTellerPotential _ _)).clm_comp reCLM
  have e : (fun p : ℝ × ℝ => Real.exp (α * s * p.1) * Real.cosh (α * p.2) ^ (-s))
      = fun p : ℝ × ℝ => reCLM (exp (-(I * (I * α * s) * p.1))
        * ((Real.cosh (α * p.2) ^ (-s) : ℝ) : ℂ)) := funext fun p => by
    have e1 : -(I * (I * α * s) * p.1) = ((α * s * p.1 : ℝ) : ℂ) := by
      push_cast
      linear_combination (-((α : ℂ) * s * p.1)) * I_sq
    rw [e1, ← ofReal_exp, ← ofReal_mul, reCLM_apply, ofReal_re]
  rw [e]
  exact h

/-- It grows without bound at every point. -/
theorem tendsto_growing (hα : 0 < α) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Tendsto (fun t => Real.exp (α * s * t) * Real.cosh (α * x) ^ (-s)) atTop atTop :=
  (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (mul_pos hα hs))).atTop_mul_const
    (Real.rpow_pos_of_pos (Real.cosh_pos _) _)

/-- The mode has a finite norm. -/
theorem integrable_growing_sq {α s : ℝ} (hα : α ≠ 0) (hs : 0 < s) :
    Integrable fun x => (Real.cosh (α * x) ^ (-s)) ^ 2 := by
  wlog h : 0 < α generalizing α
  · simpa only [neg_mul, Real.cosh_neg] using
      this (neg_ne_zero.2 hα) (neg_pos.2 (hα.lt_or_gt.resolve_right h))
  clear hα
  rename' h => hα
  have hc : Continuous fun x => (Real.cosh (α * x) ^ (-s)) ^ 2 :=
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).rpow_const
      fun _ => Or.inl (Real.cosh_pos _).ne').pow 2
  have right : IntegrableOn (fun x => (Real.cosh (α * x) ^ (-s)) ^ 2) (Ioi 0) := by
    have hg : IntegrableOn (fun x => (2 ^ s) ^ 2 * Real.exp (-(2 * α * s) * x)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 (by positivity)).const_mul _
    refine Integrable.mono' hg hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hle : Real.exp (α * x) / 2 ≤ Real.cosh (α * x) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(α * x))]
    have h := Real.rpow_le_rpow_of_nonpos (div_pos (Real.exp_pos _) two_pos) hle
      (neg_nonpos.2 hs.le)
    have e : (Real.exp (α * x) / 2) ^ (-s) = 2 ^ s * Real.exp (-(α * s) * x) := by
      rw [Real.div_rpow (Real.exp_pos _).le zero_le_two, ← Real.exp_mul,
        Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
      congr 2
      ring
    rw [e] at h
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (Real.rpow_nonneg (Real.cosh_pos _).le _) h 2).trans_eq ?_
    rw [mul_pow, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  have left : IntegrableOn (fun x => (Real.cosh (α * x) ^ (-s)) ^ 2) (Iic 0) := by
    have h := IntegrableOn.comp_neg_Iic (c := (0 : ℝ))
      (f := fun x => (Real.cosh (α * x) ^ (-s)) ^ 2)
      (by rw [neg_zero]; exact (integrableOn_Ici_iff_integrableOn_Ioi).2 right)
    simpa only [mul_neg, Real.cosh_neg] using h
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact left.union right

end PhysicsMath.Relativity.BlackHoles

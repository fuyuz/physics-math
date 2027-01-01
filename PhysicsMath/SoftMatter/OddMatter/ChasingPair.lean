module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A chasing pair

Two overdamped particles whose forces are not opposite to each other: `x_A' = k_A (x_B - x_A)`,
`x_B' = k_B (x_A - x_B)`. For `k_A > 0 > k_B` the particle `A` follows and `B` flees.

## Physical assumptions
Overdamped motion with linear forces is an input that describes the system (effective forces
mediated by a medium that is not described).

## Main results
- `IsChasingPair.separation`: the separation changes as `exp (-(k_A + k_B) t)`
- `IsChasingPair.position`, `IsChasingPair.running`: the positions
- `IsChasingPair.tendsto_meet`: for `k_A + k_B > 0` both tend to the same point
- `IsChasingPair.tendsto_separate`: for `k_A + k_B < 0` they separate, if they start apart

## Not covered
Noise, inertia and nonlinear forces.

## References
- A. V. Ivlev, J. Bartnick, M. Heinen, C.-R. Du, V. Nosenko, H. Löwen, *Statistical mechanics where
  Newton's third law is broken*, Phys. Rev. X **5**, 011035 (2015)
-/

@[expose] public section

open Real

namespace PhysicsMath.SoftMatter.OddMatter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two overdamped particles, `x_A' = k_A (x_B - x_A)`, `x_B' = k_B (x_A - x_B)`. For
`k_A > 0 > k_B` `A` follows and `B` flees. -/
structure IsChasingPair (kA kB : ℝ) (xA xB : ℝ → E) : Prop where
  eqA : ∀ t, HasDerivAt xA (kA • (xB t - xA t)) t
  eqB : ∀ t, HasDerivAt xB (kB • (xA t - xB t)) t

variable {kA kB : ℝ} {xA xB : ℝ → E}

/-- The separation decays or grows with the rate `k_A + k_B`. -/
theorem IsChasingPair.separation (h : IsChasingPair kA kB xA xB) (t : ℝ) :
    xB t - xA t = exp (-(kA + kB) * t) • (xB 0 - xA 0) := by
  have hd : ∀ s, HasDerivAt (fun r => exp ((kA + kB) * r) • (xB r - xA r)) 0 s := by
    intro s
    have he : HasDerivAt (fun r => exp ((kA + kB) * r))
        (exp ((kA + kB) * s) * (kA + kB)) s := by
      simpa using ((hasDerivAt_id s).const_mul (kA + kB)).exp
    refine (he.fun_smul ((h.eqB s).fun_sub (h.eqA s))).congr_deriv ?_
    module
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
    t 0
  simp only [mul_zero, Real.exp_zero, one_smul] at hc
  rw [← hc, smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]

/-- **Running together**: for `k_A + k_B = 0` the separation is constant and both move with the
constant velocity `k_A (x_B - x_A)`. -/
theorem IsChasingPair.running (h : IsChasingPair kA kB xA xB) (h0 : kA + kB = 0) (t : ℝ) :
    xA t = xA 0 + (kA * t) • (xB 0 - xA 0) ∧ xB t = xB 0 + (kA * t) • (xB 0 - xA 0) := by
  have hr : ∀ s, xB s - xA s = xB 0 - xA 0 := by
    intro s
    rw [h.separation, h0, neg_zero, zero_mul, Real.exp_zero, one_smul]
  have hd : ∀ s, HasDerivAt (fun r => xA r - (kA * r) • (xB 0 - xA 0)) 0 s := by
    intro s
    have hl : HasDerivAt (fun r => kA * r) kA s := by simpa using (hasDerivAt_id s).const_mul kA
    refine ((h.eqA s).fun_sub (hl.smul_const _)).congr_deriv ?_
    rw [hr, sub_self]
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
    t 0
  simp only [mul_zero, zero_smul, sub_zero, sub_eq_iff_eq_add] at hc
  refine ⟨hc, ?_⟩
  have := hr t
  rw [sub_eq_iff_eq_add] at this
  rw [this, hc]
  abel

/-- **The positions for `k_A + k_B ≠ 0`**. -/
theorem IsChasingPair.position (h : IsChasingPair kA kB xA xB) (h0 : kA + kB ≠ 0) (t : ℝ) :
    xA t = xA 0 + (kA * (1 - exp (-(kA + kB) * t)) / (kA + kB)) • (xB 0 - xA 0) := by
  have hd : ∀ s, HasDerivAt
      (fun r => xA r - (kA * (1 - exp (-(kA + kB) * r)) / (kA + kB)) • (xB 0 - xA 0)) 0 s := by
    intro s
    have he : HasDerivAt (fun r => kA * (1 - exp (-(kA + kB) * r)) / (kA + kB))
        (kA * exp (-(kA + kB) * s)) s := by
      have h1 : HasDerivAt (fun r => exp (-(kA + kB) * r))
          (exp (-(kA + kB) * s) * -(kA + kB)) s := by
        simpa using ((hasDerivAt_id s).const_mul (-(kA + kB))).exp
      refine (((h1.const_sub 1).const_mul kA).div_const (kA + kB)).congr_deriv ?_
      field_simp
    refine ((h.eqA s).fun_sub (he.smul_const _)).congr_deriv ?_
    rw [h.separation, smul_smul, sub_self]
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
    t 0
  simpa only [mul_zero, Real.exp_zero, sub_self, zero_div, zero_smul, sub_zero,
    sub_eq_iff_eq_add] using hc

/-- **Coming together**: for `k_A + k_B > 0` both particles tend to the same point. -/
theorem IsChasingPair.tendsto_meet (h : IsChasingPair kA kB xA xB) (h0 : 0 < kA + kB) :
    Filter.Tendsto xA Filter.atTop (nhds (xA 0 + (kA / (kA + kB)) • (xB 0 - xA 0)))
      ∧ Filter.Tendsto xB Filter.atTop (nhds (xA 0 + (kA / (kA + kB)) • (xB 0 - xA 0))) := by
  have he : Filter.Tendsto (fun t => exp (-(kA + kB) * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos h0))
  have hA : Filter.Tendsto xA Filter.atTop (nhds (xA 0 + (kA / (kA + kB)) • (xB 0 - xA 0))) := by
    have h1 : Filter.Tendsto (fun t => xA 0
          + (kA * (1 - exp (-(kA + kB) * t)) / (kA + kB)) • (xB 0 - xA 0)) Filter.atTop
        (nhds (xA 0 + (kA * (1 - 0) / (kA + kB)) • (xB 0 - xA 0))) :=
      tendsto_const_nhds.add ((((tendsto_const_nhds.sub he).const_mul kA).div_const _).smul_const _)
    rw [sub_zero, mul_one] at h1
    exact h1.congr fun t => (h.position h0.ne' t).symm
  refine ⟨hA, ?_⟩
  have h2 := hA.add (he.smul_const (xB 0 - xA 0))
  rw [zero_smul, add_zero] at h2
  refine h2.congr fun t => ?_
  rw [← h.separation, add_sub_cancel]

/-- **Separating**: for `k_A + k_B < 0` the distance of particles that start apart grows beyond all
bounds. -/
theorem IsChasingPair.tendsto_separate (h : IsChasingPair kA kB xA xB) (h0 : kA + kB < 0)
    (hx : xA 0 ≠ xB 0) :
    Filter.Tendsto (fun t => ‖xB t - xA t‖) Filter.atTop Filter.atTop := by
  have he : Filter.Tendsto (fun t => exp (-(kA + kB) * t)) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop (neg_pos.2 h0))
  have hn : 0 < ‖xB 0 - xA 0‖ := norm_pos_iff.2 (sub_ne_zero.2 hx.symm)
  refine (he.atTop_mul_const hn).congr fun t => ?_
  rw [h.separation t, norm_smul, Real.norm_of_nonneg (exp_pos _).le]

end PhysicsMath.SoftMatter.OddMatter

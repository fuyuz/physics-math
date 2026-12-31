module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PhysicsMath.ParticlePhysics.ForwardDispersion.SumRule

/-!
# A forward amplitude with a gap

`f(z) = i √(z - 1) √(z + 1)`, which is `-√(1 - z²)`, satisfies the hypotheses of
`IsForwardAmplitude`: it is holomorphic in the upper half-plane, crossing symmetric and grows like
`‖z‖`. Its absorptive part vanishes on `[0, 1]` and is `√(x² - 1)` above. This shows that the
hypotheses of the positivity theorem can be satisfied with a nonzero absorptive part.

## Physical assumptions
None: an example of a function.

## Main results
- `isForwardAmplitude_branchCut`
- `absorptivePart_branchCut`

## Not covered
A dynamical origin of this amplitude.

## References
- M. Gell-Mann, M. L. Goldberger, W. E. Thirring, *Use of Causality Conditions in Quantum
  Theory*, Phys. Rev. **95**, 1612 (1954), doi 10.1103/PhysRev.95.1612
-/

@[expose] public section

open Complex Set
open scoped Real Topology ComplexConjugate

namespace PhysicsMath.ParticlePhysics.ForwardDispersion

/-- The amplitude `-√(1 - z²)` with its cuts below the real axis. -/
noncomputable def branchCutAmplitude (z : ℂ) : ℂ :=
  I * (z - 1) ^ (2⁻¹ : ℂ) * (z + 1) ^ (2⁻¹ : ℂ)

private theorem continuousOn_sqrt_upper :
    ContinuousOn (fun w : ℂ => w ^ (2⁻¹ : ℂ)) {w | 0 ≤ w.im} := by
  intro w (hw : 0 ≤ w.im)
  by_cases h : 0 ≤ w.re ∨ w.im ≠ 0
  · exact (continuousAt_cpow_const_of_re_pos h (by norm_num)).continuousWithinAt
  push Not at h
  have hw0 : w ≠ 0 := fun h0 => by simp [h0] at h
  have hlog := continuousWithinAt_log_of_re_neg_of_im_zero h.1 h.2
  have hexp := (hlog.mul_const (2⁻¹ : ℂ)).cexp
  refine hexp.congr_of_eventuallyEq ?_ (by rw [cpow_def_of_ne_zero hw0])
  filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hw0)] with u hu
  rw [cpow_def_of_ne_zero hu]

/-- `√(-w̄) = i · conj √w` in the closed upper half-plane. -/
private theorem sqrt_neg_conj {w : ℂ} (hw : 0 ≤ w.im) :
    (-conj w) ^ (2⁻¹ : ℂ) = I * conj (w ^ (2⁻¹ : ℂ)) := by
  rcases eq_or_ne w 0 with rfl | h0
  · simp
  have h0' : -conj w ≠ 0 := neg_ne_zero.2 ((map_ne_zero _).2 h0)
  have harg : arg (-conj w) = π - arg w := by
    have h1 : 0 ≤ arg w := arg_nonneg_iff.2 hw
    have h2 := arg_le_pi w
    have e : -conj w = (‖w‖ : ℂ) * (Complex.cos (π - arg w : ℝ)
        + Complex.sin (π - arg w : ℝ) * I) := by
      rw [← ofReal_cos, ← ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub]
      conv_lhs => rw [← norm_mul_cos_add_sin_mul_I w]
      rw [← ofReal_cos, ← ofReal_sin]
      simp only [map_mul, map_add, conj_ofReal, conj_I]
      push_cast
      ring
    rw [e, arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 h0)]
    constructor <;> linarith [Real.pi_pos]
  have hlog : log (-conj w) = conj (log w) + π * I := by
    refine Complex.ext ?_ ?_
    · simp [log_re]
    · simp [log_im, harg]
      ring
  have hI : cexp (π * I * 2⁻¹) = I := by
    rw [show (π : ℂ) * I * 2⁻¹ = π / 2 * I by ring, exp_pi_div_two_mul_I]
  rw [cpow_def_of_ne_zero h0', cpow_def_of_ne_zero h0, ← exp_conj, map_mul, map_inv₀, map_ofNat,
    hlog, add_mul, Complex.exp_add, hI, mul_comm]

private theorem norm_sqrt (w : ℂ) : ‖w ^ (2⁻¹ : ℂ)‖ = √‖w‖ := by
  have h : ‖w ^ (2⁻¹ : ℂ)‖ ^ 2 = ‖w‖ := by
    rw [← norm_pow, cpow_ofNat_inv_pow]
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

theorem isForwardAmplitude_branchCut : IsForwardAmplitude branchCutAmplitude := by
  refine ⟨?_, ?_, fun z hz => ?_, ⟨1, one_lt_two, 1, fun z _ => ?_⟩⟩
  · refine (continuousOn_const.mul (continuousOn_sqrt_upper.comp
      (continuousOn_id.sub continuousOn_const) fun z hz => ?_)).mul
      (continuousOn_sqrt_upper.comp (continuousOn_id.add continuousOn_const) fun z hz => ?_)
    · simpa using hz
    · simpa using hz
  · intro z (hz : 0 < z.im)
    have h1 : z - 1 ∈ slitPlane := Or.inr (by simpa using hz.ne')
    have h2 : z + 1 ∈ slitPlane := Or.inr (by simpa using hz.ne')
    exact (((differentiableAt_id.sub_const 1).cpow_const h1).const_mul I).mul
      ((differentiableAt_id.add_const 1).cpow_const h2) |>.differentiableWithinAt
  · have e1 : -conj z - 1 = -conj (z + 1) := by
      rw [map_add, map_one]
      ring
    have e2 : -conj z + 1 = -conj (z - 1) := by
      rw [map_sub, map_one]
      ring
    rw [branchCutAmplitude, branchCutAmplitude, e1, e2,
      sqrt_neg_conj (by simpa using hz), sqrt_neg_conj (by simpa using hz)]
    simp only [map_mul, conj_I]
    linear_combination (I * conj ((z + 1) ^ (2⁻¹ : ℂ)) * conj ((z - 1) ^ (2⁻¹ : ℂ))) * I_sq
  · have h1 : ‖z - 1‖ ≤ 1 + ‖z‖ := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_one, add_comm]
    have h2 : ‖z + 1‖ ≤ 1 + ‖z‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_one, add_comm]
    rw [branchCutAmplitude, norm_mul, norm_mul, norm_I, one_mul, norm_sqrt, norm_sqrt, one_mul,
      Real.rpow_one]
    refine (mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))

private theorem sqrt_ofReal {t : ℝ} (ht : 0 ≤ t) : (t : ℂ) ^ (2⁻¹ : ℂ) = (√t : ℝ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow ht]
  norm_num

/-- **The absorptive part**: zero on `[0, 1]` and `√(x² - 1)` above. -/
theorem absorptivePart_branchCut {x : ℝ} (hx : 0 ≤ x) :
    absorptivePart branchCutAmplitude x = if x ≤ 1 then 0 else √(x ^ 2 - 1) := by
  have h2 : (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [absorptivePart, branchCutAmplitude, h2, sqrt_ofReal (by linarith : 0 ≤ x + 1)]
  split_ifs with h
  · have e : (x : ℂ) - 1 = -conj ((1 - x : ℝ) : ℂ) := by
      rw [conj_ofReal]
      push_cast
      ring
    rw [e, sqrt_neg_conj (by simp), sqrt_ofReal (by linarith : 0 ≤ 1 - x), conj_ofReal,
      ← mul_assoc I I, I_mul_I, neg_one_mul, neg_mul, neg_im, ← ofReal_mul, ofReal_im, neg_zero]
  · have e : (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e, sqrt_ofReal (by linarith : 0 ≤ x - 1), mul_assoc, ← ofReal_mul, I_mul_im, ofReal_re,
      ← Real.sqrt_mul (by linarith : 0 ≤ x - 1)]
    congr 1
    ring

end PhysicsMath.ParticlePhysics.ForwardDispersion

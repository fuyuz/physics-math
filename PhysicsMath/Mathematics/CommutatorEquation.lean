module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A norm bound for the inhomogeneous commutator equation

Let `f` take values in a C*-algebra and satisfy `f' = i [L, f] + R` with `L t` self-adjoint. The
commutator term is an infinitesimal rotation `f ↦ e^{ihL} f e^{-ihL}`, which does not change the
norm, so only the source `R` can make `‖f‖` grow. Pure analysis; no physical assumption is used.
`L` need not be continuous, and no propagator of the time-dependent `L` is constructed.

## Main results
- `norm_le_add_integral_of_commutator`: `‖f t‖ ≤ ‖f 0‖ + ∫₀ᵗ ‖R‖` for `t ≥ 0`
-/

@[expose] public section

open scoped Topology
open Set Filter NormedSpace

namespace PhysicsMath.Mathematics

variable {𝔸 : Type*} [CStarAlgebra 𝔸]

/-- **The commutator equation**: if `f' = i [L, f] + R` with `L` self-adjoint and `R` continuous,
then `‖f t‖ ≤ ‖f 0‖ + ∫₀ᵗ ‖R s‖ ds` for `t ≥ 0`. -/
theorem norm_le_add_integral_of_commutator {f L R : ℝ → 𝔸} (hL : ∀ t, IsSelfAdjoint (L t))
    (hf : ∀ t, HasDerivAt f (Complex.I • (L t * f t - f t * L t) + R t) t)
    (hR : Continuous R) {t : ℝ} (ht : 0 ≤ t) :
    ‖f t‖ ≤ ‖f 0‖ + ∫ s in (0)..t, ‖R s‖ := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun s => (hf s).continuousAt
  refine image_le_of_liminf_slope_right_le_deriv_boundary (f := fun s => ‖f s‖) (a := 0) (b := t)
    (B := fun s => ‖f 0‖ + ∫ u in (0)..s, ‖R u‖) (B' := fun s => ‖R s‖)
    hfc.norm.continuousOn (by simp) ?_ ?_ ?_ (right_mem_Icc.2 ht)
  · exact (continuous_const.add (intervalIntegral.continuous_primitive
      (fun _ _ => hR.norm.intervalIntegrable _ _) 0)).continuousOn
  · exact fun x _ => ((hR.norm.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add
      _).hasDerivWithinAt
  intro x _ r hr
  -- compare `f (x + h)` with the rotated value `e^{ihL} f(x) e^{-ihL} + h R x`
  set K : 𝔸 := Complex.I • L x with hK
  set g : ℝ → 𝔸 := fun h => exp (h • K) * f x * exp (h • -K) + h • R x with hg
  have hg0 : g 0 = f x := by simp [hg]
  have hg' : HasDerivAt g (Complex.I • (L x * f x - f x * L x) + R x) 0 := by
    have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) K (0 : ℝ)
    have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-K) (0 : ℝ)
    refine (((h1.mul_const (f x)).mul h2).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (R x))).congr_deriv ?_
    simp only [zero_smul, neg_zero, exp_zero, mul_one, one_mul, one_smul, mul_neg, hK,
      smul_mul_assoc, mul_smul_comm, sub_eq_add_neg, smul_add, smul_neg]
  have hbound : ∀ h : ℝ, 0 ≤ h → ‖g h‖ ≤ ‖f x‖ + h * ‖R x‖ := by
    intro h hh
    have hsa : IsSelfAdjoint (h • L x) := (IsSelfAdjoint.all h).smul (hL x)
    set U := selfAdjoint.expUnitary (⟨h • L x, hsa⟩ : selfAdjoint 𝔸) with hU
    have h1 : exp (h • K) = (U : 𝔸) := by
      rw [hU, selfAdjoint.expUnitary_coe, hK, smul_comm]
    have h2 : exp (h • -K) = star (U : 𝔸) := by
      rw [← h1, star_exp, star_smul, star_trivial, hK, star_smul, (hL x).star_eq, Complex.star_def,
        Complex.conj_I, neg_smul]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
    · rw [h1, h2, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
        CStarRing.norm_coe_unitary_mul]
    · rw [norm_smul, Real.norm_of_nonneg hh]
  have hfg : HasDerivAt (fun h => f (x + h) - g h) 0 0 := by
    have h1 : HasDerivAt (fun h => f (x + h)) (Complex.I • (L x * f x - f x * L x) + R x) 0 :=
      HasDerivAt.comp_const_add x 0 (by rw [add_zero]; exact hf x)
    exact (h1.sub hg').congr_deriv (sub_self _)
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖h⁻¹ • (f (x + h) - g h)‖ < r - ‖R x‖ := by
    have h1 := hfg.tendsto_slope_zero_right
    simp only [zero_add, add_zero, hg0, sub_self, sub_zero] at h1
    have h2 := h1.norm
    rw [norm_zero] at h2
    exact h2.eventually (Iio_mem_nhds (sub_pos.2 hr))
  apply Filter.Eventually.frequently
  have hshift : Tendsto (fun z => z - x) (𝓝[>] x) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_id.sub continuous_const).tendsto' x 0 (sub_self x)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using sub_pos.2 (mem_Ioi.1 hz)
  filter_upwards [hshift.eventually hsmall, self_mem_nhdsWithin] with z hz hzx
  have hh : 0 < z - x := sub_pos.2 (mem_Ioi.1 hzx)
  rw [add_sub_cancel, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le)] at hz
  have h1 : ‖f z‖ - ‖f x‖ ≤ ‖f z - g (z - x)‖ + (z - x) * ‖R x‖ := by
    have h2 := norm_le_norm_add_norm_sub' (f z) (g (z - x))
    have h3 := hbound _ hh.le
    linarith
  rw [slope_def_field, div_lt_iff₀ hh]
  rw [inv_mul_lt_iff₀ hh] at hz
  linarith

end PhysicsMath.Mathematics

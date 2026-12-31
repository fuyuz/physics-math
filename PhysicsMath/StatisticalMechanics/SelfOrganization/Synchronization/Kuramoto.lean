module

public import PhysicsMath.Mathematics.AntisymmetricSum
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.GlobalFlow

/-!
# Kuramoto's model of coupled oscillators

`N` oscillators with phases `θ i` and natural frequencies `ω i`, each coupled to all others:
`θ i' = ω i + (K/N) ∑ j sin (θ j - θ i)`. This is the description of the system (an input), not
derived here from the equations of particular oscillators.

## Physical assumptions
None.

## Main definitions
- `kuramotoField`, `IsKuramotoSolution`, `orderParameter`, `kuramotoPotential`

## Main results
- `exists_isKuramotoSolution`, `IsKuramotoSolution.unique`: one solution for all times
- `kuramotoField_eq_meanField`: `θ i' = ω i + K r sin (ψ - θ i)` with `r e^{iψ}` the order
  parameter
- `IsKuramotoSolution.meanPhase_eq`: the mean phase moves with the mean frequency
- `IsKuramotoSolution.hasDerivAt_potential`: the motion is a gradient flow

## References
- Y. Kuramoto, *Self-entrainment of a population of coupled non-linear oscillators*,
  Lecture Notes in Physics **39**, 420 (1975)
- S. H. Strogatz, *From Kuramoto to Crawford*, Physica D **143**, 1 (2000)
-/

@[expose] public section

open Real Set
open scoped NNReal

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open Mathematics

variable {ι : Type*} [Fintype ι] {ω : ι → ℝ} {K : ℝ} {θ θ' : ℝ → ι → ℝ}

/-- The pull `(1/N) ∑ j sin (θ j - θ i)` of all oscillators on the oscillator `i`. -/
noncomputable def coupling (x : ι → ℝ) (i : ι) : ℝ :=
  (∑ j, sin (x j - x i)) / Fintype.card ι

/-- The right-hand side of Kuramoto's model. -/
noncomputable def kuramotoField (ω : ι → ℝ) (K : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ω i + K * coupling x i

/-- `θ` solves **Kuramoto's model** at all times. -/
def IsKuramotoSolution (ω : ι → ℝ) (K : ℝ) (θ : ℝ → ι → ℝ) : Prop :=
  ∀ t, HasDerivAt θ (kuramotoField ω K (θ t)) t

/-- The **mean frequency** `(1/N) ∑ ω i`. -/
noncomputable def meanValue (ω : ι → ℝ) : ℝ := (∑ i, ω i) / Fintype.card ι

theorem abs_coupling_sub_le (x y : ι → ℝ) (i : ι) :
    |coupling x i - coupling y i| ≤ 2 * dist x y := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  rw [coupling, coupling, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hN,
    div_le_iff₀ hN]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ j ∈ Finset.univ, |sin (x j - x i) - sin (y j - y i)| ≤ 2 * dist x y := fun j _ => by
    have h1 := lipschitzWith_sin.dist_le_mul (x j - x i) (y j - y i)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h1
    have h2 := dist_le_pi_dist x y j
    have h3 := dist_le_pi_dist x y i
    rw [Real.dist_eq] at h2 h3
    refine h1.trans ?_
    rw [show x j - x i - (y j - y i) = (x j - y j) - (x i - y i) by ring]
    exact (abs_sub _ _).trans (by linarith)
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem lipschitzWith_kuramotoField (ω : ι → ℝ) (K : ℝ) :
    LipschitzWith (‖K‖₊ * 2) (kuramotoField ω K) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, mul_assoc, Real.dist_eq, kuramotoField,
    kuramotoField, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_coupling_sub_le x y i) (abs_nonneg _)

/-- There is a solution for all times from every initial state. -/
theorem exists_isKuramotoSolution (ω : ι → ℝ) (K : ℝ) (x₀ : ι → ℝ) :
    ∃ θ, θ 0 = x₀ ∧ IsKuramotoSolution ω K θ := by
  obtain ⟨Z, _, h0, h⟩ := exists_isTame_flow (P := ι → ℝ) (b := fun _ => kuramotoField ω K)
    ((lipschitzWith_kuramotoField ω K).continuous.comp continuous_snd)
    fun _ => lipschitzWith_kuramotoField ω K
  exact ⟨fun t => Z t x₀, h0 x₀, h x₀⟩

namespace IsKuramotoSolution

/-- The solution is determined by its initial state. -/
theorem unique (h : IsKuramotoSolution ω K θ) (h' : IsKuramotoSolution ω K θ')
    (h0 : θ 0 = θ' 0) : θ = θ' :=
  ODE_solution_unique_univ (v := fun _ => kuramotoField ω K) (s := fun _ => univ) (t₀ := 0)
    (fun _ => (lipschitzWith_kuramotoField ω K).lipschitzOnWith) (fun t => ⟨h t, mem_univ _⟩)
    (fun t => ⟨h' t, mem_univ _⟩) h0

theorem continuous (h : IsKuramotoSolution ω K θ) : Continuous θ :=
  continuous_iff_continuousAt.mpr fun t => (h t).continuousAt

theorem hasDerivAt_apply (h : IsKuramotoSolution ω K θ) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => θ s i) (kuramotoField ω K (θ t) i) t :=
  hasDerivAt_pi.mp (h t) i

end IsKuramotoSolution

/-- A double sum of an antisymmetric expression vanishes. -/
theorem sum_coupling (x : ι → ℝ) : ∑ i, coupling x i = 0 := by
  unfold coupling
  rw [← Finset.sum_div]
  have h : ∑ i, ∑ j, sin (x j - x i) = -∑ i, ∑ j, sin (x j - x i) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← sin_neg, neg_sub]
  rw [show ∑ i, ∑ j, sin (x j - x i) = 0 by linarith, zero_div]

theorem sum_kuramotoField (ω : ι → ℝ) (K : ℝ) (x : ι → ℝ) :
    ∑ i, kuramotoField ω K x i = ∑ i, ω i := by
  simp only [kuramotoField, Finset.sum_add_distrib, ← Finset.mul_sum, sum_coupling, mul_zero,
    add_zero]

/-- **The mean phase moves with the mean frequency.** -/
theorem IsKuramotoSolution.meanPhase_eq (h : IsKuramotoSolution ω K θ) (t : ℝ) :
    meanValue (θ t) = meanValue (θ 0) + t * meanValue ω := by
  have hd : ∀ s, HasDerivAt (fun s => (∑ i, θ s i) - s * ∑ i, ω i) 0 s := fun s => by
    refine ((HasDerivAt.fun_sum fun i _ => h.hasDerivAt_apply s i).sub
      ((hasDerivAt_id s).mul_const (∑ i, ω i))).congr_deriv ?_
    rw [sum_kuramotoField, one_mul, sub_self]
  have h1 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [zero_mul, sub_zero, sub_eq_iff_eq_add] at h1
  rw [meanValue, meanValue, meanValue, h1]
  ring

/-! ### The order parameter -/

/-- The **order parameter** `r e^{iψ} = (1/N) ∑ j e^{iθ j}`. -/
noncomputable def orderParameter (x : ι → ℝ) : ℂ :=
  (∑ j, Complex.exp (x j * Complex.I)) / Fintype.card ι

theorem re_orderParameter (x : ι → ℝ) :
    (orderParameter x).re = (∑ j, cos (x j)) / Fintype.card ι := by
  simp only [orderParameter, Complex.div_natCast_re, Complex.re_sum,
    Complex.exp_ofReal_mul_I_re]

theorem im_orderParameter (x : ι → ℝ) :
    (orderParameter x).im = (∑ j, sin (x j)) / Fintype.card ι := by
  simp only [orderParameter, Complex.div_natCast_im, Complex.im_sum,
    Complex.exp_ofReal_mul_I_im]

/-- The coupling is the pull of the order parameter alone: `r sin (ψ - θ i)`. -/
theorem coupling_eq_orderParameter (x : ι → ℝ) (i : ι) :
    coupling x i = ‖orderParameter x‖ * sin ((orderParameter x).arg - x i) := by
  rw [sin_sub, mul_sub, ← mul_assoc, ← mul_assoc, Complex.norm_mul_sin_arg,
    Complex.norm_mul_cos_arg, re_orderParameter, im_orderParameter, coupling, div_mul_eq_mul_div,
    div_mul_eq_mul_div, ← sub_div, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [sin_sub]

/-- **The mean-field form** of Kuramoto's model: `θ i' = ω i + K r sin (ψ - θ i)`. -/
theorem kuramotoField_eq_meanField (ω : ι → ℝ) (K : ℝ) (x : ι → ℝ) (i : ι) :
    kuramotoField ω K x i
      = ω i + K * ‖orderParameter x‖ * sin ((orderParameter x).arg - x i) := by
  rw [kuramotoField, coupling_eq_orderParameter, mul_assoc]

/-! ### The gradient flow -/

/-- The potential `(K/2N) ∑ i j (1 - cos (θ j - θ i)) - ∑ i ω i θ i`. -/
noncomputable def kuramotoPotential (ω : ι → ℝ) (K : ℝ) (x : ι → ℝ) : ℝ :=
  K / (2 * Fintype.card ι) * ∑ i, ∑ j, (1 - cos (x j - x i)) - ∑ i, ω i * x i

/-- Symmetrization of a sum with antisymmetric coefficients. -/
theorem sum_mul_sum_antisymm (a : ι → ℝ) {g : ι → ι → ℝ} (hg : ∀ i j, g j i = -g i j) :
    ∑ i, ∑ j, (a i - a j) * g i j = 2 * ∑ i, a i * ∑ j, g i j := by
  have h : ∑ i, ∑ j, (a i + a j) * g i j = 0 :=
    Mathematics.sum_sum_antisymm (M := ℝ) _ fun i j => by rw [hg, mul_neg, add_comm]
  have e : ∑ i, ∑ j, (a i - a j) * g i j
      = 2 * (∑ i, a i * ∑ j, g i j) - ∑ i, ∑ j, (a i + a j) * g i j := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, h, sub_zero]

/-- **The motion is a gradient flow**: the potential decreases at the rate `∑ i (θ i')²`. -/
theorem IsKuramotoSolution.hasDerivAt_potential (h : IsKuramotoSolution ω K θ) (t : ℝ) :
    HasDerivAt (fun s => kuramotoPotential ω K (θ s))
      (-∑ i, kuramotoField ω K (θ t) i ^ 2) t := by
  have hd := h.hasDerivAt_apply t
  set v := kuramotoField ω K (θ t) with hv
  have h1 : HasDerivAt (fun s => ∑ i, ∑ j, (1 - cos (θ s j - θ s i)))
      (∑ i, ∑ j, sin (θ t j - θ t i) * (v j - v i)) t := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    refine (((hd j).sub (hd i)).cos.const_sub 1).congr_deriv ?_
    rw [Pi.sub_apply, neg_mul, neg_neg]
  have h2 : HasDerivAt (fun s => ∑ i, ω i * θ s i) (∑ i, ω i * v i) t :=
    HasDerivAt.fun_sum fun i _ => (hd i).const_mul (ω i)
  refine ((h1.const_mul (K / (2 * Fintype.card ι))).sub h2).congr_deriv ?_
  have h3 : ∑ i, ∑ j, sin (θ t j - θ t i) * (v j - v i)
      = -(2 * ∑ i, v i * ∑ j, sin (θ t j - θ t i)) := by
    rw [← sum_mul_sum_antisymm v (g := fun i j => sin (θ t j - θ t i))
      (fun i j => by rw [← sin_neg, neg_sub]), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h3, Finset.mul_sum, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h4 : v i = ω i + K * ((∑ j, sin (θ t j - θ t i)) / Fintype.card ι) := rfl
  linear_combination v i * h4

end PhysicsMath.StatisticalMechanics.SelfOrganization

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The heat equation on the circle

A solution of `∂ₜu = ∂²u` with period `1` and a bounded fourth derivative, the error of the second
difference quotient for it, and its existence for every initial value with four continuous
derivatives: the Gaussian average `u(t, x) = ∫ φ(z) u₀(x + √(2t) z) dz`. Pure analysis; no
physical assumption is used.

## Main definitions
- `IsPeriodicHeatSolution u u₂ M`
- `periodicHeat u₀`

## Main results
- `IsPeriodicHeatSolution.abs_secondDifference_le`: `|u(x+h) + u(x-h) - 2u(x) - h² ∂²u| ≤ M h⁴/12`
- `exists_isPeriodicHeatSolution`

## References
- L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), §2.3
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped Topology

namespace PhysicsMath.Mathematics

/-- A solution of the heat equation `∂ₜu = u₂ = ∂²u` for `t ≥ 0` with period `1` in space and a
fourth space derivative bounded by `M`. -/
structure IsPeriodicHeatSolution (u u₂ : ℝ → ℝ → ℝ) (M : ℝ) : Prop where
  /-- The solution has period `1`. -/
  periodic : ∀ t, 0 ≤ t → Periodic (u t) 1
  /-- `u₂` is the second space derivative, and the fourth one is bounded by `M`. -/
  derivatives : ∀ t, 0 ≤ t → ∃ u₁ u₃ u₄ : ℝ → ℝ,
    (∀ x, HasDerivAt (u t) (u₁ x) x) ∧ (∀ x, HasDerivAt u₁ (u₂ t x) x) ∧
      (∀ x, HasDerivAt (u₂ t) (u₃ x) x) ∧ (∀ x, HasDerivAt u₃ (u₄ x) x) ∧ ∀ x, |u₄ x| ≤ M
  /-- The second derivative is continuous in time. -/
  continuous_time : ∀ x, ContinuousOn (fun t => u₂ t x) (Ici 0)
  /-- The heat equation. -/
  heat : ∀ x t, 0 ≤ t → HasDerivWithinAt (fun s => u s x) (u₂ t x) (Ici 0) t

/-- A function that vanishes at `0` with `|F'(h)| ≤ C hᵏ` is at most `C hᵏ⁺¹/(k+1)`. -/
private theorem abs_le_of_abs_deriv_le_pow {F F' : ℝ → ℝ} {C : ℝ} {k : ℕ}
    (hF : ∀ h, HasDerivAt F (F' h) h) (h0 : F 0 = 0) (hF' : ∀ h, 0 ≤ h → |F' h| ≤ C * h ^ k)
    {h : ℝ} (hh : 0 ≤ h) : |F h| ≤ C * h ^ (k + 1) / (k + 1) := by
  have hB : ∀ x : ℝ, HasDerivAt (fun x => C * x ^ (k + 1) / (k + 1)) (C * x ^ k) x := fun x => by
    refine (((hasDerivAt_pow (k + 1) x).const_mul C).div_const _).congr_deriv ?_
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [← Real.norm_eq_abs]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := F) (f' := F') (a := 0) (b := h)
    (fun x _ => (hF x).continuousAt.continuousWithinAt) (fun x _ => (hF x).hasDerivWithinAt)
    ?_ hB (fun x hx => ?_) ⟨hh, le_rfl⟩
  · rw [h0, norm_zero, zero_pow (Nat.succ_ne_zero k), mul_zero, zero_div]
  · exact hF' x hx.1

/-- **The error of the second difference** of a function with bounded fourth derivative. -/
theorem abs_secondDifference_le {g g₁ g₂ g₃ g₄ : ℝ → ℝ} {M : ℝ}
    (h₁ : ∀ x, HasDerivAt g (g₁ x) x) (h₂ : ∀ x, HasDerivAt g₁ (g₂ x) x)
    (h₃ : ∀ x, HasDerivAt g₂ (g₃ x) x) (h₄ : ∀ x, HasDerivAt g₃ (g₄ x) x)
    (hM : ∀ x, |g₄ x| ≤ M) (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |g (x + h) + g (x - h) - 2 * g x - h ^ 2 * g₂ x| ≤ M * h ^ 4 / 12 := by
  have plus : ∀ (f f' : ℝ → ℝ), (∀ y, HasDerivAt f (f' y) y) → ∀ s,
      HasDerivAt (fun s => f (x + s)) (f' (x + s)) s := fun f f' hf s =>
    (hf (x + s)).comp_const_add x s
  have minus : ∀ (f f' : ℝ → ℝ), (∀ y, HasDerivAt f (f' y) y) → ∀ s,
      HasDerivAt (fun s => f (x - s)) (-f' (x - s)) s := fun f f' hf s =>
    (hf (x - s)).comp_const_sub x s
  -- the third derivative of the difference
  have b₃ : ∀ s, 0 ≤ s → |g₃ (x + s) - g₃ (x - s)| ≤ 2 * M * s ^ 1 / ((0 : ℕ) + 1) * 1 := by
    intro s hs
    have := abs_le_of_abs_deriv_le_pow (F := fun s => g₃ (x + s) - g₃ (x - s))
      (F' := fun s => g₄ (x + s) + g₄ (x - s)) (C := 2 * M) (k := 0)
      (fun s => ((plus _ _ h₄ s).sub (minus _ _ h₄ s)).congr_deriv (sub_neg_eq_add _ _))
      (by rw [add_zero, sub_zero, sub_self])
      (fun s _ => (abs_add_le _ _).trans (by rw [pow_zero]; linarith [hM (x + s), hM (x - s)])) hs
    simpa using this
  have b₂ : ∀ s, 0 ≤ s → |g₂ (x + s) + g₂ (x - s) - 2 * g₂ x| ≤ M * s ^ 2 := by
    intro s hs
    have := abs_le_of_abs_deriv_le_pow (F := fun s => g₂ (x + s) + g₂ (x - s) - 2 * g₂ x)
      (F' := fun s => g₃ (x + s) - g₃ (x - s)) (C := 2 * M) (k := 1)
      (fun s => (((plus _ _ h₃ s).add (minus _ _ h₃ s)).sub_const _).congr_deriv
        (by ring))
      (by rw [add_zero, sub_zero]; ring)
      (fun s hs => (b₃ s hs).trans_eq (by rw [Nat.cast_zero]; ring)) hs
    refine this.trans_eq ?_
    rw [Nat.cast_one]
    ring
  have b₁ : ∀ s, 0 ≤ s → |g₁ (x + s) - g₁ (x - s) - 2 * s * g₂ x| ≤ M / 3 * s ^ 3 := by
    intro s hs
    have := abs_le_of_abs_deriv_le_pow (F := fun s => g₁ (x + s) - g₁ (x - s) - 2 * s * g₂ x)
      (F' := fun s => g₂ (x + s) + g₂ (x - s) - 2 * g₂ x) (C := M) (k := 2)
      (fun s => (((plus _ _ h₂ s).sub (minus _ _ h₂ s)).sub
        (((hasDerivAt_id s).const_mul 2).mul_const (g₂ x))).congr_deriv (by ring))
      (by rw [add_zero, sub_zero]; ring) b₂ hs
    refine this.trans_eq ?_
    rw [Nat.cast_ofNat]
    ring
  have := abs_le_of_abs_deriv_le_pow
    (F := fun s => g (x + s) + g (x - s) - 2 * g x - s ^ 2 * g₂ x)
    (F' := fun s => g₁ (x + s) - g₁ (x - s) - 2 * s * g₂ x) (C := M / 3) (k := 3)
    (fun s => ((((plus _ _ h₁ s).add (minus _ _ h₁ s)).sub_const _).sub
      ((hasDerivAt_pow 2 s).mul_const (g₂ x))).congr_deriv
        (by rw [Nat.cast_ofNat]; ring))
    (by rw [add_zero, sub_zero]; ring) b₁ hh
  refine this.trans_eq ?_
  rw [Nat.cast_ofNat]
  ring

/-- The second difference quotient of a periodic heat solution approximates `∂²u`. -/
theorem IsPeriodicHeatSolution.abs_secondDifference_le {u u₂ : ℝ → ℝ → ℝ} {M : ℝ}
    (hu : IsPeriodicHeatSolution u u₂ M) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |u t (x + h) + u t (x - h) - 2 * u t x - h ^ 2 * u₂ t x| ≤ M * h ^ 4 / 12 := by
  obtain ⟨u₁, u₃, u₄, h₁, h₂, h₃, h₄, hM⟩ := hu.derivatives t ht
  exact PhysicsMath.Mathematics.abs_secondDifference_le h₁ h₂ h₃ h₄ hM x hh

/-! ### Existence: the Gaussian average -/

/-- The average `∫ φ(z) g(x + s z) dz` with the standard Gaussian density `φ`. -/
noncomputable def gaussianAverage (g : ℝ → ℝ) (s x : ℝ) : ℝ :=
  ∫ z, gaussianPDFReal 0 1 z * g (x + s * z)

/-- The solution of the heat equation with the initial value `g`. -/
noncomputable def periodicHeat (g : ℝ → ℝ) (t x : ℝ) : ℝ := gaussianAverage g (√(2 * t)) x

private theorem pdf_eq (z : ℝ) :
    gaussianPDFReal 0 1 z = (√(2 * π))⁻¹ * exp (-z ^ 2 / 2) := by
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]

private theorem hasDerivAt_pdf (z : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(z * gaussianPDFReal 0 1 z)) z := by
  have h : gaussianPDFReal 0 1 = fun z => (√(2 * π))⁻¹ * exp (-z ^ 2 / 2) := funext pdf_eq
  rw [h]
  refine ((((hasDerivAt_pow 2 z).fun_neg.div_const 2).exp).const_mul _).congr_deriv ?_
  rw [Nat.cast_ofNat]
  ring

private theorem integrable_mul_pdf : Integrable fun z => z * gaussianPDFReal 0 1 z := by
  refine ((integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
    (√(2 * π))⁻¹).congr (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [pdf_eq, show -(1 / 2) * z ^ 2 = -z ^ 2 / 2 by ring]
  ring

variable {g g' g'' : ℝ → ℝ} {C : ℝ}

private theorem integrable_pdf_mul (hg : Continuous g) (hC : ∀ x, |g x| ≤ C) (s x : ℝ) :
    Integrable fun z => gaussianPDFReal 0 1 z * g (x + s * z) := by
  refine (integrable_gaussianPDFReal 0 1).mul_bdd (c := C)
    (hg.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  exact hC _

private theorem abs_gaussianAverage_le (hC : ∀ x, |g x| ≤ C) (s x : ℝ) :
    |gaussianAverage g s x| ≤ C := by
  have h := norm_integral_le_of_norm_le (μ := volume)
    (f := fun z => gaussianPDFReal 0 1 z * g (x + s * z))
    (g := fun z => C * gaussianPDFReal 0 1 z) ((integrable_gaussianPDFReal 0 1).const_mul C)
    (Eventually.of_forall fun z => by
      rw [norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 z), mul_comm]
      exact mul_le_mul_of_nonneg_right (hC _) (gaussianPDFReal_nonneg 0 1 z))
  rwa [integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one] at h

private theorem continuous_gaussianAverage (hg : Continuous g) (hC : ∀ x, |g x| ≤ C) (x : ℝ) :
    Continuous fun s => gaussianAverage g s x := by
  refine continuous_of_dominated (bound := fun z => C * gaussianPDFReal 0 1 z)
    (fun s => (integrable_pdf_mul hg hC s x).aestronglyMeasurable)
    (fun s => Eventually.of_forall fun z => ?_) ((integrable_gaussianPDFReal 0 1).const_mul C)
    (Eventually.of_forall fun z => by fun_prop)
  rw [norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 z), mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _) (gaussianPDFReal_nonneg 0 1 z)

/-- The derivative in `x` passes to the function. -/
private theorem hasDerivAt_gaussianAverage_space {C' : ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : Continuous g') (hC : ∀ x, |g x| ≤ C) (hC' : ∀ x, |g' x| ≤ C') (s x : ℝ) :
    HasDerivAt (fun y => gaussianAverage g s y) (gaussianAverage g' s x) x := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun y => (hg y).continuousAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (x₀ := x)
    (F := fun y z => gaussianPDFReal 0 1 z * g (y + s * z))
    (F' := fun y z => gaussianPDFReal 0 1 z * g' (y + s * z))
    (bound := fun z => C' * gaussianPDFReal 0 1 z) univ_mem
    (Eventually.of_forall fun y => (integrable_pdf_mul hgc hC s y).aestronglyMeasurable)
    (integrable_pdf_mul hgc hC s x) (integrable_pdf_mul hg' hC' s x).aestronglyMeasurable
    (Eventually.of_forall fun z y _ => by
      rw [norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 z), mul_comm]
      exact mul_le_mul_of_nonneg_right (hC' _) (gaussianPDFReal_nonneg 0 1 z))
    ((integrable_gaussianPDFReal 0 1).const_mul C')
    (Eventually.of_forall fun z y _ =>
      ((hg (y + s * z)).comp_add_const y (s * z)).const_mul _)).2

/-- **Integration by parts against the Gaussian density** (Stein): the derivative in the width `s`
is `s` times the average of the second derivative. -/
private theorem hasDerivAt_gaussianAverage_width {C' C'' : ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : ∀ x, HasDerivAt g' (g'' x) x) (hg'' : Continuous g'') (hC : ∀ x, |g x| ≤ C)
    (hC' : ∀ x, |g' x| ≤ C') (hC'' : ∀ x, |g'' x| ≤ C'') (s x : ℝ) :
    HasDerivAt (fun r => gaussianAverage g r x) (s * gaussianAverage g'' s x) s := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun y => (hg y).continuousAt
  have hg'c : Continuous g' := continuous_iff_continuousAt.2 fun y => (hg' y).continuousAt
  have hbound : ∀ r z, ‖z * gaussianPDFReal 0 1 z * g' (x + r * z)‖
      ≤ C' * ‖z * gaussianPDFReal 0 1 z‖ := fun r z => by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC' _) (norm_nonneg _)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (x₀ := s)
    (F := fun r z => gaussianPDFReal 0 1 z * g (x + r * z))
    (F' := fun r z => z * gaussianPDFReal 0 1 z * g' (x + r * z))
    (bound := fun z => C' * ‖z * gaussianPDFReal 0 1 z‖) univ_mem
    (Eventually.of_forall fun r => (integrable_pdf_mul hgc hC r x).aestronglyMeasurable)
    (integrable_pdf_mul hgc hC s x)
    (integrable_mul_pdf.aestronglyMeasurable.mul
      (hg'c.comp (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun z r _ => hbound r z)
    (integrable_mul_pdf.norm.const_mul C')
    (Eventually.of_forall fun z r _ => by
      have h1 : HasDerivAt (fun r => x + r * z) z r := by
        simpa using ((hasDerivAt_id r).mul_const z).const_add x
      exact (((hg (x + r * z)).comp r h1).const_mul _).congr_deriv (by ring))).2
  refine h.congr_deriv ?_
  have hchain : ∀ z, HasDerivAt (fun z => g' (x + s * z)) (s * g'' (x + s * z)) z := fun z => by
    have h1 : HasDerivAt (fun z => x + s * z) s z := by
      simpa using ((hasDerivAt_id z).const_mul s).const_add x
    exact ((hg' (x + s * z)).comp z h1).congr_deriv (mul_comm _ _)
  have i1 : Integrable fun z => g' (x + s * z) * -(z * gaussianPDFReal 0 1 z) := by
    refine integrable_mul_pdf.neg.bdd_mul (c := C')
      (hg'c.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    exact hC' _
  have i2 : Integrable fun z => s * g'' (x + s * z) * gaussianPDFReal 0 1 z := by
    refine ((integrable_pdf_mul hg'' hC'' s x).const_mul s).congr
      (Eventually.of_forall fun z => ?_)
    dsimp only
    ring
  have i3 : Integrable fun z => g' (x + s * z) * gaussianPDFReal 0 1 z :=
    (integrable_pdf_mul hg'c hC' s x).congr (Eventually.of_forall fun z => mul_comm _ _)
  have parts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun z => g' (x + s * z)) (v := gaussianPDFReal 0 1)
    (u' := fun z => s * g'' (x + s * z)) (v' := fun z => -(z * gaussianPDFReal 0 1 z))
    (fun z _ => hchain z) (fun z _ => hasDerivAt_pdf z) i1 i2 i3
  have e1 : ∫ z, g' (x + s * z) * -(z * gaussianPDFReal 0 1 z)
      = -∫ z, z * gaussianPDFReal 0 1 z * g' (x + s * z) := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  have e2 : ∫ z, s * g'' (x + s * z) * gaussianPDFReal 0 1 z = s * gaussianAverage g'' s x := by
    rw [gaussianAverage, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  rw [e1, e2, neg_inj] at parts
  exact parts

private theorem periodic_gaussianAverage (hg : Periodic g 1) (s : ℝ) :
    Periodic (gaussianAverage g s) 1 := fun x => by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [add_right_comm, hg]

private theorem exists_bound (hg : Periodic g 1) (hc : Continuous g) : ∃ C, ∀ x, |g x| ≤ C := by
  obtain ⟨C, hC⟩ := (hg.isBounded_of_continuous one_ne_zero hc).exists_norm_le
  exact ⟨C, fun x => hC _ (mem_range_self x)⟩

private theorem periodic_deriv (hg : Periodic g 1) : Periodic (deriv g) 1 := fun x => by
  have h : (fun y => g (y + 1)) = g := funext hg
  rw [← deriv_comp_add_const, h]

/-- **Every initial value with period `1` and four continuous derivatives has a periodic solution of
the heat equation** with a bounded fourth derivative. -/
theorem exists_isPeriodicHeatSolution {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) (hp : Periodic g 1) :
    ∃ (u₂ : ℝ → ℝ → ℝ) (M : ℝ), IsPeriodicHeatSolution (periodicHeat g) u₂ M ∧
      periodicHeat g 0 = g ∧ ∀ x, Continuous fun t => periodicHeat g t x := by
  set d : ℕ → ℝ → ℝ := fun k => deriv^[k] g with hd
  have hsucc : ∀ k, d (k + 1) = deriv (d k) := fun k => iterate_succ_apply' deriv k g
  have hsmooth : ∀ k ≤ 4, ContDiff ℝ (4 - k : ℕ) (d k) := by
    intro k hk
    refine ContDiff.iterate_deriv' (4 - k) k ?_
    rwa [Nat.sub_add_cancel hk]
  have hcont : ∀ k ≤ 4, Continuous (d k) := fun k hk => (hsmooth k hk).continuous
  have hder : ∀ k < 4, ∀ x, HasDerivAt (d k) (d (k + 1) x) x := fun k hk x => by
    rw [hsucc]
    refine ((hsmooth k hk.le).differentiable ?_ x).hasDerivAt
    exact_mod_cast (Nat.sub_pos_of_lt hk).ne'
  have hper : ∀ k, Periodic (d k) 1 := by
    intro k
    induction k with
    | zero => exact hp
    | succ k ih =>
      rw [hsucc]
      exact periodic_deriv ih
  have hb : ∀ k ≤ 4, ∃ C, ∀ x, |d k x| ≤ C := fun k hk => exists_bound (hper k) (hcont k hk)
  obtain ⟨C0, h0⟩ := hb 0 (by omega)
  obtain ⟨C1, h1⟩ := hb 1 (by omega)
  obtain ⟨C2, h2⟩ := hb 2 (by omega)
  obtain ⟨C3, h3⟩ := hb 3 (by omega)
  obtain ⟨C4, h4⟩ := hb 4 le_rfl
  have hg0 : d 0 = g := rfl
  have space : ∀ (k : ℕ) (s : ℝ) (C C' : ℝ), k < 4 → (∀ x, |d k x| ≤ C) →
      (∀ x, |d (k + 1) x| ≤ C') → ∀ x,
      HasDerivAt (gaussianAverage (d k) s) (gaussianAverage (d (k + 1)) s x) x :=
    fun k s C C' hk hC hC' x =>
      hasDerivAt_gaussianAverage_space (hder k hk) (hcont (k + 1) hk) hC hC' s x
  have hzero : periodicHeat g 0 = g := by
    funext x
    simp only [periodicHeat, gaussianAverage, mul_zero, sqrt_zero, zero_mul, add_zero]
    rw [integral_mul_const, integral_gaussianPDFReal_eq_one 0 one_ne_zero, one_mul]
  have hcontt : ∀ (k : ℕ) (C : ℝ), k ≤ 4 → (∀ x, |d k x| ≤ C) → ∀ x,
      Continuous fun t => periodicHeat (d k) t x := fun k C hk hC x =>
    (continuous_gaussianAverage (hcont k hk) hC x).comp (by fun_prop)
  have htime : ∀ x t, 0 < t →
      HasDerivAt (fun r => periodicHeat g r x) (periodicHeat (d 2) t x) t := by
    intro x t ht
    have hs : 0 < √(2 * t) := sqrt_pos.2 (by positivity)
    have hw := hasDerivAt_gaussianAverage_width (g := d 0) (g' := d 1) (g'' := d 2)
      (hder 0 (by omega)) (hder 1 (by omega)) (hcont 2 (by omega)) h0 h1 h2 (√(2 * t)) x
    have hr : HasDerivAt (fun r => √(2 * r)) (√(2 * t))⁻¹ t := by
      refine (((hasDerivAt_id t).const_mul 2).sqrt (by simpa using ht.ne')).congr_deriv ?_
      have hs' := hs.ne'
      simp only [id, mul_one]
      field_simp
    refine (hw.comp t hr).congr_deriv ?_
    rw [periodicHeat, mul_right_comm, mul_inv_cancel₀ hs.ne', one_mul]
  refine ⟨periodicHeat (d 2), C4, ⟨fun t _ => periodic_gaussianAverage hp _, fun t _ => ?_,
    fun x => (hcontt 2 C2 (by omega) h2 x).continuousOn, fun x t ht => ?_⟩, hzero, fun x => hg0 ▸
      hcontt 0 C0 (by omega) h0 x⟩
  · set s := √(2 * t)
    exact ⟨gaussianAverage (d 1) s, gaussianAverage (d 3) s, gaussianAverage (d 4) s,
      space 0 s C0 C1 (by omega) h0 h1, space 1 s C1 C2 (by omega) h1 h2,
      space 2 s C2 C3 (by omega) h2 h3, space 3 s C3 C4 (by omega) h3 h4,
      abs_gaussianAverage_le h4 s⟩
  · rcases ht.eq_or_lt with rfl | ht
    · refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
        (fun r hr => (htime x r hr).differentiableAt.differentiableWithinAt)
        (hg0 ▸ hcontt 0 C0 (by omega) h0 x).continuousWithinAt self_mem_nhdsWithin ?_
      refine ((hcontt 2 C2 (by omega) h2 x).continuousWithinAt (s := Ioi 0)).tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (htime x r hr).deriv.symm
    · exact (htime x t ht).hasDerivWithinAt

end PhysicsMath.Mathematics

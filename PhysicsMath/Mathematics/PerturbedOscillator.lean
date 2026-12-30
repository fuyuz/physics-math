module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A harmonic oscillator with a small force, in the variable of its phase

A pair `z, y` with `z' = θ' y`, `y' = -θ' z + f`, where the force is small compared with the
solution itself, `‖f‖ ≤ μ (c + ‖z‖)`, stays close to zero: by variation of constants and
Gronwall's inequality. No physical assumption is used.

## Main results
- `integral_mul_add_le_exp`: Gronwall's inequality in the form used here
- `norm_le_of_perturbed_oscillator`: `‖z‖, ‖y‖ ≤ (c + δ) exp (∫ μ) - c`, where `δ` measures the
  initial values
-/

@[expose] public section

open Set Real MeasureTheory

namespace PhysicsMath.Mathematics

/-- **Gronwall's inequality**: if `g ≤ δ + ∫ μ (c + g)` with `μ ≥ 0`, then
`∫ μ (c + g) ≤ (c + δ) (exp (∫ μ) - 1)`. -/
theorem integral_mul_add_le_exp {μ g : ℝ → ℝ} {a b c δ : ℝ} (hμ : ContinuousOn μ (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hμ0 : ∀ x ∈ Icc a b, 0 ≤ μ x)
    (h : ∀ x ∈ Icc a b, g x ≤ δ + ∫ t in a..x, μ t * (c + g t)) :
    ∀ x ∈ Icc a b,
      ∫ t in a..x, μ t * (c + g t) ≤ (c + δ) * (exp (∫ t in a..x, μ t) - 1) := by
  intro x hx
  have hab : a ≤ b := hx.1.trans hx.2
  have hF : ContinuousOn (fun t => μ t * (c + g t)) (Icc a b) := hμ.mul (continuousOn_const.add hg)
  have prim : ∀ f : ℝ → ℝ, ContinuousOn f (Icc a b) →
      ContinuousOn (fun u => ∫ t in a..u, f t) (Icc a b) ∧
        ∀ u ∈ Ioo a b, HasDerivAt (fun u => ∫ t in a..u, f t) (f u) u := by
    intro f hf
    have hint : IntegrableOn f (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact hf.integrableOn_Icc
    refine ⟨?_, fun u hu => ?_⟩
    · have := intervalIntegral.continuousOn_primitive_interval hint
      rwa [uIcc_of_le hab] at this
    · refine intervalIntegral.integral_hasDerivAt_right
        ((hf.mono (Icc_subset_Icc_right hu.2.le)).intervalIntegrable_of_Icc hu.1.le)
        ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu)
        (hf.continuousAt (Icc_mem_nhds hu.1 hu.2))
  obtain ⟨cR, dR⟩ := prim _ hF
  obtain ⟨cM, dM⟩ := prim _ hμ
  set R := fun u => ∫ t in a..u, μ t * (c + g t) with hR
  set M := fun u => ∫ t in a..u, μ t with hM
  set H := fun u => (c + δ + R u) * exp (-M u) with hH
  have anti : AntitoneOn H (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      ((continuousOn_const.add cR).mul cM.fun_neg.rexp)
      (f' := fun u => μ u * (c + g u) * exp (-M u) + (c + δ + R u) * (exp (-M u) * -μ u))
      (fun u hu => ?_) fun u hu => ?_
    · rw [interior_Icc] at hu
      exact (((dR u hu).const_add (c + δ)).mul (dM u hu).fun_neg.exp).hasDerivWithinAt
    · rw [interior_Icc] at hu
      have hu' := Ioo_subset_Icc_self hu
      have e : μ u * (c + g u) * exp (-M u) + (c + δ + R u) * (exp (-M u) * -μ u)
          = μ u * exp (-M u) * (g u - (δ + R u)) := by ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hμ0 u hu') (exp_nonneg _))
        (sub_nonpos.2 (h u hu'))
  have key := anti ⟨le_rfl, hab⟩ hx hx.1
  have e0 : H a = c + δ := by simp [hH, hR, hM]
  rw [e0] at key
  have := mul_le_mul_of_nonneg_right key (exp_nonneg (M x))
  rw [hH, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at this
  rw [mul_sub, mul_one]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A perturbed oscillator**: if `z' = θ' y`, `y' = -θ' z + f` and `‖f‖ ≤ μ (c + ‖z‖)` on
`[a, b]`, then `‖z‖` and `‖y‖` are at most `(c + δ) exp (∫_a^x μ) - c`, `δ = ‖z a‖ + ‖y a‖`. -/
theorem norm_le_of_perturbed_oscillator [CompleteSpace E] {θ θ' μ : ℝ → ℝ} {z y f : ℝ → E}
    {a b c : ℝ} (hθ : ∀ x ∈ Icc a b, HasDerivAt θ (θ' x) x)
    (hz : ∀ x ∈ Icc a b, HasDerivAt z (θ' x • y x) x)
    (hy : ∀ x ∈ Icc a b, HasDerivAt y (-θ' x • z x + f x) x)
    (hf : ContinuousOn f (Icc a b)) (hμ : ContinuousOn μ (Icc a b))
    (hμ0 : ∀ x ∈ Icc a b, 0 ≤ μ x) (hfμ : ∀ x ∈ Icc a b, ‖f x‖ ≤ μ x * (c + ‖z x‖)) :
    ∀ x ∈ Icc a b,
      ‖z x‖ ≤ (c + (‖z a‖ + ‖y a‖)) * exp (∫ t in a..x, μ t) - c ∧
        ‖y x‖ ≤ (c + (‖z a‖ + ‖y a‖)) * exp (∫ t in a..x, μ t) - c := by
  set δ := ‖z a‖ + ‖y a‖ with hδ
  have hθc : ContinuousOn θ (Icc a b) := fun x hx => (hθ x hx).continuousAt.continuousWithinAt
  have hzc : ContinuousOn z (Icc a b) := fun x hx => (hz x hx).continuousAt.continuousWithinAt
  set F := fun t => μ t * (c + ‖z t‖) with hF
  have hFc : ContinuousOn F (Icc a b) := hμ.mul (continuousOn_const.add hzc.norm)
  have main : ∀ x ∈ Icc a b,
      ‖z x‖ ≤ δ + ∫ t in a..x, F t ∧ ‖y x‖ ≤ δ + ∫ t in a..x, F t := by
    intro x hx
    have hab : a ≤ b := hx.1.trans hx.2
    have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have hsub : uIcc a x ⊆ Icc a b := by
      rw [uIcc_of_le hx.1]
      exact Icc_subset_Icc_right hx.2
    -- the two constants of the variation of constants
    set P := fun t => cos (θ t) • z t - sin (θ t) • y t with hP
    set Q := fun t => sin (θ t) • z t + cos (θ t) • y t with hQ
    have dP : ∀ t ∈ uIcc a x, HasDerivAt P (-(sin (θ t) • f t)) t := fun t ht => by
      have ht' := hsub ht
      refine (((hθ t ht').cos.smul (hz t ht')).sub
        ((hθ t ht').sin.smul (hy t ht'))).congr_deriv ?_
      module
    have dQ : ∀ t ∈ uIcc a x, HasDerivAt Q (cos (θ t) • f t) t := fun t ht => by
      have ht' := hsub ht
      refine (((hθ t ht').sin.smul (hz t ht')).add
        ((hθ t ht').cos.smul (hy t ht'))).congr_deriv ?_
      module
    have iP : IntervalIntegrable (fun t => -(sin (θ t) • f t)) volume a x :=
      (((continuous_sin.comp_continuousOn (hθc.mono hsub)).smul
        (hf.mono hsub)).neg).intervalIntegrable
    have iQ : IntervalIntegrable (fun t => cos (θ t) • f t) volume a x :=
      ((continuous_cos.comp_continuousOn (hθc.mono hsub)).smul (hf.mono hsub)).intervalIntegrable
    have eP := intervalIntegral.integral_eq_sub_of_hasDerivAt dP iP
    have eQ := intervalIntegral.integral_eq_sub_of_hasDerivAt dQ iQ
    have force : ∀ α β : ℝ, (∀ t, ‖α • -(sin (θ t) • f t) + β • (cos (θ t) • f t)‖ ≤ ‖f t‖) →
        ‖α • (P x - P a) + β • (Q x - Q a)‖ ≤ ∫ t in a..x, F t := by
      intro α β hαβ
      rw [← eP, ← eQ, ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
        ← intervalIntegral.integral_add (iP.fun_smul α) (iQ.fun_smul β)]
      refine intervalIntegral.norm_integral_le_of_norm_le hx.1
        (Filter.Eventually.of_forall fun t ht => ?_) (hFc.mono hsub).intervalIntegrable
      have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.trans hx.2⟩
      exact (hαβ t).trans (hfμ t ht')
    have kernel : ∀ (s : ℝ) (v : E), |s| ≤ 1 → ‖s • v‖ ≤ ‖v‖ := fun s v hs => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hs
    have start : ∀ (s r : ℝ) (v w : E), |s| ≤ 1 → |r| ≤ 1 → ‖s • v + r • w‖ ≤ ‖v‖ + ‖w‖ :=
      fun s r v w hs hr => (norm_add_le _ _).trans (add_le_add (kernel s v hs) (kernel r w hr))
    have h1 := sin_sq_add_cos_sq (θ x)
    constructor
    · have e : z x = (cos (θ x - θ a) • z a + sin (θ x - θ a) • y a)
          + (cos (θ x) • (P x - P a) + sin (θ x) • (Q x - Q a)) := by
        have ez : z x = cos (θ x) • P x + sin (θ x) • Q x := by
          simp only [hP, hQ]
          match_scalars
          all_goals first | ring1 | linear_combination -h1
        conv_lhs => rw [ez]
        rw [cos_sub, sin_sub]
        simp only [hP, hQ]
        module
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add
        (start _ _ _ _ (abs_cos_le_one _) (abs_sin_le_one _)) (force _ _ fun t => ?_))
      have e' : cos (θ x) • -(sin (θ t) • f t) + sin (θ x) • (cos (θ t) • f t)
          = sin (θ x - θ t) • f t := by
        rw [sin_sub]
        module
      rw [e']
      exact kernel _ _ (abs_sin_le_one _)
    · have e : y x = ((-sin (θ x - θ a)) • z a + cos (θ x - θ a) • y a)
          + ((-sin (θ x)) • (P x - P a) + cos (θ x) • (Q x - Q a)) := by
        have ey : y x = (-sin (θ x)) • P x + cos (θ x) • Q x := by
          simp only [hP, hQ]
          match_scalars
          all_goals first | ring1 | linear_combination -h1
        conv_lhs => rw [ey]
        rw [cos_sub, sin_sub]
        simp only [hP, hQ]
        module
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add
        (start _ _ _ _ (by rw [abs_neg]; exact abs_sin_le_one _) (abs_cos_le_one _))
        (force _ _ fun t => ?_))
      have e' : (-sin (θ x)) • -(sin (θ t) • f t) + cos (θ x) • (cos (θ t) • f t)
          = cos (θ x - θ t) • f t := by
        rw [cos_sub]
        module
      rw [e']
      exact kernel _ _ (abs_cos_le_one _)
  intro x hx
  have gron := integral_mul_add_le_exp (c := c) (δ := δ) hμ hzc.norm hμ0
    (fun u hu => (main u hu).1) x hx
  have e : δ + (c + δ) * (exp (∫ t in a..x, μ t) - 1)
      = (c + δ) * exp (∫ t in a..x, μ t) - c := by ring
  exact ⟨(main x hx).1.trans ((add_le_add le_rfl gron).trans_eq e),
    (main x hx).2.trans ((add_le_add le_rfl gron).trans_eq e)⟩

end PhysicsMath.Mathematics

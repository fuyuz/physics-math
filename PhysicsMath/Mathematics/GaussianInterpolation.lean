module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.GaussianLogSum

/-!
# Gaussian interpolation

Interpolation between two families of Gaussian variables compares the values of
`E log ∑ w σ exp (X σ)` of `GaussianLogSum.lean` through the difference of the covariances
(Slepian, Kahane, Guerra and Toninelli). Pure probability theory; no physical assumption is used.

## Main results
- `hasDerivAt_gaussianLogSum_interp`: `φ' = sin θ cos θ E[∑ P σ (C - D) σσ - ∑ P σ P τ (C - D) στ]`
- `gaussianLogSum_sub_le`, `le_gaussianLogSum_sub`: the comparison of two families
- `gaussianLogSum_congr`: only the covariances matter
- `gaussianLogSum_sumElim_const`: a common Gaussian term does not change the value

## References
- J.-P. Kahane, *Une inégalité du type de Slepian et Gordon sur les processus gaussiens*, Israel
  J. Math. **55**, 109 (1986)
- F. Guerra, F. L. Toninelli, *The thermodynamic limit in mean field spin glass models*, Commun.
  Math. Phys. **230**, 71 (2002)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset

namespace PhysicsMath.Mathematics

variable {S J K L : Type*} [Fintype S] [Fintype J] [Fintype K] [Fintype L] {w : S → ℝ}

/-! ### Columns of coefficients -/

/-- A function of the first block of variables has the same mean on the larger space. -/
theorem integral_comp_inl_stdGaussianPi (F : (K → ℝ) → ℝ) :
    ∫ g, F (fun k => g (.inl k)) ∂stdGaussianPi (K ⊕ L) = ∫ g, F g ∂stdGaussianPi K := by
  have h := measurePreserving_sumPiEquivProdPi (X := fun _ : K ⊕ L => ℝ)
    (fun _ => gaussianReal 0 1)
  have := h.integral_comp (MeasurableEquiv.measurableEmbedding _)
    (fun p : (K → ℝ) × (L → ℝ) => F p.1)
  rw [integral_fun_fst] at this
  simp only [MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply, probReal_univ,
    one_smul] at this
  exact this

/-- A function of the second block of variables has the same mean on the larger space. -/
theorem integral_comp_inr_stdGaussianPi (F : (L → ℝ) → ℝ) :
    ∫ g, F (fun l => g (.inr l)) ∂stdGaussianPi (K ⊕ L) = ∫ g, F g ∂stdGaussianPi L := by
  have h := measurePreserving_sumPiEquivProdPi (X := fun _ : K ⊕ L => ℝ)
    (fun _ => gaussianReal 0 1)
  have := h.integral_comp (MeasurableEquiv.measurableEmbedding _)
    (fun p : (K → ℝ) × (L → ℝ) => F p.2)
  rw [integral_fun_snd] at this
  simp only [MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply, probReal_univ,
    one_smul] at this
  exact this

theorem gaussianLogSum_sumElim_zero_right (w : S → ℝ) (a : S → K → ℝ) :
    gaussianLogSum w (fun σ => Sum.elim (a σ) (0 : L → ℝ)) = gaussianLogSum w a := by
  unfold gaussianLogSum
  rw [← integral_comp_inl_stdGaussianPi (L := L) (fun g => log (expSum w a g))]
  simp [expSum, Fintype.sum_sum_type]

theorem gaussianLogSum_sumElim_zero_left (w : S → ℝ) (b : S → L → ℝ) :
    gaussianLogSum w (fun σ => Sum.elim (0 : K → ℝ) (b σ)) = gaussianLogSum w b := by
  unfold gaussianLogSum
  rw [← integral_comp_inr_stdGaussianPi (K := K) (fun g => log (expSum w b g))]
  simp [expSum, Fintype.sum_sum_type]

/-- A Gaussian variable that multiplies all terms of the sum by the same factor does not change
the mean of the logarithm. -/
theorem gaussianLogSum_sumElim_const [Nonempty S] (hw : ∀ σ, 0 < w σ) (a : S → K → ℝ)
    (r : ℝ) :
    gaussianLogSum w (fun σ => Sum.elim (a σ) (fun _ : Unit => r)) = gaussianLogSum w a := by
  have hlog : ∀ g : K ⊕ Unit → ℝ,
      log (expSum w (fun σ => Sum.elim (a σ) (fun _ => r)) g)
        = r * g (.inr ()) + log (expSum w a (fun k => g (.inl k))) := by
    intro g
    have : expSum w (fun σ => Sum.elim (a σ) (fun _ => r)) g
        = exp (r * g (.inr ())) * expSum w a (fun k => g (.inl k)) := by
      rw [expSum, expSum, mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, univ_unique,
        PUnit.default_eq_unit, sum_singleton, exp_add]
      ring
    rw [this, log_mul (exp_ne_zero _) (expSum_pos hw _).ne', log_exp]
  have h1 : Integrable (fun g : K ⊕ Unit → ℝ => r * g (.inr ())) (stdGaussianPi (K ⊕ Unit)) :=
    ((HasExponentialGrowth.eval _).integrable
      (measurable_pi_apply _).aestronglyMeasurable).const_mul r
  have h2 : Integrable (fun g : K ⊕ Unit → ℝ => log (expSum w a (fun k => g (.inl k))))
      (stdGaussianPi (K ⊕ Unit)) := by
    refine ((integrable_log_expSum (c := fun σ => Sum.elim (a σ) (fun _ => r)) hw).sub h1).congr
      (.of_forall fun g => ?_)
    simp [Pi.sub_apply, hlog]
  have h0 : ∫ g : K ⊕ Unit → ℝ, g (.inr ()) ∂stdGaussianPi (K ⊕ Unit) = 0 := by
    rw [integral_comp_inr_stdGaussianPi (K := K) (fun g : Unit → ℝ => g ()),
      integral_comp_eval (μ := fun _ : Unit => gaussianReal 0 1) (i := ()) (f := fun x => x)
        aestronglyMeasurable_id, integral_id_gaussianReal]
  unfold gaussianLogSum
  simp only [hlog]
  rw [integral_add h1 h2, integral_const_mul, h0, mul_zero, zero_add,
    integral_comp_inl_stdGaussianPi (L := Unit) (fun g => log (expSum w a g))]

/-! ### Interpolation between two families -/

/-- The coefficients of `sin θ X + cos θ Y`, with independent variables in `X` and `Y`. -/
noncomputable def interpCoeff (a : S → K → ℝ) (b : S → L → ℝ) (θ : ℝ) (σ : S) : K ⊕ L → ℝ :=
  Sum.elim (fun k => sin θ * a σ k) (fun l => cos θ * b σ l)

/-- **Interpolation**: with `φ θ = E log ∑ w σ exp (sin θ X σ + cos θ Y σ)` and the covariances
`C`, `D` of `X` and `Y`,
`φ' θ = sin θ cos θ E[∑ P σ (C - D) σσ - ∑ P σ P τ (C - D) στ]`. -/
theorem hasDerivAt_gaussianLogSum_interp [Nonempty S] (hw : ∀ σ, 0 < w σ) (a : S → K → ℝ)
    (b : S → L → ℝ) (θ : ℝ) :
    HasDerivAt (fun θ => gaussianLogSum w (interpCoeff a b θ))
      (sin θ * cos θ *
        ∫ g, (∑ σ, expWeight w (interpCoeff a b θ) g σ * (gaussianCov a σ σ - gaussianCov b σ σ)
          - ∑ σ, ∑ τ, expWeight w (interpCoeff a b θ) g σ * expWeight w (interpCoeff a b θ) g τ
              * (gaussianCov a σ τ - gaussianCov b σ τ)) ∂stdGaussianPi (K ⊕ L)) θ := by
  set M := (∑ σ, ∑ k, |a σ k|) + ∑ σ, ∑ l, |b σ l| with hM
  have ha : ∀ σ k, |a σ k| ≤ M := fun σ k =>
    ((single_le_sum (f := fun k => |a σ k|) (fun _ _ => abs_nonneg _) (mem_univ k)).trans
      (single_le_sum (f := fun σ => ∑ k, |a σ k|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ σ))).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _))
  have hb : ∀ σ l, |b σ l| ≤ M := fun σ l =>
    ((single_le_sum (f := fun l => |b σ l|) (fun _ _ => abs_nonneg _) (mem_univ l)).trans
      (single_le_sum (f := fun σ => ∑ l, |b σ l|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ σ))).trans
      (le_add_of_nonneg_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _))
  have h := hasDerivAt_gaussianLogSum (w := w) hw (c := interpCoeff a b)
    (c' := fun θ σ => Sum.elim (fun k => cos θ * a σ k) (fun l => -sin θ * b σ l))
    (M := M) (fun θ σ j => ?_) (fun θ σ j => ?_) θ
  · refine h.congr_deriv ?_
    have hK : ∀ σ τ, ∑ j, Sum.elim (fun k => cos θ * a σ k) (fun l => -sin θ * b σ l) j
          * interpCoeff a b θ τ j
        = sin θ * cos θ * (gaussianCov a σ τ - gaussianCov b σ τ) := by
      intro σ τ
      simp only [Fintype.sum_sum_type, interpCoeff, Sum.elim_inl, Sum.elim_inr, gaussianCov]
      rw [mul_sub, mul_sum, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
      exact congrArg₂ (· + ·) (sum_congr rfl fun k _ => by ring)
        (sum_congr rfl fun l _ => by ring)
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [hK]
    rw [mul_sub, mul_sum, mul_sum]
    refine congrArg₂ (· - ·) (sum_congr rfl fun σ _ => by ring)
      (sum_congr rfl fun σ _ => ?_)
    rw [mul_sum]
    exact sum_congr rfl fun τ _ => by ring
  · rcases j with k | l
    · exact (hasDerivAt_sin θ).mul_const _
    · exact (hasDerivAt_cos θ).mul_const _
  · rcases j with k | l
    · simp only [Sum.elim_inl, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ)).trans (ha σ k)
    · simp only [Sum.elim_inr, abs_mul, abs_neg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)).trans (hb σ l)

/-- **Comparison of two families**: if the covariances differ by `d` on the diagonal and by at
least `e` everywhere, then `E log` differs by at most `(d - e) / 2`. -/
theorem gaussianLogSum_sub_le [Nonempty S] (hw : ∀ σ, 0 < w σ) {a : S → K → ℝ}
    {b : S → L → ℝ} {d e : ℝ} (hd : ∀ σ, gaussianCov a σ σ - gaussianCov b σ σ = d)
    (he : ∀ σ τ, e ≤ gaussianCov a σ τ - gaussianCov b σ τ) :
    gaussianLogSum w a - gaussianLogSum w b ≤ (d - e) / 2 := by
  set f : ℝ → ℝ := fun θ =>
    gaussianLogSum w (interpCoeff a b θ) - (d - e) / 2 * sin θ ^ 2 with hf
  have hder : ∀ θ, θ ∈ Set.Icc 0 (π / 2) → ∃ f', HasDerivAt f f' θ ∧ f' ≤ 0 := by
    intro θ hθ
    have h1 := hasDerivAt_gaussianLogSum_interp hw a b θ
    have h2 := ((hasDerivAt_sin θ).pow 2).const_mul ((d - e) / 2)
    refine ⟨_, h1.sub h2, ?_⟩
    have hsc : 0 ≤ sin θ * cos θ :=
      mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos]))
        (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩)
    have hint : ∫ g, (∑ σ, expWeight w (interpCoeff a b θ) g σ
          * (gaussianCov a σ σ - gaussianCov b σ σ)
        - ∑ σ, ∑ τ, expWeight w (interpCoeff a b θ) g σ * expWeight w (interpCoeff a b θ) g τ
              * (gaussianCov a σ τ - gaussianCov b σ τ)) ∂stdGaussianPi (K ⊕ L) ≤ d - e := by
      have hle : ∀ g, (∑ σ, expWeight w (interpCoeff a b θ) g σ
            * (gaussianCov a σ σ - gaussianCov b σ σ)
          - ∑ σ, ∑ τ, expWeight w (interpCoeff a b θ) g σ * expWeight w (interpCoeff a b θ) g τ
                * (gaussianCov a σ τ - gaussianCov b σ τ)) ≤ d - e := by
        intro g
        set P := expWeight w (interpCoeff a b θ) g with hP
        have h1 : ∑ σ, P σ * (gaussianCov a σ σ - gaussianCov b σ σ) = d := by
          simp only [hd]
          rw [← sum_mul, hP, sum_expWeight hw, one_mul]
        have h2 : e ≤ ∑ σ, ∑ τ, P σ * P τ * (gaussianCov a σ τ - gaussianCov b σ τ) := by
          have : ∑ σ, ∑ τ, P σ * P τ * e = e := by
            simp only [← sum_mul, ← mul_sum, hP, sum_expWeight hw, one_mul]
          refine this.symm.le.trans (sum_le_sum fun σ _ => sum_le_sum fun τ _ => ?_)
          exact mul_le_mul_of_nonneg_left (he σ τ)
            (mul_nonneg (expWeight_pos hw g σ).le (expWeight_pos hw g τ).le)
        rw [h1]
        linarith
      by_cases hi : Integrable (fun g => (∑ σ, expWeight w (interpCoeff a b θ) g σ
            * (gaussianCov a σ σ - gaussianCov b σ σ)
          - ∑ σ, ∑ τ, expWeight w (interpCoeff a b θ) g σ * expWeight w (interpCoeff a b θ) g τ
                * (gaussianCov a σ τ - gaussianCov b σ τ))) (stdGaussianPi (K ⊕ L))
      · exact (integral_mono hi (integrable_const _) hle).trans_eq (by simp)
      · rw [integral_undef hi]
        have S0 : Nonempty S := inferInstance
        obtain ⟨σ⟩ := S0
        have := he σ σ
        rw [hd] at this
        linarith
    have := mul_le_mul_of_nonneg_left hint hsc
    push_cast
    rw [pow_one]
    nlinarith [this]
  have hanti : AntitoneOn f (Set.Icc 0 (π / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun θ hθ => ?_) (fun θ hθ => ?_)
      (fun θ hθ => ?_)
    · obtain ⟨f', h, _⟩ := hder θ hθ
      exact h.continuousAt.continuousWithinAt
    · obtain ⟨f', h, _⟩ := hder θ (interior_subset hθ)
      exact h.differentiableAt.differentiableWithinAt
    · obtain ⟨f', h, h0⟩ := hder θ (interior_subset hθ)
      rwa [h.deriv]
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have h := hanti (Set.left_mem_Icc.2 hpi) (Set.right_mem_Icc.2 hpi) hpi
  have h0 : interpCoeff a b 0 = fun σ => Sum.elim (0 : K → ℝ) (b σ) := by
    funext σ j
    rcases j with k | l <;> simp [interpCoeff]
  have h1 : interpCoeff a b (π / 2) = fun σ => Sum.elim (a σ) (0 : L → ℝ) := by
    funext σ j
    rcases j with k | l <;> simp [interpCoeff]
  simp only [hf, h0, h1, gaussianLogSum_sumElim_zero_left, gaussianLogSum_sumElim_zero_right,
    sin_zero, sin_pi_div_two] at h
  linarith

/-- If the covariances differ by `d` on the diagonal and by at most `e` everywhere, then `E log`
differs by at least `(d - e) / 2`. -/
theorem le_gaussianLogSum_sub [Nonempty S] (hw : ∀ σ, 0 < w σ) {a : S → K → ℝ}
    {b : S → L → ℝ} {d e : ℝ} (hd : ∀ σ, gaussianCov a σ σ - gaussianCov b σ σ = d)
    (he : ∀ σ τ, gaussianCov a σ τ - gaussianCov b σ τ ≤ e) :
    (d - e) / 2 ≤ gaussianLogSum w a - gaussianLogSum w b := by
  have h := gaussianLogSum_sub_le (w := w) hw (a := b) (b := a) (d := -d) (e := -e)
    (fun σ => by rw [← hd σ, neg_sub]) (fun σ τ => by linarith [he σ τ])
  linarith

/-- **Only the covariances matter**: two families with the same covariances give the same value.
-/
theorem gaussianLogSum_congr [Nonempty S] (hw : ∀ σ, 0 < w σ) {a : S → K → ℝ}
    {b : S → L → ℝ} (h : ∀ σ τ, gaussianCov a σ τ = gaussianCov b σ τ) :
    gaussianLogSum w a = gaussianLogSum w b := by
  have h0 : ∀ σ τ, gaussianCov a σ τ - gaussianCov b σ τ = 0 := fun σ τ => by rw [h, sub_self]
  have h1 := gaussianLogSum_sub_le (w := w) hw (d := 0) (e := 0) (fun σ => h0 σ σ)
    (fun σ τ => (h0 σ τ).ge)
  have h2 := le_gaussianLogSum_sub (w := w) hw (d := 0) (e := 0) (fun σ => h0 σ σ)
    (fun σ τ => (h0 σ τ).le)
  linarith

end PhysicsMath.Mathematics

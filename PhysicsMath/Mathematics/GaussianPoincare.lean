module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.GaussianInterpolation

/-!
# Poincaré's inequality for Gaussian variables

For independent standard Gaussian variables, `Var F ≤ sup |∇F|²`, here for `F` with two
derivatives of at most exponential growth and a bounded gradient. The proof interpolates between
`g` and an independent copy `g'`: `ψ θ = E[F(g) F(sin θ g + cos θ g')]` has the derivative
`cos θ E[∇F(g) · ∇F(sin θ g + cos θ g')]`. Pure probability theory; no physical assumption is
used.

## Main results
- `variance_le_of_sum_sq_deriv_le`
- `memLp_two_log_expSum`: `log ∑ w σ exp (X σ)` is square integrable
- `variance_log_expSum_le`: the variance of `log ∑ w σ exp (X σ)` is at most `max C σ σ`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset

namespace PhysicsMath.Mathematics

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! The proof interpolates between a standard Gaussian vector and an independent copy of it: the
vectors live on `κ ⊕ κ`, and the second one is a rotation of the two halves. -/

section Rotation

/-- The first copy of the Gaussian vector. -/
private noncomputable def firstCopy (g : κ ⊕ κ → ℝ) : κ → ℝ := fun j => g (.inl j)

/-- The copy rotated by the angle `θ`, from independent (`θ = 0`) to equal (`θ = π/2`). -/
private noncomputable def rotatedCopy (θ : ℝ) (g : κ ⊕ κ → ℝ) : κ → ℝ :=
  fun j => sin θ * g (.inl j) + cos θ * g (.inr j)

omit [Fintype κ] [DecidableEq κ] in
private theorem measurable_firstCopy : Measurable (firstCopy (κ := κ)) := by
  unfold firstCopy
  fun_prop

omit [Fintype κ] [DecidableEq κ] in
private theorem measurable_rotatedCopy (θ : ℝ) : Measurable (rotatedCopy (κ := κ) θ) := by
  unfold rotatedCopy
  fun_prop

omit [DecidableEq κ] in
private theorem growth_firstCopy {G : (κ → ℝ) → ℝ} (hG : HasExponentialGrowth G) :
    HasExponentialGrowth (fun g : κ ⊕ κ → ℝ => G (firstCopy g)) := by
  obtain ⟨C, c, hC, hc, h⟩ := hG
  refine ⟨C, c, hC, hc, fun g => (h _).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc)) hC)⟩
  rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

omit [DecidableEq κ] in
private theorem growth_rotatedCopy (θ : ℝ) {G : (κ → ℝ) → ℝ} (hG : HasExponentialGrowth G) :
    HasExponentialGrowth (fun g : κ ⊕ κ → ℝ => G (rotatedCopy θ g)) := by
  obtain ⟨C, c, hC, hc, h⟩ := hG
  refine ⟨C, c, hC, hc, fun g => (h _).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc)) hC)⟩
  rw [Fintype.sum_sum_type, ← sum_add_distrib]
  refine sum_le_sum fun j _ => (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ)

variable {F : (κ → ℝ) → ℝ} {D D2 : κ → (κ → ℝ) → ℝ}
  (hF : ∀ g, HasFDerivAt F (∑ j, D j g • ContinuousLinearMap.proj (R := ℝ) j) g)
  (hD : ∀ j g, HasDerivAt (fun x => D j (Function.update g j x)) (D2 j g) (g j))
  (hDm : ∀ j, Measurable (D j)) (hD2m : ∀ j, Measurable (D2 j)) (hFg : HasExponentialGrowth F)
  (hDg : ∀ j, HasExponentialGrowth (D j)) (hD2g : ∀ j, HasExponentialGrowth (D2 j))

include hF hD hDm hD2m hFg hDg hD2g in
/-- Integration by parts in a coordinate of the first copy. -/
private theorem integral_inl_mul (θ : ℝ) (j : κ) :
    ∫ g, g (.inl j) * (F (firstCopy g) * D j (rotatedCopy θ g)) ∂stdGaussianPi (κ ⊕ κ)
      = ∫ g, D j (firstCopy g) * D j (rotatedCopy θ g) ∂stdGaussianPi (κ ⊕ κ)
        + sin θ * ∫ g, F (firstCopy g) * D2 j (rotatedCopy θ g) ∂stdGaussianPi (κ ⊕ κ) := by
  have hFm : Measurable F :=
    (continuous_iff_continuousAt.2 fun g => (hF g).continuousAt).measurable
  have m1 := measurable_firstCopy (κ := κ)
  have m2 := measurable_rotatedCopy (κ := κ) θ
  set H : κ → (κ ⊕ κ → ℝ) → ℝ := fun j g => F (firstCopy g) * D j (rotatedCopy θ g) with hH
  have hHm : ∀ j, Measurable (H j) := fun j => by fun_prop
  have hHg : ∀ j, HasExponentialGrowth (H j) := fun j =>
      (growth_firstCopy hFg).mul (growth_rotatedCopy θ (hDg j))
  have hA : ∀ j, HasExponentialGrowth (fun g => D j (firstCopy g) * D j (rotatedCopy θ g)) :=
      fun j =>
    (growth_firstCopy (hDg j)).mul (growth_rotatedCopy θ (hDg j))
  have hB : ∀ j, HasExponentialGrowth (fun g => F (firstCopy g) * D2 j (rotatedCopy θ g)) :=
      fun j =>
    (growth_firstCopy hFg).mul (growth_rotatedCopy θ (hD2g j))
  have hAi : ∀ j, Integrable (fun g =>
      D j (firstCopy g) * D j (rotatedCopy θ g)) (stdGaussianPi (κ ⊕ κ)) :=
    fun j => (hA j).integrable (Measurable.aestronglyMeasurable (by fun_prop))
  have hBi : ∀ j, Integrable (fun g =>
      F (firstCopy g) * D2 j (rotatedCopy θ g)) (stdGaussianPi (κ ⊕ κ)) :=
    fun j => (hB j).integrable (Measurable.aestronglyMeasurable (by fun_prop))
  have hXi : ∀ (k : κ ⊕ κ) j, Integrable (fun g => g k * H j g) (stdGaussianPi (κ ⊕ κ)) :=
    fun k j => ((HasExponentialGrowth.eval k).mul (hHg j)).integrable
      ((measurable_pi_apply k).mul (hHm j)).aestronglyMeasurable
  change ∫ g, g (.inl j) * H j g ∂stdGaussianPi (κ ⊕ κ) = _
  rw [← integral_const_mul, ← integral_add (hAi j) ((hBi j).const_mul _)]
  have hm : Measurable (fun g => D j (firstCopy g) * D j (rotatedCopy θ g)
      + sin θ * (F (firstCopy g) * D2 j (rotatedCopy θ g))) := by fun_prop
  refine integral_eval_mul_stdGaussianPi (.inl j) (hHm j) hm (hHg j)
    ((hA j).add ((HasExponentialGrowth.const _).mul (hB j))) fun g => ?_
  have e1 : ∀ x, firstCopy (Function.update g (.inl j) x) = Function.update (firstCopy g) j x := by
    intro x
    funext i
    rcases eq_or_ne i j with rfl | hi
    · simp [firstCopy]
    · simp [firstCopy, hi]
  have e2 : ∀ x, rotatedCopy θ (Function.update g (.inl j) x)
      = Function.update (rotatedCopy θ g) j (sin θ * x + cos θ * g (.inr j)) := by
    intro x
    funext i
    rcases eq_or_ne i j with rfl | hi
    · simp [rotatedCopy]
    · simp [rotatedCopy, hi]
  have h1 : HasDerivAt (fun x => F (Function.update (firstCopy g) j x)) (D j (firstCopy g))
      (g (.inl j)) := by
    have hu := hasDerivAt_update (𝕜 := ℝ) (firstCopy g) j (g (.inl j))
    have h := (hF (Function.update (firstCopy g) j (g (.inl j)))).comp_hasDerivAt
      (g (.inl j)) hu
    have e : Function.update (firstCopy g) j (g (.inl j)) = firstCopy g :=
        Function.update_eq_self j (firstCopy g)
    rw [e] at h
    refine h.congr_deriv ?_
    simp [sum_apply, Pi.single_apply]
  have h2 : HasDerivAt (fun x => D j (Function.update (rotatedCopy θ g) j
      (sin θ * x + cos θ * g (.inr j)))) (D2 j (rotatedCopy θ g) * sin θ) (g (.inl j)) := by
    have hin : HasDerivAt (fun x => sin θ * x + cos θ * g (.inr j)) (sin θ) (g (.inl j)) :=
      (((hasDerivAt_id _).const_mul (sin θ)).add_const _).congr_deriv (mul_one _)
    exact HasDerivAt.comp (g (.inl j)) (h₂ := fun y => D j (Function.update (rotatedCopy θ g) j y))
      (hD j (rotatedCopy θ g)) hin
  simp only [hH, e1, e2]
  refine (h1.mul h2).congr_deriv ?_
  have e3 : Function.update (firstCopy g) j (g (.inl j)) = firstCopy g :=
      Function.update_eq_self j (firstCopy g)
  have e4 : Function.update (rotatedCopy θ g) j (sin θ * g (.inl j) + cos θ * g
      (.inr j)) = rotatedCopy θ g :=
    Function.update_eq_self j (rotatedCopy θ g)
  rw [e3, e4]
  ring

include hF hD hDm hD2m hFg hDg hD2g in
/-- Integration by parts in a coordinate of the second copy. -/
private theorem integral_inr_mul (θ : ℝ) (j : κ) :
    ∫ g, g (.inr j) * (F (firstCopy g) * D j (rotatedCopy θ g)) ∂stdGaussianPi (κ ⊕ κ)
      = cos θ * ∫ g, F (firstCopy g) * D2 j (rotatedCopy θ g) ∂stdGaussianPi (κ ⊕ κ) := by
  have hFm : Measurable F :=
    (continuous_iff_continuousAt.2 fun g => (hF g).continuousAt).measurable
  have m1 := measurable_firstCopy (κ := κ)
  have m2 := measurable_rotatedCopy (κ := κ) θ
  set H : κ → (κ ⊕ κ → ℝ) → ℝ := fun j g => F (firstCopy g) * D j (rotatedCopy θ g) with hH
  have hHm : ∀ j, Measurable (H j) := fun j => by fun_prop
  have hHg : ∀ j, HasExponentialGrowth (H j) := fun j =>
      (growth_firstCopy hFg).mul (growth_rotatedCopy θ (hDg j))
  have hA : ∀ j, HasExponentialGrowth (fun g => D j (firstCopy g) * D j (rotatedCopy θ g)) :=
      fun j =>
    (growth_firstCopy (hDg j)).mul (growth_rotatedCopy θ (hDg j))
  have hB : ∀ j, HasExponentialGrowth (fun g => F (firstCopy g) * D2 j (rotatedCopy θ g)) :=
      fun j =>
    (growth_firstCopy hFg).mul (growth_rotatedCopy θ (hD2g j))
  have hAi : ∀ j, Integrable (fun g =>
      D j (firstCopy g) * D j (rotatedCopy θ g)) (stdGaussianPi (κ ⊕ κ)) :=
    fun j => (hA j).integrable (Measurable.aestronglyMeasurable (by fun_prop))
  have hBi : ∀ j, Integrable (fun g =>
      F (firstCopy g) * D2 j (rotatedCopy θ g)) (stdGaussianPi (κ ⊕ κ)) :=
    fun j => (hB j).integrable (Measurable.aestronglyMeasurable (by fun_prop))
  have hXi : ∀ (k : κ ⊕ κ) j, Integrable (fun g => g k * H j g) (stdGaussianPi (κ ⊕ κ)) :=
    fun k j => ((HasExponentialGrowth.eval k).mul (hHg j)).integrable
      ((measurable_pi_apply k).mul (hHm j)).aestronglyMeasurable
  change ∫ g, g (.inr j) * H j g ∂stdGaussianPi (κ ⊕ κ) = _
  rw [← integral_const_mul]
  have hm : Measurable (fun g => cos θ * (F (firstCopy g) * D2 j (rotatedCopy θ g))) := by fun_prop
  refine integral_eval_mul_stdGaussianPi (.inr j) (hHm j) hm (hHg j)
    ((HasExponentialGrowth.const _).mul (hB j)) fun g => ?_
  have e1 : ∀ x, firstCopy (Function.update g (.inr j) x) = firstCopy g := by
    intro x
    funext i
    simp [firstCopy]
  have e2 : ∀ x, rotatedCopy θ (Function.update g (.inr j) x)
      = Function.update (rotatedCopy θ g) j (sin θ * g (.inl j) + cos θ * x) := by
    intro x
    funext i
    rcases eq_or_ne i j with rfl | hi
    · simp [rotatedCopy]
    · simp [rotatedCopy, hi]
  have h2 : HasDerivAt (fun x => D j (Function.update (rotatedCopy θ g) j
      (sin θ * g (.inl j) + cos θ * x))) (D2 j (rotatedCopy θ g) * cos θ) (g (.inr j)) := by
    have hin : HasDerivAt (fun x => sin θ * g (.inl j) + cos θ * x) (cos θ) (g (.inr j)) :=
      (((hasDerivAt_id _).const_mul (cos θ)).const_add _).congr_deriv (mul_one _)
    exact HasDerivAt.comp (g (.inr j)) (h₂ := fun y => D j (Function.update (rotatedCopy θ g) j y))
      (hD j (rotatedCopy θ g)) hin
  simp only [hH, e1, e2]
  refine (h2.const_mul _).congr_deriv ?_
  ring

include hF hD hDm hD2m hFg hDg hD2g in
/-- The derivative in `θ` of the correlation of `F` on the two copies. -/
private theorem integral_deriv_rotation (θ : ℝ) :
    ∫ g, F (firstCopy g) * ∑ j, D j (rotatedCopy θ g)
          * (cos θ * g (.inl j) - sin θ * g (.inr j)) ∂stdGaussianPi (κ ⊕ κ)
      = cos θ * ∫ g, ∑ j, D j (firstCopy g) * D j (rotatedCopy θ g) ∂stdGaussianPi (κ ⊕ κ) := by
  have hFm : Measurable F :=
    (continuous_iff_continuousAt.2 fun g => (hF g).continuousAt).measurable
  have m1 := measurable_firstCopy (κ := κ)
  have m2 := measurable_rotatedCopy (κ := κ) θ
  set H : κ → (κ ⊕ κ → ℝ) → ℝ := fun j g => F (firstCopy g) * D j (rotatedCopy θ g) with hH
  have hHm : ∀ j, Measurable (H j) := fun j => by fun_prop
  have hHg : ∀ j, HasExponentialGrowth (H j) := fun j =>
    (growth_firstCopy hFg).mul (growth_rotatedCopy θ (hDg j))
  have hAi : ∀ j, Integrable (fun g => D j (firstCopy g) * D j (rotatedCopy θ g))
      (stdGaussianPi (κ ⊕ κ)) := fun j =>
    ((growth_firstCopy (hDg j)).mul (growth_rotatedCopy θ (hDg j))).integrable
      (Measurable.aestronglyMeasurable (by fun_prop))
  have hXi : ∀ (k : κ ⊕ κ) j, Integrable (fun g => g k * H j g) (stdGaussianPi (κ ⊕ κ)) :=
    fun k j => ((HasExponentialGrowth.eval k).mul (hHg j)).integrable
      ((measurable_pi_apply k).mul (hHm j)).aestronglyMeasurable
  have hl : ∀ j, ∫ g, g (.inl j) * H j g ∂stdGaussianPi (κ ⊕ κ) = _ := fun j =>
    integral_inl_mul hF hD hDm hD2m hFg hDg hD2g θ j
  have hr : ∀ j, ∫ g, g (.inr j) * H j g ∂stdGaussianPi (κ ⊕ κ) = _ := fun j =>
    integral_inr_mul hF hD hDm hD2m hFg hDg hD2g θ j
  have e : ∀ g, F (firstCopy g) * ∑ j, D j (rotatedCopy θ g)
        * (cos θ * g (.inl j) - sin θ * g (.inr j))
      = ∑ j, (cos θ * (g (.inl j) * H j g) - sin θ * (g (.inr j) * H j g)) := fun g => by
    simp only [hH, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hterm : ∀ j, Integrable (fun g => cos θ * (g (.inl j) * H j g)
      - sin θ * (g (.inr j) * H j g)) (stdGaussianPi (κ ⊕ κ)) := fun j =>
    ((hXi _ j).const_mul _).sub ((hXi _ j).const_mul _)
  simp only [e]
  rw [integral_finsetSum _ fun j _ => hterm j, integral_finsetSum _ fun j _ => hAi j, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_sub ((hXi _ j).const_mul _) ((hXi _ j).const_mul _), integral_const_mul,
    integral_const_mul, hl, hr]
  ring

end Rotation

/-- A differentiable function on `ℝ^κ` with the partial derivatives `D` has the derivative
`∑_k D_k dx_k`. -/
theorem hasFDerivAt_sum_proj_of_hasDerivAt_update {F : (κ → ℝ) → ℝ} {D : κ → ℝ} {g : κ → ℝ}
    (hF : DifferentiableAt ℝ F g)
    (hD : ∀ k, HasDerivAt (fun x => F (Function.update g k x)) (D k) (g k)) :
    HasFDerivAt F (∑ j, D j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) j) g := by
  have h := hF.hasFDerivAt
  have e : fderiv ℝ F g = ∑ j, D j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) j := by
    refine ContinuousLinearMap.coe_inj.1 (LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_)
    have h1 : HasDerivAt (fun x => F (Function.update g k x))
        (fderiv ℝ F g (Pi.single k 1)) (g k) := by
      have h2 : HasFDerivAt F (fderiv ℝ F g) (Function.update g k (g k)) := by
        rwa [Function.update_eq_self]
      exact h2.comp_hasDerivAt (g k) (hasDerivAt_update g k (g k))
    simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
      LinearMap.coe_single, _root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
    exact h1.unique (hD k)
  rwa [e] at h

/-- **Poincaré's inequality for Gaussian variables**: if `∑ (∂_j F)² ≤ L` everywhere, then
`E F² - (E F)² ≤ L`. Here `D j` is the partial derivative of `F` and `D2 j` that of `D j`. -/
theorem variance_le_of_sum_sq_deriv_le {F : (κ → ℝ) → ℝ} {D D2 : κ → (κ → ℝ) → ℝ} {L : ℝ}
    (hF : ∀ g, HasFDerivAt F (∑ j, D j g • ContinuousLinearMap.proj (R := ℝ) j) g)
    (hD : ∀ j g, HasDerivAt (fun x => D j (Function.update g j x)) (D2 j g) (g j))
    (hDm : ∀ j, Measurable (D j)) (hD2m : ∀ j, Measurable (D2 j)) (hFg : HasExponentialGrowth F)
    (hD2g : ∀ j, HasExponentialGrowth (D2 j)) (hL : ∀ g, ∑ j, D j g ^ 2 ≤ L) :
    ∫ g, F g ^ 2 ∂stdGaussianPi κ - (∫ g, F g ∂stdGaussianPi κ) ^ 2 ≤ L := by
  have hFc : Continuous F :=
    continuous_iff_continuousAt.2 fun g => (hF g).continuousAt
  have hFm : Measurable F := hFc.measurable
  have hL0 : 0 ≤ L := (sum_nonneg fun j _ => sq_nonneg _).trans (hL 0)
  have hDb : ∀ j g, |D j g| ≤ √L := fun j g => by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt ((single_le_sum (f := fun j => D j g ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ j)).trans (hL g))
  have hDg : ∀ j, HasExponentialGrowth (D j) := fun j =>
    .of_le_add_mul_sum (sqrt_nonneg L) le_rfl fun g => by
      rw [zero_mul, add_zero]
      exact hDb j g
  have m1 := measurable_firstCopy (κ := κ)
  have m2 := measurable_rotatedCopy (κ := κ)
  set ψ : ℝ → ℝ := fun θ =>
      ∫ g, F (firstCopy g) * F (rotatedCopy θ g) ∂stdGaussianPi (κ ⊕ κ) with hψ
  set ψ' : ℝ → (κ ⊕ κ → ℝ) → ℝ := fun θ g =>
    F (firstCopy g) * ∑ j, D j (rotatedCopy θ g) * (cos θ * g (.inl j) - sin θ * g
        (.inr j)) with hψ'
  have hdiff : ∀ g θ, HasDerivAt (fun θ => F (firstCopy g) * F (rotatedCopy θ g)) (ψ' θ g) θ := by
    intro g θ
    have hin : HasDerivAt (fun θ => rotatedCopy θ g)
        (fun j => cos θ * g (.inl j) - sin θ * g (.inr j)) θ := by
      refine hasDerivAt_pi.2 fun j => ?_
      refine (((hasDerivAt_sin θ).mul_const _).add
        ((hasDerivAt_cos θ).mul_const _)).congr_deriv ?_
      ring
    have h := ((hF (rotatedCopy θ g)).comp_hasDerivAt θ hin).const_mul (F (firstCopy g))
    refine h.congr_deriv ?_
    simp [hψ', sum_apply]
  have hψ'm : ∀ θ, Measurable (ψ' θ) := fun θ => by
    simp only [hψ']
    fun_prop
  obtain ⟨C, c, hC, hc, hFb⟩ := growth_firstCopy hFg
  set bound : (κ ⊕ κ → ℝ) → ℝ := fun g =>
    C * exp (c * ∑ k, |g k|) * (√L * ∑ k, |g k|) with hbound
  have hb : ∀ θ g, ‖ψ' θ g‖ ≤ bound g := by
    intro θ g
    rw [norm_eq_abs, hψ', hbound, abs_mul]
    refine mul_le_mul (hFb g) ?_ (abs_nonneg _) (mul_nonneg hC (exp_pos _).le)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [Fintype.sum_sum_type, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul]
    refine mul_le_mul (hDb j _) ((abs_sub _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
      (sqrt_nonneg _)
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ)
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)
  have hbi : Integrable bound (stdGaussianPi (κ ⊕ κ)) := by
    have h1 : HasExponentialGrowth (fun g : κ ⊕ κ → ℝ => C * exp (c * ∑ k, |g k|)) :=
      ⟨C, c, hC, hc, fun g => (abs_of_nonneg (mul_nonneg hC (exp_pos _).le)).le⟩
    have h2 : HasExponentialGrowth (fun g : κ ⊕ κ → ℝ => √L * ∑ k, |g k|) :=
      .of_le_add_mul_sum le_rfl (sqrt_nonneg L) fun g => by
        rw [zero_add, abs_of_nonneg
          (mul_nonneg (sqrt_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _))]
    exact (h1.mul h2).integrable (Measurable.aestronglyMeasurable (by fun_prop))
  have hint : ∀ θ, Integrable (fun g =>
      F (firstCopy g) * F (rotatedCopy θ g)) (stdGaussianPi (κ ⊕ κ)) :=
    fun θ => ((growth_firstCopy hFg).mul (growth_rotatedCopy θ hFg)).integrable
      (Measurable.aestronglyMeasurable (by fun_prop))
  have hder : ∀ θ, HasDerivAt ψ (∫ g, ψ' θ g ∂stdGaussianPi (κ ⊕ κ)) θ := fun θ =>
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGaussianPi (κ ⊕ κ))
      (F := fun θ g => F (firstCopy g) * F (rotatedCopy θ g)) (F' := ψ') (x₀ := θ) (s := Set.univ)
      (bound := bound) Filter.univ_mem (.of_forall fun θ => (hint θ).aestronglyMeasurable)
      (hint θ) (hψ'm θ).aestronglyMeasurable (.of_forall fun g θ _ => hb θ g) hbi
      (.of_forall fun g θ _ => hdiff g θ)).2
  have hval : ∀ θ, ∫ g, ψ' θ g ∂stdGaussianPi (κ ⊕ κ)
      = cos θ * ∫ g, ∑ j, D j (firstCopy g) * D j (rotatedCopy θ g) ∂stdGaussianPi (κ ⊕ κ) :=
    integral_deriv_rotation hF hD hDm hD2m hFg hDg hD2g
  have hle : ∀ θ, ∫ g, ∑ j, D j (firstCopy g) * D j (rotatedCopy θ g) ∂stdGaussianPi
      (κ ⊕ κ) ≤ L := by
    intro θ
    have hpt : ∀ g, ∑ j, D j (firstCopy g) * D j (rotatedCopy θ g) ≤ L := fun g => by
      have h : ∑ j, D j (firstCopy g) * D j (rotatedCopy θ g)
          ≤ ∑ j, (D j (firstCopy g) ^ 2 + D j (rotatedCopy θ g) ^ 2) / 2 := sum_le_sum fun j _ => by
        have := two_mul_le_add_sq (D j (firstCopy g)) (D j (rotatedCopy θ g))
        linarith
      rw [← sum_div, sum_add_distrib] at h
      linarith [hL (firstCopy g), hL (rotatedCopy θ g)]
    have hi : Integrable (fun g =>
        ∑ j, D j (firstCopy g) * D j (rotatedCopy θ g)) (stdGaussianPi (κ ⊕ κ)) :=
      integrable_finsetSum _ fun j _ =>
          ((growth_firstCopy (hDg j)).mul (growth_rotatedCopy θ (hDg j))).integrable
        (Measurable.aestronglyMeasurable (by fun_prop))
    exact (integral_mono hi (integrable_const L) hpt).trans_eq (by simp)
  have hanti : AntitoneOn (fun θ => ψ θ - L * sin θ) (Set.Icc 0 (π / 2)) := by
    have hd : ∀ θ, HasDerivAt (fun θ => ψ θ - L * sin θ)
        ((∫ g, ψ' θ g ∂stdGaussianPi (κ ⊕ κ)) - L * cos θ) θ := fun θ =>
      (hder θ).sub ((hasDerivAt_sin θ).const_mul L)
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun θ _ => (hd θ).continuousAt.continuousWithinAt)
      (fun θ _ => (hd θ).differentiableAt.differentiableWithinAt) (fun θ hθ => ?_)
    have hθ' := interior_subset hθ
    have hc0 : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ'.1, pi_pos], hθ'.2⟩
    rw [(hd θ).deriv, hval]
    have := mul_le_mul_of_nonneg_left (hle θ) hc0
    linarith
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have h := hanti (Set.left_mem_Icc.2 hpi) (Set.right_mem_Icc.2 hpi) hpi
  have h1 : ψ (π / 2) = ∫ g, F g ^ 2 ∂stdGaussianPi κ := by
    rw [← integral_comp_inl_stdGaussianPi (L := κ) (fun g => F g ^ 2)]
    refine integral_congr_ae (.of_forall fun g => ?_)
    have : rotatedCopy (π / 2) g = firstCopy g := by
      funext j
      simp [rotatedCopy, firstCopy]
    simp only [this, sq]
    unfold firstCopy
    rfl
  have h0 : ψ 0 = (∫ g, F g ∂stdGaussianPi κ) ^ 2 := by
    have hmp := measurePreserving_sumPiEquivProdPi (X := fun _ : κ ⊕ κ => ℝ)
      (fun _ => gaussianReal 0 1)
    have he := hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)
      (fun p : (κ → ℝ) × (κ → ℝ) => F p.1 * F p.2)
    rw [integral_prod_mul] at he
    simp only [MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply] at he
    rw [sq, ← he]
    refine integral_congr_ae (.of_forall fun g => ?_)
    have : rotatedCopy 0 g = fun j => g (.inr j) := by
      funext j
      simp [rotatedCopy]
    simp only [this]
    unfold firstCopy
    rfl
  simp only [h0, h1, sin_zero, sin_pi_div_two, mul_zero, mul_one, sub_zero] at h
  linarith

omit [DecidableEq κ] in
/-- `log ∑ w σ exp (X σ)` is square integrable. -/
theorem memLp_two_log_expSum {S : Type*} [Fintype S] [Nonempty S] {w : S → ℝ}
    (hw : ∀ σ, 0 < w σ) (c : S → κ → ℝ) :
    MemLp (fun g => log (expSum w c g)) 2 (stdGaussianPi κ) := by
  have hm : Measurable (fun g => log (expSum w c g)) := measurable_expSum.log
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  have hg : HasExponentialGrowth (fun g => log (expSum w c g)) := .of_le_add_mul_sum (abs_nonneg _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (abs_log_expSum_le hw (abs_apply_le_sum_abs c))
  simp only [sq]
  exact (hg.mul hg).integrable (hm.mul hm).aestronglyMeasurable

omit [DecidableEq κ] in
/-- **The fluctuations of `log ∑ w σ exp (X σ)`**: its variance is at most the largest variance
of the `X σ`. -/
theorem variance_log_expSum_le {S : Type*} [Fintype S] [Nonempty S] {w : S → ℝ}
    (hw : ∀ σ, 0 < w σ) {c : S → κ → ℝ} {L : ℝ} (hL : ∀ σ, gaussianCov c σ σ ≤ L) :
    ∫ g, log (expSum w c g) ^ 2 ∂stdGaussianPi κ - gaussianLogSum w c ^ 2 ≤ L := by
  classical
  set D : κ → (κ → ℝ) → ℝ := fun j g => ∑ σ, expWeight w c g σ * c σ j with hD
  set D2 : κ → (κ → ℝ) → ℝ := fun j g =>
    ∑ σ, expWeight w c g σ * (c σ j - ∑ τ, expWeight w c g τ * c τ j) * c σ j with hD2
  refine variance_le_of_sum_sq_deriv_le (F := fun g => log (expSum w c g)) (D := D) (D2 := D2)
    (fun g => ?_) (fun j g => ?_) (fun j => by fun_prop) (fun j => by fun_prop) ?_
    (fun j => ?_) (fun g => ?_)
  · have h : HasFDerivAt (expSum w c)
        (∑ σ, w σ • (exp (∑ j, c σ j * g j)
          • ∑ j, c σ j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) j)) g := by
      refine HasFDerivAt.fun_sum fun σ _ => ?_
      refine (HasFDerivAt.exp ?_).const_mul (w σ)
      exact HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_apply j g).const_mul (c σ j)
    refine (h.log (expSum_pos hw g).ne').congr_fderiv ?_
    ext v
    simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, hD, expWeight]
    rw [mul_sum]
    have e : ∀ j, (∑ σ, w σ * exp (∑ i, c σ i * g i) / expSum w c g * c σ j) * v j
        = ∑ σ, (expSum w c g)⁻¹ * (w σ * (exp (∑ i, c σ i * g i) * (c σ j * v j))) := by
      intro j
      rw [sum_mul]
      exact sum_congr rfl fun σ _ => by ring
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    simp only [mul_sum]
  · exact HasDerivAt.fun_sum fun σ _ => (hasDerivAt_expWeight_update hw g j σ).mul_const (c σ j)
  · exact .of_le_add_mul_sum (abs_nonneg (log (∑ σ, w σ)))
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (abs_log_expSum_le hw (abs_apply_le_sum_abs c))
  · refine .sum _ fun σ _ => .mul (.mul (hasExponentialGrowth_expWeight hw σ) ?_) (.const _)
    have h : HasExponentialGrowth (fun g => ∑ τ, expWeight w c g τ * c τ j) :=
      .sum _ fun τ _ => (hasExponentialGrowth_expWeight hw τ).mul (.const _)
    exact (HasExponentialGrowth.const (c σ j)).add (.of_abs_le (fun g => (abs_neg _).le) h)
  · have hsq : ∀ j, D j g ^ 2 ≤ ∑ σ, expWeight w c g σ * c σ j ^ 2 := fun j => by
      have h := (Even.convexOn_pow (𝕜 := ℝ) even_two).map_sum_le (t := univ)
        (w := expWeight w c g) (p := fun σ => c σ j)
        (fun σ _ => (expWeight_pos hw g σ).le) (sum_expWeight hw g) (fun _ _ => Set.mem_univ _)
      simpa only [smul_eq_mul] using h
    refine (sum_le_sum fun j _ => hsq j).trans ?_
    rw [sum_comm]
    have e : ∀ σ, ∑ j, expWeight w c g σ * c σ j ^ 2
        = expWeight w c g σ * gaussianCov c σ σ := fun σ => by
      rw [gaussianCov, mul_sum]
      exact sum_congr rfl fun j _ => by rw [sq]
    simp only [e]
    refine (sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hL σ)
      (expWeight_pos hw g σ).le).trans_eq ?_
    rw [← sum_mul, sum_expWeight hw, one_mul]

end PhysicsMath.Mathematics

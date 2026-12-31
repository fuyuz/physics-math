module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.GlobalFlow

/-!
# The pendulum of a free electron laser

In the combined field of undulator and wave the phase `ψ` of an electron obeys the pendulum
`ψ' = ν`, `ν' = a cos ψ`. Solutions exist for all initial data, the final `ν` depends
continuously on the initial phase, and `ν(1) - ν(0)` has an expansion to second order in the
amplitude `a` with a bound on the error.

## Physical assumptions
- Input that describes the system: the pendulum equation in scaled variables (one dimensional,
  constant amplitude of the wave). Its derivation from the Lorentz force is not done here.

## Main definitions
- `IsPendulumMotion a ψ ν`, `freeFirst`, `freeSecond`

## Main results
- `exists_isPendulumMotion`, `IsPendulumMotion.continuous_final_rate`
- `IsPendulumMotion.expansion`

## References
- J. M. J. Madey, *Stimulated emission of bremsstrahlung in a periodic magnetic field*,
  J. Appl. Phys. **42**, 1906 (1971), doi 10.1063/1.1660466
-/

@[expose] public section

open Real Filter MeasureTheory Set intervalIntegral
open scoped Topology NNReal

namespace PhysicsMath.Electromagnetism.ParticleBeams

open PhysicsMath.Mathematics

/-- A motion of the pendulum in the wave of amplitude `a`. -/
structure IsPendulumMotion (a : ℝ) (ψ ν : ℝ → ℝ) : Prop where
  /-- `ν` is the rate of the phase. -/
  hasDerivAt_phase : ∀ t, HasDerivAt ψ (ν t) t
  /-- The wave changes the energy. -/
  hasDerivAt_rate : ∀ t, HasDerivAt ν (a * cos (ψ t)) t

private noncomputable def pendulumField (a : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.2, a * cos z.1)

private theorem lipschitz_pendulumField (a : ℝ) : ∃ K, LipschitzWith K (pendulumField a) :=
  ⟨_, LipschitzWith.prod_snd.prodMk
    ((lipschitzWith_smul a).comp (lipschitzWith_cos.comp (LipschitzWith.prod_fst (β := ℝ))))⟩

theorem exists_isPendulumMotion (a ψ₀ ν₀ : ℝ) :
    ∃ ψ ν : ℝ → ℝ, IsPendulumMotion a ψ ν ∧ ψ 0 = ψ₀ ∧ ν 0 = ν₀ := by
  obtain ⟨K, hK⟩ := lipschitz_pendulumField a
  obtain ⟨Z, -, h0, hZ⟩ := exists_isTame_flow (b := fun _ => pendulumField a)
    (hK.continuous.comp continuous_snd) fun _ => hK
  refine ⟨fun t => (Z t (ψ₀, ν₀)).1, fun t => (Z t (ψ₀, ν₀)).2, ⟨fun t => ?_, fun t => ?_⟩,
    by simp [h0], by simp [h0]⟩
  · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hZ (ψ₀, ν₀) t)
  · exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hZ (ψ₀, ν₀) t)

/-! ### One electron -/

variable {a ν₀ : ℝ} {ψ ν g : ℝ → ℝ} {P N : ℝ → ℝ → ℝ}

/-- `∫₀ᵗ (t - r) g(r) dr`, the second integral of `g`. -/
noncomputable def secondIntegral (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ r in (0 : ℝ)..t, (t - r) * g r

private theorem abs_secondIntegral_le {C t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ∀ r ∈ Icc (0 : ℝ) 1, |g r| ≤ C) : |secondIntegral g t| ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h 0 ⟨le_rfl, zero_le_one⟩)
  have := norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := C)
    (f := fun r => (t - r) * g r) fun r hr => by
      rw [uIoc_of_le ht.1] at hr
      rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hr.2)]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans
        (h r ⟨hr.1.le, hr.2.trans ht.2⟩)
      linarith [hr.1, ht.2]
  refine this.trans ?_
  rw [sub_zero, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right hC ht.2

/-- The phase is the free one plus the second integral of the force. -/
private theorem phase_eq (h : IsPendulumMotion a ψ ν) (t : ℝ) :
    ψ t = ψ 0 + ν 0 * t + a * secondIntegral (fun r => cos (ψ r)) t := by
  have hψ : Continuous ψ := continuous_iff_continuousAt.2 fun s =>
    (h.hasDerivAt_phase s).continuousAt
  have hc : Continuous fun r => cos (ψ r) := continuous_cos.comp hψ
  have hrc : Continuous fun r => r * cos (ψ r) := continuous_id.mul hc
  have e : ∀ t, secondIntegral (fun r => cos (ψ r)) t
      = t * (∫ r in (0 : ℝ)..t, cos (ψ r)) - ∫ r in (0 : ℝ)..t, r * cos (ψ r) := fun t => by
    rw [secondIntegral, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hc.const_mul t).intervalIntegrable _ _)
        (hrc.intervalIntegrable _ _)]
    simp only [sub_mul]
  have hrate : ∀ t, ν t = ν 0 + a * ∫ r in (0 : ℝ)..t, cos (ψ r) := fun t => by
    have := integral_eq_sub_of_hasDerivAt (fun s _ => h.hasDerivAt_rate s)
      ((hc.const_mul a).intervalIntegrable 0 t)
    rw [intervalIntegral.integral_const_mul] at this
    linarith
  have hd : ∀ s, HasDerivAt (fun s => ψ s - ν 0 * s
      - a * (s * (∫ r in (0 : ℝ)..s, cos (ψ r)) - ∫ r in (0 : ℝ)..s, r * cos (ψ r))) 0 s :=
    fun s => by
      have h1 := (hasDerivAt_id' s).mul (hc.integral_hasStrictDerivAt 0 s).hasDerivAt
      have h2 := (h1.sub (hrc.integral_hasStrictDerivAt 0 s).hasDerivAt).const_mul a
      refine (((h.hasDerivAt_phase s).sub ((hasDerivAt_id' s).const_mul (ν 0))).sub
        h2).congr_deriv ?_
      rw [hrate s]
      ring
  have k := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at k
  rw [e]
  linarith

private theorem abs_cos_taylor (x d : ℝ) : |cos (x + d) - cos x + sin x * d| ≤ d ^ 2 := by
  have hd : ∀ s, HasDerivAt (fun s => cos (x + s) - cos x + sin x * s)
      (-sin (x + s) + sin x) s := fun s => by
    have h := ((hasDerivAt_cos (x + s)).comp_const_add x s).sub_const (cos x)
    refine (h.add ((hasDerivAt_id' s).const_mul (sin x))).congr_deriv ?_
    rw [mul_one]
  have key := (convex_uIcc 0 d).norm_image_sub_le_of_norm_hasDerivWithin_le (C := |d|)
    (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => by
      have h1 := abs_sin_sub_sin_le x (x + s)
      rw [neg_add_eq_sub, norm_eq_abs]
      refine h1.trans ?_
      rw [sub_add_cancel_left, abs_neg]
      simpa using abs_sub_left_of_mem_uIcc hs) left_mem_uIcc right_mem_uIcc
  simpa [abs_mul_abs_self, sq] using key

/-- `∫₀¹ cos(θ + ν₀t) dt`: the change of `ν` to first order in `a`, divided by `a`. -/
noncomputable def freeFirst (ν₀ θ : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, cos (θ + ν₀ * t)

/-- The second order of the change of `ν`, divided by `a²`. -/
noncomputable def freeSecond (ν₀ θ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, -(sin (θ + ν₀ * t) * secondIntegral (fun r => cos (θ + ν₀ * r)) t)

/-- The second integral of a continuous function is continuous. -/
private theorem continuous_secondIntegral {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (secondIntegral g) := by
  have h2 : Continuous fun r => r * g r := continuous_id.mul hg
  have e : secondIntegral g
      = fun t => t * (∫ r in (0 : ℝ)..t, g r) - ∫ r in (0 : ℝ)..t, r * g r := funext fun t => by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hg.const_mul t).intervalIntegrable _ _)
        (h2.intervalIntegrable _ _)]
    simp only [secondIntegral, sub_mul]
  rw [e]
  exact (continuous_id.mul (continuous_primitive (fun _ _ => hg.intervalIntegrable _ _) 0)).sub
    (continuous_primitive (fun _ _ => h2.intervalIntegrable _ _) 0)

/-- A bound on `[0, 1]` bounds the integral over it. -/
private theorem abs_integral_zero_one_le {f : ℝ → ℝ} {C : ℝ} (h : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ C) :
    |∫ t in (0 : ℝ)..1, f t| ≤ C := by
  have := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := C) (f := f) fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht
    exact h t (Ioc_subset_Icc_self ht)
  simpa using this

/-- The remainder of the cosine at `x + d` when `d` is replaced by `a * e` in the linear term. -/
private theorem abs_cos_remainder_le {a x d e C : ℝ} (hd : d ^ 2 ≤ C) (he : |d - a * e| ≤ C) :
    |cos (x + d) - cos x - a * -(sin x * e)| ≤ C + C := by
  have h : |sin x * (d - a * e)| ≤ C := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans he
  rw [show cos (x + d) - cos x - a * -(sin x * e)
      = (cos (x + d) - cos x + sin x * d) - sin x * (d - a * e) by ring]
  exact (abs_sub _ _).trans (add_le_add ((abs_cos_taylor x d).trans hd) h)

/-- **Expansion of the change of `ν`** to first and to second order in `a`. -/
theorem IsPendulumMotion.expansion (h : IsPendulumMotion a ψ ν) {θ : ℝ} (hθ : ψ 0 = θ)
    (hν : ν 0 = ν₀) :
    |(ν 1 - ν₀) - a * freeFirst ν₀ θ| ≤ a ^ 2 ∧ |ν 1 - ν₀| ≤ |a| ∧
      |(ν 1 - ν₀) - a * freeFirst ν₀ θ - a ^ 2 * freeSecond ν₀ θ| ≤ 2 * |a| ^ 3 := by
  have hψ : Continuous ψ := continuous_iff_continuousAt.2 fun s =>
    (h.hasDerivAt_phase s).continuousAt
  have hc : Continuous fun r => cos (ψ r) := continuous_cos.comp hψ
  set D := fun t => secondIntegral (fun r => cos (θ + ν₀ * r)) t with hD
  set d := fun t => a * secondIntegral (fun r => cos (ψ r)) t with hd
  have hph : ∀ t, ψ t = θ + ν₀ * t + d t := fun t => by
    rw [phase_eq h t, hθ, hν]
  have hΔ : ν 1 - ν₀ = a * ∫ t in (0 : ℝ)..1, cos (ψ t) := by
    rw [← intervalIntegral.integral_const_mul, ← hν]
    exact (integral_eq_sub_of_hasDerivAt (fun s _ => h.hasDerivAt_rate s)
      ((hc.const_mul a).intervalIntegrable 0 1)).symm
  have hdle : ∀ t ∈ Icc (0 : ℝ) 1, |d t| ≤ |a| := fun t ht => by
    rw [hd, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a)
      (abs_secondIntegral_le ht fun r _ => abs_cos_le_one _)
  have hcos : ∀ t ∈ Icc (0 : ℝ) 1, |cos (ψ t) - cos (θ + ν₀ * t)| ≤ |a| := fun t ht => by
    refine (abs_cos_sub_cos_le _ _).trans ?_
    rw [hph t, add_sub_cancel_left]
    exact hdle t ht
  have hdD : ∀ t ∈ Icc (0 : ℝ) 1, |d t - a * D t| ≤ a ^ 2 := fun t ht => by
    have e : d t - a * D t
        = a * secondIntegral (fun r => cos (ψ r) - cos (θ + ν₀ * r)) t := by
      simp only [hd, hD, secondIntegral, mul_sub]
      rw [intervalIntegral.integral_sub, mul_sub]
      · exact ((continuous_const.sub continuous_id).mul hc).intervalIntegrable _ _
      · exact (by fun_prop : Continuous fun r => (t - r) * cos (θ + ν₀ * r)).intervalIntegrable
          _ _
    rw [e, abs_mul, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (abs_secondIntegral_le ht hcos) (abs_nonneg a)
  have hfree : Continuous fun t => cos (θ + ν₀ * t) := by fun_prop
  have hDc : Continuous D := continuous_secondIntegral hfree
  have hI : IntervalIntegrable (fun t => cos (ψ t) - cos (θ + ν₀ * t)) volume 0 1 :=
    (hc.sub hfree).intervalIntegrable _ _
  have hJ : Continuous fun t => -(sin (θ + ν₀ * t) * D t) :=
    ((by fun_prop : Continuous fun t => sin (θ + ν₀ * t)).mul hDc).neg
  have first : |(ν 1 - ν₀) - a * freeFirst ν₀ θ| ≤ a ^ 2 := by
    rw [hΔ, freeFirst, ← mul_sub, ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (hfree.intervalIntegrable _ _), abs_mul, ← sq_abs, sq]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
    exact abs_integral_zero_one_le hcos
  refine ⟨first, ?_, ?_⟩
  · rw [hΔ, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg a) ?_
    exact abs_integral_zero_one_le fun t _ => abs_cos_le_one _
  have e : (ν 1 - ν₀) - a * freeFirst ν₀ θ - a ^ 2 * freeSecond ν₀ θ
      = a * ∫ t in (0 : ℝ)..1,
        (cos (ψ t) - cos (θ + ν₀ * t) - a * -(sin (θ + ν₀ * t) * D t)) := by
    rw [intervalIntegral.integral_sub hI ((hJ.const_mul a).intervalIntegrable _ _),
      intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hfree.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hΔ, freeFirst, freeSecond]
    ring
  rw [e, abs_mul, show 2 * |a| ^ 3 = |a| * (2 * a ^ 2) by rw [← sq_abs a]; ring]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
  refine abs_integral_zero_one_le fun t ht => ?_
  rw [hph t, two_mul]
  exact abs_cos_remainder_le (sq_le_sq.2 (hdle t ht)) (hdD t ht)

/-- The change of `ν` depends continuously on the initial phase. -/
theorem IsPendulumMotion.continuous_final_rate (h : ∀ θ, IsPendulumMotion a (P θ) (N θ))
    (hP : ∀ θ, P θ 0 = θ)
    (hN : ∀ θ, N θ 0 = ν₀) : Continuous fun θ => N θ 1 := by
  obtain ⟨K, hK⟩ := lipschitz_pendulumField a
  have hsol : ∀ θ t, HasDerivAt (fun t => (P θ t, N θ t)) (pendulumField a (P θ t, N θ t)) t :=
    fun θ t => ((h θ).hasDerivAt_phase t).prodMk ((h θ).hasDerivAt_rate t)
  have hc : ∀ θ, Continuous fun t => (P θ t, N θ t) := fun θ =>
    continuous_iff_continuousAt.2 fun t => (hsol θ t).continuousAt
  refine (LipschitzWith.of_dist_le_mul (K := (exp K).toNNReal) fun θ θ' => ?_).continuous
  have h0 : dist (P θ 0, N θ 0) (P θ' 0, N θ' 0) ≤ dist θ θ' := by
    simp [Prod.dist_eq, hP, hN]
  have := dist_le_of_trajectories_ODE (v := fun _ => pendulumField a) (K := K) (a := 0) (b := 1)
    (fun _ => hK) (hc θ).continuousOn (fun t _ => (hsol θ t).hasDerivWithinAt)
    (hc θ').continuousOn (fun t _ => (hsol θ' t).hasDerivWithinAt) h0 1
    (right_mem_Icc.2 zero_le_one)
  rw [coe_toNNReal _ (exp_pos _).le, mul_comm]
  rw [sub_zero, mul_one, Prod.dist_eq] at this
  exact (le_max_right _ _).trans this

end PhysicsMath.Electromagnetism.ParticleBeams

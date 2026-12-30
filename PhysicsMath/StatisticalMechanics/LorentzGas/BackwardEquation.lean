module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import PhysicsMath.StatisticalMechanics.LorentzGas.IntegralEquation

/-!
# The equation of the random flight

The expectation `u(t, y, w) = E φ(X_t, V_t)` of the random flight that starts at `y` with the
velocity `w` solves the **backward linear Boltzmann equation**

`∂_t u = w·∇_y u + λ ∫ (w·m)₋ (u(y, w - 2 (w·m) m) - u(y, w)) dm`, `u(0, y, w) = φ(y, w)`.

It is proved in three forms: as an integral equation (`flightExpectation_isFlightSolution`), as a
derivative along the free flight for continuous `φ` (`IsFlightSolution.hasDerivAt_characteristic`)
and as the differential equation for differentiable `φ`
(`hasDerivAt_flightExpectation`). The integral equation has only one bounded continuous solution.
The gain term is in `GainTerm.lean`, the integral equation in `IntegralEquation.lean`; this file
has the differential equation.

## Physical assumptions
None. This is a theorem about the random flight.

## References
- H. Spohn, *The Lorentz process converges to a random flight process*, Commun. Math. Phys. **60**
  (1978) 277
-/


@[expose] public section

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
open scoped ENNReal Topology Nat ContDiff

namespace PhysicsMath.StatisticalMechanics.LorentzGas

variable {lam t M : ℝ} {y w : Space3} {n : ℕ} {f : Space3 × Space3 → ℝ}

/-! ## The differential equation -/

/-- The right side `λ ∫ (w·m)₋ (u(y, w') - u(y, w)) dm` of the collisions, as gain minus loss. -/
noncomputable def collisionTerm' (lam : ℝ) (g : Space3 → ℝ) (w : Space3) : ℝ :=
  gain lam g w - collisionRate lam w * g w

theorem collisionTerm'_eq_integral (hlam : 0 ≤ lam) {g : Space3 → ℝ} (hg : Continuous g)
    (w : Space3) : collisionTerm' lam g w
      = lam * ∫ m, max (-(w ⬝ᵥ m)) 0 * (g (reflect m w) - g w) ∂sphereMeasure 3 := by
  have h1 : Integrable (fun m => lam * max (-(w ⬝ᵥ m)) 0 * g w) (sphereMeasure 3) :=
    integrable_sphereMeasure
      ((continuous_gain_weight lam continuous_const continuous_id).mul continuous_const)
  have h2 : collisionRate lam w * g w
      = ∫ m, lam * max (-(w ⬝ᵥ m)) 0 * g w ∂sphereMeasure 3 := by
    rw [integral_mul_const, integral_gain_weight hlam]
  rw [collisionTerm', h2, gain, ← integral_sub (integrable_gain lam hg w) h1,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun m => by ring)

/-- **The equation along the free flight**: for a continuous solution,
`d/dt u(t, z - t w, w)` is the collision term. -/
theorem IsFlightSolution.hasDerivAt_characteristic {u : ℝ → Space3 → Space3 → ℝ}
    (h : IsFlightSolution lam f u)
    (hc : ContinuousOn (fun q : ℝ × Space3 × Space3 => u q.1 q.2.1 q.2.2) (Ici (0 : ℝ) ×ˢ univ))
    (ht : 0 < t) (z w : Space3) :
    HasDerivAt (fun s => u s (z - s • w) w)
      (collisionTerm' lam (fun v => u t (z - t • w) v) w) t := by
  set a := collisionRate lam w with ha
  set g : ℝ → ℝ := fun τ => gain lam (fun v => u (max τ 0) (z - τ • w) v) w with hg
  have hgc : Continuous g := by
    refine continuous_gain lam ?_ continuous_const
    exact hc.comp_continuous (by fun_prop : Continuous fun q : ℝ × Space3 =>
      (max q.1 0, z - q.1 • w, q.2)) fun q => ⟨le_max_right q.1 0, mem_univ _⟩
  have hI : Continuous fun τ => exp (a * τ) * g τ := (by fun_prop : Continuous
    fun τ => exp (a * τ)).mul hgc
  have hrep : ∀ s, 0 ≤ s → u s (z - s • w) w
      = exp (-(a * s)) * (f (z, w) + ∫ τ in (0 : ℝ)..s, exp (a * τ) * g τ) := by
    intro s hs
    rw [h s hs, ← ha, sub_add_cancel, mul_add, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hs] at hτ
    have e1 : z - s • w + (s - τ) • w = z - τ • w := by
      rw [sub_smul]
      abel
    have e2 : exp (-(a * (s - τ))) = exp (-(a * s)) * exp (a * τ) := by
      rw [← exp_add]
      congr 1
      ring
    simp only [hg, max_eq_left hτ.1, e1, e2, mul_assoc]
  have h1 : HasDerivAt (fun s => exp (-(a * s))) (-a * exp (-(a * t))) t := by
    have := (((hasDerivAt_id t).const_mul a).neg).exp
    simp only [id_eq, mul_one] at this
    rwa [mul_comm] at this
  have h2 := (hI.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (f (z, w))
  have h3 := h1.mul h2
  have hval : -a * exp (-(a * t)) * (f (z, w) + ∫ τ in (0 : ℝ)..t, exp (a * τ) * g τ)
      + exp (-(a * t)) * (exp (a * t) * g t)
      = collisionTerm' lam (fun v => u t (z - t • w) v) w := by
    have e1 : exp (-(a * t)) * exp (a * t) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    have e2 : g t = gain lam (fun v => u t (z - t • w) v) w := by
      simp only [hg, max_eq_left ht.le]
    rw [collisionTerm', ← ha, hrep t ht.le, ← mul_assoc (exp (-(a * t))), e1, e2]
    ring
  rw [hval] at h3
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  exact hrep s hs.le

/-! ### Differentiable initial values -/

theorem pathState_add (n : ℕ) (p : Collisions n) (y w : Space3) (t : ℝ) :
    pathState n p y w t = (y + (pathState n p 0 w t).1, (pathState n p 0 w t).2) := by
  induction n generalizing y w t with
  | zero => simp [pathState]
  | succ n ih =>
    simp only [pathState]
    split_ifs
    · simp
    · rw [ih _ (y + (p 0).1 • w), ih _ (0 + (p 0).1 • w), zero_add, add_assoc]

/-- The random flight is invariant under translations. -/
theorem flightLaw_eq_map (lam t : ℝ) (y w : Space3) :
    flightLaw lam t y w = (flightLaw lam t 0 w).map fun z => (y + z.1, z.2) := by
  have hT : Measurable fun z : Space3 × Space3 => (y + z.1, z.2) := by fun_prop
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg hT, lintegral_flightLaw lam t y w hg,
    lintegral_flightLaw lam t 0 w (f := fun z => g (y + z.1, z.2)) (hg.comp hT)]
  refine tsum_congr fun n => ?_
  rw [← lintegral_flightWeight lam n hg,
    ← lintegral_flightWeight lam n (f := fun z => g (y + z.1, z.2)) (hg.comp hT)]
  refine lintegral_congr fun p => ?_
  rw [pathState_add n p y]

theorem flightExpectation_eq_integral_translate (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hf : Continuous f)
    (hfM : ∀ z, |f z| ≤ M) (y w : Space3) :
    flightExpectation lam f t y w = ∫ z, f (y + z.1, z.2) ∂flightLaw lam t 0 w := by
  rw [← integral_flightLaw hlam ht hf hfM, flightLaw_eq_map,
    integral_map (by fun_prop : Measurable fun z : Space3 × Space3 => (y + z.1, z.2)).aemeasurable
      hf.aestronglyMeasurable]

/-- The derivative in the position may be taken under the expectation. -/
theorem hasFDerivAt_flightExpectation (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    (hfM : ∀ z, |f z| ≤ M) {M' : ℝ} (hfM' : ∀ z, ‖fderiv ℝ f z‖ ≤ M') (y w : Space3) :
    HasFDerivAt (fun y => flightExpectation lam f t y w)
      (∫ z, (fderiv ℝ f (y + z.1, z.2)).comp (ContinuousLinearMap.inl ℝ Space3 Space3)
        ∂flightLaw lam t 0 w) y := by
  have := isProbabilityMeasure_flightLaw hlam ht 0 w
  have hfc := hf.continuous
  have hf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hF' : ∀ x : Space3, Continuous fun z : Space3 × Space3 =>
      (fderiv ℝ f (x + z.1, z.2)).comp (ContinuousLinearMap.inl ℝ Space3 Space3) := fun x =>
    (hf'.comp (by fun_prop : Continuous fun z : Space3 × Space3 => (x + z.1, z.2))).clm_comp
      continuous_const
  have h : HasFDerivAt (fun x => ∫ z, f (x + z.1, z.2) ∂flightLaw lam t 0 w)
      (∫ z, (fderiv ℝ f (y + z.1, z.2)).comp (ContinuousLinearMap.inl ℝ Space3 Space3)
        ∂flightLaw lam t 0 w) y := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (bound := fun _ => M')
      (F' := fun x z => (fderiv ℝ f (x + z.1, z.2)).comp (ContinuousLinearMap.inl ℝ Space3 Space3))
      univ_mem (Eventually.of_forall fun x => (hfc.comp
        (by fun_prop : Continuous fun z : Space3 × Space3 => (x + z.1, z.2))).aestronglyMeasurable)
      (Integrable.of_bound (hfc.comp (by fun_prop : Continuous
        fun z : Space3 × Space3 => (y + z.1, z.2))).aestronglyMeasurable M
        (Eventually.of_forall fun z => hfM _))
      (hF' y).aestronglyMeasurable (Eventually.of_forall fun z x _ => ?_)
      (integrable_const (μ := flightLaw lam t 0 w) M')
      (Eventually.of_forall fun z x _ => ?_)
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul (hfM' _) (ContinuousLinearMap.norm_inl_le_one ℝ Space3 Space3)
        (norm_nonneg _) ((norm_nonneg _).trans (hfM' 0))).trans_eq (mul_one _)
    · have h1 : HasFDerivAt (fun x : Space3 => (x + z.1, z.2))
          (ContinuousLinearMap.inl ℝ Space3 Space3) x :=
        ((hasFDerivAt_id x).add_const z.1).prodMk (hasFDerivAt_const z.2 x)
      exact ((hf.differentiable one_ne_zero) _).hasFDerivAt.comp x h1
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  exact flightExpectation_eq_integral_translate hlam ht hfc hfM x w

/-- **The backward linear Boltzmann equation**:
`∂_t u = w·∇_y u + λ ∫ (w·m)₋ (u(y, w') - u(y, w)) dm`. -/
theorem hasDerivAt_flightExpectation (hlam : 0 ≤ lam) (ht : 0 < t) (hf : ContDiff ℝ 1 f)
    (hfM : ∀ z, |f z| ≤ M) {M' : ℝ} (hfM' : ∀ z, ‖fderiv ℝ f z‖ ≤ M') (y w : Space3) :
    HasDerivAt (fun s => flightExpectation lam f s y w)
      (fderiv ℝ (fun y => flightExpectation lam f t y w) y w
        + collisionTerm' lam (fun v => flightExpectation lam f t y v) w) t := by
  have hfc := hf.continuous
  set u := flightExpectation lam f with hu
  have hsol : IsFlightSolution lam f u := flightExpectation_isFlightSolution hlam hfc hfM
  have huc := continuousOn_flightExpectation hlam hfc hfM
  rw [← hu] at huc
  set F : ℝ → Space3 → ℝ := fun τ x => collisionTerm' lam (fun v => u (max τ 0) x v) w with hF
  have hFc : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun q : (ℝ × Space3) × Space3 => u (max q.1.1 0) q.1.2 q.2 :=
      huc.comp_continuous (by fun_prop : Continuous fun q : (ℝ × Space3) × Space3 =>
        (max q.1.1 0, q.1.2, q.2)) fun q => ⟨le_max_right q.1.1 0, mem_univ _⟩
    exact (continuous_gain lam h1 continuous_const).sub (continuous_const.mul
      (h1.comp (by fun_prop : Continuous fun q : ℝ × Space3 => (q, w))))
  set G : ℝ → ℝ → ℝ := fun s τ => F τ (y + (s - τ) • w) with hG
  have hGc : Continuous (Function.uncurry G) :=
    hFc.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.2, y + (q.1 - q.2) • w))
  have hGs : ∀ s, Continuous (G s) := fun s => hGc.comp (by fun_prop : Continuous
    fun τ : ℝ => (s, τ))
  -- the change along the free flight
  have hchar : ∀ s, 0 < s → u s y w - u t (y + (s - t) • w) w = ∫ τ in t..s, G s τ := by
    intro s hs
    set z := y + s • w with hz
    have e1 : y = z - s • w := by rw [hz, add_sub_cancel_right]
    have e2 : y + (s - t) • w = z - t • w := by
      rw [hz, sub_smul]
      abel
    have hpos : ∀ τ ∈ uIcc t s, 0 < τ := fun τ hτ => (lt_min ht hs).trans_le hτ.1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ => u τ (z - τ • w) w) (f' := G s) (a := t) (b := s) (fun τ hτ => by
        have := hsol.hasDerivAt_characteristic huc (hpos τ hτ) z w
        have e3 : y + (s - τ) • w = z - τ • w := by
          rw [hz, sub_smul]
          abel
        simpa only [hG, hF, max_eq_left (hpos τ hτ).le, e3] using this)
      ((hGs s).intervalIntegrable _ _)
    rw [h, e2]
    conv_lhs => rw [e1]
  have hfirst : HasDerivAt (fun s => ∫ τ in t..s, G s τ) (G t t) t := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, t), dist (Function.uncurry G q) (G t t) < ε :=
      (hGc.tendsto (t, t)).eventually (Metric.ball_mem_nhds _ hε)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
    filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    have hbound : ‖∫ τ in t..s, (G s τ - G t t)‖ ≤ ε * |s - t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
      have hτ' : |τ - t| ≤ |s - t| := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hτ)
      have hd : dist ((s, τ) : ℝ × ℝ) (t, t) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨hs, ?_⟩
        rw [Real.dist_eq]
        exact hτ'.trans_lt (by rwa [Metric.mem_ball, Real.dist_eq] at hs)
      rw [← dist_eq_norm]
      exact (hball hd).le
    rw [intervalIntegral.integral_sub ((hGs s).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const] at hbound
    simpa only [intervalIntegral.integral_same, sub_zero, Real.norm_eq_abs] using hbound
  have hsecond : HasDerivAt (fun s => u t (y + (s - t) • w) w)
      (fderiv ℝ (fun y => u t y w) y w) t := by
    have h1 : HasDerivAt (fun s : ℝ => y + (s - t) • w) w t := by
      have := (((hasDerivAt_id t).sub_const t).smul_const w).const_add y
      simpa using this
    have h2 : HasFDerivAt (fun y => u t y w) (fderiv ℝ (fun y => u t y w) y)
        (y + (t - t) • w) := by
      rw [sub_self, zero_smul, add_zero]
      exact (hasFDerivAt_flightExpectation hlam ht.le hf hfM hfM' y w).differentiableAt.hasFDerivAt
    exact h2.comp_hasDerivAt t h1
  have hGtt : G t t = collisionTerm' lam (fun v => u t y v) w := by
    simp only [hG, hF, sub_self, zero_smul, add_zero, max_eq_left ht.le]
  rw [← hGtt, add_comm]
  refine (hfirst.add hsecond).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  simp only [Pi.add_apply]
  rw [← hchar s hs, sub_add_cancel]

end PhysicsMath.StatisticalMechanics.LorentzGas

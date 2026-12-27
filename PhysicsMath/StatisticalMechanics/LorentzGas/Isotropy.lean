module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import PhysicsMath.StatisticalMechanics.LorentzGas.Densities

/-!
# Isotropic scattering and diffusion

A hard sphere in three dimensions scatters isotropically: the velocity after a collision is uniform
on the sphere of the initial speed, whatever the velocity before it. So the velocity of the random
flight is the initial one with probability `e^{-λπ|w|t}` and uniform otherwise:

`E g(V_t) = e^{-at} g(w) + (1 - e^{-at}) ⟨g⟩`, `a = λπ|w|`.

The velocity autocorrelation is `|w|² e^{-at}`, and the **Green–Kubo formula** gives the diffusion
coefficient `D = ∫_0^∞ E(V_0·V_t)/3 dt = |w|/(3λπ)`.

## Physical assumptions
None. These are theorems about the random flight.

## Main results
- `gain_eq_velocityAverage`: the velocity after a collision is uniform
- `integral_velocity_flightLaw`: the distribution of the velocity at the time `t`
- `ae_radius_velocity`, `integral_velocity_coordinate`, `velocityAutocorrelation_eq`
- `greenKubo_diffusionCoefficient`: `D = |w|/(3λπ)`

The growth `E|X_t - y|²/t → 6D` of the mean square displacement is not proved here.

## References
- H. Spohn, Commun. Math. Phys. **60** (1978) 277
-/

@[expose] public section

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
open scoped ENNReal Topology

namespace PhysicsMath.StatisticalMechanics.LorentzGas

variable {lam t B : ℝ} {y w : Space3} {g : Space3 → ℝ}

/-- The average of `g` over the velocities with the speed of `w`. -/
noncomputable def velocityAverage (g : Space3 → ℝ) (w : Space3) : ℝ :=
  (4 * π)⁻¹ * ∫ m, g (radius w • m) ∂sphereMeasure 3

instance : IsFiniteMeasure (sphereMeasure 3) := by
  constructor
  rw [sphereMeasure_three_univ]
  exact ENNReal.ofReal_lt_top

theorem real_sphereMeasure_three_univ : (sphereMeasure 3).real univ = 4 * π := by
  rw [Measure.real, sphereMeasure_three_univ, ENNReal.toReal_ofReal (by positivity)]

theorem velocityAverage_const (c : ℝ) (w : Space3) : velocityAverage (fun _ => c) w = c := by
  rw [velocityAverage, integral_const, real_sphereMeasure_three_univ, smul_eq_mul]
  field_simp

theorem continuous_velocityAverage (hg : Continuous g) : Continuous (velocityAverage g) := by
  have h : Continuous (Function.uncurry fun (w m : Space3) => g (radius w • m)) :=
    hg.comp ((continuous_radius_space3.comp continuous_fst).smul continuous_snd)
  have := continuous_parametric_integral_of_continuous (μ := sphereMeasure 3) h
    isCompact_unitSphere
  simp only [restrict_unitSphere] at this
  exact continuous_const.mul this

theorem abs_velocityAverage_le (hgB : ∀ v, |g v| ≤ B) (w : Space3) :
    |velocityAverage g w| ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := sphereMeasure 3)
    (f := fun m => g (radius w • m)) (Eventually.of_forall fun m => hgB _)
  rw [real_sphereMeasure_three_univ, Real.norm_eq_abs] at h
  rw [velocityAverage, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (4 * π)⁻¹)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  field_simp

private theorem gain_of_nonneg (hlam : 0 ≤ lam) (hg : Continuous g) (hg0 : ∀ v, 0 ≤ g v)
    (w : Space3) : gain lam g w = collisionRate lam w * velocityAverage g w := by
  have hw : ∀ m : Space3, 0 ≤ lam * max (-(w ⬝ᵥ m)) 0 := fun m =>
    mul_nonneg hlam (le_max_right _ _)
  have hgm : Integrable (fun m => g (radius w • m)) (sphereMeasure 3) :=
    integrable_sphereMeasure (hg.comp (by fun_prop : Continuous fun m : Space3 => radius w • m))
  have hl : ENNReal.ofReal (gain lam g w)
      = ENNReal.ofReal (lam * (radius w / 4) * ∫ m, g (radius w • m) ∂sphereMeasure 3) := by
    rw [gain, ofReal_integral_eq_lintegral_ofReal (integrable_gain lam hg w)
      (Eventually.of_forall fun m => mul_nonneg (hw m) (hg0 _)),
      ENNReal.ofReal_mul (mul_nonneg hlam (div_nonneg (radius_nonneg w) (by norm_num))),
      ofReal_integral_eq_lintegral_ofReal hgm (Eventually.of_forall fun m => hg0 _),
      ENNReal.ofReal_mul hlam, mul_assoc,
      ← lintegral_sphereMeasure_reflect w hg.measurable.ennreal_ofReal,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun m => ?_
    rw [ENNReal.ofReal_mul (hw m), ENNReal.ofReal_mul hlam, ENNReal.ofReal_max,
      ENNReal.ofReal_zero, max_eq_left zero_le, mul_assoc]
  have h := congrArg ENNReal.toReal hl
  rw [ENNReal.toReal_ofReal (gain_nonneg hlam hg0 w), ENNReal.toReal_ofReal (mul_nonneg
    (mul_nonneg hlam (div_nonneg (radius_nonneg w) (by norm_num)))
    (integral_nonneg fun m => hg0 _))] at h
  rw [h, collisionRate, velocityAverage]
  field_simp

/-- **The velocity after a collision is uniformly distributed** on the sphere: the gain term is
the rate of collisions times the average over the sphere. -/
theorem gain_eq_velocityAverage (hlam : 0 ≤ lam) (hg : Continuous g) (hgB : ∀ v, |g v| ≤ B)
    (w : Space3) : gain lam g w = collisionRate lam w * velocityAverage g w := by
  have h0 : ∀ v, 0 ≤ g v + B := fun v => by
    have := (abs_le.1 (hgB v)).1
    linarith
  have h1 := gain_of_nonneg (g := fun v => g v + B) hlam (hg.add continuous_const) h0 w
  have hgain : gain lam (fun v => g v + B) w = gain lam g w + gain lam (fun _ => B) w := by
    unfold gain
    rw [← integral_add (integrable_gain lam hg w) (integrable_gain lam continuous_const w)]
    exact integral_congr_ae (Eventually.of_forall fun m => by ring)
  have hconst : gain lam (fun _ => B) w = collisionRate lam w * B := by
    rw [gain, integral_mul_const, integral_gain_weight hlam]
  have havg : velocityAverage (fun v => g v + B) w = velocityAverage g w + B := by
    conv_rhs => rw [← velocityAverage_const B w]
    unfold velocityAverage
    rw [integral_add (integrable_sphereMeasure (g := fun m => g (radius w • m))
      (hg.comp (by fun_prop : Continuous fun m : Space3 => radius w • m)))
      (integrable_const B), mul_add]
  rw [hgain, hconst, havg, mul_add] at h1
  exact add_right_cancel h1

/-- **The distribution of the velocity**: the initial one if there was no collision, and uniform
otherwise. -/
theorem integral_velocity_flightLaw (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hg : Continuous g)
    (hgB : ∀ v, |g v| ≤ B) (y w : Space3) :
    ∫ z, g z.2 ∂flightLaw lam t y w
      = exp (-(collisionRate lam w * t)) * g w
        + (1 - exp (-(collisionRate lam w * t))) * velocityAverage g w := by
  have hf : Continuous fun z : Space3 × Space3 => g z.2 := hg.comp continuous_snd
  have hfB : ∀ z : Space3 × Space3, |g z.2| ≤ B := fun z => hgB _
  set u : ℝ → Space3 → Space3 → ℝ := fun t _ w => exp (-(collisionRate lam w * t)) * g w
    + (1 - exp (-(collisionRate lam w * t))) * velocityAverage g w with hu
  have hucont : Continuous fun q : ℝ × Space3 × Space3 => u q.1 q.2.1 q.2.2 := by
    have ha : Continuous fun q : ℝ × Space3 × Space3 => exp (-(collisionRate lam q.2.2 * q.1)) :=
      ((((continuous_collisionRate lam).comp (by fun_prop)).mul continuous_fst)).neg.rexp
    exact (ha.mul (hg.comp (by fun_prop))).add ((continuous_const.sub ha).mul
      ((continuous_velocityAverage hg).comp (by fun_prop)))
  have huB : ∀ t, 0 ≤ t → ∀ y w, |u t y w| ≤ B := by
    intro t ht y w
    set E := exp (-(collisionRate lam w * t)) with hE
    have hE0 : 0 ≤ E := exp_nonneg _
    have hE1 : 0 ≤ 1 - E := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2
      (mul_nonneg (collisionRate_nonneg hlam w) ht)))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hE0, abs_of_nonneg hE1]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hgB w) hE0)
      (mul_le_mul_of_nonneg_left (abs_velocityAverage_le hgB w) hE1)).trans_eq ?_
    ring
  have hsol : IsFlightSolution lam (fun z => g z.2) u := by
    intro t ht y w
    set a := collisionRate lam w with ha
    set A := velocityAverage g w with hA
    have hgain : ∀ τ, gain lam (fun v => u τ (y + (t - τ) • w) v) w = a * A := by
      intro τ
      set E := exp (-(a * τ)) with hE
      have h1 : gain lam (fun v => u τ (y + (t - τ) • w) v) w
          = gain lam (fun v => E * g v + (1 - E) * A) w := by
        refine integral_congr_ae ?_
        filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with m hm
        have h2 : velocityAverage g (reflect m w) = A := by
          rw [hA, velocityAverage, velocityAverage, radius_reflect hm]
        simp only [hu, collisionRate_reflect hm, h2, ← ha, hE]
      have hc : Continuous fun v => E * g v + (1 - E) * A :=
        (continuous_const.mul hg).add continuous_const
      have h3 : gain lam (fun v => E * g v + (1 - E) * A) w
          = E * gain lam g w + (1 - E) * A * a := by
        unfold gain
        rw [ha, ← integral_gain_weight hlam, ← integral_const_mul, ← integral_const_mul,
          ← integral_add ((integrable_gain lam hg w).const_mul _)
            ((integrable_sphereMeasure (g := fun m => lam * max (-(w ⬝ᵥ m)) 0)
              (continuous_gain_weight lam continuous_const continuous_id)).const_mul _)]
        exact integral_congr_ae (Eventually.of_forall fun m => by ring)
      rw [h1, h3, gain_eq_velocityAverage hlam hg hgB, ← ha, ← hA]
      ring
    have hexp : ∫ τ in (0 : ℝ)..t, exp (-(a * (t - τ))) * a = 1 - exp (-(a * t)) := by
      have h : ∀ τ ∈ uIcc 0 t, HasDerivAt (fun τ => exp (-(a * (t - τ))))
          (exp (-(a * (t - τ))) * a) τ := by
        intro τ _
        have := ((((hasDerivAt_id τ).const_sub t).const_mul a).neg).exp
        simpa using this
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp
    have hint : ∫ τ in (0 : ℝ)..t, exp (-(a * (t - τ)))
        * gain lam (fun v => u τ (y + (t - τ) • w) v) w = (1 - exp (-(a * t))) * A := by
      simp_rw [hgain, ← mul_assoc]
      rw [intervalIntegral.integral_mul_const, hexp]
    change u t y w = exp (-(a * t)) * g w + ∫ τ in (0 : ℝ)..t, exp (-(a * (t - τ)))
      * gain lam (fun v => u τ (y + (t - τ) • w) v) w
    rw [hint]
  have hcont := continuousOn_flightExpectation hlam hf hfB
  rw [integral_flightLaw hlam ht hf hfB]
  exact (flightExpectation_isFlightSolution hlam hf hfB).unique hlam hsol hcont
    hucont.continuousOn (fun t ht y w => abs_flightExpectation_le hlam hfB ht y w) huB ht y w

/-! ## The velocity autocorrelation -/

/-- The speed of the random flight is constant. -/
theorem ae_radius_velocity (hlam : 0 ≤ lam) (ht : 0 ≤ t) (y w : Space3) :
    ∀ᵐ z ∂flightLaw lam t y w, radius z.2 = radius w := by
  have := isProbabilityMeasure_flightLaw hlam ht y w
  set g : Space3 → ℝ := fun v => min |radius v - radius w| 1 with hg
  have hgc : Continuous g :=
    (continuous_radius_space3.sub continuous_const).abs.min continuous_const
  have hg0 : ∀ v, 0 ≤ g v := fun v => le_min (abs_nonneg _) zero_le_one
  have hgB : ∀ v, |g v| ≤ 1 := fun v => by
    rw [abs_of_nonneg (hg0 v)]
    exact min_le_right _ _
  have h := integral_velocity_flightLaw hlam ht hgc hgB y w
  have h1 : g w = 0 := by simp [hg]
  have h2 : velocityAverage g w = 0 := by
    have : ∀ᵐ m ∂sphereMeasure 3, g (radius w • m) = 0 := by
      filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with m hm
      have hm1 : radius m = 1 := by
        rw [radius, radiusSq_eq_dotProduct_self, hm, sqrt_one]
      simp [hg, radius_smul, hm1, abs_of_nonneg (radius_nonneg w)]
    rw [velocityAverage, integral_congr_ae this, integral_zero, mul_zero]
  rw [h1, h2, mul_zero, mul_zero, add_zero] at h
  have hint : Integrable (fun z : Space3 × Space3 => g z.2) (flightLaw lam t y w) :=
    Integrable.of_bound (hgc.comp continuous_snd).aestronglyMeasurable 1
      (Eventually.of_forall fun z => hgB _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun z => hg0 _) hint).1 h] with z hz
  have h3 : min |radius z.2 - radius w| 1 = 0 := hz
  rcases min_choice |radius z.2 - radius w| 1 with h4 | h4 <;> rw [h4] at h3
  · exact sub_eq_zero.1 (abs_eq_zero.1 h3)
  · exact absurd h3 one_ne_zero

theorem abs_apply_le_radius (v : Space3) (i : Fin 3) : |v i| ≤ radius v := by
  rw [radius, ← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (Finset.single_le_sum (f := fun j => v j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- The mean velocity decays exponentially: `E V_t = e^{-λπ|w|t} w`. -/
theorem integral_velocity_coordinate (hlam : 0 ≤ lam) (ht : 0 ≤ t) (y w : Space3) (i : Fin 3) :
    ∫ z, z.2 i ∂flightLaw lam t y w = exp (-(collisionRate lam w * t)) * w i := by
  set r := radius w with hr
  have hr0 : 0 ≤ r := radius_nonneg w
  set g : Space3 → ℝ := fun v => max (-r) (min (v i) r) with hg
  have hgc : Continuous g := continuous_const.max ((continuous_apply i).min continuous_const)
  have hgB : ∀ v, |g v| ≤ r := fun v =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have heq : ∀ v : Space3, radius v = r → g v = v i := by
    intro v hv
    have h := abs_le.1 (hv ▸ abs_apply_le_radius v i)
    simp only [hg, min_eq_left h.2, max_eq_right h.1]
  have hodd : ∀ x : ℝ, max (-r) (min (-x) r) = -max (-r) (min x r) := by
    intro x
    simp only [max_def, min_def]
    split_ifs <;> linarith
  have havg : velocityAverage g w = 0 := by
    have hneg : Measure.map (isometryMap (LinearIsometryEquiv.neg ℝ)) (sphereMeasure 3)
        = sphereMeasure 3 := (measurePreserving_isometryMap_sphereMeasure _).map_eq
    have h : ∫ m, g (r • m) ∂sphereMeasure 3 = -∫ m, g (r • m) ∂sphereMeasure 3 := by
      conv_lhs => rw [← hneg]
      have hgr : Continuous fun m : Space3 => g (r • m) :=
        hgc.comp (by fun_prop : Continuous fun m : Space3 => r • m)
      rw [integral_map (f := fun m : Space3 => g (r • m)) (measurable_isometryMap _).aemeasurable
        hgr.aestronglyMeasurable, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun m => ?_)
      have : isometryMap (LinearIsometryEquiv.neg ℝ) m = -m := by
        ext j
        simp [isometryMap]
      simp only [this, hg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_neg, hodd]
    rw [velocityAverage, ← hr, show ∫ m, g (r • m) ∂sphereMeasure 3 = 0 by linarith, mul_zero]
  have h := integral_velocity_flightLaw hlam ht hgc hgB y w
  rw [havg, mul_zero, add_zero, heq w hr.symm] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [ae_radius_velocity hlam ht y w] with z hz
  exact (heq _ hz).symm

/-- The velocity autocorrelation `E (V_0 · V_t)` of the random flight that starts with the
velocity `w`. -/
noncomputable def velocityAutocorrelation (lam : ℝ) (w : Space3) (t : ℝ) : ℝ :=
  ∫ z, w ⬝ᵥ z.2 ∂flightLaw lam t 0 w

theorem velocityAutocorrelation_eq (hlam : 0 ≤ lam) (ht : 0 ≤ t) (w : Space3) :
    velocityAutocorrelation lam w t = radiusSq w * exp (-(collisionRate lam w * t)) := by
  have := isProbabilityMeasure_flightLaw hlam ht 0 w
  have hint : ∀ i : Fin 3, Integrable (fun z : Space3 × Space3 => z.2 i)
      (flightLaw lam t 0 w) := by
    intro i
    refine Integrable.of_bound ((continuous_apply i).comp continuous_snd).aestronglyMeasurable
      (radius w) ?_
    filter_upwards [ae_radius_velocity hlam ht 0 w] with z hz
    exact hz ▸ abs_apply_le_radius z.2 i
  unfold velocityAutocorrelation dotProduct
  rw [integral_finsetSum _ fun i _ => (hint i).const_mul _, radiusSq_eq_dotProduct_self,
    dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_velocity_coordinate hlam ht]
  ring

/-- **The Green–Kubo formula**: `D = ∫_0^∞ E(V_0·V_t)/3 dt = |w|/(3λπ)`. -/
theorem greenKubo_diffusionCoefficient (hlam : 0 < lam) (hw : w ≠ 0) :
    ∫ t in Ioi (0 : ℝ), velocityAutocorrelation lam w t / 3 = radius w / (3 * lam * π) := by
  have hr : 0 < radius w := by
    refine (radius_nonneg w).lt_of_ne fun h => hw ?_
    ext i
    have := abs_apply_le_radius w i
    rw [← h] at this
    exact abs_nonpos_iff.1 this
  have ha : 0 < collisionRate lam w := mul_pos (mul_pos hlam pi_pos) hr
  have h : ∀ t ∈ Ioi (0 : ℝ), velocityAutocorrelation lam w t / 3
      = radiusSq w / 3 * exp (-collisionRate lam w * t) := by
    intro t ht
    rw [velocityAutocorrelation_eq hlam.le (le_of_lt ht), neg_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.2 ha), mul_zero, exp_zero, ← radius_sq, collisionRate]
  field_simp

end PhysicsMath.StatisticalMechanics.LorentzGas

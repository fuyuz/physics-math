module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import PhysicsMath.Mathematics.GlobalFlow
public import PhysicsMath.Mathematics.TransportDistance

/-!
# The Vlasov equation: characteristics and solutions

Particles of one kind move in a space `E`; a state of one particle is a point `z = (x, v)` of the
phase space `E × E`, and the distribution of the particles is a measure `μ` on phase space. In the
**mean-field** description every particle feels the force per mass
`(K * ρ)(x) = ∫ K(x - y) dμ(y, w)` of all the others, and moves along the **characteristics**
`x' = v`, `v' = (K * ρ_t)(x)`. The distribution is carried along: `μ_t = (Z_t)_* μ_0`. In the weak
sense this is the **Vlasov equation** `∂_t μ + v · ∇_x μ + (K * ρ) · ∇_v μ = 0`.

No physical assumption is made here. The Vlasov equation is not a postulate: `Particles.lean` and
`MeanFieldLimit.lean` derive it from Newton's laws.

The norm on `E × E` is `max ‖x‖ ‖v‖`.

## Main definitions
- `meanForce K μ`, `vlasovField K μ`
- `IsCharacteristicFlow K μ₀ Z`: `Z` is the characteristic flow of the initial distribution `μ₀`,
  and the first moment stays bounded on bounded time intervals
- `IsVlasovSolution K μ`: `μ_t` is carried by its own characteristics
- `IsWeakVlasovSolution K μ`: the weak form with test functions

## Main results
- `IsCharacteristicFlow.isTame`: the flow is continuous and grows at most linearly
- `IsVlasovSolution.isWeakVlasovSolution`
- `IsCharacteristicFlow.reverse`, `IsVlasovSolution.reverse`: invariance under
  `(x, v, t) → (x, -v, -t)`; the Vlasov equation has no arrow of time

## Not covered
- Singular forces, in particular the Coulomb and Newton potentials without a cut-off, which are the
  physical case of plasmas and galaxies. Here `K` is Lipschitz continuous.
- The Vlasov–Poisson and Vlasov–Maxwell equations.
- Collisions, and the time scale of collisions on which the mean-field description fails.
- Landau damping and the long-time behaviour.
- Uniqueness among all weak solutions; solutions here are those carried by their characteristics.

## References
- R. L. Dobrushin, *Vlasov equations*, Funct. Anal. Appl. **13** (1979) 115
- W. Braun, K. Hepp, *The Vlasov dynamics and its fluctuations in the 1/N limit of interacting
  classical particles*, Commun. Math. Phys. **56** (1977) 101
- F. Golse, *On the dynamics of large particle systems in the mean field limit*, arXiv:1301.5494
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology NNReal ENNReal

namespace PhysicsMath.StatisticalMechanics.MeanField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The **mean force** per mass `(K * ρ)(x) = ∫ K(x - y) dμ(y, w)` of the distribution `μ`. -/
noncomputable def meanForce (K : E → E) (μ : Measure (E × E)) (x : E) : E :=
  ∫ z, K (x - z.1) ∂μ

/-- The vector field `(v, (K * ρ)(x))` of the characteristics. -/
noncomputable def vlasovField (K : E → E) (μ : Measure (E × E)) (z : E × E) : E × E :=
  (z.2, meanForce K μ z.1)

/-- `Z` is the **characteristic flow** of the initial distribution `μ₀`: every point of phase space
moves in the mean force of the distribution `(Z_t)_* μ₀`, which the flow itself carries. -/
structure IsCharacteristicFlow (K : E → E) (μ₀ : Measure (E × E))
    (Z : ℝ → E × E → E × E) : Prop where
  /-- At time `0` a point is where it starts. -/
  initial : ∀ z, Z 0 z = z
  measurable : ∀ t, Measurable (Z t)
  /-- The first moment is finite, uniformly on bounded time intervals. -/
  moment : ∀ T, ∃ C, ∀ t, |t| ≤ T →
    Integrable (fun z => ‖Z t z‖) μ₀ ∧ ∫ z, ‖Z t z‖ ∂μ₀ ≤ C
  /-- The characteristic equations `x' = v`, `v' = (K * ρ_t)(x)`. -/
  hasDerivAt : ∀ z t, HasDerivAt (fun s => Z s z) (vlasovField K (μ₀.map (Z t)) (Z t z)) t

/-- A **solution of the Vlasov equation**: the distribution is carried by its own characteristic
flow. -/
def IsVlasovSolution (K : E → E) (μ : ℝ → Measure (E × E)) : Prop :=
  ∃ Z, IsCharacteristicFlow K (μ 0) Z ∧ ∀ t, μ t = (μ 0).map (Z t)

/-- The **weak form of the Vlasov equation**:
`d/dt ∫ φ dμ_t = ∫ (v · ∇_x φ + (K * ρ_t)(x) · ∇_v φ) dμ_t` for every test function `φ`. -/
def IsWeakVlasovSolution (K : E → E) (μ : ℝ → Measure (E × E)) : Prop :=
  ∀ φ : E × E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ t,
    HasDerivAt (fun s => ∫ z, φ z ∂μ s) (∫ z, fderiv ℝ φ z (vlasovField K (μ t) z) ∂μ t) t

/-- The reversal of the velocity, `(x, v) → (x, -v)`. -/
def reverseVelocity (z : E × E) : E × E := (z.1, -z.2)

omit [NormedSpace ℝ E] [MeasurableSpace E] in
@[simp]
theorem reverseVelocity_reverseVelocity (z : E × E) :
    reverseVelocity (reverseVelocity z) = z := by
  simp [reverseVelocity]

omit [NormedSpace ℝ E] [MeasurableSpace E] in
@[simp]
theorem norm_reverseVelocity (z : E × E) : ‖reverseVelocity z‖ = ‖z‖ := by
  simp [reverseVelocity, Prod.norm_def]

omit [MeasurableSpace E] [NormedSpace ℝ E] in
theorem lipschitzWith_reverseVelocity : LipschitzWith 1 (reverseVelocity : E × E → E × E) :=
  LipschitzWith.of_dist_le_mul fun a b => by
    simp [reverseVelocity, Prod.dist_eq]

omit [NormedSpace ℝ E] [MeasurableSpace E] in
/-- A Lipschitz force grows at most linearly. -/
theorem norm_force_le {K : E → E} {L : ℝ≥0} (hK : LipschitzWith L K) (y : E) :
    ‖K y‖ ≤ ‖K 0‖ + L * ‖y‖ := by
  have h := hK.norm_sub_le y 0
  rw [sub_zero] at h
  linarith [norm_le_norm_add_norm_sub' (K y) (K 0)]

variable [BorelSpace E] [SecondCountableTopology E]

omit [NormedSpace ℝ E] in
theorem measurable_reverseVelocity : Measurable (reverseVelocity : E × E → E × E) :=
  lipschitzWith_reverseVelocity.continuous.measurable

omit [NormedSpace ℝ E] in
theorem map_reverseVelocity_map (μ : Measure (E × E)) :
    (μ.map reverseVelocity).map reverseVelocity = μ := by
  rw [Measure.map_map measurable_reverseVelocity measurable_reverseVelocity]
  have : (reverseVelocity ∘ reverseVelocity : E × E → E × E) = id :=
    funext reverseVelocity_reverseVelocity
  rw [this, Measure.map_id]

section Force

variable {K : E → E} {L : ℝ≥0} {α : Type*} [MeasurableSpace α] {ρ : Measure α}

omit [NormedSpace ℝ E] in
theorem integrable_force [IsFiniteMeasure ρ] (hK : LipschitzWith L K) {Y : α → E}
    (hY : Measurable Y) (hYi : Integrable (fun a => ‖Y a‖) ρ) (x : E) :
    Integrable (fun a => K (x - Y a)) ρ := by
  refine Integrable.mono' (g := fun a => ‖K 0‖ + L * (‖x‖ + ‖Y a‖))
    ((integrable_const _).add (((integrable_const _).add hYi).const_mul _))
    (hK.continuous.measurable.comp (measurable_const.sub hY)).aestronglyMeasurable
    (ae_of_all _ fun a => ?_)
  exact (norm_force_le hK _).trans (by gcongr; exact norm_sub_le _ _)

theorem meanForce_map (hK : Continuous K) {Y : α → E × E} (hY : Measurable Y) (x : E) :
    meanForce K (ρ.map Y) x = ∫ a, K (x - (Y a).1) ∂ρ := by
  rw [meanForce, integral_map hY.aemeasurable]
  exact (hK.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable

/-- The mean force is as Lipschitz as the force between two particles. -/
theorem lipschitzWith_meanForce (hK : LipschitzWith L K) (μ : Measure (E × E))
    [IsProbabilityMeasure μ] (hμ : Integrable (fun z => ‖z.1‖) μ) :
    LipschitzWith L (meanForce K μ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, meanForce, meanForce,
    ← integral_sub (integrable_force hK measurable_fst hμ x)
      (integrable_force hK measurable_fst hμ y)]
  refine (norm_integral_le_of_norm_le_const (C := L * ‖x - y‖) (ae_of_all _ fun z => ?_)).trans
    (by simp)
  refine (hK.norm_sub_le _ _).trans_eq ?_
  rw [sub_sub_sub_cancel_right]

end Force

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Grönwall's bound for a curve with a derivative of at most linear growth, in both directions of
time. -/
theorem norm_le_gronwallBound_abs {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : ℝ → F} {a b T : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t, |t| ≤ T → ‖f' t‖ ≤ a * ‖f t‖ + b) {t : ℝ} (ht : |t| ≤ T) :
    ‖f t‖ ≤ gronwallBound ‖f 0‖ a b |t| := by
  have key : ∀ g g' : ℝ → F, (∀ t, HasDerivAt g (g' t) t) →
      (∀ t, |t| ≤ T → ‖g' t‖ ≤ a * ‖g t‖ + b) → ∀ t, 0 ≤ t → t ≤ T →
      ‖g t‖ ≤ gronwallBound ‖g 0‖ a b t := by
    intro g g' hg hgb t ht0 htT
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := g) (f' := g') (δ := ‖g 0‖)
      (K := a) (ε := b) (a := 0) (b := T)
      (continuous_iff_continuousAt.2 fun t => (hg t).continuousAt).continuousOn
      (fun x _ => (hg x).hasDerivWithinAt) le_rfl
      (fun x hx => hgb x (by rw [abs_of_nonneg hx.1]; exact hx.2.le)) t ⟨ht0, htT⟩
    rwa [sub_zero] at h
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    exact key f f' hf hb t h0 ht
  · rw [abs_of_nonpos h0] at ht ⊢
    have h := key (fun s => f (-s)) (fun s => -f' (-s))
      (fun s => by
        have := (hf (-s)).scomp s (hasDerivAt_neg s)
        rwa [neg_one_smul] at this)
      (fun s hs => by
        rw [norm_neg]
        exact hb (-s) (by rwa [abs_neg])) (-t) (neg_nonneg.2 h0) ht
    simpa using h

namespace IsCharacteristicFlow

variable {K : E → E} {L : ℝ≥0} {μ₀ : Measure (E × E)} {Z : ℝ → E × E → E × E}

omit [BorelSpace E] [SecondCountableTopology E] in
theorem integrable_norm (h : IsCharacteristicFlow K μ₀ Z) (t : ℝ) :
    Integrable (fun z => ‖Z t z‖) μ₀ := by
  obtain ⟨C, hC⟩ := h.moment |t|
  exact (hC t le_rfl).1

omit [BorelSpace E] [SecondCountableTopology E] in
/-- The initial distribution has a finite first moment. -/
theorem integrable_norm_initial (h : IsCharacteristicFlow K μ₀ Z) :
    Integrable (fun z => ‖z‖) μ₀ := by
  simpa only [h.initial] using h.integrable_norm 0

omit [SecondCountableTopology E] in
theorem integrable_norm_fst (h : IsCharacteristicFlow K μ₀ Z) (t : ℝ) :
    Integrable (fun z => ‖(Z t z).1‖) μ₀ :=
  (h.integrable_norm t).mono' (h.measurable t).fst.norm.aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [norm_norm]
      exact norm_fst_le _)

/-- The vector field along the flow. -/
theorem vlasovField_map (h : IsCharacteristicFlow K μ₀ Z) (hK : Continuous K) (t : ℝ)
    (y : E × E) : vlasovField K (μ₀.map (Z t)) y = (y.2, ∫ w, K (y.1 - (Z t w).1) ∂μ₀) := by
  rw [vlasovField, meanForce_map hK (h.measurable t)]

theorem lipschitzWith_vlasovField [IsProbabilityMeasure μ₀] (h : IsCharacteristicFlow K μ₀ Z)
    (hK : LipschitzWith L K) (t : ℝ) :
    LipschitzWith (max 1 L) (vlasovField K (μ₀.map (Z t))) := by
  have : IsProbabilityMeasure (μ₀.map (Z t)) :=
    ⟨by rw [Measure.map_apply (h.measurable t) MeasurableSet.univ]; simp⟩
  have hi : Integrable (fun z => ‖z.1‖) (μ₀.map (Z t)) :=
    (integrable_map_measure measurable_fst.norm.aestronglyMeasurable
      (h.measurable t).aemeasurable).2 (h.integrable_norm_fst t)
  exact LipschitzWith.prod_snd.prodMk
    ((lipschitzWith_meanForce hK _ hi).comp LipschitzWith.prod_fst) |>.weaken (by simp)

/-- **The flow grows at most linearly**, uniformly on bounded time intervals, and is continuous in
time and initial point. -/
theorem isTame [IsProbabilityMeasure μ₀] (h : IsCharacteristicFlow K μ₀ Z)
    (hK : LipschitzWith L K) : IsTame Z := by
  have hgrow : ∀ T, ∃ C, 0 ≤ C ∧ ∀ t, |t| ≤ T → ∀ z, ‖Z t z‖ ≤ C * (1 + ‖z‖) := by
    intro T
    obtain ⟨M, hM⟩ := h.moment T
    set a : ℝ := max 1 L with ha
    set b : ℝ := ‖K 0‖ + L * max M 0 with hb
    have ha0 : 0 < a := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hb0 : 0 ≤ b := by positivity
    have hbound : ∀ t, |t| ≤ T → ∀ y : E × E,
        ‖vlasovField K (μ₀.map (Z t)) y‖ ≤ a * ‖y‖ + b := by
      intro t ht y
      rw [h.vlasovField_map hK.continuous, Prod.norm_def]
      refine max_le ?_ ?_
      · have h1 : ‖y.2‖ ≤ a * ‖y‖ := (norm_snd_le y).trans
          (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
        linarith
      · have h1 : ‖∫ w, K (y.1 - (Z t w).1) ∂μ₀‖
            ≤ ∫ w, (‖K 0‖ + L * ‖y‖ + L * ‖Z t w‖) ∂μ₀ := by
          refine norm_integral_le_of_norm_le
            ((integrable_const _).add ((hM t ht).1.const_mul _)) (ae_of_all _ fun w => ?_)
          refine (norm_force_le hK _).trans ?_
          rw [add_assoc, ← mul_add]
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add (norm_fst_le _) (norm_fst_le _))
        rw [integral_add (integrable_const _) ((hM t ht).1.const_mul _), integral_const_mul,
          integral_const, probReal_univ, one_smul] at h1
        have h2 : (L : ℝ) * ‖y‖ ≤ a * ‖y‖ := by
          gcongr
          exact le_max_right _ _
        have h3 : (L : ℝ) * ∫ w, ‖Z t w‖ ∂μ₀ ≤ L * max M 0 := by
          gcongr
          exact (hM t ht).2.trans (le_max_left _ _)
        linarith
    set G := gronwallBound 1 a b |T| with hG
    refine ⟨max G 0, le_max_right _ _, fun t ht z => ?_⟩
    have h1 := norm_le_gronwallBound_abs (h.hasDerivAt z) (fun s hs => hbound s hs _) ht
    rw [h.initial] at h1
    -- the bound is affine in the initial value
    have h2 : gronwallBound ‖z‖ a b |t| ≤ gronwallBound 1 a b |t| * (1 + ‖z‖) := by
      rw [gronwallBound_of_K_ne_0 ha0.ne', gronwallBound_of_K_ne_0 ha0.ne']
      simp only [one_mul]
      have he : 1 ≤ Real.exp (a * |t|) := Real.one_le_exp (by positivity)
      have hd : 0 ≤ b / a * (Real.exp (a * |t|) - 1) :=
        mul_nonneg (div_nonneg hb0 ha0.le) (sub_nonneg.2 he)
      nlinarith [mul_nonneg hd (norm_nonneg z), Real.exp_pos (a * |t|)]
    refine h1.trans (h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    exact (gronwallBound_mono zero_le_one hb0 ha0.le
      (ht.trans (le_abs_self T))).trans (le_max_left _ _)
  refine ⟨?_, hgrow⟩
  -- Lipschitz dependence on the initial point, uniformly on bounded time intervals
  have hdep : ∀ t z z', dist (Z t z) (Z t z') ≤ dist z z' * Real.exp ((max 1 L : ℝ≥0) * |t|) := by
    intro t z z'
    have key : ∀ s, HasDerivAt (fun s => Z s z - Z s z')
        (vlasovField K (μ₀.map (Z s)) (Z s z) - vlasovField K (μ₀.map (Z s)) (Z s z')) s :=
      fun s => (h.hasDerivAt z s).sub (h.hasDerivAt z' s)
    have h1 := norm_le_gronwallBound_abs (T := |t|) (a := (max 1 L : ℝ≥0)) (b := 0) key
      (fun s _ => by
        rw [add_zero]
        exact (h.lipschitzWith_vlasovField hK s).norm_sub_le _ _) le_rfl
    rw [gronwallBound_ε0, h.initial, h.initial] at h1
    rwa [dist_eq_norm, dist_eq_norm]
  rw [continuous_iff_continuousAt]
  rintro ⟨t, z⟩
  have hc : ∀ z, Continuous fun s => Z s z := fun z =>
    continuous_iff_continuousAt.2 fun s => (h.hasDerivAt z s).continuousAt
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun p : ℝ × E × E =>
      dist p.2 z * Real.exp ((max 1 L : ℝ≥0) * |p.1|) + dist (Z p.1 z) (Z t z))
      (𝓝 (t, z)) (𝓝 0) := by
    have h1 : Continuous fun p : ℝ × E × E =>
        dist p.2 z * Real.exp ((max 1 L : ℝ≥0) * |p.1|) + dist (Z p.1 z) (Z t z) := by
      have := (hc z).comp (continuous_fst : Continuous fun p : ℝ × E × E => p.1)
      exact ((continuous_snd.dist continuous_const).mul (by fun_prop)).add
        (this.dist continuous_const)
    simpa using h1.tendsto (t, z)
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hlim
  exact (dist_triangle _ (Z p.1 z) _).trans (add_le_add (hdep _ _ _) le_rfl)

/-- The force along the flow is continuous in time and place. -/
theorem continuous_force [IsProbabilityMeasure μ₀] (h : IsCharacteristicFlow K μ₀ Z)
    (hK : LipschitzWith L K) :
    Continuous fun p : ℝ × E => ∫ w, K (p.2 - (Z p.1 w).1) ∂μ₀ := by
  have hZ := h.isTame hK
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨C, hC, hb⟩ := hZ.growth (|p.1| + 1)
  have hn : Ioo (-(|p.1| + 1)) (|p.1| + 1) ×ˢ Metric.ball p.2 1 ∈ 𝓝 p :=
    prod_mem_nhds (Ioo_mem_nhds (abs_lt.1 (lt_add_one _)).1 (abs_lt.1 (lt_add_one _)).2)
      (Metric.ball_mem_nhds _ one_pos)
  refine continuousAt_of_dominated
    (bound := fun w => ‖K 0‖ + L * ((‖p.2‖ + 1) + C * (1 + ‖w‖))) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun q => ?_
    exact (hK.continuous.measurable.comp
      (measurable_const.sub (h.measurable q.1).fst)).aestronglyMeasurable
  · filter_upwards [hn] with q hq
    refine ae_of_all _ fun w => (norm_force_le hK _).trans ?_
    gcongr
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · have := mem_ball_iff_norm.1 hq.2
      linarith [norm_le_norm_add_norm_sub' q.2 p.2]
    · exact (norm_fst_le _).trans (hb _ (abs_lt.2 hq.1).le w)
  · exact (integrable_const _).add (((integrable_const _).add
      (((integrable_const _).add h.integrable_norm_initial).const_mul _)).const_mul _)
  · refine ae_of_all _ fun w => (hK.continuous.comp (continuous_snd.sub ?_)).continuousAt
    exact continuous_fst.comp ((hZ.continuous_time w).comp continuous_fst)

/-- The right-hand side of the characteristic equations is continuous along a trajectory. -/
theorem continuous_field [IsProbabilityMeasure μ₀] (h : IsCharacteristicFlow K μ₀ Z)
    (hK : LipschitzWith L K) (z : E × E) :
    Continuous fun t => vlasovField K (μ₀.map (Z t)) (Z t z) := by
  simp only [h.vlasovField_map hK.continuous]
  have hc := (h.isTame hK).continuous_time z
  exact hc.snd.prodMk ((h.continuous_force hK).comp (continuous_id.prodMk hc.fst))

/-- **Time reversal**: the reversed flow is the characteristic flow of the distribution with the
velocities reversed. -/
theorem reverse (h : IsCharacteristicFlow K μ₀ Z) (hK : Continuous K) :
    IsCharacteristicFlow K (μ₀.map reverseVelocity)
      (fun t z => reverseVelocity (Z (-t) (reverseVelocity z))) := by
  have hR : Measurable (reverseVelocity : E × E → E × E) := measurable_reverseVelocity
  have hm : ∀ t, Measurable fun z => reverseVelocity (Z (-t) (reverseVelocity z)) := fun t =>
    hR.comp ((h.measurable (-t)).comp hR)
  have hmap : ∀ t, (μ₀.map reverseVelocity).map
      (fun z => reverseVelocity (Z (-t) (reverseVelocity z)))
        = (μ₀.map (Z (-t))).map reverseVelocity := by
    intro t
    rw [Measure.map_map (hm t) hR, Measure.map_map hR (h.measurable _)]
    refine congrArg (fun f => μ₀.map f) (funext fun z => ?_)
    simp
  refine ⟨fun z => by simp [h.initial], hm, fun T => ?_, fun z t => ?_⟩
  · obtain ⟨C, hC⟩ := h.moment T
    refine ⟨C, fun t ht => ?_⟩
    have hint : ∀ f : E × E → ℝ, Measurable f →
        (Integrable f (μ₀.map reverseVelocity) ↔ Integrable (f ∘ reverseVelocity) μ₀) :=
      fun f hf => integrable_map_measure hf.aestronglyMeasurable hR.aemeasurable
    have hfun : (fun z => ‖reverseVelocity (Z (-t) (reverseVelocity (reverseVelocity z)))‖)
        = fun z => ‖Z (-t) z‖ := by
      funext z
      simp
    have h1 := hC (-t) (by rwa [abs_neg])
    refine ⟨(hint _ (hm t).norm).2 ?_, ?_⟩
    · unfold Function.comp
      rw [hfun]
      exact h1.1
    · rw [integral_map hR.aemeasurable (hm t).norm.aestronglyMeasurable, hfun]
      exact h1.2
  · rw [hmap]
    have hd := (h.hasDerivAt (reverseVelocity z) (-t)).scomp t (hasDerivAt_neg t)
    rw [neg_one_smul] at hd
    have hforce : ∀ x, meanForce K ((μ₀.map (Z (-t))).map reverseVelocity) x
        = meanForce K (μ₀.map (Z (-t))) x := by
      intro x
      rw [meanForce_map hK hR]
      rfl
    have h1 := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hd
    have h2 := ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hd).neg
    refine (h1.prodMk h2).congr_deriv ?_
    simp only [vlasovField, hforce, reverseVelocity, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Prod.fst_neg, Prod.snd_neg, neg_neg]

end IsCharacteristicFlow

/-- **The Vlasov equation is reversible**: with `μ_t` also the distribution at the time `-t` with
the velocities reversed is a solution. -/
theorem IsVlasovSolution.reverse {K : E → E} {μ : ℝ → Measure (E × E)} (h : IsVlasovSolution K μ)
    (hK : Continuous K) : IsVlasovSolution K fun t => (μ (-t)).map reverseVelocity := by
  obtain ⟨Z, hZ, hμ⟩ := h
  refine ⟨fun t z => reverseVelocity (Z (-t) (reverseVelocity z)), ?_, fun t => ?_⟩
  · simpa only [neg_zero] using hZ.reverse hK
  · simp only [neg_zero]
    have hR : Measurable (reverseVelocity : E × E → E × E) := measurable_reverseVelocity
    have hm : Measurable fun z => reverseVelocity (Z (-t) (reverseVelocity z)) :=
      hR.comp ((hZ.measurable _).comp hR)
    rw [hμ (-t), Measure.map_map hR (hZ.measurable _), Measure.map_map hm hR]
    refine congrArg (fun f => (μ 0).map f) (funext fun z => ?_)
    simp

/-- A solution carried by its characteristics satisfies **the Vlasov equation in the weak
sense**. -/
theorem IsVlasovSolution.isWeakVlasovSolution [ProperSpace E] {K : E → E} {L : ℝ≥0}
    (hK : LipschitzWith L K) {μ : ℝ → Measure (E × E)} [IsProbabilityMeasure (μ 0)]
    (h : IsVlasovSolution K μ) : IsWeakVlasovSolution K μ := by
  obtain ⟨Z, hZ, hμ⟩ := h
  intro φ hφ hsupp t
  have hDφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hint : ∀ s, ∫ z, φ z ∂μ s = ∫ z, φ (Z s z) ∂μ 0 := by
    intro s
    rw [hμ s, integral_map (hZ.measurable s).aemeasurable hφ.continuous.aestronglyMeasurable]
  have hfield : Continuous fun y => vlasovField K (μ t) y := by
    rw [hμ t]
    exact (hZ.lipschitzWith_vlasovField hK t).continuous
  have hrhs : ∫ z, fderiv ℝ φ z (vlasovField K (μ t) z) ∂μ t
      = ∫ z, fderiv ℝ φ (Z t z) (vlasovField K ((μ 0).map (Z t)) (Z t z)) ∂μ 0 := by
    have h1 : AEStronglyMeasurable (fun y => fderiv ℝ φ y (vlasovField K (μ t) y))
        ((μ 0).map (Z t)) := (hDφ.clm_apply hfield).aestronglyMeasurable
    conv_lhs => arg 1; rw [hμ t]
    rw [← hμ t] at h1 ⊢
    rw [hμ t] at h1 ⊢
    rw [integral_map (hZ.measurable t).aemeasurable h1]
  rw [hrhs, funext hint]
  -- the integrand of the derivative is bounded, since `φ` has compact support
  obtain ⟨M, hM⟩ := (hsupp.fderiv ℝ).exists_bound_of_continuous hDφ
  obtain ⟨R, hR⟩ := (hsupp.fderiv ℝ).isCompact.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := hZ.moment (|t| + 1)
  set B : ℝ := max M 0 * max (max R 0) (‖K 0‖ + L * (max R 0 + max N 0)) with hB
  have hbound : ∀ s, |s| ≤ |t| + 1 → ∀ y,
      ‖fderiv ℝ φ y (vlasovField K ((μ 0).map (Z s)) y)‖ ≤ B := by
    intro s hs y
    by_cases hy : y ∈ tsupport (fderiv ℝ φ)
    swap
    · rw [image_eq_zero_of_notMem_tsupport hy]
      simp only [zero_apply, norm_zero, hB]
      positivity
    have hyR : ‖y‖ ≤ max R 0 := (hR y hy).trans (le_max_left _ _)
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ((hM y).trans (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _))
    rw [hZ.vlasovField_map hK.continuous, Prod.norm_def]
    refine max_le_max ((norm_snd_le y).trans hyR) ?_
    have h1 : ‖∫ w, K (y.1 - (Z s w).1) ∂μ 0‖
        ≤ ∫ w, (‖K 0‖ + L * max R 0 + L * ‖Z s w‖) ∂μ 0 := by
      refine norm_integral_le_of_norm_le
        ((integrable_const _).add ((hN s hs).1.const_mul _)) (ae_of_all _ fun w => ?_)
      refine (norm_force_le hK _).trans ?_
      rw [add_assoc, ← mul_add]
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add ((norm_fst_le _).trans hyR) (norm_fst_le _))
    rw [integral_add (integrable_const _) ((hN s hs).1.const_mul _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at h1
    have h2 : (L : ℝ) * ∫ w, ‖Z s w‖ ∂μ 0 ≤ L * max N 0 := by
      gcongr
      exact (hN s hs).2.trans (le_max_left _ _)
    rw [mul_add, ← add_assoc]
    linarith
  have hm : ∀ s, AEStronglyMeasurable (fun z => φ (Z s z)) (μ 0) := fun s =>
    (hφ.continuous.measurable.comp (hZ.measurable s)).aestronglyMeasurable
  have hF' : AEStronglyMeasurable
      (fun z => fderiv ℝ φ (Z t z) (vlasovField K ((μ 0).map (Z t)) (Z t z))) (μ 0) := by
    have h1 : Continuous fun y => fderiv ℝ φ y (vlasovField K ((μ 0).map (Z t)) y) :=
      hDφ.clm_apply (hZ.lipschitzWith_vlasovField hK t).continuous
    exact (h1.measurable.comp (hZ.measurable t)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s z => φ (Z s z))
    (F' := fun s z => fderiv ℝ φ (Z s z) (vlasovField K ((μ 0).map (Z s)) (Z s z)))
    (bound := fun _ => B) (s := Metric.ball t 1) (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall hm) ?_ hF' (ae_of_all _ fun z s hs => ?_) (integrable_const _)
    (ae_of_all _ fun z s _ => ?_)).2
  · obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hφ.continuous
    exact Integrable.of_bound (hm t) C (ae_of_all _ fun z => hC _)
  · refine hbound s ?_ _
    rw [Metric.mem_ball, Real.dist_eq] at hs
    linarith [abs_sub_abs_le_abs_sub s t]
  · exact ((hφ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s (hZ.hasDerivAt z s)

end PhysicsMath.StatisticalMechanics.MeanField

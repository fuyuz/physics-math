module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhysicsMath.Mathematics.PoissonConfigurations
public import PhysicsMath.StatisticalMechanics.LorentzGas.CollisionParameters
public import PhysicsMath.StatisticalMechanics.LorentzGas.Genericity
public import PhysicsMath.StatisticalMechanics.LorentzGas.LowerBound

/-!
# Gallavotti's theorem: from Newton's equations to the random flight

A point particle starts at `y` with the velocity `w ≠ 0` and moves among hard spheres of radius
`ε` whose centres are a Poisson process of intensity `λ ε⁻²` (`obstacleLaw`). In the
Boltzmann–Grad limit `ε → 0`, with the mean free path `1/(λπ)` fixed, the position and velocity at
the time `t` converge in law to those of the random flight (`flightLaw`).

The motion for given spheres is deterministic and reversible. The only randomness is in the
positions of the spheres, and no statistical independence of the particle from the spheres that it
is going to meet (molecular chaos) is assumed: it comes out of the limit.

The proof is Gallavotti's. The configurations in which the particle hits `n` spheres once each
and nothing else interferes have, in the limit, at least the probability of `n` collisions of the
random flight; these probabilities add up to one; so nothing else matters. No separate estimate of
recollisions is needed.

## Physical assumptions
Those of `Postulates.lean`: a particle among fixed hard spheres (`IsBilliardMotion`). The system
is described by the Poisson distribution of the centres, which is an input.

## Main definitions
- `regularState`: the state in a configuration with one collision per sphere, as a measurable
  function
- the law `obstacleLaw` of the centres, the predicates `AgreesWithNewton` and `IsRegular` are in
  `CollisionParameters.lean`

## Main results
- `tendsto_lintegral_of_agreesWithNewton`, `tendsto_integral_of_agreesWithNewton`:
  **convergence to the random flight**, for every bounded measurable observable
- `IsRegular.exists_unique_motion` (`CollisionParameters.lean`), `tendsto_obstacleLaw_isRegular`:
  with probability tending to one the motion exists and is unique
- `tendsto_integral_regularState`: the same for a measurable state

## Not covered
See `Postulates.lean`. No rate of convergence is given.

## References
- G. Gallavotti, *Divergences and the approach to equilibrium in the Lorentz and the wind-tree
  models*, Phys. Rev. **185** (1969) 308
- H. Spohn, *The Lorentz process converges to a random flight process*, Commun. Math. Phys. **60**
  (1978) 277
-/

@[expose] public section

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
open scoped ENNReal Topology

namespace PhysicsMath.StatisticalMechanics.LorentzGas

variable {lam ε t R : ℝ} {y w : Space3} {n N : ℕ}
variable {c : Configuration Space3} {p : Collisions n} {e : Fin n ↪ Fin c.1}

/-! ## The convergence -/

theorem lintegral_flightLaw_le (hlam : 0 ≤ lam) (ht : 0 ≤ t) (y w : Space3)
    {f : Space3 × Space3 → ℝ≥0∞} {M : ℝ≥0∞} (hfM : ∀ z, f z ≤ M) :
    ∫⁻ z, f z ∂flightLaw lam t y w ≤ M := by
  have := isProbabilityMeasure_flightLaw hlam ht y w
  exact (lintegral_mono hfM).trans_eq (by simp)

/-- The limit of the lower bounds is the expectation in the random flight. -/
theorem eventually_lt_of_lt_flight (hlam : 0 ≤ lam) (hw : w ≠ 0) (ht : 0 ≤ t)
    {f : Space3 × Space3 → ℝ≥0∞} (hf : Measurable f) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hfM : ∀ z, f z ≤ M) {b : ℝ≥0∞} (hb : b < ∫⁻ z, f z ∂flightLaw lam t y w) :
    ∃ K, ∀ᶠ ε in 𝓝[>] 0, b < ∑ n ∈ Finset.range K, goodContribution lam ε y w t n f := by
  have hfin : ∀ n, flightIntegral lam n f t y w ≠ ∞ := by
    intro n
    refine ne_top_of_le_ne_top hM (le_trans ?_ (lintegral_flightLaw_le hlam ht y w hfM))
    rw [lintegral_flightLaw lam t y w hf]
    exact le_tsum (fun n => flightIntegral lam n f t y w) n
  rw [lintegral_flightLaw lam t y w hf, ENNReal.tsum_eq_iSup_nat, lt_iSup_iff] at hb
  obtain ⟨K, hK⟩ := hb
  exact ⟨K, (tendsto_finsetSum _ fun n _ =>
    tendsto_goodContribution hlam hw n hf (hfin n)).eventually (lt_mem_nhds hK)⟩

/-- Convergence for functions of the configuration that are given by the path in every good
collision sequence. No measurability is needed: `∫⁻` is the lower integral. -/
theorem tendsto_lintegral_of_eq_pathState (hlam : 0 ≤ lam) (hw : w ≠ 0) (ht : 0 ≤ t)
    {R : ℝ → ℝ} (hR : ∀ ε, 0 < ε → radius w * t + ε ≤ R ε)
    {F : ℝ → Configuration Space3 → Space3 × Space3}
    (hF : ∀ ε, 0 < ε → ∀ c n p e, IsCollisionSequence ε y w t c n p e →
      F ε c = pathState n p y w t)
    {f : Space3 × Space3 → ℝ≥0∞} (hf : Measurable f) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hfM : ∀ z, f z ≤ M) :
    Tendsto (fun ε => ∫⁻ c, f (F ε c) ∂obstacleLaw lam ε y (R ε)) (𝓝[>] 0)
      (𝓝 (∫⁻ z, f z ∂flightLaw lam t y w)) := by
  have hlower : ∀ g : Space3 × Space3 → ℝ≥0∞, Measurable g → (∀ z, g z ≤ M) →
      ∀ b < ∫⁻ z, g z ∂flightLaw lam t y w,
        ∀ᶠ ε in 𝓝[>] 0, b < ∫⁻ c, g (F ε c) ∂obstacleLaw lam ε y (R ε) := by
    intro g hg hgM b hb
    obtain ⟨K, hK⟩ := eventually_lt_of_lt_flight hlam hw ht hg hM hgM hb
    filter_upwards [hK, self_mem_nhdsWithin] with ε h1 (hε : 0 < ε)
    refine h1.trans_le (sum_goodContribution_le hlam hε hw ht (hR ε hε) hg
      (fun c n p e h => ?_) K)
    rw [hF ε hε c n p e h]
  have := isProbabilityMeasure_flightLaw hlam ht y w
  have hsum : ∫⁻ z, f z ∂flightLaw lam t y w + ∫⁻ z, M - f z ∂flightLaw lam t y w = M := by
    rw [← lintegral_add_left hf, lintegral_congr fun z => add_tsub_cancel_of_le (hfM z)]
    simp
  have hsumF : ∀ ε, ∫⁻ c, f (F ε c) ∂obstacleLaw lam ε y (R ε)
      + ∫⁻ c, M - f (F ε c) ∂obstacleLaw lam ε y (R ε) ≤ M := by
    intro ε
    refine (le_lintegral_add _ _).trans_eq ?_
    rw [lintegral_congr fun c => add_tsub_cancel_of_le (hfM (F ε c))]
    simp
  have hLM : ∫⁻ z, f z ∂flightLaw lam t y w ≤ M := lintegral_flightLaw_le hlam ht y w hfM
  refine tendsto_order.2 ⟨hlower f hf hfM, fun b hb => ?_⟩
  rcases lt_or_ge M b with hMb | hbM
  · exact Eventually.of_forall fun ε => (le_self_add.trans (hsumF ε)).trans_lt hMb
  have hL : ∫⁻ z, f z ∂flightLaw lam t y w ≠ ∞ := ne_top_of_le_ne_top hM hLM
  have h1 : M - b < ∫⁻ z, M - f z ∂flightLaw lam t y w := by
    rw [show ∫⁻ z, M - f z ∂flightLaw lam t y w = M - ∫⁻ z, f z ∂flightLaw lam t y w from
      ENNReal.eq_sub_of_add_eq hL (by rw [add_comm]; exact hsum)]
    refine lt_of_not_ge fun h => not_le.2 hb ?_
    exact (ENNReal.sub_le_sub_iff_left hbM hM).1 h
  filter_upwards [hlower (fun z => M - f z) (hf.const_sub M) (fun z => tsub_le_self) _ h1]
    with ε hε
  by_contra hcon
  rw [not_lt] at hcon
  have h2 := (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top hM hbM) hcon hε).trans_le
    (hsumF ε)
  rw [add_tsub_cancel_of_le hbM] at h2
  exact lt_irrefl _ h2

/-- **Gallavotti's theorem.** Let a particle start at `y` with the velocity `w ≠ 0` among hard
spheres of radius `ε` with random centres (Poisson, intensity `λ ε⁻²`), and let `F ε` give its
position and velocity at the time `t` according to **Newton's equations**. Then, as `ε → 0`, its
distribution converges to that of the **random flight**. -/
theorem tendsto_lintegral_of_agreesWithNewton (hlam : 0 ≤ lam) (hw : w ≠ 0) (ht : 0 ≤ t)
    {R : ℝ → ℝ} (hR : ∀ ε, 0 < ε → radius w * t + ε ≤ R ε)
    {F : ℝ → Configuration Space3 → Space3 × Space3}
    (hF : ∀ ε, 0 < ε → AgreesWithNewton ε y w t (F ε))
    {f : Space3 × Space3 → ℝ≥0∞} (hf : Measurable f) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hfM : ∀ z, f z ≤ M) :
    Tendsto (fun ε => ∫⁻ c, f (F ε c) ∂obstacleLaw lam ε y (R ε)) (𝓝[>] 0)
      (𝓝 (∫⁻ z, f z ∂flightLaw lam t y w)) :=
  tendsto_lintegral_of_eq_pathState hlam hw ht hR
    (fun ε hε _ _ _ _ h => (hF ε hε).eq_pathState hε ht h) hf hM hfM

/-- Convergence of expectations of bounded real functions. -/
theorem tendsto_integral_of_eq_pathState (hlam : 0 ≤ lam) (hw : w ≠ 0) (ht : 0 ≤ t)
    {R : ℝ → ℝ} (hR : ∀ ε, 0 < ε → radius w * t + ε ≤ R ε)
    {F : ℝ → Configuration Space3 → Space3 × Space3}
    (hF : ∀ ε, 0 < ε → ∀ c n p e, IsCollisionSequence ε y w t c n p e →
      F ε c = pathState n p y w t)
    {φ : Space3 × Space3 → ℝ} (hφ : Measurable φ) {M : ℝ} (hφM : ∀ z, |φ z| ≤ M)
    (hm : ∀ ε, 0 < ε → AEMeasurable (fun c => φ (F ε c)) (obstacleLaw lam ε y (R ε))) :
    Tendsto (fun ε => ∫ c, φ (F ε c) ∂obstacleLaw lam ε y (R ε)) (𝓝[>] 0)
      (𝓝 (∫ z, φ z ∂flightLaw lam t y w)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hφM 0)
  have hpos : ∀ z, 0 ≤ φ z + M := fun z => by
    have := (abs_le.1 (hφM z)).1
    linarith
  have hle : ∀ z, φ z + M ≤ 2 * M := fun z => by
    have := (abs_le.1 (hφM z)).2
    linarith
  have htend := tendsto_lintegral_of_eq_pathState hlam hw ht hR hF
    (f := fun z => ENNReal.ofReal (φ z + M)) (hφ.add_const M).ennreal_ofReal
    (M := ENNReal.ofReal (2 * M)) ENNReal.ofReal_ne_top
    fun z => ENNReal.ofReal_le_ofReal (hle z)
  have hshift : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (g : α → ℝ), AEMeasurable g μ → (∀ a, |g a| ≤ M) →
      ∫ a, g a ∂μ = (∫⁻ a, ENNReal.ofReal (g a + M) ∂μ).toReal - M := by
    intro α _ μ _ g hg hgM
    have hint : Integrable g μ :=
      Integrable.of_bound hg.aestronglyMeasurable M (Eventually.of_forall hgM)
    have h0 : ∀ a, 0 ≤ g a + M := fun a => by
      have := (abs_le.1 (hgM a)).1
      linarith
    rw [← integral_eq_lintegral_of_nonneg_ae (f := fun a => g a + M) (Eventually.of_forall h0)
      (hg.add_const M).aestronglyMeasurable, integral_add hint (integrable_const M),
      integral_const, probReal_univ, one_smul, add_sub_cancel_right]
  have := isProbabilityMeasure_flightLaw hlam ht y w
  have hfin : ∫⁻ z, ENNReal.ofReal (φ z + M) ∂flightLaw lam t y w ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_flightLaw_le hlam ht y w
      fun z => ENNReal.ofReal_le_ofReal (hle z))
  rw [hshift _ φ hφ.aemeasurable hφM]
  refine (((ENNReal.tendsto_toReal hfin).comp htend).sub_const M).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (hshift _ _ (hm ε hε) fun c => hφM _).symm

/-- **Gallavotti's theorem** for expectations: `E_ε[φ(x_ε(t), v_ε(t))] → E φ(X_t, V_t)` for every
bounded measurable `φ`. -/
theorem tendsto_integral_of_agreesWithNewton (hlam : 0 ≤ lam) (hw : w ≠ 0) (ht : 0 ≤ t)
    {R : ℝ → ℝ} (hR : ∀ ε, 0 < ε → radius w * t + ε ≤ R ε)
    {F : ℝ → Configuration Space3 → Space3 × Space3}
    (hF : ∀ ε, 0 < ε → AgreesWithNewton ε y w t (F ε))
    {φ : Space3 × Space3 → ℝ} (hφ : Measurable φ) {M : ℝ} (hφM : ∀ z, |φ z| ≤ M)
    (hm : ∀ ε, 0 < ε → AEMeasurable (fun c => φ (F ε c)) (obstacleLaw lam ε y (R ε))) :
    Tendsto (fun ε => ∫ c, φ (F ε c) ∂obstacleLaw lam ε y (R ε)) (𝓝[>] 0)
      (𝓝 (∫ z, φ z ∂flightLaw lam t y w)) :=
  tendsto_integral_of_eq_pathState hlam hw ht hR
    (fun ε hε _ _ _ _ h => (hF ε hε).eq_pathState hε ht h) hφ hφM hm

/-! ## A measurable state, and the probability of the regular configurations -/

open Classical in
/-- The position and velocity at the time `t` in a regular configuration, as a measurable function
of the configuration; zero for the others. -/
noncomputable def regularState (ε : ℝ) (y w : Space3) (t : ℝ) (c : Configuration Space3) :
    Space3 × Space3 :=
  ∑ n ∈ Finset.range (c.1 + 1), ∑ e : Fin n ↪ Fin c.1,
    if c.2 ∘ e ∈ goodCentres ε y w t n ∧
        ∀ i, i ∉ range e → c.2 i ∉ forbidden ε y w t n (c.2 ∘ e) then
      pathState n (collisionsOf ε y w t n (c.2 ∘ e)) y w t
    else 0

theorem regularState_eq (hε : 0 < ε) (h : IsCollisionSequence ε y w t c n p e) :
    regularState ε y w t c = pathState n p y w t := by
  classical
  have hn : n ∈ Finset.range (c.1 + 1) := by
    have := Fintype.card_le_of_embedding e
    simp only [Fintype.card_fin] at this
    exact Finset.mem_range.2 (Nat.lt_succ_of_le this)
  have hcond := (isCollisionSequence_iff hε).1 ⟨p, h⟩
  have hother : ∀ (m : ℕ) (e' : Fin m ↪ Fin c.1),
      (c.2 ∘ e' ∈ goodCentres ε y w t m ∧
        ∀ i, i ∉ range e' → c.2 i ∉ forbidden ε y w t m (c.2 ∘ e')) →
      (⟨n, e⟩ : Σ n, Fin n ↪ Fin c.1) = ⟨m, e'⟩ := by
    intro m e' h'
    obtain ⟨p', hp'⟩ := (isCollisionSequence_iff hε).2 h'
    obtain ⟨hm, h2⟩ := Sigma.mk.inj_iff.1 (h.unique hε hp')
    subst hm
    exact congrArg _ (Prod.ext_iff.1 (eq_of_heq h2)).2
  unfold regularState
  rw [Finset.sum_eq_single_of_mem n hn, Finset.sum_eq_single_of_mem e (Finset.mem_univ _),
    ite_eq_left hcond, h.centres_eq, collisionsOf_centres hε ⟨h.admissible, h.good⟩]
  · intro e' _ hne
    refine ite_eq_right fun h' => hne ?_
    have := hother n e' h'
    exact (eq_of_heq (Sigma.mk.inj_iff.1 this).2).symm
  · intro m _ hne
    refine Finset.sum_eq_zero fun e' _ => ite_eq_right fun h' => hne ?_
    exact (Sigma.mk.inj_iff.1 (hother m e' h')).1.symm

theorem measurable_regularState (hε : 0 < ε) (y w : Space3) (t : ℝ) :
    Measurable (regularState ε y w t) := by
  classical
  refine measurable_of_sigma fun N => ?_
  change Measurable fun d : Fin N → Space3 => ∑ n ∈ Finset.range (N + 1), ∑ e : Fin n ↪ Fin N,
    if d ∘ e ∈ goodCentres ε y w t n ∧
        ∀ i, i ∉ range e → d i ∉ forbidden ε y w t n (d ∘ e) then
      pathState n (collisionsOf ε y w t n (d ∘ e)) y w t
    else 0
  refine Finset.measurable_sum _ fun n _ => Finset.measurable_sum _ fun e _ => ?_
  have he : Measurable fun d : Fin N → Space3 => d ∘ e :=
    measurable_pi_iff.2 fun j => measurable_pi_apply (e j)
  refine Measurable.ite ?_ (measurable_pathState_comp n
    ((measurable_collisionsOf hε y w t n).comp he) measurable_const measurable_const
    measurable_const) measurable_const
  have h : {d : Fin N → Space3 | d ∘ e ∈ goodCentres ε y w t n ∧
        ∀ i, i ∉ range e → d i ∉ forbidden ε y w t n (d ∘ e)}
      = {d | d ∘ e ∈ goodCentres ε y w t n}
        ∩ ⋂ (i : Fin N) (_ : i ∉ range e), {d | d i ∈ forbidden ε y w t n (d ∘ e)}ᶜ := by
    ext d
    simp only [mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq]
  rw [h]
  exact ((measurableSet_goodCentres hε y w t n).preimage he).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      ((measurableSet_forbidden hε y w t n).preimage (he.prodMk (measurable_pi_apply i))).compl)

/-- The same convergence for the measurable state `regularState`, without hypotheses on it. -/
theorem tendsto_integral_regularState (hlam : 0 ≤ lam) (hw : w ≠ 0) (ht : 0 ≤ t)
    {R : ℝ → ℝ} (hR : ∀ ε, 0 < ε → radius w * t + ε ≤ R ε)
    {φ : Space3 × Space3 → ℝ} (hφ : Measurable φ) {M : ℝ} (hφM : ∀ z, |φ z| ≤ M) :
    Tendsto (fun ε => ∫ c, φ (regularState ε y w t c) ∂obstacleLaw lam ε y (R ε)) (𝓝[>] 0)
      (𝓝 (∫ z, φ z ∂flightLaw lam t y w)) :=
  tendsto_integral_of_eq_pathState hlam hw ht hR
    (fun _ hε _ _ _ _ h => regularState_eq hε h) hφ hφM
    fun _ hε => (hφ.comp (measurable_regularState hε y w t)).aemeasurable

/-- **The exceptional configurations are negligible**: the probability of the regular
configurations, in which the motion exists and is unique, tends to one. -/
theorem tendsto_obstacleLaw_isRegular (hlam : 0 ≤ lam) (hw : w ≠ 0) (ht : 0 ≤ t)
    {R : ℝ → ℝ} (hR : ∀ ε, 0 < ε → radius w * t + ε ≤ R ε) :
    Tendsto (fun ε => obstacleLaw lam ε y (R ε) {c | IsRegular ε y w t c}) (𝓝[>] 0) (𝓝 1) := by
  have := isProbabilityMeasure_flightLaw hlam ht y w
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb =>
    Eventually.of_forall fun ε => prob_le_one.trans_lt hb⟩
  have hb' : b < ∫⁻ z, (1 : Space3 × Space3 → ℝ≥0∞) z ∂flightLaw lam t y w := by
    simpa using hb
  obtain ⟨K, hK⟩ := eventually_lt_of_lt_flight hlam hw ht measurable_one ENNReal.one_ne_top
    (fun _ => le_rfl) hb'
  filter_upwards [hK, self_mem_nhdsWithin] with ε h1 (hε : 0 < ε)
  refine h1.trans_le ((sum_goodContribution_le hlam hε hw ht (hR ε hε) measurable_one
    (Φ := {c | IsRegular ε y w t c}.indicator 1) (fun c n p e h => ?_) K).trans_eq ?_)
  · rw [indicator_of_mem (show c ∈ {c | IsRegular ε y w t c} from ⟨n, p, e, h⟩)]
    rfl
  · exact lintegral_indicator_one (measurableSet_isRegular hε y w t)

end PhysicsMath.StatisticalMechanics.LorentzGas

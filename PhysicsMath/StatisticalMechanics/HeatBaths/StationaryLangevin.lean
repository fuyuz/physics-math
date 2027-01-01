module

public import PhysicsMath.StatisticalMechanics.HeatBaths.LangevinLimit

/-!
# The stationary solution of Langevin's equation, and large baths

The joint distributions of the velocity of Langevin's equation with `σ² = 2γT` and a Maxwell
distributed initial velocity: every linear combination `∑ i, l i v(τ i)` is Gaussian with the
variance `∑ i j, l i l j (T/M) e^{-γ|τ i - τ j|/M}`. It follows from the Markov property of the
Brownian motion. Together with `LangevinLimit.lean` this gives: **the joint distributions of the
velocity of a particle in a large bath tend to those of the stationary solution of Langevin's
equation.**

## Physical assumptions
Langevin's equation (`BrownianMotion/Postulates.lean`) without external force on one side, and the
equations of a particle in a bath (`Basic.lean`) with the canonical distribution at time `0` on
the other.

## Main results
- `hasLaw_sum_velocity_langevin`: the joint distributions of the stationary velocity
- `tendsto_charFun_velocity_langevin`: **convergence of the particle in a large bath to
  Langevin's equation**, in all joint distributions of the velocity

## Not covered
Convergence of whole paths, and nonzero forces.

## References
- R. Zwanzig, *Nonlinear generalized Langevin equations*, J. Stat. Phys. **9**, 215 (1973)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.BrownianMotion
open scoped NNReal Topology

namespace PhysicsMath.StatisticalMechanics.HeatBaths

/-- **The noise after a restart**: `∫₀^{s+r} e^{-κ(s+r-u)} dw(u)` is the damped value at time `s`
plus the integral against the increments of `w` after `s`. -/
private theorem noiseIntegral_add {κ : ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    {s r : ℝ} (hr : 0 ≤ r) :
    noiseIntegral κ w (s + r)
      = exp (-κ * r) * noiseIntegral κ w s + noiseIntegral κ (fun u => w (s + u) - w s) r := by
  set w' : ℝ → ℝ := fun u => w (s + u) - w s with hw'
  have hw'c : Continuous w' := by fun_prop
  set n : ℝ → ℝ := dampedSolution κ w with hn
  have hnc : Continuous n := continuous_dampedSolution hw κ
  have hsol : ∀ t, n t = w t - κ * ∫ u in 0..t, n u := dampedSolution_isSolution hw κ
  set v : ℝ → ℝ := fun u => n (s + u) - exp (-κ * u) * n s with hv
  have hvc : Continuous v := by fun_prop
  have hexp : ∀ t, κ * ∫ u in 0..t, exp (-κ * u) = 1 - exp (-κ * t) := by
    intro t
    have hd : ∀ u, HasDerivAt (fun u => -exp (-κ * u)) (κ * exp (-κ * u)) u := fun u => by
      refine (((hasDerivAt_id u).const_mul (-κ)).exp.neg).congr_deriv ?_
      simp only [id]
      ring
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hd u) (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, exp_zero]
    ring
  have h : ∀ t, 0 ≤ t → v t = w' t - κ * ∫ u in 0..t, v u := by
    intro t _
    have h1 : ∫ u in 0..t, v u
        = (∫ u in 0..s + t, n u) - (∫ u in 0..s, n u) - (∫ u in 0..t, exp (-κ * u)) * n s := by
      rw [hv, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_add_left, add_zero,
        intervalIntegral.integral_interval_sub_left (hnc.intervalIntegrable _ _)
          (hnc.intervalIntegrable _ _)]
    simp only [hv, hw'] at h1 ⊢
    rw [h1]
    linear_combination hsol (s + t) - hsol s - (n s) * hexp t
  have := eq_dampedSolution_of_isSolution hw'c hvc.continuousOn h hr
  rw [noiseIntegral_eq, noiseIntegral_eq, noiseIntegral_eq, ← hn, ← this, hv]
  ring

/-- The noise integral up to time `t` depends only on the driving function on `[0, t]`. -/
private theorem noiseIntegral_congr {κ t : ℝ} {w w' : ℝ → ℝ} (h : EqOn w w' (uIcc 0 t)) :
    noiseIntegral κ w t = noiseIntegral κ w' t := by
  rw [noiseIntegral_eq, noiseIntegral_eq, dampedSolution, dampedSolution, expConvolution,
    expConvolution, h right_mem_uIcc]
  congr 2
  exact intervalIntegral.integral_congr fun u hu => by simp only [h hu]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : Particle} {T : ℝ}

/-- The equilibrium correlation `(T/m) e^{-κ|t - u|}` summed with the weights `l`. -/
private noncomputable def quadraticForm (S : Particle) (T : ℝ) (I : Finset ℝ≥0)
    (l : ℝ≥0 → ℝ) : ℝ :=
  ∑ t ∈ I, ∑ u ∈ I, l t * l u * (T / S.mass * exp (-S.rate * |(t : ℝ) - u|))

/-- Adding a time `a` after all others. -/
private theorem quadraticForm_insert {I : Finset ℝ≥0} {a b : ℝ≥0} (hb : b ∈ I)
    (hmax : ∀ t ∈ I, t ≤ b) (hab : b < a) (l : ℝ≥0 → ℝ) :
    quadraticForm S T (insert a I) l
      = quadraticForm S T I (l + Pi.single b (l a * exp (-S.rate * (a - b))))
        + l a ^ 2 * (T / S.mass * (1 - exp (-S.rate * (a - b)) ^ 2)) := by
  set c : ℝ≥0 → ℝ≥0 → ℝ := fun t u => T / S.mass * exp (-S.rate * |(t : ℝ) - u|) with hc
  set e := exp (-S.rate * ((a : ℝ) - b)) with he
  have haI : a ∉ I := fun h => (hmax a h).not_gt hab
  have hsymm : ∀ t u, c t u = c u t := fun t u => by simp only [hc, abs_sub_comm]
  have hdiag : ∀ t, c t t = T / S.mass := fun t => by simp [hc]
  have hfar : ∀ t ∈ I, c a t = e * c b t := by
    intro t ht
    have h1 : (t : ℝ) ≤ b := by exact_mod_cast hmax t ht
    have h2 : (b : ℝ) ≤ a := by exact_mod_cast hab.le
    simp only [hc, he, abs_of_nonneg (sub_nonneg.2 (h1.trans h2)),
      abs_of_nonneg (sub_nonneg.2 h1)]
    rw [mul_left_comm, ← exp_add]
    ring_nf
  have hsingle : ∀ f : ℝ≥0 → ℝ, ∑ t ∈ I, (l + Pi.single b (l a * e) : ℝ≥0 → ℝ) t * f t
      = ∑ t ∈ I, l t * f t + l a * e * f b := by
    intro f
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', hb, ite_true]
  have hform : ∀ (J : Finset ℝ≥0) (m : ℝ≥0 → ℝ),
      quadraticForm S T J m = ∑ t ∈ J, m t * ∑ u ∈ J, m u * c t u := fun J m => by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by simp only [hc]; ring
  have hinner : ∀ t, ∑ u ∈ I, (l + Pi.single b (l a * e) : ℝ≥0 → ℝ) u * c t u
      = ∑ u ∈ I, l u * c t u + l a * e * c t b := fun t => hsingle _
  have hcross : ∑ t ∈ I, l t * c t a = e * ∑ t ∈ I, l t * c b t := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => by rw [hsymm, hfar t ht]; ring
  have hcross' : ∑ u ∈ I, l u * c a u = e * ∑ t ∈ I, l t * c b t := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => by rw [hfar t ht]; ring
  have hcol : ∑ t ∈ I, l t * c t b = ∑ t ∈ I, l t * c b t :=
    Finset.sum_congr rfl fun t _ => by rw [hsymm]
  rw [hform, hform]
  simp only [hinner]
  rw [hsingle, Finset.sum_insert haI]
  simp only [Finset.sum_insert haI, mul_add, Finset.sum_add_distrib]
  rw [hcross', hdiag, hdiag]
  have h1 : ∑ t ∈ I, l t * (l a * c t a) = l a * ∑ t ∈ I, l t * c t a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have h2 : ∑ t ∈ I, l t * (l a * e * c t b) = l a * e * ∑ t ∈ I, l t * c t b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [h1, h2, hcross, hcol]
  ring

/-- Without external force, the velocity of a restarted particle: the damped value at time `b`
plus the noise from the increments of the random force after `b`. -/
private theorem velocity_restart (E : Ensemble P) (S : Particle) {a b : ℝ≥0} (hab : b ≤ a)
    (ω : Ω) :
    E.velocity S 0 a ω = exp (-S.rate * (a - b)) * E.velocity S 0 b ω
      + S.noise / S.mass * noiseIntegral S.rate
        (path (fun r ω => E.force (b + r) ω - E.force b ω) ω) (a - b : ℝ) := by
  have hr : (0 : ℝ) ≤ (a : ℝ) - b := sub_nonneg.2 (by exact_mod_cast hab)
  have hsum : (b : ℝ) + ((a : ℝ) - b) = a := add_sub_cancel _ _
  have hn := noiseIntegral_add (κ := S.rate) (E.continuous_path ω) (s := b) hr
  rw [hsum] at hn
  have hpath : noiseIntegral S.rate
        (path (fun r ω => E.force (b + r) ω - E.force b ω) ω) ((a : ℝ) - b)
      = noiseIntegral S.rate (fun u => path E.force ω (b + u) - path E.force ω b)
        ((a : ℝ) - b) := by
    have heq : EqOn (path (fun r ω => E.force (b + r) ω - E.force b ω) ω)
        (fun u => path E.force ω (b + u) - path E.force ω b) (uIcc 0 ((a : ℝ) - b)) := by
      intro u hu
      rw [uIcc_of_le hr] at hu
      simp only [path]
      rw [Real.toNNReal_add b.coe_nonneg hu.1, Real.toNNReal_coe]
    exact noiseIntegral_congr heq
  rw [E.velocity_zero_force, E.velocity_zero_force, hpath, hn]
  have hexp : exp (-S.rate * a) = exp (-S.rate * (a - b)) * exp (-S.rate * b) := by
    rw [← exp_add]
    ring_nf
  rw [hexp]
  ring

/-- **The noise collected after the time `b`** is Gaussian with the variance
`(T/m) (1 - e^{-2κΔ})`, where `Δ` is the time that has passed. -/
private theorem hasLaw_noise_after (E : Ensemble P)
    (hσ : S.noise ^ 2 = 2 * S.friction * T) (b : ℝ≥0) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    HasLaw (fun ω => S.noise / S.mass
        * noiseIntegral S.rate (path (fun r ω => E.force (b + r) ω - E.force b ω) ω) Δ)
      (gaussianReal 0 (T / S.mass * (1 - exp (-S.rate * Δ) ^ 2)).toNNReal) P := by
  set W' : ℝ≥0 → Ω → ℝ := fun r ω => E.force (b + r) ω - E.force b ω with hW'
  have hR := E.isRandomForce
  have hW'pre : IsPreBrownianReal W' P := hR.brownian.toIsPreBrownianReal.shift b
  have hW'c : ∀ ω, Continuous (W' · ω) := fun ω =>
    ((hR.continuous ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hW'0 : ∀ ω, W' 0 ω = 0 := fun ω => by simp [hW']
  have hder : ∀ s : ℝ, HasDerivAt (fun s => exp (-S.rate * (Δ - s)))
      (S.rate * exp (-S.rate * (Δ - s))) s := fun s => by
    refine ((((hasDerivAt_id s).const_sub Δ).const_mul (-S.rate)).exp).congr_deriv ?_
    simp only [id]
    ring
  set e := exp (-S.rate * Δ) with he
  have h := Mathematics.hasLaw_wienerIntegral hW'pre hW'c hW'0 hder (by fun_prop) hΔ
  have hint : ∫ s in 0..Δ, exp (-S.rate * (Δ - s)) ^ 2 = (1 - e ^ 2) / (2 * S.rate) := by
    have hd : ∀ s, HasDerivAt (fun s => exp (-S.rate * (Δ - s)) ^ 2 / (2 * S.rate))
        (exp (-S.rate * (Δ - s)) ^ 2) s := fun s => by
      refine (((hder s).pow 2).div_const _).congr_deriv ?_
      have := S.rate_pos.ne'
      push_cast
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (Continuous.intervalIntegrable (by fun_prop) _ _), sub_self, mul_zero, exp_zero,
      sub_zero, ← he]
    ring
  have hvar : T / S.mass * (1 - e ^ 2)
      = (S.noise / S.mass) ^ 2 * ((1 - e ^ 2) / (2 * S.rate)) := by
    have := S.mass_pos.ne'
    have := S.friction_pos.ne'
    rw [div_pow, hσ, Particle.rate]
    field_simp
  rw [hint] at h
  have h' := gaussianReal_const_mul h (S.noise / S.mass)
  rw [mul_zero] at h'
  rw [hvar, Real.toNNReal_mul (sq_nonneg _), Real.toNNReal_of_nonneg (sq_nonneg _)]
  exact h'

/-- The initial velocity together with the random force up to the time `b` is independent of the
increments of the random force after `b`. -/
private theorem indepFun_past_increments (E : Ensemble P) (b : ℝ≥0) :
    IndepFun (fun ω => (E.initialVelocity ω, fun u : Set.Iic b => E.force u ω))
      (fun ω r => E.force (b + r) ω - E.force b ω) P := by
  have := E.isProbabilityMeasure
  have hR := E.isRandomForce
  set A : Ω → Set.Iic b → ℝ := fun ω u => E.force u ω with hA
  set D : Ω → ℝ≥0 → ℝ := fun ω r => E.force (b + r) ω - E.force b ω with hD
  have hAm : Measurable A := Measurable.of_eval fun u => hR.measurable u
  have hDm : Measurable D := Measurable.of_eval fun r =>
    (hR.measurable _).sub (hR.measurable _)
  have hv0 := E.aemeasurable_initialVelocity
  have hDA : IndepFun D A P := hR.brownian.toIsPreBrownianReal.indepFun_shift b
  have hv0AD : IndepFun E.initialVelocity (fun ω => (A ω, D ω)) P := by
    have hΨ : Measurable fun f : ℝ≥0 → ℝ =>
        ((fun u : Set.Iic b => f u), fun r => f (b + r) - f b) :=
      Measurable.prodMk (Measurable.of_eval fun u => measurable_pi_apply _)
        (Measurable.of_eval fun r => (measurable_pi_apply _).sub (measurable_pi_apply _))
    exact E.independent.comp measurable_snd hΨ
  refine (indepFun_iff_map_prod_eq_prod_map_map (hv0.prodMk hAm.aemeasurable)
    hDm.aemeasurable).2 ?_
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hv0
    (hAm.prodMk hDm).aemeasurable).1 hv0AD
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map hAm.aemeasurable
    hDm.aemeasurable).1 hDA.symm
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map hv0 hAm.aemeasurable).1
    (hv0AD.comp measurable_id measurable_fst)
  rw [h2, ← Measure.prodAssoc_prod, ← h3] at h1
  have h4 := congrArg (Measure.map MeasurableEquiv.prodAssoc.symm) h1
  rw [MeasurableEquiv.map_symm_map] at h4
  rw [← h4, AEMeasurable.map_map_of_aemeasurable
    MeasurableEquiv.prodAssoc.symm.measurable.aemeasurable
    (hv0.prodMk (hAm.prodMk hDm).aemeasurable)]
  rfl

/-- A linear combination of velocities at times up to `b` is a measurable function of the initial
velocity and of the random force up to `b`. -/
private theorem exists_measurable_sum_velocity (E : Ensemble P) (S : Particle) {I : Finset ℝ≥0}
    {b : ℝ≥0} (hmax : ∀ t ∈ I, t ≤ b) (l : ℝ≥0 → ℝ) :
    ∃ Ψ : ℝ × (Set.Iic b → ℝ) → ℝ, Measurable Ψ ∧
      (fun ω => ∑ t ∈ I, l t * E.velocity S 0 t ω)
        = fun ω => Ψ (E.initialVelocity ω, fun u : Set.Iic b => E.force u ω) := by
  have hR := E.isRandomForce
  have hder : ∀ t s : ℝ, HasDerivAt (fun s => exp (-S.rate * (t - s)))
      (S.rate * exp (-S.rate * (t - s))) s := fun t s => by
    refine ((((hasDerivAt_id s).const_sub t).const_mul (-S.rate)).exp).congr_deriv ?_
    simp only [id]
    ring
  have hcont : ∀ t : ℝ, Continuous fun s => S.rate * exp (-S.rate * (t - s)) := fun t => by
    fun_prop
  have hΦ : ∀ t : ℝ, ∃ Φ : (ℝ≥0 → ℝ) → ℝ, 0 ≤ t → Measurable Φ ∧
      ∀ (W : ℝ≥0 → Ω → ℝ) (ω : Ω), Continuous (W · ω) → W 0 ω = 0 →
        wienerIntegral (fun s => exp (-S.rate * (t - s)))
          (fun s => S.rate * exp (-S.rate * (t - s))) (path W ω) t = Φ fun s => W s ω := by
    intro t
    by_cases ht : 0 ≤ t
    · obtain ⟨Φ, h⟩ := exists_measurable_wienerIntegral (Ω := Ω) (hder t) (hcont t) ht
      exact ⟨Φ, fun _ => h⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose Φ hΦ using hΦ
  refine ⟨fun z => ∑ t ∈ I, l t * (exp (-S.rate * t) * z.1
    + S.noise / S.mass * Φ t fun u => z.2 ⟨min u b, min_le_right u b⟩), ?_, ?_⟩
  · refine Finset.measurable_fun_sum _ fun t _ => ?_
    refine ((measurable_fst.const_mul _).add (Measurable.const_mul ?_ _)).const_mul _
    exact (hΦ t t.2).1.comp (Measurable.of_eval fun u =>
      (measurable_pi_apply _).comp measurable_snd)
  funext ω
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [E.velocity_zero_force]
  congr 3
  set Ws : ℝ≥0 → Ω → ℝ := fun u ω => E.force (min u b) ω with hWs
  have h := (hΦ t t.2).2 Ws ω ((hR.continuous ω).comp (continuous_id.min continuous_const))
    (by simp [hWs, hR.start])
  have heq : EqOn (path E.force ω) (path Ws ω) (uIcc 0 (t : ℝ)) := by
    intro u hu
    rw [uIcc_of_le t.coe_nonneg] at hu
    have h1 : u.toNNReal ≤ b := (Real.toNNReal_le_iff_le_coe.2 hu.2).trans (hmax t ht)
    simp only [path, hWs, min_eq_left h1]
  exact (noiseIntegral_congr heq).trans h

/-- **The joint distributions of the stationary velocity** of Langevin's equation: with
`σ² = 2γT` and a Maxwell distributed initial velocity every linear combination of the velocities
at the times `t ∈ I` is Gaussian with the variance `∑ t u, l t l u (T/m) e^{-κ|t - u|}`. -/
private theorem hasLaw_sum_velocity_finset (E : Ensemble P) (hT : 0 ≤ T)
    (hσ : S.noise ^ 2 = 2 * S.friction * T)
    (h₀ : HasLaw E.initialVelocity (maxwell T S.mass) P) (I : Finset ℝ≥0) (l : ℝ≥0 → ℝ) :
    HasLaw (fun ω => ∑ t ∈ I, l t * E.velocity S 0 t ω)
      (gaussianReal 0 (quadraticForm S T I l).toNNReal) P
      ∧ 0 ≤ quadraticForm S T I l := by
  have := E.isProbabilityMeasure
  have hm := S.mass_pos
  have hu : 0 ≤ T / S.mass := div_nonneg hT hm.le
  have hstat : ∀ t : ℝ≥0, HasLaw (E.velocity S 0 t) (maxwell T S.mass) P := fun t =>
    (E.maxwell_stationary_iff S hT h₀).2 hσ t t.2
  induction I using Finset.induction_on_max generalizing l with
  | empty =>
    refine ⟨?_, by simp [quadraticForm]⟩
    simp only [quadraticForm, Finset.sum_empty, Real.toNNReal_zero, gaussianReal_zero_var]
    exact ⟨aemeasurable_const, by simp⟩
  | insert a I hlt ih =>
    have haI : a ∉ I := fun h => lt_irrefl a (hlt a h)
    rcases I.eq_empty_or_nonempty with rfl | hne
    · have h1 : quadraticForm S T (insert a ∅) l = l a ^ 2 * (T / S.mass) := by
        simp [quadraticForm, sq]
      have h2 : 0 ≤ l a ^ 2 * (T / S.mass) := mul_nonneg (sq_nonneg _) hu
      refine ⟨?_, h1 ▸ h2⟩
      have h := gaussianReal_const_mul (hstat a) (l a)
      rw [mul_zero] at h
      rw [h1, Real.toNNReal_mul (sq_nonneg _), Real.toNNReal_of_nonneg (sq_nonneg _)]
      simpa using h
    set b := I.max' hne with hbdef
    have hbI : b ∈ I := I.max'_mem hne
    have hmax : ∀ t ∈ I, t ≤ b := fun t ht => I.le_max' t ht
    have hab : b < a := hlt b hbI
    set e := exp (-S.rate * ((a : ℝ) - b)) with he
    set l' := l + Pi.single b (l a * e) with hl'
    obtain ⟨hpast, hQ⟩ := ih l'
    -- the increments of the random force after the time `b`
    have hΔ : (0 : ℝ) ≤ (a : ℝ) - b := sub_nonneg.2 (by exact_mod_cast hab.le)
    set W' : ℝ≥0 → Ω → ℝ := fun r ω => E.force (b + r) ω - E.force b ω with hW'
    set N : Ω → ℝ := fun ω => S.noise / S.mass * noiseIntegral S.rate (path W' ω) (a - b : ℝ)
      with hN
    set V : ℝ := T / S.mass * (1 - e ^ 2) with hV
    have hV0 : 0 ≤ V := by
      have h1 : e ≤ 1 := exp_le_one_iff.2 (by nlinarith [S.rate_pos])
      have h2 : e ^ 2 ≤ 1 := pow_le_one₀ (exp_pos _).le h1
      exact mul_nonneg hu (by linarith)
    have hNlaw : HasLaw N (gaussianReal 0 V.toNNReal) P := hasLaw_noise_after E hσ b hΔ
    -- the past is independent of these increments
    obtain ⟨Ψ, hΨm, hpastΨ⟩ := exists_measurable_sum_velocity E S hmax l'
    have hR := E.isRandomForce
    obtain ⟨ΦN, hΦNm, hΦN⟩ := exists_measurable_wienerIntegral (Ω := Ω)
      (f := fun s => exp (-S.rate * ((a : ℝ) - b - s)))
      (f' := fun s => S.rate * exp (-S.rate * ((a : ℝ) - b - s))) (fun s => by
        refine ((((hasDerivAt_id s).const_sub ((a : ℝ) - b)).const_mul (-S.rate)).exp).congr_deriv
          ?_
        simp only [id]
        ring) (by fun_prop) hΔ
    have hNΦ : N = fun ω => S.noise / S.mass * ΦN fun r => W' r ω :=
      funext fun ω => congrArg (S.noise / S.mass * ·) (hΦN W' ω
        (((hR.continuous ω).comp (continuous_const.add continuous_id)).sub continuous_const)
        (by simp [hW']))
    have hindN : IndepFun (fun ω => ∑ t ∈ I, l' t * E.velocity S 0 t ω)
        (fun ω => l a * N ω) P := by
      rw [hpastΨ, hNΦ]
      exact (indepFun_past_increments E b).comp hΨm
        ((hΦNm.const_mul (S.noise / S.mass)).const_mul (l a))
    have hlaN := gaussianReal_const_mul hNlaw (l a)
    rw [mul_zero] at hlaN
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hindN hpast hlaN
    rw [add_zero] at hadd
    have hsplit : (fun ω => ∑ t ∈ insert a I, l t * E.velocity S 0 t ω)
        = (fun ω => ∑ t ∈ I, l' t * E.velocity S 0 t ω) + fun ω => l a * N ω := by
      funext ω
      rw [Pi.add_apply, Finset.sum_insert haI, velocity_restart E S hab.le]
      simp only [hl', Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
        zero_mul, Finset.sum_ite_eq', hbI, ite_true, hN, hW', he]
      ring
    have hform := quadraticForm_insert (S := S) (T := T) hbI hmax hab l
    rw [← he, ← hl', ← hV] at hform
    have hV' : 0 ≤ l a ^ 2 * V := mul_nonneg (sq_nonneg _) hV0
    refine ⟨?_, hform ▸ add_nonneg hQ hV'⟩
    rw [hsplit, hform, Real.toNNReal_add hQ hV', Real.toNNReal_mul (sq_nonneg _),
      Real.toNNReal_of_nonneg (sq_nonneg (l a))]
    exact ⟨hpast.aemeasurable.add hlaN.aemeasurable, hadd⟩

/-- **The joint distributions of the stationary solution of Langevin's equation**, for finitely
many times `τ i ≥ 0`. -/
theorem hasLaw_sum_velocity_langevin (E : Ensemble P) (hT : 0 ≤ T)
    (hσ : S.noise ^ 2 = 2 * S.friction * T)
    (h₀ : HasLaw E.initialVelocity (maxwell T S.mass) P)
    {κ : Type*} [Fintype κ] (l : κ → ℝ) (τ : κ → ℝ≥0) :
    HasLaw (fun ω => ∑ i, l i * E.velocity S 0 (τ i) ω)
      (gaussianReal 0 (∑ i, ∑ j,
        l i * l j * (T / S.mass * exp (-S.rate * |(τ i : ℝ) - τ j|))).toNNReal) P := by
  classical
  set I := Finset.univ.image τ with hI
  set m : ℝ≥0 → ℝ := fun t => ∑ i with τ i = t, l i with hm
  have hfib : ∀ f : ℝ≥0 → ℝ, ∑ t ∈ I, m t * f t = ∑ i, l i * f (τ i) := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (g := τ) (t := I)
      (fun i _ => Finset.mem_image_of_mem τ (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  have hsum : (fun ω => ∑ t ∈ I, m t * E.velocity S 0 t ω)
      = fun ω => ∑ i, l i * E.velocity S 0 (τ i) ω :=
    funext fun ω => hfib fun t => E.velocity S 0 t ω
  have hQ : quadraticForm S T I m
      = ∑ i, ∑ j, l i * l j * (T / S.mass * exp (-S.rate * |(τ i : ℝ) - τ j|)) := by
    have h1 : quadraticForm S T I m = ∑ t ∈ I, m t * ∑ u ∈ I,
        m u * (T / S.mass * exp (-S.rate * |(t : ℝ) - u|)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [h1, hfib fun t => ∑ u ∈ I, m u * (T / S.mass * exp (-S.rate * |(t : ℝ) - u|))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hfib fun u => T / S.mass * exp (-S.rate * |(τ i : ℝ) - u|), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h := (hasLaw_sum_velocity_finset E hT hσ h₀ I m).1
  rwa [hsum, hQ] at h

/-- **A particle in a large bath obeys Langevin's equation**: for every linear combination of the
velocities at finitely many times, the characteristic function for the particle in the bath
`B n` tends to that of the stationary solution of Langevin's equation with the friction `γ` and the
noise `σ² = 2γT`. -/
theorem tendsto_charFun_velocity_langevin {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {B : ∀ n, OscillatorBath (ι n)} {M γ : ℝ} (hM : 0 < M) (hγ : 0 < γ) (hT : 0 ≤ T)
    (hlim : ∀ t, 0 < t → Tendsto (fun n => ∫ s in 0..t, memory (B n) s) atTop (𝓝 γ))
    (hbound : ∀ t₁, ∃ C, ∀ n, ∀ t ∈ Icc 0 t₁, |∫ s in 0..t, memory (B n) s| ≤ C)
    {Ω' : ℕ → Type*} {mΩ' : ∀ n, MeasurableSpace (Ω' n)} {P' : ∀ n, Measure (Ω' n)}
    {x v : ∀ n, Ω' n → ℝ → ℝ} {q p : ∀ n, Ω' n → ι n → ℝ → ℝ}
    (hsol : ∀ n ω, IsBathMotion (B n) M 0 (x n ω) (v n ω) (q n ω) (p n ω))
    (h₀ : ∀ n, HasLaw (fun ω => (phase (B n) M (x n ω) (v n ω) (q n ω) (p n ω) 0).ofLp)
      (equilibriumLaw (ι n) T) (P' n))
    (E : Ensemble P) (hE : HasLaw E.initialVelocity (maxwell T M) P)
    {κ : Type*} [Fintype κ] (l : κ → ℝ) (τ : κ → ℝ≥0) (ξ : ℝ) :
    Tendsto (fun n => charFun ((P' n).map fun ω => ∑ i, l i * v n ω (τ i)) ξ) atTop
      (𝓝 (charFun (P.map fun ω => ∑ i,
        l i * E.velocity ⟨M, γ, √(2 * γ * T), hM, hγ⟩ 0 (τ i) ω) ξ)) := by
  have h := hasLaw_sum_velocity_langevin (S := ⟨M, γ, √(2 * γ * T), hM, hγ⟩) E hT
    (sq_sqrt (mul_nonneg (mul_nonneg two_pos.le hγ.le) hT)) hE l τ
  rw [h.map_eq]
  exact tendsto_charFun_velocity hM hT hlim hbound hsol h₀ l (fun i => (τ i : ℝ)) ξ

end PhysicsMath.StatisticalMechanics.HeatBaths

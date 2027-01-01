module

public import Mathlib.Probability.Independence.Basic
public import PhysicsMath.Mathematics.IsometryRecurrence
public import PhysicsMath.StatisticalMechanics.HeatBaths.FreeParticle
public import PhysicsMath.StatisticalMechanics.HeatBaths.Noise

/-!
# A free particle in equilibrium with a bath of oscillators

Let the velocity of a free particle at time `0` have the Maxwell distribution at the temperature
`T`, independently of the bath, which is in equilibrium for the position of the particle. Then the
velocity is a stationary Gaussian process with mean `0` and

`E v(t) v(s) = (T/M) R(t - s)`,

where `R` is the response function (`FreeParticle.lean`). With finitely many oscillators there is
no relaxation: `R` comes back arbitrarily close to `1` at arbitrarily late times.

## Physical assumptions
The equations of motion `IsBathMotion` without external force, and the canonical distribution of
the velocity of the particle and of the bath at time `0`.

## Main definitions
- `equilibriumLaw`: the equilibrium law of the vector `(√M v, ω j y j, p j)`

## Main results
- `hasLaw_phase_of_indep`: this is the law for independent Maxwell velocity and thermal bath
- `isGaussianProcess_velocity`, `integral_velocity`
- `integral_velocity_mul_velocity`: **`E v(t) v(s) = (T/M) R(t - s)`**
- `hasLaw_sum_velocity`: the joint law of the velocities at finitely many times
- `identDistrib_velocity_shift`: **stationarity**
- `exists_lt_response`: **no relaxation with finitely many oscillators**

## References
- G. W. Ford, M. Kac, P. Mazur, *Statistical mechanics of assemblies of coupled oscillators*, J.
  Math. Phys. **6**, 504 (1965)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real PhysicsMath.Mathematics
open scoped NNReal InnerProductSpace

namespace PhysicsMath.StatisticalMechanics.HeatBaths

variable {ι : Type*} [Fintype ι] (B : OscillatorBath ι)

/-- **The equilibrium law** of the state `(√M v, ω j y j, p j)` of the particle and the bath:
all components are independent and Gaussian with mean `0` and variance `T`. -/
noncomputable def equilibriumLaw (ι : Type*) [Fintype ι] (T : ℝ) :
    Measure (Option (ι ⊕ ι) → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 T.toNNReal

/-- **No relaxation**: with finitely many oscillators the response function comes back arbitrarily
close to `1` at arbitrarily late times. -/
theorem exists_lt_response (M : ℝ) {ε : ℝ} (hε : 0 < ε) (t₀ : ℝ) :
    ∃ t, t₀ < t ∧ 1 - ε < response B M t := by
  set e := velocityVector ι
  have hiter : ∀ n : ℕ, (rotation B M 1)^[n] e = rotation B M n e := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, ← rotation_add, Nat.cast_add, Nat.cast_one, add_comm]
  obtain ⟨n, hn, hd⟩ := exists_le_and_dist_iterate_lt (rotation B M 1).isometry
    (isCompact_closedBall (0 : Phase ι) 1) (x := e)
    (fun n => by rw [hiter, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map,
      norm_velocityVector]) hε (⌊t₀⌋₊ + 1)
  rw [hiter, dist_eq_norm] at hd
  refine ⟨n, (Nat.lt_floor_add_one t₀).trans_le (by exact_mod_cast hn), ?_⟩
  have h1 : response B M n = 1 + ⟪e, rotation B M n e - e⟫_ℝ := by
    rw [inner_sub_right, ← response_eq_inner, real_inner_self_eq_norm_sq, norm_velocityVector]
    ring
  have h2 := neg_le_of_abs_le (abs_real_inner_le_norm e (rotation B M n e - e))
  rw [norm_velocityVector, one_mul] at h2
  linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {M T : ℝ}

/-- A Maxwell distributed velocity of the particle and an independent thermal state of the bath
give the equilibrium law. -/
theorem hasLaw_phase_of_indep {x v : Ω → ℝ → ℝ} {q p : Ω → ι → ℝ → ℝ} (hM : 0 < M)
    (hv : HasLaw (fun ω => v ω 0) (gaussianReal 0 (T / M).toNNReal) P)
    (hbath : HasLaw (fun ω => Sum.elim (fun j => displacement B j (q ω j 0) (x ω 0))
      fun j => p ω j 0) (thermalLaw B T) P)
    (hind : IndepFun (fun ω => v ω 0) (fun ω => Sum.elim
      (fun j => displacement B j (q ω j 0) (x ω 0)) fun j => p ω j 0) P) :
    HasLaw (fun ω => (phase B M (x ω) (v ω) (q ω) (p ω) 0).ofLp) (equilibriumLaw ι T) P := by
  set f : ℝ × (ι ⊕ ι → ℝ) → Option (ι ⊕ ι) → ℝ := fun z k => k.elim (√M * z.1)
    (Sum.elim (fun j => B.freq j * z.2 (.inl j)) fun j => z.2 (.inr j)) with hf
  have hfm : Measurable f := by
    refine Measurable.of_eval fun k => ?_
    rcases k with _ | j | j <;> simp only [hf, Option.elim, Sum.elim_inl, Sum.elim_inr] <;>
      fun_prop
  have hmap : HasLaw f (equilibriumLaw ι T)
      ((gaussianReal 0 (T / M).toNNReal).prod (thermalLaw B T)) := by
    refine ⟨hfm.aemeasurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    set c : ι ⊕ ι → ℝ := Sum.elim B.freq fun _ => 1 with hc
    have hpre : f ⁻¹' Set.univ.pi s = ((√M * ·) ⁻¹' s none) ×ˢ
        Set.univ.pi fun k => (c k * ·) ⁻¹' s (some k) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Option.forall]
      refine and_congr Iff.rfl (forall_congr' fun k => ?_)
      rcases k with j | j <;> simp [hf, hc]
    have hscale : ∀ (a : ℝ) (w : ℝ≥0) (u : Set ℝ), MeasurableSet u →
        ((a ^ 2).toNNReal * w = T.toNNReal) →
        gaussianReal 0 w ((a * ·) ⁻¹' u) = gaussianReal 0 T.toNNReal u := by
      intro a w u hu h
      rw [← Measure.map_apply (by fun_prop) hu, gaussianReal_map_const_mul, mul_zero, ← h,
        Real.toNNReal_of_nonneg (sq_nonneg a)]
    rw [Measure.map_apply hfm (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, thermalLaw,
      Measure.pi_pi, Fintype.prod_option]
    congr 1
    · refine hscale _ _ _ (hs none) ?_
      rw [← Real.toNNReal_mul (sq_nonneg _), sq_sqrt hM.le, mul_div_cancel₀ _ hM.ne']
    · refine Finset.prod_congr rfl fun k _ => hscale _ _ _ (hs _) ?_
      rcases k with j | j
      · have h := pow_pos (B.freq_pos j) 2
        simp only [hc, Sum.elim_inl, thermalVariance]
        rw [← Real.toNNReal_mul h.le, mul_div_cancel₀ _ h.ne']
      · simp [hc, thermalVariance]
  have : IsProbabilityMeasure P := hv.isProbabilityMeasure_iff.2 inferInstance
  have hpair : HasLaw (fun ω => (v ω 0, Sum.elim
      (fun j => displacement B j (q ω j 0) (x ω 0)) fun j => p ω j 0))
      ((gaussianReal 0 (T / M).toNNReal).prod (thermalLaw B T)) P := hind.hasLaw_prod hv hbath
  exact hmap.comp hpair

/-- The coefficients of the velocity at time `t` as a linear form of the initial state. -/
noncomputable def velocityCoeff (M t : ℝ) : Option (ι ⊕ ι) → ℝ :=
  fun k => rotation B M (-t) (velocityVector ι) k / √M

/-- The overlap of the coefficients at two times. -/
theorem sum_velocityCoeff_mul (hM : 0 < M) (hT : 0 ≤ T) (s t : ℝ) :
    ∑ k, velocityCoeff B M s k * velocityCoeff B M t k * (T.toNNReal : ℝ)
      = T / M * response B M (s - t) := by
  have h := inner_rotation_velocityVector B M (-s) (-t)
  rw [neg_sub_neg] at h
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
  rw [← h, Finset.mul_sum, Real.coe_toNNReal _ hT]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : √M * √M = M := mul_self_sqrt hM.le
  rw [velocityCoeff, velocityCoeff, div_mul_div_comm, hs]
  ring

variable {x v : Ω → ℝ → ℝ} {q p : Ω → ι → ℝ → ℝ}

/-- The velocity of every solution is this linear form of its initial state. -/
theorem velocity_eq_sum (hM : 0 < M) {x v : ℝ → ℝ} {q p : ι → ℝ → ℝ}
    (h : IsBathMotion B M 0 x v q p) (t : ℝ) :
    v t = ∑ k, velocityCoeff B M t k * phase B M x v q p 0 k := by
  have hsM : √M ≠ 0 := (sqrt_pos.2 hM).ne'
  have h1 : phase B M x v q p t none = √M * v t := rfl
  have h2 : phase B M x v q p t none
      = ∑ k, rotation B M (-t) (velocityVector ι) k * phase B M x v q p 0 k := by
    rw [h.phase_eq hM, ← inner_velocityVector,
      ← (rotation B M (-t)).inner_map_map, ← rotation_add, neg_add_cancel, rotation_zero]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h1] at h2
  simp only [velocityCoeff, div_mul_eq_mul_div, ← Finset.sum_div, ← h2]
  rw [mul_div_cancel_left₀ _ hsM]

/-- **The velocity in equilibrium is a Gaussian process.** -/
theorem isGaussianProcess_velocity (hM : 0 < M)
    (hsol : ∀ ω, IsBathMotion B M 0 (x ω) (v ω) (q ω) (p ω))
    (h₀ : HasLaw (fun ω => (phase B M (x ω) (v ω) (q ω) (p ω) 0).ofLp) (equilibriumLaw ι T) P) :
    IsGaussianProcess (fun t ω => v ω t) P := by
  have h := isGaussianProcess_sum_mul h₀ (velocityCoeff B M)
  simpa only [← fun ω => velocity_eq_sum B hM (hsol ω)] using h

/-- The velocity has mean `0`. -/
theorem integral_velocity (hM : 0 < M)
    (hsol : ∀ ω, IsBathMotion B M 0 (x ω) (v ω) (q ω) (p ω))
    (h₀ : HasLaw (fun ω => (phase B M (x ω) (v ω) (q ω) (p ω) 0).ofLp) (equilibriumLaw ι T) P)
    (t : ℝ) : ∫ ω, v ω t ∂P = 0 := by
  simp only [fun ω => velocity_eq_sum B hM (hsol ω) t]
  exact (memLp_and_integral_sum_mul h₀ (velocityCoeff B M t)).2.1

/-- **The velocity correlation in equilibrium**, `E v(t) v(s) = (T/M) R(t - s)`. -/
theorem integral_velocity_mul_velocity (hM : 0 < M) (hT : 0 ≤ T)
    (hsol : ∀ ω, IsBathMotion B M 0 (x ω) (v ω) (q ω) (p ω))
    (h₀ : HasLaw (fun ω => (phase B M (x ω) (v ω) (q ω) (p ω) 0).ofLp) (equilibriumLaw ι T) P)
    (t s : ℝ) : ∫ ω, v ω t * v ω s ∂P = T / M * response B M (t - s) := by
  simp only [fun ω => velocity_eq_sum B hM (hsol ω)]
  rw [integral_sum_mul_mul_sum_mul h₀, sum_velocityCoeff_mul B hM hT]

/-- **The joint distribution of the velocities at finitely many times**: every linear combination
`∑ i, l i v(τ i)` is Gaussian with mean `0` and the variance `∑ i j, l i l j (T/M) R(τ i - τ j)`. -/
theorem hasLaw_sum_velocity (hM : 0 < M) (hT : 0 ≤ T)
    (hsol : ∀ ω, IsBathMotion B M 0 (x ω) (v ω) (q ω) (p ω))
    (h₀ : HasLaw (fun ω => (phase B M (x ω) (v ω) (q ω) (p ω) 0).ofLp) (equilibriumLaw ι T) P)
    {κ : Type*} [Fintype κ] (l τ : κ → ℝ) :
    HasLaw (fun ω => ∑ i, l i * v ω (τ i))
      (gaussianReal 0
        (∑ i, ∑ j, l i * l j * (T / M * response B M (τ i - τ j))).toNNReal) P := by
  set a : Option (ι ⊕ ι) → ℝ := fun k => ∑ i, l i * velocityCoeff B M (τ i) k with ha
  have hsum : (fun ω => ∑ i, l i * v ω (τ i))
      = fun ω => ∑ k, a k * phase B M (x ω) (v ω) (q ω) (p ω) 0 k := by
    funext ω
    simp only [fun i => velocity_eq_sum B hM (hsol ω) (τ i), ha, Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hvar : ∑ k, a k ^ 2 * (T.toNNReal : ℝ)
      = ∑ i, ∑ j, l i * l j * (T / M * response B M (τ i - τ j)) := by
    simp only [← sum_velocityCoeff_mul B hM hT, ha, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, ← hvar]
  exact hasLaw_sum_mul_of_pi_gaussian h₀ a

/-- **Stationarity**: the law of the whole velocity path does not change under a shift in time. -/
theorem identDistrib_velocity_shift (hM : 0 < M)
    (hsol : ∀ ω, IsBathMotion B M 0 (x ω) (v ω) (q ω) (p ω))
    (h₀ : HasLaw (fun ω => (phase B M (x ω) (v ω) (q ω) (p ω) 0).ofLp) (equilibriumLaw ι T) P)
    (h : ℝ) : IdentDistrib (fun ω t => v ω (t + h)) (fun ω t => v ω t) P P := by
  set φ : Ω → Phase ι := fun ω => phase B M (x ω) (v ω) (q ω) (p ω) 0 with hφ
  set F : (Option (ι ⊕ ι) → ℝ) → ℝ → ℝ :=
    fun w t => freeVelocity B M (WithLp.toLp 2 w) t with hF
  have hFm : Measurable F := by
    refine Measurable.of_eval fun t => Continuous.measurable ?_
    exact ((PiLp.continuous_apply 2 _ none).comp ((rotation B M t).continuous.comp
      (PiLp.continuous_toLp 2 _))).div_const _
  have hrot : HasLaw (fun ω => (rotation B M h (φ ω)).ofLp) (equilibriumLaw ι T) P :=
    hasLaw_linearIsometry_pi_gaussian h₀ (rotation B M h)
  have hsM : √M ≠ 0 := (sqrt_pos.2 hM).ne'
  have hv : ∀ ω t, v ω t = F (φ ω).ofLp t := fun ω t => by
    have h1 := congrArg (fun w : Phase ι => w none) ((hsol ω).phase_eq hM t)
    simp only [hF, freeVelocity, WithLp.toLp_ofLp, hφ, ← h1]
    exact (mul_div_cancel_left₀ _ hsM).symm
  have hshift : (fun ω t => v ω (t + h)) = F ∘ fun ω => (rotation B M h (φ ω)).ofLp := by
    funext ω t
    simp only [hv, Function.comp_apply, hF, freeVelocity, WithLp.toLp_ofLp, rotation_add]
  have h0 : (fun ω t => v ω t) = F ∘ fun ω => (φ ω).ofLp := by
    funext ω t
    exact hv ω t
  rw [hshift, h0]
  exact IdentDistrib.comp ⟨hrot.aemeasurable, h₀.aemeasurable,
    hrot.map_eq.trans h₀.map_eq.symm⟩ hFm

end PhysicsMath.StatisticalMechanics.HeatBaths

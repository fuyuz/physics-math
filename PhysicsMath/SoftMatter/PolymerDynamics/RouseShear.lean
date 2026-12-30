module

public import PhysicsMath.SoftMatter.PolymerDynamics.RouseMotion

/-!
# The chain of Rouse in a shear flow

In a shear flow `v_x = γ̇ y` the beads are carried along:
`dx = -(k/ζ) L x dt + γ̇ y dt + √(2T/ζ) dw_x`, while `y` moves as at rest. The amplitude of a
mode along the flow is `e^{-t/τ} (a_x(0) + γ̇ t a_y(0))` plus damped integrals of both random
forces.

## Physical assumptions
The model of Rouse with independent random forces (`RouseModes.lean`, `RouseStatistics.lean`) in
a flow that the chains do not disturb (**an input**).

## Main definitions
- `IsShearedRouseMotion`: the equations of motion in the flow
- `NoiseEnsemble.shearedPosition`: the random motion along the flow

## Main results
- `NoiseEnsemble.isShearedRouseMotion`: every outcome solves the equations
- `NoiseEnsemble.shearedAmplitude_eq`: the amplitudes of the modes

## References
- P. E. Rouse, *A Theory of the Linear Viscoelastic Properties of Dilute Solutions of Coiling
  Polymers*, J. Chem. Phys. **21**, 1272 (1953)
- M. Doi, S. F. Edwards, *The Theory of Polymer Dynamics* (Oxford, 1986)
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Set Finset Filter PhysicsMath.Mathematics
  intervalIntegral
open PhysicsMath.StatisticalMechanics.BrownianMotion
open scoped NNReal Topology

namespace PhysicsMath.SoftMatter.PolymerDynamics

/-- **The chain of Rouse in the shear flow `v_x = γ̇ y`**: the `y` components move as at rest, the
`x` components are carried along with the velocity `γ̇ y_n`. -/
structure IsShearedRouseMotion (C : RouseChain) (γ : ℝ) (wx wy x y : ℕ → ℝ → ℝ) : Prop where
  rest : IsRouseMotion C wy y
  continuousOn : ∀ n < C.beads, ContinuousOn (x n) (Ici 0)
  eq : ∀ n < C.beads, ∀ t, 0 ≤ t → x n t = x n 0
    - C.spring / C.friction * (∫ s in 0..t, pathLaplacian C.beads (fun m => x m s) n)
    + γ * (∫ s in 0..t, y n s) + C.noiseStrength * wx n t

/-! ### The kernels -/

private noncomputable def shearIntegral (r : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  wienerIntegral (fun s => (t - s) * exp (-r * (t - s)))
    (fun s => -exp (-r * (t - s)) + (t - s) * (r * exp (-r * (t - s)))) w t

/-- The damped integral of the damped noise. -/
private theorem expConvolution_dampedSolution {w : ℝ → ℝ} (hw : Continuous w) (r t : ℝ) :
    expConvolution r (dampedSolution r w) t = shearIntegral r w t := by
  set Φ : ℝ → ℝ := fun s => ∫ u in 0..s, exp (r * u) * w u with hΦ
  set Ψ : ℝ → ℝ := fun s => ∫ u in 0..s, u * (exp (r * u) * w u) with hΨ
  have hc : Continuous fun u => exp (r * u) * w u := by fun_prop
  have hΦd : ∀ s, HasDerivAt Φ (exp (r * s) * w s) s := fun s =>
    (hc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hΨd : ∀ s, HasDerivAt Ψ (s * (exp (r * s) * w s)) s := fun s =>
    ((continuous_id.mul hc).integral_hasStrictDerivAt 0 s).hasDerivAt
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun s => (hΦd s).continuousAt
  -- the iterated integral
  have hiter : ∫ s in 0..t, Φ s = t * Φ t - Ψ t := by
    have hd : ∀ s, HasDerivAt (fun s => s * Φ s - Ψ s) (Φ s) s := fun s => by
      refine (((hasDerivAt_id' s).fun_mul (hΦd s)).fun_sub (hΨd s)).congr_deriv ?_
      ring
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hΦc.intervalIntegrable _ _)]
    simp [hΦ, hΨ]
  have h1 : expConvolution r (expConvolution r w) t = exp (-r * t) * (t * Φ t - Ψ t) := by
    rw [expConvolution_eq, ← hiter]
    congr 1
    refine integral_congr fun s _ => ?_
    rw [expConvolution_eq, ← mul_assoc, ← exp_add, show r * s + -r * s = 0 by ring, exp_zero,
      one_mul]
  have hec : Continuous (expConvolution r w) :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_expConvolution hw r s).continuousAt
  have h2 : expConvolution r (dampedSolution r w) t
      = expConvolution r w t - r * expConvolution r (expConvolution r w) t := by
    have h3 : ∀ s, exp (-r * (t - s)) * dampedSolution r w s
        = exp (-r * (t - s)) * w s - r * (exp (-r * (t - s)) * expConvolution r w s) :=
      fun s => by
        rw [dampedSolution]
        ring
    simp only [expConvolution.eq_1 r (dampedSolution r w), h3]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul]
    rfl
  have h4 : ∫ s in 0..t, (-exp (-r * (t - s)) + (t - s) * (r * exp (-r * (t - s)))) * w s
      = -expConvolution r w t + r * (exp (-r * t) * (t * Φ t - Ψ t)) := by
    have h5 : ∀ s, (-exp (-r * (t - s)) + (t - s) * (r * exp (-r * (t - s)))) * w s
        = -(exp (-r * (t - s)) * w s)
          + r * exp (-r * t) * (t * (exp (r * s) * w s) - s * (exp (r * s) * w s)) := fun s => by
      have : exp (-r * (t - s)) = exp (-r * t) * exp (r * s) := by
        rw [← exp_add]
        ring_nf
      rw [this]
      ring
    simp only [h5]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      mul_assoc]
    rfl
  rw [h2, h1, shearIntegral, wienerIntegral, h4, sub_self, zero_mul, zero_mul]
  ring

/-! ### The random motion in the flow -/

namespace NoiseEnsemble

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ι : Type*}
  (E : NoiseEnsemble ι P) (C : RouseChain) (γ : ℝ) (ex ey : ℕ → ι)

/-- The `x` components of the random chain in the flow: a chain of Rouse that is driven by its
random forces and by `γ̇ ∫ y`. -/
noncomputable def shearedPosition (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  rouseSolution C (E.beadStart ex ω)
    (fun m s => E.beadPath ex ω m s
      + γ / C.noiseStrength * ∫ u in 0..s, E.beadPosition C ey m u ω) n t

private theorem noiseStrength_pos : 0 < C.noiseStrength :=
  sqrt_pos.2 (div_pos (mul_pos two_pos C.temperature_pos) C.friction_pos)

private theorem continuous_beadPosition (n : ℕ) (ω : Ω) :
    Continuous fun t => E.beadPosition C ey n t ω :=
  continuous_rouseSolution (E.continuous_beadPath ey ω) n

/-- **Every outcome solves the equations of motion in the shear flow.** -/
theorem isShearedRouseMotion (ω : Ω) :
    IsShearedRouseMotion C γ (E.beadPath ex ω) (E.beadPath ey ω)
      (fun n t => E.shearedPosition C γ ex ey n t ω) (fun n t => E.beadPosition C ey n t ω) := by
  set w : ℕ → ℝ → ℝ := fun m s => E.beadPath ex ω m s
    + γ / C.noiseStrength * ∫ u in 0..s, E.beadPosition C ey m u ω with hw
  have hwc : ∀ m, Continuous (w m) := fun m => by
    have h1 := E.continuous_beadPath ex ω m
    have h2 : Continuous fun s => ∫ u in 0..s, E.beadPosition C ey m u ω :=
      continuous_primitive
        (fun a b => (E.continuous_beadPosition C ey m ω).intervalIntegrable a b) 0
    fun_prop
  have hw0 : ∀ m, w m 0 = 0 := fun m => by simp [hw, E.beadPath_zero]
  have h : IsRouseMotion C w (fun n t => E.shearedPosition C γ ex ey n t ω) :=
    isRouseMotion_rouseSolution hwc hw0
  refine ⟨E.isRouseMotion C ey ω, h.continuousOn, fun n hn t ht => ?_⟩
  have hσ := (noiseStrength_pos C).ne'
  have h2 := h.eq n hn t ht
  simp only [hw] at h2
  rw [h2]
  field_simp
  ring

/-- The combination along the mode `p` of the integrals `∫₀ᵗ f dw_n` of the random forces. -/
noncomputable def modeIntegral (e : ℕ → ι) (f f' : ℝ → ℝ) (p : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ n ∈ range C.beads, pathMode C.beads p n * wienerIntegral f f' (E.beadPath e ω n) t

private theorem memLp_integral {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hf' : Continuous f') (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω => wienerIntegral f f' (path (E.force i) ω) t) 2 P :=
  memLp_wienerIntegral (E.isRandomForce i).brownian.toIsPreBrownianReal
    (E.isRandomForce i).continuous (E.isRandomForce i).start hf hf' ht

theorem memLp_modeIntegral {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hf' : Continuous f') (e : ℕ → ι) (p : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (E.modeIntegral C e f f' p t) 2 P :=
  memLp_finsetSum _ fun _ _ => (E.memLp_integral hf hf' _ ht).const_mul _

/-- The covariance of two such combinations of the same mode. -/
theorem integral_modeIntegral_mul [DecidableEq ι] {f f' g g' : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : Continuous f') (hg : ∀ s, HasDerivAt g (g' s) s)
    (hg' : Continuous g') (e e' : ℕ → ι) {p : ℕ} {t : ℝ} (ht : 0 ≤ t) (c : ℝ)
    (hc : ∀ n m, (if e n = e' m then (1 : ℝ) else 0) = if n = m then c else 0)
    (hp : p < C.beads) :
    ∫ ω, E.modeIntegral C e f f' p t ω * E.modeIntegral C e' g g' p t ω ∂P
      = c * ∫ s in 0..t, f s * g s := by
  have hint : ∀ n m, Integrable (fun ω =>
      (pathMode C.beads p n * wienerIntegral f f' (E.beadPath e ω n) t)
        * (pathMode C.beads p m * wienerIntegral g g' (E.beadPath e' ω m) t)) P :=
    fun n m => ((E.memLp_integral hf hf' _ ht).const_mul _).integrable_mul
      ((E.memLp_integral hg hg' _ ht).const_mul _)
  have hterm : ∀ n m, ∫ ω,
      (pathMode C.beads p n * wienerIntegral f f' (E.beadPath e ω n) t)
        * (pathMode C.beads p m * wienerIntegral g g' (E.beadPath e' ω m) t) ∂P
      = if n = m then c * (pathMode C.beads p n * pathMode C.beads p m)
          * ∫ s in 0..t, f s * g s else 0 := fun n m => by
    have h : ∫ ω, wienerIntegral f f' (E.beadPath e ω n) t
          * wienerIntegral g g' (E.beadPath e' ω m) t ∂P
        = (if e n = e' m then (1 : ℝ) else 0) * ∫ s in 0..t, f s * g s := by
      rw [ite_mul, one_mul, zero_mul]
      exact integral_wienerIntegral_mul_wienerIntegral
        (fun i => (E.isRandomForce i).brownian.toIsPreBrownianReal) E.independent
        (fun i => (E.isRandomForce i).continuous) (fun i => (E.isRandomForce i).start)
        hf hf' hg hg' ht (e n) (e' m)
    simp only [mul_mul_mul_comm (pathMode C.beads p n)]
    rw [MeasureTheory.integral_const_mul, h, hc]
    split_ifs
    · ring
    · rw [zero_mul, mul_zero]
  simp only [modeIntegral, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => hint n m]
  have h : ∀ n ∈ range C.beads, ∫ ω, ∑ m ∈ range C.beads,
      (pathMode C.beads p n * wienerIntegral f f' (E.beadPath e ω n) t)
        * (pathMode C.beads p m * wienerIntegral g g' (E.beadPath e' ω m) t) ∂P
      = c * (pathMode C.beads p n * pathMode C.beads p n) * ∫ s in 0..t, f s * g s := by
    intro n hn
    rw [integral_finsetSum _ fun m _ => hint n m,
      Finset.sum_congr rfl fun m _ => hterm n m, Finset.sum_ite_eq, ite_eq_left hn]
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_pathMode_mul_pathMode hp hp, ite_eq_left rfl, mul_one]

/-- Initial values that are independent of the random forces are uncorrelated with their
integrals. -/
theorem integral_start_mul_modeIntegral {f f' : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : Continuous f') (e : ℕ → ι) (p : ℕ) {t : ℝ}
    (ht : 0 ≤ t) {Y : (ι → ℝ) → ℝ} (hY : Measurable Y)
    (hYm : AEStronglyMeasurable (fun ω => Y fun i => E.start i ω) P) :
    ∫ ω, (Y fun i => E.start i ω) * E.modeIntegral C e f f' p t ω ∂P = 0 := by
  have := E.isProbabilityMeasure
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_measurable_wienerIntegral (Ω := Ω) hf hf' ht
  have hval : ∀ n ω, wienerIntegral f f' (E.beadPath e ω n) t
      = Φ fun s => E.force (e n) s ω := fun n ω =>
    hΦe (E.force (e n)) ω ((E.isRandomForce _).continuous ω) ((E.isRandomForce _).start ω)
  have hmean : ∫ ω, E.modeIntegral C e f f' p t ω ∂P = 0 := by
    unfold modeIntegral beadPath
    rw [integral_finsetSum _ fun n _ =>
      ((E.memLp_integral hf hf' _ ht).const_mul _).integrable one_le_two]
    exact Finset.sum_eq_zero fun n _ => by
      rw [MeasureTheory.integral_const_mul,
        integral_wienerIntegral (E.isRandomForce _).brownian.toIsPreBrownianReal
          (E.isRandomForce _).continuous (E.isRandomForce _).start hf hf' ht, mul_zero]
  refine E.integral_start_mul_eq_zero (Y := Y)
    (Z := fun g => ∑ n ∈ range C.beads, pathMode C.beads p n * Φ (g (e n))) hY (by fun_prop)
    (fun ω => ?_) hmean hYm (E.memLp_modeIntegral C hf hf' e p ht).aestronglyMeasurable
  simp only [modeIntegral, hval]

/-- The amplitude along the flow of the mode `p`:
`e^{-t/τ_p} (a_x(0) + γ̇ t a_y(0))` plus the damped integrals of both random forces. -/
theorem shearedAmplitude_eq {p : ℕ} (hp : p < C.beads) {t : ℝ} (ht : 0 ≤ t)
    (ω : Ω) :
    rouseAmplitude C p (fun n s => E.shearedPosition C γ ex ey n s ω) t
      = exp (-(C.relaxationRate p) * t)
          * (E.startAmplitude C ex p ω + γ * t * E.startAmplitude C ey p ω)
        + C.noiseStrength * (E.modeNoise C ex p t ω
          + γ * E.modeIntegral C ey (fun s => (t - s) * exp (-(C.relaxationRate p) * (t - s)))
            (fun s => -exp (-(C.relaxationRate p) * (t - s))
              + (t - s) * (C.relaxationRate p * exp (-(C.relaxationRate p) * (t - s)))) p t ω) := by
  have h := E.isShearedRouseMotion C γ ex ey ω
  set x : ℕ → ℝ → ℝ := fun n s => E.shearedPosition C γ ex ey n s ω with hx
  set y : ℕ → ℝ → ℝ := fun n s => E.beadPosition C ey n s ω with hy
  set r := C.relaxationRate p with hr
  have hyc : ∀ n, Continuous (y n) := fun n => E.continuous_beadPosition C ey n ω
  have hay : Continuous (rouseAmplitude C p y) := continuous_rouseAmplitude hyc p
  have hwx := continuous_rouseAmplitude (C := C) (E.continuous_beadPath ex ω) p
  -- the sheared chain is a chain of Rouse with a modified random force
  have hσ := (noiseStrength_pos C).ne'
  have hm : IsRouseMotion C (fun n s => E.beadPath ex ω n s
      + γ / C.noiseStrength * ∫ u in 0..s, y n u) x := by
    refine ⟨h.continuousOn, fun n hn s hs => ?_⟩
    rw [h.eq n hn s hs]
    field_simp
    ring
  have hforce : ∀ s, C.noiseStrength * rouseAmplitude C p (fun n s => E.beadPath ex ω n s
        + γ / C.noiseStrength * ∫ u in 0..s, y n u) s
      = C.noiseStrength * rouseAmplitude C p (E.beadPath ex ω) s
        + γ * ∫ u in 0..s, rouseAmplitude C p y u := fun s => by
    have h1 : ∫ u in 0..s, rouseAmplitude C p y u
        = ∑ n ∈ range C.beads, pathMode C.beads p n * ∫ u in 0..s, y n u := by
      unfold rouseAmplitude pathAmplitude
      refine (intervalIntegral.integral_finsetSum fun n _ => ?_).trans
        (Finset.sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _)
      exact ((hyc n).const_mul _).intervalIntegrable _ _
    rw [h1]
    simp only [rouseAmplitude, pathAmplitude, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by
      field_simp
  set G : ℝ → ℝ := fun s => ∫ u in 0..s, rouseAmplitude C p y u with hG
  have hGc : Continuous G :=
    continuous_primitive (fun a b => hay.intervalIntegrable a b) 0
  have hsol : rouseAmplitude C p x t = dampedSolution r
      (fun s => (E.startAmplitude C ex p ω
        + C.noiseStrength * rouseAmplitude C p (E.beadPath ex ω) s) + γ * G s) t := by
    have hx0 : rouseAmplitude C p x 0 = E.startAmplitude C ex p ω := by
      unfold rouseAmplitude startAmplitude pathAmplitude
      refine Finset.sum_congr rfl fun n hn => ?_
      have hw0 : ∀ m, E.beadPath ex ω m 0
          + γ / C.noiseStrength * ∫ u in 0..(0 : ℝ), E.beadPosition C ey m u ω = 0 := fun m => by
        simp [E.beadPath_zero]
      simp only [hx, shearedPosition]
      rw [rouseSolution_zero hw0 (Finset.mem_range.1 hn)]
    refine eq_dampedSolution_of_isSolution (v := rouseAmplitude C p x) (by fun_prop)
      (continuousOn_finsetSum _ fun n hn =>
        continuousOn_const.mul (h.continuousOn n (Finset.mem_range.1 hn))) (fun s hs => ?_) ht
    rw [hm.amplitude_eq p hs, hforce, hx0, hr]
    ring
  -- linearity
  have hlin : ∀ g₁ g₂ : ℝ → ℝ, Continuous g₁ → Continuous g₂ →
      dampedSolution r (fun s => g₁ s + γ * g₂ s) t
        = dampedSolution r g₁ t + γ * dampedSolution r g₂ t := by
    intro g₁ g₂ h₁ h₂
    have h3 : ∀ s, exp (-r * (t - s)) * (g₁ s + γ * g₂ s)
        = exp (-r * (t - s)) * g₁ s + γ * (exp (-r * (t - s)) * g₂ s) := fun s => by ring
    simp only [dampedSolution, expConvolution, h3]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul]
    ring
  have h1 : dampedSolution r (fun s => E.startAmplitude C ex p ω
        + C.noiseStrength * rouseAmplitude C p (E.beadPath ex ω) s) t
      = exp (-r * t) * E.startAmplitude C ex p ω
        + C.noiseStrength * E.modeNoise C ex p t ω :=
    dampedSolution_add_sum (S := range C.beads) r (E.startAmplitude C ex p ω) C.noiseStrength
      (pathMode C.beads p) (E.continuous_beadPath ex ω) t
  -- the response to `∫ a_y`
  have h2 : dampedSolution r G t = expConvolution r (rouseAmplitude C p y) t := by
    have hc : Continuous (expConvolution r (rouseAmplitude C p y)) :=
      continuous_iff_continuousAt.2 fun s => (hasDerivAt_expConvolution hay r s).continuousAt
    refine (eq_dampedSolution_of_isSolution hGc hc.continuousOn (fun s _ => ?_) ht).symm
    have hd : ∫ u in 0..s, dampedSolution r (rouseAmplitude C p y) u
        = expConvolution r (rouseAmplitude C p y) s := by
      rw [integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_expConvolution hay r u)
        ((continuous_dampedSolution hay r).intervalIntegrable _ _)]
      simp [expConvolution]
    have hi : ∫ u in 0..s, dampedSolution r (rouseAmplitude C p y) u
        = G s - r * ∫ u in 0..s, expConvolution r (rouseAmplitude C p y) u := by
      simp only [dampedSolution]
      rw [intervalIntegral.integral_sub (hay.intervalIntegrable _ _)
        ((hc.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul]
    rw [← hd, hi]
  have hay_eq : rouseAmplitude C p y = fun s => E.startAmplitude C ey p ω * exp (-r * s)
      + C.noiseStrength * ∑ n ∈ range C.beads,
        pathMode C.beads p n * dampedSolution r (E.beadPath ey ω n) s := by
    funext s
    have h3 := E.rouseAmplitude_rouseSolution_eq C ey hp s ω
    simp only [modeNoise, noiseIntegral_eq, ← hr] at h3
    rw [mul_comm (E.startAmplitude C ey p ω)]
    exact h3
  have h3 : expConvolution r (rouseAmplitude C p y) t
      = exp (-r * t) * (t * E.startAmplitude C ey p ω)
        + C.noiseStrength * E.modeIntegral C ey (fun s => (t - s) * exp (-r * (t - s)))
          (fun s => -exp (-r * (t - s)) + (t - s) * (r * exp (-r * (t - s)))) p t ω := by
    have hd : ∀ n, Continuous (dampedSolution r (E.beadPath ey ω n)) := fun n =>
      continuous_dampedSolution (E.continuous_beadPath ey ω n) r
    have h4 : ∀ s, exp (-r * (t - s)) * rouseAmplitude C p y s
        = E.startAmplitude C ey p ω * exp (-r * t)
          + C.noiseStrength * ∑ n ∈ range C.beads, pathMode C.beads p n
            * (exp (-r * (t - s)) * dampedSolution r (E.beadPath ey ω n) s) := fun s => by
      have h5 : exp (-r * (t - s)) * exp (-r * s) = exp (-r * t) := by
        rw [← exp_add]
        ring_nf
      have h6 : ∑ n ∈ range C.beads, pathMode C.beads p n
            * (exp (-r * (t - s)) * dampedSolution r (E.beadPath ey ω n) s)
          = exp (-r * (t - s)) * ∑ n ∈ range C.beads,
            pathMode C.beads p n * dampedSolution r (E.beadPath ey ω n) s := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [hay_eq, h6, ← h5]
      ring
    have hint : ∀ n ∈ range C.beads, IntervalIntegrable (fun s => pathMode C.beads p n
        * (exp (-r * (t - s)) * dampedSolution r (E.beadPath ey ω n) s)) volume 0 t := fun n _ =>
      Continuous.intervalIntegrable (by have := hd n; fun_prop) _ _
    have h7 : ∀ n, ∫ s in 0..t, exp (-r * (t - s)) * dampedSolution r (E.beadPath ey ω n) s
        = shearIntegral r (E.beadPath ey ω n) t := fun n =>
      expConvolution_dampedSolution (E.continuous_beadPath ey ω n) r t
    have hi2 : IntervalIntegrable (fun s => C.noiseStrength * ∑ n ∈ range C.beads,
        pathMode C.beads p n * (exp (-r * (t - s)) * dampedSolution r (E.beadPath ey ω n) s))
        volume 0 t :=
      Continuous.intervalIntegrable (continuous_const.mul
        (continuous_finsetSum _ fun n _ => by have := hd n; fun_prop)) _ _
    rw [expConvolution]
    simp only [h4]
    rw [intervalIntegral.integral_add intervalIntegrable_const hi2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum hint]
    simp only [intervalIntegral.integral_const_mul, h7, sub_zero, smul_eq_mul]
    rw [show t * (E.startAmplitude C ey p ω * exp (-r * t))
      = exp (-r * t) * (t * E.startAmplitude C ey p ω) by ring]
    rfl
  rw [hsol, hlin _ _ (by fun_prop) hGc, h1, h2, h3]
  ring

end NoiseEnsemble

end PhysicsMath.SoftMatter.PolymerDynamics

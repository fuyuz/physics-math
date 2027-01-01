module

public import Mathlib.Probability.Independence.InfinitePi
public import PhysicsMath.Mathematics.WienerCovariance
public import PhysicsMath.SoftMatter.PolymerDynamics.RouseModes
public import PhysicsMath.StatisticalMechanics.BrownianMotion.Solution

/-!
# The random motion of the chain of Rouse

Independent random forces on the beads and random initial positions that are independent of them.
The amplitude of the mode `p` is then `e^{-t/τ_p} a_p(0) + √(2T/ζ) Z_p(t)`, where `Z_p` is the
combination of the integrals `∫ e^{-(t-s)/τ_p} dw_n` of the random forces on the beads along the
mode. Because the modes are orthonormal, the `Z_p` of different modes are uncorrelated: the noise
of the modes is independent noise again, as far as means and variances go.

## Physical assumptions
- The model of Rouse (`RouseModes.lean`).
- **The random forces** on different beads are independent, and their integrals are Brownian
  motions (`IsRandomForce` of `BrownianMotion/Postulates.lean`).
- The initial positions are independent of the random forces.

## Main definitions
- `NoiseEnsemble ι P`: independent random forces and independent initial data, indexed by `ι`
- `NoiseEnsemble.beadAmplitude`: the amplitude of a mode of the random motion

## Main results
- `rouseAmplitude_rouseSolution_eq`: the amplitudes of the random motion
- `integral_modeNoise_mul_modeNoise`: **the noise of different modes is uncorrelated**

## References
- M. Doi, S. F. Edwards, *The Theory of Polymer Dynamics* (Oxford, 1986)
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Set Finset PhysicsMath.Mathematics intervalIntegral
open PhysicsMath.StatisticalMechanics.BrownianMotion
open scoped NNReal

namespace PhysicsMath.SoftMatter.PolymerDynamics

/-- **Independent random forces and independent initial data**: a random force for every index
`i`, all independent of each other and of the initial values. -/
structure NoiseEnsemble {Ω : Type*} {mΩ : MeasurableSpace Ω} (ι : Type*) (P : Measure Ω) where
  /-- The integral of the `i`-th random force, divided by its strength. -/
  force : ι → ℝ≥0 → Ω → ℝ
  /-- The initial value number `i`. -/
  start : ι → Ω → ℝ
  isRandomForce : ∀ i, IsRandomForce (force i) P
  /-- The random forces are independent of each other. -/
  independent : iIndepFun (fun i ω t => force i t ω) P
  aemeasurable_start : ∀ i, AEMeasurable (start i) P
  /-- The initial values are independent of the whole history of the random forces. -/
  indep_start : IndepFun (fun ω i => start i ω) (fun ω i t => force i t ω) P

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ι : Type*}

/-- The kernel `e^{-r(t-s)}` of the random part of a mode. -/
private theorem hasDerivAt_decayKernel (r t s : ℝ) :
    HasDerivAt (fun s => exp (-r * (t - s))) (r * exp (-r * (t - s))) s := by
  refine ((((hasDerivAt_id' s).const_sub t).const_mul (-r)).exp).congr_deriv ?_
  ring

private theorem integral_exp_const_mul_sub (c t : ℝ) (hc : c ≠ 0) :
    ∫ s in 0..t, exp (-c * (t - s)) = (1 - exp (-c * t)) / c := by
  have h : ∀ s, HasDerivAt (fun s => exp (-c * (t - s)) / c) (exp (-c * (t - s))) s := fun s => by
    refine ((hasDerivAt_decayKernel c t s).div_const c).congr_deriv ?_
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    (Continuous.intervalIntegrable (by fun_prop) _ _), sub_self, mul_zero, exp_zero, sub_zero]
  ring

/-- `∫₀ᵗ e^{-r(t-s)} e^{-r(t-s)} ds = (1 - e^{-2rt})/(2r)`. -/
theorem integral_decayKernel_sq {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    ∫ s in 0..t, exp (-r * (t - s)) * exp (-r * (t - s))
      = (1 - exp (-(2 * r) * t)) / (2 * r) := by
  rw [← integral_exp_const_mul_sub _ _ (mul_ne_zero two_ne_zero hr)]
  exact integral_congr fun s _ => by
    simp only [← exp_add]
    ring_nf

/-- The solution of the equation of a mode: the initial value decays, and the random force adds its
damped integrals. -/
theorem dampedSolution_add_sum {S : Finset ℕ} (r c σ : ℝ) (a : ℕ → ℝ) {w : ℕ → ℝ → ℝ}
    (hw : ∀ n, Continuous (w n)) (t : ℝ) :
    dampedSolution r (fun s => c + σ * ∑ n ∈ S, a n * w n s) t
      = exp (-r * t) * c + σ * ∑ n ∈ S, a n * noiseIntegral r (w n) t := by
  have hlin : expConvolution r (fun s => c + σ * ∑ n ∈ S, a n * w n s) t
      = c * (∫ s in 0..t, exp (-r * (t - s)))
        + σ * ∑ n ∈ S, a n * expConvolution r (w n) t := by
    have h1 : ∀ s, exp (-r * (t - s)) * (c + σ * ∑ n ∈ S, a n * w n s)
        = c * exp (-r * (t - s))
          + σ * ∑ n ∈ S, a n * (exp (-r * (t - s)) * w n s) := fun s => by
      rw [mul_add, mul_comm _ c, mul_left_comm, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun n _ => by ring
    have h2 : ∀ n ∈ S, IntervalIntegrable
        (fun s => a n * (exp (-r * (t - s)) * w n s)) volume 0 t := fun n _ =>
      Continuous.intervalIntegrable (by have := hw n; fun_prop) _ _
    simp only [expConvolution, h1]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by
        exact continuous_const.mul (continuous_finsetSum _ fun n _ => by
          have := hw n; fun_prop)) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum h2]
    simp only [intervalIntegral.integral_const_mul]
  have hexp : c - r * (c * ∫ s in 0..t, exp (-r * (t - s))) = exp (-r * t) * c := by
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · rw [integral_exp_const_mul_sub r t hr]
      field_simp
      ring
  have hsum : ∑ n ∈ S, a n * noiseIntegral r (w n) t
      = (∑ n ∈ S, a n * w n t) - r * ∑ n ∈ S, a n * expConvolution r (w n) t := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by
      rw [noiseIntegral_eq, dampedSolution]
      ring
  rw [dampedSolution, hlin, hsum, ← hexp]
  ring

namespace NoiseEnsemble

variable (E : NoiseEnsemble ι P)

include E in
theorem isProbabilityMeasure : IsProbabilityMeasure P :=
  E.independent.isProbabilityMeasure

theorem continuous_path (i : ι) (ω : Ω) : Continuous (path (E.force i) ω) :=
  Mathematics.continuous_path ((E.isRandomForce i).continuous ω)

theorem path_zero (i : ι) (ω : Ω) : path (E.force i) ω 0 = 0 := by
  simp [path, (E.isRandomForce i).start]

private theorem isPreBrownianReal (i : ι) : IsPreBrownianReal (E.force i) P :=
  (E.isRandomForce i).brownian.toIsPreBrownianReal

theorem memLp_noiseIntegral (i : ι) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω => noiseIntegral r (path (E.force i) ω) t) 2 P :=
  memLp_wienerIntegral (E.isPreBrownianReal i) (E.isRandomForce i).continuous
    (E.isRandomForce i).start (hasDerivAt_decayKernel r t) (by fun_prop) ht

theorem integral_noiseIntegral (i : ι) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, noiseIntegral r (path (E.force i) ω) t ∂P = 0 :=
  integral_wienerIntegral (E.isPreBrownianReal i) (E.isRandomForce i).continuous
    (E.isRandomForce i).start (hasDerivAt_decayKernel r t) (by fun_prop) ht

theorem integral_noiseIntegral_mul [DecidableEq ι] (i j : ι) (r r' : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, noiseIntegral r (path (E.force i) ω) t * noiseIntegral r' (path (E.force j) ω) t ∂P
      = if i = j then ∫ s in 0..t, exp (-r * (t - s)) * exp (-r' * (t - s)) else 0 :=
  integral_wienerIntegral_mul_wienerIntegral E.isPreBrownianReal E.independent
    (fun i => (E.isRandomForce i).continuous) (fun i => (E.isRandomForce i).start)
    (hasDerivAt_decayKernel r t) (by fun_prop) (hasDerivAt_decayKernel r' t) (by fun_prop) ht i j

/-- A square integrable function of the initial values is uncorrelated with the noise. -/
theorem integral_start_mul_eq_zero {Y : (ι → ℝ) → ℝ} {Z : (ι → ℝ≥0 → ℝ) → ℝ}
    (hY : Measurable Y) (hZ : Measurable Z) {N : Ω → ℝ} (hN : ∀ ω, N ω = Z fun i t =>
      E.force i t ω) (hmean : ∫ ω, N ω ∂P = 0)
    (hYm : AEStronglyMeasurable (fun ω => Y fun i => E.start i ω) P)
    (hNm : AEStronglyMeasurable N P) :
    ∫ ω, (Y fun i => E.start i ω) * N ω ∂P = 0 := by
  have h : IndepFun (fun ω => Y fun i => E.start i ω) N P :=
    (E.indep_start.comp hY hZ).congr (ae_of_all _ fun _ => rfl) (ae_of_all _ fun ω => (hN ω).symm)
  rw [h.integral_fun_mul_eq_mul_integral hYm hNm, hmean, mul_zero]

/-! ### The modes -/

variable (C : RouseChain) (e : ℕ → ι)

/-- The random initial positions of the beads; bead `n` uses the index `e n`. -/
def beadStart (ω : Ω) (n : ℕ) : ℝ := E.start (e n) ω

/-- The paths of the random forces on the beads. -/
def beadPath (ω : Ω) (n : ℕ) (t : ℝ) : ℝ := path (E.force (e n)) ω t

theorem continuous_beadPath (ω : Ω) (n : ℕ) : Continuous (E.beadPath e ω n) :=
  E.continuous_path _ ω

theorem beadPath_zero (ω : Ω) (n : ℕ) : E.beadPath e ω n 0 = 0 :=
  E.path_zero _ ω

/-- The positions of the beads of the random chain. -/
noncomputable def beadPosition (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  rouseSolution C (E.beadStart e ω) (E.beadPath e ω) n t

/-- **Every outcome solves the equations of motion of the chain.** -/
theorem isRouseMotion (ω : Ω) :
    IsRouseMotion C (E.beadPath e ω) (fun n t => E.beadPosition C e n t ω) :=
  isRouseMotion_rouseSolution (E.continuous_beadPath e ω) (E.beadPath_zero e ω)

/-- The amplitude of the mode `p` at time `t`. -/
noncomputable def beadAmplitude (p : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  rouseAmplitude C p (fun n t => E.beadPosition C e n t ω) t

/-- The amplitude of the mode `p` of the initial positions. -/
noncomputable def startAmplitude (p : ℕ) (ω : Ω) : ℝ :=
  pathAmplitude C.beads p (E.beadStart e ω)

/-- The noise of the mode `p`: the damped integrals of the random forces on the beads, projected on
the mode. -/
noncomputable def modeNoise (p : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ n ∈ range C.beads,
    pathMode C.beads p n * noiseIntegral (C.relaxationRate p) (E.beadPath e ω n) t

/-- **The amplitudes of the random motion**:
`a_p(t) = e^{-t/τ_p} a_p(0) + √(2T/ζ) Z_p(t)`. -/
theorem rouseAmplitude_rouseSolution_eq {p : ℕ} (hp : p < C.beads) (t : ℝ) (ω : Ω) :
    E.beadAmplitude C e p t ω = exp (-(C.relaxationRate p) * t) * E.startAmplitude C e p ω
      + C.noiseStrength * E.modeNoise C e p t ω := by
  unfold beadAmplitude beadPosition
  rw [rouseAmplitude_rouseSolution hp]
  exact dampedSolution_add_sum (S := range C.beads) (C.relaxationRate p) (E.startAmplitude C e p ω)
    C.noiseStrength (pathMode C.beads p) (E.continuous_beadPath e ω) t

theorem memLp_modeNoise (p : ℕ) {t : ℝ} (ht : 0 ≤ t) : MemLp (E.modeNoise C e p t) 2 P :=
  memLp_finsetSum _ fun _ _ => (E.memLp_noiseIntegral _ _ ht).const_mul _

theorem integral_modeNoise (p : ℕ) {t : ℝ} (ht : 0 ≤ t) : ∫ ω, E.modeNoise C e p t ω ∂P = 0 := by
  have := E.isProbabilityMeasure
  unfold modeNoise beadPath
  rw [integral_finsetSum _ fun n _ =>
    ((E.memLp_noiseIntegral _ _ ht).const_mul _).integrable one_le_two]
  exact Finset.sum_eq_zero fun n _ => by
    rw [MeasureTheory.integral_const_mul, E.integral_noiseIntegral _ _ ht, mul_zero]

/-- **The noise of the modes**: `E[Z_p Z_q] = δ_pq (1 - e^{-2t/τ_p}) τ_p / 2` for `p ≠ 0`, stated as
the integral of the squared kernel. -/
theorem integral_modeNoise_mul_modeNoise (he : Function.Injective e) {p q : ℕ} (hp : p < C.beads)
    (hq : q < C.beads) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, E.modeNoise C e p t ω * E.modeNoise C e q t ω ∂P
      = if p = q then ∫ s in 0..t, exp (-(C.relaxationRate p) * (t - s))
          * exp (-(C.relaxationRate p) * (t - s)) else 0 := by
  classical
  set I : ℝ := ∫ s in 0..t, exp (-(C.relaxationRate p) * (t - s))
    * exp (-(C.relaxationRate q) * (t - s)) with hI
  have hint : ∀ n m, Integrable (fun ω =>
      (pathMode C.beads p n * noiseIntegral (C.relaxationRate p) (E.beadPath e ω n) t)
        * (pathMode C.beads q m * noiseIntegral (C.relaxationRate q) (E.beadPath e ω m) t)) P :=
    fun n m => ((E.memLp_noiseIntegral _ _ ht).const_mul _).integrable_mul
      ((E.memLp_noiseIntegral _ _ ht).const_mul _)
  have hterm : ∀ n m, ∫ ω,
      (pathMode C.beads p n * noiseIntegral (C.relaxationRate p) (E.beadPath e ω n) t)
        * (pathMode C.beads q m * noiseIntegral (C.relaxationRate q) (E.beadPath e ω m) t) ∂P
      = if n = m then pathMode C.beads p n * pathMode C.beads q m * I else 0 := fun n m => by
    have h : ∫ ω, noiseIntegral (C.relaxationRate p) (E.beadPath e ω n) t
        * noiseIntegral (C.relaxationRate q) (E.beadPath e ω m) t ∂P = if n = m then I else 0 := by
      refine (E.integral_noiseIntegral_mul (e n) (e m) _ _ ht).trans ?_
      simp only [he.eq_iff, hI]
    simp only [mul_mul_mul_comm (pathMode C.beads p n)]
    rw [MeasureTheory.integral_const_mul, h, mul_ite, mul_zero]
  have h : ∫ ω, E.modeNoise C e p t ω * E.modeNoise C e q t ω ∂P
      = (∑ n ∈ range C.beads, pathMode C.beads p n * pathMode C.beads q n) * I := by
    simp only [modeNoise, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => hint n m,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [integral_finsetSum _ fun m _ => hint n m,
      Finset.sum_congr rfl fun m _ => hterm n m, Finset.sum_ite_eq, ite_eq_left hn]
  rw [h, sum_pathMode_mul_pathMode hp hq]
  split_ifs with hpq
  · rw [one_mul, hI, hpq]
  · rw [zero_mul]

/-- The initial amplitudes are uncorrelated with the noise. -/
theorem integral_startAmplitude_mul_modeNoise (p q : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hm : AEStronglyMeasurable (E.startAmplitude C e p) P) :
    ∫ ω, E.startAmplitude C e p ω * E.modeNoise C e q t ω ∂P = 0 := by
  obtain ⟨Φ, hΦ, hΦe⟩ : ∃ Φ : ℕ → (ℝ≥0 → ℝ) → ℝ, (∀ n, Measurable (Φ n)) ∧
      ∀ n ω, noiseIntegral (C.relaxationRate q) (E.beadPath e ω n) t
        = Φ n (fun s => E.force (e n) s ω) := by
    obtain ⟨Φ, hΦ, hΦe⟩ := exists_measurable_wienerIntegral (Ω := Ω)
      (hasDerivAt_decayKernel (C.relaxationRate q) t) (by fun_prop) ht
    exact ⟨fun _ => Φ, fun _ => hΦ, fun n ω =>
      hΦe (E.force (e n)) ω ((E.isRandomForce _).continuous ω) ((E.isRandomForce _).start ω)⟩
  refine E.integral_start_mul_eq_zero
    (Y := fun y => pathAmplitude C.beads p fun n => y (e n))
    (Z := fun f => ∑ n ∈ range C.beads, pathMode C.beads q n * Φ n (f (e n))) ?_ ?_
    (fun ω => ?_) (E.integral_modeNoise C e q ht) hm
    (E.memLp_modeNoise C e q ht).aestronglyMeasurable
  · unfold pathAmplitude
    fun_prop
  · fun_prop
  · simp only [modeNoise, hΦe]

/-! ### Second moments -/

variable {C e}

theorem memLp_beadAmplitude {p : ℕ} (hp : p < C.beads) {t : ℝ} (ht : 0 ≤ t)
    (hm : MemLp (E.startAmplitude C e p) 2 P) : MemLp (E.beadAmplitude C e p t) 2 P := by
  have h : E.beadAmplitude C e p t = fun ω =>
      exp (-(C.relaxationRate p) * t) * E.startAmplitude C e p ω
        + C.noiseStrength * E.modeNoise C e p t ω :=
    funext fun ω => E.rouseAmplitude_rouseSolution_eq C e hp t ω
  rw [h]
  exact (hm.const_mul _).add ((E.memLp_modeNoise C e p ht).const_mul _)

/-- `E[a_p(0) a_q(t)] = e^{-t/τ_q} E[a_p(0) a_q(0)]`. -/
theorem integral_startAmplitude_mul_beadAmplitude {p q : ℕ} (hq : q < C.beads) {t : ℝ}
    (ht : 0 ≤ t) (hmp : MemLp (E.startAmplitude C e p) 2 P)
    (hmq : MemLp (E.startAmplitude C e q) 2 P) :
    ∫ ω, E.startAmplitude C e p ω * E.beadAmplitude C e q t ω ∂P
      = exp (-(C.relaxationRate q) * t)
        * ∫ ω, E.startAmplitude C e p ω * E.startAmplitude C e q ω ∂P := by
  have h : ∀ ω, E.startAmplitude C e p ω * E.beadAmplitude C e q t ω
      = exp (-(C.relaxationRate q) * t) * (E.startAmplitude C e p ω * E.startAmplitude C e q ω)
        + C.noiseStrength * (E.startAmplitude C e p ω * E.modeNoise C e q t ω) := fun ω => by
    rw [beadAmplitude, ← beadAmplitude, E.rouseAmplitude_rouseSolution_eq C e hq]
    ring
  have h1 : Integrable (fun ω => E.startAmplitude C e p ω * E.startAmplitude C e q ω) P :=
    hmp.integrable_mul hmq
  have h2 : Integrable (fun ω => E.startAmplitude C e p ω * E.modeNoise C e q t ω) P :=
    hmp.integrable_mul (E.memLp_modeNoise C e q ht)
  rw [integral_congr_ae (ae_of_all _ h), MeasureTheory.integral_add (h1.const_mul _)
    (h2.const_mul _), MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    E.integral_startAmplitude_mul_modeNoise C e p q ht hmp.aestronglyMeasurable, mul_zero, add_zero]

/-- **The second moments of the amplitudes**: the initial correlations decay, and the noise adds to
each mode its own variance. -/
theorem integral_beadAmplitude_mul_beadAmplitude (he : Function.Injective e) {p q : ℕ}
    (hp : p < C.beads) (hq : q < C.beads) {t : ℝ} (ht : 0 ≤ t)
    (hmp : MemLp (E.startAmplitude C e p) 2 P) (hmq : MemLp (E.startAmplitude C e q) 2 P) :
    ∫ ω, E.beadAmplitude C e p t ω * E.beadAmplitude C e q t ω ∂P
      = exp (-(C.relaxationRate p) * t) * exp (-(C.relaxationRate q) * t)
          * (∫ ω, E.startAmplitude C e p ω * E.startAmplitude C e q ω ∂P)
        + if p = q then C.noiseStrength ^ 2 * ∫ s in 0..t,
            exp (-(C.relaxationRate p) * (t - s)) * exp (-(C.relaxationRate p) * (t - s))
          else 0 := by
  have h : ∀ ω, E.beadAmplitude C e p t ω * E.beadAmplitude C e q t ω
      = exp (-(C.relaxationRate p) * t) * exp (-(C.relaxationRate q) * t)
          * (E.startAmplitude C e p ω * E.startAmplitude C e q ω)
        + (exp (-(C.relaxationRate p) * t) * C.noiseStrength)
          * (E.startAmplitude C e p ω * E.modeNoise C e q t ω)
        + (exp (-(C.relaxationRate q) * t) * C.noiseStrength)
          * (E.startAmplitude C e q ω * E.modeNoise C e p t ω)
        + C.noiseStrength ^ 2 * (E.modeNoise C e p t ω * E.modeNoise C e q t ω) := fun ω => by
    rw [E.rouseAmplitude_rouseSolution_eq C e hp, E.rouseAmplitude_rouseSolution_eq C e hq]
    ring
  have h1 : Integrable (fun ω => exp (-(C.relaxationRate p) * t)
      * exp (-(C.relaxationRate q) * t)
      * (E.startAmplitude C e p ω * E.startAmplitude C e q ω)) P :=
    (hmp.integrable_mul hmq).const_mul _
  have h2 : Integrable (fun ω => (exp (-(C.relaxationRate p) * t) * C.noiseStrength)
      * (E.startAmplitude C e p ω * E.modeNoise C e q t ω)) P :=
    (hmp.integrable_mul (E.memLp_modeNoise C e q ht)).const_mul _
  have h3 : Integrable (fun ω => (exp (-(C.relaxationRate q) * t) * C.noiseStrength)
      * (E.startAmplitude C e q ω * E.modeNoise C e p t ω)) P :=
    (hmq.integrable_mul (E.memLp_modeNoise C e p ht)).const_mul _
  have h4 : Integrable (fun ω => C.noiseStrength ^ 2
      * (E.modeNoise C e p t ω * E.modeNoise C e q t ω)) P :=
    ((E.memLp_modeNoise C e p ht).integrable_mul (E.memLp_modeNoise C e q ht)).const_mul _
  have h12 := h1.add h2
  have h123 := h12.add h3
  rw [integral_congr_ae (ae_of_all _ h), MeasureTheory.integral_add (by exact h123) h4,
    MeasureTheory.integral_add (by exact h12) h3, MeasureTheory.integral_add h1 h2]
  simp only [MeasureTheory.integral_const_mul]
  rw [E.integral_startAmplitude_mul_modeNoise C e p q ht hmp.aestronglyMeasurable,
    E.integral_startAmplitude_mul_modeNoise C e q p ht hmq.aestronglyMeasurable,
    E.integral_modeNoise_mul_modeNoise C e he hp hq ht, mul_zero, mul_zero, add_zero, add_zero,
    mul_ite, mul_zero]

end NoiseEnsemble

end PhysicsMath.SoftMatter.PolymerDynamics

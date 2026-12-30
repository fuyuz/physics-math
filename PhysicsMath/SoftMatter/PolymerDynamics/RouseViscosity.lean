module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import PhysicsMath.SoftMatter.PolymerDynamics.RouseMotion

/-!
# The viscosity of the chain of Rouse

In a shear flow `v_x = γ̇ y` the beads are carried along:
`dx = -(k/ζ) L x dt + γ̇ y dt + √(2T/ζ) dw_x`, while `y` moves as at rest. For long times the
second moments of a mode tend to `⟨xy⟩ = γ̇ τT/(2kλ)` and `⟨x²⟩ - ⟨y²⟩ = γ̇² τ² T/(2kλ)`, from
every initial state. With the stress of the polymers as the sum over the springs, the shear stress
tends to `γ̇ η` with `η = ν T ∑_p τ_p/2 = ν ζ b² (N² - 1)/36` for `ν` chains per volume: the
viscosity is proportional to the length of the chain. The first difference of the normal stresses
is positive.

## Physical assumptions
- The model of Rouse with independent random forces (`RouseModes.lean`, `RouseStatistics.lean`)
  in a flow that the chains do not disturb (**an input**).
- **The stress of the polymers** (an input, after Kramers and Kirkwood):
  `σ_αβ = ν k ∑_bonds ⟨Δ_α Δ_β⟩` for `ν` chains per volume, up to an isotropic part, which does
  not enter `σ_xy` and `σ_xx - σ_yy`. The stress of the solvent is not included.

## Main definitions
- `IsShearedRouseMotion`: the equations of motion in the flow
- `NoiseEnsemble.shearedPosition`: the random motion along the flow
- `polymerStressXY`, `polymerNormalStress`

## Main results
- `tendsto_shear_xy`, `tendsto_shear_normal`: the second moments of a mode
- `tendsto_polymerStressXY`: **the viscosity** `η = ν ζ b² (N² - 1)/36`
- `tendsto_polymerNormalStress`: the first normal stress difference, which is positive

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

/-- The kernel `(t-s) e^{-r(t-s)}`, with which the noise across the flow acts along it. -/
private theorem hasDerivAt_shearKernel (r t s : ℝ) :
    HasDerivAt (fun s => (t - s) * exp (-r * (t - s)))
      (-exp (-r * (t - s)) + (t - s) * (r * exp (-r * (t - s)))) s := by
  have h1 := (hasDerivAt_id' s).const_sub t
  refine (h1.fun_mul (h1.const_mul (-r)).exp).congr_deriv ?_
  ring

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

/-- `∫₀ᵗ (t-s) e^{-r(t-s)} e^{-r(t-s)} ds → 1/(4r²)`. -/
private theorem tendsto_integral_shear_mul {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t => ∫ s in 0..t, ((t - s) * exp (-r * (t - s))) * exp (-r * (t - s))) atTop
      (𝓝 (1 / (4 * r ^ 2))) := by
  have h : ∀ t : ℝ, ∫ s in 0..t, ((t - s) * exp (-r * (t - s))) * exp (-r * (t - s))
      = (1 - exp (-(2 * r * t)) - 2 * r * (t ^ 1 * exp (-(2 * r * t)))) / (4 * r ^ 2) := by
    intro t
    have hd : ∀ s, HasDerivAt (fun s => exp (-(2 * r * (t - s))) * (1 + 2 * r * (t - s))
        / (4 * r ^ 2)) (((t - s) * exp (-r * (t - s))) * exp (-r * (t - s))) s := fun s => by
      have h1 := (hasDerivAt_id' s).const_sub t
      refine ((((h1.const_mul (2 * r)).fun_neg.exp).fun_mul
        ((h1.const_mul (2 * r)).const_add 1)).div_const _).congr_deriv ?_
      have : exp (-(2 * r * (t - s))) = exp (-r * (t - s)) * exp (-r * (t - s)) := by
        rw [← exp_add]
        ring_nf
      rw [this]
      field_simp
      ring
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (Continuous.intervalIntegrable (by fun_prop) _ _), sub_self, mul_zero, neg_zero, exp_zero,
      add_zero, mul_one, sub_zero]
    ring
  have h0 : ∀ n : ℕ, Tendsto (fun t => t ^ n * exp (-(2 * r * t))) atTop (𝓝 0) := fun n => by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n (2 * r) (by positivity)
    simpa only [rpow_natCast, neg_mul] using h
  have h00 : Tendsto (fun t => exp (-(2 * r * t))) atTop (𝓝 0) := by simpa using h0 0
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h00).sub ((h0 1).const_mul (2 * r))
  rw [mul_zero, sub_zero, sub_zero] at h1
  exact (h1.div_const (4 * r ^ 2)).congr fun t => (h t).symm

/-- `∫₀ᵗ (t-s)² e^{-2r(t-s)} ds → 1/(4r³)`. -/
private theorem tendsto_integral_shear_sq {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t => ∫ s in 0..t,
        ((t - s) * exp (-r * (t - s))) * ((t - s) * exp (-r * (t - s)))) atTop
      (𝓝 (1 / (4 * r ^ 3))) := by
  have h : ∀ t : ℝ, ∫ s in 0..t,
      ((t - s) * exp (-r * (t - s))) * ((t - s) * exp (-r * (t - s)))
      = (1 - exp (-(2 * r * t)) - 2 * r * (t ^ 1 * exp (-(2 * r * t)))
        - 2 * r ^ 2 * (t ^ 2 * exp (-(2 * r * t)))) / (4 * r ^ 3) := by
    intro t
    have hd : ∀ s, HasDerivAt (fun s => exp (-(2 * r * (t - s)))
        * (1 + 2 * r * (t - s) + 2 * r ^ 2 * (t - s) ^ 2) / (4 * r ^ 3))
        (((t - s) * exp (-r * (t - s))) * ((t - s) * exp (-r * (t - s)))) s := fun s => by
      have h1 := (hasDerivAt_id' s).const_sub t
      refine ((((h1.const_mul (2 * r)).fun_neg.exp).fun_mul
        (((h1.const_mul (2 * r)).const_add 1).fun_add
          ((h1.fun_pow 2).const_mul (2 * r ^ 2)))).div_const _).congr_deriv ?_
      have : exp (-(2 * r * (t - s))) = exp (-r * (t - s)) * exp (-r * (t - s)) := by
        rw [← exp_add]
        ring_nf
      rw [this]
      push_cast
      field_simp
      ring
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (Continuous.intervalIntegrable (by fun_prop) _ _), sub_self, mul_zero, neg_zero, exp_zero,
      zero_pow two_ne_zero, mul_zero, add_zero, add_zero, mul_one, sub_zero]
    ring
  have h0 : ∀ n : ℕ, Tendsto (fun t => t ^ n * exp (-(2 * r * t))) atTop (𝓝 0) := fun n => by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n (2 * r) (by positivity)
    simpa only [rpow_natCast, neg_mul] using h
  have h00 : Tendsto (fun t => exp (-(2 * r * t))) atTop (𝓝 0) := by simpa using h0 0
  have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub h00).sub ((h0 1).const_mul (2 * r))).sub
    ((h0 2).const_mul (2 * r ^ 2))
  rw [mul_zero, mul_zero, sub_zero, sub_zero, sub_zero] at h1
  exact (h1.div_const (4 * r ^ 3)).congr fun t => (h t).symm

private theorem tendsto_integral_decay_sq {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t => ∫ s in 0..t, exp (-r * (t - s)) * exp (-r * (t - s))) atTop
      (𝓝 (1 / (2 * r))) := by
  have h00 : Tendsto (fun t => exp (-(2 * r) * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h00).div_const (2 * r)
  rw [sub_zero] at h1
  exact h1.congr fun t => (integral_decayKernel_sq hr.ne' t).symm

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
private noncomputable def modeIntegral (e : ℕ → ι) (f f' : ℝ → ℝ) (p : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ n ∈ range C.beads, pathMode C.beads p n * wienerIntegral f f' (E.beadPath e ω n) t

private theorem memLp_integral {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hf' : Continuous f') (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω => wienerIntegral f f' (path (E.force i) ω) t) 2 P :=
  memLp_wienerIntegral (E.isRandomForce i).brownian.toIsPreBrownianReal
    (E.isRandomForce i).continuous (E.isRandomForce i).start hf hf' ht

private theorem memLp_modeIntegral {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hf' : Continuous f') (e : ℕ → ι) (p : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (E.modeIntegral C e f f' p t) 2 P :=
  memLp_finsetSum _ fun _ _ => (E.memLp_integral hf hf' _ ht).const_mul _

/-- The covariance of two such combinations of the same mode. -/
private theorem integral_modeIntegral_mul [DecidableEq ι] {f f' g g' : ℝ → ℝ}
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

private theorem integral_start_mul_modeIntegral {f f' : ℝ → ℝ}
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
private theorem shearedAmplitude_eq {p : ℕ} (hp : p < C.beads) {t : ℝ} (ht : 0 ≤ t)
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

/-! ### The second moments -/

private theorem integral_add_noise_mul {U V N M : Ω → ℝ} (σ : ℝ) (hU : MemLp U 2 P)
    (hV : MemLp V 2 P) (hN : MemLp N 2 P) (hM : MemLp M 2 P) (h1 : ∫ ω, U ω * M ω ∂P = 0)
    (h2 : ∫ ω, V ω * N ω ∂P = 0) :
    ∫ ω, (U ω + σ * N ω) * (V ω + σ * M ω) ∂P
      = (∫ ω, U ω * V ω ∂P) + σ ^ 2 * ∫ ω, N ω * M ω ∂P := by
  have h : ∀ ω, (U ω + σ * N ω) * (V ω + σ * M ω)
      = U ω * V ω + σ * (U ω * M ω) + σ * (V ω * N ω) + σ ^ 2 * (N ω * M ω) := fun ω => by ring
  have i1 : Integrable (fun ω => U ω * V ω) P := hU.integrable_mul hV
  have i2 : Integrable (fun ω => σ * (U ω * M ω)) P := (hU.integrable_mul hM).const_mul _
  have i3 : Integrable (fun ω => σ * (V ω * N ω)) P := (hV.integrable_mul hN).const_mul _
  have i4 : Integrable (fun ω => σ ^ 2 * (N ω * M ω)) P := (hN.integrable_mul hM).const_mul _
  have i12 := i1.add i2
  have i123 := i12.add i3
  rw [MeasureTheory.integral_congr_ae (ae_of_all _ h),
    MeasureTheory.integral_add (by exact i123) i4,
    MeasureTheory.integral_add (by exact i12) i3, MeasureTheory.integral_add i1 i2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, h1, h2, mul_zero, add_zero, add_zero]

/-- The conditions on the ensemble of the chain in a flow: separate random forces for the two
components, and square integrable initial positions. -/
structure IsShearStart : Prop where
  injective_x : Function.Injective ex
  injective_y : Function.Injective ey
  disjoint : ∀ n m, ex n ≠ ey m
  memLp_x : ∀ n < C.beads, MemLp (E.start (ex n)) 2 P
  memLp_y : ∀ n < C.beads, MemLp (E.start (ey n)) 2 P

variable {E C ex ey}

private theorem memLp_startAmplitude_of_beads (e : ℕ → ι)
    (h : ∀ n < C.beads, MemLp (E.start (e n)) 2 P) (p : ℕ) :
    MemLp (E.startAmplitude C e p) 2 P :=
  memLp_finsetSum _ fun n hn => (h n (Finset.mem_range.1 hn)).const_mul _

/-- The initial part of the amplitude along the flow. -/
private noncomputable def shearStart (E : NoiseEnsemble ι P) (C : RouseChain) (γ : ℝ)
    (ex ey : ℕ → ι) (p : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  exp (-(C.relaxationRate p) * t)
    * (E.startAmplitude C ex p ω + γ * t * E.startAmplitude C ey p ω)

private noncomputable def restStart (E : NoiseEnsemble ι P) (C : RouseChain) (ey : ℕ → ι)
    (p : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  exp (-(C.relaxationRate p) * t) * E.startAmplitude C ey p ω

private theorem moments (h : E.IsShearStart C ex ey) {p : ℕ} (hp : p < C.beads) {t : ℝ}
    (ht : 0 ≤ t) :
    MemLp (fun ω => rouseAmplitude C p (fun n s => E.shearedPosition C γ ex ey n s ω) t) 2 P
    ∧ MemLp (E.beadAmplitude C ey p t) 2 P
    ∧ (∫ ω, rouseAmplitude C p (fun n s => E.shearedPosition C γ ex ey n s ω) t
          * E.beadAmplitude C ey p t ω ∂P
        = (∫ ω, E.shearStart C γ ex ey p t ω * E.restStart C ey p t ω ∂P)
          + C.noiseStrength ^ 2 * (γ * ∫ s in 0..t,
            ((t - s) * exp (-(C.relaxationRate p) * (t - s)))
              * exp (-(C.relaxationRate p) * (t - s))))
    ∧ (∫ ω, rouseAmplitude C p (fun n s => E.shearedPosition C γ ex ey n s ω) t
          * rouseAmplitude C p (fun n s => E.shearedPosition C γ ex ey n s ω) t ∂P
        = (∫ ω, E.shearStart C γ ex ey p t ω * E.shearStart C γ ex ey p t ω ∂P)
          + C.noiseStrength ^ 2 * ((∫ s in 0..t, exp (-(C.relaxationRate p) * (t - s))
              * exp (-(C.relaxationRate p) * (t - s)))
            + γ ^ 2 * ∫ s in 0..t, ((t - s) * exp (-(C.relaxationRate p) * (t - s)))
              * ((t - s) * exp (-(C.relaxationRate p) * (t - s)))))
    ∧ (∫ ω, E.beadAmplitude C ey p t ω * E.beadAmplitude C ey p t ω ∂P
        = (∫ ω, E.restStart C ey p t ω * E.restStart C ey p t ω ∂P)
          + C.noiseStrength ^ 2 * ∫ s in 0..t, exp (-(C.relaxationRate p) * (t - s))
              * exp (-(C.relaxationRate p) * (t - s))) := by
  classical
  set r := C.relaxationRate p with hr
  set f : ℝ → ℝ := fun s => exp (-r * (t - s)) with hf
  set f' : ℝ → ℝ := fun s => r * exp (-r * (t - s)) with hf'
  set g : ℝ → ℝ := fun s => (t - s) * exp (-r * (t - s)) with hg
  set g' : ℝ → ℝ := fun s => -exp (-r * (t - s)) + (t - s) * (r * exp (-r * (t - s))) with hg'
  have hfd : ∀ s, HasDerivAt f (f' s) s := fun s =>
    ((((hasDerivAt_id' s).const_sub t).const_mul (-r)).exp).congr_deriv (by
      simp only [hf']
      ring)
  have hgd : ∀ s, HasDerivAt g (g' s) s := hasDerivAt_shearKernel r t
  have hf'c : Continuous f' := by fun_prop
  have hg'c : Continuous g' := by fun_prop
  set Zx := E.modeIntegral C ex f f' p t with hZx
  set Zy := E.modeIntegral C ey f f' p t with hZy
  set S := E.modeIntegral C ey g g' p t with hS
  have hZxL : MemLp Zx 2 P := E.memLp_modeIntegral C hfd hf'c ex p ht
  have hZyL : MemLp Zy 2 P := E.memLp_modeIntegral C hfd hf'c ey p ht
  have hSL : MemLp S 2 P := E.memLp_modeIntegral C hgd hg'c ey p ht
  have hX := memLp_startAmplitude_of_beads (C := C) ex h.memLp_x p
  have hY := memLp_startAmplitude_of_beads (C := C) ey h.memLp_y p
  have hU : MemLp (E.shearStart C γ ex ey p t) 2 P :=
    (hX.add (hY.const_mul (γ * t))).const_mul _
  have hV : MemLp (E.restStart C ey p t) 2 P := hY.const_mul _
  have hax : (fun ω => rouseAmplitude C p (fun n s => E.shearedPosition C γ ex ey n s ω) t)
      = fun ω => E.shearStart C γ ex ey p t ω + C.noiseStrength * (Zx + γ • S) ω :=
    funext fun ω => E.shearedAmplitude_eq C γ ex ey hp ht ω
  have hay : E.beadAmplitude C ey p t
      = fun ω => E.restStart C ey p t ω + C.noiseStrength * Zy ω :=
    funext fun ω => E.rouseAmplitude_rouseSolution_eq C ey hp t ω
  have hNL : MemLp (Zx + γ • S) 2 P := hZxL.add (hSL.const_smul γ)
  -- the initial values are uncorrelated with the noise
  have hmeasU : Measurable fun y : ι → ℝ => exp (-r * t)
      * (pathAmplitude C.beads p (fun n => y (ex n))
        + γ * t * pathAmplitude C.beads p (fun n => y (ey n))) := by
    unfold pathAmplitude
    fun_prop
  have hmeasV : Measurable fun y : ι → ℝ =>
      exp (-r * t) * pathAmplitude C.beads p (fun n => y (ey n)) := by
    unfold pathAmplitude
    fun_prop
  have hU0 : ∀ (e : ℕ → ι) (k k' : ℝ → ℝ), (∀ s, HasDerivAt k (k' s) s) → Continuous k' →
      ∫ ω, E.shearStart C γ ex ey p t ω * E.modeIntegral C e k k' p t ω ∂P = 0 :=
    fun e k k' hk hk' => E.integral_start_mul_modeIntegral C hk hk' e p ht hmeasU hU.aestronglyMeasurable
  have hV0 : ∀ (e : ℕ → ι) (k k' : ℝ → ℝ), (∀ s, HasDerivAt k (k' s) s) → Continuous k' →
      ∫ ω, E.restStart C ey p t ω * E.modeIntegral C e k k' p t ω ∂P = 0 :=
    fun e k k' hk hk' => E.integral_start_mul_modeIntegral C hk hk' e p ht hmeasV hV.aestronglyMeasurable
  have hsplitN : ∀ W : Ω → ℝ, MemLp W 2 P → ∫ ω, W ω * (Zx + γ • S) ω ∂P
      = (∫ ω, W ω * Zx ω ∂P) + γ * ∫ ω, W ω * S ω ∂P := by
    intro W hW
    have h1 : ∀ ω, W ω * (Zx + γ • S) ω = W ω * Zx ω + γ * (W ω * S ω) := fun ω => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have i1 : Integrable (fun ω => W ω * Zx ω) P := hW.integrable_mul hZxL
    have i2 : Integrable (fun ω => γ * (W ω * S ω)) P := (hW.integrable_mul hSL).const_mul _
    rw [MeasureTheory.integral_congr_ae (ae_of_all _ h1), MeasureTheory.integral_add i1 i2,
      MeasureTheory.integral_const_mul]
  have hUN : ∫ ω, E.shearStart C γ ex ey p t ω * (Zx + γ • S) ω ∂P = 0 := by
    rw [hsplitN _ hU, hU0 ex f f' hfd hf'c, hU0 ey g g' hgd hg'c, mul_zero, add_zero]
  have hVN : ∫ ω, E.restStart C ey p t ω * (Zx + γ • S) ω ∂P = 0 := by
    rw [hsplitN _ hV, hV0 ex f f' hfd hf'c, hV0 ey g g' hgd hg'c, mul_zero, add_zero]
  -- the covariances of the noise
  have hsame : ∀ e : ℕ → ι, Function.Injective e → ∀ n m,
      (if e n = e m then (1 : ℝ) else 0) = if n = m then 1 else 0 := fun e he n m => by
    simp only [he.eq_iff]
  have hxy : ∀ n m, (if ex n = ey m then (1 : ℝ) else 0) = if n = m then 0 else 0 :=
    fun n m => by
      rw [ite_eq_right (h.disjoint n m), ite_self]
  have hZxZy : ∫ ω, Zx ω * Zy ω ∂P = 0 := by
    rw [hZx, hZy, E.integral_modeIntegral_mul C hfd hf'c hfd hf'c ex ey ht 0 hxy hp, zero_mul]
  have hZxS : ∫ ω, Zx ω * S ω ∂P = 0 := by
    rw [hZx, hS, E.integral_modeIntegral_mul C hfd hf'c hgd hg'c ex ey ht 0 hxy hp, zero_mul]
  have hSZy : ∫ ω, S ω * Zy ω ∂P = ∫ s in 0..t, g s * f s := by
    rw [hS, hZy, E.integral_modeIntegral_mul C hgd hg'c hfd hf'c ey ey ht 1
      (hsame ey h.injective_y) hp, one_mul]
  have hSS : ∫ ω, S ω * S ω ∂P = ∫ s in 0..t, g s * g s := by
    rw [hS, E.integral_modeIntegral_mul C hgd hg'c hgd hg'c ey ey ht 1
      (hsame ey h.injective_y) hp, one_mul]
  have hZxZx : ∫ ω, Zx ω * Zx ω ∂P = ∫ s in 0..t, f s * f s := by
    rw [hZx, E.integral_modeIntegral_mul C hfd hf'c hfd hf'c ex ex ht 1
      (hsame ex h.injective_x) hp, one_mul]
  have hZyZy : ∫ ω, Zy ω * Zy ω ∂P = ∫ s in 0..t, f s * f s := by
    rw [hZy, E.integral_modeIntegral_mul C hfd hf'c hfd hf'c ey ey ht 1
      (hsame ey h.injective_y) hp, one_mul]
  have hNZy : ∫ ω, (Zx + γ • S) ω * Zy ω ∂P = γ * ∫ s in 0..t, g s * f s := by
    have h1 : ∀ ω, (Zx + γ • S) ω * Zy ω = Zx ω * Zy ω + γ * (S ω * Zy ω) := fun ω => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have i1 : Integrable (fun ω => Zx ω * Zy ω) P := hZxL.integrable_mul hZyL
    have i2 : Integrable (fun ω => γ * (S ω * Zy ω)) P := (hSL.integrable_mul hZyL).const_mul _
    rw [MeasureTheory.integral_congr_ae (ae_of_all _ h1), MeasureTheory.integral_add i1 i2,
      MeasureTheory.integral_const_mul, hZxZy, hSZy, zero_add]
  have hNN : ∫ ω, (Zx + γ • S) ω * (Zx + γ • S) ω ∂P
      = (∫ s in 0..t, f s * f s) + γ ^ 2 * ∫ s in 0..t, g s * g s := by
    have h1 : ∀ ω, (Zx + γ • S) ω * (Zx + γ • S) ω
        = Zx ω * Zx ω + 2 * γ * (Zx ω * S ω) + γ ^ 2 * (S ω * S ω) := fun ω => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have i1 : Integrable (fun ω => Zx ω * Zx ω) P := hZxL.integrable_mul hZxL
    have i2 : Integrable (fun ω => 2 * γ * (Zx ω * S ω)) P :=
      (hZxL.integrable_mul hSL).const_mul _
    have i3 : Integrable (fun ω => γ ^ 2 * (S ω * S ω)) P := (hSL.integrable_mul hSL).const_mul _
    have i12 := i1.add i2
    rw [MeasureTheory.integral_congr_ae (ae_of_all _ h1),
      MeasureTheory.integral_add (by exact i12) i3, MeasureTheory.integral_add i1 i2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hZxZx, hZxS, hSS,
      mul_zero, add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hax]
    exact hU.add (hNL.const_mul _)
  · rw [hay]
    exact hV.add (hZyL.const_mul _)
  · have h1 := integral_add_noise_mul C.noiseStrength hU hV hNL hZyL
      (hU0 ey f f' hfd hf'c) hVN
    refine (MeasureTheory.integral_congr_ae (ae_of_all P fun ω =>
      congrArg₂ (· * ·) (congrFun hax ω) (congrFun hay ω))).trans (h1.trans ?_)
    rw [hNZy]
  · have h1 := integral_add_noise_mul C.noiseStrength hU hU hNL hNL hUN hUN
    refine (MeasureTheory.integral_congr_ae (ae_of_all P fun ω =>
      congrArg₂ (· * ·) (congrFun hax ω) (congrFun hax ω))).trans (h1.trans ?_)
    rw [hNN]
  · have h1 := integral_add_noise_mul C.noiseStrength hV hV hZyL hZyL
      (hV0 ey f f' hfd hf'c) (hV0 ey f f' hfd hf'c)
    refine (MeasureTheory.integral_congr_ae (ae_of_all P fun ω =>
      congrArg₂ (· * ·) (congrFun hay ω) (congrFun hay ω))).trans (h1.trans ?_)
    rw [hZyZy]

/-- The initial correlations die out, although they grow with `t` before. -/
private theorem tendsto_start {r : ℝ} (hr : 0 < r) {X Y : Ω → ℝ} (hX : MemLp X 2 P)
    (hY : MemLp Y 2 P) (a b c d : ℝ) :
    Tendsto (fun t => ∫ ω, (exp (-r * t) * (a * X ω + b * t * Y ω))
      * (exp (-r * t) * (c * X ω + d * t * Y ω)) ∂P) atTop (𝓝 0) := by
  have hXX : Integrable (fun ω => X ω * X ω) P := hX.integrable_mul hX
  have hXY : Integrable (fun ω => X ω * Y ω) P := hX.integrable_mul hY
  have hYY : Integrable (fun ω => Y ω * Y ω) P := hY.integrable_mul hY
  have h : ∀ t, ∫ ω, (exp (-r * t) * (a * X ω + b * t * Y ω))
        * (exp (-r * t) * (c * X ω + d * t * Y ω)) ∂P
      = (a * c * ∫ ω, X ω * X ω ∂P) * (t ^ 0 * exp (-(2 * r * t)))
        + ((a * d + b * c) * ∫ ω, X ω * Y ω ∂P) * (t ^ 1 * exp (-(2 * r * t)))
        + (b * d * ∫ ω, Y ω * Y ω ∂P) * (t ^ 2 * exp (-(2 * r * t))) := by
    intro t
    have h2 : exp (-(2 * r * t)) = exp (-r * t) * exp (-r * t) := by
      rw [← exp_add]
      ring_nf
    have h1 : ∀ ω, (exp (-r * t) * (a * X ω + b * t * Y ω))
          * (exp (-r * t) * (c * X ω + d * t * Y ω))
        = (a * c * exp (-(2 * r * t))) * (X ω * X ω)
          + ((a * d + b * c) * t * exp (-(2 * r * t))) * (X ω * Y ω)
          + (b * d * t ^ 2 * exp (-(2 * r * t))) * (Y ω * Y ω) := fun ω => by
      rw [h2]
      ring
    have i12 := (hXX.const_mul (a * c * exp (-(2 * r * t)))).add
      (hXY.const_mul ((a * d + b * c) * t * exp (-(2 * r * t))))
    rw [MeasureTheory.integral_congr_ae (ae_of_all _ h1),
      MeasureTheory.integral_add (by exact i12) (hYY.const_mul _),
      MeasureTheory.integral_add (hXX.const_mul _) (hXY.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
    ring
  have h0 : ∀ n : ℕ, Tendsto (fun t => t ^ n * exp (-(2 * r * t))) atTop (𝓝 0) := fun n => by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n (2 * r) (by positivity)
    simpa only [rpow_natCast, neg_mul] using h
  have hlim := (((h0 0).const_mul (a * c * ∫ ω, X ω * X ω ∂P)).add
    ((h0 1).const_mul ((a * d + b * c) * ∫ ω, X ω * Y ω ∂P))).add
    ((h0 2).const_mul (b * d * ∫ ω, Y ω * Y ω ∂P))
  simp only [mul_zero, add_zero] at hlim
  exact hlim.congr fun t => (h t).symm

/-- **The stationary `⟨xy⟩` of a mode in the flow** is `γ̇ τ_p T/(2kλ_p)`, from every initial
state. -/
theorem tendsto_shear_xy (h : E.IsShearStart C ex ey) {p : ℕ} (hp : p ≠ 0) (hpN : p < C.beads) :
    Tendsto (fun t => ∫ ω, rouseAmplitude C p (fun n s => E.shearedPosition C γ ex ey n s ω) t
        * E.beadAmplitude C ey p t ω ∂P) atTop
      (𝓝 (γ * C.relaxationTime p * C.temperature
        / (2 * (C.spring * pathEigenvalue C.beads p)))) := by
  have hr := C.relaxationRate_pos hp hpN
  have hX := memLp_startAmplitude_of_beads (C := C) ex h.memLp_x p
  have hY := memLp_startAmplitude_of_beads (C := C) ey h.memLp_y p
  have hstart : Tendsto (fun t => ∫ ω, E.shearStart C γ ex ey p t ω
      * E.restStart C ey p t ω ∂P) atTop (𝓝 0) := by
    have h1 := tendsto_start hr (X := E.startAmplitude C ex p + E.startAmplitude C ey p)
      (Y := E.startAmplitude C ey p) (hX.add hY) hY 1 γ 0 0
    have h2 := tendsto_start hr hX hY 1 γ 0 0
    have h3 : ∀ t, E.shearStart C γ ex ey p t
        = fun ω => exp (-(C.relaxationRate p) * t)
          * (1 * E.startAmplitude C ex p ω + γ * t * E.startAmplitude C ey p ω) := fun t => by
      funext ω
      rw [shearStart, one_mul]
    -- the second factor is the initial value across the flow
    have h4 := tendsto_start hr hY hY 1 0 1 0
    have h5 := tendsto_start hr hX hY 1 γ 1 γ
    have h6 := tendsto_start (P := P) hr (X := E.startAmplitude C ex p
      + E.startAmplitude C ey p) (Y := E.startAmplitude C ey p) (hX.add hY) hY 1 γ 1 γ
    have hVL : ∀ t, MemLp (E.restStart C ey p t) 2 P := fun t => hY.const_mul _
    have hUL : ∀ t, MemLp (E.shearStart C γ ex ey p t) 2 P := fun t =>
      (hX.add (hY.const_mul (γ * t))).const_mul _
    have hUU : Tendsto (fun t => ∫ ω, E.shearStart C γ ex ey p t ω ^ 2 ∂P) atTop (𝓝 0) :=
      h5.congr fun t => by
        simp only [h3, sq]
    have hVV : Tendsto (fun t => ∫ ω, E.restStart C ey p t ω ^ 2 ∂P) atTop (𝓝 0) :=
      h4.congr fun t => MeasureTheory.integral_congr_ae (ae_of_all _ fun ω => by
        simp only [restStart]
        ring)
    have hsum := (hUU.add hVV)
    rw [add_zero] at hsum
    refine squeeze_zero_norm (fun t => ?_) hsum
    have i1 := (hUL t).integrable_sq
    have i2 := (hVL t).integrable_sq
    rw [← MeasureTheory.integral_add i1 i2]
    refine norm_integral_le_of_norm_le (i1.add i2) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · nlinarith [sq_nonneg (E.shearStart C γ ex ey p t ω + E.restStart C ey p t ω),
        sq_nonneg (E.shearStart C γ ex ey p t ω), sq_nonneg (E.restStart C ey p t ω)]
    · nlinarith [sq_nonneg (E.shearStart C γ ex ey p t ω - E.restStart C ey p t ω),
        sq_nonneg (E.shearStart C γ ex ey p t ω), sq_nonneg (E.restStart C ey p t ω)]
  have hlim := hstart.add
    (((tendsto_integral_shear_mul hr).const_mul γ).const_mul (C.noiseStrength ^ 2))
  have hval : 0 + C.noiseStrength ^ 2 * (γ * (1 / (4 * C.relaxationRate p ^ 2)))
      = γ * C.relaxationTime p * C.temperature
        / (2 * (C.spring * pathEigenvalue C.beads p)) := by
    have := (pathEigenvalue_pos hp hpN).ne'
    have := C.spring_pos.ne'
    have := C.friction_pos.ne'
    rw [C.sq_noiseStrength, RouseChain.relaxationRate, RouseChain.relaxationTime]
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (moments γ h hpN ht).2.2.1.symm

/-- **The stationary `⟨x²⟩ - ⟨y²⟩` of a mode in the flow** is `γ̇² τ_p² T/(2kλ_p)`. -/
theorem tendsto_shear_normal (h : E.IsShearStart C ex ey) {p : ℕ} (hp : p ≠ 0)
    (hpN : p < C.beads) :
    Tendsto (fun t =>
        (∫ ω, rouseAmplitude C p (fun n s => E.shearedPosition C γ ex ey n s ω) t
          * rouseAmplitude C p (fun n s => E.shearedPosition C γ ex ey n s ω) t ∂P)
        - ∫ ω, E.beadAmplitude C ey p t ω * E.beadAmplitude C ey p t ω ∂P) atTop
      (𝓝 (γ ^ 2 * C.relaxationTime p ^ 2 * C.temperature
        / (2 * (C.spring * pathEigenvalue C.beads p)))) := by
  have hr := C.relaxationRate_pos hp hpN
  have hX := memLp_startAmplitude_of_beads (C := C) ex h.memLp_x p
  have hY := memLp_startAmplitude_of_beads (C := C) ey h.memLp_y p
  have hUU : Tendsto (fun t => ∫ ω, E.shearStart C γ ex ey p t ω
      * E.shearStart C γ ex ey p t ω ∂P) atTop (𝓝 0) :=
    (tendsto_start hr hX hY 1 γ 1 γ).congr fun t =>
      MeasureTheory.integral_congr_ae (ae_of_all _ fun ω => by
        simp only [shearStart, one_mul])
  have hVV : Tendsto (fun t => ∫ ω, E.restStart C ey p t ω
      * E.restStart C ey p t ω ∂P) atTop (𝓝 0) :=
    (tendsto_start hr hY hY 1 0 1 0).congr fun t =>
      MeasureTheory.integral_congr_ae (ae_of_all _ fun ω => by
        simp only [restStart]
        ring)
  have hlim := (hUU.sub hVV).add
    (((tendsto_integral_shear_sq hr).const_mul (γ ^ 2)).const_mul (C.noiseStrength ^ 2))
  have hval : (0 - 0) + C.noiseStrength ^ 2 * (γ ^ 2 * (1 / (4 * C.relaxationRate p ^ 3)))
      = γ ^ 2 * C.relaxationTime p ^ 2 * C.temperature
        / (2 * (C.spring * pathEigenvalue C.beads p)) := by
    have := (pathEigenvalue_pos hp hpN).ne'
    have := C.spring_pos.ne'
    have := C.friction_pos.ne'
    rw [C.sq_noiseStrength, RouseChain.relaxationRate, RouseChain.relaxationTime]
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [(moments γ h hpN ht).2.2.2.1, (moments γ h hpN ht).2.2.2.2]
  ring

/-! ### The stress -/

/-- The sum over the springs of `⟨Δu Δv⟩` in terms of the modes. -/
private theorem sum_bonds_eq (u v : ℕ → Ω → ℝ)
    (hu : ∀ p < C.beads, MemLp (fun ω => pathAmplitude C.beads p fun n => u n ω) 2 P)
    (hv : ∀ p < C.beads, MemLp (fun ω => pathAmplitude C.beads p fun n => v n ω) 2 P) :
    ∑ m ∈ range (C.beads - 1), ∫ ω, (u (m + 1) ω - u m ω) * (v (m + 1) ω - v m ω) ∂P
      = ∑ p ∈ Finset.Ico 1 C.beads, pathEigenvalue C.beads p
        * ∫ ω, (pathAmplitude C.beads p fun n => u n ω)
          * (pathAmplitude C.beads p fun n => v n ω) ∂P := by
  have hbead : ∀ (z : ℕ → Ω → ℝ),
      (∀ p < C.beads, MemLp (fun ω => pathAmplitude C.beads p fun n => z n ω) 2 P) →
      ∀ n < C.beads, MemLp (z n) 2 P := by
    intro z hz n hn
    have h1 : z n = fun ω => ∑ p ∈ range C.beads,
        (pathAmplitude C.beads p fun m => z m ω) * pathMode C.beads p n :=
      funext fun ω => (sum_pathAmplitude_mul_pathMode (fun m => z m ω) hn).symm
    rw [h1]
    exact memLp_finsetSum _ fun p hp => by
      simpa only [mul_comm] using (hz p (Finset.mem_range.1 hp)).const_mul _
  have hint : ∀ m ∈ range (C.beads - 1), Integrable
      (fun ω => (u (m + 1) ω - u m ω) * (v (m + 1) ω - v m ω)) P := fun m hm => by
    have hm' := Finset.mem_range.1 hm
    exact ((hbead u hu (m + 1) (by omega)).sub (hbead u hu m (by omega))).integrable_mul
      ((hbead v hv (m + 1) (by omega)).sub (hbead v hv m (by omega)))
  have hpt : ∀ ω, ∑ m ∈ range (C.beads - 1), (u (m + 1) ω - u m ω) * (v (m + 1) ω - v m ω)
      = ∑ p ∈ Finset.Ico 1 C.beads, pathEigenvalue C.beads p
        * ((pathAmplitude C.beads p fun n => u n ω)
          * (pathAmplitude C.beads p fun n => v n ω)) := by
    intro ω
    rw [← sum_mul_pathLaplacian C.beads (fun n => u n ω) (fun n => v n ω),
      ← sum_pathAmplitude_mul_pathAmplitude]
    simp only [pathAmplitude_pathLaplacian]
    rw [Finset.range_eq_Ico]
    rcases Nat.eq_zero_or_pos C.beads with h0 | h0
    · simp [h0]
    rw [Finset.sum_eq_sum_Ico_succ_bot h0, pathEigenvalue_zero, zero_mul, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [← integral_finsetSum _ hint, MeasureTheory.integral_congr_ae (ae_of_all _ hpt),
    integral_finsetSum _ fun p hp => ?_]
  · exact Finset.sum_congr rfl fun p _ => MeasureTheory.integral_const_mul _ _
  · have hp' := (Finset.mem_Ico.1 hp).2
    exact ((hu p hp').integrable_mul (hv p hp')).const_mul _

/-- **The shear stress of the polymers**, `σ_xy = ν k ∑_bonds ⟨Δx Δy⟩`, for `ν` chains per
volume. -/
noncomputable def polymerStressXY (E : NoiseEnsemble ι P) (C : RouseChain) (γ : ℝ)
    (ex ey : ℕ → ι) (ν t : ℝ) : ℝ :=
  ν * C.spring * ∑ m ∈ range (C.beads - 1),
    ∫ ω, (E.shearedPosition C γ ex ey (m + 1) t ω - E.shearedPosition C γ ex ey m t ω)
      * (E.beadPosition C ey (m + 1) t ω - E.beadPosition C ey m t ω) ∂P

/-- **The first normal stress difference** of the polymers,
`σ_xx - σ_yy = ν k ∑_bonds (⟨Δx²⟩ - ⟨Δy²⟩)`. -/
noncomputable def polymerNormalStress (E : NoiseEnsemble ι P) (C : RouseChain) (γ : ℝ)
    (ex ey : ℕ → ι) (ν t : ℝ) : ℝ :=
  ν * C.spring * ∑ m ∈ range (C.beads - 1),
    ((∫ ω, (E.shearedPosition C γ ex ey (m + 1) t ω - E.shearedPosition C γ ex ey m t ω) ^ 2 ∂P)
      - ∫ ω, (E.beadPosition C ey (m + 1) t ω - E.beadPosition C ey m t ω) ^ 2 ∂P)

/-- **The viscosity of Rouse**: the shear stress tends to `γ̇ η` with
`η = ν T ∑_{p=1}^{N-1} τ_p/2 = ν ζ b² (N² - 1)/36`, proportional to the length of the chain. -/
theorem tendsto_polymerStressXY (h : E.IsShearStart C ex ey) (hN : C.beads ≠ 0) (ν : ℝ) :
    Tendsto (E.polymerStressXY C γ ex ey ν) atTop
        (𝓝 (γ * (ν * C.temperature * ∑ p ∈ Finset.Ico 1 C.beads, C.relaxationTime p / 2)))
      ∧ ν * C.temperature * ∑ p ∈ Finset.Ico 1 C.beads, C.relaxationTime p / 2
        = ν * C.friction * C.bondLength ^ 2 * ((C.beads : ℝ) ^ 2 - 1) / 36 := by
  have hb := C.bondLength_pos.ne'
  have hT := C.temperature_pos.ne'
  refine ⟨?_, ?_⟩
  swap
  · have h1 : ∀ p ∈ Finset.Ico 1 C.beads, C.relaxationTime p / 2
        = C.friction / (2 * C.spring) * (pathEigenvalue C.beads p)⁻¹ := fun p _ => by
      rw [RouseChain.relaxationTime]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_inv_pathEigenvalue hN,
      RouseChain.spring]
    field_simp
    ring
  have hlim : Tendsto (fun t => ν * C.spring * ∑ p ∈ Finset.Ico 1 C.beads,
      pathEigenvalue C.beads p
        * ∫ ω, rouseAmplitude C p (fun n s => E.shearedPosition C γ ex ey n s ω) t
          * E.beadAmplitude C ey p t ω ∂P) atTop
      (𝓝 (ν * C.spring * ∑ p ∈ Finset.Ico 1 C.beads, pathEigenvalue C.beads p
        * (γ * C.relaxationTime p * C.temperature
          / (2 * (C.spring * pathEigenvalue C.beads p))))) := by
    refine (tendsto_finsetSum _ fun p hp => ?_).const_mul _
    rw [Finset.mem_Ico] at hp
    exact (tendsto_shear_xy γ h (by omega) hp.2).const_mul _
  have hval : ν * C.spring * ∑ p ∈ Finset.Ico 1 C.beads, pathEigenvalue C.beads p
        * (γ * C.relaxationTime p * C.temperature
          / (2 * (C.spring * pathEigenvalue C.beads p)))
      = γ * (ν * C.temperature * ∑ p ∈ Finset.Ico 1 C.beads, C.relaxationTime p / 2) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_Ico] at hp
    have := (pathEigenvalue_pos (N := C.beads) (p := p) (by omega) hp.2).ne'
    have := C.spring_pos.ne'
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [polymerStressXY, sum_bonds_eq (C := C)
    (fun n ω => E.shearedPosition C γ ex ey n t ω) (fun n ω => E.beadPosition C ey n t ω)
    (fun p hp => (moments γ h hp ht).1) fun p hp => (moments γ h hp ht).2.1]
  rfl

/-- **The first normal stress difference** tends to `ν T γ̇² ∑_p τ_p²/2`. It is positive for
`γ̇ ≠ 0` and at least two beads. -/
theorem tendsto_polymerNormalStress (h : E.IsShearStart C ex ey) (ν : ℝ) :
    Tendsto (E.polymerNormalStress C γ ex ey ν) atTop
        (𝓝 (ν * C.temperature * γ ^ 2
          * ∑ p ∈ Finset.Ico 1 C.beads, C.relaxationTime p ^ 2 / 2))
      ∧ (0 < ν → γ ≠ 0 → 2 ≤ C.beads → 0 < ν * C.temperature * γ ^ 2
          * ∑ p ∈ Finset.Ico 1 C.beads, C.relaxationTime p ^ 2 / 2) := by
  refine ⟨?_, fun hν hγ hN => ?_⟩
  swap
  · refine mul_pos (mul_pos (mul_pos hν C.temperature_pos) (by positivity))
      (Finset.sum_pos (fun p hp => ?_) (Finset.nonempty_Ico.2 (by omega)))
    rw [Finset.mem_Ico] at hp
    exact div_pos (pow_pos (C.relaxationTime_pos (by omega) hp.2) 2) two_pos
  have hlim : Tendsto (fun t => ν * C.spring * ∑ p ∈ Finset.Ico 1 C.beads,
      pathEigenvalue C.beads p
        * ((∫ ω, rouseAmplitude C p (fun n s => E.shearedPosition C γ ex ey n s ω) t
            * rouseAmplitude C p (fun n s => E.shearedPosition C γ ex ey n s ω) t ∂P)
          - ∫ ω, E.beadAmplitude C ey p t ω * E.beadAmplitude C ey p t ω ∂P)) atTop
      (𝓝 (ν * C.spring * ∑ p ∈ Finset.Ico 1 C.beads, pathEigenvalue C.beads p
        * (γ ^ 2 * C.relaxationTime p ^ 2 * C.temperature
          / (2 * (C.spring * pathEigenvalue C.beads p))))) := by
    refine (tendsto_finsetSum _ fun p hp => ?_).const_mul _
    rw [Finset.mem_Ico] at hp
    exact (tendsto_shear_normal γ h (by omega) hp.2).const_mul _
  have hval : ν * C.spring * ∑ p ∈ Finset.Ico 1 C.beads, pathEigenvalue C.beads p
        * (γ ^ 2 * C.relaxationTime p ^ 2 * C.temperature
          / (2 * (C.spring * pathEigenvalue C.beads p)))
      = ν * C.temperature * γ ^ 2 * ∑ p ∈ Finset.Ico 1 C.beads, C.relaxationTime p ^ 2 / 2 := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_Ico] at hp
    have := (pathEigenvalue_pos (N := C.beads) (p := p) (by omega) hp.2).ne'
    have := C.spring_pos.ne'
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hx := fun p (hp : p < C.beads) => (moments γ h hp ht).1
  have hy := fun p (hp : p < C.beads) => (moments γ h hp ht).2.1
  rw [polymerNormalStress, Finset.sum_sub_distrib]
  simp only [sq]
  rw [sum_bonds_eq (C := C)
    (fun n ω => E.shearedPosition C γ ex ey n t ω) (fun n ω => E.shearedPosition C γ ex ey n t ω)
    hx hx, sum_bonds_eq (C := C) (fun n ω => E.beadPosition C ey n t ω)
    (fun n ω => E.beadPosition C ey n t ω) hy hy, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun p _ => by
    rw [mul_sub]
    rfl)

end NoiseEnsemble

end PhysicsMath.SoftMatter.PolymerDynamics

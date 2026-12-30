module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import PhysicsMath.SoftMatter.PolymerDynamics.RouseEquilibrium
public import PhysicsMath.SoftMatter.PolymerDynamics.RouseShear

/-!
# The second moments of the modes of a sheared chain of Rouse

For long times the second moments of a mode in the flow `v_x = γ̇ y` tend to
`⟨xy⟩ = γ̇ τT/(2kλ)` and `⟨x²⟩ - ⟨y²⟩ = γ̇² τ² T/(2kλ)`, from every initial state.

## Physical assumptions
Those of `RouseShear.lean`; the initial positions are square integrable and independent of the
later random forces.

## Main results
- `tendsto_shear_xy`, `tendsto_shear_normal`
- `exists_isShearStart`: the conditions are satisfiable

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

/-- The kernel `(t-s) e^{-r(t-s)}`, with which the noise across the flow acts along it. -/
private theorem hasDerivAt_shearKernel (r t s : ℝ) :
    HasDerivAt (fun s => (t - s) * exp (-r * (t - s)))
      (-exp (-r * (t - s)) + (t - s) * (r * exp (-r * (t - s)))) s := by
  have h1 := (hasDerivAt_id' s).const_sub t
  refine (h1.fun_mul (h1.const_mul (-r)).exp).congr_deriv ?_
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

namespace NoiseEnsemble

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ι : Type*}
  (E : NoiseEnsemble ι P) (C : RouseChain) (γ : ℝ) (ex ey : ℕ → ι)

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
noncomputable def shearStart (E : NoiseEnsemble ι P) (C : RouseChain) (γ : ℝ)
    (ex ey : ℕ → ι) (p : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  exp (-(C.relaxationRate p) * t)
    * (E.startAmplitude C ex p ω + γ * t * E.startAmplitude C ey p ω)

/-- The initial part of the amplitude across the flow. -/
noncomputable def restStart (E : NoiseEnsemble ι P) (C : RouseChain) (ey : ℕ → ι)
    (p : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  exp (-(C.relaxationRate p) * t) * E.startAmplitude C ey p ω

/-- The second moments of a mode at the time `t`: the part of the initial values and that of the
random forces. -/
theorem shear_moments (h : E.IsShearStart C ex ey) {p : ℕ} (hp : p < C.beads) {t : ℝ}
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
    fun e k k' hk hk' =>
      E.integral_start_mul_modeIntegral C hk hk' e p ht hmeasU hU.aestronglyMeasurable
  have hV0 : ∀ (e : ℕ → ι) (k k' : ℝ → ℝ), (∀ s, HasDerivAt k (k' s) s) → Continuous k' →
      ∫ ω, E.restStart C ey p t ω * E.modeIntegral C e k k' p t ω ∂P = 0 :=
    fun e k k' hk hk' =>
      E.integral_start_mul_modeIntegral C hk hk' e p ht hmeasV hV.aestronglyMeasurable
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
  exact (shear_moments γ h hpN ht).2.2.1.symm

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
  rw [(shear_moments γ h hpN ht).2.2.2.1, (shear_moments γ h hpN ht).2.2.2.2]
  ring

end NoiseEnsemble

/-- The conditions of `IsShearStart` are satisfiable. -/
theorem exists_isShearStart (C : RouseChain) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (E : NoiseEnsemble ℕ P)
      (ex ey : ℕ → ℕ), E.IsShearStart C ex ey := by
  obtain ⟨Ω, _, P, E, _, hE⟩ := exists_isEquilibriumStart C
  exact ⟨Ω, _, P, E, fun n => 2 * n, fun n => 2 * n + 1,
    fun a b h => by omega, fun a b h => by omega,
    fun n m => by omega, fun n _ => hE _, fun n _ => hE _⟩

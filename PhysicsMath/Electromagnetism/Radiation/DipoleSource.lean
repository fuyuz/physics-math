module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import PhysicsMath.Electromagnetism.Radiation.Dipole
public import PhysicsMath.Electromagnetism.Radiation.Retarded

/-!
# The point dipole as a limit of sources

A smooth distribution of charge and current with the dipole moment `p(t)` is given by the
polarization density `P(t, y) = p(t) χ(y)` with a smooth bump `χ` of total integral one:
`ρ = -∇·P`, `j = ∂_t P`. It conserves charge, so its retarded potential solves Maxwell's equations.
As the support of `χ` shrinks to the origin, this potential tends at every `y ≠ 0` to the
potential of the point dipole of `Dipole.lean`.

## Physical assumptions
- The field equations `SolvesMaxwell`, which follow from stationary action.
- The source describes the system; the moment is assumed `C³` for the solutions.

## Main definitions
- `dipoleCurrent p χ`

## Main results
- `solvesMaxwell_dipoleCurrent`: the retarded potential of the smeared dipole
- `tendsto_retardedSolution_dipoleCurrent`: the limit of a point dipole

## References
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., §9.1, §9.2
-/

@[expose] public section

open MeasureTheory Filter Metric Set PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell
open scoped Topology ContDiff Real Convolution

namespace PhysicsMath.Electromagnetism.Radiation

/-- Points of three-dimensional space. -/
local notation "ℝ³" => (Fin 3 → ℝ)

variable {p : ℝ → Fin 3 → ℝ}

/-- The current of the polarization density `p(t) χ(y)`: charge density `-∇·P` and current density
`∂_t P`. -/
noncomputable def dipoleCurrent (p : ℝ → Fin 3 → ℝ) (χ : ContDiffBump (0 : ℝ³)) : Current :=
  fun x => Fin.cons (-∑ i : Fin 3, p (x 0) i * partialDeriv i (χ.normed volume) (Fin.tail x))
    fun i => deriv p (x 0) i * χ.normed volume (Fin.tail x)

variable (χ : ContDiffBump (0 : ℝ³))

theorem contDiff_tail {n : ℕ∞ω} : ContDiff ℝ n fun x : FourVector => (Fin.tail x : ℝ³) :=
  contDiff_pi.2 fun i => contDiff_pi.1 contDiff_id i.succ

theorem contDiff_dipoleCurrent (hp : ContDiff ℝ 3 p) : ContDiff ℝ 2 (dipoleCurrent p χ) := by
  have h0 : ContDiff ℝ 2 fun x : FourVector => x 0 := contDiff_pi.1 contDiff_id 0
  have hχ : ContDiff ℝ 3 (χ.normed volume) := χ.contDiff_normed
  have hp' : ContDiff ℝ 2 (deriv p) := hp.deriv'
  refine contDiff_pi.2 fun μ => ?_
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp only [dipoleCurrent, Fin.cons_zero]
    refine (ContDiff.sum fun i _ => ?_).neg
    exact ((contDiff_pi.1 (hp.of_le (by norm_num)) i).comp h0).mul
      ((contDiff_partialDeriv (n := 2) hχ).comp contDiff_tail)
  · simp only [dipoleCurrent, Fin.cons_succ]
    exact ((contDiff_pi.1 hp' i).comp h0).mul ((hχ.of_le (by norm_num)).comp contDiff_tail)

theorem normed_eq_zero_of_lt {y : ℝ³} (hy : χ.rOut < radius y / 2) :
    χ.normed volume =ᶠ[𝓝 y] 0 := by
  rw [← notMem_tsupport_iff_eventuallyEq, χ.tsupport_normed_eq, mem_closedBall_zero_iff, not_le]
  have h1 := radius_le_mul_norm y
  have h2 : √((3 : ℕ) : ℝ) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg y)
  linarith

theorem spatiallySupported_dipoleCurrent (p : ℝ → Fin 3 → ℝ) :
    SpatiallySupported (dipoleCurrent p χ) (2 * χ.rOut) := by
  intro x hx
  have h := normed_eq_zero_of_lt χ (y := Fin.tail x) (by linarith)
  have h0 : χ.normed volume (Fin.tail x) = 0 := h.eq_of_nhds
  have h1 : ∀ i, partialDeriv i (χ.normed volume) (Fin.tail x) = 0 := fun i => by
    rw [partialDeriv_congr_of_eventuallyEq (g := fun _ => (0 : ℝ)) h, partialDeriv_const]
  funext μ
  refine Fin.cases ?_ (fun i => ?_) μ <;> simp [dipoleCurrent, h0, h1]

/-- The derivative of `g(t) f(y)` with respect to a coordinate of `y`. -/
theorem partialDeriv_succ_time_mul_space {g : ℝ → ℝ} {f : ℝ³ → ℝ} (hg : Differentiable ℝ g)
    (hf : Differentiable ℝ f) (i : Fin 3) (x : FourVector) :
    partialDeriv i.succ (fun z : FourVector => g (z 0) * f (Fin.tail z)) x
      = g (x 0) * partialDeriv i f (Fin.tail x) := by
  refine partialDeriv_eq_of_hasDerivAt ?_ ?_
  · exact ((hg _).comp x (differentiableAt_apply 0 x)).mul
      ((hf _).comp x ((contDiff_tail (n := 1)).differentiable one_ne_zero x))
  · simp only [line_succ_apply_zero, tail_line_succ]
    have h := hasDerivAt_line_partialDeriv (f := f) (x := Fin.tail x) (i := i) (t := 0) (hf _)
    rw [zero_smul, add_zero] at h
    exact h.const_mul _

/-- The derivative of `g(t) f(y)` with respect to the time. -/
theorem partialDeriv_zero_time_mul_space {g : ℝ → ℝ} {f : ℝ³ → ℝ} (hg : Differentiable ℝ g)
    (hf : Differentiable ℝ f) (x : FourVector) :
    partialDeriv 0 (fun z : FourVector => g (z 0) * f (Fin.tail z)) x
      = deriv g (x 0) * f (Fin.tail x) := by
  refine partialDeriv_eq_of_hasDerivAt ?_ ?_
  · exact ((hg _).comp x (differentiableAt_apply 0 x)).mul
      ((hf _).comp x ((contDiff_tail (n := 1)).differentiable one_ne_zero x))
  · simp only [line_zero_apply_zero, tail_line_zero]
    have h : HasDerivAt g (deriv g (x 0)) (x 0 + 0) := by
      rw [add_zero]
      exact (hg _).hasDerivAt
    have h1 := h.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add (x 0))
    rw [mul_one] at h1
    exact h1.mul_const _

/-- The smeared dipole conserves charge. -/
theorem sum_partialDeriv_dipoleCurrent (hp : ContDiff ℝ 2 p) (x : FourVector) :
    ∑ μ, partialDeriv μ (fun y => dipoleCurrent p χ y μ) x = 0 := by
  have hχ : ContDiff ℝ 2 (χ.normed volume) := χ.contDiff_normed
  have hχd : Differentiable ℝ (χ.normed volume) := hχ.differentiable two_ne_zero
  have hdχ : ∀ i, Differentiable ℝ (partialDeriv i (χ.normed volume)) := fun i =>
    (contDiff_partialDeriv (n := 1) hχ).differentiable one_ne_zero
  have hp1 : ∀ i, Differentiable ℝ fun t => p t i := fun i =>
    (contDiff_pi.1 hp i).differentiable two_ne_zero
  have hp2 : ∀ i, Differentiable ℝ fun t => deriv p t i := fun i =>
    (contDiff_pi.1 hp.deriv' i).differentiable one_ne_zero
  have hd : ∀ i : Fin 3, deriv (fun t => p t i) = fun t => deriv p t i := fun i => by
    funext t
    rw [deriv_pi fun j => differentiableAt_pi.1 (hp.differentiable two_ne_zero t) j]
  have ht : ∀ i : Fin 3, DifferentiableAt ℝ (fun z : FourVector =>
      p (z 0) i * partialDeriv i (χ.normed volume) (Fin.tail z)) x := fun i =>
    ((hp1 i _).comp x (differentiableAt_apply 0 x)).mul
      ((hdχ i _).comp x ((contDiff_tail (n := 1)).differentiable one_ne_zero x))
  have h0 : partialDeriv 0 (fun y => dipoleCurrent p χ y 0) x
      = -∑ i : Fin 3, deriv p (x 0) i * partialDeriv i (χ.normed volume) (Fin.tail x) := by
    simp only [dipoleCurrent, Fin.cons_zero]
    rw [partialDeriv_neg, partialDeriv_sum fun i _ => ht i]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
    rw [partialDeriv_zero_time_mul_space (hp1 i) (hdχ i), hd]
  have hi : ∀ i : Fin 3, partialDeriv i.succ (fun y => dipoleCurrent p χ y i.succ) x
      = deriv p (x 0) i * partialDeriv i (χ.normed volume) (Fin.tail x) := fun i => by
    simp only [dipoleCurrent, Fin.cons_succ]
    exact partialDeriv_succ_time_mul_space (hp2 i) hχd i x
  rw [Fin.sum_univ_succ, h0]
  simp only [hi, neg_add_cancel]

/-- The retarded potential of the smeared dipole solves Maxwell's equations. -/
theorem solvesMaxwell_dipoleCurrent (hp : ContDiff ℝ 3 p) :
    SolvesMaxwell (dipoleCurrent p χ) (retardedSolution (dipoleCurrent p χ)) :=
  solvesMaxwell_retardedSolution (contDiff_dipoleCurrent χ hp)
    (spatiallySupported_dipoleCurrent χ p)
    (sum_partialDeriv_dipoleCurrent χ (hp.of_le (by norm_num)))

/-! ### The limit of a point dipole -/

variable {ι : Type*} {l : Filter ι} {φ : ι → ContDiffBump (0 : ℝ³)} {h : ℝ³ → ℝ} {y : ℝ³}

/-- Shrinking bumps reproduce the value of a function at a point of continuity. -/
theorem tendsto_integral_mul_normed (hφ : Tendsto (fun n => (φ n).rOut) l (𝓝 0))
    (hm : AEStronglyMeasurable h volume) (hc : ContinuousAt h y) :
    Tendsto (fun n => ∫ z, h z * (φ n).normed volume (y - z)) l (𝓝 (h y)) := by
  have h1 := ContDiffBump.convolution_tendsto_right (μ := (volume : Measure ℝ³)) (φ := φ)
    (g := fun _ => h) (k := fun _ => y) (x₀ := y) (z₀ := h y) (l := l) hφ
    (Eventually.of_forall fun _ => hm) (hc.tendsto.comp tendsto_snd) tendsto_const_nhds
  refine h1.congr fun n => ?_
  rw [convolution_lsmul_swap]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [smul_eq_mul, mul_comm])

/-- The same for the derivative of the bumps: it reproduces the derivative of the function. -/
theorem tendsto_integral_mul_partialDeriv_normed (hφ : Tendsto (fun n => (φ n).rOut) l (𝓝 0))
    (hy : y ≠ 0) (hh : ∀ z ≠ 0, ContDiffAt ℝ 1 h z) (i : Fin 3) :
    Tendsto (fun n => ∫ z, h z * partialDeriv i ((φ n).normed volume) (y - z)) l
      (𝓝 (partialDeriv i h y)) := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  -- a cutoff that removes the singularity at the origin
  set ψ : ContDiffBump y := ⟨‖y‖ / 4, ‖y‖ / 2, by positivity, by linarith⟩ with hψ
  set H : ℝ³ → ℝ := fun z => ψ z * h z with hH
  have hHc : ContDiff ℝ 1 H := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · have h0 : (ψ : ℝ³ → ℝ) =ᶠ[𝓝 0] 0 := by
        rw [← notMem_tsupport_iff_eventuallyEq, ψ.tsupport_eq, mem_closedBall, dist_zero_left,
          not_le]
        change ‖y‖ / 2 < ‖y‖
        linarith
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (h0.mono fun w hw => ?_)
      simp only [hH, hw, Pi.zero_apply, zero_mul]
    · exact ψ.contDiffAt.mul (hh z hz)
  have heq : H =ᶠ[𝓝 y] h := by
    filter_upwards [ψ.eventuallyEq_one] with z hz
    simp only [hH, hz, Pi.one_apply, one_mul]
  have hD := tendsto_integral_mul_normed (h := partialDeriv i H) (y := y) hφ
    (continuous_partialDeriv hHc).aestronglyMeasurable
    (continuous_partialDeriv hHc).continuousAt
  rw [partialDeriv_congr_of_eventuallyEq heq] at hD
  refine hD.congr' ?_
  filter_upwards [hφ.eventually_lt_const (show (0 : ℝ) < ‖y‖ / 4 by positivity)] with n hn
  set χ := (φ n).normed volume with hχ
  have hχc : ContDiff ℝ 1 χ := (φ n).contDiff_normed
  have hχs : HasCompactSupport χ := (φ n).hasCompactSupport_normed
  set g : ℝ³ → ℝ := fun z => χ (y - z) with hg
  have hgc : ContDiff ℝ 1 g := hχc.comp (contDiff_const.sub contDiff_id)
  have hgs : HasCompactSupport g := hχs.comp_homeomorph (Homeomorph.subLeft y)
  have hgd : ∀ z, partialDeriv i g z = -partialDeriv i χ (y - z) := fun z =>
    partialDeriv_comp_const_sub (hχc.differentiable one_ne_zero) y z i
  have h1 := integral_mul_partialDeriv hHc hgc hgs i
  have h2 : ∫ z, H z * partialDeriv i g z = -∫ z, h z * partialDeriv i χ (y - z) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hgd, mul_neg, neg_inj]
    by_cases hz : y - z ∈ closedBall (0 : ℝ³) (φ n).rOut
    · have h3 : z ∈ closedBall y ψ.rIn := by
        rw [mem_closedBall, dist_comm, dist_eq_norm]
        rw [mem_closedBall_zero_iff] at hz
        exact hz.trans hn.le
      simp only [hH, ψ.one_of_mem_closedBall h3, one_mul]
    · have h3 : partialDeriv i χ (y - z) = 0 := by
        have h4 : χ =ᶠ[𝓝 (y - z)] 0 := by
          rw [← notMem_tsupport_iff_eventuallyEq, hχ, (φ n).tsupport_normed_eq]
          exact hz
        rw [partialDeriv_congr_of_eventuallyEq (g := fun _ => (0 : ℝ)) h4, partialDeriv_const]
      rw [h3, mul_zero, mul_zero]
  rw [h2, neg_inj] at h1
  exact h1.symm

/-- The derivative of `F(t, y)` with respect to `y` at fixed time. -/
theorem partialDeriv_slice {F : FourVector → ℝ} {t : ℝ} {z : ℝ³}
    (hF : DifferentiableAt ℝ F (Fin.cons t z)) (i : Fin 3) :
    partialDeriv i (fun w : ℝ³ => F (Fin.cons t w)) z = partialDeriv i.succ F (Fin.cons t z) := by
  have hc : HasFDerivAt (fun w : ℝ³ => (Fin.cons t w : FourVector)) spaceEmbedding z := by
    have : (fun w : ℝ³ => (Fin.cons t w : FourVector))
        = fun w => spaceEmbedding w + Pi.single 0 t := by
      funext w μ
      refine Fin.cases ?_ (fun k => ?_) μ <;> simp [Fin.succ_ne_zero]
    rw [this]
    exact spaceEmbedding.hasFDerivAt.add_const _
  have h : HasFDerivAt (fun w : ℝ³ => F (Fin.cons t w))
      ((fderiv ℝ F (Fin.cons t z)).comp spaceEmbedding) z := hF.hasFDerivAt.comp z hc
  rw [partialDeriv, h.fderiv, ContinuousLinearMap.comp_apply, spaceEmbedding_single]
  rfl

/-- **The point dipole is the limit of smooth sources**: at every event off the origin the retarded
potential of the polarization `p(t) χ(y)` tends to the dipole potential as the support of `χ`
shrinks to the origin. -/
theorem tendsto_retardedSolution_dipoleCurrent (hp : ContDiff ℝ 1 p)
    (hφ : Tendsto (fun n => (φ n).rOut) l (𝓝 0)) {x : FourVector}
    (hx : (Fin.tail x : ℝ³) ≠ 0) :
    Tendsto (fun n => retardedSolution (dipoleCurrent p (φ n)) x) l (𝓝 (dipolePotential p x)) := by
  set y : ℝ³ := Fin.tail x with hy
  have hxy : (Fin.cons (x 0) y : FourVector) = x := Fin.cons_self_tail x
  have hpc : ∀ i, Continuous fun t => p t i := fun i => (contDiff_pi.1 hp i).continuous
  have hp'c : Continuous (deriv p) := hp.continuous_deriv le_rfl
  have hsphere : ∀ (f : ℝ → ℝ) (z : ℝ³),
      sphericalWave (fun s => f s / (4 * π)) (Fin.cons (x 0) z)
        = newtonKernel z * f (x 0 - radius z) := by
    intro f z
    simp only [sphericalWave, Fin.cons_zero, Fin.tail_cons, newtonKernel]
    ring
  have hshift : ∀ z : ℝ³, (x - lightShift z) 0 = x 0 - radius z
      ∧ Fin.tail (x - lightShift z) = y - z := fun z =>
    ⟨by rw [Pi.sub_apply, lightShift_zero_apply], by rw [tail_sub, tail_lightShift]⟩
  -- the spatial components
  have hspace : ∀ i : Fin 3, Tendsto
      (fun n => retardedSolution (dipoleCurrent p (φ n)) x i.succ) l
      (𝓝 (dipolePotential p x i.succ)) := by
    intro i
    set h : ℝ³ → ℝ := fun z => newtonKernel z * deriv p (x 0 - radius z) i with hh
    have hm : AEStronglyMeasurable h volume :=
      (measurable_newtonKernel.mul (((continuous_apply i).comp hp'c).comp
        (continuous_const.sub continuous_radius)).measurable).aestronglyMeasurable
    have hc : ContinuousAt h y := by
      have hr : radius y ≠ 0 := (radius_pos hx).ne'
      have h1 : ContinuousAt newtonKernel y :=
        continuousAt_const.div (continuousAt_const.mul continuous_radius.continuousAt)
          (mul_ne_zero (mul_ne_zero four_ne_zero Real.pi_ne_zero) hr)
      exact h1.mul (((continuous_apply i).comp hp'c).comp
        (continuous_const.sub continuous_radius)).continuousAt
    have hlim := (tendsto_integral_mul_normed (φ := φ) hφ hm hc).neg
    have e1 : ∀ n, retardedSolution (dipoleCurrent p (φ n)) x i.succ
        = -∫ z, h z * (φ n).normed volume (y - z) := by
      intro n
      have hs : metricSign i.succ = -1 := by fin_cases i <;> rfl
      rw [retardedSolution, hs, neg_one_mul, retardedPotential]
      refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun z => ?_))
      simp only [dipoleCurrent, Fin.cons_succ, (hshift z).1, (hshift z).2, smul_eq_mul, hh]
      ring
    have e2 : dipolePotential p x i.succ = -h y := by
      have h1 : partialDeriv 0 (dipoleWave p i) x = _ :=
        partialDeriv_zero_sphericalWave (contDiff_dipoleProfile hp i) hx
      have h2 := hsphere (fun s => deriv p s i) y
      rw [hxy] at h2
      simp only [dipolePotential, Fin.cons_succ, h1,
        deriv_dipoleProfile (hp.differentiable one_ne_zero), h2, hh]
    rw [e2]
    exact hlim.congr fun n => (e1 n).symm
  -- the time component
  have htime : Tendsto (fun n => retardedSolution (dipoleCurrent p (φ n)) x 0) l
      (𝓝 (dipolePotential p x 0)) := by
    set h : Fin 3 → ℝ³ → ℝ := fun i z => newtonKernel z * p (x 0 - radius z) i with hh
    have hw : ∀ i : Fin 3, h i = fun z => dipoleWave p i (Fin.cons (x 0) z) := fun i => by
      funext z
      exact (hsphere (fun s => p s i) z).symm
    have hsm : ∀ i, ∀ z : ℝ³, z ≠ 0 → ContDiffAt ℝ 1 (h i) z := by
      intro i z hz
      rw [hw]
      have hz' : (Fin.tail (Fin.cons (x 0) z : FourVector) : ℝ³) ≠ 0 := by rwa [Fin.tail_cons]
      have hc : ContDiff ℝ 1 fun w : ℝ³ => (Fin.cons (x 0) w : FourVector) := by
        refine contDiff_pi.2 fun μ => ?_
        refine Fin.cases ?_ (fun k => ?_) μ
        · exact contDiff_const
        · exact contDiff_pi.1 contDiff_id k
      exact (contDiffAt_dipoleWave hp i hz').comp z hc.contDiffAt
    have hlim := (tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      tendsto_integral_mul_partialDeriv_normed (φ := φ) hφ hx (hsm i) i).neg
    have e1 : ∀ n, retardedSolution (dipoleCurrent p (φ n)) x 0
        = -∑ i : Fin 3, ∫ z, h i z * partialDeriv i ((φ n).normed volume) (y - z) := by
      intro n
      have hχ : ContDiff ℝ 1 ((φ n).normed volume) := (φ n).contDiff_normed
      have hint : ∀ i : Fin 3, Integrable fun z =>
          h i z * partialDeriv i ((φ n).normed volume) (y - z) := by
        intro i
        have h1 : Continuous fun z => p (x 0 - radius z) i
            * partialDeriv i ((φ n).normed volume) (y - z) :=
          ((hpc i).comp (continuous_const.sub continuous_radius)).mul
            ((continuous_partialDeriv hχ).comp (continuous_const.sub continuous_id))
        have h2 : HasCompactSupport fun z => p (x 0 - radius z) i
            * partialDeriv i ((φ n).normed volume) (y - z) :=
          ((hasCompactSupport_partialDeriv (φ n).hasCompactSupport_normed).comp_homeomorph
            (Homeomorph.subLeft y)).mul_left
        refine (integrable_newtonKernel_mul h1 h2).congr (ae_of_all _ fun z => ?_)
        simp only [hh, mul_assoc]
      rw [retardedSolution, show metricSign 0 = 1 from rfl, one_mul, retardedPotential,
        ← integral_finsetSum _ fun i _ => hint i, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [dipoleCurrent, Fin.cons_zero, (hshift z).1, (hshift z).2, smul_eq_mul, hh,
        mul_neg, Finset.mul_sum, mul_assoc]
    have e2 : dipolePotential p x 0 = -∑ i : Fin 3, partialDeriv i (h i) y := by
      simp only [dipolePotential, Fin.cons_zero]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
      have hd : DifferentiableAt ℝ (dipoleWave p i) (Fin.cons (x 0) y) := by
        rw [hxy]
        exact (contDiffAt_dipoleWave hp i hx).differentiableAt one_ne_zero
      rw [hw, partialDeriv_slice hd, hxy]
    rw [e2]
    exact hlim.congr fun n => (e1 n).symm
  exact tendsto_pi_nhds.2 fun μ => Fin.cases htime hspace μ

end PhysicsMath.Electromagnetism.Radiation

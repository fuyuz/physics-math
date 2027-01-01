module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# A bound particle that is hit by a pulse

A particle of mass `m` on an isotropic spring, `m x'' = -mω² x + F(t)`, that is at rest at the
equilibrium long before the force acts, has long after it the energy

`‖∫ F(t) e^{iωt} dt‖² / (2m)`:

only the part of the force at the frequency of the oscillator is felt.

## Physical assumptions
Newton's second law. The system is an input: a restoring force `-mω² x` and an external force `F`
that does not depend on the motion.

## Main definitions
- `IsPulseMotion m ω F x v`
- `pulseEnergy m ω x v`: kinetic and potential energy
- `pulseTransfer m ω F`: `‖∫ F(t) e^{iωt} dt‖²/(2m)`

## Main results
- `IsPulseMotion.tendsto_pulseEnergy`: **the energy after the pulse**
- `exists_isPulseMotion`: the motion exists

## References
- N. Bohr, *On the theory of the decrease of velocity of moving electrified particles on passing
  through matter*, Philos. Mag. **25**, 10 (1913)
-/

@[expose] public section

open MeasureTheory Filter Set Matrix
open scoped Topology

namespace PhysicsMath.AtomicPhysics.StoppingPower

variable {ι : Type*} [Fintype ι] {m ω : ℝ} {F x v : ℝ → ι → ℝ}

/-- The position `x` and velocity `v` of a particle of mass `m` on a spring of frequency `ω` that
is hit by the force `F`, and that is at rest at the origin for `t → -∞`. -/
structure IsPulseMotion (m ω : ℝ) (F x v : ℝ → ι → ℝ) : Prop where
  /-- `v` is the velocity. -/
  hasDerivAt_position : ∀ t, HasDerivAt x (v t) t
  /-- Newton's second law `m v' = F - mω² x`. -/
  hasDerivAt_velocity : ∀ t, HasDerivAt v (m⁻¹ • F t - ω ^ 2 • x t) t
  /-- At the origin in the remote past. -/
  tendsto_position : Tendsto x atBot (𝓝 0)
  /-- At rest in the remote past. -/
  tendsto_velocity : Tendsto v atBot (𝓝 0)

/-- The energy of the bound particle. -/
noncomputable def pulseEnergy (m ω : ℝ) (x v : ℝ → ι → ℝ) (t : ℝ) : ℝ :=
  m / 2 * (v t ⬝ᵥ v t) + m * ω ^ 2 / 2 * (x t ⬝ᵥ x t)

/-- `‖∫ F(t) e^{iωt} dt‖²/(2m)`, summed over the components. -/
noncomputable def pulseTransfer (m ω : ℝ) (F : ℝ → ι → ℝ) : ℝ :=
  (∑ i, Complex.normSq (∫ t : ℝ, Complex.exp (Complex.I * (ω * t : ℝ)) * (F t i : ℂ))) / (2 * m)

private theorem integrable_cexp_mul {f : ℝ → ℝ} (hf : Integrable f) (ω : ℝ) :
    Integrable fun t : ℝ => Complex.exp (Complex.I * (ω * t : ℝ)) * (f t : ℂ) := by
  refine hf.ofReal.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun t => ?_)
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private theorem normSq_integral_neg_freq (f : ℝ → ℝ) (ω : ℝ) :
    Complex.normSq (∫ t : ℝ, Complex.exp (Complex.I * (-ω * t : ℝ)) * (f t : ℂ))
      = Complex.normSq (∫ t : ℝ, Complex.exp (Complex.I * (ω * t : ℝ)) * (f t : ℂ)) := by
  rw [← Complex.normSq_conj, ← integral_conj]
  congr 2
  funext t
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  congr 2
  push_cast
  ring

private theorem hasDerivAt_cexp_freq (ω t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (ω * s : ℝ)))
      (Complex.exp (Complex.I * (ω * t : ℝ)) * (Complex.I * ω)) t := by
  have h := (((hasDerivAt_id' t).const_mul ω).ofReal_comp.const_mul Complex.I).cexp
  rwa [mul_one] at h

private theorem norm_cexp_freq (ω t : ℝ) : ‖Complex.exp (Complex.I * (ω * t : ℝ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- **The energy after the pulse** tends to `‖∫ F(t) e^{iωt} dt‖²/(2m)`. -/
theorem IsPulseMotion.tendsto_pulseEnergy (h : IsPulseMotion m ω F x v) (hm : m ≠ 0)
    (hF : ∀ i, Integrable fun t => F t i) :
    Tendsto (pulseEnergy m ω x v) atTop (𝓝 (pulseTransfer m ω F)) := by
  -- the complex amplitude `(v + iωx) e^{-iωt}` of each component
  set z : ι → ℝ → ℂ := fun i t =>
    ((v t i : ℂ) + Complex.I * ω * x t i) * Complex.exp (Complex.I * (-ω * t : ℝ)) with hz
  set g : ι → ℝ → ℂ := fun i t =>
    (m : ℂ)⁻¹ * (Complex.exp (Complex.I * (-ω * t : ℝ)) * (F t i : ℂ)) with hg
  have hgi : ∀ i, Integrable (g i) := fun i => (integrable_cexp_mul (hF i) (-ω)).const_mul _
  have hd : ∀ i t, HasDerivAt (z i) (g i t) t := by
    intro i t
    have hx := (hasDerivAt_pi.1 (h.hasDerivAt_position t) i).ofReal_comp
    have hv := (hasDerivAt_pi.1 (h.hasDerivAt_velocity t) i).ofReal_comp
    refine ((hv.add (hx.const_mul (Complex.I * ω))).mul
      (hasDerivAt_cexp_freq (-ω) t)).congr_deriv ?_
    simp only [hg, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    linear_combination (-((ω : ℂ) ^ 2 * (x t i : ℂ)
      * Complex.exp (Complex.I * (-(ω : ℂ) * t)))) * Complex.I_sq
  have hbot : ∀ i, Tendsto (z i) atBot (𝓝 0) := by
    intro i
    have hx := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_pi_nhds.1 h.tendsto_position i)
    have hv := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_pi_nhds.1 h.tendsto_velocity i)
    have h0 := (hv.add (hx.const_mul (Complex.I * ω))).norm
    rw [Complex.ofReal_zero, mul_zero, add_zero, norm_zero] at h0
    refine squeeze_zero_norm (fun t => ?_) h0
    rw [hz, norm_mul, norm_cexp_freq, mul_one]
    simp only [Function.comp_apply, le_refl]
  have htop : ∀ i, Tendsto (z i) atTop (𝓝 (∫ t, g i t)) := by
    intro i
    have h1 := (aecover_Iic (μ := volume) (l := atTop) (b := fun t : ℝ => t)
      tendsto_id).integral_tendsto_of_countably_generated (hgi i)
    refine h1.congr fun t => ?_
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun s _ => hd i s) (hgi i).integrableOn (hbot i),
      sub_zero]
  have hnorm : ∀ i t, Complex.normSq (z i t) = v t i ^ 2 + ω ^ 2 * x t i ^ 2 := by
    intro i t
    have e : (v t i : ℂ) + Complex.I * ω * x t i = (v t i : ℂ) + (ω * x t i : ℝ) * Complex.I := by
      push_cast
      ring
    rw [hz, map_mul, e, Complex.normSq_add_mul_I, Complex.normSq_eq_norm_sq, norm_cexp_freq]
    ring
  have hlim := (tendsto_finsetSum Finset.univ fun i _ =>
    (Complex.continuous_normSq.tendsto _).comp (htop i)).const_mul (m / 2)
  have e : m / 2 * ∑ i, Complex.normSq (∫ t, g i t) = pulseTransfer m ω F := by
    have e1 : ∀ i, Complex.normSq (∫ t, g i t) = (m ^ 2)⁻¹
        * Complex.normSq (∫ t : ℝ, Complex.exp (Complex.I * (ω * t : ℝ)) * (F t i : ℂ)) := by
      intro i
      rw [hg, integral_const_mul, map_mul, map_inv₀, Complex.normSq_ofReal, ← sq,
        normSq_integral_neg_freq]
    simp only [e1]
    rw [pulseTransfer, ← Finset.mul_sum]
    field_simp
  rw [e] at hlim
  refine hlim.congr fun t => ?_
  simp only [Function.comp_apply, hnorm, pulseEnergy, dotProduct, ← sq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem exists_scalar {f : ℝ → ℝ} (hf : Continuous f) (hfi : Integrable f) (hω : ω ≠ 0)
    (m : ℝ) : ∃ x v : ℝ → ℝ, (∀ t, HasDerivAt x (v t) t) ∧
      (∀ t, HasDerivAt v (m⁻¹ * f t - ω ^ 2 * x t) t) ∧ Tendsto x atBot (𝓝 0) ∧
        Tendsto v atBot (𝓝 0) := by
  set g : ℝ → ℂ := fun t => Complex.exp (Complex.I * (-ω * t : ℝ)) * ((m⁻¹ * f t : ℝ) : ℂ)
    with hg
  have hgc : Continuous g := by
    rw [hg]
    fun_prop
  have hgi : Integrable g := integrable_cexp_mul (hfi.const_mul m⁻¹) (-ω)
  set z : ℝ → ℂ := fun t => ∫ s in Iic t, g s with hz
  have hzd : ∀ t, HasDerivAt z (g t) t := by
    intro t
    have e : z = fun u => (∫ s in Iic 0, g s) + ∫ s in (0 : ℝ)..u, g s := by
      funext u
      have h := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := u) hgi.integrableOn
        hgi.integrableOn
      simp only [hz, ← h]
      ring
    rw [e]
    exact (intervalIntegral.integral_hasDerivAt_right hgi.intervalIntegrable
      hgc.aestronglyMeasurable.stronglyMeasurableAtFilter hgc.continuousAt).const_add _
  have hz0 : Tendsto z atBot (𝓝 0) := by
    have h := (intervalIntegral_tendsto_integral_Iic (μ := volume) (f := g) 0 hgi.integrableOn
      tendsto_id).const_sub (∫ s in Iic 0, g s)
    rw [sub_self] at h
    refine h.congr fun t => ?_
    simp only [id_eq]
    rw [← intervalIntegral.integral_Iic_sub_Iic (a := t) (b := 0) hgi.integrableOn
      hgi.integrableOn]
    simp only [hz, sub_sub_cancel]
  set y : ℝ → ℂ := fun t => z t * Complex.exp (Complex.I * (ω * t : ℝ)) with hy
  have hyd : ∀ t, HasDerivAt y (((m⁻¹ * f t : ℝ) : ℂ) + Complex.I * ω * y t) t := by
    intro t
    refine ((hzd t).mul (hasDerivAt_cexp_freq ω t)).congr_deriv ?_
    have e : Complex.exp (Complex.I * (-ω * t : ℝ)) * Complex.exp (Complex.I * (ω * t : ℝ))
        = 1 := by
      rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, neg_mul, neg_add_cancel,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    simp only [hg, hy]
    linear_combination ((m⁻¹ * f t : ℝ) : ℂ) * e
  have hy0 : Tendsto y atBot (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) (by simpa using hz0.norm)
    rw [hy, norm_mul, norm_cexp_freq, mul_one]
  have hre : ∀ t, HasDerivAt (fun s => (y s).re) (m⁻¹ * f t - ω * (y t).im) t := by
    intro t
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hyd t)).congr_deriv ?_
    simp [Complex.mul_re, sub_eq_add_neg]
  have him : ∀ t, HasDerivAt (fun s => (y s).im) (ω * (y t).re) t := by
    intro t
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hyd t)).congr_deriv ?_
    simp only [Complex.imCLM_apply, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re]
    ring
  refine ⟨fun t => (y t).im / ω, fun t => (y t).re, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · refine ((him t).div_const ω).congr_deriv ?_
    rw [mul_div_cancel_left₀ _ hω]
  · refine (hre t).congr_deriv ?_
    field_simp
  · simpa using ((Complex.continuous_im.tendsto 0).comp hy0).div_const ω
  · exact (Complex.continuous_re.tendsto 0).comp hy0

omit [Fintype ι] in
/-- **The motion exists** for a continuous integrable force and `ω ≠ 0`. -/
theorem exists_isPulseMotion (m : ℝ) (hω : ω ≠ 0) (hc : ∀ i, Continuous fun t => F t i)
    (hi : ∀ i, Integrable fun t => F t i) : ∃ x v : ℝ → ι → ℝ, IsPulseMotion m ω F x v := by
  choose x v hx hv hx0 hv0 using fun i => exists_scalar (hc i) (hi i) hω m
  exact ⟨fun t i => x i t, fun t i => v i t,
    { hasDerivAt_position := fun t => hasDerivAt_pi.2 fun i => hx i t
      hasDerivAt_velocity := fun t => hasDerivAt_pi.2 fun i => by
        simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hv i t
      tendsto_position := tendsto_pi_nhds.2 hx0
      tendsto_velocity := tendsto_pi_nhds.2 hv0 }⟩

end PhysicsMath.AtomicPhysics.StoppingPower

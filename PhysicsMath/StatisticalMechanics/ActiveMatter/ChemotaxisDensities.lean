module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import PhysicsMath.Mathematics.PlaneKernel
public import PhysicsMath.StatisticalMechanics.ActiveMatter.Chemotaxis

/-!
# Densities of compact support in the Keller–Segel model

Every non-negative twice continuously differentiable density of compact support in the plane
decays fast enough (`IsDecayingDensity`). So there are such densities with every positive mass,
and the identity `∫ |x|² ∂ₜρ = 4M (1 - χM/(8π))` speaks about them.

This concerns one time. No solution of the equations in time is constructed.

## Main results
- `isDecayingDensity_of_hasCompactSupport`
- `exists_isDecayingDensity`
-/

@[expose] public section

open Real MeasureTheory Set Function
open scoped Convolution

namespace PhysicsMath.StatisticalMechanics.ActiveMatter

open Mathematics

variable {ρ : ℝ × ℝ → ℝ}

/-- Newton's integral with a locally integrable kernel: it converges, and it is as smooth as the
density. -/
private theorem newton_integral {K : ℝ × ℝ → ℝ} (hK : LocallyIntegrable K)
    (hρ : ContDiff ℝ 2 ρ) (hs : HasCompactSupport ρ) :
    (∀ x, Integrable fun y => K (x - y) * ρ y) ∧
      ContDiff ℝ 2 fun x => ∫ y, K (x - y) * ρ y := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume.prod volume : Measure (ℝ × ℝ)).IsAddHaarMeasure)
  refine ⟨fun x => ?_, ?_⟩
  · exact (hs.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hK hρ.continuous
      x).integrable_swap
  · have h := hs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) (μ := volume) hK hρ
    have e : (fun x => ∫ y, K (x - y) * ρ y)
        = convolution K ρ (ContinuousLinearMap.mul ℝ ℝ) volume :=
      funext fun x => (convolution_eq_swap (ContinuousLinearMap.mul ℝ ℝ)).symm
    rwa [e]

/-- The interaction of a compactly supported density with itself through a locally integrable
kernel, weighted by a continuous function, is integrable. -/
private theorem integrable_pair {K w : ℝ × ℝ → ℝ} (hK : LocallyIntegrable K)
    (hρ : Continuous ρ) (hs : HasCompactSupport ρ) (hw : Continuous w) :
    Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => w z.1 * ρ z.1 * (K (z.1 - z.2) * ρ z.2))
      (volume.prod volume) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume.prod volume : Measure (ℝ × ℝ)).IsAddHaarMeasure)
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  -- only differences of points of the support matter, so the kernel may be cut off
  set K' := (Metric.closedBall (0 : ℝ × ℝ) (R + R)).indicator K with hK'
  have hK'i : Integrable K' :=
    (hK.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have hρi : Integrable ρ := hρ.integrable_of_hasCompactSupport hs
  have h1 := hρi.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (ν := volume)
    (μ := volume) hK'i
  have hwρ : Continuous fun x => w x * ρ x := hw.mul hρ
  obtain ⟨C, hC⟩ := hs.mul_left.exists_bound_of_continuous (f := fun x => w x * ρ x) hwρ
  have h2 := h1.bdd_mul (c := C) (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => w z.1 * ρ z.1)
    (hwρ.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun z => hC z.1)
  refine h2.congr (ae_of_all _ fun z => ?_)
  simp only [ContinuousLinearMap.mul_apply']
  rcases eq_or_ne (ρ z.1) 0 with h | h
  · simp [h]
  rcases eq_or_ne (ρ z.2) 0 with h' | h'
  · simp [h']
  have hz : z.1 - z.2 ∈ Metric.closedBall (0 : ℝ × ℝ) (R + R) := by
    have a := hR (subset_tsupport ρ h)
    have b := hR (subset_tsupport ρ h')
    rw [mem_closedBall_zero_iff] at a b ⊢
    exact (norm_sub_le _ _).trans (add_le_add a b)
  rw [hK', indicator_of_mem hz]
  ring

/-- **A non-negative `C²` density of compact support decays fast enough**, so its total mass,
second moment, Newton's integrals and the interaction are all finite. -/
theorem isDecayingDensity_of_hasCompactSupport (χ : ℝ) (hρ : ContDiff ℝ 2 ρ)
    (hs : HasCompactSupport ρ) (h0 : ∀ x, 0 ≤ ρ x) : IsDecayingDensity χ ρ := by
  have n₁ := newton_integral locallyIntegrable_fst_div_sq hρ hs
  have n₂ := newton_integral locallyIntegrable_snd_div_sq hρ hs
  have hc₁ : ContDiff ℝ 1 fun x => (chemicalGradient ρ x).1 :=
    contDiff_const.mul (n₁.2.of_le one_le_two)
  have hc₂ : ContDiff ℝ 1 fun x => (chemicalGradient ρ x).2 :=
    contDiff_const.mul (n₂.2.of_le one_le_two)
  have hd : ∀ v : ℝ × ℝ, ContDiff ℝ 1 fun x => fderiv ℝ ρ x v := fun v =>
    (hρ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hρd : ∀ v : ℝ × ℝ, HasCompactSupport fun x => fderiv ℝ ρ x v := fun v =>
    hs.fderiv_apply ℝ v
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le one_le_two
  have hf₁ : ContDiff ℝ 1 (chemotacticFlux₁ χ ρ) :=
    (hd _).sub ((contDiff_const.mul hρ1).mul hc₁)
  have hf₂ : ContDiff ℝ 1 (chemotacticFlux₂ χ ρ) :=
    (hd _).sub ((contDiff_const.mul hρ1).mul hc₂)
  have hs₁ : HasCompactSupport (chemotacticFlux₁ χ ρ) :=
    (hρd (1, 0)).sub (hs.mul_left.mul_right (f' := fun x => (chemicalGradient ρ x).1))
  have hs₂ : HasCompactSupport (chemotacticFlux₂ χ ρ) :=
    (hρd (0, 1)).sub (hs.mul_left.mul_right (f' := fun x => (chemicalGradient ρ x).2))
  have hq : Continuous sqRadius := by
    unfold sqRadius
    fun_prop
  -- continuous functions of compact support, times continuous weights
  have hi : ∀ {w g : ℝ × ℝ → ℝ}, Continuous w → Continuous g → HasCompactSupport g →
      Integrable fun x => w x * g x := fun hw hg hgs =>
    (hw.mul hg).integrable_of_hasCompactSupport hgs.mul_left
  have hdiv : ∀ {g : ℝ × ℝ → ℝ} (v : ℝ × ℝ), ContDiff ℝ 1 g → HasCompactSupport g →
      Continuous (fun x => fderiv ℝ g x v) ∧ HasCompactSupport fun x => fderiv ℝ g x v :=
    fun v hg hgs => ⟨(hg.continuous_fderiv one_ne_zero).clm_apply continuous_const,
      hgs.fderiv_apply ℝ v⟩
  have d₁ := hdiv (1, 0) hf₁ hs₁
  have d₂ := hdiv (0, 1) hf₂ hs₂
  exact
    { nonneg := h0
      differentiable := hρ.differentiable two_ne_zero
      differentiable_flux₁ := hf₁.differentiable one_ne_zero
      differentiable_flux₂ := hf₂.differentiable one_ne_zero
      integrable := hρ.continuous.integrable_of_hasCompactSupport hs
      integrable_moment := hi hq hρ.continuous hs
      integrable_first₁ := hi continuous_fst hρ.continuous hs
      integrable_first₂ := hi continuous_snd hρ.continuous hs
      integrable_grad₁ := hi continuous_fst (hd _).continuous (hρd _)
      integrable_grad₂ := hi continuous_snd (hd _).continuous (hρd _)
      integrable_flux₁ := hf₁.continuous.integrable_of_hasCompactSupport hs₁
      integrable_flux₂ := hf₂.continuous.integrable_of_hasCompactSupport hs₂
      integrable_mul_flux₁ := hi continuous_fst hf₁.continuous hs₁
      integrable_mul_flux₂ := hi continuous_snd hf₂.continuous hs₂
      integrable_moment_flux₁ := hi hq hf₁.continuous hs₁
      integrable_moment_flux₂ := hi hq hf₂.continuous hs₂
      integrable_div₁ := d₁.1.integrable_of_hasCompactSupport d₁.2
      integrable_div₂ := d₂.1.integrable_of_hasCompactSupport d₂.2
      integrable_moment_div₁ := hi hq d₁.1 d₁.2
      integrable_moment_div₂ := hi hq d₂.1 d₂.2
      integrable_newton₁ := n₁.1
      integrable_newton₂ := n₂.1
      integrable_interaction := by
        refine ((integrable_pair locallyIntegrable_fst_div_sq hρ.continuous hs
          continuous_fst).add (integrable_pair locallyIntegrable_snd_div_sq hρ.continuous hs
          continuous_snd)).congr (ae_of_all _ fun z => ?_)
        simp only [Pi.add_apply, sqRadius, Prod.fst_sub, Prod.snd_sub]
        ring }

/-- **There are decaying densities with every positive mass**: multiples of a bump function. -/
theorem exists_isDecayingDensity (χ : ℝ) {M : ℝ} (hM : 0 < M) :
    ∃ ρ : ℝ × ℝ → ℝ, IsDecayingDensity χ ρ ∧ ∫ x, ρ x = M := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume.prod volume : Measure (ℝ × ℝ)).IsAddHaarMeasure)
  let f : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun x => M * f.normed volume x, isDecayingDensity_of_hasCompactSupport χ
    (contDiff_const.mul f.contDiff_normed) f.hasCompactSupport_normed.mul_left
    fun x => mul_nonneg hM.le (f.nonneg_normed x), ?_⟩
  rw [integral_const_mul, f.integral_normed, mul_one]

end PhysicsMath.StatisticalMechanics.ActiveMatter

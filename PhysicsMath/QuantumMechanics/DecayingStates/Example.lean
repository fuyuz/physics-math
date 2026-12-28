module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import PhysicsMath.QuantumMechanics.DecayingStates.GoldenRule

/-!
# A level that decays

The hypotheses of the golden rule are satisfiable. The continuum consists of the energies
`x ∈ [-Λ, Λ]` with the Lebesgue measure and the coupling is `g(x) = √(Λ - |x|)`, which vanishes at
the ends of the band. The spectral density is `J(E) = max(Λ - |E|, 0)` and the memory kernel
decays as `1/t²`. For `|ε₀| < Λ` the level decays with the positive rate `(2π/ħ)(Λ - |ε₀|)`.

## Main definitions
- `bandModel`

## Main results
- `hasSpectralDensity_bandModel`, `integrableOn_kernel_bandModel`
- `tendsto_norm_sq_amplitude_bandModel`

## References
- K. O. Friedrichs, *On the perturbation of continuous spectra*, Commun. Pure Appl. Math. **1**,
  361 (1948)
-/

@[expose] public section

open MeasureTheory Complex ContinuousLinearMap Filter Set
open scoped Topology Real

namespace PhysicsMath.QuantumMechanics.DecayingStates

open Foundations FriedrichsModel

variable {Λ ε₀ ħ : ℝ}

theorem memLp_bandCoupling (Λ : ℝ) :
    MemLp (fun x : ℝ => ((√(Λ - |x|) : ℝ) : ℂ)) 2 (volume.restrict (Icc (-Λ) Λ)) := by
  refine MemLp.of_bound (by fun_prop) (√Λ) (ae_of_all _ fun x => ?_)
  rw [norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (sub_le_self _ (abs_nonneg x))

/-- **A level at the energy `ε₀` in a band `[-Λ, Λ]`**, coupled with `g(x) = √(Λ - |x|)`. -/
noncomputable def bandModel (Λ ε₀ : ℝ) (hΛ : 0 ≤ Λ) :
    FriedrichsModel Unit ℝ (volume.restrict (Icc (-Λ) Λ)) where
  energy x := max (-Λ) (min x Λ)
  measurable_energy := by fun_prop
  bounded_energy := ⟨Λ, fun _ => abs_le.2 ⟨le_max_left _ _,
    max_le (neg_le_self hΛ) (min_le_right _ _)⟩⟩
  level := ε₀
  shift _ := 0
  form _ := (memLp_bandCoupling Λ).toLp _

/-- The spectral density of the band model. -/
def bandDensity (Λ e : ℝ) : ℝ := max (Λ - |e|) 0

theorem continuous_bandDensity (Λ : ℝ) : Continuous (bandDensity Λ) := by
  unfold bandDensity
  fun_prop

theorem bandDensity_of_mem {e : ℝ} (he : e ∈ Icc (-Λ) Λ) : bandDensity Λ e = Λ - |e| :=
  max_eq_left (sub_nonneg.2 (abs_le.2 he))

theorem bandDensity_of_notMem {e : ℝ} (he : e ∉ Icc (-Λ) Λ) : bandDensity Λ e = 0 :=
  max_eq_right (sub_nonpos.2 (not_le.1 fun h => he (abs_le.1 h)).le)

theorem hasSpectralDensity_bandModel (hΛ : 0 ≤ Λ) :
    (bandModel Λ ε₀ hΛ).HasSpectralDensity (bandDensity Λ) where
  continuous := continuous_bandDensity Λ
  integrable := (continuous_bandDensity Λ).integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc fun _ => bandDensity_of_notMem)
  integral_eq f _ _ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Icc (-Λ) Λ)
      (f := fun e => (bandDensity Λ e : ℂ) * f e) fun e he => by
        rw [bandDensity_of_notMem he, ofReal_zero, zero_mul]]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_bandCoupling Λ).coeFn_toLp, ae_restrict_mem measurableSet_Icc]
      with x hx hmem
    have hE : (bandModel Λ ε₀ hΛ).energy x = x := by
      change max (-Λ) (min x Λ) = x
      rw [min_eq_left hmem.2, max_eq_right hmem.1]
    have hg : (bandModel Λ ε₀ hΛ).form () x = ((√(Λ - |x|) : ℝ) : ℂ) := hx
    rw [hE, hg, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← ofReal_pow,
      Real.sq_sqrt (sub_nonneg.2 (abs_le.2 hmem)), bandDensity_of_mem hmem]

/-- The Fourier integral of the triangle. -/
theorem integral_triangle_mul_exp (hΛ : 0 ≤ Λ) {k : ℝ} (hk : k ≠ 0) :
    ∫ x in (-Λ)..Λ, ((Λ - |x| : ℝ) : ℂ) * cexp ((-(x * k) : ℝ) * I)
      = ((2 * (1 - Real.cos (Λ * k)) / k ^ 2 : ℝ) : ℂ) := by
  set F : ℝ → ℂ := fun x => ((Λ - |x| : ℝ) : ℂ) * cexp ((-(x * k) : ℝ) * I) with hF
  have hFc : Continuous F := by fun_prop
  have hcos : ∫ x in (0 : ℝ)..Λ, (Λ - x) * Real.cos (x * k)
      = (1 - Real.cos (Λ * k)) / k ^ 2 := by
    have hd : ∀ x, HasDerivAt
        (fun x => (Λ - x) * Real.sin (x * k) / k - Real.cos (x * k) / k ^ 2)
        ((Λ - x) * Real.cos (x * k)) x := by
      intro x
      have h1 : HasDerivAt (fun x => x * k) k x := by
        simpa using (hasDerivAt_id x).mul_const k
      refine (((((hasDerivAt_id x).const_sub Λ).mul h1.sin).div_const k).sub
        (h1.cos.div_const (k ^ 2))).congr_deriv ?_
      simp only [id]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [sub_self, zero_mul, zero_div, zero_mul, Real.sin_zero, Real.cos_zero, mul_zero,
      zero_div]
    ring
  have hneg : ∫ x in (-Λ)..0, F x = ∫ x in (0 : ℝ)..Λ, F (-x) := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  have hF' : Continuous fun x => F (-x) := hFc.comp continuous_neg
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hFc.intervalIntegrable _ _) (hFc.intervalIntegrable _ _), hneg,
    ← intervalIntegral.integral_add (hF'.intervalIntegrable _ _) (hFc.intervalIntegrable _ _),
    mul_div_assoc, ← hcos, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hΛ] at hx
  simp only [hF, abs_neg, abs_of_nonneg hx.1]
  have h2 : cexp ((-(-x * k) : ℝ) * I) + cexp ((-(x * k) : ℝ) * I)
      = 2 * ((Real.cos (x * k) : ℝ) : ℂ) := by
    rw [ofReal_cos, two_cos]
    congr 2
    · push_cast
      ring
    · push_cast
      ring
  rw [← mul_add, h2]
  push_cast
  ring

/-- The memory kernel of the band model decays as `1/t²`. -/
theorem norm_kernelEntry_bandModel_le (hΛ : 0 ≤ Λ) (hħ : 0 < ħ) {u : ℝ} (hu : u ≠ 0) :
    ‖(bandModel Λ ε₀ hΛ).kernelEntry ħ u () ()‖ ≤ 4 * ħ ^ 2 / u ^ 2 := by
  set k := u / ħ with hk
  have hk0 : k ≠ 0 := div_ne_zero hu hħ.ne'
  have h : (bandModel Λ ε₀ hΛ).kernelEntry ħ u () ()
      = cexp ((ε₀ * k : ℝ) * I) * ((2 * (1 - Real.cos (Λ * k)) / k ^ 2 : ℝ) : ℂ) := by
    set f : ℝ → ℂ := fun e => cexp ((-((e - ε₀) * u / ħ) : ℝ) * I) with hf
    have h1 : (bandModel Λ ε₀ hΛ).kernelEntry ħ u () ()
        = ∫ x, (‖(bandModel Λ ε₀ hΛ).form () x‖ ^ 2 : ℂ) * f ((bandModel Λ ε₀ hΛ).energy x)
          ∂(volume.restrict (Icc (-Λ) Λ)) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hf, conj_mul']
      rfl
    rw [h1, (hasSpectralDensity_bandModel hΛ).integral_eq f (by fun_prop)
        ⟨1, fun e => (norm_exp_ofReal_mul_I _).le⟩,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-Λ) Λ)
        fun e he => by rw [bandDensity_of_notMem he, ofReal_zero, zero_mul],
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hΛ),
      ← integral_triangle_mul_exp hΛ hk0, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (neg_le_self hΛ)] at hx
    have hexp : f x = cexp ((ε₀ * k : ℝ) * I) * cexp ((-(x * k) : ℝ) * I) := by
      simp only [hf, hk]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [bandDensity_of_mem hx, hexp]
    ring
  have hcos : 2 * (1 - Real.cos (Λ * k)) ≤ 4 := by linarith [Real.neg_one_le_cos (Λ * k)]
  have hnn : 0 ≤ 2 * (1 - Real.cos (Λ * k)) := by linarith [Real.cos_le_one (Λ * k)]
  rw [h, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real,
    Real.norm_of_nonneg (div_nonneg hnn (sq_nonneg k))]
  refine (div_le_div_of_nonneg_right hcos (sq_nonneg k)).trans_eq ?_
  rw [hk, div_pow, div_div_eq_mul_div]

theorem integrableOn_kernel_bandModel (hΛ : 0 ≤ Λ) (hħ : 0 < ħ) :
    IntegrableOn ((bandModel Λ ε₀ hΛ).kernel ħ) (Ioi 0) := by
  set M := bandModel Λ ε₀ hΛ with hM
  have hc := M.continuous_kernel ħ
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union (hc.integrableOn_Ioc) ?_
  have hdom : IntegrableOn (fun u : ℝ => 4 * ħ ^ 2 * u ^ (-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
  refine Integrable.mono' hdom hc.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
  have hu0 : 0 < u := one_pos.trans hu
  have h1 : ‖M.kernel ħ u‖ ≤ ‖M.kernelEntry ħ u () ()‖ := by
    refine opNorm_le_bound _ (norm_nonneg _) fun a => le_of_eq ?_
    have : M.kernel ħ u a = M.kernelEntry ħ u () () • a := by
      ext ⟨⟩
      simp [kernel_apply]
    rw [this, norm_smul]
  refine h1.trans ((norm_kernelEntry_bandModel_le hΛ hħ hu0.ne').trans_eq ?_)
  rw [Real.rpow_neg hu0.le, Real.rpow_two, div_eq_mul_inv]

/-- **The level of the band model decays** with the rate `(2π/ħ)(Λ - |ε₀|)`, which is positive
for a level inside the band. -/
theorem tendsto_norm_sq_amplitude_bandModel (hħ : 0 < ħ) (hε : |ε₀| ≤ Λ)
    {ψ : ℝ → ℝ → Space Unit (volume.restrict (Icc (-Λ) Λ))} {b₀ : EuclideanSpace ℂ Unit}
    (hψ : ∀ lam, IsSchrodingerEvolution ħ
      ((bandModel Λ ε₀ ((abs_nonneg _).trans hε)).hamiltonian lam) (ψ lam))
    (h0 : ∀ lam, ψ lam 0 = discreteState b₀) {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun lam => ‖(ψ lam (τ / lam ^ 2)).fst‖ ^ 2) (𝓝[≠] 0)
      (𝓝 (Real.exp (-(2 * π / ħ * (Λ - |ε₀|) * τ)) * ‖b₀‖ ^ 2)) := by
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans hε
  have h := tendsto_norm_sq_amplitude (hasSpectralDensity_bandModel hΛ)
    (integrableOn_kernel_bandModel hΛ hħ) hψ h0 hτ
  rwa [bandDensity_of_mem (e := (bandModel Λ ε₀ hΛ).level) (abs_le.1 hε)] at h

end PhysicsMath.QuantumMechanics.DecayingStates

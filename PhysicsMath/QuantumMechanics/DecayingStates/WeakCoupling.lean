module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.VolterraLimit
public import PhysicsMath.ParticlePhysics.NeutralMesons.Basic
public import PhysicsMath.QuantumMechanics.DecayingStates.Basic
public import PhysicsMath.QuantumMechanics.DecayingStates.ShortTimes

/-!
# Weak coupling and long times: exponential decay

Let the memory kernel `K` be integrable on `[0, ∞)` and `G = ∫₀^∞ K`. In the limit of weak
coupling and long times, `λ → 0` with `τ = λ² t` fixed (van Hove), the amplitudes of a state that
starts in the discrete levels tend to

`b(τ/λ²) → e^{-τ (iδ/ħ + G/ħ²)} b(0)`,

uniformly for `τ` in bounded intervals. The operator `G + G†` is positive. Hence the limit solves
`iħ c' = (M - iΓ/2) c` with `M = δ - (i/2ħ)(G - G†)` and `Γ = (G + G†)/ħ ≥ 0`: the equation of
decaying states that is an input in `ParticlePhysics/NeutralMesons`.

## Physical assumptions
The Schrödinger equation; the Hamiltonian of `Basic.lean` is an input. Integrability of the memory
kernel is a property of the model, see `Example.lean`.

## Main definitions
- `FriedrichsModel.decayIntegral`: `G`
- `FriedrichsModel.massOperator`, `FriedrichsModel.widthOperator`: `M` and `Γ`

## Main results
- `FriedrichsModel.tendstoUniformlyOn_amplitude`: **the limit**
- `FriedrichsModel.isPositive_widthOperator`,
  `FriedrichsModel.isDecayEvolution_limitAmplitude`

## Not covered
Positive temperature, a general system coupled to a bath (Davies), and times longer than of order
`1/λ²`.

## References
- V. Weisskopf, E. Wigner, *Berechnung der natürlichen Linienbreite auf Grund der Diracschen
  Lichttheorie*, Z. Phys. **63**, 54 (1930)
- L. van Hove, *Quantum-mechanical perturbations giving rise to a statistical transport equation*,
  Physica **21**, 517 (1954)
- E. B. Davies, *Markovian master equations*, Commun. Math. Phys. **39**, 91 (1974) (a general
  system, not covered)
-/

@[expose] public section

open MeasureTheory Complex ContinuousLinearMap Filter Set NormedSpace
open PhysicsMath.Mathematics PhysicsMath.ParticlePhysics.NeutralMesons
open scoped InnerProductSpace ComplexConjugate Topology

namespace PhysicsMath.QuantumMechanics.DecayingStates

open Foundations OpenSystems

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] {μ : Measure X}

namespace FriedrichsModel

variable (M : FriedrichsModel ι X μ) (ħ : ℝ)

/-- `G = ∫₀^∞ K(t) dt`. -/
noncomputable def decayIntegral : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  ∫ t in Ioi 0, M.kernel ħ t

/-- The generator `iδ/ħ + G/ħ²` of the limit. -/
noncomputable def limitGenerator : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  (I / ħ) • M.shiftOperator + ((ħ : ℂ) ^ 2)⁻¹ • M.decayIntegral ħ

/-- The limit `c(τ) = e^{-τ (iδ/ħ + G/ħ²)} b₀` of the amplitudes. -/
noncomputable def limitAmplitude (b₀ : EuclideanSpace ℂ ι) (τ : ℝ) : EuclideanSpace ℂ ι :=
  exp (τ • -M.limitGenerator ħ) b₀

theorem limitAmplitude_zero (b₀ : EuclideanSpace ℂ ι) : M.limitAmplitude ħ b₀ 0 = b₀ := by
  rw [limitAmplitude, zero_smul ℝ (-M.limitGenerator ħ), NormedSpace.exp_zero, one_apply_eq_self]

theorem hasDerivAt_limitAmplitude (b₀ : EuclideanSpace ℂ ι) (τ : ℝ) :
    HasDerivAt (M.limitAmplitude ħ b₀) (-M.limitGenerator ħ (M.limitAmplitude ħ b₀ τ)) τ := by
  exact ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) b₀).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt τ
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-M.limitGenerator ħ) τ)

/-- `∫₀^{s/λ²} f → ∫₀^∞ f` as `λ → 0`, for `s > 0`. -/
private theorem tendsto_intervalIntegral_div_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : IntegrableOn f (Ioi 0)) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun lam : ℝ => ∫ t in (0 : ℝ)..s / lam ^ 2, f t) (𝓝[≠] 0)
      (𝓝 (∫ t in Ioi 0, f t)) := by
  have h2 : Tendsto (fun lam : ℝ => lam ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun lam : ℝ => lam ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_pow 2 : Continuous fun x : ℝ => x ^ 2).tendsto 0
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with lam (hlam : lam ≠ 0)
      exact sq_pos_of_ne_zero hlam
  exact (intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_id).comp
    ((tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop hs)

/-- **The Volterra equation in the slow time** `τ = λ² t` for the amplitudes of a solution that
starts in the discrete levels. -/
private theorem amplitude_div_sq_eq_volterra {lam : ℝ} {ψ : ℝ → Space ι μ}
    {b₀ : EuclideanSpace ℂ ι} (hψ : IsSchrodingerEvolution ħ (M.hamiltonian lam) ψ)
    (h0 : ψ 0 = discreteState b₀) (hlam : lam ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    M.amplitude ħ ψ (s / lam ^ 2) = b₀
      + (∫ r in (0 : ℝ)..s,
          (restrictScalars ℝ (-(I / ħ) • M.shiftOperator)) (M.amplitude ħ ψ (r / lam ^ 2)))
      + ∫ r in (0 : ℝ)..s, (restrictScalars ℝ (-(((ħ : ℂ) ^ 2)⁻¹ •
          ∫ t in (0 : ℝ)..(s - r) / lam ^ 2, M.kernel ħ t)))
          (M.amplitude ħ ψ (r / lam ^ 2)) := by
  have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hψ.hbar_pos.ne'
  set R : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →
      (EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι) := restrictScalars ℝ with hR
  set F : ℝ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    fun u => ∫ t in (0 : ℝ)..u, M.kernel ħ t with hF
  have hRc : Continuous R := (restrictScalarsL ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι)
    ℝ ℝ).continuous
  set A := R (-(I / ħ) • M.shiftOperator) with hA
  set G : ℝ → EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι :=
    fun s => R (-(((ħ : ℂ) ^ 2)⁻¹ • F (s / lam ^ 2))) with hG
  set β : ℝ → EuclideanSpace ℂ ι := fun τ => M.amplitude ħ ψ (τ / lam ^ 2) with hβ
  change β s = b₀ + (∫ r in (0 : ℝ)..s, A (β r)) + ∫ r in (0 : ℝ)..s, G (s - r) (β r)
  have hbc : Continuous (M.amplitude ħ ψ) := M.continuous_amplitude hψ
  have hβc : Continuous β := hbc.comp (continuous_id.div_const _)
  have hb0 : M.amplitude ħ ψ 0 = b₀ := by
    rw [amplitude, h0, mul_zero, zero_div, ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    rfl
  have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have hl2' : (0 : ℝ) < lam ^ 2 := by positivity
  set b := M.amplitude ħ ψ with hb
  set K' : ℝ → EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι := fun u => R (M.kernel ħ u) with hK'
  have hK'c : Continuous K' := hRc.comp (M.continuous_kernel ħ)
  set m : ℝ → EuclideanSpace ℂ ι := fun t => ∫ q in (0 : ℝ)..t, K' (t - q) (b q) with hm
  have hmc : Continuous m := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := 0) ?_ continuous_id
    have := hbc
    exact (hK'c.comp (continuous_fst.sub continuous_snd)).clm_apply
      (this.comp continuous_snd)
  have hd : ∀ r, HasDerivAt (β)
      (A (β r) - ((ħ : ℂ) ^ 2)⁻¹ • m (r / lam ^ 2)) r := by
    intro r
    have h := (M.hasDerivAt_amplitude hψ (by rw [h0]; rfl) (r / lam ^ 2)).scomp r
      ((hasDerivAt_id r).div_const (lam ^ 2))
    refine h.congr_deriv ?_
    have hm' : m (r / lam ^ 2)
        = ∫ q in (0 : ℝ)..r / lam ^ 2, M.kernel ħ (r / lam ^ 2 - q) (b q) := rfl
    rw [← hm', ← hb, smul_sub]
    simp only [← Complex.coe_smul, smul_smul]
    change _ = (-(I / ħ) • M.shiftOperator (b (r / lam ^ 2))) - _
    have hlam' : (lam : ℂ) ≠ 0 := ofReal_ne_zero.2 hlam
    congr 2
    · push_cast
      field_simp
    · push_cast
      field_simp
  have hint : β s - b₀ = ∫ r in (0 : ℝ)..s,
      (A (β r) - ((ħ : ℂ) ^ 2)⁻¹ • m (r / lam ^ 2)) := by
    have h0' : β 0 = b₀ := by
      simp only [hβ, zero_div, hb0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r), h0']
    have := hβc
    exact Continuous.intervalIntegrable ((A.continuous.comp this).sub
      ((hmc.comp (continuous_id.div_const _)).const_smul (((ħ : ℂ) ^ 2)⁻¹))) _ _
  have hswap : ∫ r in (0 : ℝ)..s, m (r / lam ^ 2)
      = ∫ r in (0 : ℝ)..s, F ((s - r) / lam ^ 2) (β r) := by
    rw [intervalIntegral.integral_comp_div m hl2, zero_div]
    have h := integral_integral_memory hK'c (hbc) (s := s / lam ^ 2)
      (div_nonneg hs hl2'.le)
    change ∫ t in (0 : ℝ)..s / lam ^ 2, m t = _ at h
    have h2 := intervalIntegral.integral_comp_div (a := 0) (b := s)
      (fun q => F (s / lam ^ 2 - q) (b q)) hl2
    rw [zero_div] at h2
    have h3 : ∀ q, (∫ u in (0 : ℝ)..s / lam ^ 2 - q, K' u) (b q)
        = F (s / lam ^ 2 - q) (b q) := by
      intro q
      rw [ContinuousLinearMap.intervalIntegral_apply (hK'c.intervalIntegrable _ _), hF,
        ContinuousLinearMap.intervalIntegral_apply
          ((M.continuous_kernel ħ).intervalIntegrable _ _)]
      rfl
    simp only [h3] at h
    rw [h, ← h2]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [hβ, sub_div]
  have hcont1 : IntervalIntegrable (fun r => A (β r)) volume 0 s := by
    have := hβc
    exact Continuous.intervalIntegrable (A.continuous.comp this) _ _
  have hcont2 : IntervalIntegrable (fun r => ((ħ : ℂ) ^ 2)⁻¹ • m (r / lam ^ 2)) volume 0 s :=
    Continuous.intervalIntegrable
      ((hmc.comp (continuous_id.div_const _)).const_smul (((ħ : ℂ) ^ 2)⁻¹)) _ _
  have hG' : ∫ r in (0 : ℝ)..s, G (s - r) (β r)
      = -(((ħ : ℂ) ^ 2)⁻¹ • ∫ r in (0 : ℝ)..s, m (r / lam ^ 2)) := by
    rw [hswap, ← intervalIntegral.integral_smul, ← intervalIntegral.integral_neg]
    rfl
  rw [intervalIntegral.integral_sub hcont1 hcont2, intervalIntegral.integral_smul] at hint
  rw [hG', add_assoc, ← sub_eq_add_neg, ← hint, add_sub_cancel]

/-- **The limit of weak coupling and long times** (van Hove): for solutions `ψ λ` of the
Schrödinger equation that start in the discrete levels with the amplitudes `b₀`,
`b(τ/λ²) → e^{-τ (iδ/ħ + G/ħ²)} b₀` as `λ → 0`, uniformly on bounded intervals of `τ`. -/
theorem tendstoUniformlyOn_amplitude (hK : IntegrableOn (M.kernel ħ) (Ioi 0))
    {ψ : ℝ → ℝ → Space ι μ} {b₀ : EuclideanSpace ℂ ι}
    (hψ : ∀ lam, IsSchrodingerEvolution ħ (M.hamiltonian lam) (ψ lam))
    (h0 : ∀ lam, ψ lam 0 = discreteState b₀) (T : ℝ) :
    TendstoUniformlyOn (fun lam τ => M.amplitude ħ (ψ lam) (τ / lam ^ 2))
      (M.limitAmplitude ħ b₀) (𝓝[≠] 0) (Icc 0 T) := by
  have hħ : 0 < ħ := (hψ 0).hbar_pos
  have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
  -- the real-linear operators of the Volterra equation
  set R : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →
      (EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι) := restrictScalars ℝ with hR
  set F : ℝ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    fun u => ∫ t in (0 : ℝ)..u, M.kernel ħ t with hF
  have hFc : Continuous F := intervalIntegral.continuous_primitive
    (fun _ _ => (M.continuous_kernel ħ).intervalIntegrable _ _) 0
  have hRc : Continuous R := (restrictScalarsL ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι)
    ℝ ℝ).continuous
  set A := R (-(I / ħ) • M.shiftOperator) with hA
  set G₀ := R (-(((ħ : ℂ) ^ 2)⁻¹ • M.decayIntegral ħ)) with hG₀
  set G : ℝ → ℝ → EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι :=
    fun lam s => R (-(((ħ : ℂ) ^ 2)⁻¹ • F (s / lam ^ 2))) with hG
  set β : ℝ → ℝ → EuclideanSpace ℂ ι := fun lam τ => M.amplitude ħ (ψ lam) (τ / lam ^ 2) with hβ
  have hGc : ∀ lam, Continuous (G lam) := fun lam =>
    hRc.comp ((hFc.comp (continuous_id.div_const _)).const_smul (((ħ : ℂ) ^ 2)⁻¹)).neg
  have hbc : ∀ lam, Continuous (M.amplitude ħ (ψ lam)) := fun lam =>
    M.continuous_amplitude (hψ lam)
  have hβc : ∀ lam, Continuous (β lam) := fun lam => (hbc lam).comp (continuous_id.div_const _)
  have hb0 : ∀ lam, M.amplitude ħ (ψ lam) 0 = b₀ := fun lam => by
    rw [amplitude, h0, mul_zero, zero_div, ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    rfl
  have heq : ∀ᶠ lam in 𝓝[≠] (0 : ℝ), ∀ s ∈ Icc 0 T,
      β lam s = b₀ + (∫ r in (0 : ℝ)..s, A (β lam r))
        + ∫ r in (0 : ℝ)..s, G lam (s - r) (β lam r) := by
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : lam ≠ 0) s hs
    exact M.amplitude_div_sq_eq_volterra ħ (hψ lam) (h0 lam) hlam hs.1
  have hceq : ∀ s ∈ Icc 0 T, M.limitAmplitude ħ b₀ s
      = b₀ + ∫ r in (0 : ℝ)..s, (A + G₀) (M.limitAmplitude ħ b₀ r) := by
    intro s _
    have hd : ∀ r, HasDerivAt (M.limitAmplitude ħ b₀)
        ((A + G₀) (M.limitAmplitude ħ b₀ r)) r := fun r => by
      refine (M.hasDerivAt_limitAmplitude ħ b₀ r).congr_deriv ?_
      change _ = -(I / ħ) • M.shiftOperator _
        + -(((ħ : ℂ) ^ 2)⁻¹ • M.decayIntegral ħ _)
      rw [limitGenerator, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, neg_add,
        neg_smul]
    have hc : Continuous (M.limitAmplitude ħ b₀) :=
      continuous_iff_continuousAt.2 fun r => (hd r).continuousAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      (((A + G₀).continuous.comp hc).intervalIntegrable _ _), limitAmplitude_zero,
      add_sub_cancel]
  have hlim : ∀ s ∈ Ioc 0 T, Tendsto (fun lam => G lam s) (𝓝[≠] 0) (𝓝 G₀) := fun s hs =>
    (hRc.tendsto _).comp
      (((tendsto_intervalIntegral_div_sq hK hs.1).const_smul (((ħ : ℂ) ^ 2)⁻¹)).neg)
  have hbound : ∀ᶠ lam in 𝓝[≠] (0 : ℝ), ∀ s ∈ Icc 0 T,
      ‖G lam s‖ ≤ (ħ ^ 2)⁻¹ * ∫ t in Ioi 0, ‖M.kernel ħ t‖ := by
    refine Eventually.of_forall fun lam s hs => ?_
    have hF' : ‖F (s / lam ^ 2)‖ ≤ ∫ t in Ioi 0, ‖M.kernel ħ t‖ := by
      have hs' : 0 ≤ s / lam ^ 2 := div_nonneg hs.1 (sq_nonneg _)
      refine (intervalIntegral.norm_integral_le_integral_norm hs').trans ?_
      rw [intervalIntegral.integral_of_le hs']
      exact setIntegral_mono_set hK.norm (ae_of_all _ fun _ => norm_nonneg _)
        (ae_of_all _ fun _ hx => hx.1)
    change ‖restrictScalars ℝ (-(((ħ : ℂ) ^ 2)⁻¹ • F (s / lam ^ 2)))‖ ≤ _
    rw [norm_restrictScalars, norm_neg, norm_smul, norm_inv, norm_pow, norm_real,
      Real.norm_of_nonneg hħ.le]
    exact mul_le_mul_of_nonneg_left hF' (by positivity)
  have hβb : ∀ᶠ lam in 𝓝[≠] (0 : ℝ), ∀ s ∈ Icc 0 T, ‖β lam s‖ ≤ ‖b₀‖ := by
    refine Eventually.of_forall fun lam s _ => ?_
    simp only [hβ, amplitude, norm_smul, norm_exp_ofReal_mul_I, one_mul]
    refine (WithLp.norm_fst_le _ _).trans_eq ?_
    rw [(hψ lam).norm_eq _ 0, h0, norm_discreteState]
  exact tendstoUniformlyOn_of_volterra hGc hβc
    (continuous_iff_continuousAt.2 fun r => (M.hasDerivAt_limitAmplitude ħ b₀ r).continuousAt)
    heq hceq hlim hbound hβb

/-! ### The limit is an evolution of decaying states -/

/-- The mass operator `M = δ - (i/2ħ)(G - G†)`: the shifts of the levels. -/
noncomputable def massOperator : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  M.shiftOperator - (I / (2 * ħ)) • (M.decayIntegral ħ - adjoint (M.decayIntegral ħ))

/-- The width operator `Γ = (G + G†)/ħ`. -/
noncomputable def widthOperator : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  (ħ : ℂ)⁻¹ • (M.decayIntegral ħ + adjoint (M.decayIntegral ħ))

theorem isSelfAdjoint_shiftOperator : IsSelfAdjoint M.shiftOperator := by
  refine isSelfAdjoint_iff_isSymmetric.2 fun a c => ?_
  change ⟪M.shiftOperator a, c⟫_ℂ = ⟪a, M.shiftOperator c⟫_ℂ
  simp only [PiLp.inner_apply, shiftOperator_apply, RCLike.inner_apply, map_mul, conj_ofReal]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem isSelfAdjoint_massOperator : IsSelfAdjoint (M.massOperator ħ) := by
  refine isSelfAdjoint_iff_isSymmetric.2 fun a c => ?_
  have hS : ⟪M.shiftOperator a, c⟫_ℂ = ⟪a, M.shiftOperator c⟫_ℂ :=
    M.isSelfAdjoint_shiftOperator.isSymmetric a c
  change ⟪M.massOperator ħ a, c⟫_ℂ = ⟪a, M.massOperator ħ c⟫_ℂ
  simp only [massOperator, _root_.sub_apply, _root_.smul_apply, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, adjoint_inner_left, adjoint_inner_right, map_div₀,
    map_mul, conj_I, conj_ofReal, map_ofNat, hS]
  ring

theorem isSelfAdjoint_widthOperator : IsSelfAdjoint (M.widthOperator ħ) := by
  refine isSelfAdjoint_iff_isSymmetric.2 fun a c => ?_
  change ⟪M.widthOperator ħ a, c⟫_ℂ = ⟪a, M.widthOperator ħ c⟫_ℂ
  simp only [widthOperator, _root_.add_apply, _root_.smul_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, adjoint_inner_left, adjoint_inner_right, map_inv₀,
    conj_ofReal]
  ring

theorem effectiveHamiltonian_eq :
    effectiveHamiltonian (M.massOperator ħ) (M.widthOperator ħ)
      = M.shiftOperator - (I / ħ) • M.decayIntegral ħ := by
  have h : I / 2 * (ħ : ℂ)⁻¹ = I / (2 * ħ) := by ring
  have h' : I / (ħ : ℂ) = I / (2 * ħ) + I / (2 * ħ) := by ring
  rw [effectiveHamiltonian, massOperator, widthOperator, smul_smul, h, h']
  module

/-- **The limit obeys `iħ c' = (M - iΓ/2) c`**, the equation of decaying states. -/
theorem isDecayEvolution_limitAmplitude (hħ : ħ ≠ 0) (b₀ : EuclideanSpace ℂ ι) :
    IsDecayEvolution ħ (M.massOperator ħ) (M.widthOperator ħ) (M.limitAmplitude ħ b₀) := by
  intro t
  refine (M.hasDerivAt_limitAmplitude ħ b₀ t).congr_deriv ?_
  have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ
  have hc : -(I / ħ) * (I / ħ) = -(-((ħ : ℂ) ^ 2)⁻¹) := by
    field_simp
    rw [I_sq, neg_neg]
  have hc' : -(I / ħ) * (I / ħ) = ((ħ : ℂ) ^ 2)⁻¹ := by rw [hc, neg_neg]
  rw [effectiveHamiltonian_eq, limitGenerator, _root_.add_apply, _root_.sub_apply,
    _root_.smul_apply, _root_.smul_apply, _root_.smul_apply, smul_sub, smul_smul, hc', neg_add,
    neg_smul, sub_eq_add_neg]

/-- **The widths are not negative**: `Γ = (G + G†)/ħ ≥ 0`. -/
theorem isPositive_widthOperator (hħ : 0 < ħ) (hK : IntegrableOn (M.kernel ħ) (Ioi 0)) :
    (M.widthOperator ħ).IsPositive := by
  have hsa := M.isSelfAdjoint_widthOperator ħ
  refine isPositive_def.2 ⟨isSelfAdjoint_iff_isSymmetric.1 hsa, fun b₀ => ?_⟩
  -- the norm of the limit does not exceed the initial one
  have hbound : ∀ τ, 0 ≤ τ → ‖M.limitAmplitude ħ b₀ τ‖ ≤ ‖b₀‖ := by
    intro τ hτ
    choose ψ hev h0 using fun lam : ℝ =>
      exists_isSchrodingerEvolution hħ (M.hamiltonian lam) (discreteState (μ := μ) b₀)
    have h := (M.tendstoUniformlyOn_amplitude ħ hK hev h0 τ).tendsto_at ⟨hτ, le_rfl⟩
    refine le_of_tendsto h.norm (Eventually.of_forall fun lam => ?_)
    rw [amplitude, norm_smul, norm_exp_ofReal_mul_I, one_mul]
    refine (WithLp.norm_fst_le _ _).trans_eq ?_
    rw [(hev lam).norm_eq _ 0, h0, norm_discreteState]
  have hdec := M.isDecayEvolution_limitAmplitude ħ hħ.ne' b₀
  have hd := hdec.hasDerivAt_norm_sq (M.isSelfAdjoint_massOperator ħ) hsa 0
  rw [limitAmplitude_zero] at hd
  have hle : -((⟪b₀, M.widthOperator ħ b₀⟫_ℂ).re) / ħ ≤ 0 := by
    refine le_of_tendsto hd.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [zero_add, limitAmplitude_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.le)
      (sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg _) (hbound t ht.le) 2))
  rw [div_le_iff₀ hħ, zero_mul, neg_nonpos] at hle
  have hsym : ⟪M.widthOperator ħ b₀, b₀⟫_ℂ = ⟪b₀, M.widthOperator ħ b₀⟫_ℂ :=
    hsa.isSymmetric _ _
  change 0 ≤ (⟪M.widthOperator ħ b₀, b₀⟫_ℂ).re
  rwa [hsym]

end FriedrichsModel

end PhysicsMath.QuantumMechanics.DecayingStates

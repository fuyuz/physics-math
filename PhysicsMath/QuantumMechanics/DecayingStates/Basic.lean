module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Exponential
public import PhysicsMath.Mathematics.MultiplicationOperator
public import PhysicsMath.QuantumMechanics.Foundations.Postulates

/-!
# Discrete levels coupled to a continuum

The states are vectors of `ℂ^ι ⊕ L²(X, μ)`: amplitudes of finitely many discrete levels and a
wave function of the continuum of final states. The Hamiltonian is `H = H₀ + λV` with

`H₀ (a, φ) = ((ε₀ + λ² δ i) a i, E(x) φ)`, `V (a, φ) = ((⟨g i, φ⟩), ∑ i, a i g i)`,

so that all discrete levels have the energy `ε₀` up to terms of second order, the continuum has
the energies `E(x)`, and `g i ∈ L²` couples the level `i` to the continuum. The energies of the
continuum are bounded, so `H` is a bounded observable.

For a state that starts in the discrete levels the continuum can be eliminated exactly. With
`a(t) = e^{-iε₀t/ħ} b(t)`,

`b'(t) = -(i/ħ) λ² δ b(t) - (λ²/ħ²) ∫₀ᵗ K(t - s) b(s) ds`,
`K i j (t) = ∫ conj(g i) g j e^{-i(E - ε₀)t/ħ} dμ`.

## Physical assumptions
The Schrödinger equation (`IsSchrodingerEvolution`). The Hamiltonian above is an input that
describes the system.

## Main definitions
- `FriedrichsModel`: the energies and couplings
- `FriedrichsModel.hamiltonian`: the observable `H`
- `FriedrichsModel.kernel`: the memory kernel `K`

## Main results
- `FriedrichsModel.hasDerivAt_amplitude`: **the memory equation**

## Not covered
Unbounded energies of the continuum, such as those of photons without a cutoff.

## References
- P. A. M. Dirac, *The quantum theory of the emission and absorption of radiation*, Proc. R. Soc.
  Lond. A **114**, 243 (1927)
- K. O. Friedrichs, *On the perturbation of continuous spectra*, Commun. Pure Appl. Math. **1**,
  361 (1948)
-/

@[expose] public section

open MeasureTheory Complex ContinuousLinearMap PhysicsMath.Mathematics
open scoped InnerProductSpace ComplexConjugate Topology Matrix

namespace PhysicsMath.QuantumMechanics.DecayingStates

open Foundations

/-- **Discrete levels and a continuum.** -/
structure FriedrichsModel (ι X : Type*) [MeasurableSpace X] (μ : Measure X) where
  /-- The energy `E(x)` of the continuum state `x`. -/
  energy : X → ℝ
  measurable_energy : Measurable energy
  /-- The energies of the continuum are bounded. -/
  bounded_energy : ∃ C, ∀ x, |energy x| ≤ C
  /-- The common energy `ε₀` of the discrete levels. -/
  level : ℝ
  /-- The second-order shifts `δ i` of the discrete levels. -/
  shift : ι → ℝ
  /-- The couplings `g i ∈ L²` of the discrete levels to the continuum. -/
  form : ι → Lp ℂ 2 μ

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] {μ : Measure X}

/-- The space of states `ℂ^ι ⊕ L²(X, μ)`. -/
abbrev Space (ι : Type*) {X : Type*} [MeasurableSpace X] (μ : Measure X) :=
  WithLp 2 (EuclideanSpace ℂ ι × Lp ℂ 2 μ)

/-- The state that lies in the discrete levels with the amplitudes `a`. -/
noncomputable def discreteState (a : EuclideanSpace ℂ ι) : Space ι μ := WithLp.toLp 2 (a, 0)

omit [DecidableEq ι] in
theorem norm_discreteState (a : EuclideanSpace ℂ ι) : ‖(discreteState a : Space ι μ)‖ = ‖a‖ :=
  WithLp.norm_toLp_fst 2 _ _ a

namespace FriedrichsModel

variable (M : FriedrichsModel ι X μ)

omit [Fintype ι] [DecidableEq ι] in
theorem isBddMeasurable_energy : IsBddMeasurable fun x => (M.energy x : ℂ) := by
  obtain ⟨C, hC⟩ := M.bounded_energy
  exact ⟨measurable_ofReal.comp M.measurable_energy, C, fun x => by
    rw [norm_real, Real.norm_eq_abs]
    exact hC x⟩

/-- Multiplication by the energies of the continuum. -/
noncomputable def continuumEnergy : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  mulCLM fun x => (M.energy x : ℂ)

theorem inner_mulCLM_real {h : X → ℂ} (hh : IsBddMeasurable h) (hr : ∀ x, conj (h x) = h x)
    (φ ψ : Lp ℂ 2 μ) : ⟪mulCLM h φ, ψ⟫_ℂ = ⟪φ, mulCLM h ψ⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulCLM_ae hh φ, mulCLM_ae hh ψ] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, hr]
  ring

/-- The coupling `a ↦ ∑ i, a i g i` from the discrete levels to the continuum. -/
noncomputable def coupling : EuclideanSpace ℂ ι →L[ℂ] Lp ℂ 2 μ :=
  ∑ i, (EuclideanSpace.proj i).smulRight (M.form i)

omit [DecidableEq ι] in
theorem coupling_apply (a : EuclideanSpace ℂ ι) : M.coupling a = ∑ i, a i • M.form i := by
  simp [coupling]

/-- The energies `(ε₀ + λ² δ i) a i` of the discrete levels. -/
noncomputable def discreteEnergy (lam : ℝ) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun i => ((M.level + lam ^ 2 * M.shift i : ℝ) : ℂ))

theorem discreteEnergy_apply (lam : ℝ) (a : EuclideanSpace ℂ ι) (i : ι) :
    M.discreteEnergy lam a i = ((M.level + lam ^ 2 * M.shift i : ℝ) : ℂ) * a i := by
  rw [discreteEnergy, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

/-- `H₀ + λV` as a bounded operator. -/
noncomputable def hamiltonianCLM (lam : ℝ) : Space ι μ →L[ℂ] Space ι μ :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ (EuclideanSpace ℂ ι) (Lp ℂ 2 μ)
  let a := (ContinuousLinearMap.fst ℂ _ _).comp e.toContinuousLinearMap
  let φ := (ContinuousLinearMap.snd ℂ _ _).comp e.toContinuousLinearMap
  e.symm.toContinuousLinearMap.comp
    (((M.discreteEnergy lam).comp a + (lam : ℂ) • (adjoint M.coupling).comp φ).prod
      (M.continuumEnergy.comp φ + (lam : ℂ) • M.coupling.comp a))

/-- **The Hamiltonian** `H = H₀ + λV`. -/
noncomputable def hamiltonian (lam : ℝ) : Observable (Space ι μ) :=
  ⟨M.hamiltonianCLM lam, by
    refine selfAdjoint.mem_iff.2 (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2
      fun ψ χ => ?_)
    have hD : ∀ a c : EuclideanSpace ℂ ι,
        ⟪M.discreteEnergy lam a, c⟫_ℂ = ⟪a, M.discreteEnergy lam c⟫_ℂ := fun a c => by
      simp only [PiLp.inner_apply, discreteEnergy_apply, RCLike.inner_apply, map_mul,
        conj_ofReal]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hE : ∀ f g : Lp ℂ 2 μ,
        ⟪M.continuumEnergy f, g⟫_ℂ = ⟪f, M.continuumEnergy g⟫_ℂ :=
      inner_mulCLM_real M.isBddMeasurable_energy fun x => conj_ofReal _
    have h1 : ∀ φ : Space ι μ, (M.hamiltonianCLM lam φ).fst
        = M.discreteEnergy lam φ.fst + (lam : ℂ) • adjoint M.coupling φ.snd := fun _ => rfl
    have h2 : ∀ φ : Space ι μ, (M.hamiltonianCLM lam φ).snd
        = M.continuumEnergy φ.snd + (lam : ℂ) • M.coupling φ.fst := fun _ => rfl
    change ⟪M.hamiltonianCLM lam ψ, χ⟫_ℂ = ⟪ψ, M.hamiltonianCLM lam χ⟫_ℂ
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪(M.hamiltonianCLM lam ψ).fst, χ.fst⟫_ℂ + ⟪(M.hamiltonianCLM lam ψ).snd, χ.snd⟫_ℂ
      = ⟪ψ.fst, (M.hamiltonianCLM lam χ).fst⟫_ℂ + ⟪ψ.snd, (M.hamiltonianCLM lam χ).snd⟫_ℂ
    simp only [h1, h2, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_ofReal, adjoint_inner_left, adjoint_inner_right, hD, hE]
    ring⟩

/-- The first component of `H ψ`. -/
theorem hamiltonian_fst (lam : ℝ) (ψ : Space ι μ) :
    ((M.hamiltonian lam : Space ι μ →L[ℂ] Space ι μ) ψ).fst
      = M.discreteEnergy lam ψ.fst + (lam : ℂ) • adjoint M.coupling ψ.snd := rfl

/-- The second component of `H ψ`. -/
theorem hamiltonian_snd (lam : ℝ) (ψ : Space ι μ) :
    ((M.hamiltonian lam : Space ι μ →L[ℂ] Space ι μ) ψ).snd
      = M.continuumEnergy ψ.snd + (lam : ℂ) • M.coupling ψ.fst := rfl

theorem adjoint_coupling_apply (φ : Lp ℂ 2 μ) (i : ι) :
    adjoint M.coupling φ i = ⟪M.form i, φ⟫_ℂ := by
  have h : ⟪EuclideanSpace.single i (1 : ℂ), adjoint M.coupling φ⟫_ℂ = ⟪M.form i, φ⟫_ℂ := by
    rw [adjoint_inner_right, coupling_apply]
    congr 1
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  simpa [EuclideanSpace.inner_single_left] using h

/-! ### The free motion of the continuum -/

/-- The phase `e^{-iE(x)t/ħ}`. -/
noncomputable def phaseFn (ħ t : ℝ) (x : X) : ℂ := cexp ((-(M.energy x * t / ħ) : ℝ) * I)

omit [Fintype ι] [DecidableEq ι] in
private theorem isBddMeasurable_phaseFn (ħ t : ℝ) : IsBddMeasurable (M.phaseFn ħ t) := by
  refine ⟨?_, 1, fun x => (norm_exp_ofReal_mul_I _).le⟩
  have := M.measurable_energy
  unfold phaseFn
  fun_prop

/-- The free motion `φ ↦ e^{-iE t/ħ} φ` of the continuum. -/
noncomputable def freeMotion (ħ t : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := mulCLM (M.phaseFn ħ t)

omit [Fintype ι] [DecidableEq ι] in
private theorem freeMotion_ae (ħ t : ℝ) (φ : Lp ℂ 2 μ) :
    M.freeMotion ħ t φ =ᵐ[μ] fun x => M.phaseFn ħ t x * φ x :=
  mulCLM_ae (M.isBddMeasurable_phaseFn ħ t) φ

omit [Fintype ι] [DecidableEq ι] in
theorem freeMotion_add (ħ s t : ℝ) (φ : Lp ℂ 2 μ) :
    M.freeMotion ħ (s + t) φ = M.freeMotion ħ s (M.freeMotion ħ t φ) := by
  refine Lp.ext ?_
  filter_upwards [M.freeMotion_ae ħ (s + t) φ, M.freeMotion_ae ħ s (M.freeMotion ħ t φ),
    M.freeMotion_ae ħ t φ] with x h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc, phaseFn, phaseFn, phaseFn, ← Complex.exp_add]
  congr 2
  push_cast
  ring

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem freeMotion_zero (ħ : ℝ) (φ : Lp ℂ 2 μ) : M.freeMotion ħ 0 φ = φ := by
  refine Lp.ext ?_
  filter_upwards [M.freeMotion_ae ħ 0 φ] with x hx
  simp [hx, phaseFn]

omit [Fintype ι] [DecidableEq ι] in
theorem inner_freeMotion_left (ħ t : ℝ) (φ ψ : Lp ℂ 2 μ) :
    ⟪M.freeMotion ħ t φ, ψ⟫_ℂ = ⟪φ, M.freeMotion ħ (-t) ψ⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [M.freeMotion_ae ħ t φ, M.freeMotion_ae ħ (-t) ψ] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul]
  have : conj (M.phaseFn ħ t x) = M.phaseFn ħ (-t) x := by
    rw [phaseFn, phaseFn, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I]
    congr 1
    push_cast
    ring
  rw [this]
  ring

/-- The generator `-(i/ħ) E` of the free motion. -/
private noncomputable def freeGenerator (ħ : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (-(I / ħ)) • M.continuumEnergy

omit [Fintype ι] [DecidableEq ι] in
private theorem freeGenerator_freeMotion (ħ t : ℝ) (φ : Lp ℂ 2 μ) :
    (-(I / ħ)) • M.continuumEnergy (M.freeMotion ħ t φ)
      = M.freeMotion ħ t ((-(I / ħ)) • M.continuumEnergy φ) := by
  rw [map_smul]
  congr 1
  have h := mulCLM_mul (ν := μ) M.isBddMeasurable_energy (M.isBddMeasurable_phaseFn ħ t)
  have h' := mulCLM_mul (ν := μ) (M.isBddMeasurable_phaseFn ħ t) M.isBddMeasurable_energy
  rw [mul_comm, h'] at h
  exact (congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ => T φ) h).symm

omit [Fintype ι] [DecidableEq ι] in
/-- The free motion is differentiable in the operator norm. -/
theorem hasDerivAt_freeMotion (ħ t : ℝ) :
    HasDerivAt (M.freeMotion ħ)
      (((-(I / ħ)) • M.continuumEnergy).comp (M.freeMotion ħ t)) t := by
  obtain ⟨C, hC⟩ := M.bounded_energy
  set C' := |C| / |ħ| with hC'
  have hkey : ∀ h : ℝ, C' * |h| ≤ 1 →
      ‖M.freeMotion ħ (t + h) - M.freeMotion ħ t
        - h • ((-(I / ħ)) • M.continuumEnergy).comp (M.freeMotion ħ t)‖ ≤ C' ^ 2 * h ^ 2 := by
    intro h hh
    refine opNorm_le_bound _ (by positivity) fun φ => ?_
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    set χ := M.freeMotion ħ t φ with hχ
    have hE : M.continuumEnergy χ =ᵐ[μ] fun x => (M.energy x : ℂ) * χ x :=
      mulCLM_ae M.isBddMeasurable_energy χ
    have hD : (M.freeMotion ħ (t + h) - M.freeMotion ħ t
          - h • ((-(I / ħ)) • M.continuumEnergy).comp (M.freeMotion ħ t)) φ
        = M.freeMotion ħ h χ - χ - (h : ℂ) • ((-(I / ħ)) • M.continuumEnergy χ) := by
      rw [_root_.sub_apply, _root_.sub_apply, _root_.smul_apply, comp_apply, _root_.smul_apply,
        add_comm t, freeMotion_add, Complex.coe_smul]
      simp only [hχ]
      rfl
    rw [hD]
    filter_upwards [Lp.coeFn_sub (M.freeMotion ħ h χ - χ)
        ((h : ℂ) • ((-(I / ħ)) • M.continuumEnergy χ)),
      Lp.coeFn_sub (M.freeMotion ħ h χ) χ,
      Lp.coeFn_smul (h : ℂ) ((-(I / ħ)) • M.continuumEnergy χ),
      Lp.coeFn_smul (-(I / ħ)) (M.continuumEnergy χ), M.freeMotion_ae ħ h χ, hE,
      M.freeMotion_ae ħ t φ] with x h1 h2 h3 h4 h5 h6 hχx0
    have hχx : ‖χ x‖ = ‖φ x‖ := by
      rw [hχx0, norm_mul, phaseFn, norm_exp_ofReal_mul_I, one_mul]
    set z : ℂ := (-(M.energy x * h / ħ) : ℝ) * I with hz
    have hval : (M.freeMotion ħ h χ - χ - (h : ℂ) • ((-(I / ħ)) • M.continuumEnergy χ)) x
        = (cexp z - 1 - z) * χ x := by
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, Pi.smul_apply, h5, h6,
        phaseFn, ← hz, smul_eq_mul, smul_eq_mul, hz]
      push_cast
      ring
    have hznorm : ‖z‖ ≤ C' * |h| := by
      rw [hz, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_mul,
        hC', div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((hC x).trans (le_abs_self C)) (abs_nonneg h)) (abs_nonneg ħ)
    rw [hval, norm_mul, hχx]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_exp_sub_one_sub_id_le (hznorm.trans hh)).trans ?_
    rw [← sq_abs h, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hznorm 2
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ => h ^ 2) ?_
    (Asymptotics.isLittleO_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound (C' ^ 2) ?_
  have hsmall : ∀ᶠ h : ℝ in 𝓝 0, C' * |h| ≤ 1 := by
    have : Filter.Tendsto (fun h : ℝ => C' * |h|) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun h : ℝ => C' * |h| := by fun_prop
      simpa using hc.tendsto 0
    exact this.eventually_le_const one_pos
  filter_upwards [hsmall] with h hh
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
  exact hkey h hh

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_freeMotion (ħ : ℝ) : Continuous (M.freeMotion ħ) :=
  continuous_iff_continuousAt.2 fun t => (M.hasDerivAt_freeMotion ħ t).continuousAt

/-! ### The memory kernel -/

/-- The entry `K i j (u) = ∫ conj(g i) g j e^{-i(E - ε₀)u/ħ} dμ` of the memory kernel. -/
noncomputable def kernelEntry (ħ u : ℝ) (i j : ι) : ℂ :=
  ∫ x, conj (M.form i x) * M.form j x * cexp ((-((M.energy x - M.level) * u / ħ) : ℝ) * I) ∂μ

omit [Fintype ι] [DecidableEq ι] in
/-- The kernel is the correlation of the couplings under the free motion of the continuum. -/
theorem kernelEntry_eq_inner (ħ u : ℝ) (i j : ι) :
    M.kernelEntry ħ u i j
      = cexp ((M.level * u / ħ : ℝ) * I) * ⟪M.form i, M.freeMotion ħ u (M.form j)⟫_ℂ := by
  rw [L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [M.freeMotion_ae ħ u (M.form j)] with x hx
  rw [hx, RCLike.inner_apply, phaseFn]
  have : cexp ((-((M.energy x - M.level) * u / ħ) : ℝ) * I)
      = cexp ((M.level * u / ħ : ℝ) * I) * cexp ((-(M.energy x * u / ħ) : ℝ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [this]
  ring

/-- **The memory kernel** `K(u)` as an operator on the amplitudes of the discrete levels. -/
noncomputable def kernel (ħ u : ℝ) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of (M.kernelEntry ħ u))

theorem kernel_apply (ħ u : ℝ) (a : EuclideanSpace ℂ ι) (i : ι) :
    M.kernel ħ u a i = ∑ j, M.kernelEntry ħ u i j * a j := by
  rw [kernel, Matrix.ofLp_toEuclideanCLM]
  rfl

theorem continuous_kernel (ħ : ℝ) : Continuous (M.kernel ħ) := by
  have h : Continuous fun u => Matrix.of (M.kernelEntry ħ u) := by
    refine continuous_matrix fun i j => ?_
    simp only [Matrix.of_apply, kernelEntry_eq_inner]
    have := (M.continuous_freeMotion ħ).clm_apply
      (continuous_const : Continuous fun _ : ℝ => M.form j)
    fun_prop
  exact (LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv.toLinearMap).comp h

/-! ### The memory equation -/

/-- The second-order shifts `δ` as an operator. -/
noncomputable def shiftOperator : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun i => (M.shift i : ℂ))

theorem shiftOperator_apply (a : EuclideanSpace ℂ ι) (i : ι) :
    M.shiftOperator a i = M.shift i * a i := by
  rw [shiftOperator, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

/-- The amplitudes `b(t) = e^{iε₀t/ħ} a(t)` of the discrete levels, without the common phase. -/
noncomputable def amplitude (ħ : ℝ) (ψ : ℝ → Space ι μ) (t : ℝ) : EuclideanSpace ℂ ι :=
  cexp ((M.level * t / ħ : ℝ) * I) • (ψ t).fst

variable {ħ lam : ℝ} {ψ : ℝ → Space ι μ}

private theorem hasDerivAt_components
    (h : IsSchrodingerEvolution ħ (M.hamiltonian lam) ψ) (t : ℝ) :
    HasDerivAt (fun s => (ψ s).fst)
        ((-(I / ħ)) • (M.discreteEnergy lam (ψ t).fst
          + (lam : ℂ) • adjoint M.coupling (ψ t).snd)) t ∧
      HasDerivAt (fun s => (ψ s).snd)
        ((-(I / ħ)) • (M.continuumEnergy (ψ t).snd
          + (lam : ℂ) • M.coupling (ψ t).fst)) t := by
  have hħ : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 h.hbar_pos.ne'
  have hd : HasDerivAt ψ
      ((-(I / ħ)) • (M.hamiltonian lam : Space ι μ →L[ℂ] Space ι μ) (ψ t)) t := by
    refine (h.differentiable t).hasDerivAt.congr_deriv ?_
    have hc : -(I / ħ) * (I * ħ) = 1 := by
      field_simp
      rw [I_sq, neg_neg]
    rw [← h.schrodinger t, smul_smul, hc, one_smul]
  set e := WithLp.prodContinuousLinearEquiv 2 ℂ (EuclideanSpace ℂ ι) (Lp ℂ 2 μ) with he
  constructor
  · exact (((ContinuousLinearMap.fst ℂ _ _).comp
      e.toContinuousLinearMap).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
  · exact (((ContinuousLinearMap.snd ℂ _ _).comp
      e.toContinuousLinearMap).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd

/-- The continuum, seen from the rotating frame of its free motion, is driven by the discrete
levels only. -/
private theorem freeMotion_neg_snd (h : IsSchrodingerEvolution ħ (M.hamiltonian lam) ψ)
    (h0 : (ψ 0).snd = 0) (t : ℝ) :
    M.freeMotion ħ (-t) (ψ t).snd
      = ∫ s in (0 : ℝ)..t, (-(I / ħ) * lam) • M.freeMotion ħ (-s) (M.coupling (ψ s).fst) := by
  have hd : ∀ s, HasDerivAt (fun s => M.freeMotion ħ (-s) (ψ s).snd)
      ((-(I / ħ) * lam) • M.freeMotion ħ (-s) (M.coupling (ψ s).fst)) s := by
    intro s
    have hU : HasDerivAt (fun s => M.freeMotion ħ (-s))
        (-((-(I / ħ)) • M.continuumEnergy).comp (M.freeMotion ħ (-s))) s := by
      have := (M.hasDerivAt_freeMotion ħ (-s)).scomp s (hasDerivAt_neg s)
      rwa [neg_one_smul] at this
    have hc := (((ContinuousLinearMap.restrictScalarsL ℂ (Lp ℂ 2 μ) (Lp ℂ 2 μ) ℝ ℝ).hasFDerivAt
      ).comp_hasDerivAt s hU).clm_apply (M.hasDerivAt_components h s).2
    refine hc.congr_deriv ?_
    change -((-(I / ħ)) • M.continuumEnergy (M.freeMotion ħ (-s) (ψ s).snd))
        + M.freeMotion ħ (-s) ((-(I / ħ)) • (M.continuumEnergy (ψ s).snd
          + (lam : ℂ) • M.coupling (ψ s).fst)) = _
    rw [freeGenerator_freeMotion, smul_add, map_add, neg_add_cancel_left, smul_smul, map_smul]
  have hcont : Continuous fun s => (-(I / ħ) * lam)
      • M.freeMotion ħ (-s) (M.coupling (ψ s).fst) := by
    have h1 : Continuous fun s => M.freeMotion ħ (-s) :=
      (M.continuous_freeMotion ħ).comp continuous_neg
    have h2 : Continuous fun s => M.coupling (ψ s).fst :=
      M.coupling.continuous.comp (continuous_iff_continuousAt.2 fun s =>
        (M.hasDerivAt_components h s).1.continuousAt)
    exact (h1.clm_apply h2).const_smul (-(I / ħ) * lam : ℂ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hcont.intervalIntegrable _ _), h0, map_zero, sub_zero]

/-- The amplitudes are continuous. -/
theorem continuous_amplitude (h : IsSchrodingerEvolution ħ (M.hamiltonian lam) ψ) :
    Continuous (M.amplitude ħ ψ) := by
  have h1 : Continuous fun s => (ψ s).fst := continuous_iff_continuousAt.2 fun s =>
    (M.hasDerivAt_components h s).1.continuousAt
  exact (show Continuous fun s : ℝ => cexp ((M.level * s / ħ : ℝ) * I) by fun_prop).smul h1

/-- **The memory equation**, exact: a state that starts in the discrete levels has amplitudes with
`b' = -(i/ħ) λ² δ b - (λ²/ħ²) ∫₀ᵗ K(t - s) b(s) ds`. -/
theorem hasDerivAt_amplitude (h : IsSchrodingerEvolution ħ (M.hamiltonian lam) ψ)
    (h0 : (ψ 0).snd = 0) (t : ℝ) :
    HasDerivAt (M.amplitude ħ ψ)
      ((-(I / ħ) * (lam : ℂ) ^ 2) • M.shiftOperator (M.amplitude ħ ψ t)
        - ((lam : ℂ) ^ 2 / ħ ^ 2)
          • ∫ s in (0 : ℝ)..t, M.kernel ħ (t - s) (M.amplitude ħ ψ s)) t := by
  have hħ : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 h.hbar_pos.ne'
  set θ : ℝ → ℂ := fun t => cexp ((M.level * t / ħ : ℝ) * I) with hθ
  have hθd : HasDerivAt θ (θ t * ((M.level / ħ : ℝ) * I)) t := by
    have h1 : HasDerivAt (fun t : ℝ => M.level * t / ħ) (M.level / ħ) t := by
      simpa using ((hasDerivAt_id t).const_mul M.level).div_const ħ
    exact (h1.ofReal_comp.mul_const I).cexp
  have hacont : Continuous fun s => (ψ s).fst := continuous_iff_continuousAt.2 fun s =>
    (M.hasDerivAt_components h s).1.continuousAt
  -- the continuum acts on the discrete levels through the kernel
  have hmem : θ t • adjoint M.coupling (ψ t).snd
      = (-(I / ħ) * lam) • ∫ s in (0 : ℝ)..t, M.kernel ħ (t - s) (M.amplitude ħ ψ s) := by
    have hint : IntervalIntegrable (fun s => M.kernel ħ (t - s) (M.amplitude ħ ψ s)) volume 0 t :=
      (((M.continuous_kernel ħ).comp (continuous_const.sub continuous_id)).clm_apply
        (M.continuous_amplitude h)).intervalIntegrable _ _
    have hcontχ : IntervalIntegrable
        (fun s => (-(I / ħ) * lam) • M.freeMotion ħ (-s) (M.coupling (ψ s).fst)) volume 0 t := by
      have h1 : Continuous fun s => M.freeMotion ħ (-s) :=
        (M.continuous_freeMotion ħ).comp continuous_neg
      exact ((h1.clm_apply (M.coupling.continuous.comp hacont)).const_smul
        (-(I / ħ) * lam : ℂ)).intervalIntegrable _ _
    ext i
    have hL : (θ t • adjoint M.coupling (ψ t).snd) i
        = θ t * ⟪M.freeMotion ħ (-t) (M.form i), M.freeMotion ħ (-t) (ψ t).snd⟫_ℂ := by
      rw [PiLp.smul_apply, adjoint_coupling_apply, smul_eq_mul, M.inner_freeMotion_left,
        neg_neg, ← freeMotion_add, add_neg_cancel, freeMotion_zero]
    have hR : (∫ s in (0 : ℝ)..t, M.kernel ħ (t - s) (M.amplitude ħ ψ s)) i
        = ∫ s in (0 : ℝ)..t, M.kernel ħ (t - s) (M.amplitude ħ ψ s) i :=
      ((EuclideanSpace.proj (𝕜 := ℂ) i).intervalIntegral_comp_comm hint).symm
    rw [hL, PiLp.smul_apply, hR, M.freeMotion_neg_snd h h0, smul_eq_mul,
      ← innerSL_apply_apply ℂ, ← (innerSL ℂ _).intervalIntegral_comp_comm hcontχ,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [kernel_apply, coupling_apply, map_sum, map_smul, innerSL_apply_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hK : ⟪M.freeMotion ħ (-t) (M.form i), M.freeMotion ħ (-s) (M.form j)⟫_ℂ
        = ⟪M.form i, M.freeMotion ħ (t - s) (M.form j)⟫_ℂ := by
      rw [M.inner_freeMotion_left, neg_neg, ← freeMotion_add, sub_eq_add_neg]
    have hphase : θ t = cexp ((M.level * (t - s) / ħ : ℝ) * I) * θ s := by
      simp only [hθ]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hK, kernelEntry_eq_inner, amplitude, PiLp.smul_apply, smul_eq_mul, hphase]
    ring
  have hb : M.amplitude ħ ψ = fun s => θ s • (ψ s).fst := rfl
  rw [hb]
  refine (hθd.smul (M.hasDerivAt_components h t).1).congr_deriv ?_
  rw [← hb]
  have hD : M.discreteEnergy lam (ψ t).fst
      = (M.level : ℂ) • (ψ t).fst + (lam : ℂ) ^ 2 • M.shiftOperator (ψ t).fst := by
    ext i
    rw [discreteEnergy_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      shiftOperator_apply, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hbt : M.amplitude ħ ψ t = θ t • (ψ t).fst := rfl
  have key : θ t • ((-(I / ħ)) • ((lam : ℂ) • adjoint M.coupling (ψ t).snd))
      = -(((lam : ℂ) ^ 2 / ħ ^ 2)
        • ∫ s in (0 : ℝ)..t, M.kernel ħ (t - s) (M.amplitude ħ ψ s)) := by
    rw [smul_smul (-(I / ħ)), smul_comm, hmem, smul_smul, ← neg_smul]
    congr 1
    field_simp
    rw [I_sq]
    ring
  rw [hD, smul_add (-(I / ħ)), smul_add (θ t), key, hbt, map_smul]
  have hlvl : θ t • ((-(I / ħ)) • ((M.level : ℂ) • (ψ t).fst
        + (lam : ℂ) ^ 2 • M.shiftOperator (ψ t).fst))
      = -((θ t * ((M.level / ħ : ℝ) * I)) • (ψ t).fst)
        + (-(I / ħ) * (lam : ℂ) ^ 2) • θ t • M.shiftOperator (ψ t).fst := by
    have h1 : -(I / ħ) * M.level * θ t = -(θ t * ((M.level / ħ : ℝ) * I)) := by
      push_cast
      ring
    rw [smul_add, smul_add, smul_smul (-(I / ħ)), smul_smul (θ t), mul_comm (θ t), h1, neg_smul]
    congr 1
    rw [smul_smul (-(I / ħ)), smul_smul (θ t), smul_smul (-(I / ħ) * (lam : ℂ) ^ 2),
      mul_comm (θ t)]
  rw [hlvl]
  abel

end FriedrichsModel

end PhysicsMath.QuantumMechanics.DecayingStates

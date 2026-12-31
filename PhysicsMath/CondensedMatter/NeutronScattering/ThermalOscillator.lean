module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import PhysicsMath.Mathematics.BoseOccupation
public import PhysicsMath.Mathematics.GaussianMonomials
public import PhysicsMath.Optics.QuantumOptics.Completeness

/-!
# The thermal state of an oscillator

A harmonic oscillator at the temperature `T` is in its `n`-th level with the probability
`(1 - q) qⁿ`, `q = e^{-ħω/T}`. The thermal state is also a mixture of coherent states `β` with the
Gaussian weight `e^{-|β|²/ν}/(πν)`, `ν = q/(1 - q)` (the representation of Glauber and
Sudarshan): the parts off the diagonal of the level basis vanish by the phase of `β`. Units with
`k_B = 1`.

## Physical assumptions (inputs and approximations)
- Equilibrium is the Gibbs state of the oscillator.
No new postulate.

## Main definitions
- `oscillatorThermalMean o T D`

## Main results
- `hasSum_thermalWeight_energy`: the weights are those of Boltzmann
- `oscillatorThermalMean_eq_integral_coherent`: **the thermal state as a mixture of coherent
  states**
- `norm_sq_oscillatorThermalMean_le`

The average of the recoil `e^{ikx}` is in `RecoilAverage.lean`.

## References
- R. J. Glauber, *Coherent and incoherent states of the radiation field*, Phys. Rev. **131**, 2766
  (1963), doi 10.1103/PhysRev.131.2766
- E. C. G. Sudarshan, *Equivalence of semiclassical and quantum mechanical descriptions of
  statistical light beams*, Phys. Rev. Lett. **10**, 277 (1963), doi 10.1103/PhysRevLett.10.277
- L. Van Hove, *Correlations in Space and Time and Born Approximation Scattering in Systems of
  Interacting Particles*, Phys. Rev. **95**, 249 (1954), doi 10.1103/PhysRev.95.249
-/

@[expose] public section

open MeasureTheory Real Set
open PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.HarmonicOscillator
  PhysicsMath.Optics.QuantumOptics
open scoped InnerProductSpace ComplexConjugate SchwartzMap NNReal

namespace PhysicsMath.CondensedMatter.NeutronScattering

variable (o : Oscillator) {T : ℝ}

/-- Boltzmann's factor `q = e^{-ħω/T}` of one quantum. -/
noncomputable def boltzmannFactor (T : ℝ) : ℝ := Real.exp (-(o.hbar * o.freq / T))

/-- The **thermal average** `∑ₙ (1 - q) qⁿ ⟨n|D|n⟩` of an operator in the oscillator at the
temperature `T`. -/
noncomputable def oscillatorThermalMean (T : ℝ)
    (D : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) : ℂ :=
  ∑' n : ℕ, ((1 - boltzmannFactor o T) * boltzmannFactor o T ^ n : ℝ)
    * ⟪eigenbasis o n, D (eigenbasis o n)⟫_ℂ

theorem boltzmannFactor_pos (T : ℝ) : 0 < boltzmannFactor o T := Real.exp_pos _

theorem boltzmannFactor_lt_one (hT : 0 < T) : boltzmannFactor o T < 1 :=
  Real.exp_lt_one_iff.2 (neg_neg_of_pos (div_pos (mul_pos o.hbar_pos o.freq_pos) hT))

/-- The weights `(1 - q) qⁿ` are Boltzmann's weights `e^{-Eₙ/T}/Z` of the levels `Eₙ`. -/
theorem hasSum_thermalWeight_energy (hT : 0 < T) (n : ℕ) :
    HasSum (fun m => Real.exp (-(energy o m / T)))
      (Real.exp (-(energy o 0 / T)) / (1 - boltzmannFactor o T))
    ∧ Real.exp (-(energy o n / T)) / (Real.exp (-(energy o 0 / T)) / (1 - boltzmannFactor o T))
      = (1 - boltzmannFactor o T) * boltzmannFactor o T ^ n := by
  have h : ∀ m : ℕ, Real.exp (-(energy o m / T))
      = Real.exp (-(energy o 0 / T)) * boltzmannFactor o T ^ m := by
    intro m
    rw [boltzmannFactor, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    rw [energy, energy, Nat.cast_zero]
    ring
  have h1 : 1 - boltzmannFactor o T ≠ 0 := (sub_pos.2 (boltzmannFactor_lt_one o hT)).ne'
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv (Real.exp (-(energy o 0 / T)))]
    exact ((hasSum_geometric_of_lt_one (boltzmannFactor_pos o T).le
      (boltzmannFactor_lt_one o hT)).mul_left _).congr_fun h
  · rw [h n]
    have := (Real.exp_pos (-(energy o 0 / T))).ne'
    field_simp

private noncomputable def coherentVector (β : ℂ) : Lp ℂ 2 (volume : Measure ℝ) :=
  toL2 (coherentState o β)

private theorem inner_coherentVector_eigenbasis (β : ℂ) (n : ℕ) :
    ⟪coherentVector o β, eigenbasis o n⟫_ℂ
      = (Real.exp (-(‖β‖ ^ 2 / 2)) : ℂ) * (conj β ^ n / Real.sqrt n.factorial) := by
  rw [← inner_conj_symm, coherentVector, inner_eigenbasis_coherentState, map_mul, map_div₀,
    map_pow, ← Complex.exp_conj, map_neg, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.ofReal_exp, Complex.ofReal_neg]

private theorem continuous_coherentVector : Continuous (coherentVector o) := by
  rw [Metric.continuous_iff']
  intro β ε hε
  have h : ∀ γ, ‖coherentVector o γ - coherentVector o β‖ ^ 2
      = 2 - 2 * (⟪coherentVector o γ, coherentVector o β⟫_ℂ).re := by
    intro γ
    rw [@norm_sub_sq ℂ, coherentVector, coherentVector, norm_toL2_coherentState,
      norm_toL2_coherentState, RCLike.re_to_complex]
    ring
  have hc : Continuous fun γ => (⟪coherentVector o γ, coherentVector o β⟫_ℂ).re := by
    have e : ∀ γ, ⟪coherentVector o γ, coherentVector o β⟫_ℂ
        = Complex.exp (-(‖γ‖ ^ 2 / 2 : ℝ) - (‖β‖ ^ 2 / 2 : ℝ) + conj γ * β) := fun γ =>
      inner_coherentState o γ β
    simp only [e]
    fun_prop
  have h1 : (⟪coherentVector o β, coherentVector o β⟫_ℂ).re = 1 := by
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, coherentVector, norm_toL2_coherentState,
      one_pow]
  have h2 : Filter.Tendsto (fun γ => ‖coherentVector o γ - coherentVector o β‖ ^ 2)
      (nhds β) (nhds 0) := by
    simp only [h]
    have := ((hc.tendsto β).const_mul 2).const_sub 2
    rwa [h1, mul_one, sub_self] at this
  filter_upwards [h2.eventually_lt_const (pow_pos hε 2)] with γ hγ
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hγ

/-- The weight of the coherent state `β` in the thermal state, with the mean number `ν` of
quanta: a Gaussian. -/
private noncomputable def glauberWeight (ν : ℝ) (β : ℂ) : ℝ :=
  Real.exp (-(‖β‖ ^ 2 / ν)) / (π * ν)

/-- The thermal weights are those of the coherent states averaged with the Gaussian weight:
`∫ P(β) ⟨β|n⟩⟨ψ|β⟩ d²β = (1 - q) qⁿ ⟨ψ|n⟩`. -/
private theorem integral_glauber_inner {q ν : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hν : ν = q / (1 - q)) (ψ : Lp ℂ 2 (volume : Measure ℝ)) (n : ℕ) :
    ∫ β : ℂ, (glauberWeight ν β : ℂ)
        * (⟪coherentVector o β, eigenbasis o n⟫_ℂ * ⟪ψ, coherentVector o β⟫_ℂ)
      = ((1 - q) * q ^ n : ℝ) * ⟪ψ, eigenbasis o n⟫_ℂ := by
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hν0 : 0 < ν := hν ▸ div_pos hq h1q
  have hsq : 0 < √q := Real.sqrt_pos.2 hq
  have hsqq : √q ^ 2 = q := Real.sq_sqrt hq.le
  -- the function `∑ q^{m/2} ⟨ψ|m⟩ gₘ` and its coefficients
  set c : ℕ → ℂ := fun m => (√q : ℂ) ^ m * ⟪ψ, eigenbasis o m⟫_ℂ with hc
  have hcs : Summable fun m => ‖c m‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => ?_)
      ((eigenbasis o).hasSum_norm_inner_sq ψ).summable
    rw [hc, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hsq.le,
      norm_inner_symm ψ]
    exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hsq.le _) (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ hsq.le (Real.sqrt_le_one.2 hq1.le))) 2
  have horth : Orthonormal ℂ fun m => (memLp_gaussianMonomial m).toLp (gaussianMonomial m) := by
    refine orthonormal_iff_ite.2 fun a b => ?_
    rw [L2.inner_def, ← integral_conj_gaussianMonomial_mul a b]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_gaussianMonomial a).coeFn_toLp,
      (memLp_gaussianMonomial b).coeFn_toLp] with x hx hy
    rw [hx, hy, RCLike.inner_apply, mul_comm]
  -- pointwise convergence
  have hpt : ∀ z : ℂ, HasSum (fun m => c m * gaussianMonomial m z)
      (⟪ψ, coherentVector o ((√q : ℂ) * z)⟫_ℂ
        * (Real.exp (-((1 - q) * ‖z‖ ^ 2 / 2)) / √π : ℝ)) := by
    intro z
    have h := (hasSum_inner_coherentState o (conj ((√q : ℂ) * z)) ψ).mul_left 1
    have h' : HasSum (fun m => ⟪ψ, eigenbasis o m⟫_ℂ
        * ⟪eigenbasis o m, coherentVector o ((√q : ℂ) * z)⟫_ℂ)
        ⟪ψ, coherentVector o ((√q : ℂ) * z)⟫_ℂ :=
      (eigenbasis o).hasSum_inner_mul_inner ψ _
    refine (h'.mul_right _).congr_fun fun m => ?_
    have hn : ‖(√q : ℂ) * z‖ ^ 2 = q * ‖z‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq.le, mul_pow, hsqq]
    have he : Real.exp (-(‖z‖ ^ 2 / 2))
        = Real.exp (-(q * ‖z‖ ^ 2 / 2)) * Real.exp (-((1 - q) * ‖z‖ ^ 2 / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hcoef : ⟪eigenbasis o m, coherentVector o ((√q : ℂ) * z)⟫_ℂ
        = (Real.exp (-(q * ‖z‖ ^ 2 / 2)) : ℂ)
          * (((√q : ℂ) * z) ^ m / Real.sqrt m.factorial) := by
      rw [coherentVector, inner_eigenbasis_coherentState, hn, Complex.ofReal_exp,
        Complex.ofReal_neg]
    rw [hcoef, hc, gaussianMonomial, he, Real.sqrt_mul Real.pi_pos.le]
    push_cast
    ring
  set G : ℂ → ℂ := fun z => ⟪ψ, coherentVector o ((√q : ℂ) * z)⟫_ℂ
    * (Real.exp (-((1 - q) * ‖z‖ ^ 2 / 2)) / √π : ℝ) with hG
  have hGc : Continuous G := by
    refine (continuous_const.inner ((continuous_coherentVector o).comp
      (continuous_const.mul continuous_id))).mul ?_
    fun_prop
  -- the coefficient of `gₙ` in `G`
  have hmem : Memℓp c 2 := by
    refine memℓp_gen (hcs.congr fun m => ?_)
    rw [ENNReal.toReal_ofNat, Real.rpow_two]
  set C : lp (fun _ : ℕ => ℂ) 2 := ⟨c, hmem⟩ with hC
  set S : Lp ℂ 2 (volume : Measure ℂ) := horth.orthogonalFamily.linearIsometry C with hS
  have hsum : HasSum (fun m => c m • (memLp_gaussianMonomial m).toLp (gaussianMonomial m)) S :=
    horth.orthogonalFamily.hasSum_linearIsometry C
  have hcoeff : ⟪(memLp_gaussianMonomial n).toLp (gaussianMonomial n), S⟫_ℂ = c n := by
    refine (hsum.mapL (innerSL ℂ ((memLp_gaussianMonomial n).toLp
      (gaussianMonomial n)))).unique ((hasSum_ite_eq n (c n)).congr_fun fun m => ?_)
    rw [innerSL_apply_apply, inner_smul_right, orthonormal_iff_ite.1 horth n m]
    rcases eq_or_ne m n with h | h
    · rw [ite_eq_left h, ite_eq_left h.symm, mul_one, h]
    · rw [ite_eq_right h, ite_eq_right h.symm, mul_zero]
  have hSG : ∀ᵐ z, S z = G z := by
    have hmeas := tendstoInMeasure_of_tendsto_Lp hsum.tendsto_sum_nat
    obtain ⟨φ, hφ, hae⟩ := hmeas.exists_seq_tendsto_ae
    have hpartial : ∀ᵐ z : ℂ, ∀ N : ℕ,
        (∑ m ∈ Finset.range N, c m • (memLp_gaussianMonomial m).toLp (gaussianMonomial m) :
          Lp ℂ 2 volume) z = ∑ m ∈ Finset.range N, c m * gaussianMonomial m z := by
      rw [ae_all_iff]
      intro N
      have hterm : ∀ᵐ z : ℂ, ∀ m,
          (c m • (memLp_gaussianMonomial m).toLp (gaussianMonomial m) : Lp ℂ 2 volume) z
            = c m * gaussianMonomial m z := by
        rw [ae_all_iff]
        intro m
        filter_upwards [Lp.coeFn_smul (c m)
          ((memLp_gaussianMonomial m).toLp (gaussianMonomial m)),
          (memLp_gaussianMonomial m).coeFn_toLp] with z h1 h2
        rw [h1, Pi.smul_apply, h2, smul_eq_mul]
      filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N)
        fun m => c m • (memLp_gaussianMonomial m).toLp (gaussianMonomial m), hterm] with z h1 h2
      rw [h1]
      exact Finset.sum_congr rfl fun m _ => h2 m
    filter_upwards [hae, hpartial] with z hz hp
    refine tendsto_nhds_unique hz ?_
    simp only [hp]
    exact (hpt z).tendsto_sum_nat.comp hφ.tendsto_atTop
  have hint : ∫ z, conj (gaussianMonomial n z) * G z = c n := by
    rw [← hcoeff, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hSG, (memLp_gaussianMonomial n).coeFn_toLp] with z hz hn
    rw [hz, hn, RCLike.inner_apply, mul_comm]
  -- the change of variables `β = √q z`
  set F : ℂ → ℂ := fun β => (glauberWeight ν β : ℂ)
    * (⟪coherentVector o β, eigenbasis o n⟫_ℂ * ⟪ψ, coherentVector o β⟫_ℂ) with hF
  have hFG : ∀ z, F ((√q : ℂ) * z)
      = ((√q : ℂ) ^ n / ν) * (conj (gaussianMonomial n z) * G z) := by
    intro z
    have hn : ‖(√q : ℂ) * z‖ ^ 2 = q * ‖z‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq.le, mul_pow, hsqq]
    have he : Real.exp (-(q * ‖z‖ ^ 2 / ν)) * Real.exp (-(q * ‖z‖ ^ 2 / 2))
        = Real.exp (-(‖z‖ ^ 2 / 2)) * Real.exp (-((1 - q) * ‖z‖ ^ 2 / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [hν]
      field_simp
      ring
    have hπ : (√π : ℂ) ^ 2 = π := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
    have hπ0 : (√π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
    have hfac : (√(n.factorial : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by exact_mod_cast n.factorial_pos))
    have hνC : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hν0.ne'
    rw [hF, hG]
    simp only [glauberWeight, inner_coherentVector_eigenbasis, hn, gaussianMonomial, map_div₀,
      map_mul, map_pow, Complex.conj_ofReal, Real.sqrt_mul Real.pi_pos.le]
    generalize Real.exp (-(q * ‖z‖ ^ 2 / ν)) = a₁ at he ⊢
    generalize Real.exp (-(q * ‖z‖ ^ 2 / 2)) = a₂ at he ⊢
    generalize Real.exp (-(‖z‖ ^ 2 / 2)) = a₃ at he ⊢
    generalize Real.exp (-((1 - q) * ‖z‖ ^ 2 / 2)) = a₄ at he ⊢
    have heC : (a₁ : ℂ) * a₂ = a₃ * a₄ := by exact_mod_cast he
    push_cast
    rw [← hπ]
    field_simp
    linear_combination (√q : ℂ) ^ n * conj z ^ n * ⟪ψ, coherentVector o ((√q : ℂ) * z)⟫_ℂ * heC
  have hscale := Measure.integral_comp_smul (volume : Measure ℂ) F (√q)
  rw [Complex.finrank_real_complex, hsqq, abs_of_pos (inv_pos.2 hq)] at hscale
  simp only [Complex.real_smul, hFG] at hscale
  rw [integral_const_mul, hint] at hscale
  have h : ∫ β, F β = (q : ℂ) * ((√q : ℂ) ^ n / ν * c n) := by
    rw [hscale, Complex.ofReal_inv, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hq.ne')]
  have hqn : (√q : ℂ) ^ n * (√q : ℂ) ^ n = (q : ℂ) ^ n := by
    rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt hq.le]
  rw [h, hc, hν]
  have h1 : (1 : ℂ) - q ≠ 0 := by exact_mod_cast h1q.ne'
  have h2 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  push_cast
  field_simp
  linear_combination ⟪ψ, eigenbasis o n⟫_ℂ * hqn

/-- **The thermal state is a mixture of coherent states**: for every bounded operator the thermal
average is its average over coherent states `β` with the weight `e^{-|β|²/ν}/(πν)`, where
`ν = q/(1 - q)` is the mean number of quanta. -/
theorem oscillatorThermalMean_eq_integral_coherent (hT : 0 < T)
    (D : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :
    let ν := boltzmannFactor o T / (1 - boltzmannFactor o T)
    oscillatorThermalMean o T D
      = ∫ β : ℂ, ((Real.exp (-(‖β‖ ^ 2 / ν)) / (π * ν) : ℝ) : ℂ)
          * ⟪toL2 (coherentState o β), D (toL2 (coherentState o β))⟫_ℂ := by
  intro ν
  set q := boltzmannFactor o T with hqdef
  have hq : 0 < q := boltzmannFactor_pos o T
  have hq1 : q < 1 := boltzmannFactor_lt_one o hT
  have hν0 : 0 < ν := div_pos hq (sub_pos.2 hq1)
  have hw0 : ∀ β, 0 ≤ glauberWeight ν β := fun β =>
    div_nonneg (Real.exp_pos _).le (mul_pos Real.pi_pos hν0).le
  have hwi : Integrable fun β : ℂ => glauberWeight ν β := by
    have h := Complex.integral_exp_neg_mul_rpow (p := 2) (b := ν⁻¹) one_le_two (inv_pos.2 hν0)
    have e : (fun β : ℂ => glauberWeight ν β)
        = fun β : ℂ => Real.exp (-ν⁻¹ * ‖β‖ ^ (2 : ℝ)) / (π * ν) := by
      funext β
      rw [glauberWeight, Real.rpow_two, neg_mul, inv_mul_eq_div]
    rw [e]
    refine (Integrable.of_integral_ne_zero ?_).div_const _
    rw [h]
    exact mul_ne_zero (mul_ne_zero Real.pi_pos.ne'
      (Real.rpow_pos_of_pos (inv_pos.2 hν0) _).ne') (Real.Gamma_pos_of_pos (by norm_num)).ne'
  set v : ℂ → Lp ℂ 2 (volume : Measure ℝ) := coherentVector o with hv
  have hvn : ∀ β, ‖v β‖ = 1 := fun β => norm_toL2_coherentState o β
  have hvc : Continuous v := continuous_coherentVector o
  set f : ℕ → ℂ → ℂ := fun n β => (glauberWeight ν β : ℂ)
    * (⟪v β, eigenbasis o n⟫_ℂ * ⟪eigenbasis o n, D (v β)⟫_ℂ) with hf
  have hfsum : ∀ β, HasSum (fun n => f n β) ((glauberWeight ν β : ℂ) * ⟪v β, D (v β)⟫_ℂ) :=
    fun β => ((eigenbasis o).hasSum_inner_mul_inner (v β) (D (v β))).mul_left _
  have hfm : ∀ n, AEStronglyMeasurable (f n) volume := by
    intro n
    refine Continuous.aestronglyMeasurable ?_
    have hwc : Continuous fun β : ℂ => glauberWeight ν β := by
      unfold glauberWeight
      fun_prop
    exact (Complex.continuous_ofReal.comp hwc).mul
      ((hvc.inner continuous_const).mul (continuous_const.inner (D.continuous.comp hvc)))
  have hbound : ∀ β, ∑' n, ‖f n β‖ₑ ≤ ENNReal.ofReal (glauberWeight ν β * ‖D‖) := by
    intro β
    have h1 := (eigenbasis o).hasSum_norm_inner_sq (v β)
    have h2 := (eigenbasis o).hasSum_norm_inner_sq (D (v β))
    have hb : ∀ n, ‖f n β‖ ≤ glauberWeight ν β / 2
        * (‖D‖ * ‖⟪eigenbasis o n, v β⟫_ℂ‖ ^ 2
          + ‖D‖⁻¹ * ‖⟪eigenbasis o n, D (v β)⟫_ℂ‖ ^ 2) := by
      intro n
      rw [hf, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 β),
        norm_inner_symm (v β), div_mul_eq_mul_div, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hw0 β)
      rcases eq_or_ne D 0 with hD | hD
      · simp [hD]
      have hD0 : 0 < ‖D‖ := norm_pos_iff.2 hD
      set x := ‖⟪eigenbasis o n, v β⟫_ℂ‖
      set y := ‖⟪eigenbasis o n, D (v β)⟫_ℂ‖
      have h : (‖D‖ * x ^ 2 + ‖D‖⁻¹ * y ^ 2) / 2 - x * y
          = (‖D‖ * x - y) ^ 2 / (2 * ‖D‖) := by
        field_simp
        ring
      have : 0 ≤ (‖D‖ * x - y) ^ 2 / (2 * ‖D‖) := div_nonneg (sq_nonneg _) (by positivity)
      linarith
    have hs := ((h1.mul_left ‖D‖).add (h2.mul_left ‖D‖⁻¹)).mul_left (glauberWeight ν β / 2)
    have hfn : Summable fun n => ‖f n β‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs.summable
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hfn]
    refine ENNReal.ofReal_le_ofReal ((hfn.tsum_le_tsum hb hs.summable).trans ?_)
    rw [hs.tsum_eq, hvn, one_pow, mul_one]
    have hDv : ‖D (v β)‖ ≤ ‖D‖ := by simpa [hvn] using D.le_opNorm (v β)
    have h3 : ‖D‖⁻¹ * ‖D (v β)‖ ^ 2 ≤ ‖D‖ := by
      rcases eq_or_ne D 0 with hD | hD
      · simp [hD]
      rw [inv_mul_le_iff₀ (norm_pos_iff.2 hD), ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hDv 2
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h3)
      (div_nonneg (hw0 β) zero_le_two)).trans_eq ?_
    ring
  have hfin : ∑' n, ∫⁻ β, ‖f n β‖ₑ ≠ ⊤ := by
    rw [← lintegral_tsum fun n => (hfm n).eNorm]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hbound)
    exact (hwi.mul_const _).lintegral_lt_top.ne
  have hterm : ∀ n, ∫ β, f n β = ((1 - q) * q ^ n : ℝ)
      * ⟪eigenbasis o n, D (eigenbasis o n)⟫_ℂ := by
    intro n
    have h := integral_glauber_inner o hq hq1 rfl
      (ContinuousLinearMap.adjoint D (eigenbasis o n)) n
    simp only [ContinuousLinearMap.adjoint_inner_left] at h
    exact h
  unfold oscillatorThermalMean
  rw [← hqdef]
  simp only [← hterm]
  rw [← integral_tsum hfm hfin]
  exact integral_congr_ae (ae_of_all _ fun β => (hfsum β).tsum_eq)

end PhysicsMath.CondensedMatter.NeutronScattering

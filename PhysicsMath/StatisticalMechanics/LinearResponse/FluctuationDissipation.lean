module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.StatisticalMechanics.LinearResponse.StaticResponse

/-!
# The fluctuation–dissipation theorem

In the Gibbs state, the spontaneous fluctuations of observables determine the response to a force,
and the response determines the fluctuations.

The correlation function and the response function are finite sums over pairs of energy levels
(Lehmann representation). Grouping the terms by the transition frequency `ω = (Eₙ - Eₘ)/ħ` gives
them as sums `∑ω e^{-iωt} w(ω)`: the weight `w(ω)` is the discrete version of a spectral density
`w(ω) dω/2π`.

## Conventions
* response: `χ_BA(t) = (i/ħ) ⟨[B(t), A]⟩`, for the Hamiltonian `H₀ - ε f(t) A`;
* dissipative part: `χ''_BA(t) = χ_BA(t) / (2i) = (1/2ħ) ⟨[B(t), A]⟩ = ∑ω e^{-iωt} χ''(ω)`;
* symmetrized correlation: `S_BA(t) = ½ ⟨B(t)A + AB(t)⟩ - ⟨B⟩⟨A⟩ = ∑ω e^{-iωt} σ(ω)`.

With them, `σ(ω) = ħ coth(βħω/2) χ''(ω)` for `ω ≠ 0`. The weight at `ω = 0` is not determined by
the response, because `χ''(0) = 0`.

## Physical assumptions
Equilibrium is the Gibbs state of `H₀`. The response function is the one of `Kubo.lean`, which uses
the von Neumann equation.

## Main results
- `lehmann_response`, `response_eq_sum_weight`, `correlation_eq_sum_weight`
- `fluctuation_dissipation`: **the fluctuation–dissipation theorem**
- `correlationWeight_eq_classical`, `tendsto_mul_coth`: the classical relation
  `σ(ω) → (2/(βω)) χ''(ω)` as `βħω → 0`
- `hasDerivAt_kuboCorrelation`: `χ_BA(t) = -β dK_AB/dt` for Kubo's canonical correlation
- `integral_responseFunction`: `∫₀ᵀ χ_BA = β (K_AB(0) - K_AB(T))`

## Not covered
Continuous spectra, the thermodynamic limit.

## References
- H. B. Callen, T. A. Welton, *Irreversibility and generalized noise*, Phys. Rev. **83**, 34 (1951)
- R. Kubo, *The fluctuation-dissipation theorem*, Rep. Prog. Phys. **29**, 255 (1966)
-/

@[expose] public section

open NormedSpace intervalIntegral Filter
open scoped InnerProductSpace ComplexConjugate Topology

namespace PhysicsMath.StatisticalMechanics.LinearResponse

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.QuantumMechanics.Entropy PhysicsMath.StatisticalMechanics.Canonical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable (ħ : ℝ) (H₀ : Observable H) (β : ℝ)

/-- The **transition frequency** `ω = (Eₙ - Eₘ)/ħ` from the level `m` to the level `n`. -/
noncomputable def transitionFrequency (m n : Fin (Module.finrank ℂ H)) : ℝ :=
  (energies H₀ n - energies H₀ m) / ħ

/-- The probability `pₘ` of the energy level `m` in the Gibbs state. -/
noncomputable def gibbsWeight (m : Fin (Module.finrank ℂ H)) : ℝ :=
  canonical (energies H₀) β m

/-- `⟨m|X(t)|n⟩ = e^{-iω t} ⟨m|X|n⟩` with the transition frequency `ω` from `m` to `n`. -/
theorem elem_freeEvolution_ofReal (t : ℝ) (X : H →L[ℂ] H) (m n : Fin (Module.finrank ℂ H)) :
    elem H₀ (freeEvolution ħ H₀ t X) m n
      = Complex.exp (-(Complex.I * transitionFrequency ħ H₀ m n * t)) * elem H₀ X m n := by
  rw [elem_freeEvolution, transitionFrequency]
  congr 2
  push_cast
  ring

/-- `⟨m|ρ X|n⟩ = pₘ ⟨m|X|n⟩` for the Gibbs state `ρ`. -/
theorem elem_gibbsState_mul [Nontrivial H] (X : H →L[ℂ] H) (m n : Fin (Module.finrank ℂ H)) :
    elem H₀ ((gibbsState H₀ β).op * X) m n = gibbsWeight H₀ β m * elem H₀ X m n := by
  have h := (gibbsState H₀ β).isPositive.isSymmetric (energyBasis H₀ m) (X (energyBasis H₀ n))
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [elem, mul_apply_eq_comp, ← h, gibbsState_apply, inner_smul_left, Complex.conj_ofReal]
  rfl

theorem tr_gibbsState_mul_mul [Nontrivial H] (X Y : H →L[ℂ] H) :
    tr ((gibbsState H₀ β).op * (X * Y))
      = ∑ m, ∑ n, gibbsWeight H₀ β m * (elem H₀ X m n * elem H₀ Y n m) := by
  rw [← mul_assoc, tr_mul_eq_sum_elem H₀]
  simp only [elem_gibbsState_mul, mul_assoc]

/-- `⟨B(t) A⟩ = ∑ pₘ Bₘₙ Aₙₘ e^{-iωₘₙt}`. -/
theorem lehmann_left [Nontrivial H] (B A : H →L[ℂ] H) (t : ℝ) :
    tr ((gibbsState H₀ β).op * (freeEvolution ħ H₀ t B * A))
      = ∑ m, ∑ n, gibbsWeight H₀ β m * (elem H₀ B m n * elem H₀ A n m)
        * Complex.exp (-(Complex.I * transitionFrequency ħ H₀ m n * t)) := by
  rw [tr_gibbsState_mul_mul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [elem_freeEvolution_ofReal]
  ring

/-- `⟨A B(t)⟩ = ∑ pₙ Bₘₙ Aₙₘ e^{-iωₘₙt}`. -/
theorem lehmann_right [Nontrivial H] (B A : H →L[ℂ] H) (t : ℝ) :
    tr ((gibbsState H₀ β).op * (A * freeEvolution ħ H₀ t B))
      = ∑ m, ∑ n, gibbsWeight H₀ β n * (elem H₀ B m n * elem H₀ A n m)
        * Complex.exp (-(Complex.I * transitionFrequency ħ H₀ m n * t)) := by
  rw [tr_gibbsState_mul_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [elem_freeEvolution_ofReal]
  ring

/-- **Lehmann representation of the response function**:
`χ_BA(t) = (i/ħ) ∑ (pₘ - pₙ) Bₘₙ Aₙₘ e^{-iωₘₙt}`. -/
theorem lehmann_response [Nontrivial H] (B A : Observable H) (t : ℝ) :
    (responseFunction ħ H₀ (gibbsState H₀ β) (B : H →L[ℂ] H) (A : H →L[ℂ] H) t : ℂ)
      = Complex.I / ħ * ∑ m, ∑ n, (gibbsWeight H₀ β m - gibbsWeight H₀ β n)
        * (elem H₀ (B : H →L[ℂ] H) m n * elem H₀ (A : H →L[ℂ] H) n m)
        * Complex.exp (-(Complex.I * transitionFrequency ħ H₀ m n * t)) := by
  have h : ∀ X Y : H →L[ℂ] H, tr ((gibbsState H₀ β).op * ⁅X, Y⁆)
      = tr ((gibbsState H₀ β).op * (X * Y)) - tr ((gibbsState H₀ β).op * (Y * X)) := by
    intro X Y
    rw [Ring.lie_def, mul_sub]
    simp [tr]
  rw [ofReal_responseFunction, h, lehmann_left, lehmann_right, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-! ### Weights of the transition frequencies -/

/-- The finitely many transition frequencies of the system. -/
noncomputable def frequencies : Finset ℝ :=
  Finset.univ.image fun p : Fin (Module.finrank ℂ H) × Fin (Module.finrank ℂ H) =>
    transitionFrequency ħ H₀ p.1 p.2

/-- The total weight of the pairs of levels with the transition frequency `ω`. -/
noncomputable def weightAt
    (c : Fin (Module.finrank ℂ H) → Fin (Module.finrank ℂ H) → ℂ) (ω : ℝ) : ℂ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin (Module.finrank ℂ H) × Fin (Module.finrank ℂ H) =>
    transitionFrequency ħ H₀ p.1 p.2 = ω), c p.1 p.2

/-- A sum over pairs of levels is a sum over the transition frequencies. -/
theorem sum_exp_eq_sum_weightAt
    (c : Fin (Module.finrank ℂ H) → Fin (Module.finrank ℂ H) → ℂ) (g : ℝ → ℂ) :
    ∑ m, ∑ n, c m n * g (transitionFrequency ħ H₀ m n)
      = ∑ ω ∈ frequencies ħ H₀, g ω * weightAt ħ H₀ c ω := by
  rw [← Fintype.sum_prod_type'
    (f := fun m n => c m n * g (transitionFrequency ħ H₀ m n))]
  rw [← Finset.sum_fiberwise_of_maps_to (t := frequencies ħ H₀)
    (g := fun p => transitionFrequency ħ H₀ p.1 p.2)
    (fun p _ => Finset.mem_image_of_mem _ (Finset.mem_univ p))]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [weightAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [(Finset.mem_filter.1 hp).2, mul_comm]

/-- The weight `χ''(ω)` of the dissipative part of the response:
`(1/2ħ) ∑_{ωₘₙ = ω} (pₘ - pₙ) Bₘₙ Aₙₘ`. -/
noncomputable def dissipativeWeight (B A : H →L[ℂ] H) (ω : ℝ) : ℂ :=
  weightAt ħ H₀ (fun m n => ((gibbsWeight H₀ β m - gibbsWeight H₀ β n : ℝ) : ℂ) / (2 * ħ)
    * (elem H₀ B m n * elem H₀ A n m)) ω

/-- The weight `σ(ω)` of the symmetrized correlation function:
`∑_{ωₘₙ = ω} ½ (pₘ + pₙ) Bₘₙ Aₙₘ`, minus `⟨B⟩⟨A⟩` at `ω = 0`. -/
noncomputable def correlationWeight [Nontrivial H] (B A : H →L[ℂ] H) (ω : ℝ) : ℂ :=
  weightAt ħ H₀ (fun m n => ((gibbsWeight H₀ β m + gibbsWeight H₀ β n : ℝ) : ℂ) / 2
      * (elem H₀ B m n * elem H₀ A n m)) ω
    - if ω = 0 then
        (((gibbsState H₀ β).expectation B * (gibbsState H₀ β).expectation A : ℝ) : ℂ)
      else 0

/-- The **symmetrized correlation function** `½ ⟨B(t)A + AB(t)⟩ - ⟨B⟩⟨A⟩` in the Gibbs state. -/
noncomputable def symmetrizedCorrelation [Nontrivial H] (B A : H →L[ℂ] H) (t : ℝ) : ℂ :=
  (tr ((gibbsState H₀ β).op * (freeEvolution ħ H₀ t B * A))
      + tr ((gibbsState H₀ β).op * (A * freeEvolution ħ H₀ t B))) / 2
    - (((gibbsState H₀ β).expectation B * (gibbsState H₀ β).expectation A : ℝ) : ℂ)

/-- `χ_BA(t) = 2i ∑ω e^{-iωt} χ''(ω)`. -/
theorem response_eq_sum_weight [Nontrivial H] (B A : Observable H) (t : ℝ) :
    (responseFunction ħ H₀ (gibbsState H₀ β) (B : H →L[ℂ] H) (A : H →L[ℂ] H) t : ℂ)
      = 2 * Complex.I * ∑ ω ∈ frequencies ħ H₀,
        Complex.exp (-(Complex.I * ω * t))
          * dissipativeWeight ħ H₀ β (B : H →L[ℂ] H) (A : H →L[ℂ] H) ω := by
  simp only [dissipativeWeight]
  rw [← sum_exp_eq_sum_weightAt ħ H₀ _ (fun ω => Complex.exp (-(Complex.I * ω * t))),
    lehmann_response, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  push_cast
  ring

/-- `S_BA(t) = ∑ω e^{-iωt} σ(ω)`. -/
theorem correlation_eq_sum_weight [Nontrivial H] (B A : H →L[ℂ] H) (t : ℝ) :
    symmetrizedCorrelation ħ H₀ β B A t
      = ∑ ω ∈ frequencies ħ H₀,
        Complex.exp (-(Complex.I * ω * t)) * correlationWeight ħ H₀ β B A ω := by
  have h0 : (0 : ℝ) ∈ frequencies ħ H₀ := by
    have m : Fin (Module.finrank ℂ H) := Classical.arbitrary _
    refine Finset.mem_image.2 ⟨(m, m), Finset.mem_univ _, ?_⟩
    simp [transitionFrequency]
  simp only [correlationWeight, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', h0, ite_true]
  rw [← sum_exp_eq_sum_weightAt ħ H₀ _ (fun ω => Complex.exp (-(Complex.I * ω * t))),
    symmetrizedCorrelation, lehmann_left, lehmann_right, ← Finset.sum_add_distrib,
    Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast
    ring
  · simp

/-! ### The fluctuation–dissipation theorem -/

/-- Detailed balance of the Gibbs weights, in the form
`sinh(x) (pₘ + pₙ) = cosh(x) (pₘ - pₙ)` with `x = β (Eₙ - Eₘ) / 2`. -/
theorem sinh_mul_gibbsWeight_add (m n : Fin (Module.finrank ℂ H)) :
    Real.sinh (β * (energies H₀ n - energies H₀ m) / 2)
        * (gibbsWeight H₀ β m + gibbsWeight H₀ β n)
      = Real.cosh (β * (energies H₀ n - energies H₀ m) / 2)
        * (gibbsWeight H₀ β m - gibbsWeight H₀ β n) := by
  set x := β * (energies H₀ n - energies H₀ m) / 2 with hx
  have h : gibbsWeight H₀ β n = gibbsWeight H₀ β m * (Real.exp (-x) * Real.exp (-x)) := by
    rw [gibbsWeight, gibbsWeight, canonical, canonical, div_mul_eq_mul_div, ← Real.exp_add,
      ← Real.exp_add]
    congr 2
    rw [hx]
    ring
  have h1 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h, Real.sinh_eq, Real.cosh_eq]
  linear_combination (gibbsWeight H₀ β m * Real.exp (-x)) * h1

/-- **The fluctuation–dissipation theorem**, for every transition frequency and without division:
`sinh(βħω/2) σ(ω) = ħ cosh(βħω/2) χ''(ω)`. -/
theorem sinh_mul_correlationWeight [Nontrivial H] (B A : H →L[ℂ] H) (ω : ℝ) :
    (Real.sinh (β * ħ * ω / 2) : ℂ) * correlationWeight ħ H₀ β B A ω
      = ħ * Real.cosh (β * ħ * ω / 2) * dissipativeWeight ħ H₀ β B A ω := by
  rcases eq_or_ne ħ 0 with rfl | hħ
  · simp
  have h0 : (Real.sinh (β * ħ * ω / 2) : ℂ)
      * (if ω = 0 then
        (((gibbsState H₀ β).expectation B * (gibbsState H₀ β).expectation A : ℝ) : ℂ)
        else 0) = 0 := by
    split_ifs with h
    · simp [h]
    · rw [mul_zero]
  rw [correlationWeight, mul_sub, h0, sub_zero, dissipativeWeight, weightAt, weightAt,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hω : β * ħ * ω / 2 = β * (energies H₀ p.2 - energies H₀ p.1) / 2 := by
    rw [← (Finset.mem_filter.1 hp).2, transitionFrequency]
    field_simp
  have h := congrArg (fun r : ℝ => (r : ℂ)) (sinh_mul_gibbsWeight_add H₀ β p.1 p.2)
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub] at h
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  rw [hω]
  push_cast at h ⊢
  field_simp
  linear_combination (elem H₀ B p.1 p.2 * elem H₀ A p.2 p.1) * h

/-- **The fluctuation–dissipation theorem** (Callen–Welton):
`σ(ω) = ħ coth(βħω/2) χ''(ω)` for `ω ≠ 0`. -/
theorem fluctuation_dissipation [Nontrivial H] (hβ : β ≠ 0) (B A : H →L[ℂ] H)
    {ω : ℝ} (hω : ω ≠ 0) :
    correlationWeight ħ H₀ β B A ω
      = ħ * (Real.cosh (β * ħ * ω / 2) / Real.sinh (β * ħ * ω / 2) : ℝ)
        * dissipativeWeight ħ H₀ β B A ω := by
  rcases eq_or_ne ħ 0 with rfl | hħ
  · -- all transition frequencies are zero
    rw [correlationWeight, ite_eq_right hω, weightAt, Finset.filter_false_of_mem fun p _ => by
      simp [transitionFrequency, Ne.symm hω]]
    simp
  have hs : Real.sinh (β * ħ * ω / 2) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hβ hħ) hω) two_ne_zero
  have h := sinh_mul_correlationWeight ħ H₀ β B A ω
  have hs' : (Real.sinh (β * ħ * ω / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  rw [Complex.ofReal_div]
  field_simp
  linear_combination h

/-- The classical form of the theorem with its quantum correction factor `x coth x`,
`x = βħω/2`: `σ(ω) = (x coth x) (2/(βω)) χ''(ω)`. -/
theorem correlationWeight_eq_classical [Nontrivial H] (hβ : β ≠ 0)
    (B A : H →L[ℂ] H) {ω : ℝ} (hω : ω ≠ 0) :
    correlationWeight ħ H₀ β B A ω
      = ((β * ħ * ω / 2 * (Real.cosh (β * ħ * ω / 2) / Real.sinh (β * ħ * ω / 2)) : ℝ) : ℂ)
        * (2 / (β * ω) : ℝ) * dissipativeWeight ħ H₀ β B A ω := by
  rw [fluctuation_dissipation ħ H₀ β hβ B A hω]
  have : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  push_cast
  field_simp

/-- The quantum correction factor `x coth x` tends to `1` as `x = βħω/2 → 0`. -/
theorem tendsto_mul_coth :
    Tendsto (fun x : ℝ => x * (Real.cosh x / Real.sinh x)) (𝓝[≠] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => Real.sinh x / x) (𝓝[≠] 0) (𝓝 1) := by
    have := (Real.hasDerivAt_sinh 0).tendsto_slope
    rw [Real.cosh_zero] at this
    refine this.congr' (eventually_nhdsWithin_of_forall fun x _ => ?_)
    rw [slope_def_field, Real.sinh_zero, sub_zero, sub_zero]
  have hc : Tendsto Real.cosh (𝓝[≠] 0) (𝓝 1) := by
    have := Real.continuous_cosh.tendsto 0
    rw [Real.cosh_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := hc.div h one_ne_zero
  rw [div_one] at this
  refine this.congr fun x => ?_
  rw [Pi.div_apply, div_div_eq_mul_div, mul_comm, mul_div_assoc]

/-! ### Kubo's canonical correlation as a function of time -/

/-- The weight `∫₀¹ pₘ^{1-s} pₙ^s ds` of a pair of levels in the canonical correlation. -/
noncomputable def canonicalWeight (m n : Fin (Module.finrank ℂ H)) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    gibbsWeight H₀ β n * Real.exp (s * (β * (energies H₀ n - energies H₀ m)))

/-- `β (Eₙ - Eₘ)` times the canonical weight is `pₘ - pₙ`. -/
theorem mul_canonicalWeight (m n : Fin (Module.finrank ℂ H)) :
    β * (energies H₀ n - energies H₀ m) * canonicalWeight H₀ β m n
      = gibbsWeight H₀ β m - gibbsWeight H₀ β n := by
  set x := β * (energies H₀ n - energies H₀ m) with hx
  have h : gibbsWeight H₀ β n * Real.exp x = gibbsWeight H₀ β m := by
    rw [gibbsWeight, gibbsWeight, canonical, canonical, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    rw [hx]
    ring
  have hd : ∀ s : ℝ, HasDerivAt (fun s => gibbsWeight H₀ β n * Real.exp (s * x))
      (x * (gibbsWeight H₀ β n * Real.exp (s * x))) s := fun s => by
    refine (((hasDerivAt_id s).mul_const x).exp.const_mul _).congr_deriv ?_
    rw [id_eq]
    ring
  rw [canonicalWeight, ← hx, ← intervalIntegral.integral_const_mul,
    integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((by fun_prop : Continuous fun s : ℝ =>
        x * (gibbsWeight H₀ β n * Real.exp (s * x))).intervalIntegrable _ _)]
  rw [one_mul, zero_mul, Real.exp_zero, mul_one, h]

/-- The Lehmann representation of the canonical correlation of `A` and `B(t)`. -/
theorem kuboCorrelation_freeEvolution [Nontrivial H] (A B : H →L[ℂ] H) (t : ℝ) :
    kuboCorrelation H₀ β A (freeEvolution ħ H₀ t B)
      = (∑ m, ∑ n, (canonicalWeight H₀ β m n : ℂ) * (elem H₀ B m n * elem H₀ A n m)
          * Complex.exp (-(Complex.I * transitionFrequency ħ H₀ m n * t))).re
        - (gibbsState H₀ β).expectation A * (gibbsState H₀ β).expectation B := by
  have hstat : (gibbsState H₀ β).expectation (freeEvolution ħ H₀ t B)
      = (gibbsState H₀ β).expectation B := by
    have hc : Commute (gibbsState H₀ β).op (H₀ : H →L[ℂ] H) := by
      rw [gibbsState_op_eq_exp]
      exact ((Commute.refl (H₀ : H →L[ℂ] H)).smul_left _).exp_left.smul_left _
    rw [DensityOperator.expectation, DensityOperator.expectation, tr_mul_freeEvolution ħ H₀ hc]
  have hint : ∀ s : ℝ, tr ((gibbsState H₀ β).op
        * (exp (((s * β : ℝ) : ℂ) • (H₀ : H →L[ℂ] H)) * A
          * exp ((-((s * β : ℝ) : ℂ)) • (H₀ : H →L[ℂ] H)) * freeEvolution ħ H₀ t B))
      = ∑ m, ∑ n, ((gibbsWeight H₀ β n
          * Real.exp (s * (β * (energies H₀ n - energies H₀ m))) : ℝ) : ℂ)
          * (elem H₀ B m n * elem H₀ A n m)
          * Complex.exp (-(Complex.I * transitionFrequency ħ H₀ m n * t)) := by
    intro s
    rw [tr_gibbsState_mul_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    have h : elem H₀ (exp (((s * β : ℝ) : ℂ) • (H₀ : H →L[ℂ] H)) * A
          * exp ((-((s * β : ℝ) : ℂ)) • (H₀ : H →L[ℂ] H))) n m
        = (Real.exp (s * (β * (energies H₀ n - energies H₀ m))) : ℂ) * elem H₀ A n m := by
      have h1 := elem_freeEvolution 1 H₀ (-(Complex.I * ((s * β : ℝ) : ℂ))) A n m
      have h2 : Complex.I * -(Complex.I * ((s * β : ℝ) : ℂ)) / ((1 : ℝ) : ℂ)
          = ((s * β : ℝ) : ℂ) := by
        rw [Complex.ofReal_one, div_one, mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
          neg_neg]
      rw [freeEvolution, h2] at h1
      rw [h1, Complex.ofReal_exp]
      congr 2
      push_cast
      ring
    rw [h, elem_freeEvolution_ofReal]
    push_cast
    ring
  rw [kuboCorrelation, hstat]
  simp only [hint]
  congr 2
  rw [integral_finsetSum fun m _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum fun n _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, canonicalWeight]

/-- **The response function is the time derivative of Kubo's canonical correlation**,
`χ_BA(t) = -β dK_AB(t)/dt`, where `K_AB(t)` is the canonical correlation of `A` and `B(t)`.
It has the form of the classical theorem. -/
theorem hasDerivAt_kuboCorrelation [Nontrivial H] (A B : Observable H) (t : ℝ) :
    HasDerivAt
      (fun t : ℝ => β * kuboCorrelation H₀ β (A : H →L[ℂ] H)
        (freeEvolution ħ H₀ t (B : H →L[ℂ] H)))
      (-responseFunction ħ H₀ (gibbsState H₀ β) (B : H →L[ℂ] H) (A : H →L[ℂ] H) t) t := by
  set c := fun m n => (canonicalWeight H₀ β m n : ℂ)
    * (elem H₀ (B : H →L[ℂ] H) m n * elem H₀ (A : H →L[ℂ] H) n m) with hc
  set ω := transitionFrequency ħ H₀ with hω
  have hd : HasDerivAt
      (fun z : ℂ => ∑ m, ∑ n, c m n * Complex.exp (-(Complex.I * ω m n * z)))
      (∑ m, ∑ n, c m n * (Complex.exp (-(Complex.I * ω m n * t)) * -(Complex.I * ω m n)))
      (t : ℂ) := by
    refine HasDerivAt.fun_sum fun m _ => HasDerivAt.fun_sum fun n _ => ?_
    refine (((hasDerivAt_id (t : ℂ)).const_mul (Complex.I * ω m n)).neg.cexp.const_mul
      (c m n)).congr_deriv ?_
    simp
  have h := ((hd.real_of_complex.sub_const
    ((gibbsState H₀ β).expectation (A : H →L[ℂ] H)
      * (gibbsState H₀ β).expectation (B : H →L[ℂ] H))).const_mul β)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp only [kuboCorrelation_freeEvolution, hc, hω]
  have hval : (β : ℂ)
      * ∑ m, ∑ n, c m n * (Complex.exp (-(Complex.I * ω m n * t)) * -(Complex.I * ω m n))
      = -(responseFunction ħ H₀ (gibbsState H₀ β) (B : H →L[ℂ] H) (A : H →L[ℂ] H) t : ℂ) := by
    rw [lehmann_response, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h1 := congrArg (fun r : ℝ => (r : ℂ)) (mul_canonicalWeight H₀ β m n)
    simp only [Complex.ofReal_mul, Complex.ofReal_sub] at h1
    rcases eq_or_ne ħ 0 with rfl | hħ
    · simp [hc, hω, transitionFrequency]
    have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
    rw [hc, hω, transitionFrequency]
    push_cast
    field_simp
    linear_combination (-(elem H₀ (B : H →L[ℂ] H) m n * elem H₀ (A : H →L[ℂ] H) n m)) * h1
  have := congrArg Complex.re hval
  rwa [Complex.re_ofReal_mul, Complex.neg_re, Complex.ofReal_re] at this

/-- `∫₀ᵀ χ_BA(t) dt = β (K_AB(0) - K_AB(T))`: the response of the isolated system to a force that
is switched on at time zero and then held constant is the static response `β K_AB(0)` of
`StaticResponse.lean` minus `β K_AB(T)`. -/
theorem integral_responseFunction [Nontrivial H] (A B : Observable H) (T : ℝ) :
    ∫ t in (0 : ℝ)..T,
        responseFunction ħ H₀ (gibbsState H₀ β) (B : H →L[ℂ] H) (A : H →L[ℂ] H) t
      = β * kuboCorrelation H₀ β (A : H →L[ℂ] H) (B : H →L[ℂ] H)
        - β * kuboCorrelation H₀ β (A : H →L[ℂ] H)
          (freeEvolution ħ H₀ T (B : H →L[ℂ] H)) := by
  have h := integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ Set.uIcc 0 T) => hasDerivAt_kuboCorrelation ħ H₀ β A B t)
    ((continuous_responseFunction ħ H₀ _ _ _).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg, Complex.ofReal_zero, freeEvolution_zero] at h
  linarith

end PhysicsMath.StatisticalMechanics.LinearResponse

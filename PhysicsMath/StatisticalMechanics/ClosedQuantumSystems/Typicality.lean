module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.LinearAlgebra.Trace
public import PhysicsMath.Mathematics.ComplexSphereMoments
public import PhysicsMath.StatisticalMechanics.ClosedQuantumSystems.Subsystems

/-!
# Canonical typicality

Almost all pure states of a large space look, for every observable and for every small subsystem,
like the microcanonical ensemble. No dynamics and no postulate of equal probabilities is used: the
states allowed by the macroscopic constraints form a subspace `R` (given by an isometry
`V : R → H`), and `ψ` is a random unit vector of `R`, distributed according to any probability
measure on the unit sphere of `R` that is invariant under the unitary operators of `R`
(`IsInvariantSphereMeasure`; it exists).

## Physical assumptions
None beyond the description of states by density operators. Which subspace `R` is allowed and that
its vectors have no preferred direction describe the ensemble one asks about.

## Main definitions
- `microcanonical V`: the state `1_R / d_R`
- `pureReducedOp w`: `Tr_B |w⟩⟨w|`
- `randomState V ψ`: the pure state `V ψ`

## Main results
- `integral_expectation`, `integral_sq_norm_expectation_sub`: mean and variance of `⟨ψ, A ψ⟩`
- `typicality_observable`: `P (|⟨A⟩_ψ - ⟨A⟩_mc| ≥ ε) ≤ ‖A‖² / ((d_R + 1) ε²)`
- `integral_hilbertSchmidt_reducedState_le`: `E ‖ρ_S - Ω_S‖₂² ≤ d_S / (d_R + 1)`
- `integral_traceDistance_reducedState_le`: **typicality of the reduced state**,
  `E ½ ‖ρ_S - Ω_S‖₁ ≤ d_S / (2 √d_R)`
- `lubkin`: `E Tr ρ_S² = (d_S + d_B) / (d_S d_B + 1)` for a random state of `S ⊗ B`

## Not covered
Exponential concentration (Lévy's lemma), which makes the probability of a deviation exponentially
small in `d_R`; which `Ω_S` comes out (for a weak interaction it is the canonical state); systems
of infinite size.

## References
- S. Popescu, A. J. Short, A. Winter, *Entanglement and the foundations of statistical mechanics*,
  Nat. Phys. **2**, 754 (2006)
- S. Goldstein, J. L. Lebowitz, R. Tumulka, N. Zanghì, *Canonical typicality*, Phys. Rev. Lett.
  **96**, 050403 (2006)
- E. Lubkin, *Entropy of an n-system from its correlation with a k-reservoir*, J. Math. Phys.
  **19**, 1028 (1978)
-/

@[expose] public section

open MeasureTheory Metric InnerProductSpace
open scoped InnerProductSpace TensorProduct ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.ClosedQuantumSystems

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.QuantumMechanics.MixedStates.DensityOperator
open PhysicsMath.QuantumMechanics.Channels PhysicsMath.QuantumMechanics.Entropy
open PhysicsMath.Mathematics

variable {K H : Type*}
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [CompleteSpace K] [MeasurableSpace K] [BorelSpace K]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {μ : Measure K}

/-! ### The microcanonical state -/

/-- The **microcanonical state** of the subspace `V(R)`: all its directions with equal weights,
`V V† / d_R`. -/
noncomputable def microcanonical (V : K →ₗᵢ[ℂ] H) (hd : 0 < Module.finrank ℂ K) :
    DensityOperator H where
  op := ((Module.finrank ℂ K : ℝ)⁻¹ : ℂ)
    • (V.toContinuousLinearMap ∘L V.toContinuousLinearMap.adjoint)
  isPositive := by
    refine ContinuousLinearMap.IsPositive.smul_of_nonneg ?_ ?_
    · have h := (ContinuousLinearMap.isPositive_one (E := K)).conj_adjoint V.toContinuousLinearMap
      rwa [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] at h
    · rw [← Complex.ofReal_inv]
      exact Complex.zero_le_real.mpr (by positivity)
  tr_op := by
    have h1 : V.toContinuousLinearMap.adjoint ∘L V.toContinuousLinearMap = 1 :=
      (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp V.norm_map
    have h2 : tr (V.toContinuousLinearMap ∘L V.toContinuousLinearMap.adjoint)
        = tr (V.toContinuousLinearMap.adjoint ∘L V.toContinuousLinearMap) :=
      LinearMap.trace_comp_comm' (V.toContinuousLinearMap.adjoint : H →ₗ[ℂ] K)
        (V.toContinuousLinearMap : K →ₗ[ℂ] H)
    have h3 : tr (1 : K →L[ℂ] K) = Module.finrank ℂ K := LinearMap.trace_one ℂ K
    have hne : (Module.finrank ℂ K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [tr_smul, h2, h1, h3, Complex.ofReal_natCast, inv_mul_cancel₀ hne]

omit [MeasurableSpace K] [BorelSpace K] in
/-- `Tr (Ω A) = Tr_R (V† A V) / d_R`. -/
theorem tr_microcanonical_mul (V : K →ₗᵢ[ℂ] H) (hd : 0 < Module.finrank ℂ K) (A : H →L[ℂ] H) :
    tr ((microcanonical V hd).op * A)
      = tr (V.toContinuousLinearMap.adjoint ∘L A ∘L V.toContinuousLinearMap)
        / Module.finrank ℂ K := by
  change tr ((_ : ℂ) • (V.toContinuousLinearMap ∘L V.toContinuousLinearMap.adjoint) * A) = _
  have h : tr (V.toContinuousLinearMap ∘L V.toContinuousLinearMap.adjoint ∘L A)
      = tr (V.toContinuousLinearMap.adjoint ∘L A ∘L V.toContinuousLinearMap) :=
    LinearMap.trace_comp_comm'
      ((V.toContinuousLinearMap.adjoint ∘L A : H →L[ℂ] K) : H →ₗ[ℂ] K)
      (V.toContinuousLinearMap : K →ₗ[ℂ] H)
  rw [smul_mul_assoc, tr_smul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, h,
    Complex.ofReal_natCast, div_eq_inv_mul]

omit [FiniteDimensional ℂ K] [MeasurableSpace K] [BorelSpace K] [FiniteDimensional ℂ H] in
private theorem inner_compression (V : K →ₗᵢ[ℂ] H) (A : H →L[ℂ] H) (ψ : K) :
    ⟪V ψ, A (V ψ)⟫_ℂ
      = ⟪ψ, (V.toContinuousLinearMap.adjoint ∘L A ∘L V.toContinuousLinearMap) ψ⟫_ℂ := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rfl

/-! ### Observables -/

/-- **The mean over all pure states is the microcanonical expectation value.** -/
theorem integral_expectation (hμ : IsInvariantSphereMeasure μ) (V : K →ₗᵢ[ℂ] H)
    (A : H →L[ℂ] H) :
    ∫ ψ, ⟪V ψ, A (V ψ)⟫_ℂ ∂μ = tr ((microcanonical V hμ.finrank_pos).op * A) := by
  simp only [inner_compression]
  rw [hμ.integral_inner_apply, tr_microcanonical_mul]
  rfl

/-- **The fluctuations among the pure states**:
`E |⟨ψ, A ψ⟩ - Tr (Ω A)|² = (Tr (C†C) - |Tr C|²/d) / (d (d + 1))` with `C = V† A V`. -/
theorem integral_sq_norm_expectation_sub (hμ : IsInvariantSphereMeasure μ) (V : K →ₗᵢ[ℂ] H)
    (A : H →L[ℂ] H) :
    let C := V.toContinuousLinearMap.adjoint ∘L A ∘L V.toContinuousLinearMap
    ∫ ψ, ‖⟪V ψ, A (V ψ)⟫_ℂ - tr ((microcanonical V hμ.finrank_pos).op * A)‖ ^ 2 ∂μ
      = ((tr (star C * C)).re - ‖tr C‖ ^ 2 / Module.finrank ℂ K)
        / (Module.finrank ℂ K * (Module.finrank ℂ K + 1)) := by
  intro C
  simp only [inner_compression, tr_microcanonical_mul]
  exact hμ.integral_sq_norm_inner_apply_sub C

/-- **Almost all pure states look microcanonical**:
`P (|⟨ψ, A ψ⟩ - Tr (Ω A)| ≥ ε) ≤ ‖A‖² / ((d_R + 1) ε²)`. -/
theorem typicality_observable (hμ : IsInvariantSphereMeasure μ) (V : K →ₗᵢ[ℂ] H)
    (A : H →L[ℂ] H) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ψ | ε ≤ ‖⟪V ψ, A (V ψ)⟫_ℂ - tr ((microcanonical V hμ.finrank_pos).op * A)‖}
      ≤ ‖A‖ ^ 2 / ((Module.finrank ℂ K + 1) * ε ^ 2) := by
  set C := V.toContinuousLinearMap.adjoint ∘L A ∘L V.toContinuousLinearMap with hC
  have hnorm : ‖C‖ ≤ ‖A‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ => ?_
    have h : ‖V.toContinuousLinearMap.adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact V.norm_toContinuousLinearMap_le
    refine (V.toContinuousLinearMap.adjoint.le_of_opNorm_le h _).trans ?_
    rw [one_mul]
    refine (A.le_opNorm _).trans_eq ?_
    exact congrArg (‖A‖ * ·) (V.norm_map ψ)
  simp only [inner_compression, tr_microcanonical_mul]
  refine (hμ.measureReal_le_norm_inner_apply_sub C hε).trans ?_
  gcongr

/-! ### Subsystems -/

section Subsystem

variable {S B : Type*}
variable [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] [CompleteSpace S]
variable [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B] [CompleteSpace B]
variable [CompleteSpace (S ⊗[ℂ] B)]

/-- The partial trace `Tr_B |w⟩⟨w|` of a vector `w` of `S ⊗ B`; for a unit vector it is the
reduced density operator, see `pureReducedOp_eq`. -/
noncomputable def pureReducedOp (w : S ⊗[ℂ] B) : S →L[ℂ] S :=
  ∑ k, (tmulRight (stdOrthonormalBasis ℂ B k)).adjoint ∘L rankOne ℂ w w
    ∘L tmulRight (stdOrthonormalBasis ℂ B k)

omit [CompleteSpace B] in
theorem pureReducedOp_eq (w : S ⊗[ℂ] B) (hw : ‖w‖ = 1) :
    pureReducedOp w = (ofState ⟨w, hw⟩).reducedFst.op := rfl

omit [CompleteSpace B] in
theorem continuous_pureReducedOp {X : Type*} [TopologicalSpace X] {f : X → S ⊗[ℂ] B}
    (hf : Continuous f) : Continuous fun x => pureReducedOp (f x) := by
  have h : Continuous fun x => rankOne ℂ (f x) (f x) :=
    continuous_clm_apply.mpr fun z => by
      simp only [rankOne_apply]
      fun_prop
  exact continuous_finsetSum _ fun k _ =>
    continuous_const.clm_comp (h.clm_comp continuous_const)

omit [CompleteSpace B] [MeasurableSpace K] [BorelSpace K] in
/-- The traces of `Tr_B |w⟩⟨w|` against the matrix units of `S`. -/
theorem re_tr_sq_pureReducedOp_sub (V : K →ₗᵢ[ℂ] S ⊗[ℂ] B) (hd : 0 < Module.finrank ℂ K)
    (ψ : K) (hψ : ‖ψ‖ = 1) :
    let Ω := (microcanonical V hd).reducedFst.op
    (tr ((pureReducedOp (V ψ) - Ω) * (pureReducedOp (V ψ) - Ω))).re
      = ∑ q, ‖⟪ψ, (V.toContinuousLinearMap.adjoint ∘L matrixUnit B q
            ∘L V.toContinuousLinearMap) ψ⟫_ℂ
          - tr (V.toContinuousLinearMap.adjoint ∘L matrixUnit B q ∘L V.toContinuousLinearMap)
            / Module.finrank ℂ K‖ ^ 2 := by
  intro Ω
  have hw : ‖V ψ‖ = 1 := by rw [V.norm_map, hψ]
  rw [pureReducedOp_eq _ hw, re_tr_sq_reducedFst_sub]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [tr_ofState_mul, inner_compression, tr_microcanonical_mul]

omit [MeasurableSpace K] [BorelSpace K] [CompleteSpace S] in
private theorem sum_re_tr_compression_le (V : K →ₗᵢ[ℂ] S ⊗[ℂ] B) :
    ∑ q, (tr (star (V.toContinuousLinearMap.adjoint ∘L matrixUnit (S := S) B q
            ∘L V.toContinuousLinearMap)
          * (V.toContinuousLinearMap.adjoint ∘L matrixUnit B q ∘L V.toContinuousLinearMap))).re
      ≤ Module.finrank ℂ S * Module.finrank ℂ K := by
  set W := V.toContinuousLinearMap with hW
  set b := stdOrthonormalBasis ℂ K with hb
  have hadj : ‖W.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact V.norm_toContinuousLinearMap_le
  have h : ∀ q, (tr (star (W.adjoint ∘L matrixUnit (S := S) B q ∘L W)
        * (W.adjoint ∘L matrixUnit B q ∘L W))).re
      ≤ ∑ k, ‖matrixUnit (S := S) B q (W (b k))‖ ^ 2 := fun q => by
    rw [tr_eq_sum_inner b, Complex.re_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact (W.adjoint.le_of_opNorm_le hadj _).trans_eq (one_mul _)
  refine (Finset.sum_le_sum fun q _ => h q).trans_eq ?_
  rw [Finset.sum_comm]
  have h1 : ∀ k, ‖W (b k)‖ = 1 := fun k => (V.norm_map _).trans (b.norm_eq_one k)
  simp only [sum_sq_norm_matrixUnit, h1, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_comm]

omit [CompleteSpace B] in
/-- **The reduced state of a random pure state**:
`E ‖Tr_B |ψ⟩⟨ψ| - Ω_S‖₂² ≤ d_S / (d_R + 1)`. -/
theorem integral_hilbertSchmidt_reducedState_le (hμ : IsInvariantSphereMeasure μ)
    (V : K →ₗᵢ[ℂ] S ⊗[ℂ] B) :
    let Ω := (microcanonical V hμ.finrank_pos).reducedFst.op
    Integrable (fun ψ => (tr ((pureReducedOp (V ψ) - Ω) * (pureReducedOp (V ψ) - Ω))).re) μ ∧
      ∫ ψ, (tr ((pureReducedOp (V ψ) - Ω) * (pureReducedOp (V ψ) - Ω))).re ∂μ
        ≤ Module.finrank ℂ S / (Module.finrank ℂ K + 1) := by
  have : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  intro Ω
  have hd : (0 : ℝ) < Module.finrank ℂ K := Nat.cast_pos.mpr hμ.finrank_pos
  have htr : Continuous fun T : S →L[ℂ] S => tr T := by
    have b := stdOrthonormalBasis ℂ S
    simp only [tr_eq_sum_inner b]
    fun_prop
  have hc : Continuous fun ψ =>
      (tr ((pureReducedOp (V ψ) - Ω) * (pureReducedOp (V ψ) - Ω))).re := by
    have h := (continuous_pureReducedOp V.continuous).sub (continuous_const (y := Ω))
    exact Complex.continuous_re.comp (htr.comp (h.mul h))
  refine ⟨hμ.integrable hc, ?_⟩
  have hae : (fun ψ => (tr ((pureReducedOp (V ψ) - Ω) * (pureReducedOp (V ψ) - Ω))).re)
      =ᵐ[μ] fun ψ => ∑ q, ‖⟪ψ, (V.toContinuousLinearMap.adjoint ∘L matrixUnit B q
            ∘L V.toContinuousLinearMap) ψ⟫_ℂ
          - LinearMap.trace ℂ K (V.toContinuousLinearMap.adjoint ∘L matrixUnit B q
              ∘L V.toContinuousLinearMap) / Module.finrank ℂ K‖ ^ 2 := by
    filter_upwards [hμ.ae_norm_eq_one] with ψ hψ
    exact re_tr_sq_pureReducedOp_sub V hμ.finrank_pos ψ hψ
  rw [integral_congr_ae hae, integral_finsetSum _ fun q _ => hμ.integrable (by fun_prop)]
  refine (Finset.sum_le_sum fun q _ => hμ.integral_sq_norm_inner_apply_sub_le _).trans ?_
  rw [← Finset.sum_div]
  refine (div_le_div_of_nonneg_right (sum_re_tr_compression_le V) (by positivity)).trans_eq ?_
  field_simp

/-- The pure state `V ψ` of a unit vector `ψ` of `R` (and the microcanonical state for all other
`ψ`, which have probability zero). -/
noncomputable def randomState (V : K →ₗᵢ[ℂ] H) (hd : 0 < Module.finrank ℂ K) (ψ : K) :
    DensityOperator H :=
  open Classical in
  if h : ‖ψ‖ = 1 then ofState ⟨V ψ, by rw [V.norm_map, h]⟩ else microcanonical V hd

omit [MeasurableSpace K] [BorelSpace K] in
theorem randomState_of_norm_eq_one (V : K →ₗᵢ[ℂ] H) (hd : 0 < Module.finrank ℂ K) {ψ : K}
    (hψ : ‖ψ‖ = 1) : randomState V hd ψ = ofState ⟨V ψ, by rw [V.norm_map, hψ]⟩ :=
  dite_eq_left hψ

omit [CompleteSpace B] in
/-- **Typicality of the reduced state** (Popescu, Short and Winter): the reduced state of a random
pure state of `R` is close to the one of the microcanonical state,
`E D(ρ_S, Ω_S) ≤ d_S / (2 √d_R)`, that is, `E ‖ρ_S - Ω_S‖₁ ≤ d_S / √d_R`. -/
theorem integral_traceDistance_reducedState_le (hμ : IsInvariantSphereMeasure μ)
    (V : K →ₗᵢ[ℂ] S ⊗[ℂ] B) :
    let f := fun ψ => traceDistance (randomState V hμ.finrank_pos ψ).reducedFst
      (microcanonical V hμ.finrank_pos).reducedFst
    Integrable f μ ∧ ∫ ψ, f ψ ∂μ
      ≤ Module.finrank ℂ S / (2 * Real.sqrt (Module.finrank ℂ K)) := by
  have : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  intro f
  have := hμ.isProbabilityMeasure
  have hd : (0 : ℝ) < Module.finrank ℂ K := Nat.cast_pos.mpr hμ.finrank_pos
  set dS : ℝ := (Module.finrank ℂ S : ℝ) with hdS
  have hdS0 : 0 ≤ dS := Nat.cast_nonneg _
  set Ω := (microcanonical V hμ.finrank_pos).reducedFst with hΩ
  obtain ⟨hgi, hgle⟩ := integral_hilbertSchmidt_reducedState_le hμ V
  set g := fun ψ => (tr ((pureReducedOp (V ψ) - Ω.op) * (pureReducedOp (V ψ) - Ω.op))).re
    with hg
  change Integrable g μ at hgi
  change ∫ ψ, g ψ ∂μ ≤ dS / (Module.finrank ℂ K + 1) at hgle
  have hsphere : ∀ᵐ ψ ∂μ, ψ ∈ sphere (0 : K) 1 := by
    filter_upwards [hμ.ae_norm_eq_one] with ψ hψ
    exact mem_sphere_zero_iff_norm.mpr hψ
  -- `f` is continuous on the sphere
  have hfc : ContinuousOn f (sphere (0 : K) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    set ρ : sphere (0 : K) 1 → DensityOperator S := fun x =>
      (ofState ⟨V x, by rw [V.norm_map, norm_eq_of_mem_sphere x]⟩).reducedFst with hρ
    have h : (sphere (0 : K) 1).domRestrict f = fun x => traceDistance (ρ x) Ω := by
      funext x
      change traceDistance (randomState V hμ.finrank_pos (x : K)).reducedFst Ω = _
      rw [randomState_of_norm_eq_one V _ (norm_eq_of_mem_sphere x)]
    rw [h]
    exact continuous_traceDistance
      (continuous_pureReducedOp (V.continuous.comp continuous_subtypeVal)) Ω
  have hfm : AEStronglyMeasurable f μ := by
    have h := hfc.aestronglyMeasurable (μ := μ) isClosed_sphere.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hsphere] at h
  have hfg : ∀ᵐ ψ ∂μ, 0 ≤ g ψ ∧ 0 ≤ f ψ ∧ f ψ ≤ Real.sqrt (dS * g ψ) / 2 := by
    filter_upwards [hμ.ae_norm_eq_one] with ψ hψ
    have hw : ‖V ψ‖ = 1 := by rw [V.norm_map, hψ]
    have hρ : (randomState V hμ.finrank_pos ψ).reducedFst.op = pureReducedOp (V ψ) := by
      rw [randomState_of_norm_eq_one V _ hψ, pureReducedOp_eq _ hw]
    refine ⟨?_, ?_, ?_⟩
    · simp only [hg, pureReducedOp_eq _ hw, hΩ]
      rw [re_tr_sq_reducedFst_sub]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · have h := isGreatest_traceDistance (randomState V hμ.finrank_pos ψ).reducedFst Ω rfl
      simp only [f, ← hΩ]
      rw [traceDistance, h.csSup_eq]
      positivity
    · have h := traceDistance_le_sqrt (randomState V hμ.finrank_pos ψ).reducedFst Ω
      rwa [hρ] at h
  have hsi : Integrable (fun ψ => Real.sqrt (dS * g ψ)) μ := by
    refine Integrable.mono' (((hgi.const_mul dS).add (integrable_const 1)).div_const 2)
      (Real.continuous_sqrt.comp_aestronglyMeasurable (hgi.const_mul dS).aestronglyMeasurable) ?_
    filter_upwards [hfg] with ψ hψ
    have h0 : 0 ≤ dS * g ψ := mul_nonneg hdS0 hψ.1
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
    have h1 := sq_nonneg (Real.sqrt (dS * g ψ) - 1)
    have h2 := Real.sq_sqrt h0
    linarith
  have hfi : Integrable f μ := by
    refine Integrable.mono' (hsi.div_const 2) hfm ?_
    filter_upwards [hfg] with ψ hψ
    rw [Real.norm_of_nonneg hψ.2.1]
    exact hψ.2.2
  refine ⟨hfi, ?_⟩
  have h1 : ∫ ψ, f ψ ∂μ ≤ (∫ ψ, Real.sqrt (dS * g ψ) ∂μ) / 2 := by
    rw [← integral_div]
    refine integral_mono_ae hfi (hsi.div_const 2) ?_
    filter_upwards [hfg] with ψ hψ
    exact hψ.2.2
  have h2 : ∫ ψ, Real.sqrt (dS * g ψ) ∂μ ≤ Real.sqrt (∫ ψ, dS * g ψ ∂μ) := by
    refine Real.strictConcaveOn_sqrt.concaveOn.le_map_integral
      Real.continuous_sqrt.continuousOn isClosed_Ici ?_ (hgi.const_mul dS) hsi
    filter_upwards [hfg] with ψ hψ
    exact mul_nonneg hdS0 hψ.1
  have h3 : Real.sqrt (∫ ψ, dS * g ψ ∂μ) ≤ dS / Real.sqrt (Module.finrank ℂ K) := by
    have h4 : ∫ ψ, dS * g ψ ∂μ ≤ dS ^ 2 / Module.finrank ℂ K := by
      rw [integral_const_mul, sq, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (hgle.trans ?_) hdS0
      gcongr
      linarith
    refine (Real.sqrt_le_sqrt h4).trans_eq ?_
    rw [Real.sqrt_div' _ hd.le, Real.sqrt_sq hdS0]
  have h5 : (dS / Real.sqrt (Module.finrank ℂ K)) / 2
      = dS / (2 * Real.sqrt (Module.finrank ℂ K)) := by
    rw [div_div, mul_comm]
  linarith

/-! ### Lubkin's formula -/

omit [CompleteSpace S] [CompleteSpace B] [CompleteSpace (S ⊗[ℂ] B)] in
private theorem tr_rTensor_rankOne (x y : S) :
    tr ((rankOne ℂ x y).rTensor B) = ⟪y, x⟫_ℂ * Module.finrank ℂ B := by
  have h : tr ((rankOne ℂ x y).rTensor B)
      = LinearMap.trace ℂ (S ⊗[ℂ] B) (TensorProduct.map (rankOne ℂ x y : S →ₗ[ℂ] S)
          (LinearMap.id : B →ₗ[ℂ] B)) := by
    rfl
  rw [h, LinearMap.trace_tensorProduct', LinearMap.trace_id, ← tr_rankOne]
  rfl

omit [CompleteSpace B] in
/-- **Lubkin's formula**: the mean purity of the reduced state of a random pure state of `S ⊗ B`
is `(d_S + d_B) / (d_S d_B + 1)`. The subsystem is almost maximally entangled with the rest when
`d_B` is much larger than `d_S`. -/
theorem lubkin [MeasurableSpace (S ⊗[ℂ] B)] [BorelSpace (S ⊗[ℂ] B)]
    {ν : Measure (S ⊗[ℂ] B)} (hν : IsInvariantSphereMeasure ν) :
    ∫ ψ, (tr (pureReducedOp ψ * pureReducedOp ψ)).re ∂ν
      = (Module.finrank ℂ S + Module.finrank ℂ B)
        / (Module.finrank ℂ S * Module.finrank ℂ B + 1) := by
  have : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  have := hν.isProbabilityMeasure
  set dS := Module.finrank ℂ S with hdS
  set dB := Module.finrank ℂ B with hdB
  have hdim : Module.finrank ℂ (S ⊗[ℂ] B) = dS * dB := Module.finrank_tensorProduct
  have hpos : 0 < dS * dB := hdim ▸ hν.finrank_pos
  have hS : (dS : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mul_pos_right hpos).ne'
  have hB : (dB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mul_pos_left hpos).ne'
  set e := stdOrthonormalBasis ℂ S with he
  -- the mean values of the matrix elements
  set c : Fin dS × Fin dS → ℂ := fun q => if q.1 = q.2 then (dS : ℂ)⁻¹ else 0 with hc
  have htrU : ∀ q, LinearMap.trace ℂ (S ⊗[ℂ] B) (matrixUnit (S := S) B q)
      = if q.1 = q.2 then (dB : ℂ) else 0 := fun q => by
    change tr (matrixUnit (S := S) B q) = _
    rw [matrixUnit, tr_rTensor_rankOne, ← he, e.inner_eq_ite, ← hdB]
    split_ifs <;> simp
  have hmean : ∀ q, LinearMap.trace ℂ (S ⊗[ℂ] B) (matrixUnit (S := S) B q)
      / Module.finrank ℂ (S ⊗[ℂ] B) = c q := fun q => by
    have hB' : (dB : ℂ) ≠ 0 := by exact_mod_cast hB
    rw [htrU, hdim, hc]
    dsimp only
    split_ifs
    · rw [Nat.cast_mul]
      field_simp
    · rw [zero_div]
  have hsum : ∑ q : Fin dS × Fin dS, ‖c q‖ ^ 2 = (dS : ℝ)⁻¹ := by
    have h : ∀ q : Fin dS × Fin dS, ‖c q‖ ^ 2
        = if q.1 = q.2 then ((dS : ℝ)⁻¹) ^ 2 else 0 := fun q => by
      simp only [hc]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun q _ => h q, Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  -- each matrix element
  have hterm : ∀ q, ∫ ψ, ‖⟪ψ, matrixUnit (S := S) B q ψ⟫_ℂ‖ ^ 2 ∂ν
      = ((tr (star (matrixUnit (S := S) B q) * matrixUnit B q)).re
          - ‖LinearMap.trace ℂ (S ⊗[ℂ] B) (matrixUnit (S := S) B q)‖ ^ 2 / (dS * dB : ℕ))
          / ((dS * dB : ℕ) * ((dS * dB : ℕ) + 1)) + ‖c q‖ ^ 2 := fun q => by
    set z := fun ψ => ⟪ψ, matrixUnit (S := S) B q ψ⟫_ℂ with hz
    have hzc : Continuous z := continuous_id.inner (matrixUnit B q).continuous
    have hint : ∫ ψ, z ψ ∂ν = c q := by
      rw [hz, hν.integral_inner_apply, hmean]
    have hexp : ∀ ψ, ‖z ψ‖ ^ 2
        = ‖z ψ - c q‖ ^ 2 + 2 * (conj (c q) * (z ψ - c q)).re + ‖c q‖ ^ 2 := fun ψ => by
      have h := @norm_add_sq ℂ ℂ _ _ _ (z ψ - c q) (c q)
      rw [sub_add_cancel] at h
      have h' : (c q * conj (z ψ - c q)).re = (conj (c q) * (z ψ - c q)).re := by
        rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
      rw [h, RCLike.inner_apply, RCLike.re_to_complex, h']
    have i1 : Integrable (fun ψ => ‖z ψ - c q‖ ^ 2) ν := hν.integrable (by fun_prop)
    have i2 : Integrable (fun ψ => conj (c q) * (z ψ - c q)) ν := hν.integrable (by fun_prop)
    have i3 : Integrable (fun ψ => 2 * (conj (c q) * (z ψ - c q)).re) ν :=
      hν.integrable (by fun_prop)
    have hmid : ∫ ψ, 2 * (conj (c q) * (z ψ - c q)).re ∂ν = 0 := by
      have h : ∫ ψ, (conj (c q) * (z ψ - c q)).re ∂ν = 0 := by
        have h := integral_re i2
        simp only [RCLike.re_to_complex] at h
        rw [h, integral_const_mul, integral_sub (hν.integrable hzc) (integrable_const _), hint,
          integral_const, probReal_univ, one_smul, sub_self, mul_zero, Complex.zero_re]
      rw [integral_const_mul, h, mul_zero]
    have hvar := hν.integral_sq_norm_inner_apply_sub (matrixUnit (S := S) B q)
    rw [hmean, hdim] at hvar
    change ∫ ψ, ‖z ψ‖ ^ 2 ∂ν = _
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp)]
    have e1 := integral_add (i1.add i3) (integrable_const (‖c q‖ ^ 2))
    have e2 := integral_add i1 i3
    simp only [Pi.add_apply] at e1 e2
    rw [e1, e2, hmid, add_zero, integral_const, probReal_univ, one_smul]
    exact congrArg (· + ‖c q‖ ^ 2) hvar
  have hHS : ∑ q, (tr (star (matrixUnit (S := S) B q) * matrixUnit B q)).re
      = dS * (dS * dB : ℕ) := by
    set b := stdOrthonormalBasis ℂ (S ⊗[ℂ] B) with hb
    have h : ∀ q, (tr (star (matrixUnit (S := S) B q) * matrixUnit B q)).re
        = ∑ k, ‖matrixUnit (S := S) B q (b k)‖ ^ 2 := fun q => by
      rw [tr_eq_sum_inner b, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
    rw [Finset.sum_congr rfl fun q _ => h q, Finset.sum_comm]
    simp only [sum_sq_norm_matrixUnit, b.norm_eq_one, one_pow, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdim, ← hdS]
    ring
  have htrsum : ∑ q, ‖LinearMap.trace ℂ (S ⊗[ℂ] B) (matrixUnit (S := S) B q)‖ ^ 2
      = dS * (dB : ℝ) ^ 2 := by
    have h : ∀ q : Fin dS × Fin dS, ‖LinearMap.trace ℂ (S ⊗[ℂ] B) (matrixUnit (S := S) B q)‖ ^ 2
        = if q.1 = q.2 then (dB : ℝ) ^ 2 else 0 := fun q => by
      rw [htrU]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun q _ => h q, Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← hdS]
  have hae : (fun ψ => (tr (pureReducedOp ψ * pureReducedOp ψ)).re)
      =ᵐ[ν] fun ψ => ∑ q, ‖⟪ψ, matrixUnit (S := S) B q ψ⟫_ℂ‖ ^ 2 := by
    filter_upwards [hν.ae_norm_eq_one] with ψ hψ
    have hX : IsSelfAdjoint (pureReducedOp ψ) := by
      rw [pureReducedOp_eq ψ hψ]
      exact (ofState ⟨ψ, hψ⟩).reducedFst.isPositive.isSelfAdjoint
    rw [re_tr_mul_self_eq_sum e hX]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h : ⟪e q.1, pureReducedOp ψ (e q.2)⟫_ℂ = ⟪ψ, matrixUnit (S := S) B q ψ⟫_ℂ := by
      rw [pureReducedOp_eq ψ hψ, ← tr_mul_rankOne, tr_reducedFst_mul, tr_ofState_mul, matrixUnit]
    rw [h]
  have hint : ∀ q ∈ Finset.univ, Integrable
      (fun ψ => ‖⟪ψ, matrixUnit (S := S) B q ψ⟫_ℂ‖ ^ 2) ν := fun q _ =>
    hν.integrable ((continuous_id.inner (matrixUnit (S := S) B q).continuous).norm.pow 2)
  rw [integral_congr_ae hae, integral_finsetSum _ hint,
    Finset.sum_congr rfl fun q _ => hterm q, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_sub_distrib, ← Finset.sum_div, hsum, hHS, htrsum]
  push_cast
  field_simp
  ring

end Subsystem

end PhysicsMath.StatisticalMechanics.ClosedQuantumSystems

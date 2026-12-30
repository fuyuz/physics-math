module

public import PhysicsMath.CondensedMatter.ChargePumps.Transport
public import PhysicsMath.CondensedMatter.ChernInsulators.HallConductance
public import PhysicsMath.StatisticalMechanics.LinearResponse.HallResponse.FieldDerivative

/-!
# The Thouless pump

Non-interacting electrons in a one-dimensional crystal with the Bloch Hamiltonian `H(k, λ)`, an
`n × n` matrix, with period `2π` in the crystal momentum `k` and in the parameter `λ`, and a gap at
`μ` for all `(k, λ)`. The parameter is changed through one period in the time `T`, `λ = 2πt/T`. At
the time `0` the states below `μ` are filled. Then the number of electrons transported during one
cycle is the Chern number `C` of the filled states on the torus of `(k, λ)`, up to an error of
order `ħ / T` (D. J. Thouless): the charge per cycle is quantized in the limit of slow driving.

The sign: electrons that move towards increasing position count positively, and
`C = (1 / 2πi) ∫∫ tr (P [∂_k P, ∂_λ P]) dk dλ`, see `ChernInsulators/Basic.lean`.

## Physical assumptions
The von Neumann equation with a time-dependent Hamiltonian,
`LinearResponse.IsVonNeumannEvolution`. Independent electrons, translation invariance, zero
temperature at the start and a gap at `μ`. The current of a momentum is
`(1/ħ) tr (ρ_k ∂_k H)`, an input, the same as in `LinearResponse/HallResponse.lean`. The
Hamiltonian is an input.

## Main definitions
- `blochObservable hH`, `bandOperator hH`: `H(k, λ)` and the filled band as operators on `ℂⁿ`
- `pumpSolution ħ hH T`: the density matrices that start in the filled band

## Main results
- `exists_norm_transportedCharge_sub_integral_le`: the charge transported during a part of the
  cycle is the flux of the Berry curvature, up to `C ħ / T`
- `exists_abs_transportedCharge_sub_chernNumber_le`: **Thouless's theorem**,
  `|Q(T) - C| ≤ K ħ / T`
- `tendsto_transportedCharge`: `Q → C` for slow driving
- `chernNumber_filledBand_eq_of_continuousOn` (`Robustness.lean`): the integer does not change
  along a continuous family of pumps with an open gap

## Not covered
Interactions, disorder, finite temperature, boundaries of the sample (where the pumped charge is
collected), errors smaller than `ħ / T` for a smooth switching on of the change.

## References
- D. J. Thouless, *Quantization of particle transport*, Phys. Rev. B **27**, 6083 (1983)
- J. E. Avron, R. Seiler, L. G. Yaffe, *Adiabatic theorems and applications to the quantum Hall
  effect*, Commun. Math. Phys. **110**, 33 (1987)
-/

@[expose] public section

open Matrix Set Filter intervalIntegral MeasureTheory
open scoped Real Topology

namespace PhysicsMath.CondensedMatter.ChargePumps

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.QuantumMechanics.AdiabaticTheorem PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.CondensedMatter.ChernInsulators PhysicsMath.Mathematics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Matrices as operators -/

/-- `toOp` as a continuous linear map of the entries. -/
private noncomputable def entriesToOp :
    (n → n → ℂ) →L[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
  LinearMap.toContinuousLinearMap
    ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)).toAlgEquiv.toLinearEquiv.toLinearMap
      ∘ₗ (Matrix.ofLinearEquiv ℂ).toLinearMap)

private theorem entriesToOp_apply (M : Matrix n n ℂ) : entriesToOp (fun i j => M i j) = toOp M :=
  rfl

theorem contDiff_toOp {M : ℝ × ℝ → Matrix n n ℂ} {N : ℕ∞} (h : ∀ q, SmoothMatrixAt N M q) :
    ContDiff ℝ N fun q => toOp (M q) :=
  ((entriesToOp.restrictScalars ℝ).contDiff.comp
    (contDiff_pi.2 fun i => contDiff_pi.2 fun j => contDiff_iff_contDiffAt.2 fun q => h q i j) :)

theorem fderiv_toOp {M : ℝ × ℝ → Matrix n n ℂ} {q : ℝ × ℝ}
    (h : ∀ i j, DifferentiableAt ℝ (fun x => M x i j) q) (e : ℝ × ℝ) :
    fderiv ℝ (fun q => toOp (M q)) q e = toOp (matrixDeriv e M q) := by
  have h1 : HasFDerivAt (fun x => fun i j => M x i j)
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
        fderiv ℝ (fun x => M x i j) q) q :=
    hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun j => (h i j).hasFDerivAt
  have h2 := (entriesToOp.restrictScalars ℝ).hasFDerivAt.comp q h1
  exact DFunLike.congr_fun h2.fderiv e

theorem tr_toOp (M : Matrix n n ℂ) : tr (toOp M) = M.trace := by
  have h : ((toOp M : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
      EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n)
      = Matrix.toLin (EuclideanSpace.basisFun n ℂ).toBasis
        (EuclideanSpace.basisFun n ℂ).toBasis M := by
    rw [toOp, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rw [tr, h, LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun n ℂ).toBasis,
    LinearMap.toMatrix_toLin]

/-! ### The gap in the form that the adiabatic theorem needs -/

/-- No matrix that maps between the filled and the empty states commutes with `H`. -/
theorem eq_zero_of_commute_of_isEigenbasis {H P U Z : Matrix n n ℂ} {E : n → ℝ} {S : Finset n}
    (h : IsEigenbasis H P U E S) (hZ : H * Z = Z * H) (h1 : P * Z * P = 0)
    (h2 : (1 - P) * Z * (1 - P) = 0) : Z = 0 := by
  have hU : Uᴴ * U = 1 := h.unitary
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  set χ : n → ℂ := fun a => if a ∈ S then 1 else 0 with hχ
  set W := Uᴴ * Z * U with hW
  have hmul : ∀ A B : Matrix n n ℂ, Uᴴ * (A * B) * U = (Uᴴ * A * U) * (Uᴴ * B * U) := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul]
  have hQ : Uᴴ * P * U = diagonal χ := by
    rw [h.proj, ← hχ]
    simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hQ' : Uᴴ * (1 - P) * U = 1 - diagonal χ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU, hQ]
  have hD : Uᴴ * H * U = diagonal fun a => (E a : ℂ) := by
    rw [Matrix.mul_assoc, h.eigen, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hW0 : W = 0 := by
    ext a b
    have e0 := congrArg (fun M => (Uᴴ * M * U) a b) hZ
    have e1 := congrArg (fun M => (Uᴴ * M * U) a b) h1
    have e2 := congrArg (fun M => (Uᴴ * M * U) a b) h2
    have h1' : (1 : Matrix n n ℂ) - diagonal χ = diagonal fun c => 1 - χ c := by
      rw [← diagonal_one, diagonal_sub]
    simp only [hmul, hQ, hQ', hD, ← hW, h1', Matrix.mul_zero, Matrix.zero_mul,
      Matrix.zero_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at e0 e1 e2
    rw [Matrix.zero_apply]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simpa [hχ, ha, hb] using e1
    · have hne : (E a : ℂ) - E b ≠ 0 :=
        sub_ne_zero.2 fun e => h.gap a ha b hb (Complex.ofReal_injective e)
      exact (mul_eq_zero.1 (show ((E a : ℂ) - E b) * W a b = 0 by
        linear_combination e0)).resolve_left hne
    · have hne : (E a : ℂ) - E b ≠ 0 :=
        sub_ne_zero.2 fun e => h.gap b hb a ha (Complex.ofReal_injective e).symm
      exact (mul_eq_zero.1 (show ((E a : ℂ) - E b) * W a b = 0 by
        linear_combination e0)).resolve_left hne
    · simpa [hχ, ha, hb] using e2
  have e : U * W * Uᴴ = Z := by
    simp only [hW, Matrix.mul_assoc, hU', Matrix.mul_one]
    rw [← Matrix.mul_assoc, hU', Matrix.one_mul]
  rw [← e, hW0, Matrix.mul_zero, Matrix.zero_mul]

variable {H : ℝ × ℝ → Matrix n n ℂ} {μ : ℝ}

/-- The Bloch Hamiltonian as an observable on `ℂⁿ`. -/
noncomputable def blochObservable (hH : IsGappedHamiltonian H μ) (q : ℝ × ℝ) :
    Observable (EuclideanSpace ℂ n) :=
  hermitianObservable (H q) (hH.isHermitian q)

/-- The projection on the filled states as an operator on `ℂⁿ`. -/
noncomputable def bandOperator (hH : IsGappedHamiltonian H μ) (q : ℝ × ℝ) :
    EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  toOp (hH.filledBand q)

theorem coe_blochObservable (hH : IsGappedHamiltonian H μ) (q : ℝ × ℝ) :
    (blochObservable hH q : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) = toOp (H q) := rfl

/-- A gapped Bloch Hamiltonian satisfies the hypotheses of the adiabatic theorem for bands. -/
theorem isSeparatedBands (hH : IsGappedHamiltonian H μ) :
    IsSeparatedBands (blochObservable hH) (bandOperator hH) where
  contDiff_K := contDiff_toOp (N := 2) hH.smooth
  contDiff_P := contDiff_toOp (N := 2) hH.isBand.smooth
  proj q := ⟨by
      rw [IsIdempotentElem, bandOperator, ← map_mul, hH.isBand.idem], by
      rw [IsSelfAdjoint, bandOperator, ← map_star]
      exact congrArg _ (hH.isBand.isHermitian q)⟩
  comm q := by
    rw [commute_iff_eq, coe_blochObservable, bandOperator, ← map_mul, ← map_mul,
      hH.commute_filledBand]
  separated q Z hZ h1 h2 := by
    obtain ⟨M, rfl⟩ : ∃ M : Matrix n n ℂ, toOp M = Z :=
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)).surjective Z
    have hinj : Function.Injective (toOp : Matrix n n ℂ → _) :=
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)).injective
    have hM : M = 0 := by
      refine eq_zero_of_commute_of_isEigenbasis (hH.isEigenbasis q) (hinj ?_) (hinj ?_) (hinj ?_)
      · simp only [toOp, map_mul]
        exact hZ.eq
      · simp only [toOp, map_mul, map_zero]
        exact h1
      · simp only [toOp, map_mul, map_sub, map_one, map_zero]
        exact h2
    rw [hM, toOp, map_zero]

theorem blochObservable_periodic (hH : IsGappedHamiltonian H μ) (q : ℝ × ℝ) :
    blochObservable hH (q + (2 * π, 0)) = blochObservable hH q :=
  Subtype.ext (congrArg toOp (hH.periodic_fst q))

theorem bandOperator_periodic (hH : IsGappedHamiltonian H μ) (q : ℝ × ℝ) :
    bandOperator hH (q + (2 * π, 0)) = bandOperator hH q :=
  congrArg toOp (hH.isBand.periodic_fst q)

theorem operatorCurvature_bandOperator (hH : IsGappedHamiltonian H μ) (q : ℝ × ℝ) :
    operatorCurvature (bandOperator hH) q = berryCurvature hH.filledBand q := by
  have hd : ∀ i j, DifferentiableAt ℝ (fun x => hH.filledBand x i j) q := fun i j =>
    (hH.isBand.smooth q).differentiableAt two_ne_zero i j
  have e : ∀ e, fderiv ℝ (bandOperator hH) q e = toOp (matrixDeriv e hH.filledBand q) :=
    fderiv_toOp hd
  rw [operatorCurvature, e, e, bandOperator, ← map_mul, ← map_mul, ← map_sub, ← map_mul,
    tr_toOp, berryCurvature, projectionCurvature]

/-- The current in terms of the matrices: `(1/ħ) ∫ dk/2π tr (ρ_k ∂_k H)`. -/
theorem pumpCurrent_blochObservable (hH : IsGappedHamiltonian H μ) (ħ T t : ℝ)
    (ρ : ℝ → ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
    pumpCurrent ħ (blochObservable hH) T ρ t = (1 / ħ) * ∫ k in (0 : ℝ)..2 * π,
      (tr (ρ k t * toOp (matrixDeriv (1, 0) H (k, 2 * π * t / T)))).re / (2 * π) := by
  have e : ∀ k, fderiv ℝ (fun q => toOp (H q)) (k, 2 * π * t / T) (1, 0)
      = toOp (matrixDeriv (1, 0) H (k, 2 * π * t / T)) := fun k =>
    fderiv_toOp (fun i j => (hH.smooth _).differentiableAt two_ne_zero i j) (1, 0)
  simp only [pumpCurrent, coe_blochObservable, e]

/-! ### The solutions of the von Neumann equation -/

/-- The density matrices of the momenta `k` that are the filled band at the time `0`. -/
noncomputable def pumpSolution (ħ : ℝ) (hH : IsGappedHamiltonian H μ) (T k : ℝ) :
    ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  evolve ħ (pumpHamiltonian (blochObservable hH) T k) (bandOperator hH (k, 0))

/-- They solve the von Neumann equation: the hypotheses of the theorems below can be satisfied. -/
theorem isVonNeumannEvolution_pumpSolution {ħ : ℝ} (hħ : 0 < ħ) (hH : IsGappedHamiltonian H μ)
    (T k : ℝ) : IsVonNeumannEvolution ħ (pumpHamiltonian (blochObservable hH) T k)
      (pumpSolution ħ hH T k) :=
  isVonNeumannEvolution_evolve ((isSeparatedBands hH).contDiff_K.continuous.comp
    (continuous_const.prodMk (by fun_prop :
      Continuous fun t : ℝ => 2 * π * (t / T)))) hħ _

theorem pumpSolution_zero (ħ : ℝ) (hH : IsGappedHamiltonian H μ) (T k : ℝ) :
    pumpSolution ħ hH T k 0 = bandOperator hH (k, 0) :=
  evolve_zero _

/-! ### The theorem of Thouless -/

/-- **The charge transported during a part of a cycle** depends only on the path of the
Hamiltonian, not on the speed: it is `-(i/2π) ∫₀^{2π} ∫₀^l F dλ dk`, the flux of the Berry
curvature, up to an error of order `ħ / T`. -/
theorem exists_norm_transportedCharge_sub_integral_le (hH : IsGappedHamiltonian H μ) :
    ∃ C, 0 ≤ C ∧ ∀ ħ T : ℝ, 0 < ħ → 0 < T →
      ∀ ρ : ℝ → ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n,
      (∀ k, IsVonNeumannEvolution ħ (pumpHamiltonian (blochObservable hH) T k) (ρ k)) →
      (∀ k, ρ k 0 = bandOperator hH (k, 0)) → ∀ l ∈ Icc 0 (2 * π),
        ‖(transportedCharge ħ (blochObservable hH) T ρ (l * T / (2 * π)) : ℂ)
          - -(Complex.I / (2 * π)) * ∫ k in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..l,
            berryCurvature hH.filledBand (k, y)‖ ≤ C * ħ / T := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_transportedCharge_sub_le (isSeparatedBands hH)
    (blochObservable_periodic hH) (bandOperator_periodic hH)
  refine ⟨C, hC0, fun ħ T hħ hT ρ hρ hρ0 l hl => ?_⟩
  have h := hC ħ T hħ hT ρ hρ hρ0 l hl
  simp only [operatorCurvature_bandOperator] at h
  set z := -(Complex.I / (2 * π)) * ∫ k in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..l,
    berryCurvature hH.filledBand (k, y) with hz
  -- the flux is real, since the curvature is imaginary
  have hzr : (z.re : ℂ) = z := by
    refine Complex.conj_eq_iff_re.1 ?_
    have hF : ∀ q, starRingEnd ℂ (berryCurvature hH.filledBand q)
        = -berryCurvature hH.filledBand q := hH.isBand.star_berryCurvature
    have hI : starRingEnd ℂ (∫ k in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..l,
          berryCurvature hH.filledBand (k, y))
        = -∫ k in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..l, berryCurvature hH.filledBand (k, y) := by
      have hc : ∀ (f : ℝ → ℂ) (a b : ℝ), ∫ x in a..b, starRingEnd ℂ (f x)
          = starRingEnd ℂ (∫ x in a..b, f x) := fun f a b => by
        simp only [intervalIntegral, integral_conj, map_sub]
      simp only [← hc, hF, intervalIntegral.integral_neg]
    rw [hz, map_mul, hI, map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
      map_ofNat]
    ring
  rw [← hzr, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h

/-- **Thouless's theorem**: the number of electrons transported during one cycle is the Chern
number `C` of the filled states on the torus of `(k, λ)`, an integer, up to an error of at most
`K ħ / T`, where `K` depends only on the Hamiltonian. -/
theorem exists_abs_transportedCharge_sub_chernNumber_le (hH : IsGappedHamiltonian H μ) :
    ∃ C : ℤ, chernNumber hH.filledBand = C ∧ ∃ K, 0 ≤ K ∧ ∀ ħ T : ℝ, 0 < ħ → 0 < T →
      ∀ ρ : ℝ → ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n,
      (∀ k, IsVonNeumannEvolution ħ (pumpHamiltonian (blochObservable hH) T k) (ρ k)) →
      (∀ k, ρ k 0 = bandOperator hH (k, 0)) →
        |transportedCharge ħ (blochObservable hH) T ρ T - C| ≤ K * ħ / T := by
  obtain ⟨C, hC⟩ := hH.isBand.exists_chernNumber_eq
  obtain ⟨K, hK0, hK⟩ := exists_norm_transportedCharge_sub_integral_le hH
  refine ⟨C, hC, K, hK0, fun ħ T hħ hT ρ hρ hρ0 => ?_⟩
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have h := hK ħ T hħ hT ρ hρ hρ0 (2 * π) (right_mem_Icc.2 (by positivity))
  have e : -(Complex.I / (2 * π)) * (∫ k in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
      berryCurvature hH.filledBand (k, y)) = C := by
    rw [← hC, chernNumber_eq_integral]
    congr 1
    rw [mul_inv, Complex.inv_I, mul_neg, div_eq_inv_mul]
  rw [e, mul_div_cancel_left₀ T h2π, ← Complex.ofReal_intCast, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- **The pumped charge is quantized for slow driving**: `Q → C` as `T → ∞`. -/
theorem tendsto_transportedCharge (hH : IsGappedHamiltonian H μ) {ħ : ℝ} (hħ : 0 < ħ) :
    ∃ C : ℤ, chernNumber hH.filledBand = C ∧
      Tendsto (fun T => transportedCharge ħ (blochObservable hH) T (pumpSolution ħ hH T) T)
        atTop (𝓝 (C : ℝ)) := by
  obtain ⟨C, hC, K, -, hK⟩ := exists_abs_transportedCharge_sub_chernNumber_le hH
  refine ⟨C, hC, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
    (g := fun T => K * ħ / T) (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_id))⟩
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact hK ħ T hħ hT _ (isVonNeumannEvolution_pumpSolution hħ hH T)
    (pumpSolution_zero ħ hH T)

end PhysicsMath.CondensedMatter.ChargePumps

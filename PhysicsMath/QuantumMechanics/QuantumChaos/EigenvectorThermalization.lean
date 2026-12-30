module

public import PhysicsMath.Mathematics.RandomUnitVectors
public import PhysicsMath.StatisticalMechanics.ClosedQuantumSystems.Equilibration

/-!
# Matrix elements between random eigenvectors (Deutsch)

Let the eigenvectors `u_i` of a Hamiltonian be the columns of a random unitary matrix, in the
basis `b`. For a self-adjoint observable `A` then, with `D = tr A² - (tr A)²/N`:

`E ⟪u_i, A u_i⟫ = tr A/N`, `Var ⟪u_i, A u_i⟫ = D/(N (N + 1))`,
`E |⟪u_i, A u_j⟫|² = D/(N² - 1)` for `i ≠ j`.

With `‖A‖ ≤ 1` the variance of a diagonal element is at most `1/N` and the mean square of an
off-diagonal one at most `N/(N² - 1)`: **a given eigenvector gives almost the microcanonical value
`tr A/N`**, and the observable couples different eigenvectors only weakly.

With the equilibration of `ClosedQuantumSystems/Equilibration` this gives thermalization: the
long-time average of `⟨A⟩` differs from `tr A/N` by at most the square root of
`(∑_n |⟪u_n, A u_n⟫ - tr A/N|²)/d_eff`, **for all states at once**, and the average of the sum over
the eigenvectors is at most `‖A‖²`.

## Physical assumptions
That the eigenvectors of the Hamiltonian of a complicated system are distributed like the columns
of a random unitary matrix, independently of the observable and of its energies, is a
**statistical assumption**, an input (conjectured for quantum chaotic systems, not proved).
Everything that follows from it is exact. It is stronger than what a system with a local
Hamiltonian can satisfy: it gives the same value `tr A/N` at every energy, that is, infinite
temperature. The evolution is the von Neumann equation with a time-independent Hamiltonian. The
energies are assumed to be without degeneracy, and for the fluctuations in time the gaps as well.

## Main definitions
- `eigenbasis b U`: the basis `u_i = ∑_k U_ki b_k`
- `randomHamiltonian b e U`: the Hamiltonian with `H u_i = e_i u_i`
- `matrixElementSpread A`: `D`

## Main results
- `integral_diagonal_element`, `integral_sq_diagonal_element_sub`,
  `integral_sq_offDiagonal_element`
- `sq_equilibrium_sub_le`: deterministic bound for any Hamiltonian with eigenvectors `u_i`
- `integral_sum_sq_diagonal_element_sub_le`, `probability_exists_state_deviation_le`
- `thermalization`: the time average and the fluctuations in time

## Not covered
Bounds for all eigenvectors at once that are uniform in `n` (they need higher moments); energy
dependence of the diagonal elements (the eigenstate thermalization hypothesis of Srednicki);
local Hamiltonians.

## References
- J. M. Deutsch, *Quantum statistical mechanics in a closed system*, Phys. Rev. A **43**, 2046
  (1991)
- L. D'Alessio, Y. Kafri, A. Polkovnikov, M. Rigol, *From quantum chaos and eigenstate
  thermalization to statistical mechanics and thermodynamics*, Adv. Phys. **65**, 239 (2016)
-/

@[expose] public section

open MeasureTheory Matrix Filter InnerProductSpace WithLp Finset
open scoped InnerProductSpace Topology ComplexConjugate

namespace PhysicsMath.QuantumMechanics.QuantumChaos

open PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.Foundations
open PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.StatisticalMechanics.ClosedQuantumSystems
open PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.QuantumMechanics.Entropy (energyBasis)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The orthonormal basis `u_i = ∑_k U_ki b_k` of the columns of `U`. -/
noncomputable def eigenbasis (b : OrthonormalBasis ι ℂ H) (U : unitaryGroup ι ℂ) :
    OrthonormalBasis ι ℂ H :=
  ((EuclideanSpace.basisFun ι ℂ).map (unitaryIsometry U)).map b.repr.symm

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
theorem eigenbasis_apply (b : OrthonormalBasis ι ℂ H) (U : unitaryGroup ι ℂ) (i : ι) :
    eigenbasis b U i = b.repr.symm (toLp 2 fun k => (U : Matrix ι ι ℂ) k i) := by
  rw [eigenbasis, OrthonormalBasis.map_apply, OrthonormalBasis.map_apply,
    unitaryIsometry_apply, EuclideanSpace.basisFun_apply]
  congr 1
  rw [PiLp.ofLp_single, mulVec_single_one]
  rfl

/-- `D = tr A² - (tr A)²/N`: how far the self-adjoint operator `A` is from a multiple of the
identity. -/
noncomputable def matrixElementSpread (A : H →L[ℂ] H) : ℝ :=
  (LinearMap.trace ℂ H (star A * A : H →L[ℂ] H)).re
    - ‖LinearMap.trace ℂ H A‖ ^ 2 / Module.finrank ℂ H

theorem matrixElementSpread_le (A : H →L[ℂ] H) :
    matrixElementSpread A ≤ Module.finrank ℂ H * ‖A‖ ^ 2 := by
  refine (sub_le_self _ (by positivity)).trans ?_
  set c := stdOrthonormalBasis ℂ H
  rw [LinearMap.trace_eq_sum_inner _ c, Complex.re_sum]
  have h : ∀ k, (⟪c k, (star A * A : H →L[ℂ] H) (c k)⟫_ℂ).re ≤ ‖A‖ ^ 2 := fun k => by
    have e : ⟪c k, (star A * A : H →L[ℂ] H) (c k)⟫_ℂ = ((‖A (c k)‖ ^ 2 : ℝ) : ℂ) := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
        Complex.ofReal_pow]
      rfl
    rw [e, Complex.ofReal_re]
    have h1 := A.le_opNorm (c k)
    rw [c.norm_eq_one, mul_one] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine (sum_le_sum fun k _ => h k).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

variable {μ : Measure (unitaryGroup ι ℂ)} (b : OrthonormalBasis ι ℂ H)

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
theorem continuous_eigenbasis (i : ι) : Continuous fun U => eigenbasis b U i := by
  simp only [eigenbasis_apply]
  refine b.repr.symm.continuous.comp ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k => ?_))
  fun_prop

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- Every eigenvector is a random unit vector. -/
private theorem isInvariantSphereMeasure_eigenbasis [MeasurableSpace H] [BorelSpace H]
    (hμ : IsInvariantUnitaryMeasure μ) (i : ι) :
    IsInvariantSphereMeasure (μ.map fun U => eigenbasis b U i) := by
  have h := (hμ.isInvariantSphereMeasure_column i).map b.repr.symm
  have hc : Continuous fun U : unitaryGroup ι ℂ => toLp 2 fun k => (U : Matrix ι ι ℂ) k i := by
    fun_prop
  rw [Measure.map_map b.repr.symm.continuous.measurable hc.measurable] at h
  convert h using 2
  funext U
  exact eigenbasis_apply b U i

omit [CompleteSpace H] in
/-- **The mean of a diagonal matrix element** is the microcanonical value `tr A/N`. -/
theorem integral_diagonal_element (hμ : IsInvariantUnitaryMeasure μ) (A : H →L[ℂ] H) (i : ι) :
    ∫ U, ⟪eigenbasis b U i, A (eigenbasis b U i)⟫_ℂ ∂μ
      = LinearMap.trace ℂ H A / Module.finrank ℂ H := by
  borelize H
  have h := (isInvariantSphereMeasure_eigenbasis b hμ i).integral_inner_apply A
  rwa [integral_map (continuous_eigenbasis b i).measurable.aemeasurable
    (by fun_prop : Continuous fun ψ : H => ⟪ψ, A ψ⟫_ℂ).aestronglyMeasurable] at h

/-- **The variance of a diagonal matrix element** is `D/(N (N + 1))`. -/
theorem integral_sq_diagonal_element_sub (hμ : IsInvariantUnitaryMeasure μ) (A : H →L[ℂ] H)
    (i : ι) :
    ∫ U, ‖⟪eigenbasis b U i, A (eigenbasis b U i)⟫_ℂ
        - LinearMap.trace ℂ H A / Module.finrank ℂ H‖ ^ 2 ∂μ
      = matrixElementSpread A / (Module.finrank ℂ H * (Module.finrank ℂ H + 1)) := by
  borelize H
  have h := (isInvariantSphereMeasure_eigenbasis b hμ i).integral_sq_norm_inner_apply_sub A
  rwa [integral_map (continuous_eigenbasis b i).measurable.aemeasurable
    (by fun_prop : Continuous fun ψ : H => ‖⟪ψ, A ψ⟫_ℂ
      - LinearMap.trace ℂ H A / Module.finrank ℂ H‖ ^ 2).aestronglyMeasurable] at h

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- All off-diagonal elements in one row have the same mean square. -/
private theorem integral_sq_element_eq (hμ : IsInvariantUnitaryMeasure μ) (A : H →L[ℂ] H)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) :
    ∫ U, ‖⟪eigenbasis b U i, A (eigenbasis b U k)⟫_ℂ‖ ^ 2 ∂μ
      = ∫ U, ‖⟪eigenbasis b U i, A (eigenbasis b U j)⟫_ℂ‖ ^ 2 ∂μ := by
  set G : Matrix ι ι ℂ → ℝ := fun M =>
    ‖⟪b.repr.symm (toLp 2 fun l => M l i), A (b.repr.symm (toLp 2 fun l => M l j))⟫_ℂ‖ ^ 2
    with hG
  have h1 : ∀ U : unitaryGroup ι ℂ,
      ‖⟪eigenbasis b U i, A (eigenbasis b U j)⟫_ℂ‖ ^ 2 = G U := fun U => by
    simp only [hG, eigenbasis_apply]
  have h2 : ∀ U : unitaryGroup ι ℂ, ‖⟪eigenbasis b U i, A (eigenbasis b U k)⟫_ℂ‖ ^ 2
      = G ((U : Matrix ι ι ℂ).submatrix (Equiv.refl ι) (Equiv.swap j k)) := fun U => by
    simp only [hG, eigenbasis_apply, submatrix_apply, Equiv.refl_apply,
      Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_left]
  simp only [h1, h2]
  exact hμ.integral_comp_perm _ _ G

omit [FiniteDimensional ℂ H] [DecidableEq ι] in
/-- The squares of a row of a self-adjoint operator add up to the diagonal element of its
square. -/
private theorem sum_sq_norm_inner_apply_of_isSelfAdjoint (c : OrthonormalBasis ι ℂ H)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (i : ι) :
    ∑ k, ‖⟪c i, A (c k)⟫_ℂ‖ ^ 2 = (⟪c i, (A * A) (c i)⟫_ℂ).re := by
  have hsym : ∀ x y : H, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := fun x y => hA.isSymmetric x y
  have e : ⟪c i, (A * A) (c i)⟫_ℂ = ((‖A (c i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ← hsym,
      inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [e, Complex.ofReal_re, ← c.sum_sq_norm_inner_right (A (c i))]
  exact sum_congr rfl fun k _ => by rw [← hsym, norm_inner_symm]

/-- The mean square of a diagonal element of a self-adjoint operator. -/
private theorem integral_sq_diagonal_element (hμ : IsInvariantUnitaryMeasure μ)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (i : ι) :
    ∫ U, ‖⟪eigenbasis b U i, A (eigenbasis b U i)⟫_ℂ‖ ^ 2 ∂μ
      = matrixElementSpread A / (Module.finrank ℂ H * (Module.finrank ℂ H + 1))
        + ((LinearMap.trace ℂ H A).re / Module.finrank ℂ H) ^ 2 := by
  have := hμ.isProbabilityMeasure
  set a : ℝ := (LinearMap.trace ℂ H A).re with ha
  set N : ℝ := ((Module.finrank ℂ H : ℕ) : ℝ) with hNdef
  have htr : LinearMap.trace ℂ H A = (a : ℂ) := by
    refine (Complex.conj_eq_iff_re.1 ?_).symm
    set c := stdOrthonormalBasis ℂ H
    rw [LinearMap.trace_eq_sum_inner _ c, map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [inner_conj_symm]
    exact hA.isSymmetric _ _
  set x : unitaryGroup ι ℂ → ℝ := fun U =>
    (⟪eigenbasis b U i, A (eigenbasis b U i)⟫_ℂ).re with hx
  have hreal : ∀ U, ⟪eigenbasis b U i, A (eigenbasis b U i)⟫_ℂ = (x U : ℂ) := fun U => by
    refine (Complex.conj_eq_iff_re.1 ?_).symm
    rw [inner_conj_symm]
    exact hA.isSymmetric _ _
  have hxc : Continuous x := by
    have h1 := continuous_eigenbasis (H := H) b i
    simp only [hx]
    fun_prop
  have hxi : Integrable x μ := hμ.integrable hxc
  have hmean : ∫ U, x U ∂μ = a / N := by
    have h := integral_diagonal_element b hμ A i
    simp only [hreal, htr] at h
    rw [integral_complex_ofReal, ← Complex.ofReal_natCast, ← Complex.ofReal_div] at h
    exact Complex.ofReal_injective h
  have hvar := integral_sq_diagonal_element_sub b hμ A i
  have hsq : ∀ U, ‖⟪eigenbasis b U i, A (eigenbasis b U i)⟫_ℂ‖ ^ 2 = x U ^ 2 := fun U => by
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e : ∀ U, ‖⟪eigenbasis b U i, A (eigenbasis b U i)⟫_ℂ
      - LinearMap.trace ℂ H A / Module.finrank ℂ H‖ ^ 2
      = x U ^ 2 - (2 * (a / N) * x U - (a / N) ^ 2) := fun U => by
    rw [hreal, htr, ← Complex.ofReal_natCast, ← hNdef, ← Complex.ofReal_div,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hfi : Integrable (fun U => x U ^ 2) μ := hμ.integrable (hxc.pow 2)
  have hgi : Integrable (fun U => 2 * (a / N) * x U - (a / N) ^ 2) μ :=
    (hxi.const_mul _).sub (integrable_const _)
  simp only [e] at hvar
  rw [integral_sub hfi hgi, integral_sub (hxi.const_mul _) (integrable_const _),
    integral_const_mul, hmean, integral_const, probReal_univ, one_smul, ← hNdef] at hvar
  simp only [hsq]
  linear_combination hvar

/-- **The mean square of an off-diagonal matrix element** of a self-adjoint observable is
`D/(N² - 1)`. -/
theorem integral_sq_offDiagonal_element (hμ : IsInvariantUnitaryMeasure μ)
    (A : Observable H) {i j : ι} (hij : i ≠ j) :
    ∫ U, ‖⟪eigenbasis b U i, (A : H →L[ℂ] H) (eigenbasis b U j)⟫_ℂ‖ ^ 2 ∂μ
      = matrixElementSpread (A : H →L[ℂ] H) / ((Module.finrank ℂ H : ℝ) ^ 2 - 1) := by
  set T : H →L[ℂ] H := (A : H →L[ℂ] H) with hT
  have hN : Module.finrank ℂ H = Fintype.card ι := Module.finrank_eq_card_basis b.toBasis
  set N : ℝ := ((Module.finrank ℂ H : ℕ) : ℝ) with hNdef
  have hN2 : (2 : ℝ) ≤ N := by
    have : 1 < Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩
    rw [hNdef]
    exact_mod_cast (by omega : 2 ≤ Module.finrank ℂ H)
  set f : ι → unitaryGroup ι ℂ → ℝ := fun k U =>
    ‖⟪eigenbasis b U i, T (eigenbasis b U k)⟫_ℂ‖ ^ 2 with hf
  have hfi : ∀ k, Integrable (f k) μ := fun k => by
    refine hμ.integrable ?_
    have h1 := continuous_eigenbasis (H := H) b i
    have h2 := continuous_eigenbasis (H := H) b k
    simp only [hf]
    fun_prop
  -- the sum of the squares of a row is the diagonal element of `A²`
  have hsq : ∫ U, ∑ k, f k U ∂μ = (LinearMap.trace ℂ H (T * T : H →L[ℂ] H)).re / N := by
    have hi : Integrable (fun U => ⟪eigenbasis b U i, (T * T) (eigenbasis b U i)⟫_ℂ) μ := by
      refine hμ.integrable ?_
      have h1 := continuous_eigenbasis (H := H) b i
      fun_prop
    have hsum : ∀ U, ∑ k, f k U
        = RCLike.re ⟪eigenbasis b U i, (T * T) (eigenbasis b U i)⟫_ℂ := fun U =>
      sum_sq_norm_inner_apply_of_isSelfAdjoint (eigenbasis b U) A.2 i
    simp only [hsum]
    rw [integral_re hi, integral_diagonal_element b hμ (T * T) i, RCLike.re_to_complex, hNdef,
      ← Complex.ofReal_natCast, Complex.div_ofReal_re]
  have hD : matrixElementSpread T
      = (LinearMap.trace ℂ H (T * T : H →L[ℂ] H)).re - (LinearMap.trace ℂ H T).re ^ 2 / N := by
    have htr : ((LinearMap.trace ℂ H T).re : ℂ) = LinearMap.trace ℂ H T := by
      refine Complex.conj_eq_iff_re.1 ?_
      rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ H), map_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [inner_conj_symm]
      exact A.2.isSymmetric _ _
    rw [matrixElementSpread, A.2.star_eq, ← htr, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Complex.ofReal_re]
  -- solve for the off-diagonal element
  have htot : ∫ U, f i U ∂μ + (N - 1) * ∫ U, f j U ∂μ
      = (LinearMap.trace ℂ H (T * T : H →L[ℂ] H)).re / N := by
    rw [← hsq, integral_finsetSum _ fun k _ => hfi k, ← add_sum_erase _ _ (mem_univ i),
      sum_congr rfl (g := fun _ => ∫ U, f j U ∂μ) fun k hk =>
        integral_sq_element_eq b hμ T hij (ne_of_mem_erase hk).symm,
      sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul, ← hN,
      Nat.cast_sub (by rw [hN]; exact Fintype.card_pos_iff.2 ⟨i⟩), Nat.cast_one, ← hNdef]
  have hdiag : ∫ U, f i U ∂μ
      = matrixElementSpread T / (N * (N + 1)) + ((LinearMap.trace ℂ H T).re / N) ^ 2 :=
    integral_sq_diagonal_element b hμ A.2 i
  have h0 : N ≠ 0 := by positivity
  have h1 : N + 1 ≠ 0 := by positivity
  have h2 : N - 1 ≠ 0 := by linarith
  have h3 : N ^ 2 - 1 = (N - 1) * (N + 1) := by ring
  have h4 : (LinearMap.trace ℂ H (T * T : H →L[ℂ] H)).re
      = matrixElementSpread T + (LinearMap.trace ℂ H T).re ^ 2 / N := by
    rw [hD]
    ring
  rw [hdiag, h4] at htot
  have key : ∫ U, f j U ∂μ = matrixElementSpread T / (N ^ 2 - 1) := by
    rw [h3, eq_div_iff (mul_ne_zero h2 h1)]
    field_simp at htot
    apply mul_left_cancel₀ (pow_ne_zero 2 h0)
    linear_combination htot
  exact key

/-! ### Thermalization -/

/-- The Hamiltonian with the eigenvectors `eigenbasis b U` and the energies `e`. -/
noncomputable def randomHamiltonian (e : ι → ℝ) (U : unitaryGroup ι ℂ) : Observable H :=
  ⟨∑ i, (e i : ℂ) • rankOne ℂ (eigenbasis b U i) (eigenbasis b U i), by
    refine isSelfAdjoint_sum _ fun i _ => IsSelfAdjoint.smul (Complex.conj_ofReal _) ?_
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2
      (InnerProductSpace.isSymmetric_rankOne_self _))⟩

omit [FiniteDimensional ℂ H] in
theorem randomHamiltonian_apply_eigenbasis (e : ι → ℝ) (U : unitaryGroup ι ℂ) (j : ι) :
    (randomHamiltonian b e U : H →L[ℂ] H) (eigenbasis b U j)
      = (e j : ℂ) • eigenbasis b U j := by
  simp only [randomHamiltonian, _root_.sum_apply, _root_.smul_apply, rankOne_apply,
    OrthonormalBasis.inner_eq_ite]
  simp

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- A diagonal element between two projections on the same unit vector. -/
private theorem tr_rankOne_sandwich (c : OrthonormalBasis ι ℂ H) (n : ι) (X Y : H →L[ℂ] H) :
    tr (rankOne ℂ (c n) (c n) * X * rankOne ℂ (c n) (c n) * Y)
      = ⟪c n, X (c n)⟫_ℂ * ⟪c n, Y (c n)⟫_ℂ := by
  have h : ∀ k, ⟪c k, (rankOne ℂ (c n) (c n) * X * rankOne ℂ (c n) (c n) * Y) (c k)⟫_ℂ
      = if k = n then ⟪c n, X (c n)⟫_ℂ * ⟪c n, Y (c n)⟫_ℂ else 0 := fun k => by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      rankOne_apply, map_smul, inner_smul_right, OrthonormalBasis.inner_eq_ite c k n]
    split_ifs with hk
    · subst hk
      ring
    · ring
  rw [tr, LinearMap.trace_eq_sum_inner _ c]
  simp only [ContinuousLinearMap.coe_coe, h]
  rw [sum_ite_eq' univ n, ite_eq_left (mem_univ n)]

section

variable {Ham : Observable H} {c : OrthonormalBasis ι ℂ H} {e : ι → ℝ}
  (he : Function.Injective e) (hc : ∀ n, (Ham : H →L[ℂ] H) (c n) = (e n : ℂ) • c n)
include he hc

/-- Without degeneracy the eigenprojection is the projection on the eigenvector. -/
private theorem eigenProj_eq_rankOne (n : ι) : eigenProj Ham (e n) = rankOne ℂ (c n) (c n) := by
  have h : univ.filter (fun m => e m = e n) = {n} := by
    ext m
    simp [he.eq_iff]
  rw [eigenProj_eq_of_basis Ham c hc, h, sum_singleton]

/-- Without degeneracy the population of a level is the diagonal element of the state. -/
private theorem population_eq_inner (ρ : DensityOperator H) (n : ι) :
    (population Ham ρ (e n) : ℂ) = ⟪c n, ρ.op (c n)⟫_ℂ := by
  have h := tr_eigenProj_conj Ham ρ (e n)
  have h1 := tr_rankOne_sandwich c n ρ.op 1
  rw [mul_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    c.inner_eq_one, mul_one] at h1
  rw [eigenProj_eq_rankOne he hc, h1] at h
  exact h.symm

/-- **The equilibrium value is the average of the diagonal elements**, weighted with the
populations. -/
private theorem tr_equilibriumState_mul_eq_sum (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    tr ((equilibriumState Ham ρ).op * A)
      = ∑ n, (population Ham ρ (e n) : ℂ) * ⟪c n, A (c n)⟫_ℂ := by
  have hadd : ∀ (s : Finset ι) (F : ι → H →L[ℂ] H), tr (∑ n ∈ s, F n) = ∑ n ∈ s, tr (F n) :=
    fun s F => by simp [tr]
  change tr (dephase Ham ρ.op * A) = _
  rw [dephase, energies_eq_of_basis Ham c hc, sum_image he.injOn, sum_mul, hadd]
  refine sum_congr rfl fun n _ => ?_
  rw [eigenProj_eq_rankOne he hc, tr_rankOne_sandwich, population_eq_inner he hc]

end

/-- **The equilibrium value is close to the microcanonical value** for every Hamiltonian with
eigenvectors `c_n` without degeneracy and every state:
`|Tr (ω A) - a|² ≤ (∑_n |⟪c_n, A c_n⟫ - a|²)/d_eff`. -/
theorem sq_equilibrium_sub_le (Ham : Observable H) (c : OrthonormalBasis ι ℂ H) {e : ι → ℝ}
    (he : Function.Injective e) (hc : ∀ n, (Ham : H →L[ℂ] H) (c n) = (e n : ℂ) • c n)
    (ρ : DensityOperator H) (A : H →L[ℂ] H) (a : ℂ) :
    ‖tr ((equilibriumState Ham ρ).op * A) - a‖ ^ 2
      ≤ (∑ n, ‖⟪c n, A (c n)⟫_ℂ - a‖ ^ 2) / effectiveDim Ham ρ := by
  have hE := energies_eq_of_basis Ham c hc
  have hsum : ∑ n, population Ham ρ (e n) = 1 := by
    have h := sum_population Ham ρ
    rwa [hE, sum_image he.injOn] at h
  have hsq : ∑ E ∈ energies Ham, population Ham ρ E ^ 2 = ∑ n, population Ham ρ (e n) ^ 2 := by
    rw [hE, sum_image he.injOn]
  have hdiff : tr ((equilibriumState Ham ρ).op * A) - a
      = ∑ n, (population Ham ρ (e n) : ℂ) * (⟪c n, A (c n)⟫_ℂ - a) := by
    simp only [tr_equilibriumState_mul_eq_sum he hc, mul_sub, sum_sub_distrib]
    rw [← sum_mul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]
  rw [effectiveDim, div_inv_eq_mul, hsq, hdiff, mul_comm]
  have h1 : ‖∑ n, (population Ham ρ (e n) : ℂ) * (⟪c n, A (c n)⟫_ℂ - a)‖
      ≤ ∑ n, population Ham ρ (e n) * ‖⟪c n, A (c n)⟫_ℂ - a‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (population_nonneg Ham ρ _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The sum over the eigenvectors of the squared distances of the diagonal elements from the
microcanonical value `tr A/N`. -/
noncomputable def diagonalSpread (A : H →L[ℂ] H) (U : unitaryGroup ι ℂ) : ℝ :=
  ∑ n, ‖⟪eigenbasis b U n, A (eigenbasis b U n)⟫_ℂ
    - LinearMap.trace ℂ H A / Module.finrank ℂ H‖ ^ 2

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
theorem continuous_diagonalSpread (A : H →L[ℂ] H) : Continuous (diagonalSpread b A) := by
  refine continuous_finsetSum _ fun n _ => ?_
  have h := continuous_eigenbasis b n
  fun_prop

/-- **The average of the sum is at most `‖A‖²`**, however large the system. -/
theorem integral_sum_sq_diagonal_element_sub_le (hμ : IsInvariantUnitaryMeasure μ)
    (A : H →L[ℂ] H) : ∫ U, diagonalSpread b A U ∂μ ≤ ‖A‖ ^ 2 := by
  unfold diagonalSpread
  rw [integral_finsetSum]
  swap
  · refine fun n _ => hμ.integrable ?_
    have h := continuous_eigenbasis b n
    fun_prop
  simp only [integral_sq_diagonal_element_sub b hμ]
  have hN : Module.finrank ℂ H = Fintype.card ι := Module.finrank_eq_card_basis b.toBasis
  have hD := matrixElementSpread_le A
  rw [sum_const, card_univ, nsmul_eq_mul, ← hN]
  set N : ℝ := ((Module.finrank ℂ H : ℕ) : ℝ) with hNdef
  rcases eq_or_ne N 0 with h0 | h0
  · rw [h0, zero_mul]
    positivity
  have hpos : 0 < N := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
  have e : N * (matrixElementSpread A / (N * (N + 1))) = matrixElementSpread A / (N + 1) := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖A‖]

/-- **Almost all choices of eigenvectors thermalize every state**: the probability that some state
with `d_eff ≥ d` has an equilibrium value of `A` that differs from `tr A/N` by at least `ε` is at
most `‖A‖²/(ε² d)`. -/
theorem probability_exists_state_deviation_le (hμ : IsInvariantUnitaryMeasure μ) {e : ι → ℝ}
    (he : Function.Injective e) (A : H →L[ℂ] H) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) :
    μ.real {U | ∃ ρ : DensityOperator H, d ≤ effectiveDim (randomHamiltonian b e U) ρ ∧
        ε ≤ ‖tr ((equilibriumState (randomHamiltonian b e U) ρ).op * A)
          - LinearMap.trace ℂ H A / Module.finrank ℂ H‖}
      ≤ ‖A‖ ^ 2 / (ε ^ 2 * d) := by
  have := hμ.isProbabilityMeasure
  have hsub : {U | ∃ ρ : DensityOperator H, d ≤ effectiveDim (randomHamiltonian b e U) ρ ∧
        ε ≤ ‖tr ((equilibriumState (randomHamiltonian b e U) ρ).op * A)
          - LinearMap.trace ℂ H A / Module.finrank ℂ H‖}
      ⊆ {U | ε ^ 2 * d ≤ diagonalSpread b A U} := by
    rintro U ⟨ρ, h1, h2⟩
    have h := sq_equilibrium_sub_le (randomHamiltonian b e U) (eigenbasis b U) he
      (randomHamiltonian_apply_eigenbasis b e U) ρ A
      (LinearMap.trace ℂ H A / Module.finrank ℂ H)
    rw [le_div_iff₀ (effectiveDim_pos _ _)] at h
    exact (mul_le_mul (pow_le_pow_left₀ hε.le h2 2) h1 hd.le (sq_nonneg _)).trans h
  have hnonneg : 0 ≤ᵐ[μ] diagonalSpread b A :=
    .of_forall fun U => sum_nonneg fun n _ => sq_nonneg _
  have h := mul_meas_ge_le_integral_of_nonneg hnonneg
    (hμ.integrable (continuous_diagonalSpread b A)) (ε ^ 2 * d)
  have hpos : 0 < ε ^ 2 * d := by positivity
  rw [le_div_iff₀' hpos]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hpos.le).trans
    (h.trans (integral_sum_sq_diagonal_element_sub_le b hμ A))

/-- **Thermalization of a system with random eigenvectors.** For energies without degeneracy and
nondegenerate gaps the expectation value of `A` in any state fluctuates in time about `Tr (ω A)`
with a mean square of at most `‖A‖²/d_eff`, and `Tr (ω A)` differs from the microcanonical value
`tr A/N` by at most the square root of `diagonalSpread/d_eff`, whose average is at most
`‖A‖²/d_eff` (`integral_sum_sq_diagonal_element_sub_le`). -/
theorem thermalization (ħ : ℝ) (hħ : ħ ≠ 0) {e : ι → ℝ} (he : Function.Injective e)
    (U : unitaryGroup ι ℂ) (hgap : HasNondegenerateGaps (randomHamiltonian b e U))
    (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    (∃ L ≤ ‖A‖ ^ 2 / effectiveDim (randomHamiltonian b e U) ρ,
      Tendsto (timeAverage fun t =>
        ‖tr (evolve ħ (fun _ => randomHamiltonian b e U) ρ.op t * A)
          - tr ((equilibriumState (randomHamiltonian b e U) ρ).op * A)‖ ^ 2) atTop (𝓝 L))
    ∧ ‖tr ((equilibriumState (randomHamiltonian b e U) ρ).op * A)
          - LinearMap.trace ℂ H A / Module.finrank ℂ H‖ ^ 2
        ≤ diagonalSpread b A U / effectiveDim (randomHamiltonian b e U) ρ :=
  ⟨reimann ħ _ hħ hgap ρ A, sq_equilibrium_sub_le _ (eigenbasis b U) he
    (randomHamiltonian_apply_eigenbasis b e U) ρ A _⟩

end PhysicsMath.QuantumMechanics.QuantumChaos

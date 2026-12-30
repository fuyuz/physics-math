module

public import PhysicsMath.Mathematics.BinaryEntropyCoins
public import PhysicsMath.QuantumMechanics.Entropy.Basic
public import PhysicsMath.QuantumMechanics.Entropy.GibbsMatrix
public import PhysicsMath.StatisticalMechanics.QuantumTransport.FreeFermions

/-!
# The number of fermions is a sum of independent coin tosses

The modes `U e_i`, `i ∈ M`, span the range of the projection `q = modeProjection U M`. For
independent fermions with the occupation matrix `C`, the number of fermions found in these modes
has the distribution of the number of heads of independent coins, whose probabilities are the
eigenvalues of `q C q`. So the number fluctuates less than the number of independent classical
particles, for which the variance equals the mean.

For a Slater determinant (`C² = C`) the entanglement entropy of these modes with the others is the
entropy of the state with the occupation matrix `q C q`, and the variance of the number bounds it
from below.

## Physical assumptions
Those of `FreeFermions`. A measurement of the number of fermions in the modes gives the outcomes
with the probabilities of the Born rule in the occupation basis of the modes `U e_i`
(`numberProbability`).

Not covered: that the reduced state of the modes is the state with the occupation matrix `q C q`.
For a Slater determinant the entropy below is the entanglement entropy because of this fact, which
is not proved here.

## Main definitions
- `modeProjection U M`: the projection on the span of the modes `U e_i`, `i ∈ M`
- `numberProbability ρ U M n`: the probability of finding `n` fermions in these modes
- `fermionDensityOperator`: `fermionState C` as a density operator

## Main results
- `exists_eq_modeProjection`: every projection is of this form
- `numberProbability_eq_coinDistribution`
- `sum_numberProbability_mul_natCast`, `sum_numberProbability_mul_sub_sq`: the mean `Tr (C q)`
  and the variance `Tr (C q (1 - C) q)`
- `numberVariance_le_mean`: the variance is at most the mean
- `vonNeumannEntropy_fermionDensityOperator`: `S = ∑ η (λ_i)`, with `λ_i` the eigenvalues of `C`
- `four_mul_log_two_mul_variance_le_entropy`: `S ≥ 4 log 2 · Var N`

## References
- I. Klich, L. Levitov, *Quantum noise as an entanglement meter*, Phys. Rev. Lett. **102**,
  100502 (2009)
-/

@[expose] public section

open Matrix Finset Real PhysicsMath.Mathematics
open scoped ComplexOrder InnerProductSpace

namespace PhysicsMath.StatisticalMechanics.QuantumTransport

open QuantumMechanics.MixedStates QuantumMechanics.Entropy

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {C U q : Matrix ι ι ℂ} {M : Finset ι}

/-- The projection on the span of the modes `U e_i`, `i ∈ M`. -/
def modeProjection (U : Matrix ι ι ℂ) (M : Finset ι) : Matrix ι ι ℂ :=
  U * diagonal (fun i => if i ∈ M then 1 else 0) * Uᴴ

theorem isHermitian_modeProjection (U : Matrix ι ι ℂ) (M : Finset ι) :
    (modeProjection U M).IsHermitian := by
  refine isHermitian_mul_mul_conjTranspose U
    (isHermitian_diagonal_of_self_adjoint _ (funext fun i => ?_))
  change star (if i ∈ M then (1 : ℂ) else 0) = _
  split_ifs <;> simp

theorem modeProjection_mul_self (hU : Uᴴ * U = 1) (M : Finset ι) :
    modeProjection U M * modeProjection U M = modeProjection U M := by
  simp only [modeProjection, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _) (diagonal _),
    diagonal_mul_diagonal]
  congr 3
  funext i
  split_ifs <;> simp

/-- Every orthogonal projection projects on the span of some of the modes of a unitary `U`. -/
theorem exists_eq_modeProjection (hq : q.IsHermitian) (hq2 : q * q = q) :
    ∃ (U : Matrix ι ι ℂ) (M : Finset ι), U * Uᴴ = 1 ∧ q = modeProjection U M := by
  obtain ⟨U, hU, hU', h⟩ := exists_eq_mul_diagonal_mul hq
  set d : ι → ℂ := fun i => (hq.eigenvalues i : ℂ) with hd
  have hD : diagonal d = Uᴴ * q * U := by
    conv_rhs => rw [h]
    simp only [Matrix.mul_assoc]
    rw [hU', Matrix.mul_one, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  have hsq : diagonal (fun i => d i * d i) = diagonal d := by
    rw [← diagonal_mul_diagonal, hD]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU, Matrix.one_mul, ← Matrix.mul_assoc q q, hq2]
  refine ⟨U, univ.filter fun i => d i = 1, hU, ?_⟩
  rw [modeProjection]
  conv_lhs => rw [h]
  congr 3
  funext i
  have hi : d i * d i = d i := by
    have := congrFun (congrFun hsq i) i
    rwa [diagonal_apply_eq, diagonal_apply_eq] at this
  simp only [mem_filter, mem_univ, true_and]
  split_ifs with h1
  · exact h1
  · exact (mul_left_eq_self₀.1 hi).resolve_left h1

/-- The **Born rule** for the number of fermions: the probability, in the state `ρ`, of finding
`n` fermions in the modes `U e_i`, `i ∈ M`. -/
noncomputable def numberProbability (ρ : Matrix (Finset ι) (Finset ι) ℂ) (U : Matrix ι ι ℂ)
    (M : Finset ι) (n : ℕ) : ℂ :=
  ∑ S with (S ∩ M).card = n, ((exteriorMatrix U)ᴴ * ρ * exteriorMatrix U) S S

theorem isHermitian_mul_mul_modeProjection (hC : C.IsHermitian) (U : Matrix ι ι ℂ)
    (M : Finset ι) : (modeProjection U M * C * modeProjection U M).IsHermitian := by
  have h := isHermitian_mul_mul_conjTranspose (modeProjection U M) hC
  rwa [(isHermitian_modeProjection U M).eq] at h

/-- The one-particle matrix `Z`: multiplication by `z` on the modes `M` of the lead. -/
def countingMatrix (M : Finset ι) (z : ℂ) : Matrix ι ι ℂ :=
  diagonal fun i => if i ∈ M then z else 1

omit [Fintype ι] in
theorem exteriorMatrix_countingMatrix (M : Finset ι) (z : ℂ) :
    exteriorMatrix (countingMatrix M z) = diagonal fun S : Finset ι => z ^ (S ∩ M).card := by
  rw [countingMatrix, exteriorMatrix_diagonal]
  congr 1
  funext S
  rw [prod_ite_mem, prod_const]

omit [Fintype ι] in
theorem countingMatrix_eq_one_add (M : Finset ι) (z : ℂ) :
    countingMatrix M z = 1 + (z - 1) • diagonal fun i => if i ∈ M then 1 else 0 := by
  rw [countingMatrix, ← diagonal_one, ← diagonal_smul, diagonal_add]
  congr 1
  funext i
  rw [Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The generating function of the number of fermions in the modes. -/
theorem sum_numberProbability_mul_pow (hC : C.IsHermitian) (hU : U * Uᴴ = 1) (M : Finset ι)
    (z : ℂ) :
    ∑ n ∈ range (Fintype.card ι + 1), numberProbability (fermionState C) U M n * z ^ n
      = (1 + (z - 1) • (modeProjection U M * C * modeProjection U M)).det := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  set q := modeProjection U M with hq
  set W : Matrix ι ι ℂ := countingMatrix M z with hW
  have h1 : ∑ n ∈ range (Fintype.card ι + 1), numberProbability (fermionState C) U M n * z ^ n
      = ((exteriorMatrix U)ᴴ * fermionState C * exteriorMatrix U * exteriorMatrix W).trace := by
    simp only [numberProbability, sum_mul]
    rw [hW, exteriorMatrix_countingMatrix, Matrix.trace]
    simp only [diag_apply, mul_diagonal]
    rw [← sum_fiberwise_of_maps_to (g := fun S => (S ∩ M).card)
      (t := range (Fintype.card ι + 1)) (fun S _ => mem_range.2
        (Nat.lt_succ_of_le (S ∩ M).card_le_univ))]
    refine sum_congr rfl fun n _ => sum_congr rfl fun S hS => ?_
    rw [(mem_filter.1 hS).2]
  have h2 : U * W * Uᴴ - 1 = (z - 1) • q := by
    rw [hW, countingMatrix_eq_one_add, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hU,
      add_sub_cancel_left,
      Matrix.mul_smul, Matrix.smul_mul, hq, modeProjection]
  have h3 : ((exteriorMatrix U)ᴴ * fermionState C * exteriorMatrix U * exteriorMatrix W).trace
      = (fermionState C * exteriorMatrix (U * W * Uᴴ)).trace := by
    rw [exteriorMatrix_mul, exteriorMatrix_mul, exteriorMatrix_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1, h3, trace_fermionState_mul_exteriorMatrix hC, h2, Matrix.mul_smul]
  have h4 : C * q = C * q * q := by
    rw [Matrix.mul_assoc, hq, modeProjection_mul_self hU']
  have h5 := det_one_add_mul_comm ((z - 1) • (C * q)) q
  rw [Matrix.smul_mul, ← h4, Matrix.mul_smul, ← Matrix.mul_assoc] at h5
  exact h5

/-- The determinant `det (1 + (z - 1) A)` factorizes over the eigenvalues of `A`. -/
theorem det_one_add_smul_eq_prod {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (z : ℂ) :
    (1 + (z - 1) • A).det
      = ∏ i, (1 - (hA.eigenvalues i : ℂ) + (hA.eigenvalues i : ℂ) * z) := by
  obtain ⟨V, hV, -, h⟩ := exists_eq_mul_diagonal_mul hA
  set d : ι → ℂ := fun i => (hA.eigenvalues i : ℂ)
  have h' : 1 + (z - 1) • A = V * diagonal (fun i => 1 - d i + d i * z) * Vᴴ := by
    have hd : diagonal (fun i => 1 - d i + d i * z) = 1 + (z - 1) • diagonal d := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_add]
      congr 1
      funext i
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hd, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hV, Matrix.mul_smul,
      Matrix.smul_mul, ← h]
  rw [h', det_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.1 hV, Matrix.one_mul, det_diagonal]

/-- **The number of fermions in a set of modes is a sum of independent coin tosses**, whose
probabilities are the eigenvalues of `q C q`. -/
theorem numberProbability_eq_coinDistribution (hC : C.IsHermitian) (hU : U * Uᴴ = 1)
    (M : Finset ι) :
    numberProbability (fermionState C) U M
      = coinDistribution fun i =>
          ((isHermitian_mul_mul_modeProjection hC U M).eigenvalues i : ℂ) := by
  refine eq_coinDistribution_of_forall_sum_mul_pow _ _ (Fintype.card ι + 1)
    (fun n hn => ?_) fun z _ => ?_
  · refine sum_eq_zero fun S hS => absurd (S ∩ M).card_le_univ ?_
    rw [(mem_filter.1 hS).2]
    exact (Nat.lt_of_succ_le hn).not_ge
  · rw [sum_numberProbability_mul_pow hC hU,
      det_one_add_smul_eq_prod (isHermitian_mul_mul_modeProjection hC U M)]

/-- The eigenvalues of `q C q` are probabilities. -/
theorem isOccupationMatrix_mul_mul_modeProjection (hC : IsOccupationMatrix C) (hU : Uᴴ * U = 1)
    (M : Finset ι) : IsOccupationMatrix (modeProjection U M * C * modeProjection U M) := by
  set q := modeProjection U M with hq
  have hqh : qᴴ = q := (isHermitian_modeProjection U M).eq
  have hq2 : q * q = q := modeProjection_mul_self hU M
  constructor
  · have h := hC.nonneg.mul_mul_conjTranspose_same q
    rwa [hqh] at h
  · have h1 := hC.le_one.mul_mul_conjTranspose_same q
    have h2 := posSemidef_conjTranspose_mul_self (1 - q)
    rw [hqh] at h1
    rw [conjTranspose_sub, conjTranspose_one, hqh] at h2
    have h : 1 - q * C * q = q * (1 - C) * q + (1 - q) * (1 - q) := by
      have h3 : (1 - q) * (1 - q) = 1 - q := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
          Matrix.mul_one, hq2, sub_self, sub_zero]
      rw [h3, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hq2]
      abel
    rw [h]
    exact h1.add h2

private theorem sum_eigenvalues_eq_trace {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∑ i, (hA.eigenvalues i : ℂ) = A.trace :=
  hA.trace_eq_sum_eigenvalues.symm

private theorem sum_eigenvalues_sq_eq_trace {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∑ i, (hA.eigenvalues i : ℂ) * (hA.eigenvalues i : ℂ) = (A * A).trace := by
  obtain ⟨V, -, hV, h⟩ := exists_eq_mul_diagonal_mul hA
  set d : ι → ℂ := fun i => (hA.eigenvalues i : ℂ)
  have h' : A * A = V * diagonal (fun i => d i * d i) * Vᴴ := by
    conv_lhs => rw [h]
    rw [← diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
  rw [h', trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, trace_diagonal]

private theorem trace_mul_mul_modeProjection (hU : Uᴴ * U = 1) (M : Finset ι) :
    (modeProjection U M * C * modeProjection U M).trace = (C * modeProjection U M).trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, modeProjection_mul_self hU, trace_mul_comm]

/-- **The mean number of fermions** in the modes is `Tr (C q)`. -/
theorem sum_numberProbability_mul_natCast (hC : C.IsHermitian) (hU : U * Uᴴ = 1)
    (M : Finset ι) :
    ∑ n ∈ range (Fintype.card ι + 1), numberProbability (fermionState C) U M n * n
      = (C * modeProjection U M).trace := by
  rw [numberProbability_eq_coinDistribution hC hU, sum_coinDistribution_mul_natCast,
    sum_eigenvalues_eq_trace, trace_mul_mul_modeProjection (mul_eq_one_comm.1 hU)]

/-- **The variance of the number of fermions** in the modes is `Tr (C q (1 - C) q)`. -/
theorem sum_numberProbability_mul_sub_sq (hC : C.IsHermitian) (hU : U * Uᴴ = 1)
    (M : Finset ι) :
    ∑ n ∈ range (Fintype.card ι + 1), numberProbability (fermionState C) U M n
        * ((n : ℂ) - (C * modeProjection U M).trace) ^ 2
      = (C * modeProjection U M * (1 - C) * modeProjection U M).trace := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  have hA := isHermitian_mul_mul_modeProjection hC U M
  set q := modeProjection U M with hq
  have hmean : (C * q).trace = ∑ i, (hA.eigenvalues i : ℂ) := by
    rw [sum_eigenvalues_eq_trace, hq, trace_mul_mul_modeProjection hU']
  rw [numberProbability_eq_coinDistribution hC hU, hmean, sum_coinDistribution_mul_sub_sq]
  simp only [mul_sub, mul_one, sum_sub_distrib]
  rw [sum_eigenvalues_sq_eq_trace, ← hmean, ← hq, Matrix.sub_mul,
    trace_sub, Matrix.mul_assoc C q q, hq, modeProjection_mul_self hU', ← hq]
  congr 1
  have h : q * C * q * (q * C * q) = q * (C * q * C * q) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc q q, modeProjection_mul_self hU']
  rw [h, trace_mul_comm, Matrix.mul_assoc (C * q * C), modeProjection_mul_self hU']

/-- **Fluctuations below those of classical particles**: the variance of the number is at most its
mean, `∑ λ_i (1 - λ_i) ≤ ∑ λ_i`. -/
theorem numberVariance_le_mean (hC : C.IsHermitian) (U : Matrix ι ι ℂ) (M : Finset ι) :
    ∑ i, (isHermitian_mul_mul_modeProjection hC U M).eigenvalues i
        * (1 - (isHermitian_mul_mul_modeProjection hC U M).eigenvalues i)
      ≤ ∑ i, (isHermitian_mul_mul_modeProjection hC U M).eigenvalues i := by
  refine sum_le_sum fun i _ => ?_
  rw [mul_sub, mul_one]
  exact sub_le_self _ (mul_self_nonneg _)

/-! ### Entropy -/

/-- The state of independent fermions as a density operator. -/
noncomputable def fermionDensityOperator (hC : IsOccupationMatrix C) :
    DensityOperator (EuclideanSpace ℂ (Finset ι)) where
  op := toEuclideanCLM (𝕜 := ℂ) (fermionState C)
  isPositive := by
    rw [← ContinuousLinearMap.isPositive_toLinearMap_iff,
      coe_toEuclideanCLM_eq_toEuclideanLin, isPositive_toEuclideanLin_iff]
    exact posSemidef_fermionState hC
  tr_op := by rw [tr_toEuclideanCLM, trace_fermionState hC.isHermitian]

/-- **The entropy of independent fermions** is the sum of the binary entropies of the eigenvalues
of the occupation matrix. -/
theorem vonNeumannEntropy_fermionDensityOperator (hC : IsOccupationMatrix C) :
    vonNeumannEntropy (fermionDensityOperator hC)
      = ∑ i, binEntropy (hC.isHermitian.eigenvalues i) := by
  obtain ⟨U, hU, hU', h⟩ := exists_eq_mul_diagonal_mul hC.isHermitian
  set p := hC.isHermitian.eigenvalues
  set G := exteriorMatrix U with hG
  have hG' : Gᴴ * G = 1 := by
    rw [hG, ← exteriorMatrix_conjTranspose, ← exteriorMatrix_mul, hU', exteriorMatrix_one]
  set v : Finset ι → EuclideanSpace ℂ (Finset ι) := fun S =>
    toEuclideanCLM (𝕜 := ℂ) G (EuclideanSpace.single S 1) with hv
  have hon : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro S T
    have h1 : toEuclideanCLM (𝕜 := ℂ) Gᴴ * toEuclideanCLM (𝕜 := ℂ) G = 1 := by
      rw [← map_mul, hG', map_one]
    rw [hv]
    simp only
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, star_eq_conjTranspose, ← mul_apply_eq_comp, h1, one_apply_eq_self,
      EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul]
  set b : OrthonormalBasis (Finset ι) ℂ (EuclideanSpace ℂ (Finset ι)) :=
    OrthonormalBasis.mk hon (hon.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp)).ge
  have hb : ∀ S, b S = v S := fun S => congrFun (OrthonormalBasis.coe_mk hon _) S
  have heig : ∀ S, (fermionDensityOperator hC).op (b S) = ((coinWeight p S : ℝ) : ℂ) • b S := by
    intro S
    have hw : (coinWeight fun i => (p i : ℂ)) S = ((coinWeight p S : ℝ) : ℂ) :=
      (map_coinWeight Complex.ofRealHom p S).symm
    have h2 : fermionState C * G = G * diagonal (coinWeight fun i => (p i : ℂ)) := by
      rw [fermionState_eq_of_diagonal hU p h, Matrix.mul_assoc, ← hG, hG', Matrix.mul_one]
    have h3 : toEuclideanCLM (𝕜 := ℂ) (diagonal (coinWeight fun i => (p i : ℂ)))
        (EuclideanSpace.single S 1) = ((coinWeight p S : ℝ) : ℂ) • EuclideanSpace.single S 1 := by
      ext T
      rw [ofLp_toEuclideanCLM, mulVec_diagonal, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      split_ifs with hTS
      · rw [hTS, hw]
      · rw [mul_zero, mul_zero]
    rw [hb, hv]
    change (toEuclideanCLM (𝕜 := ℂ) (fermionState C) * toEuclideanCLM (𝕜 := ℂ) G)
      (EuclideanSpace.single S 1) = _
    rw [← map_mul, h2, map_mul, mul_apply_eq_comp, h3, map_smul]
  rw [vonNeumannEntropy_of_apply _ b _ heig]
  exact sum_negMulLog_coinWeight p

/-- **Noise bounds entanglement from below**: the entropy of the state with the occupation matrix
`q C q` is at least `4 log 2` times the variance `∑ λ_i (1 - λ_i)` of the number of fermions. -/
theorem four_mul_log_two_mul_variance_le_entropy (hC : IsOccupationMatrix C) (hU : Uᴴ * U = 1)
    (M : Finset ι) :
    4 * log 2 * ∑ i, (isHermitian_mul_mul_modeProjection hC.isHermitian U M).eigenvalues i
        * (1 - (isHermitian_mul_mul_modeProjection hC.isHermitian U M).eigenvalues i)
      ≤ vonNeumannEntropy (fermionDensityOperator
          (isOccupationMatrix_mul_mul_modeProjection hC hU M)) := by
  rw [vonNeumannEntropy_fermionDensityOperator, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := (isOccupationMatrix_mul_mul_modeProjection hC hU M).eigenvalues_mem_Icc i
  exact four_mul_log_two_mul_le_binEntropy h.1 h.2

end PhysicsMath.StatisticalMechanics.QuantumTransport

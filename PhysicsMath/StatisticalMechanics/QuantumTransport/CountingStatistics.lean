module

public import PhysicsMath.StatisticalMechanics.QuantumTransport.NumberStatistics

/-!
# Counting the transferred charge

The number of fermions in the modes `M` of one lead is measured, the fermions evolve with the
one-particle unitary `u`, and the number is measured again. The two outcomes `m`, `m'` are
distributed according to the Born rule for two successive projective measurements. **Klich's
trace formula** turns the characteristic function of `m' - m` into a determinant of the size of
the one-particle space:
`∑ P(m, m') z^{m' - m} = det (1 + n (Z⁻¹ u† Z u - 1))`,
where `n = diag (p i)` are the initial occupations and `Z = z` on the modes of the lead and `1`
elsewhere. For `z = exp (i λ)` this is Levitov and Lesovik's
`det (1 + n (e^{-iλq} u† e^{iλq} u - 1))`.

## Physical assumptions
Those of `FreeFermions`; the initial occupation matrix is diagonal in the basis of the modes, so it
commutes with the projection on the modes of the lead. The evolution of many fermions is `Γ(u)`
(they do not interact), and the measurements are ideal projective measurements.

Not covered: measurements of the current at intermediate times; detectors that are not projective;
several leads counted at once.

## Main definitions
- `countProjector M m`: the projection on the configurations with `m` fermions in `M`
- `jointProbability p u M m m'`: the Born probability of the outcomes `m` and `m'`
- `fillingMatrix p`, `countingMatrix M z`

## Main results
- `jointProbability_eq_sum`, `jointProbability_nonneg`, `sum_jointProbability`
- `sum_jointProbability_mul_zpow`: Klich's trace formula
- `jointProbability_eq_zero_of_empty_lead`, `jointProbability_eq_coinDistribution`: if the lead
  is empty at the start, the number of fermions that arrive is a sum of independent coin tosses,
  with the eigenvalues of `q (u n u†) q` as probabilities

## References
- L. S. Levitov, H. Lee, G. B. Lesovik, *Electron counting statistics and coherent states of
  electric current*, J. Math. Phys. **37**, 4845 (1996)
- I. Klich, *An elementary derivation of Levitov's formula*, in *Quantum Noise in Mesoscopic
  Physics* (2003), p. 397
-/

@[expose] public section

open Matrix Finset PhysicsMath.Mathematics
open scoped ComplexOrder

namespace PhysicsMath.StatisticalMechanics.QuantumTransport

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {u : Matrix ι ι ℂ} {M : Finset ι} {p : ι → ℝ}

/-- The initial occupation matrix `n = diag (p i)`. -/
def fillingMatrix (p : ι → ℝ) : Matrix ι ι ℂ := diagonal fun i => (p i : ℂ)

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

/-- The projection on the configurations with `m` fermions in the modes `M`. -/
def countProjector (M : Finset ι) (m : ℕ) : Matrix (Finset ι) (Finset ι) ℂ :=
  diagonal fun S => if (S ∩ M).card = m then 1 else 0

/-- The **Born rule for two successive measurements** of the number of fermions in `M`: first the
outcome `m` in the state `ρ_n`, then, after the evolution `Γ(u)`, the outcome `m'`. -/
noncomputable def jointProbability (p : ι → ℝ) (u : Matrix ι ι ℂ) (M : Finset ι) (m m' : ℕ) : ℂ :=
  (countProjector M m' * exteriorMatrix u * countProjector M m * fermionState (fillingMatrix p)
    * countProjector M m * (exteriorMatrix u)ᴴ * countProjector M m').trace

/-- The probability of the initial configuration `x.1` and the final configuration `x.2`. -/
noncomputable def pathWeight (p : ι → ℝ) (u : Matrix ι ι ℂ) (x : Finset ι × Finset ι) : ℝ :=
  coinWeight p x.1 * Complex.normSq (exteriorMatrix u x.2 x.1)

private theorem coinWeight_ofReal (p : ι → ℝ) (S : Finset ι) :
    coinWeight (fun i => (p i : ℂ)) S = ((coinWeight p S : ℝ) : ℂ) := by
  simp only [coinWeight, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_sub,
    Complex.ofReal_one]

theorem fermionState_fillingMatrix (p : ι → ℝ) :
    fermionState (fillingMatrix p) = diagonal fun S => ((coinWeight p S : ℝ) : ℂ) := by
  rw [fillingMatrix, fermionState_diagonal]
  congr 1
  funext S
  exact coinWeight_ofReal p S

/-- The joint probability is the sum of the weights of the pairs of configurations with these
numbers of fermions in `M`. -/
theorem jointProbability_eq_sum (p : ι → ℝ) (u : Matrix ι ι ℂ) (M : Finset ι) (m m' : ℕ) :
    jointProbability p u M m m'
      = ((∑ x with (x.1 ∩ M).card = m ∧ (x.2 ∩ M).card = m', pathWeight p u x : ℝ) : ℂ) := by
  set P := countProjector M m with hP
  set P' := countProjector M m' with hP'
  set D : Matrix (Finset ι) (Finset ι) ℂ := diagonal fun S =>
    if (S ∩ M).card = m then ((coinWeight p S : ℝ) : ℂ) else 0 with hD
  have hPρP : P * fermionState (fillingMatrix p) * P = D := by
    rw [hP, fermionState_fillingMatrix, countProjector, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    congr 1
    funext S
    split_ifs <;> simp
  have h : jointProbability p u M m m'
      = (P' * exteriorMatrix u * D * (exteriorMatrix u)ᴴ * P').trace := by
    rw [jointProbability, ← hPρP, ← hP, ← hP']
    simp only [Matrix.mul_assoc]
  rw [h, sum_filter, Fintype.sum_prod_type_right, Complex.ofReal_sum, Matrix.trace]
  refine sum_congr rfl fun T _ => ?_
  rw [diag_apply, hP', countProjector, mul_diagonal, Matrix.mul_assoc (diagonal _ * _),
    Matrix.mul_assoc (diagonal _), diagonal_mul]
  by_cases hT : (T ∩ M).card = m'
  swap
  · simp [hT]
  rw [ite_eq_left hT, one_mul, mul_one, Matrix.mul_apply, Complex.ofReal_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [hD, diagonal_mul, conjTranspose_apply]
  simp only [hT, and_true]
  split_ifs
  · rw [pathWeight, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
    ring
  · simp

theorem pathWeight_nonneg (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (u : Matrix ι ι ℂ)
    (x : Finset ι × Finset ι) : 0 ≤ pathWeight p u x :=
  mul_nonneg (mul_nonneg (prod_nonneg fun i _ => h0 i)
    (prod_nonneg fun i _ => sub_nonneg.2 (h1 i))) (Complex.normSq_nonneg _)

theorem jointProbability_nonneg (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (u : Matrix ι ι ℂ)
    (M : Finset ι) (m m' : ℕ) : 0 ≤ jointProbability p u M m m' := by
  rw [jointProbability_eq_sum, Complex.zero_le_real]
  exact sum_nonneg fun x _ => pathWeight_nonneg h0 h1 u x

/-- A sum over the outcomes is a sum over the pairs of configurations. -/
theorem sum_jointProbability_mul (p : ι → ℝ) (u : Matrix ι ι ℂ) (M : Finset ι)
    (f : ℕ → ℕ → ℂ) :
    ∑ m ∈ range (Fintype.card ι + 1), ∑ m' ∈ range (Fintype.card ι + 1),
        jointProbability p u M m m' * f m m'
      = ∑ x, (pathWeight p u x : ℂ) * f (x.1 ∩ M).card (x.2 ∩ M).card := by
  have hmem : ∀ S : Finset ι, (S ∩ M).card ∈ range (Fintype.card ι + 1) := fun S =>
    mem_range.2 (Nat.lt_succ_of_le (S ∩ M).card_le_univ)
  rw [← sum_product', ← sum_fiberwise_of_maps_to
    (g := fun x : Finset ι × Finset ι => ((x.1 ∩ M).card, (x.2 ∩ M).card))
    (t := range (Fintype.card ι + 1) ×ˢ range (Fintype.card ι + 1))
    fun x _ => mem_product.2 ⟨hmem x.1, hmem x.2⟩]
  refine sum_congr rfl fun y _ => ?_
  rw [jointProbability_eq_sum, Complex.ofReal_sum, sum_mul]
  refine sum_congr (by simp only [Prod.ext_iff]) fun x hx => ?_
  have h := (mem_filter.1 hx).2
  rw [← h]

private theorem sum_pathWeight_mul_zpow (p : ι → ℝ) (u : Matrix ι ι ℂ) (M : Finset ι) {z : ℂ}
    (hz : z ≠ 0) :
    ∑ x, (pathWeight p u x : ℂ)
        * z ^ (((x.2 ∩ M).card : ℤ) - (x.1 ∩ M).card)
      = (1 + fillingMatrix p
          * (countingMatrix M z⁻¹ * uᴴ * countingMatrix M z * u - 1)).det := by
  have hh : (fillingMatrix p).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun i => Complex.conj_ofReal (p i))
  rw [← trace_fermionState_mul_exteriorMatrix hh, exteriorMatrix_mul, exteriorMatrix_mul,
    exteriorMatrix_mul, fermionState_fillingMatrix, exteriorMatrix_countingMatrix,
    exteriorMatrix_countingMatrix, exteriorMatrix_conjTranspose, Fintype.sum_prod_type,
    Matrix.trace]
  refine sum_congr rfl fun S _ => ?_
  rw [diag_apply, diagonal_mul, Matrix.mul_assoc (diagonal _ * _), Matrix.mul_assoc (diagonal _),
    diagonal_mul, Matrix.mul_apply, mul_sum, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [diagonal_mul, conjTranspose_apply, pathWeight, Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self, starRingEnd_apply, zpow_sub₀ hz, zpow_natCast, zpow_natCast,
    inv_pow, div_eq_mul_inv]
  ring

/-- **Klich's trace formula**: the characteristic function of the number of fermions transferred
into the lead is a determinant in the one-particle space. -/
theorem sum_jointProbability_mul_zpow (p : ι → ℝ) (u : Matrix ι ι ℂ) (M : Finset ι) {z : ℂ}
    (hz : z ≠ 0) :
    ∑ m ∈ range (Fintype.card ι + 1), ∑ m' ∈ range (Fintype.card ι + 1),
        jointProbability p u M m m' * z ^ ((m' : ℤ) - m)
      = (1 + fillingMatrix p
          * (countingMatrix M z⁻¹ * uᴴ * countingMatrix M z * u - 1)).det := by
  rw [sum_jointProbability_mul, sum_pathWeight_mul_zpow p u M hz]

/-- The probabilities of all pairs of outcomes add up to one. -/
theorem sum_jointProbability (hu : uᴴ * u = 1) (p : ι → ℝ) (M : Finset ι) :
    ∑ m ∈ range (Fintype.card ι + 1), ∑ m' ∈ range (Fintype.card ι + 1),
      jointProbability p u M m m' = 1 := by
  have h := sum_jointProbability_mul_zpow p u M (one_ne_zero (α := ℂ))
  have h1 : countingMatrix M (1 : ℂ) = 1 := by simp [countingMatrix]
  simpa [h1, hu] using h

/-! ### An empty lead -/

/-- If the lead is empty at the start, the first measurement finds no fermion. -/
theorem jointProbability_eq_zero_of_empty_lead (hp : ∀ i ∈ M, p i = 0) (u : Matrix ι ι ℂ)
    {m : ℕ} (hm : m ≠ 0) (m' : ℕ) : jointProbability p u M m m' = 0 := by
  rw [jointProbability_eq_sum, Complex.ofReal_eq_zero]
  refine sum_eq_zero fun x hx => ?_
  obtain ⟨i, hi⟩ : (x.1 ∩ M).Nonempty := card_ne_zero.1 ((mem_filter.1 hx).2.1 ▸ hm)
  rw [mem_inter] at hi
  rw [pathWeight, coinWeight, prod_eq_zero hi.1 (hp i hi.2), zero_mul, zero_mul]

theorem isHermitian_mul_fillingMatrix_mul (u : Matrix ι ι ℂ) (p : ι → ℝ) :
    (u * fillingMatrix p * uᴴ).IsHermitian :=
  isHermitian_mul_mul_conjTranspose u
    (isHermitian_diagonal_of_self_adjoint _ (funext fun i => Complex.conj_ofReal (p i)))

/-- **If all fermions start outside the lead**, the number that is found in the lead afterwards is
a sum of independent coin tosses, whose probabilities are the eigenvalues of `q (u n u†) q`. -/
theorem jointProbability_eq_coinDistribution (hu : uᴴ * u = 1) (hp : ∀ i ∈ M, p i = 0) :
    jointProbability p u M 0 = coinDistribution fun i =>
      ((isHermitian_mul_mul_modeProjection (isHermitian_mul_fillingMatrix_mul u p) 1
        M).eigenvalues i : ℂ) := by
  set C := u * fillingMatrix p * uᴴ with hC
  have hCh : C.IsHermitian := isHermitian_mul_fillingMatrix_mul u p
  set q : Matrix ι ι ℂ := modeProjection 1 M with hq
  refine eq_coinDistribution_of_forall_sum_mul_pow _ _ (Fintype.card ι + 1)
    (fun n hn => ?_) fun z hz => ?_
  · rw [jointProbability_eq_sum, Complex.ofReal_eq_zero]
    refine sum_eq_zero fun x hx => absurd (x.2 ∩ M).card_le_univ ?_
    rw [(mem_filter.1 hx).2.2]
    exact (Nat.lt_of_succ_le hn).not_ge
  have h := sum_jointProbability_mul_zpow p u M hz
  rw [sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _)) fun m _ hm => sum_eq_zero fun m' _ =>
    by rw [jointProbability_eq_zero_of_empty_lead hp u hm, zero_mul]] at h
  simp only [Nat.cast_zero, sub_zero, zpow_natCast] at h
  rw [h, ← det_one_add_smul_eq_prod (isHermitian_mul_mul_modeProjection hCh 1 M)]
  have hn : fillingMatrix p * countingMatrix M z⁻¹ = fillingMatrix p := by
    rw [fillingMatrix, countingMatrix, diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs with hi
    · rw [hp i hi, Complex.ofReal_zero, zero_mul]
    · rw [mul_one]
  have hZ : countingMatrix M z = 1 + (z - 1) • q := by
    rw [hq, modeProjection, conjTranspose_one, Matrix.mul_one, Matrix.one_mul, countingMatrix,
      ← diagonal_one, ← diagonal_smul, diagonal_add]
    congr 1
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have h1 : fillingMatrix p * (countingMatrix M z⁻¹ * uᴴ * countingMatrix M z * u - 1)
      = fillingMatrix p * uᴴ * ((z - 1) • q * u) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc (countingMatrix M z⁻¹ * uᴴ),
      Matrix.mul_assoc (countingMatrix M z⁻¹), ← Matrix.mul_assoc (fillingMatrix p), hn, hZ,
      Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, hu, Matrix.mul_add, Matrix.mul_one,
      add_sub_cancel_left, Matrix.mul_assoc]
  have hq2 : q * q = q := modeProjection_mul_self (by simp) M
  have h2 : (1 + fillingMatrix p * uᴴ * ((z - 1) • q * u)).det = (1 + (z - 1) • (q * C)).det := by
    rw [det_one_add_mul_comm, Matrix.smul_mul (z - 1) q u, Matrix.smul_mul, hC]
    simp only [Matrix.mul_assoc]
  have h3 : (1 + (z - 1) • (q * C)).det = (1 + (z - 1) • (q * C * q)).det := by
    have h4 := det_one_add_mul_comm q ((z - 1) • (q * C))
    rwa [Matrix.mul_smul, ← Matrix.mul_assoc, hq2, Matrix.smul_mul] at h4
  rw [h1, h2, h3]

end PhysicsMath.StatisticalMechanics.QuantumTransport

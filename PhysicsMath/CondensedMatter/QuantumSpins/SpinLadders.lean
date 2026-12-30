module

public import PhysicsMath.CondensedMatter.QuantumSpins.Heisenberg
public import PhysicsMath.Mathematics.PosSemidefMatrix

/-!
# Ladder operators of the total spin and the sectors of `S^z`

The raising and lowering operators of the spins of a set of sites change the total `S^z` by one.
On a state with a definite `S^z ≠ 0` the operator that moves it towards `S^z = 0` does not give
zero, so every energy of a rotation invariant Hamiltonian that occurs with a definite `S^z` also
occurs in the sector `S^z = 0`.

## Physical assumptions
None beyond the postulates of quantum mechanics.

## Main definitions
- `totalLower`, `totalRaise`
- `sectorSum σ`: `∑_x (s - S_x^z)` of the configuration `σ`

## Main results
- `totalSpinSq_eq_lower_mul_raise`, `totalRaise_mul_lower`
- `totalSpin_two_mulVec_apply`, `sectorSum_eq_of_commute`
- `exists_ladder_to_zero`

## References
- H. Tasaki, *Physics and Mathematics of Quantum Many-Body Systems* (2020), ch. 2
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.Mathematics

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n : ℕ}

/-! ### Raising and lowering -/

variable (n) in
/-- The lowering operator `∑_{x ∈ X} S_x^-` of the sites in `X`. -/
noncomputable def totalLower (X : Finset Λ) : SpinOp Λ n :=
  totalSpin n X 0 - Complex.I • totalSpin n X 1

variable (n) in
/-- The raising operator `∑_{x ∈ X} S_x^+` of the sites in `X`. -/
noncomputable def totalRaise (X : Finset Λ) : SpinOp Λ n :=
  totalSpin n X 0 + Complex.I • totalSpin n X 1

variable (n) in
/-- The square of the total spin in terms of the ladder operators: `S² = S^- S^+ + S_z² + S_z`. -/
theorem totalSpinSq_eq_lower_mul_raise (X : Finset Λ) :
    totalSpinSq n X = totalLower n X * totalRaise n X
      + totalSpin n X 2 * totalSpin n X 2 + totalSpin n X 2 := by
  have h := totalSpin_lie₀₁ n X
  have h' : totalLower n X * totalRaise n X = totalSpin n X 0 * totalSpin n X 0
      + totalSpin n X 1 * totalSpin n X 1 - totalSpin n X 2 := by
    have e : totalLower n X * totalRaise n X = totalSpin n X 0 * totalSpin n X 0
        + totalSpin n X 1 * totalSpin n X 1
        + Complex.I • (totalSpin n X 0 * totalSpin n X 1
          - totalSpin n X 1 * totalSpin n X 0) := by
      simp only [totalLower, totalRaise, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
      abel
    rw [e, h, smul_smul, Complex.I_mul_I, neg_one_smul, sub_eq_add_neg]
  rw [h', totalSpinSq, Fin.sum_univ_three]
  abel

variable (n) in
/-- `S^+ S^- = S² - S_z² + S_z`. -/
theorem totalRaise_mul_lower (X : Finset Λ) :
    totalRaise n X * totalLower n X = totalSpinSq n X
      - totalSpin n X 2 * totalSpin n X 2 + totalSpin n X 2 := by
  have h := totalSpin_lie₀₁ n X
  have e : totalRaise n X * totalLower n X = totalSpin n X 0 * totalSpin n X 0
      + totalSpin n X 1 * totalSpin n X 1
      - Complex.I • (totalSpin n X 0 * totalSpin n X 1
        - totalSpin n X 1 * totalSpin n X 0) := by
    simp only [totalLower, totalRaise, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_sub, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  rw [e, h, smul_smul, Complex.I_mul_I, neg_one_smul, totalSpinSq, Fin.sum_univ_three]
  abel

/-! ### Sectors of `S^z` -/

/-- The number of units by which the total `S^z` of a configuration lies below the maximum. -/
def sectorSum (σ : Config fun _ : Λ => Fin (n + 1)) : ℕ := ∑ x, (σ x : ℕ)

/-- A state with total spin zero is annihilated by all three components of the total spin. -/
theorem totalSpin_mulVec_of_singlet {v : Config (fun _ : Λ => Fin (n + 1)) → ℂ}
    (h : totalSpinSq n univ *ᵥ v = 0) (a : Fin 3) : totalSpin n univ a *ᵥ v = 0 := by
  have hsum : (∑ b, totalSpin n univ b * totalSpin n univ b) *ᵥ v = 0 := h
  have hpos : ∀ b ∈ univ, (totalSpin n univ b * totalSpin n univ b : SpinOp Λ n).PosSemidef := by
    intro b _
    have h := posSemidef_conjTranspose_mul_self (totalSpin n (univ : Finset Λ) b)
    rwa [(isHermitian_totalSpin n univ b).eq] at h
  have h1 := mulVec_eq_zero_of_sum_posSemidef hpos hsum (mem_univ a)
  have h2 := congrArg (star v ⬝ᵥ ·) h1
  rw [dotProduct_zero, ← mulVec_mulVec, dotProduct_mulVec] at h2
  nth_rewrite 1 [← (isHermitian_totalSpin n (univ : Finset Λ) a).eq] at h2
  rw [← star_mulVec, dotProduct_star_self_eq_zero] at h2
  exact h2

/-- `S^z` is `K - ∑ σ_x` if the two sublattices have `K` units each. -/
theorem totalSpin_two_mulVec_apply {K : ℕ} (hK : (Fintype.card Λ : ℝ) * (n / 2) = K)
    (v : Config (fun _ : Λ => Fin (n + 1)) → ℂ) (σ : Config fun _ : Λ => Fin (n + 1)) :
    (totalSpin n univ 2 *ᵥ v) σ = (((K : ℝ) - sectorSum σ : ℝ) : ℂ) * v σ := by
  rw [totalSpin_two_eq_diagonal, mulVec_diagonal, ← Complex.ofReal_sum, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul, hK, sectorSum, Nat.cast_sum]

/-- The states with `S^z = 0` are those of the sector `K`. -/
theorem totalSpin_two_mulVec_eq_zero_iff {K : ℕ}
    (hK : (Fintype.card Λ : ℝ) * (n / 2) = K) (v : Config (fun _ : Λ => Fin (n + 1)) → ℂ) :
    totalSpin n univ 2 *ᵥ v = 0 ↔ ∀ σ, sectorSum σ ≠ K → v σ = 0 := by
  rw [funext_iff]
  refine forall_congr' fun σ => ?_
  rw [totalSpin_two_mulVec_apply hK, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero,
    sub_eq_zero, Nat.cast_inj, eq_comm, or_iff_not_imp_left]

/-- An operator that commutes with the total `S^z` connects only configurations of the same
sector. -/
theorem sectorSum_eq_of_commute {M : SpinOp Λ n} (hM : Commute (totalSpin n univ 2) M)
    {σ τ : Config fun _ : Λ => Fin (n + 1)} (h : M σ τ ≠ 0) : sectorSum σ = sectorSum τ := by
  have h1 := congrFun (congrFun hM.eq σ) τ
  rw [totalSpin_two_eq_diagonal, diagonal_mul, mul_diagonal, mul_comm (M σ τ), ← sub_eq_zero,
    ← sub_mul, mul_eq_zero] at h1
  have h2 := h1.resolve_right h
  simp only [Complex.ofReal_sub, sum_sub_distrib, sub_sub_sub_cancel_left, sub_eq_zero] at h2
  have h3 : ((sectorSum τ : ℕ) : ℂ) = (sectorSum σ : ℕ) := by
    simp only [sectorSum]
    push_cast
    simpa using h2
  exact_mod_cast h3.symm

/-! ### Moving a multiplet to `S^z = 0` -/

/-- A state with `S^z = m ≠ 0` can be moved towards `S^z = 0`: the ladder operator in that
direction does not annihilate it. -/
theorem ladder_mulVec_ne_zero {w : Config (fun _ : Λ => Fin (n + 1)) → ℂ} {m e : ℝ}
    (he : e ^ 2 = 1) (hem : e * m < 0) (hw : w ≠ 0)
    (hz : totalSpin n univ 2 *ᵥ w = (m : ℂ) • w) :
    (totalSpin n univ 0 + (Complex.I * e) • totalSpin n univ 1) *ᵥ w ≠ 0 := by
  intro h
  set X := totalSpin n (univ : Finset Λ) 0 with hX
  set Y := totalSpin n (univ : Finset Λ) 1 with hY
  set Z := totalSpin n (univ : Finset Λ) 2 with hZ
  have hcomm : X * Y - Y * X = Complex.I • Z := totalSpin_lie₀₁ n univ
  have he' : (e : ℂ) * e = 1 := by rw [← Complex.ofReal_mul, ← sq, he, Complex.ofReal_one]
  have hprod : (X - (Complex.I * e) • Y) * (X + (Complex.I * e) • Y)
      = X * X + Y * Y - (e : ℂ) • Z := by
    have h1 : (X - (Complex.I * e) • Y) * (X + (Complex.I * e) • Y)
        = X * X + Y * Y + (Complex.I * e) • (X * Y - Y * X) := by
      have h2 : (Complex.I * e) * (Complex.I * e) = -1 := by
        linear_combination (e : ℂ) * e * Complex.I_sq - he'
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, h2, neg_one_smul,
        smul_sub]
      abel
    have h3 : (Complex.I * e) * Complex.I = -e := by
      linear_combination (e : ℂ) * Complex.I_sq
    rw [h1, hcomm, smul_smul, h3, neg_smul, ← sub_eq_add_neg]
  have h0 := congrArg (fun u => star w ⬝ᵥ ((X - (Complex.I * e) • Y) *ᵥ u)) h
  rw [mulVec_zero, dotProduct_zero, mulVec_mulVec, hprod, sub_mulVec, add_mulVec, smul_mulVec,
    hz, smul_smul] at h0
  have hsq : ∀ M : SpinOp Λ n, M.IsHermitian → 0 ≤ star w ⬝ᵥ ((M * M) *ᵥ w) := by
    intro M hM
    have h := (posSemidef_conjTranspose_mul_self M).dotProduct_mulVec_nonneg w
    rwa [hM.eq] at h
  have h1 := add_nonneg (hsq X (isHermitian_totalSpin n _ 0))
    (hsq Y (isHermitian_totalSpin n _ 1))
  rw [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, sub_eq_zero] at h0
  rw [h0] at h1
  obtain ⟨r, hr, hwr⟩ := exists_pos_star_dotProduct_self hw
  rw [hwr, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.zero_le_real] at h1
  exact (nonneg_of_mul_nonneg_left h1 hr).not_gt hem

/-- The ladder operator `S^x + i e S^y` changes `S^z` by `e = ±1`. -/
theorem totalSpin_two_mulVec_ladder {w : Config (fun _ : Λ => Fin (n + 1)) → ℂ}
    {m e : ℝ} (he : e ^ 2 = 1) (hz : totalSpin n univ 2 *ᵥ w = (m : ℂ) • w) :
    totalSpin n univ 2 *ᵥ ((totalSpin n univ 0 + (Complex.I * e) • totalSpin n univ 1) *ᵥ w)
      = ((m + e : ℝ) : ℂ)
        • ((totalSpin n univ 0 + (Complex.I * e) • totalSpin n univ 1) *ᵥ w) := by
  set X := totalSpin n (univ : Finset Λ) 0 with hX
  set Y := totalSpin n (univ : Finset Λ) 1 with hY
  set Z := totalSpin n (univ : Finset Λ) 2 with hZ
  have h20 : Z * X - X * Z = Complex.I • Y := totalSpin_lie₂₀ n univ
  have h12 : Y * Z - Z * Y = Complex.I • X := totalSpin_lie₁₂ n univ
  have he' : (e : ℂ) * e = 1 := by rw [← Complex.ofReal_mul, ← sq, he, Complex.ofReal_one]
  have hcomm : Z * (X + (Complex.I * e) • Y)
      = (X + (Complex.I * e) • Y) * Z + (e : ℂ) • (X + (Complex.I * e) • Y) := by
    have hZX : Z * X = X * Z + Complex.I • Y := by rw [← h20, add_sub_cancel]
    have hZY : Z * Y = Y * Z - Complex.I • X := by rw [← h12, sub_sub_cancel]
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hZX, hZY, smul_sub, smul_add, smul_smul,
      smul_smul]
    have h1 : (Complex.I * e) * Complex.I = -e := by linear_combination (e : ℂ) * Complex.I_sq
    have h2 : (e : ℂ) * (Complex.I * e) = Complex.I := by linear_combination Complex.I * he'
    rw [h1, h2]
    module
  rw [mulVec_mulVec, hcomm, add_mulVec, ← mulVec_mulVec, hz, mulVec_smul, smul_mulVec,
    Complex.ofReal_add, add_smul]

/-- A state with `S^z = e d`, `d ≥ 0`, of the energy `E` is moved by `d` steps to a nonzero state
with `S^z = 0` and the same energy. -/
theorem exists_ladder_to_zero {H : SpinOp Λ n} (hH : ∀ a, Commute (totalSpin n univ a) H)
    {E e : ℝ} (he : e ^ 2 = 1) (d : ℕ) {w : Config (fun _ : Λ => Fin (n + 1)) → ℂ} (hw : w ≠ 0)
    (hE : H *ᵥ w = (E : ℂ) • w) (hz : totalSpin n univ 2 *ᵥ w = ((e * d : ℝ) : ℂ) • w) :
    ∃ u, u ≠ 0 ∧ H *ᵥ u = (E : ℂ) • u ∧ totalSpin n univ 2 *ᵥ u = 0
      ∧ u = ((totalSpin n univ 0 - (Complex.I * e) • totalSpin n univ 1) ^ d) *ᵥ w := by
  induction d generalizing w with
  | zero =>
    refine ⟨w, hw, hE, ?_, by rw [pow_zero, one_mulVec]⟩
    rw [hz, Nat.cast_zero, mul_zero, Complex.ofReal_zero, zero_smul]
  | succ d ih =>
    set L := totalSpin n (univ : Finset Λ) 0 - (Complex.I * e) • totalSpin n univ 1 with hL
    have hL' : L = totalSpin n univ 0 + (Complex.I * ((-e : ℝ) : ℂ)) • totalSpin n univ 1 := by
      rw [hL, Complex.ofReal_neg, mul_neg, neg_smul, ← sub_eq_add_neg]
    have he' : (-e) ^ 2 = 1 := by rw [neg_sq, he]
    have h0 : L *ᵥ w ≠ 0 := by
      rw [hL']
      refine ladder_mulVec_ne_zero he' ?_ hw hz
      have : -e * (e * ((d + 1 : ℕ) : ℝ)) = -((d : ℝ) + 1) := by
        rw [Nat.cast_add_one]
        linear_combination -((d : ℝ) + 1) * he
      rw [this]
      exact neg_neg_of_pos (by positivity)
    have hzL : totalSpin n univ 2 *ᵥ (L *ᵥ w) = ((e * d : ℝ) : ℂ) • (L *ᵥ w) := by
      rw [hL']
      refine (totalSpin_two_mulVec_ladder he' hz).trans ?_
      rw [show e * ((d + 1 : ℕ) : ℝ) + -e = e * d by rw [Nat.cast_add_one]; ring]
    have hEL : H *ᵥ (L *ᵥ w) = (E : ℂ) • (L *ᵥ w) := by
      have hc : Commute L H := (hH 0).sub_left ((hH 1).smul_left _)
      rw [mulVec_mulVec, ← hc.eq, ← mulVec_mulVec, hE, mulVec_smul]
    obtain ⟨u, hu, hEu, hzu, huw⟩ := ih h0 hEL hzL
    exact ⟨u, hu, hEu, hzu, by rw [huw, mulVec_mulVec, ← pow_succ]⟩

end PhysicsMath.CondensedMatter.QuantumSpins

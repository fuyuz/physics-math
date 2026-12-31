module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import PhysicsMath.Mathematics.CliffordPairs

/-!
# The spectrum of a quadratic expression in anticommuting involutions

Let `γ` be Hermitian matrices of square one that anticommute, labelled by two copies of `n`, and
`M` a real `n × n` matrix. Then `Q = i ∑ M_jk γ_(j) γ_(k')` is `∑_k s_k P_k`, where the `s_k ≥ 0`
are the singular values of `M` and the `P_k` are commuting Hermitian involutions. Hence the
eigenvalues of `Q` are exactly the numbers `∑ ± s_k`. The second copy, rotated by the orthogonal
matrix that diagonalizes `Mᵀ M`, gives the operators that flip one sign. Pure mathematics; no
physical assumption is used.

## Main definitions
- `singularValue M k`: the square root of the `k`-th eigenvalue of `Mᵀ M`
- `biQuadratic γ M`: the operator `Q`
- `IsModeDecomposition Q s P b`

## Main results
- `exists_isModeDecomposition_of_anticommute`: the modes of `i ∑ X_k b_k` for anticommuting
  `X_k`, `b_k`
- `exists_isModeDecomposition`
- `IsModeDecomposition.exists_eigenvector_iff`: the eigenvalues are `∑ ± s_k`
- `IsModeDecomposition.neg_sum_le`: none is below `-∑ s_k`
- `IsModeDecomposition.mulVec_flip`: flipping the sign of a mode costs `2 s_k`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset Complex
open scoped ComplexOrder

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **The singular values** of a real square matrix: the square roots of the eigenvalues of
`Mᵀ M`. -/
noncomputable def singularValue (M : Matrix n n ℝ) (k : n) : ℝ :=
  √((isHermitian_conjTranspose_mul_self M).eigenvalues k)

theorem singularValue_nonneg (M : Matrix n n ℝ) (k : n) : 0 ≤ singularValue M k :=
  Real.sqrt_nonneg _

/-- `Q = i ∑ M_jk γ_(inl j) γ_(inr k)`. -/
def biQuadratic (γ : n ⊕ n → Matrix m m ℂ) (M : Matrix n n ℝ) : Matrix m m ℂ :=
  I • ∑ j, ∑ k, (M j k : ℂ) • (γ (.inl j) * γ (.inr k))

/-- `Q = ∑ s_k P_k` with commuting involutions `P_k`, and involutions `b_k` that anticommute with
the `P_k` of their own mode (if `s_k ≠ 0`) and commute with the others. -/
structure IsModeDecomposition (Q : Matrix m m ℂ) (s : n → ℝ) (P b : n → Matrix m m ℂ) : Prop where
  /-- `Q = ∑ s_k P_k`. -/
  eq_sum : Q = ∑ k, (s k : ℂ) • P k
  /-- Every `P_k` is Hermitian. -/
  isHermitian : ∀ k, (P k).IsHermitian
  /-- `P_k² = 1`. -/
  mul_self : ∀ k, P k * P k = 1
  /-- The `P_k` commute. -/
  commute : ∀ k l, Commute (P k) (P l)
  /-- `b_k² = 1`. -/
  flip_mul_self : ∀ k, b k * b k = 1
  /-- `b_k` anticommutes with `P_k`. -/
  flip_anticommute : ∀ k, s k ≠ 0 → b k * P k = -(P k * b k)
  /-- `b_k` commutes with `P_l` for `l ≠ k`. -/
  flip_commute : ∀ k l, k ≠ l → Commute (b k) (P l)

/-- There is an orthogonal `V` for which the columns of `M V` are orthogonal, with the singular
values of `M` as their lengths. -/
theorem exists_orthogonal_transpose_mul_self_eq_diagonal (M : Matrix n n ℝ) :
    ∃ V : Matrix n n ℝ, V * Vᵀ = 1 ∧ (M * V)ᵀ * (M * V)
      = diagonal fun k => singularValue M k ^ 2 := by
  have hA : (Mᴴ * M).IsHermitian := isHermitian_conjTranspose_mul_self M
  set V : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ) with hVdef
  have hV : V * Vᵀ = 1 := by
    have h : V * star V = 1 := mem_unitaryGroup_iff.1 hA.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have hev : (fun k => singularValue M k ^ 2) = hA.eigenvalues :=
    funext fun k => Real.sq_sqrt (eigenvalues_conjTranspose_mul_self_nonneg M k)
  refine ⟨V, hV, ?_⟩
  have h := hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h
  have h' : Vᵀ * (Mᴴ * M) * V = diagonal hA.eigenvalues := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
    exact h
  rw [hev, ← h', transpose_mul, conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.mul_assoc]

omit [DecidableEq n] in
/-- **A rotation of the generators**: if `M = B Vᵀ`, then `Q = i ∑ X_k b_k` with the combinations
`X_k` of the first generators with the columns of `B` and `b_k` of the second with those of `V`. -/
theorem biQuadratic_mul_transpose (γ : n ⊕ n → Matrix m m ℂ) (B V : Matrix n n ℝ) :
    biQuadratic γ (B * Vᵀ)
      = I • ∑ k, majoranaLin γ (Sum.elim (fun j => (B j k : ℂ)) 0)
          * majoranaLin γ (Sum.elim 0 fun j => (V j k : ℂ)) := by
  have hentry : ∀ j l, (((B * Vᵀ) j l : ℝ) : ℂ) = ∑ k, (B j k : ℂ) * V l k := fun j l => by
    simp only [Matrix.mul_apply, transpose_apply, ofReal_sum, ofReal_mul]
  have hXb : ∀ k, majoranaLin γ (Sum.elim (fun j => (B j k : ℂ)) 0)
        * majoranaLin γ (Sum.elim 0 fun j => (V j k : ℂ))
      = ∑ j, ∑ l, ((B j k : ℂ) * V l k) • (γ (.inl j) * γ (.inr l)) := fun k => by
    simp only [majoranaLin, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      zero_smul, sum_const_zero, add_zero, zero_add, Matrix.sum_mul, Matrix.mul_sum,
      smul_mul_smul_comm]
    exact sum_comm
  simp only [biQuadratic, hentry, sum_smul, hXb]
  rw [sum_comm (s := univ) (t := univ) (f := fun k j => ∑ l, ((B j k : ℂ) * V l k)
    • (γ (.inl j) * γ (.inr l)))]
  exact congrArg _ (sum_congr rfl fun j _ => sum_comm)

omit [DecidableEq m] in
/-- A matrix that anticommutes with two matrices commutes with their product. -/
private theorem commute_mul_of_anticommute {x y z : Matrix m m ℂ} (h1 : x * y = -(y * x))
    (h2 : x * z = -(z * x)) : Commute x (y * z) := by
  rw [commute_iff_eq, ← Matrix.mul_assoc, h1, Matrix.neg_mul, Matrix.mul_assoc, h2,
    Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

omit [DecidableEq n] in
/-- **Modes from anticommuting matrices**: for Hermitian `X_k` with `X_k² = s_k²` and Hermitian
involutions `b_k`, all of which anticommute with each other, `i ∑ X_k b_k` decomposes into the
modes `s_k`. -/
theorem exists_isModeDecomposition_of_anticommute {s : n → ℝ} {X b : n → Matrix m m ℂ}
    (hXherm : ∀ k, (X k).IsHermitian) (hbherm : ∀ k, (b k).IsHermitian)
    (hXX : ∀ k, X k * X k = ((s k : ℂ) * s k) • 1) (hbb : ∀ k, b k * b k = 1)
    (hXX' : ∀ k l, k ≠ l → X k * X l = -(X l * X k)) (hXb : ∀ k l, X k * b l = -(b l * X k))
    (hbb' : ∀ k l, k ≠ l → b k * b l = -(b l * b k)) :
    ∃ P : n → Matrix m m ℂ, IsModeDecomposition (I • ∑ k, X k * b k) s P b := by
  -- a mode of energy zero does not occur
  have hX0 : ∀ k, s k = 0 → X k = 0 := fun k h => by
    rw [← conjTranspose_mul_self_eq_zero, (hXherm k).eq, hXX, h, ofReal_zero, mul_zero, zero_smul]
  set a : n → Matrix m m ℂ := fun k => ((s k : ℂ))⁻¹ • X k with ha
  set P : n → Matrix m m ℂ := fun k => if s k = 0 then 1 else I • (a k * b k) with hP
  have hXa : ∀ k, (s k : ℂ) • a k = X k := fun k => by
    rcases eq_or_ne (s k) 0 with h | h
    · rw [h, hX0 k h, ofReal_zero, zero_smul]
    · rw [ha, smul_smul, mul_inv_cancel₀ (ofReal_ne_zero.2 h), one_smul]
  have haa : ∀ k, s k ≠ 0 → a k * a k = 1 := fun k h => by
    rw [ha, smul_mul_smul_comm, hXX, smul_smul, ← mul_inv, inv_mul_cancel₀
      (mul_ne_zero (ofReal_ne_zero.2 h) (ofReal_ne_zero.2 h)), one_smul]
  have haherm : ∀ k, (a k).IsHermitian := fun k => by
    rw [IsHermitian, ha, conjTranspose_smul, (hXherm k).eq, star_inv₀, star_def, conj_ofReal]
  have haa' : ∀ k l, k ≠ l → a k * a l = -(a l * a k) := fun k l h => by
    simp only [ha, smul_mul_smul_comm, mul_comm (s k : ℂ)⁻¹]
    rw [hXX' k l h, smul_neg]
  have hab : ∀ k l, a k * b l = -(b l * a k) := fun k l => by
    rw [ha, smul_mul_assoc, mul_smul_comm, hXb, smul_neg]
  have hba : ∀ k l, b l * a k = -(a k * b l) := fun k l => by rw [hab, neg_neg]
  refine ⟨P, ⟨?_, fun k => ?_, fun k => ?_, fun k l => ?_, hbb, fun k h => ?_,
    fun k l h => ?_⟩⟩
  · rw [smul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← hXa, smul_mul_assoc, smul_comm]
    rcases eq_or_ne (s k) 0 with h | h
    · rw [h, ofReal_zero, zero_smul, zero_smul]
    · simp only [hP, ite_eq_right h]
  · simp only [hP]
    split_ifs
    · exact isHermitian_one
    · rw [IsHermitian, conjTranspose_smul, conjTranspose_mul, (haherm k).eq, (hbherm k).eq,
        hba, star_def, conj_I, neg_smul, smul_neg, neg_neg]
  · simp only [hP]
    split_ifs with h
    · exact Matrix.one_mul _
    · have h1 : a k * b k * (a k * b k) = -1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (b k), hba, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.mul_assoc, hbb, Matrix.mul_one, haa k h]
      rw [smul_mul_smul_comm, h1, I_mul_I, neg_smul, one_smul, neg_neg]
  · rcases eq_or_ne k l with rfl | h
    · exact Commute.refl _
    simp only [hP]
    split_ifs
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · refine (Commute.smul_left ?_ I).smul_right I
      exact (commute_mul_of_anticommute (haa' k l h) (hab k l)).mul_left
        (commute_mul_of_anticommute (hba l k) (hbb' k l h))
  · have hPk : P k = I • (a k * b k) := ite_eq_right h
    have h1 : b k * (a k * b k) = -(a k * b k * b k) := by
      rw [← Matrix.mul_assoc, hba, Matrix.neg_mul]
    rw [hPk, mul_smul_comm, h1, smul_neg]
    simp only [smul_mul_assoc]
  · simp only [hP]
    split_ifs
    · exact Commute.one_right _
    · exact (commute_mul_of_anticommute (hba l k) (hbb' k l h)).smul_right I

/-- **Every such `Q` decomposes into modes with the singular values of `M`.** -/
theorem exists_isModeDecomposition {γ : n ⊕ n → Matrix m m ℂ} (hγ : IsCliffordFamily γ)
    (M : Matrix n n ℝ) :
    ∃ P b : n → Matrix m m ℂ, IsModeDecomposition (biQuadratic γ M) (singularValue M) P b := by
  obtain ⟨V, hV, hBB⟩ := exists_orthogonal_transpose_mul_self_eq_diagonal M
  have hV' : Vᵀ * V = 1 := mul_eq_one_comm.1 hV
  set B := M * V with hB
  -- the rotated generators
  set X : n → Matrix m m ℂ := fun k => majoranaLin γ (Sum.elim (fun j => (B j k : ℂ)) 0) with hX
  set b : n → Matrix m m ℂ := fun k => majoranaLin γ (Sum.elim 0 (fun j => (V j k : ℂ))) with hb
  have anti : ∀ v w : n ⊕ n → ℂ, ∑ x, v x * w x = 0 →
      majoranaLin γ v * majoranaLin γ w = -(majoranaLin γ w * majoranaLin γ v) := by
    intro v w h
    have h' := hγ.majoranaLin_anticomm v w
    rw [h, mul_zero, zero_smul] at h'
    exact eq_neg_of_add_eq_zero_left h'
  have sq : ∀ (v : n ⊕ n → ℂ) (r : ℂ), ∑ x, v x * v x = r →
      majoranaLin γ v * majoranaLin γ v = r • 1 := by
    intro v r h
    have h' := hγ.majoranaLin_anticomm v v
    rw [h, ← two_smul ℂ, mul_smul] at h'
    exact smul_right_injective _ (two_ne_zero (α := ℂ)) h'
  have hBsum : ∀ k l, ∑ j, (B j k : ℂ) * B j l
      = if k = l then (singularValue M k : ℂ) * singularValue M k else 0 := by
    intro k l
    have h := congrFun (congrFun hBB k) l
    rw [Matrix.mul_apply, diagonal_apply] at h
    simp only [transpose_apply, pow_two] at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  have hVsum : ∀ k l, ∑ j, (V j k : ℂ) * V j l = if k = l then 1 else 0 := by
    intro k l
    have h := congrFun (congrFun hV' k) l
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simp only [transpose_apply] at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  have dot : ∀ u v u' v' : n → ℂ, ∑ x, Sum.elim u v x * Sum.elim u' v' x
      = ∑ j, u j * u' j + ∑ j, v j * v' j := fun u v u' v' => by
    rw [Fintype.sum_sum_type]
    rfl
  have dotXX : ∀ k l, ∑ x, Sum.elim (fun j => (B j k : ℂ)) (0 : n → ℂ) x
      * Sum.elim (fun j => (B j l : ℂ)) (0 : n → ℂ) x
        = if k = l then (singularValue M k : ℂ) * singularValue M k else 0 := fun k l => by
    rw [dot, hBsum]
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
  have dotbb : ∀ k l, ∑ x, Sum.elim (0 : n → ℂ) (fun j => (V j k : ℂ)) x
      * Sum.elim (0 : n → ℂ) (fun j => (V j l : ℂ)) x = if k = l then 1 else 0 := fun k l => by
    rw [dot, hVsum]
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_add]
  have dotXb : ∀ k l, ∑ x, Sum.elim (fun j => (B j k : ℂ)) (0 : n → ℂ) x
      * Sum.elim (0 : n → ℂ) (fun j => (V j l : ℂ)) x = 0 := fun k l => by
    rw [dot]
    simp only [Pi.zero_apply, mul_zero, zero_mul, sum_const_zero, add_zero]
  obtain ⟨P, h⟩ := exists_isModeDecomposition_of_anticommute (s := singularValue M) (X := X)
    (b := b)
    (fun k => by
      rw [IsHermitian, hX, hγ.conjTranspose_majoranaLin]
      exact congrArg _ (funext fun x => by cases x <;> simp))
    (fun k => by
      rw [IsHermitian, hb, hγ.conjTranspose_majoranaLin]
      exact congrArg _ (funext fun x => by cases x <;> simp))
    (fun k => sq _ _ (by rw [dotXX, ite_eq_left rfl]))
    (fun k => by rw [hb, sq _ 1 (by rw [dotbb, ite_eq_left rfl]), one_smul])
    (fun k l h => anti _ _ (by rw [dotXX, ite_eq_right h]))
    (fun k l => anti _ _ (dotXb k l))
    (fun k l h => anti _ _ (by rw [dotbb, ite_eq_right h]))
  have hQ : biQuadratic γ M = I • ∑ k, X k * b k := by
    have hMBV : M = B * Vᵀ := by rw [hB, Matrix.mul_assoc, hV, Matrix.mul_one]
    conv_lhs => rw [hMBV]
    exact biQuadratic_mul_transpose γ B V
  exact ⟨P, b, hQ ▸ h⟩

namespace IsModeDecomposition

variable {Q : Matrix m m ℂ} {s : n → ℝ} {P b : n → Matrix m m ℂ}
  (h : IsModeDecomposition Q s P b)
include h

omit [DecidableEq n] in
/-- On a common eigenvector of the `P_k` with the signs `ε`, `Q` is `∑ ε_k s_k`. -/
theorem mulVec_of_signs {ε : n → ℝ} {ψ : m → ℂ} (hψ : ∀ k, P k *ᵥ ψ = (ε k : ℂ) • ψ) :
    Q *ᵥ ψ = ((∑ k, ε k * s k : ℝ) : ℂ) • ψ := by
  rw [h.eq_sum, sum_mulVec, ofReal_sum, sum_smul]
  exact sum_congr rfl fun k _ => by
    rw [smul_mulVec, hψ, smul_smul, ← ofReal_mul, mul_comm]

omit [DecidableEq n] in
/-- `Q` commutes with every `P_k`. -/
theorem commute_mode (k : n) : Commute Q (P k) := by
  rw [h.eq_sum]
  exact Commute.sum_left _ _ _ fun l _ => (h.commute l k).smul_left _

/-- Every nonzero eigenvector of `Q` can be replaced by one that is an eigenvector of all `P_k`,
with the same eigenvalue. -/
private theorem exists_common {μ : ℂ} {ψ : m → ℂ} (h0 : ψ ≠ 0) (hψ : Q *ᵥ ψ = μ • ψ) :
    ∃ (φ : m → ℂ) (ε : n → ℝ), φ ≠ 0 ∧ Q *ᵥ φ = μ • φ ∧ (∀ k, ε k = 1 ∨ ε k = -1)
      ∧ ∀ k, P k *ᵥ φ = (ε k : ℂ) • φ := by
  have key : ∀ t : Finset n, ∃ (φ : m → ℂ) (ε : n → ℝ), φ ≠ 0 ∧ Q *ᵥ φ = μ • φ
      ∧ (∀ k, ε k = 1 ∨ ε k = -1) ∧ ∀ k ∈ t, P k *ᵥ φ = (ε k : ℂ) • φ := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨ψ, fun _ => 1, h0, hψ, fun _ => Or.inl rfl, by simp⟩
    | insert k t hk ih =>
      obtain ⟨φ, ε, hφ0, hφ, hε, hP⟩ := ih
      -- one of the two parts of `φ` does not vanish
      obtain ⟨σ, hσ, hne⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ φ + (σ : ℂ) • (P k *ᵥ φ) ≠ 0 := by
        by_contra hc
        push Not at hc
        have h1 := hc 1 (Or.inl rfl)
        have h2 := hc (-1) (Or.inr rfl)
        rw [ofReal_one, one_smul] at h1
        rw [ofReal_neg, ofReal_one, neg_one_smul] at h2
        have h3 : (2 : ℂ) • φ = 0 := by
          rw [two_smul]
          calc φ + φ = (φ + P k *ᵥ φ) + (φ + -(P k *ᵥ φ)) := by abel
            _ = 0 := by rw [h1, h2, add_zero]
        exact hφ0 ((smul_eq_zero.1 h3).resolve_left two_ne_zero)
      have hσσ : (σ : ℂ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      refine ⟨φ + (σ : ℂ) • (P k *ᵥ φ), Function.update ε k σ, hne, ?_, fun l => ?_,
        fun l hl => ?_⟩
      · rw [mulVec_add, mulVec_smul, mulVec_mulVec, (h.commute_mode k).eq, ← mulVec_mulVec, hφ,
          mulVec_smul, smul_add, smul_comm]
      · rcases eq_or_ne l k with rfl | hlk
        · rwa [Function.update_self]
        · rw [Function.update_of_ne hlk]
          exact hε l
      · rcases mem_insert.1 hl with rfl | hlt
        · rw [Function.update_self, mulVec_add, mulVec_smul, mulVec_mulVec, h.mul_self,
            one_mulVec, smul_add, smul_smul, hσσ, one_smul, add_comm]
        · have hlk : l ≠ k := fun e => hk (e ▸ hlt)
          rw [Function.update_of_ne hlk, mulVec_add, mulVec_smul, mulVec_mulVec,
            (h.commute l k).eq, ← mulVec_mulVec, hP l hlt, mulVec_smul, smul_add, smul_comm]
  obtain ⟨φ, ε, hφ0, hφ, hε, hP⟩ := key univ
  exact ⟨φ, ε, hφ0, hφ, hε, fun k => hP k (mem_univ k)⟩

/-- **Flipping the sign of a mode**: `b_k` maps a state of energy `E` with `P_k = -1` to a state
of energy `E + 2 s_k`, and one with `P_k = 1` to the energy `E - 2 s_k`. -/
theorem mulVec_flip {E σ : ℝ} {ψ : m → ℂ} (hE : Q *ᵥ ψ = (E : ℂ) • ψ) {k : n}
    (hk : P k *ᵥ ψ = (σ : ℂ) • ψ) :
    Q *ᵥ (b k *ᵥ ψ) = ((E - 2 * σ * s k : ℝ) : ℂ) • (b k *ᵥ ψ) := by
  have hterm : ∀ l, ((s l : ℂ) • P l) * b k
      = b k * ((s l : ℂ) • P l) - if l = k then (2 * (s k : ℂ)) • (b k * P k) else 0 := by
    intro l
    split_ifs with hl
    · subst hl
      rcases eq_or_ne (s l) 0 with h0 | h0
      · simp [h0]
      · have h1 : P l * b l = -(b l * P l) := by rw [h.flip_anticommute l h0, neg_neg]
        rw [smul_mul_assoc, mul_smul_comm, h1]
        module
    · rw [sub_zero, smul_mul_assoc, mul_smul_comm, (h.flip_commute k l (Ne.symm hl)).eq]
  have hcomm : Q * b k = b k * Q - (2 * (s k : ℂ)) • (b k * P k) := by
    rw [h.eq_sum, sum_mul, mul_sum]
    simp only [hterm, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [mulVec_mulVec, hcomm, sub_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hE, hk,
    mulVec_smul, mulVec_smul, smul_smul, ← sub_smul]
  push_cast
  ring_nf

omit [DecidableEq n] in
/-- `Q` is Hermitian. -/
theorem isHermitian_total : Q.IsHermitian := by
  rw [IsHermitian, h.eq_sum, conjTranspose_sum]
  exact sum_congr rfl fun k _ => by
    rw [conjTranspose_smul, (h.isHermitian k).eq, star_def, conj_ofReal]

/-- **The eigenvalues are exactly the numbers `∑ ± s_k`.** -/
theorem exists_eigenvector_iff [Nonempty m] (μ : ℂ) :
    (∃ ψ : m → ℂ, ψ ≠ 0 ∧ Q *ᵥ ψ = μ • ψ)
      ↔ ∃ ε : n → ℝ, (∀ k, ε k = 1 ∨ ε k = -1) ∧ μ = ((∑ k, ε k * s k : ℝ) : ℂ) := by
  constructor
  · rintro ⟨ψ, h0, hψ⟩
    obtain ⟨φ, ε, hφ0, hφ, hε, hP⟩ := h.exists_common h0 hψ
    exact ⟨ε, hε, smul_left_injective ℂ hφ0 (hφ.symm.trans (h.mulVec_of_signs hP))⟩
  · rintro ⟨ε, hε, rfl⟩
    -- start with some common eigenvector and flip the signs one after the other
    have key : ∀ t : Finset n, ∃ (φ : m → ℂ) (σ : n → ℝ), φ ≠ 0 ∧ (∀ k, σ k = 1 ∨ σ k = -1)
        ∧ (∀ k, P k *ᵥ φ = (σ k : ℂ) • φ) ∧ ∀ k ∈ t, s k ≠ 0 → σ k = ε k := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        obtain ⟨i⟩ := ‹Nonempty m›
        have h0 : ⇑(h.isHermitian_total.eigenvectorBasis i) ≠ 0 := fun e =>
          h.isHermitian_total.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun e j)
        have h1 : Q *ᵥ ⇑(h.isHermitian_total.eigenvectorBasis i)
            = (h.isHermitian_total.eigenvalues i : ℂ)
              • ⇑(h.isHermitian_total.eigenvectorBasis i) := by
          rw [h.isHermitian_total.mulVec_eigenvectorBasis, Complex.coe_smul]
        obtain ⟨φ, σ, hφ0, _, hσ, hP⟩ := h.exists_common h0 h1
        exact ⟨φ, σ, hφ0, hσ, hP, by simp⟩
      | insert k t hk ih =>
        obtain ⟨φ, σ, hφ0, hσ, hP, ht⟩ := ih
        by_cases hgood : s k ≠ 0 → σ k = ε k
        · exact ⟨φ, σ, hφ0, hσ, hP, fun l hl => (mem_insert.1 hl).elim (fun e => e ▸ hgood)
            (ht l)⟩
        obtain ⟨hsk, hne⟩ : s k ≠ 0 ∧ σ k ≠ ε k := Classical.not_imp.1 hgood
        have hflip : σ k = -ε k := by
          rcases hσ k with a | a <;> rcases hε k with c | c <;> rw [a, c] at hne ⊢ <;>
            simp at hne ⊢
        refine ⟨b k *ᵥ φ, Function.update σ k (ε k), fun e => hφ0 ?_, fun l => ?_, fun l => ?_,
          fun l hl hsl => ?_⟩
        · have := congrArg (b k *ᵥ ·) e
          simpa only [mulVec_mulVec, h.flip_mul_self, one_mulVec, mulVec_zero] using this
        · rcases eq_or_ne l k with rfl | hlk
          · rw [Function.update_self]
            exact hε l
          · rw [Function.update_of_ne hlk]
            exact hσ l
        · rcases eq_or_ne l k with rfl | hlk
          · have h1 : P l * b l = -(b l * P l) := by rw [h.flip_anticommute l hsk, neg_neg]
            rw [Function.update_self, mulVec_mulVec, h1, neg_mulVec, ← mulVec_mulVec, hP,
              mulVec_smul, hflip, ofReal_neg, neg_smul, neg_neg]
          · rw [Function.update_of_ne hlk, mulVec_mulVec, ← (h.flip_commute k l hlk.symm).eq,
              ← mulVec_mulVec, hP, mulVec_smul]
        · rcases mem_insert.1 hl with rfl | hlt
          · rw [Function.update_self]
          · have hlk : l ≠ k := fun e => hk (e ▸ hlt)
            rw [Function.update_of_ne hlk]
            exact ht l hlt hsl
    obtain ⟨φ, σ, hφ0, _, hP, ht⟩ := key univ
    have hsum : ∑ k, σ k * s k = ∑ k, ε k * s k := sum_congr rfl fun k _ => by
      rcases eq_or_ne (s k) 0 with h0 | h0
      · rw [h0, mul_zero, mul_zero]
      · rw [ht k (mem_univ k) h0]
    exact ⟨φ, hφ0, hsum ▸ h.mulVec_of_signs hP⟩

/-- **No eigenvalue lies below `-∑ s_k`.** -/
theorem neg_sum_le (hs : ∀ k, 0 ≤ s k) {E : ℝ} {ψ : m → ℂ} (h0 : ψ ≠ 0)
    (hE : Q *ᵥ ψ = (E : ℂ) • ψ) : -∑ k, s k ≤ E := by
  obtain ⟨φ, ε, hφ0, hφ, hε, hP⟩ := h.exists_common h0 hE
  have h1 := smul_left_injective ℂ hφ0 (hφ.symm.trans (h.mulVec_of_signs hP))
  rw [ofReal_inj.1 h1, ← sum_neg_distrib]
  refine sum_le_sum fun k _ => ?_
  rcases hε k with e | e <;> rw [e] <;> linarith [hs k]

end IsModeDecomposition

end PhysicsMath.Mathematics

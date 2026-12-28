module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import PhysicsMath.Mathematics.TensorMatrix

/-!
# Some elements of `SU(n)`

Three families of special unitary matrices that are enough to analyse tensor representations:
signed and phased permutations (with the diagonal matrices among them), rotations in a coordinate
plane, and a matrix without zero entries. Pure mathematics; no physical assumption is used.

## Main definitions
- `monomialMatrix τ s`: the matrix with the entry `s x` at `(x, τ x)`
- `planeRotation a b w θ`: the rotation by `θ` in the plane of `a` and `b`, with the phase `w`

## Main results
- `monomialMatrix_mem_specialUnitaryGroup`, `planeRotation_mem_specialUnitaryGroup`
- `exists_mem_specialUnitaryGroup_forall_ne_zero`: `SU(n)` has an element without zero entries
- `tensorMatrix_monomialMatrix_mulVec`: how a tensor product of monomial matrices acts
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Complex
open scoped ComplexConjugate

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Monomial matrices -/

/-- The monomial matrix with the entry `s x` in row `x` and column `τ x`. -/
def monomialMatrix (τ : Equiv.Perm α) (s : α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun x y => if y = τ x then s x else 0

theorem monomialMatrix_mul_apply (τ : Equiv.Perm α) (s : α → ℂ) (M : Matrix α α ℂ) (x y : α) :
    (monomialMatrix τ s * M) x y = s x * M (τ x) y := by
  simp [monomialMatrix, Matrix.mul_apply]

theorem monomialMatrix_eq (τ : Equiv.Perm α) (s : α → ℂ) :
    monomialMatrix τ s = diagonal s * τ.permMatrix ℂ := by
  ext x y
  simp [monomialMatrix, diagonal_mul, PEquiv.toMatrix_apply, eq_comm]

theorem det_monomialMatrix (τ : Equiv.Perm α) (s : α → ℂ) :
    (monomialMatrix τ s).det = (∏ x, s x) * Equiv.Perm.sign τ := by
  rw [monomialMatrix_eq, det_mul, det_diagonal, det_permutation]

theorem monomialMatrix_mem_unitaryGroup (τ : Equiv.Perm α) {s : α → ℂ}
    (hs : ∀ x, s x * conj (s x) = 1) : monomialMatrix τ s ∈ unitaryGroup α ℂ := by
  rw [mem_unitaryGroup_iff]
  ext x y
  rw [monomialMatrix_mul_apply, star_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp [monomialMatrix, hs]
  · simp [monomialMatrix, h, τ.injective.eq_iff]

theorem monomialMatrix_mem_specialUnitaryGroup (τ : Equiv.Perm α) {s : α → ℂ}
    (hs : ∀ x, s x * conj (s x) = 1) (hdet : (∏ x, s x) * Equiv.Perm.sign τ = 1) :
    monomialMatrix τ s ∈ specialUnitaryGroup α ℂ :=
  mem_specialUnitaryGroup_iff.2
    ⟨monomialMatrix_mem_unitaryGroup τ hs, by rw [det_monomialMatrix, hdet]⟩

theorem tensorMatrix_monomialMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ι → Equiv.Perm α) (s : ι → α → ℂ) (T : (ι → α) → ℂ) (a : ι → α) :
    (tensorMatrix (fun i => monomialMatrix (τ i) (s i)) *ᵥ T) a
      = (∏ i, s i (a i)) * T fun i => τ i (a i) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single fun i => τ i (a i)]
  · simp [tensorMatrix_apply, monomialMatrix]
  · intro b _ hb
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
    rw [tensorMatrix_apply,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [monomialMatrix, hi]), zero_mul]
  · simp

/-- The exchange of the basis vectors `v` and `w` with one sign, an element of `SU(n)`. -/
def signedSwap (v w : α) : Matrix α α ℂ :=
  monomialMatrix (Equiv.swap v w) (Function.update 1 v (-1))

theorem signedSwap_mem_specialUnitaryGroup {v w : α} (h : v ≠ w) :
    signedSwap v w ∈ specialUnitaryGroup α ℂ := by
  refine monomialMatrix_mem_specialUnitaryGroup _ (fun x => ?_) ?_
  · rcases eq_or_ne x v with rfl | hx <;> simp [*]
  · rw [Finset.prod_update_of_mem (Finset.mem_univ v), Equiv.Perm.sign_swap h]
    simp

/-! ### Rotations in a coordinate plane -/

/-- The rotation by the angle `θ` in the plane of the basis vectors `a` and `b`, with the phase
`w`: `1 + (cos θ - 1) (E_aa + E_bb) + sin θ (w E_ab - w̄ E_ba)`. -/
noncomputable def planeRotation (a b : α) (w : ℂ) (θ : ℝ) : Matrix α α ℂ :=
  1 + ((Real.cos θ : ℂ) - 1) • (single a a 1 + single b b 1)
    + (Real.sin θ : ℂ) • (single a b w - single b a (conj w))

private theorem planeRotation_mul {a b : α} (h : a ≠ b) {w : ℂ} (hw : w * conj w = 1)
    (c s c' s' : ℂ) :
    (1 + (c - 1) • (single a a 1 + single b b 1) + s • (single a b w - single b a (conj w)))
      * (1 + (c' - 1) • (single a a 1 + single b b 1)
          + s' • (single a b w - single b a (conj w)) : Matrix α α ℂ)
      = 1 + (c * c' - s * s' - 1) • (single a a 1 + single b b 1)
        + (s * c' + c * s') • (single a b w - single b a (conj w)) := by
  have hw' : conj w * w = 1 := by rw [mul_comm, hw]
  set P : Matrix α α ℂ := single a a 1 + single b b 1 with hP
  set J : Matrix α α ℂ := single a b w - single b a (conj w) with hJ
  have h1 : ∀ (i j k l : α) (x y : ℂ), j = k → single i j x * single k l y
      = single i l (x * y) := fun i j k l x y e => by subst e; exact single_mul_single_same ..
  have h0 : ∀ (i j k l : α) (x y : ℂ), j ≠ k → single i j x * single k l y = 0 :=
    fun i j k l x y e => single_mul_single_of_ne (h := e) ..
  have hPP : P * P = P := by
    simp only [hP, add_mul, mul_add, h1 a a a a _ _ rfl, h1 b b b b _ _ rfl,
      h0 a a b b _ _ h, h0 b b a a _ _ h.symm, mul_one, add_zero, zero_add]
  have hPJ : P * J = J := by
    simp only [hP, hJ, add_mul, mul_sub, h1 a a a b _ _ rfl, h1 b b b a _ _ rfl,
      h0 a a b a _ _ h, h0 b b a b _ _ h.symm, one_mul]
    abel
  have hJP : J * P = J := by
    simp only [hP, hJ, sub_mul, mul_add, h1 a b b b _ _ rfl, h1 b a a a _ _ rfl,
      h0 a b a a _ _ h.symm, h0 b a b b _ _ h, mul_one, zero_sub, sub_zero]
    abel
  have hJJ : J * J = -P := by
    simp only [hP, hJ, sub_mul, mul_sub, h1 a b b a _ _ rfl, h1 b a a b _ _ rfl,
      h0 a b a b _ _ h.symm, h0 b a b a _ _ h, hw, hw', sub_zero, zero_sub]
    abel
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, hPP, hPJ, hJP, hJJ, smul_neg]
  module

omit [Fintype α] in
theorem conjTranspose_planeRotation (a b : α) (w : ℂ) (θ : ℝ) :
    (planeRotation a b w θ)ᴴ = planeRotation a b w (-θ) := by
  simp only [planeRotation, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    conjTranspose_sub, conjTranspose_single, star_one, Real.cos_neg, Real.sin_neg, star_sub,
    Complex.star_def, conj_ofReal, conj_conj, ofReal_neg, neg_smul, ← smul_neg, neg_sub]

theorem planeRotation_add {a b : α} (h : a ≠ b) {w : ℂ} (hw : w * conj w = 1) (θ φ : ℝ) :
    planeRotation a b w θ * planeRotation a b w φ = planeRotation a b w (θ + φ) := by
  rw [planeRotation, planeRotation, planeRotation_mul h hw, planeRotation, Real.cos_add,
    Real.sin_add]
  push_cast
  rfl

omit [Fintype α] in
@[simp]
theorem planeRotation_zero (a b : α) (w : ℂ) : planeRotation a b w 0 = 1 := by
  simp [planeRotation]

theorem planeRotation_mem_unitaryGroup {a b : α} (h : a ≠ b) {w : ℂ} (hw : w * conj w = 1)
    (θ : ℝ) : planeRotation a b w θ ∈ unitaryGroup α ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_planeRotation,
    planeRotation_add h hw, add_neg_cancel, planeRotation_zero]

private theorem det_planeRotation_one {a b : α} (h : a ≠ b) (θ : ℝ) :
    (planeRotation a b 1 θ).det = 1 := by
  have h1 : (1 : ℂ) * conj 1 = 1 := by simp
  have ht : (planeRotation a b 1 (θ / 2))ᵀ = planeRotation a b 1 (-(θ / 2)) := by
    simp only [planeRotation, transpose_add, transpose_one, transpose_smul, transpose_sub,
      transpose_single, map_one, Real.cos_neg, Real.sin_neg, ofReal_neg, neg_smul, ← smul_neg,
      neg_sub]
  have hsq : (planeRotation a b 1 (θ / 2)).det * (planeRotation a b 1 (θ / 2)).det = 1 := by
    nth_rw 2 [← det_transpose]
    rw [ht, ← det_mul, planeRotation_add h h1, add_neg_cancel, planeRotation_zero, det_one]
  rw [← add_halves θ, ← planeRotation_add h h1, det_mul, hsq]

theorem planeRotation_mem_specialUnitaryGroup {a b : α} (h : a ≠ b) {w : ℂ}
    (hw : w * conj w = 1) (θ : ℝ) : planeRotation a b w θ ∈ specialUnitaryGroup α ℂ := by
  refine mem_specialUnitaryGroup_iff.2 ⟨planeRotation_mem_unitaryGroup h hw θ, ?_⟩
  have hw' : conj w * w = 1 := by rw [mul_comm, hw]
  set d : α → ℂ := Function.update 1 a w with hd
  have hdd : diagonal d * diagonal (star d) = (1 : Matrix α α ℂ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    rcases eq_or_ne x a with rfl | hx <;> simp [*]
  have hconj : diagonal d * planeRotation a b 1 θ * diagonal (star d)
      = planeRotation a b w θ := by
    have hs : ∀ (i j : α) (c : ℂ), diagonal d * single i j c * diagonal (star d)
        = single i j (d i * c * conj (d j)) := by
      intro i j c
      ext x y
      rw [mul_diagonal, diagonal_mul, single_apply, single_apply]
      split_ifs with hxy
      · rw [← hxy.1, ← hxy.2, Pi.star_apply, Complex.star_def]
      · simp
    have hda : d a = w := by simp [hd]
    have hdb : d b = 1 := by simp [hd, h.symm]
    simp only [planeRotation, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, hs, hdd, hda, hdb, map_one, mul_one,
      one_mul, hw]
  rw [← hconj, det_mul_right_comm, hdd, one_mul, det_planeRotation_one h]

/-! ### A matrix without zero entries -/

/-- **`SU(n)` contains a matrix all of whose entries are nonzero**: a multiple of
`1 + ((i - 1)/n) J`, where all entries of `J` are one. -/
theorem exists_mem_specialUnitaryGroup_forall_ne_zero :
    ∃ V ∈ specialUnitaryGroup α ℂ, ∀ x y, V x y ≠ 0 := by
  cases isEmpty_or_nonempty α
  · exact ⟨1, one_mem _, fun x => isEmptyElim x⟩
  set n := Fintype.card α with hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set J : Matrix α α ℂ := Matrix.of fun _ _ => 1 with hJ
  have hJJ : J * J = (n : ℂ) • J := by
    ext x y
    simp [hJ, Matrix.mul_apply, hn]
  have hJH : Jᴴ = J := by
    ext x y
    simp [hJ]
  set c : ℂ := (I - 1) / n with hc
  have hcc : c + conj c + c * conj c * n = 0 := by
    rw [hc, map_div₀, map_sub, conj_I, map_one, map_natCast]
    field_simp
    linear_combination -I_sq
  set U : Matrix α α ℂ := 1 + c • J with hU
  have hUU : U ∈ unitaryGroup α ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hU, conjTranspose_add, conjTranspose_one,
      conjTranspose_smul, hJH, Complex.star_def]
    calc (1 + c • J) * (1 + conj c • J)
        = 1 + (c + conj c + c * conj c * n) • J := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, hJJ, smul_smul]
          module
      _ = 1 := by rw [hcc, zero_smul, add_zero]
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (conj U.det) (Fintype.card_pos (α := α))
  have hd : ‖U.det‖ = 1 := CStarRing.norm_of_mem_unitary (det_of_mem_unitary hUU)
  have hl1 : ‖l‖ = 1 := by
    have h : ‖l‖ ^ n = 1 := by rw [← norm_pow, hl, RCLike.norm_conj, hd]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg l) Fintype.card_ne_zero).1 h
  have hl2 : l * conj l = 1 := by simp [mul_conj', hl1]
  have hentry : ∀ x y, U x y ≠ 0 := by
    intro x y h
    have h' : (n : ℂ) * U x y = 0 := by rw [h, mul_zero]
    have hval : (n : ℂ) * U x y = (if x = y then (n : ℂ) else 0) + (I - 1) := by
      simp only [hU, hc, hJ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.of_apply, smul_eq_mul, mul_one, mul_add, mul_ite, mul_zero]
      field_simp
    have him := congrArg Complex.im (hval.symm.trans h')
    split_ifs at him <;> simp at him
  refine ⟨l • U, mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩, fun x y => ?_⟩
  · rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, mem_unitaryGroup_iff.1 hUU,
      Complex.star_def, hl2, one_smul]
  · rw [det_smul, ← hn, hl, mul_comm, mul_conj', hd]
    simp
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_ne_zero (norm_ne_zero_iff.1 (by rw [hl1]; exact one_ne_zero)) (hentry x y)

end PhysicsMath.Mathematics

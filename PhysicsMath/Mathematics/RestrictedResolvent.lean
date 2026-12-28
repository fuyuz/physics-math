module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Topology.Instances.Matrix

/-!
# Resolvents of the principal submatrices of a Hermitian matrix

For a matrix `A` indexed by a finite set and a set `S` of indices, the resolvent
`(A_S - z)⁻¹` of the principal submatrix `A_S`, extended by zero outside `S`. It is computed as the
inverse of `restrictedMatrix A S z`, which is `A_S - z` on `S` and the identity outside `S`, so
that all matrices have the same indices.

## Main results
- `isUnit_det_restrictedMatrix`, `finite_setOf_det_restrictedMatrix_eq_zero`: invertibility for
  Hermitian `A`, for non-real `z` and for all but finitely many `z`
- `restrictedResolvent_diag_mul`: the diagonal entry at `x` in terms of the resolvent with `x`
  removed (Schur complement)
- `restrictedResolvent_offDiag`: the other entries of the row of `x`
- `eigenvector_eq_restrictedResolvent`: an eigenvector is determined by its value at one index
- `im_restrictedResolvent_diag`, `norm_restrictedResolvent_comm`

## References
- M. Aizenman, S. Warzel, *Random Operators*, Graduate Studies in Mathematics 168, AMS (2015),
  §5.4 and §11.2
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Complex
open scoped ComplexConjugate

variable {n : Type*} [DecidableEq n] {A B : Matrix n n ℂ} {S : Finset n} {z : ℂ}

/-- `A - z` on the indices in `S`, and the identity on the other indices. -/
def restrictedMatrix (A : Matrix n n ℂ) (S : Finset n) (z : ℂ) : Matrix n n ℂ :=
  Matrix.of fun a b =>
    if a ∈ S ∧ b ∈ S then A a b - (if a = b then z else 0) else if a = b then 1 else 0

theorem restrictedMatrix_congr (h : ∀ a ∈ S, ∀ b ∈ S, A a b = B a b) :
    restrictedMatrix A S z = restrictedMatrix B S z := by
  ext a b
  by_cases hab : a ∈ S ∧ b ∈ S
  · simp only [restrictedMatrix, of_apply, ite_eq_left hab, h a hab.1 b hab.2]
  · simp only [restrictedMatrix, of_apply, ite_eq_right hab]

theorem restrictedMatrix_univ [Fintype n] :
    restrictedMatrix A Finset.univ z = A - z • (1 : Matrix n n ℂ) := by
  ext a b
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : a = b <;> simp [restrictedMatrix, h]

theorem conjTranspose_restrictedMatrix (hA : A.IsHermitian) :
    (restrictedMatrix A S z)ᴴ = restrictedMatrix A S (conj z) := by
  ext a b
  have hab : conj (A b a) = A a b := hA.apply a b
  by_cases h : a ∈ S ∧ b ∈ S
  · by_cases he : a = b
    · subst he
      simp [restrictedMatrix, h.1, hab]
    · simp [restrictedMatrix, h.1, h.2, he, Ne.symm he, hab]
  · have h' : ¬(b ∈ S ∧ a ∈ S) := fun hh => h hh.symm
    by_cases he : a = b
    · subst he
      have ha : a ∉ S := fun ha => h ⟨ha, ha⟩
      simp [restrictedMatrix, ha]
    · simp [restrictedMatrix, h, h', he, Ne.symm he]

variable [Fintype n]

theorem restrictedMatrix_mulVec_of_notMem {a : n} (ha : a ∉ S) (v : n → ℂ) :
    (restrictedMatrix A S z *ᵥ v) a = v a := by
  have h : ∀ b, restrictedMatrix A S z a b = (1 : Matrix n n ℂ) a b := fun b => by
    rw [Matrix.one_apply]
    simp [restrictedMatrix, ha]
  have h' : (restrictedMatrix A S z *ᵥ v) a = ((1 : Matrix n n ℂ) *ᵥ v) a := by
    simp only [mulVec, dotProduct, h]
  rw [h', one_mulVec]

theorem restrictedMatrix_mulVec_of_mem {a : n} (ha : a ∈ S) (v : n → ℂ) :
    (restrictedMatrix A S z *ᵥ v) a = ∑ b ∈ S, A a b * v b - z * v a := by
  have h : ∀ b, restrictedMatrix A S z a b * v b
      = (if b ∈ S then A a b * v b else 0) - (if a = b then z * v b else 0) := by
    intro b
    by_cases hb : b ∈ S
    · by_cases he : a = b <;> simp [restrictedMatrix, ha, hb, he, sub_mul]
    · have he : a ≠ b := fun he => hb (he ▸ ha)
      simp [restrictedMatrix, hb, he]
  simp only [mulVec, dotProduct, h, Finset.sum_sub_distrib, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [DecidableEq n] in
/-- A sum over `S` is a sum over all indices if the terms vanish outside `S`. -/
private theorem sum_eq_sum_of_notMem (f : n → ℂ) (h : ∀ b ∉ S, f b = 0) :
    ∑ b ∈ S, f b = ∑ b, f b :=
  Finset.sum_subset (Finset.subset_univ S) fun b _ hb => h b hb

/-- For Hermitian `A` and non-real `z` the matrix can be inverted. -/
theorem isUnit_det_restrictedMatrix (hA : A.IsHermitian) (hz : z.im ≠ 0) (S : Finset n) :
    IsUnit (restrictedMatrix A S z).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  have hout : ∀ a ∉ S, v a = 0 := fun a ha => by
    rw [← restrictedMatrix_mulVec_of_notMem (A := A) (z := z) ha v, hv, Pi.zero_apply]
  have hin : ∀ a, star v a * (A *ᵥ v) a = z * (normSq (v a) : ℂ) := by
    intro a
    by_cases ha : a ∈ S
    · have h := restrictedMatrix_mulVec_of_mem (A := A) (z := z) ha v
      rw [hv, Pi.zero_apply, sum_eq_sum_of_notMem (fun b => A a b * v b)
        (fun b hb => by rw [hout b hb, mul_zero])] at h
      have h' : (A *ᵥ v) a = z * v a := sub_eq_zero.1 h.symm
      rw [h', Pi.star_apply, normSq_eq_conj_mul_self, starRingEnd_apply]
      ring
    · simp [hout a ha]
  have him := hA.im_star_dotProduct_mulVec_self v
  have hsum : star v ⬝ᵥ (A *ᵥ v) = z * ((∑ a, normSq (v a) : ℝ) : ℂ) := by
    rw [dotProduct, ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => hin a
  rw [hsum, RCLike.im_eq_complex_im, im_mul_ofReal, mul_eq_zero] at him
  have h0 := him.resolve_left hz
  rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ => normSq_nonneg _] at h0
  exact hv0 (funext fun a => normSq_eq_zero.1 (h0 a (Finset.mem_univ a)))

/-- For a Hermitian matrix only finitely many `z` make the determinant vanish. -/
theorem finite_setOf_det_restrictedMatrix_eq_zero (hA : A.IsHermitian) (S : Finset n) :
    {z : ℂ | (restrictedMatrix A S z).det = 0}.Finite := by
  set Q : Matrix n n (Polynomial ℂ) := Matrix.of fun a b =>
    if a ∈ S ∧ b ∈ S then Polynomial.C (A a b) - (if a = b then Polynomial.X else 0)
    else if a = b then 1 else 0 with hQ
  have heval : ∀ z, Q.det.eval z = (restrictedMatrix A S z).det := by
    intro z
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a b
    simp only [hQ, restrictedMatrix, RingHom.mapMatrix_apply, map_apply, of_apply,
      Polynomial.coe_evalRingHom]
    split_ifs <;> simp
  have hne : Q.det ≠ 0 := by
    intro h
    refine (isUnit_det_restrictedMatrix hA (z := I) (by simp) S).ne_zero ?_
    rw [← heval, h, Polynomial.eval_zero]
  exact (Polynomial.finite_setOfPred_isRoot hne).subset fun z hz => by
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, heval]
    exact hz

/-- The matrix element of `(A_S - z)⁻¹`, and zero if one of the two indices is not in `S`.
If `A_S - z` cannot be inverted, its value has no meaning (it is zero). -/
noncomputable def restrictedResolvent (A : Matrix n n ℂ) (S : Finset n) (z : ℂ) (x y : n) : ℂ :=
  if x ∈ S ∧ y ∈ S then (restrictedMatrix A S z)⁻¹ x y else 0

theorem restrictedResolvent_of_mem {x y : n} (hx : x ∈ S) (hy : y ∈ S) :
    restrictedResolvent A S z x y = (restrictedMatrix A S z)⁻¹ x y :=
  ite_eq_left ⟨hx, hy⟩

theorem restrictedResolvent_eq_zero_left {x y : n} (hx : x ∉ S) :
    restrictedResolvent A S z x y = 0 :=
  ite_eq_right fun h => hx h.1

theorem restrictedResolvent_eq_zero_right {x y : n} (hy : y ∉ S) :
    restrictedResolvent A S z x y = 0 :=
  ite_eq_right fun h => hy h.2

theorem restrictedResolvent_congr (h : ∀ a ∈ S, ∀ b ∈ S, A a b = B a b) (x y : n) :
    restrictedResolvent A S z x y = restrictedResolvent B S z x y := by
  rw [restrictedResolvent, restrictedResolvent, restrictedMatrix_congr h]

/-- A solution of `M v = w` is `M⁻¹ w`; on `S` only the values of `w` on `S` enter. -/
theorem apply_eq_sum_restrictedResolvent (h : IsUnit (restrictedMatrix A S z).det)
    {v w : n → ℂ} (hv : restrictedMatrix A S z *ᵥ v = w) (hw : ∀ a ∉ S, w a = 0) {u : n}
    (hu : u ∈ S) : v u = ∑ a, restrictedResolvent A S z u a * w a := by
  have hsol : v = (restrictedMatrix A S z)⁻¹ *ᵥ w := by
    rw [← hv, mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec]
  rw [hsol, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ S
  · rw [restrictedResolvent_of_mem hu ha]
  · rw [hw a ha, mul_zero, mul_zero]

/-- The column of `y` of the resolvent solves `M v = δ_y`. -/
private theorem restrictedMatrix_mulVec_inv (h : IsUnit (restrictedMatrix A S z).det) (y : n) :
    restrictedMatrix A S z *ᵥ (fun b => (restrictedMatrix A S z)⁻¹ b y) = Pi.single y 1 := by
  have hcol : (fun b => (restrictedMatrix A S z)⁻¹ b y)
      = (restrictedMatrix A S z)⁻¹ *ᵥ Pi.single y 1 := by
    rw [mulVec_single_one]
    rfl
  rw [hcol, mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]

/-- The column of `y ∈ S` of the resolvent vanishes outside `S`. -/
private theorem inv_apply_eq_zero (h : IsUnit (restrictedMatrix A S z).det) {y b : n}
    (hy : y ∈ S) (hb : b ∉ S) : (restrictedMatrix A S z)⁻¹ b y = 0 := by
  have h1 := congrFun (restrictedMatrix_mulVec_inv h y) b
  rw [restrictedMatrix_mulVec_of_notMem hb] at h1
  rw [h1, Pi.single_eq_of_ne fun e : b = y => hb (e ▸ hy)]

private theorem resolvent_removal_identity {x y : n} (hx : x ∈ S) (hy : y ∈ S)
    (h : IsUnit (restrictedMatrix A S z).det)
    (h' : IsUnit (restrictedMatrix A (S.erase x) z).det) :
    restrictedResolvent A S z x y
        * (A x x - z - ∑ u, ∑ w, A x u * restrictedResolvent A (S.erase x) z u w * A w x)
      + ∑ u, A x u * restrictedResolvent A (S.erase x) z u y = if x = y then 1 else 0 := by
  set N : n → ℂ := fun b => (restrictedMatrix A S z)⁻¹ b y with hN
  set G' := restrictedResolvent A (S.erase x) z with hG'
  have hMN := restrictedMatrix_mulVec_inv h y
  have hout : ∀ b ∉ S, N b = 0 := fun b hb => inv_apply_eq_zero h hy hb
  set g' : n → ℂ := Function.update N x 0 with hg'
  have hsplit : ∀ a, ∑ b ∈ S.erase x, A a b * g' b = ∑ b ∈ S, A a b * N b - A a x * N x := by
    intro a
    rw [← Finset.sum_erase_add S _ hx, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun b hb => by
      rw [hg', Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  have hrow : ∀ a ∈ S, ∑ b ∈ S, A a b * N b - z * N a = if a = y then 1 else 0 := by
    intro a ha
    rw [← restrictedMatrix_mulVec_of_mem ha N, hN, hMN, Pi.single_apply]
  set w : n → ℂ := fun a =>
    if a ∈ S.erase x then (if a = y then 1 else 0) - A a x * N x else 0 with hw
  have hMg : restrictedMatrix A (S.erase x) z *ᵥ g' = w := by
    funext a
    by_cases ha : a ∈ S.erase x
    · have hax := Finset.ne_of_mem_erase ha
      have haS := Finset.mem_of_mem_erase ha
      have hg'a : g' a = N a := by rw [hg', Function.update_of_ne hax]
      rw [restrictedMatrix_mulVec_of_mem ha, hsplit, hg'a]
      simp only [hw, ite_eq_left ha]
      rw [← hrow a haS]
      ring
    · rw [restrictedMatrix_mulVec_of_notMem ha]
      simp only [hw, ite_eq_right ha]
      by_cases hax : a = x
      · rw [hax, hg', Function.update_self]
      · rw [hg', Function.update_of_ne hax]
        exact hout a fun haS => ha (Finset.mem_erase.2 ⟨hax, haS⟩)
  have hg'u : ∀ u, g' u = G' u y - (∑ a, G' u a * A a x) * N x := by
    intro u
    by_cases hu : u ∈ S.erase x
    · rw [apply_eq_sum_restrictedResolvent h' hMg (fun a ha => ite_eq_right ha) hu, ← hG']
      have hterm : ∀ a, G' u a * w a
          = G' u a * (if a = y then 1 else 0) - G' u a * A a x * N x := by
        intro a
        by_cases ha : a ∈ S.erase x
        · simp only [hw, ite_eq_left ha]
          ring
        · rw [hG', restrictedResolvent_eq_zero_right ha]
          ring
      simp only [hterm, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
    · have h0 : ∀ a, G' u a = 0 := fun a => restrictedResolvent_eq_zero_left hu
      have hg0 : g' u = 0 := by
        by_cases hux : u = x
        · rw [hux, hg', Function.update_self]
        · rw [hg', Function.update_of_ne hux]
          exact hout u fun huS => hu (Finset.mem_erase.2 ⟨hux, huS⟩)
      simp [hg0, h0]
  have hx' : ∑ b, A x b * g' b = ∑ b ∈ S, A x b * N b - A x x * N x := by
    rw [← hsplit]
    refine (sum_eq_sum_of_notMem (fun b => A x b * g' b) fun b hb => ?_).symm
    by_cases hbx : b = x
    · rw [hbx, hg', Function.update_self, mul_zero]
    · rw [hg', Function.update_of_ne hbx,
        hout b fun hbS => hb (Finset.mem_erase.2 ⟨hbx, hbS⟩), mul_zero]
  have hexp : ∑ b, A x b * g' b
      = ∑ u, A x u * G' u y - (∑ u, ∑ a, A x u * G' u a * A a x) * N x := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hg'u, mul_sub, ← mul_assoc, Finset.mul_sum]
    simp only [mul_assoc]
  have hNx : (restrictedMatrix A S z)⁻¹ x y = N x := by rw [hN]
  rw [restrictedResolvent_of_mem hx hy, hNx]
  rw [← hrow x hx]
  linear_combination hx' - hexp

/-- **Removing an index, diagonal entry** (Schur complement): `G_S(x, x)` is the reciprocal of
`A x x - z - ∑_{u,w} A x u G_{S∖x}(u, w) A w x`. -/
theorem restrictedResolvent_diag_mul {x : n} (hx : x ∈ S)
    (h : IsUnit (restrictedMatrix A S z).det)
    (h' : IsUnit (restrictedMatrix A (S.erase x) z).det) :
    restrictedResolvent A S z x x
      * (A x x - z - ∑ u, ∑ w, A x u * restrictedResolvent A (S.erase x) z u w * A w x) = 1 := by
  have h1 := resolvent_removal_identity hx hx h h'
  simpa [restrictedResolvent_eq_zero_right (Finset.notMem_erase x S)] using h1

/-- **Removing an index, the other entries**:
`G_S(x, y) = -G_S(x, x) ∑_u A x u G_{S∖x}(u, y)` for `y ≠ x`. -/
theorem restrictedResolvent_offDiag {x y : n} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (h : IsUnit (restrictedMatrix A S z).det)
    (h' : IsUnit (restrictedMatrix A (S.erase x) z).det) :
    restrictedResolvent A S z x y
      = -(restrictedResolvent A S z x x
          * ∑ u, A x u * restrictedResolvent A (S.erase x) z u y) := by
  have h1 := resolvent_removal_identity hx hy h h'
  rw [ite_eq_right hxy] at h1
  have h2 := restrictedResolvent_diag_mul hx h h'
  linear_combination restrictedResolvent A S z x x * h1
    - restrictedResolvent A S z x y * h2

/-- **An eigenvector is determined by its value at `x`**: if `E` is not an eigenvalue of the matrix
with `x` removed, `ψ y = -ψ x ∑_u G_{x removed}(y, u; E) A u x` for `y ≠ x`. -/
theorem eigenvector_eq_restrictedResolvent {ψ : n → ℂ} {E : ℂ} (hψ : A *ᵥ ψ = E • ψ)
    {x y : n} (hxy : y ≠ x) (h : IsUnit (restrictedMatrix A (Finset.univ.erase x) E).det) :
    ψ y = -(ψ x * ∑ u, restrictedResolvent A (Finset.univ.erase x) E y u * A u x) := by
  set S := Finset.univ.erase x with hS
  set v : n → ℂ := Function.update ψ x 0 with hv
  set w : n → ℂ := fun a => if a ∈ S then -(A a x * ψ x) else 0 with hw
  have hmem : ∀ a, a ∈ S ↔ a ≠ x := fun a => by simp [hS]
  have hMv : restrictedMatrix A S E *ᵥ v = w := by
    funext a
    by_cases ha : a ∈ S
    · have hax := (hmem a).1 ha
      have hsum : ∑ b ∈ S, A a b * v b = (A *ᵥ ψ) a - A a x * ψ x := by
        rw [mulVec, dotProduct, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ x),
          add_sub_cancel_right]
        exact Finset.sum_congr rfl fun b hb => by
          rw [hv, Function.update_of_ne (Finset.ne_of_mem_erase hb)]
      rw [restrictedMatrix_mulVec_of_mem ha, hsum, hψ]
      simp only [hw, ite_eq_left ha, hv, Function.update_of_ne hax, Pi.smul_apply, smul_eq_mul]
      ring
    · have hax : a = x := not_not.1 (mt (hmem a).2 ha)
      rw [restrictedMatrix_mulVec_of_notMem ha]
      simp only [hw, ite_eq_right ha]
      rw [hax, hv, Function.update_self]
  have h1 := apply_eq_sum_restrictedResolvent h hMv (fun a ha => ite_eq_right ha) ((hmem y).2 hxy)
  rw [hv, Function.update_of_ne hxy] at h1
  rw [h1, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ S
  · simp only [hw, ite_eq_left ha]
    ring
  · rw [restrictedResolvent_eq_zero_right ha]
    ring

/-- The diagonal entries of the resolvent map the upper half plane into itself:
`Im G(y, y) = Im z ‖G(·, y)‖²`, so it has the sign of `Im z`. -/
theorem im_restrictedResolvent_diag (hA : A.IsHermitian) (hz : 0 < z.im) {y : n} (hy : y ∈ S) :
    0 < (restrictedResolvent A S z y y).im := by
  have h := isUnit_det_restrictedMatrix hA hz.ne' S
  set v : n → ℂ := fun b => (restrictedMatrix A S z)⁻¹ b y with hv
  have hMv := restrictedMatrix_mulVec_inv h y
  have hout : ∀ b ∉ S, v b = 0 := fun b hb => inv_apply_eq_zero h hy hb
  have hv0 : v ≠ 0 := by
    intro h0
    have h1 := congrFun hMv y
    rw [← hv, h0, mulVec_zero, Pi.zero_apply, Pi.single_eq_same] at h1
    exact zero_ne_one h1
  have hin : ∀ a, star v a * (A *ᵥ v) a
      = z * (normSq (v a) : ℂ) + if a = y then conj (v a) else 0 := by
    intro a
    by_cases ha : a ∈ S
    · have h1 := restrictedMatrix_mulVec_of_mem (A := A) (z := z) ha v
      rw [hv, hMv, ← hv, sum_eq_sum_of_notMem (fun b => A a b * v b)
        (fun b hb => by rw [hout b hb, mul_zero]), Pi.single_apply] at h1
      have h' : (A *ᵥ v) a = z * v a + if a = y then 1 else 0 := by
        rw [h1]
        exact (add_sub_cancel _ _).symm
      rw [h', Pi.star_apply, normSq_eq_conj_mul_self, starRingEnd_apply, mul_add, mul_ite,
        mul_one, mul_zero]
      ring_nf
    · have hay : a ≠ y := fun e => ha (e ▸ hy)
      simp [hout a ha, hay]
  have him := hA.im_star_dotProduct_mulVec_self v
  have hsum : star v ⬝ᵥ (A *ᵥ v) = z * ((∑ a, normSq (v a) : ℝ) : ℂ) + conj (v y) := by
    rw [dotProduct, ofReal_sum, Finset.mul_sum]
    simp only [hin, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsum, RCLike.im_eq_complex_im, add_im, im_mul_ofReal, conj_im] at him
  have hpos : 0 < ∑ a, normSq (v a) := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hv0
    exact Finset.sum_pos' (fun b _ => normSq_nonneg _)
      ⟨a, Finset.mem_univ a, normSq_pos.2 ha⟩
  have hvy : (restrictedResolvent A S z y y) = v y := restrictedResolvent_of_mem hy hy
  rw [hvy, ← show z.im * ∑ a, normSq (v a) = (v y).im by linarith]
  exact mul_pos hz hpos

theorem conj_restrictedResolvent (hA : A.IsHermitian) (x y : n) :
    conj (restrictedResolvent A S z x y) = restrictedResolvent A S (conj z) y x := by
  by_cases h : x ∈ S ∧ y ∈ S
  · rw [restrictedResolvent_of_mem h.1 h.2, restrictedResolvent_of_mem h.2 h.1,
      ← conjTranspose_restrictedMatrix hA, ← conjTranspose_nonsing_inv, conjTranspose_apply,
      starRingEnd_apply]
  · rw [restrictedResolvent, restrictedResolvent, ite_eq_right h,
      ite_eq_right fun h' => h h'.symm, map_zero]

/-- `|G(x, y; z)| = |G(y, x; z̄)|`. -/
theorem norm_restrictedResolvent_comm (hA : A.IsHermitian) (x y : n) :
    ‖restrictedResolvent A S z x y‖ = ‖restrictedResolvent A S (conj z) y x‖ := by
  rw [← conj_restrictedResolvent hA, RCLike.norm_conj]

/-! ### Dependence on parameters -/

section Parameters

variable {X : Type*} {M : X → Matrix n n ℂ} {w : X → ℂ}

omit [Fintype n] in
theorem continuous_restrictedMatrix [TopologicalSpace X] (hM : Continuous M) (hw : Continuous w)
    (S : Finset n) : Continuous fun p => restrictedMatrix (M p) S (w p) := by
  refine continuous_matrix fun a b => ?_
  simp only [restrictedMatrix, of_apply]
  split_ifs
  · exact (hM.matrix_elem a b).sub hw
  · exact (hM.matrix_elem a b).sub continuous_const
  · exact continuous_const
  · exact continuous_const

/-- The entries of the resolvent are continuous where the matrix can be inverted. -/
theorem continuousAt_restrictedResolvent [TopologicalSpace X] (hM : Continuous M)
    (hw : Continuous w) (S : Finset n) (x y : n) {p : X}
    (hp : (restrictedMatrix (M p) S (w p)).det ≠ 0) :
    ContinuousAt (fun p => restrictedResolvent (M p) S (w p) x y) p := by
  have hR := continuous_restrictedMatrix hM hw S
  unfold restrictedResolvent
  split_ifs
  · simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact (hR.matrix_det.continuousAt.inv₀ hp).mul
      (hR.matrix_adjugate.matrix_elem x y).continuousAt
  · exact continuousAt_const

theorem measurable_restrictedResolvent [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (hM : Continuous M) (hw : Continuous w) (S : Finset n) (x y : n) :
    Measurable fun p => restrictedResolvent (M p) S (w p) x y := by
  have hR := continuous_restrictedMatrix hM hw S
  unfold restrictedResolvent
  split_ifs
  · simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact hR.matrix_det.measurable.inv.mul (hR.matrix_adjugate.matrix_elem x y).measurable
  · exact measurable_const

end Parameters

end PhysicsMath.Mathematics

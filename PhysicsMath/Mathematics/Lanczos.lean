module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Lanczos: a symmetric operator with a cyclic vector is a chain

Let `A` be a symmetric operator on a real inner product space of dimension `n` and `v` a cyclic
vector: the vectors `v, A v, …, A^{n-1} v` are linearly independent. Then there is an orthonormal
basis with first vector `v / |v|` in which the matrix of `A` is tridiagonal with positive entries
next to the diagonal. The basis is the Gram–Schmidt orthonormalization of the `A^k v`.

## Main results
- `exists_orthonormalBasis_tridiagonal`

## References
- C. Lanczos, *An iteration method for the solution of the eigenvalue problem of linear differential
  and integral operators*, J. Res. Natl. Bur. Stand. 45, 255 (1950)
-/

@[expose] public section

open InnerProductSpace Finset Module
open scoped InnerProductSpace

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

section GramSchmidt

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- The `j`-th vector of Gram–Schmidt is orthogonal to the span of the earlier ones. -/
private theorem inner_gramSchmidtNormed_of_mem_span_Iio (f : ι → E) (j : ι) {x : E}
    (hx : x ∈ Submodule.span ℝ (f '' Set.Iio j)) : ⟪gramSchmidtNormed ℝ f j, x⟫_ℝ = 0 := by
  rw [← span_gramSchmidt_Iio ℝ f j] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    rw [gramSchmidtNormed, real_inner_smul_left, gramSchmidt_orthogonal ℝ f (ne_of_gt hi),
      mul_zero]
  | zero => exact inner_zero_right _
  | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
  | smul c y _ hy => rw [real_inner_smul_right, hy, mul_zero]

/-- It has a positive coefficient of the `j`-th vector it was made of. -/
private theorem inner_gramSchmidtNormed_self_pos {f : ι → E} (hf : LinearIndependent ℝ f)
    (j : ι) : 0 < ⟪gramSchmidtNormed ℝ f j, f j⟫_ℝ := by
  have h2 : f j - gramSchmidt ℝ f j ∈ Submodule.span ℝ (f '' Set.Iio j) := by
    rw [← span_gramSchmidt_Iio ℝ f j, gramSchmidt_def ℝ f j, sub_sub_cancel]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [Submodule.starProjection_singleton]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, mem_Iio.1 hi, rfl⟩)
  have h3 := inner_gramSchmidtNormed_of_mem_span_Iio f j h2
  rw [inner_sub_right, sub_eq_zero] at h3
  have hpos : 0 < ‖gramSchmidt ℝ f j‖ := norm_pos_iff.2 (gramSchmidt_ne_zero j hf)
  rw [h3, gramSchmidtNormed, RCLike.ofReal_real_eq_id, id_eq, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  exact mul_pos (inv_pos.2 hpos) (pow_pos hpos 2)

end GramSchmidt

/-- **Tridiagonal form of a symmetric operator with a cyclic vector.** -/
theorem exists_orthonormalBasis_tridiagonal [FiniteDimensional ℝ E] (hn : finrank ℝ E = n)
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) {v : E}
    (hv : LinearIndependent ℝ fun k : Fin n => (A ^ k.val) v) :
    ∃ e : OrthonormalBasis (Fin n) ℝ E,
      (∀ h : 0 < n, e ⟨0, h⟩ = ‖v‖⁻¹ • v)
      ∧ (∀ i j : Fin n, i.val + 1 < j.val → ⟪e j, A (e i)⟫_ℝ = 0 ∧ ⟪e i, A (e j)⟫_ℝ = 0)
      ∧ ∀ i j : Fin n, j.val = i.val + 1 → 0 < ⟪e j, A (e i)⟫_ℝ := by
  set f : Fin n → E := fun k => (A ^ k.val) v with hf
  have hcard : finrank ℝ E = Fintype.card (Fin n) := by rw [hn, Fintype.card_fin]
  set e := gramSchmidtOrthonormalBasis hcard f with he
  have hne : ∀ k, gramSchmidtNormed ℝ f k ≠ 0 := fun k h => by
    have h1 := gramSchmidtNormed_unit_length (𝕜 := ℝ) k hv
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  have hek : ∀ k, e k = gramSchmidtNormed ℝ f k := fun k =>
    gramSchmidtOrthonormalBasis_apply hcard (hne k)
  have hfk : ∀ (k : Fin n) (h : k.val + 1 < n), A (f k) = f ⟨k.val + 1, h⟩ := fun k h => by
    rw [hf]
    dsimp only
    rw [pow_succ', mul_apply_eq_comp]
  -- `e k` lies in the span of the first `k + 1` vectors, and `e j` is orthogonal to those below `j`
  have hspan : ∀ k, e k ∈ Submodule.span ℝ (f '' Set.Iic k) := fun k => by
    rw [hek, ← span_gramSchmidt_Iic ℝ f k]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Set.self_mem_Iic, rfl⟩)
  have horth : ∀ (j : Fin n) (x : E), x ∈ Submodule.span ℝ (f '' Set.Iio j) → ⟪e j, x⟫_ℝ = 0 :=
    fun j x hx => by
      rw [hek]
      exact inner_gramSchmidtNormed_of_mem_span_Iio f j hx
  have hA_span : ∀ (i : Fin n) (h : i.val + 1 < n) (x : E), x ∈ Submodule.span ℝ (f '' Set.Iic i) →
      A x ∈ Submodule.span ℝ (f '' Set.Iic ⟨i.val + 1, h⟩) := by
    intro i h x hx
    refine (Submodule.span_le (p := (Submodule.span ℝ (f '' Set.Iic ⟨i.val + 1, h⟩)).comap A)).2
      ?_ hx
    rintro _ ⟨k, hk, rfl⟩
    have hk' : k.val ≤ i.val := hk
    rw [SetLike.mem_coe, Submodule.mem_comap, hfk k (by omega)]
    exact Submodule.subset_span ⟨_, Nat.succ_le_succ hk', rfl⟩
  have hfar : ∀ i j : Fin n, i.val + 1 < j.val → ⟪e j, A (e i)⟫_ℝ = 0 := by
    intro i j h
    have hi : i.val + 1 < n := h.trans j.2
    refine horth j _ (Submodule.span_mono (Set.image_mono ?_) (hA_span i hi _ (hspan i)))
    intro k hk
    exact lt_of_le_of_lt hk h
  refine ⟨e, fun h => ?_, fun i j h => ⟨hfar i j h, ?_⟩, fun i j h => ?_⟩
  · have h0 : gramSchmidt ℝ f ⟨0, h⟩ = v := by
      have hIio : (Iio ⟨0, h⟩ : Finset (Fin n)) = ∅ := by
        refine eq_empty_of_forall_notMem fun i hi => ?_
        have h' : i < ⟨0, h⟩ := mem_Iio.1 hi
        exact Nat.not_lt_zero _ h'
      rw [gramSchmidt_def, hIio, sum_empty, sub_zero, hf]
      simp
    rw [hek, gramSchmidtNormed, h0, RCLike.ofReal_real_eq_id, id_eq]
  · rw [← hA, real_inner_comm]
    exact hfar i j h
  · have hi : i.val + 1 < n := h ▸ j.2
    have hj : j = ⟨i.val + 1, hi⟩ := Fin.ext h
    -- `e i` is a positive multiple of `f i` plus earlier vectors
    have h1 : gramSchmidt ℝ f i ≠ 0 := gramSchmidt_ne_zero i hv
    have hr : e i - ‖gramSchmidt ℝ f i‖⁻¹ • f i ∈ Submodule.span ℝ (f '' Set.Iio i) := by
      have h2 : gramSchmidt ℝ f i - f i ∈ Submodule.span ℝ (f '' Set.Iio i) := by
        rw [← span_gramSchmidt_Iio ℝ f i, gramSchmidt_def ℝ f i, sub_sub_cancel_left]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk => ?_)
        rw [Submodule.starProjection_singleton]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, mem_Iio.1 hk, rfl⟩)
      rw [hek, gramSchmidtNormed, RCLike.ofReal_real_eq_id, id_eq, ← smul_sub]
      exact Submodule.smul_mem _ _ h2
    have hr' : ⟪e j, A (e i - ‖gramSchmidt ℝ f i‖⁻¹ • f i)⟫_ℝ = 0 := by
      have hle : Submodule.span ℝ (f '' Set.Iio i)
          ≤ (Submodule.span ℝ (f '' Set.Iio j)).comap A := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨k, hk, rfl⟩
        have hk' : k.val < i.val := hk
        rw [SetLike.mem_coe, Submodule.mem_comap, hfk k (by omega)]
        refine Submodule.subset_span ⟨_, ?_, rfl⟩
        show k.val + 1 < j.val
        omega
      exact horth j _ (hle hr)
    rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right, sub_eq_zero, hfk i hi, ← hj]
      at hr'
    rw [hr']
    refine mul_pos (inv_pos.2 (norm_pos_iff.2 h1)) ?_
    rw [hek]
    exact inner_gramSchmidtNormed_self_pos hv j

end PhysicsMath.Mathematics

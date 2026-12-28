module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PhysicsMath.SpaceTime.Minkowski.Basic

/-!
# The two vectors transverse to a null vector

For a null vector `k` of Minkowski space and two orthonormal spacelike vectors `ε₁`, `ε₂`
orthogonal to it, the orthogonal complement of `k` is spanned by `k`, `ε₁`, `ε₂`. Hence a linear
form `A` with `A k = 0` satisfies `|A ε₁|² + |A ε₂|² = -∑ η_μμ |A e_μ|²`: the sum over the two
transverse vectors may be replaced by `-η_μν`. Pure linear algebra; nothing is assumed about
nature.

## Main results
- `sum_sq_transverse`: the identity
- `exists_transverse`: such vectors, without time component, exist
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Complex PhysicsMath.SpaceTime.Minkowski
open scoped RealInnerProductSpace

variable {k ε₁ ε₂ : FourVector}

/-- The real form of the identity: `(a·ε₁)² + (a·ε₂)² = -a·a` if `a·k = 0`. -/
private theorem sq_add_sq_transverse (hk : k ≠ 0) (hkk : minkowski k k = 0)
    (h11 : minkowski ε₁ ε₁ = -1) (h22 : minkowski ε₂ ε₂ = -1) (h12 : minkowski ε₁ ε₂ = 0)
    (h1 : minkowski ε₁ k = 0) (h2 : minkowski ε₂ k = 0) {a : FourVector}
    (ha : minkowski k a = 0) :
    minkowski a ε₁ ^ 2 + minkowski a ε₂ ^ 2 = -minkowski a a := by
  have h21 : minkowski ε₂ ε₁ = 0 := by rw [minkowski_comm, h12]
  have h1' : minkowski k ε₁ = 0 := by rw [minkowski_comm, h1]
  have h2' : minkowski k ε₂ = 0 := by rw [minkowski_comm, h2]
  have hli : LinearIndependent ℝ ![k, ε₁, ε₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have e1 := congrArg (minkowski ε₁) hg
    have e2 := congrArg (minkowski ε₂) hg
    simp only [map_add, map_smul, map_zero, h1, h2, h11, h12, h21, h22, smul_eq_mul, mul_zero,
      mul_neg, mul_one, zero_add, add_zero, neg_eq_zero] at e1 e2
    rw [e1, e2, zero_smul, zero_smul, add_zero, add_zero] at hg
    have e0 : g 0 = 0 := (smul_eq_zero.1 hg).resolve_right hk
    intro i
    fin_cases i
    exacts [e0, e1, e2]
  have hker : Module.finrank ℝ (LinearMap.ker (minkowski k)) = 3 := by
    have h0 : minkowski k ≠ 0 := by
      intro h
      refine hk (funext fun μ => ?_)
      have := LinearMap.congr_fun h (Pi.single μ 1)
      rw [minkowski_eq_sum, Finset.sum_eq_single μ (fun ν _ hν => by
        rw [Pi.single_eq_of_ne hν, mul_zero]) (by simp), Pi.single_eq_same, mul_one] at this
      have hm : metricSign μ ≠ 0 := by fin_cases μ <;> simp [metricSign]
      exact (mul_eq_zero.1 this).resolve_left hm
    have := Module.Dual.finrank_ker_add_one_of_ne_zero h0
    rw [Module.finrank_fin_fun] at this
    exact Nat.add_right_cancel this
  have hspan : Submodule.span ℝ (Set.range ![k, ε₁, ε₂]) = LinearMap.ker (minkowski k) := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      exacts [hkk, h1', h2']
    · rw [finrank_span_eq_card hli, Fintype.card_fin, hker]
  have hmem : a ∈ Submodule.span ℝ (Set.range ![k, ε₁, ε₂]) := by
    rw [hspan]
    exact ha
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  rw [Fin.sum_univ_three] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  subst hc
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hkk, h1, h2, h1', h2',
    h11, h12, h21, h22, smul_eq_mul]
  ring

/-- **The sum over the two transverse vectors**: for a linear form with `A k = 0`,
`|A ε₁|² + |A ε₂|² = -∑ η_μμ |A e_μ|²`. -/
theorem sum_sq_transverse (hk : k ≠ 0) (hkk : minkowski k k = 0) (h11 : minkowski ε₁ ε₁ = -1)
    (h22 : minkowski ε₂ ε₂ = -1) (h12 : minkowski ε₁ ε₂ = 0) (h1 : minkowski ε₁ k = 0)
    (h2 : minkowski ε₂ k = 0) (A : FourVector →ₗ[ℝ] ℂ) (hA : A k = 0) :
    normSq (A ε₁) + normSq (A ε₂) = -∑ μ, metricSign μ * normSq (A (Pi.single μ 1)) := by
  have hm : ∀ μ, metricSign μ * metricSign μ = 1 := fun μ => by
    fin_cases μ <;> simp [metricSign]
  -- a real linear form is the product with a four-vector
  have key : ∀ B : FourVector →ₗ[ℝ] ℝ, B k = 0 →
      B ε₁ ^ 2 + B ε₂ ^ 2 = -∑ μ, metricSign μ * B (Pi.single μ 1) ^ 2 := by
    intro B hB
    set a : FourVector := fun μ => metricSign μ * B (Pi.single μ 1) with ha
    have hrep : ∀ x, minkowski a x = B x := by
      intro x
      conv_rhs => rw [pi_eq_sum_univ' x]
      rw [minkowski_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_smul, smul_eq_mul, ha]
      linear_combination (B (Pi.single μ 1) * x μ) * hm μ
    have haa : minkowski a a = ∑ μ, metricSign μ * B (Pi.single μ 1) ^ 2 := by
      rw [minkowski_eq_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [ha]
      linear_combination (metricSign μ * B (Pi.single μ 1) ^ 2) * hm μ
    rw [← hrep, ← hrep, ← haa]
    exact sq_add_sq_transverse hk hkk h11 h22 h12 h1 h2 (by rw [minkowski_comm, hrep, hB])
  have hre := key (reLm ∘ₗ A) (by simp [hA])
  have him := key (imLm ∘ₗ A) (by simp [hA])
  simp only [LinearMap.comp_apply, reLm_coe, imLm_coe] at hre him
  simp only [normSq_apply, ← sq, mul_add, Finset.sum_add_distrib]
  linear_combination hre + him

/-- **Transverse vectors exist**: for a null vector `k ≠ 0` there are two orthonormal spacelike
vectors without time component that are orthogonal to it. -/
theorem exists_transverse (hk : k ≠ 0) (hkk : minkowski k k = 0) :
    ∃ ε₁ ε₂ : FourVector, ε₁ 0 = 0 ∧ ε₂ 0 = 0 ∧ minkowski ε₁ ε₁ = -1 ∧
      minkowski ε₂ ε₂ = -1 ∧ minkowski ε₁ ε₂ = 0 ∧ minkowski ε₁ k = 0 ∧
      minkowski ε₂ k = 0 := by
  set v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![k 1, k 2, k 3] with hv
  have hv0 : v ≠ 0 := by
    intro h
    have h' : ∀ i : Fin 3, ![k 1, k 2, k 3] i = 0 := fun i => by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) h
      simpa [hv] using this
    have e1 : k 1 = 0 := h' 0
    have e2 : k 2 = 0 := h' 1
    have e3 : k 3 = 0 := h' 2
    rw [minkowski_apply, e1, e2, e3, mul_zero, sub_zero, sub_zero, sub_zero] at hkk
    refine hk (funext fun μ => ?_)
    fin_cases μ
    exacts [mul_self_eq_zero.1 hkk, e1, e2, e3]
  have hdim : Module.finrank ℝ (ℝ ∙ v)ᗮ = 2 := by
    have h := (ℝ ∙ v).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hv0, finrank_euclideanSpace_fin] at h
    lia
  set b := (stdOrthonormalBasis ℝ (ℝ ∙ v)ᗮ).reindex (finCongr hdim)
  set lift : EuclideanSpace ℝ (Fin 3) → FourVector := fun x => ![0, x 0, x 1, x 2] with hlift
  have hmink : ∀ x y, minkowski (lift x) (lift y) = -⟪x, y⟫ := by
    intro x y
    rw [minkowski_apply, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [hlift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, conj_trivial]
    ring
  have hon : ∀ i j, ⟪(b i : EuclideanSpace ℝ (Fin 3)), b j⟫ = if i = j then 1 else 0 :=
    fun i j => by
      rw [← Submodule.coe_inner]
      exact orthonormal_iff_ite.1 b.orthonormal i j
  have htr : ∀ i, minkowski (lift (b i)) k = 0 := by
    intro i
    have h := Submodule.mem_orthogonal_singleton_iff_inner_left.1 (b i).2
    rw [PiLp.inner_apply, Fin.sum_univ_three] at h
    simp only [hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, conj_trivial] at h
    rw [minkowski_apply]
    simp only [hlift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -h
  refine ⟨lift (b 0), lift (b 1), rfl, rfl, ?_, ?_, ?_, htr 0, htr 1⟩
  · rw [hmink, hon, ite_eq_left rfl]
  · rw [hmink, hon, ite_eq_left rfl]
  · rw [hmink, hon, ite_eq_right (by decide), neg_zero]

end PhysicsMath.Mathematics

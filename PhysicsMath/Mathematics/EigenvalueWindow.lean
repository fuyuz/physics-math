module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Locating and counting eigenvalues with trial states

Let `T` have an orthonormal basis of eigenvectors `b i` with real eigenvalues `μ i`. A trial
state with a small residual shows that there is an eigenvalue nearby; a subspace on which `T` is
small, or large on its complement, bounds the number of small eigenvalues from below or above.
These are the facts behind perturbation theory of a degenerate level. No physical assumption is
used.

## Main results
- `exists_abs_eigenvalue_sub_le`
- `finrank_le_card_eigenvalue_le`
- `card_eigenvalue_lt_le_finrank`
- `exists_inverse_orthogonal_ker`: the gap of a symmetric operator
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Finset Module

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T : E →ₗ[ℂ] E} {b : OrthonormalBasis ι ℂ E} {μ : ι → ℝ}

private theorem sq_norm_sub_smul (h : ∀ i, T (b i) = (μ i : ℂ) • b i) (c : ℝ) (x : E) :
    ‖T x - (c : ℂ) • x‖ ^ 2 = ∑ i, (μ i - c) ^ 2 * ‖b.repr x i‖ ^ 2 := by
  have e : T x - (c : ℂ) • x = ∑ i, (((μ i - c : ℝ) : ℂ) * b.repr x i) • b i := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum, smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, h, smul_smul, smul_smul, ← sub_smul]
    congr 1
    push_cast
    ring
  rw [e, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun j _ => ?_
  have : b.repr (∑ i, (((μ i - c : ℝ) : ℂ) * b.repr x i) • b i) j
      = ((μ j - c : ℝ) : ℂ) * b.repr x j := by
    classical
    rw [b.repr_apply_apply]
    exact b.orthonormal.inner_right_fintype _ j
  rw [this, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem sq_norm_apply (h : ∀ i, T (b i) = (μ i : ℂ) • b i) (x : E) :
    ‖T x‖ ^ 2 = ∑ i, μ i ^ 2 * ‖b.repr x i‖ ^ 2 := by
  simpa using sq_norm_sub_smul h 0 x

private theorem sq_norm_eq_sum (x : E) : ‖x‖ ^ 2 = ∑ i, ‖b.repr x i‖ ^ 2 := by
  rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]

private theorem exists_repr_ne_zero {x : E} (hx : x ≠ 0) : ∃ i, b.repr x i ≠ 0 := by
  by_contra h
  push Not at h
  exact hx (b.repr.map_eq_zero_iff.1 (PiLp.ext h))

/-- **A trial state with a small residual**: if `|(T - c) x| ≤ ε |x|`, there is an eigenvalue
within `ε` of `c`. -/
theorem exists_abs_eigenvalue_sub_le (h : ∀ i, T (b i) = (μ i : ℂ) • b i) {x : E} (hx : x ≠ 0)
    {c ε : ℝ} (hε : 0 ≤ ε) (hr : ‖T x - (c : ℂ) • x‖ ≤ ε * ‖x‖) : ∃ i, |μ i - c| ≤ ε := by
  by_contra hc
  push Not at hc
  obtain ⟨j, hj⟩ := exists_repr_ne_zero (b := b) hx
  have lt : ∑ i, ε ^ 2 * ‖b.repr x i‖ ^ 2 < ∑ i, (μ i - c) ^ 2 * ‖b.repr x i‖ ^ 2 := by
    have sq : ∀ i, ε ^ 2 < (μ i - c) ^ 2 := fun i => by
      rw [← sq_abs (μ i - c)]
      exact pow_lt_pow_left₀ (hc i) hε two_ne_zero
    exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (sq i).le (sq_nonneg _))
      ⟨j, mem_univ _, mul_lt_mul_of_pos_right (sq j) (pow_pos (norm_pos_iff.2 hj) 2)⟩
  rw [← mul_sum, ← sq_norm_eq_sum, ← sq_norm_sub_smul h, ← mul_pow] at lt
  exact absurd (pow_le_pow_left₀ (norm_nonneg _) hr 2) (not_le.2 lt)

/-- **Lower bound on the number of small eigenvalues**: if `|T w| ≤ ε |w|` on a subspace `W`,
there are at least `dim W` eigenvalues with `|μ| ≤ ε`. -/
theorem finrank_le_card_eigenvalue_le (h : ∀ i, T (b i) = (μ i : ℂ) • b i) (W : Submodule ℂ E)
    {ε : ℝ} (hε : 0 ≤ ε) (hW : ∀ w ∈ W, ‖T w‖ ≤ ε * ‖w‖) :
    finrank ℂ W ≤ (univ.filter fun i => |μ i| ≤ ε).card := by
  set S := univ.filter fun i => |μ i| ≤ ε with hS
  let f : W →ₗ[ℂ] (S → ℂ) := LinearMap.pi fun i =>
    (innerSL ℂ (b i)).toLinearMap ∘ₗ W.subtype
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun w hw => ?_
    by_contra h0
    have w0 : (w : E) ≠ 0 := fun e => h0 (Subtype.ext e)
    have vanish : ∀ i ∈ S, b.repr (w : E) i = 0 := fun i hi => by
      rw [b.repr_apply_apply]
      exact congrFun hw ⟨i, hi⟩
    obtain ⟨j, hj⟩ := exists_repr_ne_zero (b := b) w0
    have big : ∀ i, b.repr (w : E) i ≠ 0 → ε ^ 2 < μ i ^ 2 := fun i hi => by
      have : ε < |μ i| := not_le.1 fun c => hi (vanish i (by simpa [hS] using c))
      rw [← sq_abs (μ i)]
      exact pow_lt_pow_left₀ this hε two_ne_zero
    have lt : ∑ i, ε ^ 2 * ‖b.repr (w : E) i‖ ^ 2 < ∑ i, μ i ^ 2 * ‖b.repr (w : E) i‖ ^ 2 := by
      refine sum_lt_sum (fun i _ => ?_)
        ⟨j, mem_univ _, mul_lt_mul_of_pos_right (big j hj) (pow_pos (norm_pos_iff.2 hj) 2)⟩
      rcases eq_or_ne (b.repr (w : E) i) 0 with e | e
      · simp [e]
      · exact mul_le_mul_of_nonneg_right (big i e).le (sq_nonneg _)
    rw [← mul_sum, ← sq_norm_eq_sum, ← sq_norm_apply h, ← mul_pow] at lt
    exact absurd (pow_le_pow_left₀ (norm_nonneg _) (hW w w.2) 2) (not_le.2 lt)
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans_eq
    (by rw [finrank_pi, Fintype.card_coe])

/-- **Upper bound on the number of small eigenvalues**: if `|T x| ≥ ρ |x|` on the orthogonal
complement of `K`, there are at most `dim K` eigenvalues with `|μ| < ρ`. -/
theorem card_eigenvalue_lt_le_finrank (h : ∀ i, T (b i) = (μ i : ℂ) • b i) (K : Submodule ℂ E)
    [FiniteDimensional ℂ K] {ρ : ℝ} (hK : ∀ x ∈ Kᗮ, ρ * ‖x‖ ≤ ‖T x‖) :
    (univ.filter fun i => |μ i| < ρ).card ≤ finrank ℂ K := by
  classical
  set S := univ.filter fun i => |μ i| < ρ with hS
  let g : (S → ℂ) →ₗ[ℂ] E := Fintype.linearCombination ℂ fun i : S => b i
  let f : (S → ℂ) →ₗ[ℂ] K := (K.orthogonalProjectionOnto : E →ₗ[ℂ] K) ∘ₗ g
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun c hc => ?_
    have coeff : ∀ i : S, b.repr (g c) i = c i := fun i => by
      rw [b.repr_apply_apply]
      exact (b.orthonormal.comp _ Subtype.val_injective).inner_right_fintype c i
    have zero : ∀ i ∉ S, b.repr (g c) i = 0 := fun i hi => by
      rw [b.repr_apply_apply]
      simp only [g, Fintype.linearCombination_apply, inner_sum, inner_smul_right]
      refine sum_eq_zero fun j _ => ?_
      have ne : i ≠ (j : ι) := fun e => hi (by rw [e]; exact j.2)
      rw [b.orthonormal.inner_eq_zero ne, mul_zero]
    have mem : g c ∈ Kᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.1 hc
    by_contra h0
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
    have hj' : b.repr (g c) j ≠ 0 := by rwa [coeff]
    have small : ∀ i, b.repr (g c) i ≠ 0 → |μ i| < ρ := fun i hi => by
      by_contra c'
      exact hi (zero i (by simpa [hS] using c'))
    have ρ0 : 0 ≤ ρ := (abs_nonneg _).trans (small _ hj').le
    have sq : ∀ i, b.repr (g c) i ≠ 0 → μ i ^ 2 < ρ ^ 2 := fun i hi => by
      rw [← sq_abs (μ i)]
      exact pow_lt_pow_left₀ (small i hi) (abs_nonneg _) two_ne_zero
    have lt : ∑ i, μ i ^ 2 * ‖b.repr (g c) i‖ ^ 2 < ∑ i, ρ ^ 2 * ‖b.repr (g c) i‖ ^ 2 := by
      refine sum_lt_sum (fun i _ => ?_)
        ⟨j, mem_univ _, mul_lt_mul_of_pos_right (sq _ hj') (pow_pos (norm_pos_iff.2 hj') 2)⟩
      rcases eq_or_ne (b.repr (g c) i) 0 with e | e
      · simp [e]
      · exact mul_le_mul_of_nonneg_right (sq i e).le (sq_nonneg _)
    rw [← mul_sum, ← sq_norm_eq_sum, ← sq_norm_apply h, ← mul_pow] at lt
    exact absurd (pow_le_pow_left₀ (mul_nonneg ρ0 (norm_nonneg _)) (hK _ mem) 2) (not_le.2 lt)
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans_eq' (by
    rw [finrank_pi, Fintype.card_coe])

/-- **The gap of a symmetric operator**: it has an inverse on the orthogonal complement of its
kernel, bounded by some `δ⁻¹`. -/
theorem exists_inverse_orthogonal_ker [FiniteDimensional ℂ E] {A : E →ₗ[ℂ] E}
    (hA : A.IsSymmetric) :
    ∃ (δ : ℝ) (G : E →ₗ[ℂ] E), 0 < δ ∧ (∀ y, G y ∈ (LinearMap.ker A)ᗮ)
      ∧ (∀ y ∈ (LinearMap.ker A)ᗮ, A (G y) = y ∧ δ * ‖G y‖ ≤ ‖y‖)
      ∧ ∀ x ∈ (LinearMap.ker A)ᗮ, δ * ‖x‖ ≤ ‖A x‖ := by
  set K := (LinearMap.ker A)ᗮ with hK
  have maps : ∀ x ∈ K, A x ∈ K := fun x _ => by
    refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
    rw [← hA u x, LinearMap.mem_ker.1 hu, inner_zero_left]
  set f : K →ₗ[ℂ] K := A.restrict maps with hf
  have inj : LinearMap.ker f = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun x hx => Subtype.ext ?_
    have h0 : (x : E) ∈ LinearMap.ker A := LinearMap.mem_ker.2 (congrArg Subtype.val hx)
    exact inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 x.2 _ h0)
  obtain ⟨c, c0, hc⟩ := f.exists_antilipschitzWith inj
  have bound : ∀ x : K, (c : ℝ)⁻¹ * ‖x‖ ≤ ‖f x‖ := fun x => by
    rw [inv_mul_le_iff₀ (by exact_mod_cast c0)]
    exact hc.le_mul_norm (map_zero f) x
  set e : K ≃ₗ[ℂ] K := LinearEquiv.ofInjectiveEndo f (LinearMap.ker_eq_bot.1 inj) with he
  set G : E →ₗ[ℂ] E := K.subtype ∘ₗ e.symm.toLinearMap ∘ₗ
    (K.orthogonalProjectionOnto : E →ₗ[ℂ] K) with hG
  refine ⟨(c : ℝ)⁻¹, G, inv_pos.2 (by exact_mod_cast c0), fun y => (e.symm _).2,
    fun y hy => ?_, fun x hx => bound ⟨x, hx⟩⟩
  have proj : K.orthogonalProjectionOnto y = ⟨y, hy⟩ :=
    K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hy⟩
  have Gy : G y = (e.symm ⟨y, hy⟩ : E) := by
    simp [hG, proj]
  have fe : f (e.symm ⟨y, hy⟩) = ⟨y, hy⟩ := e.apply_symm_apply _
  refine ⟨?_, ?_⟩
  · rw [Gy]
    exact congrArg Subtype.val fe
  · rw [Gy]
    have := bound (e.symm ⟨y, hy⟩)
    rwa [fe] at this

end PhysicsMath.Mathematics

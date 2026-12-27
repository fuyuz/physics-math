module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import PhysicsMath.QuantumMechanics.Unbounded.Basic

/-!
# Diagonal operators

For a Hilbert basis `b` of `H` and real numbers `E i`, the operator with `H bᵢ = Eᵢ bᵢ`, whose
domain consists of the vectors `ψ` with `∑ Eᵢ² |⟨bᵢ, ψ⟩|² < ∞`, is self-adjoint. Systems with a
complete set of stationary states are of this form. No physical assumption is used.

## Main definitions
- `diagonal b E`: the self-adjoint operator

## Main results
- `mem_domain_diagonal_iff`, `diagonal_apply_basis`, `repr_diagonalPMap`
- `diagonal b E` is self-adjoint (part of its definition, `isSelfAdjoint_diagonalPMap`)
- `isEigenvalue_diagonal_iff`: the eigenvalues are exactly the `E i`
- `le_expectation_diagonal`: a lower bound of the `E i` bounds the expectation value
- `mem_domain_diagonal_of_inner`: a criterion for `ψ` to be in the domain, and `H ψ = g`

## Not covered
The spectrum in the sense of the resolvent is the closure of the set of the `E i`; only the
eigenvalues are determined here.

## References
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* I, §VIII.3
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumMechanics.Unbounded

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*} (b : HilbertBasis ι ℂ H) (E : ι → ℝ)

/-- The domain of the diagonal operator: the vectors whose coefficients, multiplied by the `E i`,
are still square summable. -/
def diagonalDomain : Submodule ℂ H where
  carrier := {ψ | Memℓp (fun i => (E i : ℂ) * b.repr ψ i) 2}
  zero_mem' := by
    change Memℓp _ 2
    convert! zero_memℓp (E := fun _ : ι => ℂ) (p := 2) using 1
    funext i
    simp
  add_mem' {x y} hx hy := by
    change Memℓp _ 2
    convert! Memℓp.add hx hy using 1
    funext i
    simp [mul_add]
  smul_mem' c x hx := by
    change Memℓp _ 2
    convert! Memℓp.const_smul hx c using 1
    funext i
    simp [mul_left_comm]

/-- The operator with `H bᵢ = Eᵢ bᵢ`, as a `LinearPMap`. -/
noncomputable def diagonalPMap : H →ₗ.[ℂ] H where
  domain := diagonalDomain b E
  toFun :=
    { toFun := fun ψ => b.repr.symm ⟨fun i => (E i : ℂ) * b.repr ψ.1 i, ψ.2⟩
      map_add' := fun x y => by
        rw [← map_add]
        congr 1
        ext i
        change (E i : ℂ) * b.repr (x.1 + y.1) i
          = (E i : ℂ) * b.repr x.1 i + (E i : ℂ) * b.repr y.1 i
        simp [mul_add]
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext i
        change (E i : ℂ) * b.repr (c • x.1) i = c * ((E i : ℂ) * b.repr x.1 i)
        simp [mul_left_comm] }

/-- The coefficients of `H ψ` are those of `ψ` multiplied by the `E i`. -/
theorem repr_diagonalPMap (ψ : (diagonalPMap b E).domain) (i : ι) :
    b.repr (diagonalPMap b E ψ) i = (E i : ℂ) * b.repr ψ i := by
  change b.repr (b.repr.symm _) i = _
  rw [b.repr.apply_symm_apply]
  rfl

/-- A vector is in the domain if and only if `∑ Eᵢ² |⟨bᵢ, ψ⟩|²` converges. -/
theorem mem_domain_diagonalPMap_iff (ψ : H) :
    ψ ∈ (diagonalPMap b E).domain ↔ Summable fun i => E i ^ 2 * ‖⟪b i, ψ⟫_ℂ‖ ^ 2 := by
  have h : ∀ i, ‖(E i : ℂ) * b.repr ψ i‖ ^ (2 : ENNReal).toReal = E i ^ 2 * ‖⟪b i, ψ⟫_ℂ‖ ^ 2 := by
    intro i
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, b.repr_apply_apply]
  change Memℓp _ 2 ↔ _
  rw [memℓp_gen_iff (by norm_num)]
  exact summable_congr h

/-- The basis vectors are in the domain. -/
theorem basis_mem_domain (i : ι) : b i ∈ (diagonalPMap b E).domain := by
  classical
  rw [mem_domain_diagonalPMap_iff]
  refine summable_of_ne_finset_zero (s := {i}) fun j hj => ?_
  rw [b.orthonormal.inner_eq_zero (Finset.notMem_singleton.mp hj), norm_zero,
    zero_pow two_ne_zero, mul_zero]

/-- `H bᵢ = Eᵢ bᵢ`. -/
theorem diagonalPMap_apply_basis (i : ι) :
    diagonalPMap b E ⟨b i, basis_mem_domain b E i⟩ = (E i : ℂ) • b i := by
  classical
  apply b.repr.injective
  ext j
  rw [repr_diagonalPMap, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  change (E j : ℂ) * b.repr (b i) j = E i * b.repr (b i) j
  rw [b.repr_self, lp.single_apply, Pi.single_apply]
  split_ifs with h
  · rw [h]
  · simp

/-- The domain is dense. -/
theorem dense_domain_diagonalPMap : Dense ((diagonalPMap b E).domain : Set H) := by
  have h : Submodule.span ℂ (Set.range b) ≤ (diagonalPMap b E).domain := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact basis_mem_domain b E i
  have hd : Dense (Submodule.span ℂ (Set.range b) : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact b.dense_span
  exact hd.mono h

/-- The diagonal operator with real entries is symmetric. -/
theorem isSymmetricOp_diagonalPMap : IsSymmetricOp (diagonalPMap b E) := by
  intro x y
  rw [← b.repr.inner_map_map, ← b.repr.inner_map_map (x : H), lp.inner_eq_tsum,
    lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  rw [repr_diagonalPMap, repr_diagonalPMap, ← smul_eq_mul, ← smul_eq_mul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]

variable [CompleteSpace H]

/-- **The diagonal operator is self-adjoint**. -/
theorem isSelfAdjoint_diagonalPMap : IsSelfAdjoint (diagonalPMap b E) := by
  have hd := dense_domain_diagonalPMap b E
  have hle : diagonalPMap b E ≤ (diagonalPMap b E).adjoint :=
    LinearPMap.IsFormalAdjoint.le_adjoint hd (isSymmetricOp_diagonalPMap b E)
  have hdom : (diagonalPMap b E).adjoint.domain ≤ (diagonalPMap b E).domain := by
    intro y hy
    set w := (diagonalPMap b E).adjoint ⟨y, hy⟩
    have hw : ∀ i, (E i : ℂ) * b.repr y i = b.repr w i := by
      intro i
      have h := LinearPMap.adjoint_isFormalAdjoint hd ⟨y, hy⟩ ⟨b i, basis_mem_domain b E i⟩
      rw [diagonalPMap_apply_basis, inner_smul_right] at h
      have h' := congrArg conj h
      rw [map_mul, inner_conj_symm, inner_conj_symm, Complex.conj_ofReal] at h'
      rw [b.repr_apply_apply, b.repr_apply_apply]
      exact h'.symm
    change Memℓp _ 2
    rw [funext hw]
    exact lp.memℓp (b.repr w)
  rw [LinearPMap.isSelfAdjoint_def]
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom)).symm

/-- **The diagonal operator** `H bᵢ = Eᵢ bᵢ` as an observable. -/
noncomputable def diagonal : UnboundedObservable H :=
  ⟨diagonalPMap b E, isSelfAdjoint_diagonalPMap b E⟩

/-- A vector is in the domain if and only if `∑ Eᵢ² |⟨bᵢ, ψ⟩|²` converges. -/
theorem mem_domain_diagonal_iff (ψ : H) :
    ψ ∈ (diagonal b E).1.domain ↔ Summable fun i => E i ^ 2 * ‖⟪b i, ψ⟫_ℂ‖ ^ 2 :=
  mem_domain_diagonalPMap_iff b E ψ

/-- `H bᵢ = Eᵢ bᵢ`. -/
theorem diagonal_apply_basis (i : ι) :
    (diagonal b E).1 ⟨b i, basis_mem_domain b E i⟩ = (E i : ℂ) • b i :=
  diagonalPMap_apply_basis b E i

/-- If `⟨bᵢ, g⟩ = Eᵢ ⟨bᵢ, f⟩` for all `i`, then `f` is in the domain and `H f = g`. -/
theorem mem_domain_diagonal_of_inner {f g : H} (h : ∀ i, ⟪b i, g⟫_ℂ = E i * ⟪b i, f⟫_ℂ) :
    ∃ hf : f ∈ (diagonal b E).1.domain, (diagonal b E).1 ⟨f, hf⟩ = g := by
  have hg : ∀ i, (E i : ℂ) * b.repr f i = b.repr g i := by
    intro i
    rw [b.repr_apply_apply, b.repr_apply_apply, h]
  have hf : f ∈ (diagonalPMap b E).domain := by
    change Memℓp _ 2
    rw [funext hg]
    exact lp.memℓp (b.repr g)
  refine ⟨hf, b.repr.injective ?_⟩
  ext i
  exact (repr_diagonalPMap b E ⟨f, hf⟩ i).trans (hg i)

/-- **The eigenvalues of the diagonal operator are exactly the `E i`**. -/
theorem isEigenvalue_diagonal_iff (μ : ℂ) :
    IsEigenvalue (diagonal b E).1 μ ↔ ∃ i, μ = E i := by
  constructor
  · rintro ⟨ψ, hψ, h⟩
    have : ∃ i, b.repr ψ i ≠ 0 := by
      by_contra hc
      push Not at hc
      refine hψ (b.repr.injective ?_)
      ext i
      simp [hc]
    obtain ⟨i, hi⟩ := this
    have h' := congrArg (fun v => b.repr v i) h
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h'
    rw [show b.repr ((diagonal b E).1 ψ) i = E i * b.repr ψ i from repr_diagonalPMap b E ψ i] at h'
    exact ⟨i, (mul_right_cancel₀ hi h').symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨b i, basis_mem_domain b E i⟩, b.orthonormal.ne_zero i, diagonal_apply_basis b E i⟩

/-- The expectation value is `∑ Eᵢ |⟨bᵢ, ψ⟩|²`. -/
theorem hasSum_expectation_diagonal (ψ : (diagonal b E).1.domain) :
    HasSum (fun i => E i * ‖⟪b i, (ψ : H)⟫_ℂ‖ ^ 2) (expectation (diagonal b E).1 ψ) := by
  have h := (lp.hasSum_inner (b.repr ψ) (b.repr ((diagonal b E).1 ψ))).mapL Complex.reCLM
  rw [b.repr.inner_map_map] at h
  have hi : ∀ i, (⟪b.repr ψ i, b.repr ((diagonal b E).1 ψ) i⟫_ℂ).re
      = E i * ‖⟪b i, (ψ : H)⟫_ℂ‖ ^ 2 := by
    intro i
    rw [show b.repr ((diagonal b E).1 ψ) i = E i * b.repr ψ i from repr_diagonalPMap b E ψ i,
      ← smul_eq_mul, inner_smul_right, Complex.re_ofReal_mul, b.repr_apply_apply]
    congr 1
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  simpa only [Complex.reCLM_apply, hi, expectation] using h

/-- If `c ≤ E i` for all `i`, then `c ‖ψ‖² ≤ ⟨H⟩`: the lowest energy bounds the energy of every
state. -/
theorem le_expectation_diagonal {c : ℝ} (hc : ∀ i, c ≤ E i) (ψ : (diagonal b E).1.domain) :
    c * ‖(ψ : H)‖ ^ 2 ≤ expectation (diagonal b E).1 ψ :=
  hasSum_le (fun i => mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _))
    ((b.hasSum_norm_inner_sq (ψ : H)).mul_left c) (hasSum_expectation_diagonal b E ψ)

end PhysicsMath.QuantumMechanics.Unbounded

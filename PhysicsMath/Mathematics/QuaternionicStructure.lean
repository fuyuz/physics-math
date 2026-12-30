module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import PhysicsMath.Mathematics.Antiunitary

/-!
# Antiunitary operators with square `-1`

An antiunitary `Θ` with `Θ² = -1` is a quaternionic structure. Every finite-dimensional subspace
that it preserves has even dimension. On `ℂⁿ` the antiunitary operators are `x ↦ W x̄` with a
unitary matrix `W`. Pure mathematics; no physical assumption is used.

## Main definitions
- `matrixAntiunitary W hW`: the antiunitary operator `x ↦ W x̄`

## Main results
- `inner_self_antiunitary_of_sq_neg_one`: `⟪x, Θx⟫ = 0`
- `even_finrank_of_antiunitary_mem`: invariant subspaces have even dimension
- `matrixAntiunitary_sq_neg`: `Θ² = -1` if `W W̄ = -1`
- `matrixAntiunitary_commute_iff`: `Θ` commutes with `A` iff `W Ā = A W`
- `exists_trace_eq_two_mul_of_idempotent`: an idempotent commuting with `Θ` has an even trace
-/

@[expose] public section

open Matrix Module
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (Θ : H ≃ₗᵢ⋆[ℂ] H)

/-- **A vector is orthogonal to its image** under an antiunitary operator with `Θ² = -1`. -/
theorem inner_self_antiunitary_of_sq_neg_one (hΘ : ∀ x, Θ (Θ x) = -x) (x : H) :
    ⟪x, Θ x⟫_ℂ = 0 := by
  have h := inner_antiunitary Θ (Θ x) x
  rw [hΘ, inner_neg_left] at h
  exact CharZero.neg_eq_self_iff.1 h

/-- **A finite-dimensional subspace invariant under `Θ` with `Θ² = -1` has even dimension.** -/
theorem even_finrank_of_antiunitary_mem (hΘ : ∀ x, Θ (Θ x) = -x) (S : Submodule ℂ H)
    [FiniteDimensional ℂ S] (hS : ∀ x ∈ S, Θ x ∈ S) : Even (finrank ℂ S) := by
  induction hn : finrank ℂ S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases eq_or_ne S ⊥ with h | h
    · subst h
      rw [finrank_bot] at hn
      exact hn ▸ Even.zero
    obtain ⟨v, hv, hv0⟩ := S.ne_bot_iff.1 h
    have hΘv : Θ v ≠ 0 := (map_ne_zero_iff Θ Θ.injective).2 hv0
    set F : Submodule ℂ H := Submodule.span ℂ (Set.range ![v, Θ v]) with hF
    have horth := inner_self_antiunitary_of_sq_neg_one Θ hΘ v
    have hli : LinearIndependent ℂ ![v, Θ v] := by
      refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℂ) (fun i => ?_)
        fun i j hij => ?_
      · fin_cases i
        exacts [hv0, hΘv]
      · fin_cases i <;> fin_cases j
        exacts [(hij rfl).elim, horth, inner_eq_zero_symm.1 horth, (hij rfl).elim]
    have hF2 : finrank ℂ F = 2 := by rw [hF, finrank_span_eq_card hli, Fintype.card_fin]
    have hFS : F ≤ S := by
      rw [hF, Submodule.span_le, Set.range_subset_iff]
      intro i
      fin_cases i
      exacts [hv, hS v hv]
    have hFΘ : ∀ x ∈ F, Θ x ∈ F := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        fin_cases i
        · exact Submodule.subset_span ⟨1, rfl⟩
        · change Θ (Θ v) ∈ F
          rw [hΘ]
          exact F.neg_mem (Submodule.subset_span ⟨0, rfl⟩)
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact F.add_mem hx hy
      | smul c x _ hx => rw [Θ.map_smulₛₗ]; exact F.smul_mem _ hx
    set S' : Submodule ℂ H := Fᗮ ⊓ S with hS'
    have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have : FiniteDimensional ℂ S' := Submodule.finiteDimensional_inf_right _ _
    have hdim : finrank ℂ F + finrank ℂ S' = finrank ℂ S :=
      Submodule.finrank_add_inf_finrank_orthogonal hFS
    have hS'Θ : ∀ x ∈ S', Θ x ∈ S' := by
      intro x hx
      refine ⟨(Submodule.mem_orthogonal _ _).2 fun u hu => ?_, hS x hx.2⟩
      -- `u = Θ (-Θ u)` with `-Θ u ∈ F`
      have h1 : Θ (-Θ u) = u := by rw [map_neg, hΘ, neg_neg]
      rw [← h1, inner_antiunitary]
      exact (Submodule.mem_orthogonal' _ _).1 hx.1 _ (F.neg_mem (hFΘ u hu))
    have h' := ih (finrank ℂ S') (by omega) S' hS'Θ rfl
    rw [← hn, ← hdim, hF2]
    exact even_two.add h'

/-! ### Antiunitary operators on `ℂⁿ` -/

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem norm_toLp_mulVec {W : Matrix n n ℂ} (hW : Wᴴ * W = 1) (u : n → ℂ) :
    ‖WithLp.toLp 2 (W *ᵥ u)‖ = ‖WithLp.toLp 2 u‖ := by
  have h : ⟪WithLp.toLp 2 (W *ᵥ u), WithLp.toLp 2 (W *ᵥ u)⟫_ℂ
      = ⟪WithLp.toLp 2 u, WithLp.toLp 2 u⟫_ℂ := by
    rw [EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct_comm,
      star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hW, one_mulVec, dotProduct_comm]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h)

/-- The **antiunitary operator** `x ↦ W x̄` of a unitary matrix `W`. -/
noncomputable def matrixAntiunitary (W : Matrix n n ℂ) (hW : Wᴴ * W = 1) :
    EuclideanSpace ℂ n ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ n where
  toFun x := WithLp.toLp 2 (W *ᵥ star x.ofLp)
  invFun y := WithLp.toLp 2 (star (Wᴴ *ᵥ y.ofLp))
  map_add' x y := by
    ext1
    simp [mulVec_add]
  map_smul' c x := by
    ext1
    simp [mulVec_smul]
  left_inv x := by
    ext1
    simp [mulVec_mulVec, hW]
  right_inv y := by
    ext1
    simp [mulVec_mulVec, mul_eq_one_comm.1 hW]
  norm_map' x := by
    refine (norm_toLp_mulVec hW _).trans ?_
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp

variable {W : Matrix n n ℂ} (hW : Wᴴ * W = 1)

@[simp] theorem matrixAntiunitary_apply (x : EuclideanSpace ℂ n) :
    (matrixAntiunitary W hW x).ofLp = W *ᵥ star x.ofLp := rfl

omit [DecidableEq n] in
/-- `star (W x̄) = W̄ x`. -/
private theorem star_mulVec_star (A : Matrix n n ℂ) (x : n → ℂ) :
    star (A *ᵥ star x) = A.map (starRingEnd ℂ) *ᵥ x := by
  funext i
  simp [mulVec, dotProduct]

/-- `Θ² = c` if `W W̄ = c`. -/
theorem matrixAntiunitary_sq {c : ℂ} (h : W * W.map (starRingEnd ℂ) = c • 1)
    (x : EuclideanSpace ℂ n) : matrixAntiunitary W hW (matrixAntiunitary W hW x) = c • x := by
  ext1
  rw [matrixAntiunitary_apply, matrixAntiunitary_apply, star_mulVec_star, mulVec_mulVec, h,
    smul_mulVec, one_mulVec, WithLp.ofLp_smul]

/-- `Θ² = -1` if `W W̄ = -1`. -/
theorem matrixAntiunitary_sq_neg (h : W * W.map (starRingEnd ℂ) = -1)
    (x : EuclideanSpace ℂ n) : matrixAntiunitary W hW (matrixAntiunitary W hW x) = -x := by
  rw [matrixAntiunitary_sq hW (c := -1) (by rw [h, neg_one_smul]), neg_one_smul]

/-- **`Θ` commutes with the matrix `A`** exactly if `W Ā = A W`. -/
theorem matrixAntiunitary_commute_iff (A : Matrix n n ℂ) :
    (∀ x, matrixAntiunitary W hW (toEuclideanLin A x)
        = toEuclideanLin A (matrixAntiunitary W hW x))
      ↔ W * A.map (starRingEnd ℂ) = A * W := by
  have key : ∀ x : EuclideanSpace ℂ n,
      (matrixAntiunitary W hW (toEuclideanLin A x)).ofLp
          = (W * A.map (starRingEnd ℂ)) *ᵥ star x.ofLp
        ∧ (toEuclideanLin A (matrixAntiunitary W hW x)).ofLp = (A * W) *ᵥ star x.ofLp := by
    intro x
    constructor
    · rw [matrixAntiunitary_apply, ← mulVec_mulVec]
      congr 1
      funext i
      simp [mulVec, dotProduct]
    · rw [toLpLin_apply, matrixAntiunitary_apply, mulVec_mulVec]
  constructor
  · intro h
    refine ext_iff_mulVec.2 fun v => ?_
    have hx := congrArg WithLp.ofLp (h (WithLp.toLp 2 (star v)))
    rwa [(key _).1, (key _).2, star_star] at hx
  · intro h x
    ext1
    rw [(key x).1, (key x).2, h]

/-- A unitary `W` with `W W̄ = -1` is antisymmetric. -/
theorem transpose_eq_neg_of_sq_neg (hu : Wᴴ * W = 1)
    (hsq : W * W.map (starRingEnd ℂ) = -1) : Wᵀ = -W := by
  have h1 : W.map (starRingEnd ℂ) * Wᵀ = 1 := by
    have h := congrArg (fun M => M.map (starRingEnd ℂ)) hu
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
    have e : Wᴴ.map (starRingEnd ℂ) = Wᵀ := by
      ext i j
      simp
    rw [e] at h
    exact mul_eq_one_comm.1 h
  have h := congrArg (· * Wᵀ) hsq
  simp only [Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul] at h
  calc Wᵀ = -(-Wᵀ) := (neg_neg _).symm
    _ = -W := by rw [← h]

/-- **An idempotent that commutes with `Θ`** has an even trace: its range consists of pairs. -/
theorem exists_trace_eq_two_mul_of_idempotent {E : Matrix n n ℂ} (hW : Wᴴ * W = 1)
    (hsq : W * W.map (starRingEnd ℂ) = -1) (hE : E * E = E)
    (hc : W * E.map (starRingEnd ℂ) = E * W) : ∃ m : ℕ, E.trace = (2 * m : ℕ) := by
  set Θ := matrixAntiunitary W hW
  have hcomm := (matrixAntiunitary_commute_iff hW E).2 hc
  set f := toEuclideanLin E with hf
  have heven : Even (finrank ℂ (LinearMap.range f)) := by
    refine even_finrank_of_antiunitary_mem Θ (matrixAntiunitary_sq_neg hW hsq) _ fun x hx => ?_
    obtain ⟨y, rfl⟩ := hx
    exact ⟨Θ y, (hcomm y).symm⟩
  have hproj : LinearMap.IsProj (LinearMap.range f) f := by
    refine ⟨fun x => LinearMap.mem_range_self f x, fun x hx => ?_⟩
    obtain ⟨y, rfl⟩ := hx
    ext1
    rw [hf, toLpLin_apply, toLpLin_apply, mulVec_mulVec, hE]
  have htr : E.trace = finrank ℂ (LinearMap.range f) := by
    rw [← hproj.trace, hf, toEuclideanLin_eq_toLin_orthonormal, trace_toLin_eq]
  obtain ⟨m, hm⟩ := heven
  exact ⟨m, by rw [htr, hm, two_mul]⟩

end PhysicsMath.Mathematics

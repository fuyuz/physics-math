module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PhysicsMath.Mathematics.EntrywiseMatrixDerivative
public import PhysicsMath.Mathematics.LinearODE

/-!
# Lax pairs

Two curves of matrices `L`, `B` are a **Lax pair** if `L' = [B, L]`. Then `L` changes only by a
similarity, so that its spectrum is a constant of the motion: many quantities of an integrable
system are conserved for this one reason. Everything here is exact linear algebra and analysis; no
physical assumption is used. Where `L` and `B` come from is said in the files that use this one.

## Main definitions
- `IsLaxPair L B`: `L' = [B, L]`, entry by entry

## Main results
- `IsLaxPair.trace_pow_eq`: `tr Lⁿ` is constant
- `IsLaxPair.charpoly_eq`, `IsLaxPair.spectrum_eq`: the characteristic polynomial is constant, so
  the eigenvalues with their multiplicities are
- `exists_unitary_transport`: for a skew-adjoint continuous `B` there is a unitary `U` with
  `U' = -U B` which removes the commutator with `B` from every equation of motion
- `IsLaxPair.exists_unitary`: `U L U* = L(0)`

## Not covered
Lax pairs with a spectral parameter, the inverse scattering method, and the involution of the
invariants of a general Lax pair (which needs an `r`-matrix).

## References
- P. D. Lax, *Integrals of nonlinear equations of evolution and solitary waves*, Commun. Pure Appl.
  Math. **21**, 467 (1968)
-/

@[expose] public section

open Matrix Polynomial PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalMechanics.Integrable

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- `L` and `B` are a **Lax pair**: `L' = [B, L] = B L - L B` at all times. -/
def IsLaxPair (L B : ℝ → Matrix n n 𝕜) : Prop :=
  ∀ t, HasDerivAtEntries L (B t * L t - L t * B t) t

namespace IsLaxPair

variable {L B : ℝ → Matrix n n 𝕜}

/-- The powers of `L` obey the same equation. -/
theorem pow (h : IsLaxPair L B) (k : ℕ) : IsLaxPair (fun t => L t ^ k) B := by
  induction k with
  | zero =>
    intro t
    simpa only [pow_zero, Matrix.mul_one, Matrix.one_mul, sub_self] using
      HasDerivAtEntries.const (t := t) (1 : Matrix n n 𝕜)
  | succ k ih =>
    intro t
    simp only [pow_succ]
    refine ((ih t).mul (h t)).congr_deriv ?_
    noncomm_ring

/-- **The traces of the powers of `L` are conserved.** -/
theorem trace_pow_eq (h : IsLaxPair L B) (k : ℕ) (t : ℝ) :
    (L t ^ k).trace = (L 0 ^ k).trace := by
  have d : ∀ s, HasDerivAt (fun s => (L s ^ k).trace) 0 s := fun s => by
    refine (h.pow k s).trace.congr_deriv ?_
    rw [trace_sub, Matrix.trace_mul_comm, sub_self]
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0

/-- `det(x - L)` is conserved for every number `x`. -/
theorem det_scalar_sub_eq (h : IsLaxPair L B) (x : 𝕜) (t : ℝ) :
    (scalar n x - L t).det = (scalar n x - L 0).det := by
  have d : ∀ s, HasDerivAt (fun s => (scalar n x - L s).det) 0 s := fun s => by
    have e := (HasDerivAtEntries.const (t := s) (scalar n x)).sub (h s)
    refine e.det.congr_deriv ?_
    set M := scalar n x - L s with hM
    have c : B s * L s - L s * B s = M * B s - B s * M := by
      have hx : scalar n x * B s = B s * scalar n x :=
        (scalar_commute x (fun _ => Commute.all _ _) (B s)).eq
      rw [hM, Matrix.sub_mul, Matrix.mul_sub, hx]
      abel
    rw [zero_sub, c, neg_sub, Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (M.adjugate * B s), ← Matrix.mul_assoc, mul_adjugate,
      ← Matrix.mul_assoc, adjugate_mul, sub_self]
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0

/-- **The characteristic polynomial of `L` is conserved.** -/
theorem charpoly_eq (h : IsLaxPair L B) (t : ℝ) : (L t).charpoly = (L 0).charpoly :=
  Polynomial.funext fun x => by
    rw [eval_charpoly, eval_charpoly, h.det_scalar_sub_eq]

/-- The eigenvalues of `L`, with their multiplicities, are conserved. -/
theorem roots_charpoly_eq (h : IsLaxPair L B) (t : ℝ) :
    (L t).charpoly.roots = (L 0).charpoly.roots := by rw [h.charpoly_eq]

/-- The spectrum of `L` is conserved. -/
theorem spectrum_eq (h : IsLaxPair L B) (t : ℝ) : spectrum 𝕜 (L t) = spectrum 𝕜 (L 0) := by
  ext x
  rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly, h.charpoly_eq]

end IsLaxPair

/-- The linear equation `V' = B V`, `V(0) = 1` has a solution for every continuous `B`. -/
private theorem exists_hasDerivAtEntries_mul {B : ℝ → Matrix n n 𝕜} (hB : Continuous B) :
    ∃ V : ℝ → Matrix n n 𝕜, V 0 = 1 ∧ ∀ t, HasDerivAtEntries V (B t * V t) t := by
  set A : ℝ → (n → n → 𝕜) →L[ℝ] (n → n → 𝕜) := fun t =>
    LinearMap.toContinuousLinearMap
      { toFun := fun y => B t * Matrix.of y
        map_add' := fun y z => Matrix.mul_add (B t) (Matrix.of y) (Matrix.of z)
        map_smul' := fun c y => Matrix.mul_smul (B t) c (Matrix.of y) } with hA
  have hAc : Continuous A := by
    refine continuous_clm_apply.2 fun y => ?_
    exact (hB.matrix_mul continuous_const : Continuous fun t => B t * Matrix.of y)
  obtain ⟨y, h0, hy⟩ := exists_hasDerivAt_linear hAc (g := fun _ => 0) continuous_const
    (Matrix.of.symm (1 : Matrix n n 𝕜))
  refine ⟨fun t => Matrix.of (y t), (congrArg Matrix.of h0).trans (Equiv.apply_symm_apply _ _),
    fun t i j => ?_⟩
  have h := hy t
  rw [add_zero] at h
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h i) j

/-- For a continuous skew-adjoint `B` there is a unitary `U` with `U(0) = 1` and `U' = -U B`. It
removes the commutator with `B`: the derivative of `U M U*` is `U (M' - [B, M]) U*`, for every
curve `M`. -/
theorem exists_unitary_transport {B : ℝ → Matrix n n 𝕜} (hB : Continuous B)
    (hskew : ∀ t, (B t)ᴴ = -B t) :
    ∃ U : ℝ → Matrix n n 𝕜, U 0 = 1 ∧ (∀ t, HasDerivAtEntries U (-(U t * B t)) t) ∧
      (∀ t, U t ∈ unitaryGroup n 𝕜) ∧
      ∀ (M : ℝ → Matrix n n 𝕜) (M' : Matrix n n 𝕜) (t : ℝ), HasDerivAtEntries M M' t →
        HasDerivAtEntries (fun s => U s * M s * (U s)ᴴ)
          (U t * (M' - (B t * M t - M t * B t)) * (U t)ᴴ) t := by
  obtain ⟨V, h0, hV⟩ := exists_hasDerivAtEntries_mul hB
  have hVs : ∀ t, HasDerivAtEntries (fun s => (V s)ᴴ) (-((V t)ᴴ * B t)) t := fun t =>
    (hV t).conjTranspose.congr_deriv (by rw [conjTranspose_mul, hskew, Matrix.mul_neg])
  have hunit : ∀ t, (V t)ᴴ * V t = 1 := fun t => by
    have d : ∀ s, HasDerivAtEntries (fun s => (V s)ᴴ * V s) 0 s := fun s =>
      ((hVs s).mul (hV s)).congr_deriv (by
        rw [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel])
    have h := eq_of_hasDerivAtEntries_zero d t 0
    simpa [h0] using h
  refine ⟨fun t => (V t)ᴴ, by simp [h0], hVs, fun t => ?_, fun M M' t hM => ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact hunit t
  · simp only [conjTranspose_conjTranspose]
    refine (((hVs t).mul hM).mul (hV t)).congr_deriv ?_
    noncomm_ring

/-- **A Lax pair with a skew-adjoint continuous `B` is a unitary motion**: `U L U* = L(0)` with a
unitary `U` that solves `U' = -U B`. -/
theorem IsLaxPair.exists_unitary {L B : ℝ → Matrix n n 𝕜} (h : IsLaxPair L B) (hB : Continuous B)
    (hskew : ∀ t, (B t)ᴴ = -B t) :
    ∃ U : ℝ → Matrix n n 𝕜, U 0 = 1 ∧ (∀ t, HasDerivAtEntries U (-(U t * B t)) t) ∧
      (∀ t, U t ∈ unitaryGroup n 𝕜) ∧ ∀ t, U t * L t * (U t)ᴴ = L 0 := by
  obtain ⟨U, h0, hU, hunit, htr⟩ := exists_unitary_transport hB hskew
  refine ⟨U, h0, hU, hunit, fun t => ?_⟩
  have d : ∀ s, HasDerivAtEntries (fun s => U s * L s * (U s)ᴴ) 0 s := fun s =>
    (htr L _ s (h s)).congr_deriv (by rw [sub_self, Matrix.mul_zero, Matrix.zero_mul])
  have e := eq_of_hasDerivAtEntries_zero d t 0
  simpa [h0] using e

end PhysicsMath.ClassicalMechanics.Integrable

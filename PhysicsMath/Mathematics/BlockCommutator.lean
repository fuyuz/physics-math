module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# The equation `[K, Y] = D` for a block off-diagonal `D`

Let `P` be an idempotent that commutes with `K`, in a finite-dimensional algebra. If nothing that is
block off-diagonal with respect to `P` commutes with `K`, then `[K, Y] = D` has a solution `Y` for
every block off-diagonal `D`, and `Y` depends on `K`, `P` and `D` as smoothly as these depend on a
parameter. The solution is the block off-diagonal part of `L⁻¹ D`, where
`L X = [K, Π X] + (X - Π X)` and `Π X = P X (1 - P) + (1 - P) X P`. Pure algebra and analysis; no
physical assumption is used.

For a self-adjoint `K` and the projection `P` on its eigenvalues below a gap the hypothesis says
that no eigenvalue occurs on both sides.

## Main definitions
- `offDiagonalPart P`: the map `Π`
- `IsBlockSeparated K P`: the hypotheses on `K` and `P`
- `offDiagonalSolution K P D`: the solution `Y`

## Main results
- `IsBlockSeparated.commutator_offDiagonalSolution`: `K Y - Y K = D`
- `offDiagonalPart_deriv`, `commutator_commutator_deriv`: the derivatives of `P` and of `K`
- `contDiffAt_offDiagonalSolution`, `continuousAt_offDiagonalSolution`: the dependence on
  parameters
-/

@[expose] public section

open ContinuousLinearMap
open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The block off-diagonal part `P X (1 - P) + (1 - P) X P` of `X`. -/
noncomputable def offDiagonalPart (P : A) : A →L[ℂ] A :=
  (mul ℂ A P).comp ((mul ℂ A).flip (1 - P)) + (mul ℂ A (1 - P)).comp ((mul ℂ A).flip P)

theorem offDiagonalPart_apply (P X : A) :
    offDiagonalPart P X = P * (X * (1 - P)) + (1 - P) * (X * P) := rfl

/-- The map `X ↦ [K, Π X] + (X - Π X)`, which is invertible if `K` separates the blocks. -/
noncomputable def commutatorOp (K P : A) : A →L[ℂ] A :=
  (mul ℂ A K - (mul ℂ A).flip K).comp (offDiagonalPart P) + (.id ℂ A - offDiagonalPart P)

theorem commutatorOp_apply (K P X : A) :
    commutatorOp K P X = K * offDiagonalPart P X - offDiagonalPart P X * K
      + (X - offDiagonalPart P X) := rfl

/-- `P` is an idempotent that commutes with `K`, and `K` commutes with no nonzero block
off-diagonal element: the two blocks of `K` share no spectrum. -/
structure IsBlockSeparated (K P : A) : Prop where
  /-- `P² = P`. -/
  idem : IsIdempotentElem P
  /-- `K` and `P` commute. -/
  comm : Commute K P
  /-- A block off-diagonal element that commutes with `K` vanishes. -/
  separated : ∀ Z, Commute K Z → P * Z * P = 0 → (1 - P) * Z * (1 - P) = 0 → Z = 0

/-- The solution `Y` of `[K, Y] = D`. -/
noncomputable def offDiagonalSolution (K P D : A) : A :=
  offDiagonalPart P (Ring.inverse (commutatorOp K P) D)

omit [NormedAlgebra ℂ A] in
private theorem mul_compl {P : A} (hP : IsIdempotentElem P) : P * (1 - P) = 0 := by
  rw [mul_sub, mul_one, hP.eq, sub_self]

omit [NormedAlgebra ℂ A] in
private theorem compl_mul {P : A} (hP : IsIdempotentElem P) : (1 - P) * P = 0 := by
  rw [sub_mul, one_mul, hP.eq, sub_self]

theorem mul_offDiagonalPart_mul {P : A} (hP : IsIdempotentElem P) (X : A) :
    P * offDiagonalPart P X * P = 0 := by
  simp only [offDiagonalPart_apply, mul_add, add_mul, mul_assoc, compl_mul hP, mul_zero,
    zero_add]
  rw [← mul_assoc P (1 - P), mul_compl hP, zero_mul]

theorem compl_mul_offDiagonalPart_mul_compl {P : A} (hP : IsIdempotentElem P) (X : A) :
    (1 - P) * offDiagonalPart P X * (1 - P) = 0 := by
  simp only [offDiagonalPart_apply, mul_add, add_mul, mul_assoc, mul_compl hP, mul_zero,
    add_zero]
  rw [← mul_assoc (1 - P) P, compl_mul hP, zero_mul]

theorem offDiagonalPart_offDiagonalPart {P : A} (hP : IsIdempotentElem P) (X : A) :
    offDiagonalPart P (offDiagonalPart P X) = offDiagonalPart P X := by
  have h1 := mul_offDiagonalPart_mul hP X
  have h2 := compl_mul_offDiagonalPart_mul_compl hP X
  set Z := offDiagonalPart P X
  rw [offDiagonalPart_apply]
  have h : Z = P * (Z * (1 - P)) + (1 - P) * (Z * P) + P * Z * P + (1 - P) * Z * (1 - P) := by
    noncomm_ring
  rw [h1, h2, add_zero, add_zero] at h
  exact h.symm

theorem offDiagonalPart_commutator {K P : A} (h : Commute K P) (X : A) :
    offDiagonalPart P (K * X - X * K) = K * offDiagonalPart P X - offDiagonalPart P X * K := by
  have hPK : ∀ Z, P * (K * Z) = K * (P * Z) := fun Z => by
    rw [← mul_assoc, ← h.eq, mul_assoc]
  have hQK : ∀ Z, (1 - P) * (K * Z) = K * ((1 - P) * Z) := fun Z => by
    rw [sub_mul, sub_mul, one_mul, one_mul, hPK, mul_sub]
  simp only [offDiagonalPart_apply, sub_mul, mul_sub, add_mul, mul_add, mul_assoc K, hPK, hQK,
    mul_assoc, ← h.eq]
  noncomm_ring

/-- The block off-diagonal part of `L X` is `[K, Π X]`. -/
theorem offDiagonalPart_commutatorOp {K P : A} (hP : IsIdempotentElem P) (h : Commute K P)
    (X : A) :
    offDiagonalPart P (commutatorOp K P X)
      = K * offDiagonalPart P X - offDiagonalPart P X * K := by
  rw [commutatorOp_apply, map_add, map_sub (offDiagonalPart P) X,
    offDiagonalPart_commutator h, offDiagonalPart_offDiagonalPart hP, sub_self, add_zero]

namespace IsBlockSeparated

variable {K P D : A} [FiniteDimensional ℂ A]

theorem isUnit_commutatorOp (h : IsBlockSeparated K P) : IsUnit (commutatorOp K P) := by
  have : CompleteSpace A := FiniteDimensional.completeSpace ℂ A
  have hinj : Function.Injective (commutatorOp K P) := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    have h1 : K * offDiagonalPart P X - offDiagonalPart P X * K = 0 := by
      rw [← offDiagonalPart_commutatorOp h.idem h.comm, hX, map_zero]
    have h2 : offDiagonalPart P X = 0 :=
      h.separated _ (sub_eq_zero.1 h1) (mul_offDiagonalPart_mul h.idem X)
        (compl_mul_offDiagonalPart_mul_compl h.idem X)
    rwa [commutatorOp_apply, h2, mul_zero, zero_mul, sub_zero, sub_zero, zero_add] at hX
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hinj, LinearMap.surjective_of_injective (f := (commutatorOp K P).toLinearMap) hinj⟩

/-- **The solution of the commutator equation**: `[K, Y] = D` for a block off-diagonal `D`. -/
theorem commutator_offDiagonalSolution (h : IsBlockSeparated K P)
    (hD : offDiagonalPart P D = D) :
    K * offDiagonalSolution K P D - offDiagonalSolution K P D * K = D := by
  have : CompleteSpace A := FiniteDimensional.completeSpace ℂ A
  have h1 : commutatorOp K P (Ring.inverse (commutatorOp K P) D) = D := by
    have h2 := DFunLike.congr_fun (Ring.mul_inverse_cancel _ h.isUnit_commutatorOp) D
    rwa [mul_apply_eq_comp, one_apply_eq_self] at h2
  rw [offDiagonalSolution, ← offDiagonalPart_commutatorOp h.idem h.comm, h1, hD]

end IsBlockSeparated

omit [NormedAlgebra ℂ A] in
/-- A derivative `P'` of a family of idempotents has no block diagonal part: `P P' P = 0`. -/
theorem mul_deriv_mul_eq_zero {P P' : A} (hP : IsIdempotentElem P) (h : P' = P' * P + P * P') :
    P * P' * P = 0 := by
  have h1 : P * P' * P = P * P' * P + P * P' * P := by
    conv_lhs => rw [h]
    rw [mul_add, add_mul]
    simp only [mul_assoc, hP.eq]
    rw [← mul_assoc P P, hP.eq]
  exact left_eq_add.mp h1

/-- A derivative of a family of idempotents is block off-diagonal. -/
theorem offDiagonalPart_deriv {P P' : A} (hP : IsIdempotentElem P) (h : P' = P' * P + P * P') :
    offDiagonalPart P P' = P' := by
  have h0 := mul_deriv_mul_eq_zero hP h
  have h1 : P * (P' * (1 - P)) = P * P' := by
    rw [mul_sub, mul_one, mul_sub, ← mul_assoc P P' P, h0, sub_zero]
  have h2 : (1 - P) * (P' * P) = P' * P := by
    rw [sub_mul, one_mul, ← mul_assoc, h0, sub_zero]
  rw [offDiagonalPart_apply, h1, h2, add_comm, ← h]

omit [NormedAlgebra ℂ A] in
/-- **The block off-diagonal part of the derivative of `K`**: if `[K, P] = 0`, then
`[K, [P, P']] = K' - (P K' P + (1 - P) K' (1 - P))`. -/
theorem commutator_commutator_deriv {K K' P P' : A} (hP : IsIdempotentElem P) (h : Commute K P)
    (hK' : K' * P + K * P' = P' * K + P * K') :
    K * (P * P' - P' * P) - (P * P' - P' * P) * K
      = K' - (P * K' * P + (1 - P) * K' * (1 - P)) := by
  have h1 : K * P' = P' * K + P * K' - K' * P := by
    rw [← hK', add_sub_cancel_left]
  have h2 : P * (K * P') = P * (P' * K) + P * K' - P * K' * P := by
    rw [h1, mul_sub, mul_add, ← mul_assoc P P K', hP.eq, ← mul_assoc P K' P]
  have h3 : K * P' * P = P' * P * K + P * K' * P - K' * P := by
    rw [h1, sub_mul, add_mul, mul_assoc K' P P, hP.eq, mul_assoc P' K P, h.eq, ← mul_assoc]
  have h4 : K * (P * P') = P * (K * P') := by
    rw [← mul_assoc, h.eq, mul_assoc]
  have h6 : P * P' * K = P * (P' * K) := mul_assoc _ _ _
  rw [mul_sub, sub_mul, h4, h2, ← mul_assoc K P' P, h3, h6]
  noncomm_ring


section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K P D : E → A} {x : E}

theorem contDiffAt_offDiagonalSolution [FiniteDimensional ℂ A] {n : ℕ∞ω}
    (h : IsBlockSeparated (K x) (P x)) (hK : ContDiffAt ℝ n K x) (hP : ContDiffAt ℝ n P x)
    (hD : ContDiffAt ℝ n D x) :
    ContDiffAt ℝ n (fun y => offDiagonalSolution (K y) (P y) (D y)) x := by
  have : CompleteSpace A := FiniteDimensional.completeSpace ℂ A
  have hm : ∀ {f : E → A}, ContDiffAt ℝ n f x →
      ContDiffAt ℝ n (fun y => mul ℂ A (f y)) x := fun hf =>
    ((mul ℂ A).contDiff.restrict_scalars ℝ).contDiffAt.comp x hf
  have hf : ∀ {f : E → A}, ContDiffAt ℝ n f x →
      ContDiffAt ℝ n (fun y => (mul ℂ A).flip (f y)) x := fun hf =>
    (((mul ℂ A).flip).contDiff.restrict_scalars ℝ).contDiffAt.comp x hf
  have hc : ContDiff ℝ n fun p : (A →L[ℂ] A) × (A →L[ℂ] A) => p.1.comp p.2 :=
    (isBoundedBilinearMap_comp (𝕜 := ℂ) (E := A) (F := A) (G := A)).contDiff.restrict_scalars ℝ
  have ha : ContDiff ℝ n fun p : (A →L[ℂ] A) × A => p.1 p.2 :=
    (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := A) (F := A)).contDiff.restrict_scalars ℝ
  have hcomp : ∀ {F G : E → A →L[ℂ] A}, ContDiffAt ℝ n F x → ContDiffAt ℝ n G x →
      ContDiffAt ℝ n (fun y => (F y).comp (G y)) x := fun hF hG =>
    hc.contDiffAt.comp x (hF.prodMk hG)
  have happ : ∀ {F : E → A →L[ℂ] A} {G : E → A}, ContDiffAt ℝ n F x → ContDiffAt ℝ n G x →
      ContDiffAt ℝ n (fun y => F y (G y)) x := fun hF hG => ha.contDiffAt.comp x (hF.prodMk hG)
  have hQ : ContDiffAt ℝ n (fun y => 1 - P y) x := contDiffAt_const.sub hP
  have hOff : ContDiffAt ℝ n (fun y => offDiagonalPart (P y)) x :=
    (hcomp (hm hP) (hf hQ)).add (hcomp (hm hQ) (hf hP))
  have hL : ContDiffAt ℝ n (fun y => commutatorOp (K y) (P y)) x :=
    (hcomp ((hm hK).sub (hf hK)) hOff).add (contDiffAt_const.sub hOff)
  have hinv : ContDiffAt ℝ n (fun y => Ring.inverse (commutatorOp (K y) (P y))) x := by
    obtain ⟨u, hu⟩ := h.isUnit_commutatorOp
    have hu' : ContDiffAt ℝ n Ring.inverse (commutatorOp (K x) (P x)) := by
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    exact hu'.comp x hL
  exact happ hOff (happ hinv hD)

theorem continuousAt_offDiagonalSolution [FiniteDimensional ℂ A] {X : Type*}
    [TopologicalSpace X] {K P D : X → A} {s : Set X} {x : X}
    (h : IsBlockSeparated (K x) (P x)) (hK : ContinuousWithinAt K s x)
    (hP : ContinuousWithinAt P s x) (hD : ContinuousWithinAt D s x) :
    ContinuousWithinAt (fun y => offDiagonalSolution (K y) (P y) (D y)) s x := by
  have : CompleteSpace A := FiniteDimensional.completeSpace ℂ A
  have hm : ∀ {f : X → A}, ContinuousWithinAt f s x →
      ContinuousWithinAt (fun y => mul ℂ A (f y)) s x := fun hf =>
    (mul ℂ A).continuous.continuousAt.comp_continuousWithinAt hf
  have hf : ∀ {f : X → A}, ContinuousWithinAt f s x →
      ContinuousWithinAt (fun y => (mul ℂ A).flip (f y)) s x := fun hf =>
    (mul ℂ A).flip.continuous.continuousAt.comp_continuousWithinAt hf
  have hQ : ContinuousWithinAt (fun y => 1 - P y) s x := continuousWithinAt_const.sub hP
  have hOff : ContinuousWithinAt (fun y => offDiagonalPart (P y)) s x :=
    ((hm hP).clm_comp (hf hQ)).add ((hm hQ).clm_comp (hf hP))
  have hL : ContinuousWithinAt (fun y => commutatorOp (K y) (P y)) s x :=
    (((hm hK).sub (hf hK)).clm_comp hOff).add (continuousWithinAt_const.sub hOff)
  have hinv : ContinuousWithinAt (fun y => Ring.inverse (commutatorOp (K y) (P y))) s x := by
    obtain ⟨u, hu⟩ := h.isUnit_commutatorOp
    have hu' : ContinuousAt Ring.inverse (commutatorOp (K x) (P x)) := by
      rw [← hu]
      exact NormedRing.inverse_continuousAt u
    exact ContinuousAt.comp_continuousWithinAt (f := fun y => commutatorOp (K y) (P y)) hu' hL
  exact hOff.clm_apply (hinv.clm_apply hD)

/-- A field `Z` that is the solution for `D = [P, K']` is continuous if `K`, `P` and `K'` are. -/
theorem continuousOn_offDiagonalSolution [FiniteDimensional ℂ A] {X : Type*}
    [TopologicalSpace X] {K P K' Z : X → A} {s : Set X} (h : ∀ x ∈ s, IsBlockSeparated (K x) (P x))
    (hK : ContinuousOn K s) (hP : ContinuousOn P s) (hK' : ContinuousOn K' s)
    (hZ : ∀ x ∈ s, Z x = offDiagonalSolution (K x) (P x) (P x * K' x - K' x * P x)) :
    ContinuousOn Z s := fun x hx =>
  (continuousAt_offDiagonalSolution (h x hx) (hK x hx) (hP x hx)
    (((hP x hx).mul (hK' x hx)).sub ((hK' x hx).mul (hP x hx)))).congr hZ (hZ x hx)

end Smooth

end PhysicsMath.Mathematics

module

public import Mathlib.Algebra.Ring.Commute
public import PhysicsMath.QuantumMechanics.Foundations.Basic

/-!
# Angular momentum

An angular momentum is a triple of observables `J₁, J₂, J₃` with `[J₁, J₂] = iħ J₃` and the two
relations obtained by cyclic permutation. This is a description of a particular system, not a
physical law: it says that the system has three observables with these commutators (physically, the
generators of its rotations, see `Rotations`), and no postulate is added. Spin, orbital angular
momentum and their sums are all of this kind. The representation is **not** assumed to be
irreducible.

The components are numbered `0, 1, 2` in Lean, so `J 0, J 1, J 2` are `J₁, J₂, J₃`.

## Main definitions
- `Triple ħ H`: the three observables and their commutation relations
- `Triple.sq`: the square `J² = J₁² + J₂² + J₃²` of the total angular momentum
- `Triple.raise`, `Triple.lower`: the ladder operators `J_± = J₁ ± i J₂`

## Main results
- `Triple.commute_sq`: `J²` commutes with every component
- `Triple.lie_third_raise`, `lie_third_lower`, `lie_raise_lower`: the ladder relations
- `Triple.norm_sq_raise`, `norm_sq_lower`:
  `‖J_± ψ‖² = ħ² (j(j+1) - m(m±1)) ‖ψ‖²` on a common eigenvector of `J²` and `J₃`

## Not covered
Orbital angular momentum `x × p` (it needs unbounded operators) and infinite-dimensional systems in
which the components are unbounded: the observables here are bounded.

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §3.1, §3.5
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.AngularMomentum

open Foundations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An angular momentum of a system with state space `H`: three observables that satisfy the
commutation relations of the generators of rotations. -/
structure Triple (ħ : ℝ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The three components `J₁, J₂, J₃`, numbered `0, 1, 2`. -/
  obs : Fin 3 → Observable H
  /-- The reduced Planck constant is positive. -/
  hbar_pos : 0 < ħ
  /-- `[J₁, J₂] = iħ J₃`. -/
  comm₁₂ : ⁅(obs 0 : H →L[ℂ] H), (obs 1 : H →L[ℂ] H)⁆ = (Complex.I * ħ) • (obs 2 : H →L[ℂ] H)
  /-- `[J₂, J₃] = iħ J₁`. -/
  comm₂₃ : ⁅(obs 1 : H →L[ℂ] H), (obs 2 : H →L[ℂ] H)⁆ = (Complex.I * ħ) • (obs 0 : H →L[ℂ] H)
  /-- `[J₃, J₁] = iħ J₂`. -/
  comm₃₁ : ⁅(obs 2 : H →L[ℂ] H), (obs 0 : H →L[ℂ] H)⁆ = (Complex.I * ħ) • (obs 1 : H →L[ℂ] H)

namespace Triple

variable {ħ : ℝ} (A : Triple ħ H)

/-- The component `J_k` as an operator. -/
noncomputable abbrev J (k : Fin 3) : H →L[ℂ] H := (A.obs k : H →L[ℂ] H)

/-- The square `J² = J₁² + J₂² + J₃²` of the angular momentum. -/
noncomputable def sq : H →L[ℂ] H := A.J 0 * A.J 0 + A.J 1 * A.J 1 + A.J 2 * A.J 2

/-- The raising operator `J₊ = J₁ + i J₂`: it increases the third component by `ħ`. -/
noncomputable def raise : H →L[ℂ] H := A.J 0 + Complex.I • A.J 1

/-- The lowering operator `J₋ = J₁ - i J₂`: it decreases the third component by `ħ`. -/
noncomputable def lower : H →L[ℂ] H := A.J 0 - Complex.I • A.J 1

/-- The reduced Planck constant is not zero. -/
theorem hbar_ne_zero (A : Triple ħ H) : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr A.hbar_pos.ne'

/-- `J₁ J₂ = J₂ J₁ + iħ J₃`. -/
theorem mul₁₂ : A.J 0 * A.J 1 = A.J 1 * A.J 0 + (Complex.I * ħ) • A.J 2 := by
  have h : A.J 0 * A.J 1 - A.J 1 * A.J 0 = (Complex.I * ħ) • A.J 2 := A.comm₁₂
  rw [← h]; abel

/-- `J₂ J₃ = J₃ J₂ + iħ J₁`. -/
theorem mul₂₃ : A.J 1 * A.J 2 = A.J 2 * A.J 1 + (Complex.I * ħ) • A.J 0 := by
  have h : A.J 1 * A.J 2 - A.J 2 * A.J 1 = (Complex.I * ħ) • A.J 0 := A.comm₂₃
  rw [← h]; abel

/-- `J₃ J₁ = J₁ J₃ + iħ J₂`. -/
theorem mul₃₁ : A.J 2 * A.J 0 = A.J 0 * A.J 2 + (Complex.I * ħ) • A.J 1 := by
  have h : A.J 2 * A.J 0 - A.J 0 * A.J 2 = (Complex.I * ħ) • A.J 1 := A.comm₃₁
  rw [← h]; abel

/-- The square of the angular momentum commutes with each of its components. -/
theorem commute_sq (k : Fin 3) : Commute A.sq (A.J k) := by
  have key : ∀ a b c : H →L[ℂ] H, ∀ z : ℂ, a * c = c * a + z • b → b * c = c * b - z • a →
      Commute (a * a + b * b) c := by
    intro a b c z h1 h2
    have ha : a * a * c = c * (a * a) + z • (a * b + b * a) := by
      rw [mul_assoc, h1, mul_add, ← mul_assoc, h1, add_mul, smul_mul_assoc, mul_smul_comm,
        smul_add, mul_assoc]
      abel
    have hb : b * b * c = c * (b * b) - z • (a * b + b * a) := by
      rw [mul_assoc, h2, mul_sub, ← mul_assoc, h2, sub_mul, smul_mul_assoc, mul_smul_comm,
        smul_add, mul_assoc]
      abel
    change (a * a + b * b) * c = c * (a * a + b * b)
    rw [add_mul, mul_add, ha, hb]
    abel
  have h12 := A.mul₁₂
  have h23 := A.mul₂₃
  have h31 := A.mul₃₁
  fin_cases k
  · have h : Commute (A.J 1 * A.J 1 + A.J 2 * A.J 2) (A.J 0) :=
      key (A.J 1) (A.J 2) (A.J 0) (-(Complex.I * ħ))
        (by rw [h12, neg_smul]; abel) (by rw [h31, neg_smul, sub_neg_eq_add])
    have h0 : Commute (A.J 0 * A.J 0) (A.J 0) := (Commute.refl _).mul_left (Commute.refl _)
    change Commute A.sq (A.J 0)
    rw [sq, add_assoc]
    exact h0.add_left h
  · have h : Commute (A.J 2 * A.J 2 + A.J 0 * A.J 0) (A.J 1) :=
      key (A.J 2) (A.J 0) (A.J 1) (-(Complex.I * ħ))
        (by rw [h23, neg_smul]; abel) (by rw [h12, neg_smul, sub_neg_eq_add])
    have h1 : Commute (A.J 1 * A.J 1) (A.J 1) := (Commute.refl _).mul_left (Commute.refl _)
    change Commute A.sq (A.J 1)
    have : A.sq = A.J 1 * A.J 1 + (A.J 2 * A.J 2 + A.J 0 * A.J 0) := by rw [sq]; abel
    rw [this]
    exact h1.add_left h
  · have h : Commute (A.J 0 * A.J 0 + A.J 1 * A.J 1) (A.J 2) :=
      key (A.J 0) (A.J 1) (A.J 2) (-(Complex.I * ħ))
        (by rw [h31, neg_smul]; abel) (by rw [h23, neg_smul, sub_neg_eq_add])
    have h2 : Commute (A.J 2 * A.J 2) (A.J 2) := (Commute.refl _).mul_left (Commute.refl _)
    change Commute A.sq (A.J 2)
    rw [sq]
    exact h.add_left h2

/-- `J²` commutes with `J₊`. -/
theorem commute_sq_raise : Commute A.sq A.raise :=
  (A.commute_sq 0).add_right ((A.commute_sq 1).smul_right _)

/-- `J²` commutes with `J₋`. -/
theorem commute_sq_lower : Commute A.sq A.lower :=
  (A.commute_sq 0).sub_right ((A.commute_sq 1).smul_right _)

/-- `[J₃, J₊] = ħ J₊`. -/
theorem lie_third_raise : ⁅A.J 2, A.raise⁆ = (ħ : ℂ) • A.raise := by
  have h1 : ⁅A.J 2, A.J 1⁆ = -((Complex.I * ħ) • A.J 0) := by
    rw [← A.comm₂₃]; simp only [Ring.lie_def]; abel
  have h2 : ⁅A.J 2, A.raise⁆ = ⁅A.J 2, A.J 0⁆ + Complex.I • ⁅A.J 2, A.J 1⁆ := by
    simp only [raise, Ring.lie_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  rw [h2, h1, A.comm₃₁, raise, smul_neg, smul_smul, smul_add, smul_smul, ← mul_assoc,
    Complex.I_mul_I, neg_one_mul, neg_smul, neg_neg, mul_comm (ħ : ℂ) Complex.I, add_comm]

/-- `[J₃, J₋] = -ħ J₋`. -/
theorem lie_third_lower : ⁅A.J 2, A.lower⁆ = -((ħ : ℂ) • A.lower) := by
  have h1 : ⁅A.J 2, A.J 1⁆ = -((Complex.I * ħ) • A.J 0) := by
    rw [← A.comm₂₃]; simp only [Ring.lie_def]; abel
  have h2 : ⁅A.J 2, A.lower⁆ = ⁅A.J 2, A.J 0⁆ - Complex.I • ⁅A.J 2, A.J 1⁆ := by
    simp only [lower, Ring.lie_def, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  rw [h2, h1, A.comm₃₁, lower, smul_neg, smul_smul, smul_sub, smul_smul, ← mul_assoc,
    Complex.I_mul_I, neg_one_mul, neg_smul, neg_neg, mul_comm (ħ : ℂ) Complex.I]
  abel

/-- `[J₊, J₋] = 2ħ J₃`. -/
theorem lie_raise_lower : ⁅A.raise, A.lower⁆ = (2 * ħ : ℂ) • A.J 2 := by
  have h : ⁅A.raise, A.lower⁆ = -((2 * Complex.I) • ⁅A.J 0, A.J 1⁆) := by
    simp only [raise, lower, Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc, smul_sub, smul_smul]
    module
  rw [h, A.comm₁₂, smul_smul, ← neg_smul]
  congr 1
  linear_combination (-2 * (ħ : ℂ)) * Complex.I_sq

/-- `J₋ J₊ = J² - J₃² - ħ J₃`. -/
theorem lower_mul_raise :
    A.lower * A.raise = A.sq - A.J 2 * A.J 2 - (ħ : ℂ) • A.J 2 := by
  have h : A.lower * A.raise
      = A.J 0 * A.J 0 + A.J 1 * A.J 1 + Complex.I • ⁅A.J 0, A.J 1⁆ := by
    simp only [raise, lower, Ring.lie_def, mul_add, sub_mul, mul_smul_comm, smul_mul_assoc,
      smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
    module
  rw [h, A.comm₁₂, smul_smul, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_smul, sq]
  abel

/-- `J₊ J₋ = J² - J₃² + ħ J₃`. -/
theorem raise_mul_lower :
    A.raise * A.lower = A.sq - A.J 2 * A.J 2 + (ħ : ℂ) • A.J 2 := by
  have h : A.raise * A.lower
      = A.J 0 * A.J 0 + A.J 1 * A.J 1 - Complex.I • ⁅A.J 0, A.J 1⁆ := by
    simp only [raise, lower, Ring.lie_def, add_mul, mul_sub, mul_smul_comm, smul_mul_assoc,
      smul_sub]
    match_scalars <;> simp
  rw [h, A.comm₁₂, smul_smul, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_smul, sq]
  abel

/-- The components are symmetric with respect to the inner product. -/
theorem inner_J (k : Fin 3) (v w : H) : ⟪A.J k v, w⟫_ℂ = ⟪v, A.J k w⟫_ℂ :=
  (A.obs k).2.isSymmetric v w

/-- `J₋` is the adjoint of `J₊`. -/
theorem inner_raise (v w : H) : ⟪A.raise v, w⟫_ℂ = ⟪v, A.lower w⟫_ℂ := by
  simp only [raise, lower, add_apply, sub_apply, smul_apply, inner_add_left, inner_sub_right,
    inner_smul_left, inner_smul_right, A.inner_J, Complex.conj_I]
  ring

/-- `J₊` is the adjoint of `J₋`. -/
theorem inner_lower (v w : H) : ⟪A.lower v, w⟫_ℂ = ⟪v, A.raise w⟫_ℂ := by
  rw [← inner_conj_symm, ← A.inner_raise, inner_conj_symm]

/-- The common eigenvalue equations `J² v = ħ² j(j+1) v` and `J₃ v = ħm v`. -/
structure IsEigenvector (j m : ℝ) (v : H) : Prop where
  /-- `v` is an eigenvector of `J²`. -/
  sq_apply : A.sq v = ((ħ ^ 2 * (j * (j + 1)) : ℝ) : ℂ) • v
  /-- `v` is an eigenvector of `J₃`. -/
  third_apply : A.J 2 v = ((ħ * m : ℝ) : ℂ) • v

variable {A}

omit [CompleteSpace H] in
/-- If `⟨w, w⟩ = ⟨v, c v⟩` with `c` real, then `‖w‖² = c ‖v‖²`. -/
private theorem norm_sq_of_inner {v w : H} {c : ℝ} (h : ⟪w, w⟫_ℂ = ⟪v, (c : ℂ) • v⟫_ℂ) :
    ‖w‖ ^ 2 = c * ‖v‖ ^ 2 := by
  have h' := congrArg Complex.re h
  rw [inner_smul_right, Complex.re_ofReal_mul] at h'
  simp only [← RCLike.re_to_complex, inner_self_eq_norm_sq] at h'
  exact h'

/-- `‖J₊ v‖² = ħ² (j(j+1) - m(m+1)) ‖v‖²`. -/
theorem norm_sq_raise {j m : ℝ} {v : H} (h : A.IsEigenvector j m v) :
    ‖A.raise v‖ ^ 2 = ħ ^ 2 * (j * (j + 1) - m * (m + 1)) * ‖v‖ ^ 2 := by
  refine norm_sq_of_inner ?_
  rw [A.inner_raise, ← mul_apply_eq_comp, A.lower_mul_raise]
  congr 1
  simp only [sub_apply, smul_apply, mul_apply_eq_comp, h.sq_apply, h.third_apply, map_smul,
    smul_smul, ← sub_smul]
  congr 1
  push_cast
  ring

/-- `‖J₋ v‖² = ħ² (j(j+1) - m(m-1)) ‖v‖²`. -/
theorem norm_sq_lower {j m : ℝ} {v : H} (h : A.IsEigenvector j m v) :
    ‖A.lower v‖ ^ 2 = ħ ^ 2 * (j * (j + 1) - m * (m - 1)) * ‖v‖ ^ 2 := by
  refine norm_sq_of_inner ?_
  rw [A.inner_lower, ← mul_apply_eq_comp, A.raise_mul_lower]
  congr 1
  simp only [add_apply, sub_apply, smul_apply, mul_apply_eq_comp, h.sq_apply, h.third_apply,
    map_smul, smul_smul, ← sub_smul, ← add_smul]
  congr 1
  push_cast
  ring

end Triple

end PhysicsMath.QuantumMechanics.AngularMomentum

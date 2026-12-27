module

public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import PhysicsMath.Mathematics.OrthonormalFrame
public import PhysicsMath.QuantumMechanics.AngularMomentum.Representations
public import PhysicsMath.QuantumMechanics.AngularMomentum.Uncertainty

/-!
# Rotations

The unitary operator of the rotation about the unit vector `n` by the angle `θ` is
`U(n, θ) = exp(-iθ n·J/ħ)`. This is the definition of how the states of the system are rotated: it
is the part of the description of the system that the name "angular momentum" refers to.

A rotation by `2π` is `(-1)^(2j)` on the states with `J² = ħ² j(j+1)`: it is `1` for integer `j`
and `-1` for half-integer `j`, in particular for spin `1/2`.

## Main definitions
- `Triple.dot n`: the component `n·J`
- `Triple.rotation n θ`: the unitary operator `exp(-iθ n·J/ħ)`
- `Triple.rotateFrame`: the angular momentum formed by the components of `J` along the vectors of a
  right-handed orthonormal frame

## Main results
- `Triple.lie_dot`: `[a·J, b·J] = iħ (a × b)·J`
- `Triple.rotation_mem_unitary`, `rotation_add`: rotations about one axis form a unitary group
- `Triple.rotation_two_pi`: `U(n, 2π) = (-1)^(2j)` on the eigenspace of `J²`
- `Triple.rotation_two_pi_spinRep`: the same for the whole representation `j = n/2`
- `Triple.expectation_rotation_third`: `(⟨J₁⟩, ⟨J₂⟩, ⟨J₃⟩)` rotates as a vector under rotations
  about the third axis

## Not covered
The composition of rotations about different axes, that is, the representation of the group
`SU(2)`, and the vector property for a general axis.

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §3.1, §3.2
-/

@[expose] public section

open scoped InnerProductSpace
open Matrix NormedSpace

namespace PhysicsMath.QuantumMechanics.AngularMomentum.Triple

open Foundations Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {ħ : ℝ} (A : Triple ħ H)

/-- The component `n·J = n₁J₁ + n₂J₂ + n₃J₃` of the angular momentum along `n`. -/
noncomputable def dot (n : Fin 3 → ℝ) : H →L[ℂ] H := ∑ k, (n k : ℂ) • A.J k

/-- **The rotation** about the axis `n` (a unit vector) by the angle `θ`:
`U(n, θ) = exp(-iθ n·J/ħ)`. -/
noncomputable def rotation (n : Fin 3 → ℝ) (θ : ℝ) : H →L[ℂ] H :=
  exp ((-(Complex.I * θ / ħ)) • A.dot n)

omit [FiniteDimensional ℂ H] in
/-- `n·J` is self-adjoint. -/
theorem isSelfAdjoint_dot (n : Fin 3 → ℝ) : IsSelfAdjoint (A.dot n) := by
  refine isSelfAdjoint_sum _ fun k _ => IsSelfAdjoint.smul ?_ (A.obs k).2
  exact Complex.conj_ofReal _

omit [FiniteDimensional ℂ H] in
/-- **Rotations are unitary.** -/
theorem rotation_mem_unitary (n : Fin 3 → ℝ) (θ : ℝ) : A.rotation n θ ∈ unitary (H →L[ℂ] H) := by
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ _
  refine exp_mem_unitary_of_mem_skewAdjoint ((A.isSelfAdjoint_dot n).smul_mem_skewAdjoint ?_)
  rw [skewAdjoint.mem_iff, star_neg, Complex.star_def, map_div₀, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_ofReal, neg_mul, neg_div, neg_neg]

omit [FiniteDimensional ℂ H] in
/-- Rotations about the same axis add their angles. -/
theorem rotation_add (n : Fin 3 → ℝ) (θ φ : ℝ) :
    A.rotation n (θ + φ) = A.rotation n θ * A.rotation n φ := by
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [rotation, rotation, rotation, ← exp_add_of_commute, ← add_smul]
  · congr 2
    push_cast
    ring
  · exact ((Commute.refl _).smul_left _).smul_right _

omit [FiniteDimensional ℂ H] in
/-- **Commutator of two components**: `[a·J, b·J] = iħ (a × b)·J`. -/
theorem lie_dot (a b : Fin 3 → ℝ) : ⁅A.dot a, A.dot b⁆ = (Complex.I * ħ) • A.dot (a ⨯₃ b) := by
  simp only [dot, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [A.mul₁₂, A.mul₂₃, A.mul₃₁]
  push_cast
  module

/-- **The components along a right-handed frame** `e` again form an angular momentum. -/
noncomputable def rotateFrame (e : Fin 3 → Fin 3 → ℝ) (h₀ : e 0 ⨯₃ e 1 = e 2)
    (h₁ : e 1 ⨯₃ e 2 = e 0) (h₂ : e 2 ⨯₃ e 0 = e 1) : Triple ħ H where
  obs k := ⟨A.dot (e k), A.isSelfAdjoint_dot (e k)⟩
  hbar_pos := A.hbar_pos
  comm₁₂ := (A.lie_dot _ _).trans (by rw [h₀])
  comm₂₃ := (A.lie_dot _ _).trans (by rw [h₁])
  comm₃₁ := (A.lie_dot _ _).trans (by rw [h₂])

omit [FiniteDimensional ℂ H] in
/-- The square of the angular momentum does not depend on the orthonormal frame. -/
theorem sq_rotateFrame (e : Fin 3 → Fin 3 → ℝ) (h₀ : e 0 ⨯₃ e 1 = e 2)
    (h₁ : e 1 ⨯₃ e 2 = e 0) (h₂ : e 2 ⨯₃ e 0 = e 1)
    (horth : ∀ k l, e k ⬝ᵥ e l = if k = l then 1 else 0) :
    (A.rotateFrame e h₀ h₁ h₂).sq = A.sq := by
  have hsq : ∀ B : Triple ħ H, B.sq = ∑ k, B.J k * B.J k := fun B => by
    rw [Fin.sum_univ_three, sq]
  have h : ∀ k, (A.rotateFrame e h₀ h₁ h₂).J k = ∑ a, (e k a : ℂ) • A.J a := fun k => rfl
  have horth' : ∀ a b, ∑ k, (e k a : ℂ) * (e k b : ℂ) = if a = b then 1 else 0 := fun a b => by
    have h := congrArg (fun x : ℝ => (x : ℂ)) (sum_mul_of_orthonormal e horth a b)
    simpa [Complex.ofReal_sum, apply_ite] using h
  rw [hsq, hsq]
  simp only [h, Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, horth', ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

omit [CompleteSpace H] in
/-- The exponential of an operator acts on an eigenvector by the exponential of the eigenvalue. -/
theorem exp_apply_of_apply_eq_smul (T : H →L[ℂ] H) {a : ℂ} {v : H} (h : T v = a • v) :
    exp T v = Complex.exp a • v := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have hpow : ∀ m : ℕ, (T ^ m) v = a ^ m • v := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_apply_eq_comp, h, map_smul, ih, smul_smul, pow_succ']
  have h1 := (exp_series_hasSum_exp' (𝕂 := ℂ) T).mapL (ContinuousLinearMap.apply ℂ H v)
  have h2 := (exp_series_hasSum_exp' (𝕂 := ℂ) a).smul_const v
  rw [← Complex.exp_eq_exp_ℂ] at h2
  refine h1.unique (h2.congr_fun fun m => ?_)
  rw [ContinuousLinearMap.apply_apply, smul_apply, hpow, smul_smul, smul_eq_mul]

/-- **A rotation by `2π`** is `(-1)^(2j)` on the states with `J² = ħ² j(j+1)`, `j = n/2`: the
identity for integer `j` and minus the identity for half-integer `j`. -/
theorem rotation_two_pi {m : Fin 3 → ℝ} (hm : m ⬝ᵥ m = 1) {n : ℕ} {v : H}
    (hv : A.sq v = casimir ħ n • v) : A.rotation m (2 * Real.pi) v = (-1 : ℂ) ^ n • v := by
  obtain ⟨e, he, h₀, h₁, h₂, horth⟩ := exists_rightHandedFrame m hm
  set B := A.rotateFrame e h₀ h₁ h₂ with hB
  have hsq : B.sq = A.sq := A.sq_rotateFrame e h₀ h₁ h₂ horth
  have h3 : B.J 2 = A.dot m := by
    change A.dot (e 2) = _
    rw [he]
  set V := Module.End.eigenspace (B.sq : H →ₗ[ℂ] H) (casimir ħ n) with hVdef
  have hV : B.IsMultipletSpace (casimir ħ n) V := B.isMultipletSpace_eigenspace _
  have hsymm : ((B.J 2 : H →ₗ[ℂ] H).restrict (hV.mem 2)).IsSymmetric :=
    LinearMap.IsSymmetric.restrict_invariant (B.obs 2).2.isSymmetric (hV.mem 2)
  have key : ((A.rotation m (2 * Real.pi) : H →ₗ[ℂ] H).comp V.subtype)
      = (-1 : ℂ) ^ n • V.subtype := by
    refine (hsymm.eigenvectorBasis rfl).toBasis.ext fun i => ?_
    set w := hsymm.eigenvectorBasis rfl i with hw
    have hw0 : (w : H) ≠ 0 := fun h =>
      (hsymm.eigenvectorBasis rfl).orthonormal.ne_zero i (Subtype.ext h)
    have heig : B.J 2 (w : H) = (hsymm.eigenvalues rfl i : ℂ) • (w : H) :=
      congrArg Subtype.val (hsymm.apply_eigenvectorBasis rfl i)
    obtain ⟨k, hk, hν⟩ := hV.third_eigenvalue w.2 hw0 heig
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, Submodule.subtype_apply,
      ContinuousLinearMap.coe_coe, LinearMap.smul_apply, ← hw]
    have hX : ((-(Complex.I * (2 * Real.pi : ℝ) / ħ)) • A.dot m) (w : H)
        = ((k : ℂ) * (2 * Real.pi * Complex.I) - (n : ℂ) * (Real.pi * Complex.I)) • (w : H) := by
      rw [smul_apply, ← h3, heig, hν, smul_smul]
      congr 1
      have hħ : (ħ : ℂ) ≠ 0 := A.hbar_ne_zero
      push_cast
      field_simp
      ring
    rw [rotation, exp_apply_of_apply_eq_smul _ hX, Complex.exp_sub,
      Complex.exp_nat_mul_two_pi_mul_I,
      Complex.exp_natCast_mul, Complex.exp_pi_mul_I, one_div, ← inv_pow, inv_neg_one]
  have hvV : v ∈ V := by
    rw [hVdef, Module.End.mem_eigenspace_iff, hsq]
    exact hv
  exact LinearMap.congr_fun key ⟨v, hvV⟩

/-- On the representation `j = n/2` a rotation by `2π` is `(-1)^(2j)`. -/
theorem rotation_two_pi_spinRep (ħ : ℝ) (hħ : 0 < ħ) (n : ℕ) {m : Fin 3 → ℝ} (hm : m ⬝ᵥ m = 1) :
    (spinRep ħ n hħ).rotation m (2 * Real.pi) = (-1 : ℂ) ^ n • 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [smul_apply, one_apply_eq_self]
  refine (spinRep ħ n hħ).rotation_two_pi hm ?_
  rw [spinRep_sq, smul_apply, one_apply_eq_self]

omit [FiniteDimensional ℂ H] in
/-- Conjugation by a rotation about the third axis multiplies the raising operator by a phase:
`U(θ)† J₊ U(θ) = e^{iθ} J₊`. -/
theorem rotation_conj_raise (θ : ℝ) :
    A.rotation ![0, 0, 1] (-θ) * A.raise * A.rotation ![0, 0, 1] θ
      = Complex.exp (Complex.I * θ) • A.raise := by
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h3 : A.dot ![0, 0, 1] = A.J 2 := by
    simp [dot, Fin.sum_univ_three]
  set X := (Complex.I * θ / ħ) • A.J 2 with hX
  have h1 : A.rotation ![0, 0, 1] (-θ) = exp X := by
    rw [rotation, h3, hX]
    congr 2
    push_cast
    ring
  have h2 : A.rotation ![0, 0, 1] θ = exp (-X) := by
    rw [rotation, h3, hX, neg_smul]
  have hsemi : SemiconjBy A.raise (X + (Complex.I * θ) • 1) X := by
    have hc : X * A.raise = A.raise * X + (Complex.I * θ) • A.raise := by
      have := A.lie_third_raise
      rw [Ring.lie_def, sub_eq_iff_eq_add'] at this
      rw [hX, smul_mul_assoc, mul_smul_comm, this, smul_add, smul_smul,
        div_mul_cancel₀ _ A.hbar_ne_zero]
    change A.raise * _ = X * A.raise
    rw [mul_add, hc, mul_smul_comm (Complex.I * θ : ℂ), mul_one]
  have h4 : exp (X + (Complex.I * θ) • (1 : H →L[ℂ] H))
      = Complex.exp (Complex.I * θ) • exp X := by
    rw [exp_add_of_commute ((Commute.one_right X).smul_right _), ← Algebra.algebraMap_eq_smul_one,
      ← algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one,
      mul_smul_comm, mul_one]
  have h5 : exp X * exp (-X) = 1 := by
    rw [← exp_add_of_commute (Commute.refl X).neg_right, add_neg_cancel, exp_zero]
  have h6 := (hsemi.exp_right).eq
  rw [h4] at h6
  rw [h1, h2, ← h6, mul_smul_comm, smul_mul_assoc, mul_assoc, h5, mul_one]

omit [FiniteDimensional ℂ H] in
/-- **The expectation values of `J` rotate as a vector** under a rotation of the state about the
third axis: the first two components turn by the angle `θ` and the third does not change. -/
theorem expectation_rotation_third (θ : ℝ) (v : H) :
    let w := A.rotation ![0, 0, 1] θ v
    expectation (A.J 0) w
        = Real.cos θ * expectation (A.J 0) v - Real.sin θ * expectation (A.J 1) v ∧
      expectation (A.J 1) w
        = Real.sin θ * expectation (A.J 0) v + Real.cos θ * expectation (A.J 1) v ∧
      expectation (A.J 2) w = expectation (A.J 2) v := by
  intro w
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ _
  set U := A.rotation ![0, 0, 1] θ with hU
  have hstar : star U = A.rotation ![0, 0, 1] (-θ) := by
    rw [hU, rotation, rotation, star_exp, star_smul, (A.isSelfAdjoint_dot _).star_eq]
    congr 2
    rw [star_neg, Complex.star_def, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal]
    push_cast
    ring
  have hconj : ∀ B : H →L[ℂ] H, ⟪w, B w⟫_ℂ = ⟪v, (star U * B * U) v⟫_ℂ := fun B => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hraise : ∀ u : H, ⟪u, A.raise u⟫_ℂ
      = (expectation (A.J 0) u : ℂ) + Complex.I * expectation (A.J 1) u := fun u => by
    rw [raise, add_apply, smul_apply, inner_add_right, inner_smul_right,
      inner_apply_eq_expectation (A.obs 0), inner_apply_eq_expectation (A.obs 1)]
  have h := hconj A.raise
  rw [hstar, hU, A.rotation_conj_raise, smul_apply, inner_smul_right, hraise, hraise,
    mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.mul_im] at hre him
  ring_nf at hre him
  refine ⟨by linear_combination hre, by linear_combination him, ?_⟩
  have h3 : A.dot ![0, 0, 1] = A.J 2 := by
    simp [dot, Fin.sum_univ_three]
  have hc : Commute (A.J 2) U := by
    rw [hU, rotation, h3]
    exact ((Commute.refl _).smul_right _).exp_right
  have h7 : star U * A.J 2 * U = A.J 2 := by
    rw [mul_assoc, hc.eq, ← mul_assoc,
      Unitary.star_mul_self_of_mem (hU ▸ A.rotation_mem_unitary _ _), one_mul]
  have h8 := hconj (A.J 2)
  rw [h7] at h8
  exact congrArg Complex.re h8

end PhysicsMath.QuantumMechanics.AngularMomentum.Triple

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Trace

/-!
# Supersymmetric quantum mechanics: the supercharge and Witten's index

A Hilbert space of states that splits into two parts, `(-1)^F = +1` and `-1`, and an operator `Q`,
the supercharge, that maps each part into the other, with `Q² = 0`. The Hamiltonian is
`H = Q Q† + Q† Q`. Here the space has finite dimension.

## Physical assumptions
The postulates of quantum mechanics, and a Hamiltonian of this form. Whether a system in nature has
such a supercharge is an assumption about the system.

## Main definitions
- `Supercharge E`: the grading `(-1)^F` and the supercharge `Q`
- `Supercharge.hamiltonian`, `Supercharge.part σ`, `Supercharge.levelSpace ε σ`

## Main results
- `hamiltonian_isPositive`, `hamiltonian_apply_eq_zero_iff`
- `finrank_levelSpace_eq`: at an energy `ε ≠ 0` both parts have the same number of states
- `index_eq`: `dim ker H₊ - dim ker H₋ = dim E₊ - dim E₋`
- `trace_grading_mul_exp`: `Tr((-1)^F e^(-β H))` is this number, for every `β`

The structure has examples: `trivialSupercharge` with `Q = 0`.

## Not covered
Spaces of infinite dimension (see `Line.lean` for the particle on a line), and several
supercharges.

## References
- E. Witten, *Constraints on supersymmetry breaking*, Nucl. Phys. B **202**, 253 (1982),
  doi 10.1016/0550-3213(82)90071-2
- E. Witten, *Dynamical breaking of supersymmetry*, Nucl. Phys. B **188**, 513 (1981),
  doi 10.1016/0550-3213(81)90006-7
-/

@[expose] public noncomputable section

namespace PhysicsMath.QuantumMechanics.Supersymmetry

open Module LinearMap
open scoped ComplexConjugate

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A **supercharge**: the grading `(-1)^F`, a self-adjoint operator with square `1`, and an odd
operator `Q` with `Q² = 0`. -/
structure Supercharge where
  /-- The grading `(-1)^F`. -/
  grading : E →ₗ[ℂ] E
  grading_isSymmetric : grading.IsSymmetric
  grading_mul_self : grading * grading = 1
  /-- The supercharge `Q`. -/
  Q : E →ₗ[ℂ] E
  Q_mul_self : Q * Q = 0
  /-- `Q` maps each part into the other. -/
  odd : grading * Q = -(Q * grading)

/-- A supercharge exists: `Q = 0` with the grading `1`. -/
def trivialSupercharge : Supercharge E where
  grading := 1
  grading_isSymmetric := IsSymmetric.one
  grading_mul_self := one_mul 1
  Q := 0
  Q_mul_self := mul_zero 0
  odd := by rw [mul_zero, zero_mul, neg_zero]

namespace Supercharge

variable {E} (s : Supercharge E)

/-- The Hamiltonian `H = Q Q† + Q† Q`. -/
def hamiltonian : E →ₗ[ℂ] E := s.Q * s.Q.adjoint + s.Q.adjoint * s.Q

/-- The self-adjoint supercharge `S = Q + Q†`, with `S² = H`. -/
def charge : E →ₗ[ℂ] E := s.Q + s.Q.adjoint

/-- The states with `(-1)^F = σ`. -/
def part (σ : ℂ) : Submodule ℂ E := End.eigenspace s.grading σ

/-- The states of energy `ε` with `(-1)^F = σ`. -/
def levelSpace (ε σ : ℂ) : Submodule ℂ E := End.eigenspace s.hamiltonian ε ⊓ s.part σ

omit [FiniteDimensional ℂ E] in
theorem mem_part {σ : ℂ} {x : E} : x ∈ s.part σ ↔ s.grading x = σ • x :=
  End.mem_eigenspace_iff

private theorem adjoint_Q_mul_self : s.Q.adjoint * s.Q.adjoint = 0 := by
  have h := congrArg LinearMap.adjoint s.Q_mul_self
  rwa [Module.End.mul_eq_comp, adjoint_comp, map_zero] at h

theorem charge_mul_self : s.charge * s.charge = s.hamiltonian := by
  rw [charge, hamiltonian, add_mul, mul_add, mul_add, s.Q_mul_self, s.adjoint_Q_mul_self,
    zero_add, add_zero]

theorem charge_isSymmetric : s.charge.IsSymmetric := fun x y => by
  rw [charge, LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right,
    ← adjoint_inner_right s.Q, adjoint_inner_left s.Q, add_comm]

private theorem adjoint_grading : s.grading.adjoint = s.grading :=
  ((eq_adjoint_iff _ _).2 s.grading_isSymmetric).symm

private theorem adjoint_odd : s.grading * s.Q.adjoint = -(s.Q.adjoint * s.grading) := by
  have h := congrArg LinearMap.adjoint s.odd
  rw [map_neg, Module.End.mul_eq_comp, Module.End.mul_eq_comp, adjoint_comp, adjoint_comp,
    s.adjoint_grading, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp] at h
  rw [h, neg_neg]

/-- `S` is odd. -/
theorem grading_charge : s.grading * s.charge = -(s.charge * s.grading) := by
  rw [charge, mul_add, add_mul, s.odd, s.adjoint_odd, neg_add]

private theorem grading_charge_apply (x : E) :
    s.grading (s.charge x) = -s.charge (s.grading x) :=
  LinearMap.congr_fun s.grading_charge x

/-- The Hamiltonian is even. -/
theorem commute_grading_hamiltonian : Commute s.grading s.hamiltonian := by
  change s.grading * s.hamiltonian = s.hamiltonian * s.grading
  rw [← s.charge_mul_self, ← mul_assoc, s.grading_charge, neg_mul, mul_assoc, s.grading_charge,
    mul_neg, neg_neg, mul_assoc]

theorem inner_hamiltonian (x : E) :
    inner ℂ x (s.hamiltonian x) = ((‖s.charge x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← s.charge_mul_self, mul_apply_eq_comp, ← s.charge_isSymmetric x,
    inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- **The energy is not negative.** -/
theorem hamiltonian_isPositive : s.hamiltonian.IsPositive := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · rw [← s.charge_mul_self, mul_apply_eq_comp, mul_apply_eq_comp, s.charge_isSymmetric,
      s.charge_isSymmetric]
  · have h : inner ℂ (s.hamiltonian x) x = inner ℂ x (s.hamiltonian x) := by
      rw [← s.charge_mul_self, mul_apply_eq_comp, s.charge_isSymmetric, s.charge_isSymmetric]
    rw [h, inner_hamiltonian]
    exact le_of_le_of_eq (sq_nonneg _) (Complex.ofReal_re _).symm

private theorem hamiltonian_eq_zero_iff_charge (x : E) :
    s.hamiltonian x = 0 ↔ s.charge x = 0 := by
  constructor
  · intro h
    have := s.inner_hamiltonian x
    rw [h, inner_zero_right, eq_comm, Complex.ofReal_eq_zero] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · intro h
    rw [← s.charge_mul_self, mul_apply_eq_comp, h, map_zero]

/-- **The states of zero energy** are those that `Q` and `Q†` annihilate. -/
theorem hamiltonian_apply_eq_zero_iff (x : E) :
    s.hamiltonian x = 0 ↔ s.Q x = 0 ∧ s.Q.adjoint x = 0 := by
  rw [hamiltonian_eq_zero_iff_charge]
  constructor
  · intro h
    have h' : s.Q x = -s.Q.adjoint x := eq_neg_of_add_eq_zero_left h
    have z : inner ℂ (s.Q x) (s.Q x) = (0 : ℂ) := by
      nth_rw 2 [h']
      rw [inner_neg_right, adjoint_inner_right, ← mul_apply_eq_comp, s.Q_mul_self,
        LinearMap.zero_apply, inner_zero_left, neg_zero]
    have hq := inner_self_eq_zero.1 z
    exact ⟨hq, by rwa [hq, eq_comm, neg_eq_zero] at h'⟩
  · rintro ⟨h1, h2⟩
    rw [charge, LinearMap.add_apply, h1, h2, add_zero]

/-! ### Pairing of the excited states -/

private theorem charge_mem_levelSpace {ε σ : ℂ} {x : E} (hx : x ∈ s.levelSpace ε σ) :
    s.charge x ∈ s.levelSpace ε (-σ) := by
  obtain ⟨h1, h2⟩ := hx
  rw [SetLike.mem_coe, End.mem_eigenspace_iff] at h1
  rw [SetLike.mem_coe, mem_part] at h2
  refine ⟨End.mem_eigenspace_iff.2 ?_, s.mem_part.2 ?_⟩
  · have c : s.hamiltonian (s.charge x) = s.charge (s.hamiltonian x) := by
      rw [← s.charge_mul_self, mul_apply_eq_comp, mul_apply_eq_comp]
    rw [c, h1, map_smul]
  · rw [grading_charge_apply, h2, map_smul, neg_smul]

private theorem finrank_levelSpace_le {ε : ℂ} (hε : ε ≠ 0) (σ : ℂ) :
    finrank ℂ (s.levelSpace ε σ) ≤ finrank ℂ (s.levelSpace ε (-σ)) := by
  let f : s.levelSpace ε σ →ₗ[ℂ] s.levelSpace ε (-σ) :=
    s.charge.restrict fun _ hx => s.charge_mem_levelSpace hx
  refine finrank_le_finrank_of_injective (f := f) ((injective_iff_map_eq_zero f).2 fun x hx => ?_)
  have h0 : s.charge x.1 = 0 := congrArg Subtype.val hx
  have h1 : s.hamiltonian x.1 = ε • x.1 := End.mem_eigenspace_iff.1 x.2.1
  rw [(s.hamiltonian_eq_zero_iff_charge _).2 h0, eq_comm, smul_eq_zero] at h1
  exact Subtype.ext (h1.resolve_left hε)

/-- **The excited states come in pairs**: at an energy `ε ≠ 0` the two parts have the same number
of states. -/
theorem finrank_levelSpace_eq {ε : ℂ} (hε : ε ≠ 0) (σ : ℂ) :
    finrank ℂ (s.levelSpace ε σ) = finrank ℂ (s.levelSpace ε (-σ)) := by
  refine le_antisymm (s.finrank_levelSpace_le hε σ) ?_
  have h := s.finrank_levelSpace_le hε (-σ)
  rwa [neg_neg] at h

/-! ### Witten's index -/

/-- The part of `S` that goes from the states with `(-1)^F = σ` to those with `τ = -σ`. -/
private def partMap (σ τ : ℂ) (h : τ = -σ) : s.part σ →ₗ[ℂ] s.part τ :=
  s.charge.restrict fun x hx => by
    rw [s.mem_part] at hx ⊢
    rw [grading_charge_apply, hx, map_smul, h, neg_smul]

private theorem finrank_ker_partMap (σ τ : ℂ) (h : τ = -σ) :
    finrank ℂ (ker (s.partMap σ τ h)) = finrank ℂ (s.levelSpace 0 σ) := by
  have e : s.levelSpace 0 σ = (ker (s.partMap σ τ h)).map (s.part σ).subtype := by
    ext x
    rw [levelSpace, Submodule.mem_inf, End.mem_eigenspace_iff, zero_smul,
      hamiltonian_eq_zero_iff_charge]
    constructor
    · rintro ⟨h0, hx⟩
      exact ⟨⟨x, hx⟩, Subtype.ext h0, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨congrArg Subtype.val hy, y.2⟩
  rw [e, Submodule.finrank_map_subtype_eq]

/-- The two parts of `S` are adjoint to each other, hence have the same rank. -/
private theorem finrank_range_partMap (σ τ : ℂ) (h : τ = -σ) (h' : σ = -τ) :
    finrank ℂ (range (s.partMap σ τ h)) = finrank ℂ (range (s.partMap τ σ h')) := by
  have adj : (s.partMap σ τ h).adjoint = s.partMap τ σ h' :=
    ((eq_adjoint_iff _ _).2 fun x y => s.charge_isSymmetric x.1 y.1).symm
  rw [← finrank_range_adjoint (s.partMap σ τ h), adj]

/-- **Witten's index**: `dim ker H₊ - dim ker H₋ = dim E₊ - dim E₋`. -/
theorem index_eq :
    (finrank ℂ (s.levelSpace 0 1) : ℤ) - finrank ℂ (s.levelSpace 0 (-1))
      = (finrank ℂ (s.part 1) : ℤ) - finrank ℂ (s.part (-1)) := by
  have h : (1 : ℂ) = - -1 := (neg_neg 1).symm
  have r := s.finrank_range_partMap 1 (-1) rfl h
  have a := finrank_range_add_finrank_ker (s.partMap 1 (-1) rfl)
  have b := finrank_range_add_finrank_ker (s.partMap (-1) 1 h)
  rw [finrank_ker_partMap] at a b
  omega

/-- The trace of the grading counts the states with signs. -/
theorem trace_grading :
    trace ℂ E s.grading = (finrank ℂ (s.part 1) : ℂ) - finrank ℂ (s.part (-1)) := by
  have gg : ∀ x, s.grading (s.grading x) = x := fun x =>
    LinearMap.congr_fun s.grading_mul_self x
  have proj : ∀ σ : ℂ, σ * σ = 1 →
      IsProj (s.part σ) ((2 : ℂ)⁻¹ • (1 + σ • s.grading)) := by
    intro σ hσ
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · rw [s.mem_part]
      simp only [LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self, map_smul,
        map_add, gg]
      rw [smul_comm σ (2 : ℂ)⁻¹, smul_add σ, smul_smul σ σ, hσ, one_smul,
        add_comm (s.grading x)]
    · rw [s.mem_part] at hx
      rw [LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply,
        hx, smul_smul, hσ, one_smul, ← two_smul ℂ x, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]
  have a := (proj 1 (one_mul 1)).trace
  have b := (proj (-1) (by ring)).trace
  rw [← a, ← b, ← map_sub]
  congr 1
  rw [one_smul, neg_one_smul, ← smul_sub, add_sub_add_left_eq_sub, sub_neg_eq_add,
    ← two_smul ℂ s.grading, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- The trace of `(-1)^F S² G` vanishes if `G` commutes with `S` and with `(-1)^F`. -/
private theorem trace_grading_hamiltonian_mul {G : E →ₗ[ℂ] E} (h1 : Commute G s.charge)
    (h2 : Commute G s.grading) : trace ℂ E (s.grading * (s.hamiltonian * G)) = 0 := by
  have key : s.charge * G * (s.grading * s.charge) = -(s.grading * (s.hamiltonian * G)) := by
    rw [mul_assoc, ← mul_assoc G, h2.eq, mul_assoc s.grading, h1.eq, ← mul_assoc s.charge,
      show s.charge * s.grading = -(s.grading * s.charge) by rw [s.grading_charge, neg_neg],
      neg_mul, mul_assoc, ← mul_assoc s.charge, s.charge_mul_self]
  have h : trace ℂ E (s.grading * (s.hamiltonian * G))
      = -trace ℂ E (s.grading * (s.hamiltonian * G)) := by
    conv_lhs => rw [← s.charge_mul_self, mul_assoc, ← mul_assoc s.grading, trace_mul_comm,
      key, map_neg]
  exact (mul_eq_zero.1 (show (2 : ℂ) * trace ℂ E (s.grading * (s.hamiltonian * G)) = 0 by
    linear_combination h)).resolve_left two_ne_zero

open NormedSpace in
/-- **The supertrace of the heat operator does not depend on `β`**:
`Tr((-1)^F e^(-β H)) = dim ker H₊ - dim ker H₋`, Witten's index. -/
theorem trace_grading_mul_exp (β : ℂ) :
    trace ℂ E (s.grading * (exp (β • toContinuousLinearMap (-s.hamiltonian))).toLinearMap)
      = (finrank ℂ (s.levelSpace 0 1) : ℂ) - finrank ℂ (s.levelSpace 0 (-1)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  set A : E →L[ℂ] E := toContinuousLinearMap (-s.hamiltonian) with hA
  let T : (E →L[ℂ] E) →L[ℂ] ℂ := toContinuousLinearMap
    ((trace ℂ E).comp ((LinearMap.mulLeft ℂ s.grading).comp
      (ContinuousLinearMap.coeLM ℂ)))
  have d : ∀ t : ℂ, HasDerivAt (fun t : ℂ => T (exp (t • A))) 0 t := by
    intro t
    refine (T.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)).congr_deriv ?_
    -- the exponential commutes with the grading and with `S`
    have comm : ∀ B : E →ₗ[ℂ] E, Commute B s.hamiltonian →
        Commute (exp (t • A)).toLinearMap B := by
      intro B hB
      have h : Commute (toContinuousLinearMap B) (t • A) := by
        refine Commute.smul_right (ContinuousLinearMap.coe_injective ?_) t
        change B * -s.hamiltonian = -s.hamiltonian * B
        rw [mul_neg, neg_mul, hB.eq]
      exact congrArg ContinuousLinearMap.toLinearMap h.exp_right.symm.eq
    have hS : Commute s.charge s.hamiltonian := by
      rw [← s.charge_mul_self]
      exact (Commute.refl _).mul_right (Commute.refl _)
    have z := s.trace_grading_hamiltonian_mul (G := (exp (t • A)).toLinearMap)
      (comm _ hS) (comm _ s.commute_grading_hamiltonian)
    change trace ℂ E (s.grading * (-s.hamiltonian * (exp (t • A)).toLinearMap)) = 0
    rw [neg_mul, mul_neg, map_neg, z, neg_zero]
  have const := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) β 0
  rw [zero_smul, exp_zero] at const
  change T (exp (β • A)) = _
  rw [const]
  change trace ℂ E (s.grading * 1) = _
  rw [mul_one, s.trace_grading]
  exact_mod_cast s.index_eq.symm

end Supercharge

end PhysicsMath.QuantumMechanics.Supersymmetry

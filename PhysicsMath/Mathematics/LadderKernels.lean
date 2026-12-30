module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The kernels of the powers of an annihilation operator

If `a b - b a = 1` for two operators on a complex vector space, then
`a` maps `ker a^(J+1)` onto `ker a^J`, and hence `dim ker a^J = J · dim ker a`.

## Main results
- `exists_apply_eq_of_pow_apply_eq_zero`
- `finrank_ker_pow_of_ladder`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {a b : Module.End ℂ V}

/-- `a^(J+1) b = b a^(J+1) + (J+1) a^J` for `a b = b a + 1`. -/
theorem pow_succ_mul_ladder {R : Type*} [Ring R] {a b : R} (h : a * b = b * a + 1) (J : ℕ) :
    a ^ (J + 1) * b = b * a ^ (J + 1) + (J + 1) • a ^ J := by
  induction J with
  | zero => simpa using h
  | succ J ih =>
    rw [pow_succ' a (J + 1), mul_assoc, ih, mul_add, ← mul_assoc, h, add_mul, one_mul, mul_assoc,
      ← pow_succ', mul_smul_comm, ← pow_succ', add_assoc, succ_nsmul' _ (J + 1)]

/-- A vector killed by a power of `a` is in the image of `a`. -/
theorem exists_apply_eq_of_pow_apply_eq_zero (h : a * b = b * a + 1) :
    ∀ (J : ℕ) (x : V), (a ^ J) x = 0 → ∃ y, a y = x := by
  intro J
  induction J with
  | zero => exact fun x hx => ⟨0, by rw [map_zero]; exact hx.symm⟩
  | succ J ih =>
    intro x hx
    cases J with
    | zero =>
      have ha : a x = 0 := by simpa using hx
      have e := LinearMap.congr_fun h x
      rw [mul_apply_eq_comp, LinearMap.add_apply, mul_apply_eq_comp, ha, map_zero, zero_add,
        one_apply_eq_self] at e
      exact ⟨b x, e⟩
    | succ J =>
      have e := LinearMap.congr_fun (pow_succ_mul_ladder h J) (a x)
      rw [mul_apply_eq_comp, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply,
        ← mul_apply_eq_comp (a ^ (J + 1)) a, ← pow_succ, hx, map_zero, zero_add,
        ← mul_apply_eq_comp (a ^ J) a, ← pow_succ] at e
      obtain ⟨y, hy⟩ := ih (b (a x) - (J + 1) • x) (by rw [map_sub, map_nsmul, e, sub_self])
      have c := LinearMap.congr_fun h x
      rw [mul_apply_eq_comp, LinearMap.add_apply, mul_apply_eq_comp,
        one_apply_eq_self] at c
      have n : ((J + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have key : a (b x - y) = ((J + 2 : ℕ) : ℂ) • x := by
        rw [map_sub, c, hy, Nat.cast_smul_eq_nsmul, succ_nsmul x (J + 1)]
        abel
      exact ⟨((J + 2 : ℕ) : ℂ)⁻¹ • (b x - y), by rw [map_smul, key, inv_smul_smul₀ n]⟩

/-- **The kernel of `a^J` is `J` times as large as that of `a`.** -/
theorem finrank_ker_pow_of_ladder (h : a * b = b * a + 1)
    (h0 : 0 < finrank ℂ (LinearMap.ker a)) (J : ℕ) :
    finrank ℂ (LinearMap.ker (a ^ J)) = J * finrank ℂ (LinearMap.ker a) := by
  have : FiniteDimensional ℂ (LinearMap.ker a) := Module.finite_of_finrank_pos h0
  suffices H : FiniteDimensional ℂ (LinearMap.ker (a ^ J))
      ∧ finrank ℂ (LinearMap.ker (a ^ J)) = J * finrank ℂ (LinearMap.ker a) from H.2
  clear h0
  induction J with
  | zero =>
    have : LinearMap.ker (a ^ 0) = ⊥ := by rw [pow_zero]; exact LinearMap.ker_id
    rw [this, finrank_bot, zero_mul]
    exact ⟨inferInstance, rfl⟩
  | succ J ih =>
    obtain ⟨fin, dim⟩ := ih
    have maps : ∀ x ∈ LinearMap.ker (a ^ (J + 1)), a x ∈ LinearMap.ker (a ^ J) := fun x hx => by
      rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ]
      exact hx
    set f := a.restrict maps with hf
    have surj : LinearMap.range f = ⊤ := by
      refine LinearMap.range_eq_top.2 fun x => ?_
      obtain ⟨y, hy⟩ := exists_apply_eq_of_pow_apply_eq_zero h J x.1 x.2
      have : y ∈ LinearMap.ker (a ^ (J + 1)) := by
        rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp, hy]
        exact x.2
      exact ⟨⟨y, this⟩, Subtype.ext hy⟩
    have le : LinearMap.ker a ≤ LinearMap.ker (a ^ (J + 1)) := fun x hx => by
      rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp, LinearMap.mem_ker.1 hx, map_zero]
    have kerf : (LinearMap.ker f).map (Submodule.subtype _) = LinearMap.ker a := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact congrArg Subtype.val (LinearMap.mem_ker.1 hy)
      · exact fun hx => ⟨⟨x, le hx⟩, LinearMap.mem_ker.2 (Subtype.ext hx), rfl⟩
    let e : LinearMap.ker f ≃ₗ[ℂ] LinearMap.ker a :=
      (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).trans
        (LinearEquiv.ofEq _ _ kerf)
    have : FiniteDimensional ℂ (LinearMap.ker f) := e.symm.finiteDimensional
    have : FiniteDimensional ℂ (LinearMap.range f) := by infer_instance
    have big : FiniteDimensional ℂ (LinearMap.ker (a ^ (J + 1))) := by
      have : FiniteDimensional ℂ (_ ⧸ LinearMap.ker f) := f.quotKerEquivRange.symm.finiteDimensional
      exact Module.Finite.of_submodule_quotient (LinearMap.ker f)
    refine ⟨big, ?_⟩
    rw [← f.finrank_range_add_finrank_ker, surj, finrank_top, dim, e.finrank_eq, add_one_mul]

end PhysicsMath.Mathematics

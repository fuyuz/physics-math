module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import PhysicsMath.Mathematics.SpecialUnitaryElements

/-!
# Weights of the diagonal matrices of `SU(n)`

A diagonal element `diag t` of `SU(n)` multiplies a basis word of a tensor product by
`∏ₓ t x ^ m x`, where the integers `m x` are the weight of the word. Two different weights with the
same total are told apart by some diagonal element, and an invariant subspace of a space of
functions is stable under the projection on a weight space. Pure mathematics; no physical
assumption is used.

## Main definitions
- `IsTorus t`: `diag t` belongs to `SU(n)`

## Main results
- `exists_isTorus_prod_zpow_ne_one`: a weight that is not constant is detected
- `weightComponent_mem`: projections on weight spaces preserve invariant subspaces
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Complex
open scoped ComplexConjugate

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The phases `t` are the diagonal of an element of `SU(n)`. -/
structure IsTorus (t : α → ℂ) : Prop where
  /-- Every entry is a phase. -/
  unit : ∀ x, t x * conj (t x) = 1
  /-- The determinant is one. -/
  prod : ∏ x, t x = 1

theorem IsTorus.mem {t : α → ℂ} (ht : IsTorus t) :
    monomialMatrix 1 t ∈ specialUnitaryGroup α ℂ :=
  monomialMatrix_mem_specialUnitaryGroup 1 ht.unit (by simp [ht.prod])

omit [DecidableEq α] in
theorem IsTorus.ne_zero {t : α → ℂ} (ht : IsTorus t) (x : α) : t x ≠ 0 :=
  left_ne_zero_of_mul_eq_one (ht.unit x)

omit [DecidableEq α] in
theorem IsTorus.conj_eq_inv {t : α → ℂ} (ht : IsTorus t) (x : α) : conj (t x) = (t x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (ht.unit x)

omit [DecidableEq α] in
/-- A weight whose entries are not all equal is detected by an element of the torus. -/
theorem exists_isTorus_prod_zpow_ne_one {m : α → ℤ} {x y : α} (h : m x ≠ m y) :
    ∃ t : α → ℂ, IsTorus t ∧ ∏ z, t z ^ m z ≠ 1 := by
  classical
  have hxy : x ≠ y := fun e => h (e ▸ rfl)
  set d : ℤ := m x - m y with hd
  have hd0 : (d : ℂ) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 h)
  set u : ℂ := exp (Real.pi / d * I) with hu
  have hu0 : u ≠ 0 := exp_ne_zero _
  have huc : u * conj u = 1 := by
    rw [mul_conj', hu, show (Real.pi / d * I : ℂ) = ((Real.pi / d : ℝ) : ℂ) * I by push_cast; rfl,
      norm_exp_ofReal_mul_I]
    simp
  set t : α → ℂ := Pi.mulSingle x u * Pi.mulSingle y u⁻¹ with ht
  have hprod : ∀ f : α → ℤ, ∏ z, t z ^ f z = u ^ (f x - f y) := by
    intro f
    have hz : ∀ z, t z ^ f z = (Pi.mulSingle x (u ^ f x) : α → ℂ) z
        * (Pi.mulSingle y (u⁻¹ ^ f y) : α → ℂ) z := by
      intro z
      simp only [ht, Pi.mul_apply, mul_zpow, Pi.mulSingle_apply]
      congr 1 <;> split_ifs with e <;> simp [e]
    rw [Finset.prod_congr rfl fun z _ => hz z, Finset.prod_mul_distrib,
      Finset.prod_pi_mulSingle', Finset.prod_pi_mulSingle']
    simp [zpow_sub₀ hu0, div_eq_mul_inv]
  refine ⟨t, ⟨fun z => ?_, ?_⟩, ?_⟩
  · rcases eq_or_ne z x with rfl | hzx
    · simpa [ht, hxy] using huc
    rcases eq_or_ne z y with rfl | hzy
    · simp only [ht, Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hzx, one_mul,
        map_inv₀, ← mul_inv, huc, inv_one]
    · simp [ht, hzx, hzy]
  · simpa using hprod 1
  · rw [hprod m, ← hd, hu, ← exp_intCast_mul,
      show (d : ℂ) * (Real.pi / d * I) = Real.pi * I by field_simp, exp_pi_mul_I]
    norm_num

/-- **Projections on weight spaces.** Let the subspace `W` of functions on a finite set be stable
under multiplication by each of the functions `χ t`. Then it is stable under the restriction to the
points where all of them agree with their values at `x₀`. -/
theorem weightComponent_mem {X τ : Type*} [Finite X] (W : Submodule ℂ (X → ℂ)) (χ : τ → X → ℂ)
    (hW : ∀ t, ∀ v ∈ W, χ t * v ∈ W) {v : X → ℂ} (hv : v ∈ W) (x₀ : X)
    [DecidablePred fun x => ∀ t, χ t x = χ t x₀] :
    (fun x => if ∀ t, χ t x = χ t x₀ then v x else 0) ∈ W := by
  classical
  have := Fintype.ofFinite X
  induction hn : (Finset.univ.filter fun x => v x ≠ 0 ∧ ¬ ∀ t, χ t x = χ t x₀).card
    using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases h : ∃ y, v y ≠ 0 ∧ ¬ ∀ t, χ t y = χ t x₀
    · obtain ⟨y, hy, hy'⟩ := h
      obtain ⟨t, ht⟩ := not_forall.1 hy'
      have hne : χ t x₀ - χ t y ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
      set v' : X → ℂ := (χ t x₀ - χ t y)⁻¹ • (χ t * v - χ t y • v) with hv'
      have hv'W : v' ∈ W := W.smul_mem _ (W.sub_mem (hW t v hv) (W.smul_mem _ hv))
      have happ : ∀ x, v' x = (χ t x₀ - χ t y)⁻¹ * ((χ t x - χ t y) * v x) := by
        intro x
        simp [hv', sub_mul]
      have hcomp : (fun x => if ∀ t, χ t x = χ t x₀ then v x else 0)
          = fun x => if ∀ t, χ t x = χ t x₀ then v' x else 0 := by
        funext x
        split_ifs with hx
        · rw [happ, hx t, inv_mul_cancel_left₀ hne]
        · rfl
      rw [hcomp]
      refine ih _ ?_ hv'W rfl
      rw [← hn]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => ?_).2 ⟨y, ?_, ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨fun h0 => hx.1 (by rw [happ, h0, mul_zero, mul_zero]), hx.2⟩
      · simpa using ⟨hy, not_forall.1 hy'⟩
      · simp [happ]
    · have hcomp : (fun x => if ∀ t, χ t x = χ t x₀ then v x else 0) = v := by
        funext x
        split_ifs with hx
        · rfl
        · by_contra h0
          exact h ⟨x, Ne.symm h0, hx⟩
      rwa [hcomp]

end PhysicsMath.Mathematics

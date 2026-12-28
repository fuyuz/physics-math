module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuous logarithms and winding numbers

A continuous function without zeros on a simply connected space has a continuous logarithm. Hence
a continuous loop `g : ℝ → ℂ \ {0}` of period `2π` has a winding number. In contrast to
`PhaseLift`, no derivative is needed. Pure mathematics; no physical assumption is used.

## Main definitions
- `loopWinding g`: the winding number of `g`

## Main results
- `exists_continuous_log`
- `eq_add_of_exp_eq`: two continuous logarithms differ by a constant
- `IsLoop.exists_log`: `g = exp L` with `L (x + 2π) = L x + 2πi · loopWinding g`
- `loopWinding_eq_of_continuous`: **homotopy invariance**
- `loopWinding_mul`, `loopWinding_conj`, `loopWinding_comp_neg`
-/

@[expose] public section

open Complex Set
open scoped Real ComplexConjugate

namespace PhysicsMath.Mathematics

variable {A : Type*} [TopologicalSpace A]

/-- A continuous function without zeros on a simply connected space is the exponential of a
continuous function. -/
theorem exists_continuous_log [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] {f : A → ℂ}
    (hf : Continuous f) (h0 : ∀ a, f a ≠ 0) :
    ∃ L : A → ℂ, Continuous L ∧ ∀ a, exp (L a) = f a := by
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  let g : C(A, {z : ℂ // z ≠ 0}) := ⟨fun a => ⟨f a, h0 a⟩, hf.subtype_mk _⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts g a₀
    (log (f a₀)) (Subtype.ext (exp_log (h0 a₀)))
  exact ⟨F, F.continuous, fun a => Subtype.ext_iff.1 (congrFun hF a)⟩

/-- Two continuous logarithms of the same function on a connected space differ by a constant. -/
theorem eq_add_of_exp_eq [PreconnectedSpace A] {L M : A → ℂ} (hL : Continuous L)
    (hM : Continuous M) (h : ∀ a, exp (L a) = exp (M a)) (a b : A) :
    L a - M a = L b - M b := by
  have h1 : ∀ a, exp (L a - M a) = 1 := fun a => by rw [exp_sub, h, div_self (exp_ne_zero _)]
  have h2 := isCoveringMap_exp.eq_of_comp_eq (g₁ := fun a => L a - M a)
    (g₂ := fun _ => L b - M b) (hL.sub hM) continuous_const
    (funext fun a => Subtype.ext (by rw [Function.comp_apply, Function.comp_apply]
                                     exact (h1 a).trans (h1 b).symm)) b rfl
  exact congrFun h2 a

/-- A continuous loop of period `2π` that avoids zero. -/
structure IsLoop (g : ℝ → ℂ) : Prop where
  /-- The function is continuous. -/
  continuous : Continuous g
  /-- It has the period `2π`. -/
  periodic : Function.Periodic g (2 * π)
  /-- It has no zero. -/
  ne_zero : ∀ x, g x ≠ 0

/-- The logarithm of a loop grows by the same multiple of `2πi` in every period. -/
theorem apply_add_of_log {g L : ℝ → ℂ} (hg : Function.Periodic g (2 * π)) (hL : Continuous L)
    (he : ∀ x, exp (L x) = g x) (x : ℝ) : L (x + 2 * π) = L x + (L (2 * π) - L 0) := by
  have h := eq_add_of_exp_eq (L := fun x => L (x + 2 * π)) (M := L)
    (hL.comp (by fun_prop)) hL (fun y => by rw [he, he, hg]) x 0
  rw [zero_add] at h
  linear_combination h

theorem IsLoop.exists_int_log {g : ℝ → ℂ} (hg : IsLoop g) :
    ∃ m : ℤ, ∃ L : ℝ → ℂ, Continuous L ∧ (∀ x, exp (L x) = g x) ∧
      ∀ x, L (x + 2 * π) = L x + m * (2 * π * I) := by
  obtain ⟨L, hL, he⟩ := exists_continuous_log hg.continuous hg.ne_zero
  have h := apply_add_of_log hg.periodic hL he
  have h1 : exp (L (2 * π) - L 0) = 1 := by
    have h0 := hg.periodic 0
    rw [zero_add] at h0
    rw [exp_sub, he, he, h0, div_self (hg.ne_zero 0)]
  obtain ⟨m, hm⟩ := exp_eq_one_iff.1 h1
  exact ⟨m, L, hL, he, fun x => by rw [h, hm]⟩

open Classical in
/-- The **winding number** of a loop: `m` with `L (x + 2π) = L x + 2πim` for a continuous
logarithm `L` of the loop. It is `0` for a function that is not a loop. -/
noncomputable def loopWinding (g : ℝ → ℂ) : ℤ :=
  if h : ∃ m : ℤ, ∃ L : ℝ → ℂ, Continuous L ∧ (∀ x, exp (L x) = g x) ∧
      ∀ x, L (x + 2 * π) = L x + m * (2 * π * I) then h.choose else 0

/-- Every continuous logarithm of a loop computes its winding number. -/
theorem IsLoop.apply_add_log {g L : ℝ → ℂ} (hg : IsLoop g) (hL : Continuous L)
    (he : ∀ x, exp (L x) = g x) (x : ℝ) :
    L (x + 2 * π) = L x + loopWinding g * (2 * π * I) := by
  have h := hg.exists_int_log
  obtain ⟨M, hM, heM, hper⟩ := h.choose_spec
  rw [loopWinding, dite_eq_left h]
  have h1 := eq_add_of_exp_eq hL hM (fun y => by rw [he, heM]) (x + 2 * π) x
  rw [hper] at h1
  linear_combination h1

theorem IsLoop.exists_log {g : ℝ → ℂ} (hg : IsLoop g) :
    ∃ L : ℝ → ℂ, Continuous L ∧ (∀ x, exp (L x) = g x) ∧
      ∀ x, L (x + 2 * π) = L x + loopWinding g * (2 * π * I) := by
  obtain ⟨_, L, hL, he, -⟩ := hg.exists_int_log
  exact ⟨L, hL, he, hg.apply_add_log hL he⟩

/-- The winding number is determined by any continuous logarithm. -/
theorem IsLoop.loopWinding_eq {g L : ℝ → ℂ} (hg : IsLoop g) (hL : Continuous L)
    (he : ∀ x, exp (L x) = g x) {m : ℤ} (hm : L (2 * π) = L 0 + m * (2 * π * I)) :
    loopWinding g = m := by
  have h := hg.apply_add_log hL he 0
  rw [zero_add, hm] at h
  exact_mod_cast (mul_right_cancel₀ two_pi_I_ne_zero (add_left_cancel h)).symm

/-- **Homotopy invariance**: the loops `x ↦ F (x, y)` of a continuous family without zeros have
the same winding number. -/
theorem loopWinding_eq_of_continuous {F : ℝ × ℝ → ℂ} (hF : Continuous F)
    (hper : ∀ x y, F (x + 2 * π, y) = F (x, y)) (h0 : ∀ k, F k ≠ 0) (y y' : ℝ) :
    loopWinding (fun x => F (x, y)) = loopWinding fun x => F (x, y') := by
  have hloop : ∀ y, IsLoop fun x => F (x, y) := fun y =>
    ⟨hF.comp (by fun_prop), fun x => hper x y, fun x => h0 _⟩
  obtain ⟨L, hL, he⟩ := exists_continuous_log hF h0
  have h := eq_add_of_exp_eq (L := fun k : ℝ × ℝ => L (k.1 + 2 * π, k.2)) (M := L)
    (hL.comp (by fun_prop)) hL (fun k => by rw [he, he, hper]) (0, y') (0, y)
  refine (hloop y).loopWinding_eq (hL.comp (by fun_prop)) (fun x => he _) ?_
  have h' := (hloop y').apply_add_log (L := fun x => L (x, y')) (hL.comp (by fun_prop))
    (fun x => he _) 0
  simp only [zero_add, Function.comp_apply] at h h' ⊢
  linear_combination -h + h'

theorem IsLoop.mul {g h : ℝ → ℂ} (hg : IsLoop g) (hh : IsLoop h) : IsLoop fun x => g x * h x :=
  ⟨hg.continuous.mul hh.continuous, hg.periodic.mul hh.periodic,
    fun x => mul_ne_zero (hg.ne_zero x) (hh.ne_zero x)⟩

theorem IsLoop.conj {g : ℝ → ℂ} (hg : IsLoop g) : IsLoop fun x => starRingEnd ℂ (g x) :=
  ⟨continuous_conj.comp hg.continuous, fun x => congrArg _ (hg.periodic x),
    fun x => (map_ne_zero _).2 (hg.ne_zero x)⟩

theorem IsLoop.comp_neg {g : ℝ → ℂ} (hg : IsLoop g) : IsLoop fun x => g (-x) := by
  refine ⟨hg.continuous.comp continuous_neg, fun x => ?_, fun x => hg.ne_zero _⟩
  have h := hg.periodic (-(x + 2 * π))
  rw [show -(x + 2 * π) + 2 * π = -x by ring] at h
  exact h.symm

theorem loopWinding_mul {g h : ℝ → ℂ} (hg : IsLoop g) (hh : IsLoop h) :
    loopWinding (fun x => g x * h x) = loopWinding g + loopWinding h := by
  obtain ⟨L, hL, he, hp⟩ := hg.exists_log
  obtain ⟨M, hM, hf, hq⟩ := hh.exists_log
  refine (hg.mul hh).loopWinding_eq (L := fun x => L x + M x) (hL.add hM)
    (fun x => by rw [exp_add, he, hf]) ?_
  have h1 := hp 0
  have h2 := hq 0
  rw [zero_add] at h1 h2
  rw [h1, h2]
  push_cast
  ring

theorem loopWinding_conj {g : ℝ → ℂ} (hg : IsLoop g) :
    loopWinding (fun x => starRingEnd ℂ (g x)) = -loopWinding g := by
  obtain ⟨L, hL, he, hp⟩ := hg.exists_log
  refine hg.conj.loopWinding_eq (L := fun x => starRingEnd ℂ (L x)) (continuous_conj.comp hL)
    (fun x => by rw [exp_conj, he]) ?_
  have h1 := hp 0
  rw [zero_add] at h1
  rw [h1]
  simp only [map_add, map_mul, map_intCast, conj_ofReal, conj_I, map_ofNat]
  push_cast
  ring

theorem loopWinding_comp_neg {g : ℝ → ℂ} (hg : IsLoop g) :
    loopWinding (fun x => g (-x)) = -loopWinding g := by
  obtain ⟨L, hL, he, hp⟩ := hg.exists_log
  refine hg.comp_neg.loopWinding_eq (L := fun x => L (-x)) (hL.comp continuous_neg)
    (fun x => he _) ?_
  have h1 := hp (-(2 * π))
  rw [neg_add_cancel] at h1
  rw [neg_zero, h1]
  push_cast
  ring

end PhysicsMath.Mathematics

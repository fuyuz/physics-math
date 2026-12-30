module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import PhysicsMath.Mathematics.ContinuousLogarithm

/-!
# The argument principle for polynomials on the unit circle

For a polynomial without zeros on the unit circle, the winding number of `k ↦ P (e^{ik})` is the
number of zeros of `P` in the open unit disc, counted with multiplicity. Pure mathematics; no
physical assumption is used.

## Main results
- `loopWinding_eval_exp`
-/

@[expose] public section

open Complex Polynomial
open scoped Real

namespace PhysicsMath.Mathematics

private theorem periodic_expI : Function.Periodic (fun k : ℝ => exp (k * I)) (2 * π) := by
  intro k
  change exp (((k + 2 * π : ℝ) : ℂ) * I) = exp (k * I)
  push_cast
  rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]

private theorem isLoop_const {c : ℂ} (hc : c ≠ 0) : IsLoop fun _ => c :=
  ⟨continuous_const, fun _ => rfl, fun _ => hc⟩

theorem loopWinding_const {c : ℂ} (hc : c ≠ 0) : loopWinding (fun _ => c) = 0 :=
  (isLoop_const hc).loopWinding_eq (L := fun _ => log c) continuous_const
    (fun _ => exp_log hc) (by simp)

private theorem isLoop_expI : IsLoop fun k : ℝ => exp (k * I) :=
  ⟨by fun_prop, periodic_expI, fun _ => exp_ne_zero _⟩

theorem loopWinding_expI : loopWinding (fun k : ℝ => exp (k * I)) = 1 :=
  isLoop_expI.loopWinding_eq (L := fun k : ℝ => k * I) (by fun_prop) (fun _ => rfl)
    (by push_cast; ring)

/-- A loop that stays in the right half plane around `1` does not wind. -/
private theorem isLoop_one_sub {g : ℝ → ℂ} (hg : Continuous g)
    (hp : Function.Periodic g (2 * π)) (h : ∀ k, ‖g k‖ < 1) :
    IsLoop (fun k => 1 - g k) ∧ loopWinding (fun k => 1 - g k) = 0 := by
  have hs : ∀ k, 1 - g k ∈ slitPlane := fun k => by
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have := (re_le_norm (g k)).trans_lt (h k)
    rw [sub_re, one_re]
    linarith
  have hl : IsLoop fun k => 1 - g k :=
    ⟨continuous_const.sub hg, fun k => congrArg _ (hp k),
      fun k => slitPlane_ne_zero (hs k)⟩
  refine ⟨hl, hl.loopWinding_eq (L := fun k => log (1 - g k))
    (hl.continuous.clog hs) (fun k => exp_log (hl.ne_zero k)) ?_⟩
  have h0 := hp 0
  rw [zero_add] at h0
  simp [h0]

/-- The winding number of `e^{ik} - a` is one if `a` is inside the unit circle and zero if it is
outside. -/
theorem loopWinding_expI_sub {a : ℂ} (ha : ‖a‖ ≠ 1) :
    IsLoop (fun k : ℝ => exp (k * I) - a) ∧
      loopWinding (fun k : ℝ => exp (k * I) - a) = if ‖a‖ < 1 then 1 else 0 := by
  split_ifs with h
  · have h1 := isLoop_one_sub (g := fun k : ℝ => a * exp (-(k * I))) (by fun_prop)
      (fun k => by
        have h2 : exp (-(((k + 2 * π : ℝ) : ℂ) * I)) = exp (-((k : ℂ) * I)) := by
          rw [exp_neg, exp_neg]
          exact congrArg _ (periodic_expI k)
        exact congrArg (a * ·) h2)
      (fun k => by
        rw [norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
        exact h)
    have e : (fun k : ℝ => exp (k * I) - a)
        = fun k : ℝ => exp (k * I) * (1 - a * exp (-(k * I))) := by
      funext k
      rw [mul_sub, mul_one, mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    rw [e]
    exact ⟨isLoop_expI.mul h1.1,
      by rw [loopWinding_mul isLoop_expI h1.1, loopWinding_expI, h1.2, add_zero]⟩
  · have h' : 1 < ‖a‖ := lt_of_le_of_ne (not_lt.1 h) ha.symm
    have a0 : a ≠ 0 := norm_pos_iff.1 (one_pos.trans h')
    have h1 := isLoop_one_sub (g := fun k : ℝ => a⁻¹ * exp (k * I)) (by fun_prop)
      (fun k => congrArg (a⁻¹ * ·) (periodic_expI k))
      (fun k => by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_inv]
        exact inv_lt_one_of_one_lt₀ h')
    have e : (fun k : ℝ => exp (k * I) - a)
        = fun k : ℝ => (-a) * (1 - a⁻¹ * exp (k * I)) := by
      funext k
      rw [mul_sub, mul_one, neg_mul, mul_inv_cancel_left₀ a0]
      ring
    have hc := isLoop_const (neg_ne_zero.2 a0)
    rw [e]
    exact ⟨hc.mul h1.1,
      by rw [loopWinding_mul hc h1.1, loopWinding_const (neg_ne_zero.2 a0), h1.2, add_zero]⟩

private theorem loopWinding_prod {c : ℂ} (hc : c ≠ 0) (s : Multiset ℂ) (hs : ∀ a ∈ s, ‖a‖ ≠ 1) :
    IsLoop (fun k : ℝ => c * (s.map fun a => exp (k * I) - a).prod) ∧
      loopWinding (fun k : ℝ => c * (s.map fun a => exp (k * I) - a).prod)
        = s.countP (‖·‖ < 1) := by
  induction s using Multiset.induction with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, Multiset.countP_zero,
      Nat.cast_zero]
    exact ⟨isLoop_const hc, loopWinding_const hc⟩
  | cons a s ih =>
    have ih := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have h1 := loopWinding_expI_sub (hs a (Multiset.mem_cons_self a s))
    have e : (fun k : ℝ => c * ((a ::ₘ s).map fun a => exp (k * I) - a).prod)
        = fun k : ℝ => (exp (k * I) - a) * (c * (s.map fun a => exp (k * I) - a).prod) := by
      funext k
      rw [Multiset.map_cons, Multiset.prod_cons]
      ring
    rw [e]
    refine ⟨h1.1.mul ih.1, ?_⟩
    rw [loopWinding_mul h1.1 ih.1, h1.2, ih.2, Multiset.countP_cons]
    push_cast
    ring

/-- **The argument principle** for a polynomial without zeros on the unit circle: the winding
number of `k ↦ P (e^{ik})` is the number of zeros in the open unit disc, counted with
multiplicity. -/
theorem loopWinding_eval_exp {P : ℂ[X]} (hP : P ≠ 0) (h : ∀ z ∈ P.roots, ‖z‖ ≠ 1) :
    loopWinding (fun k : ℝ => P.eval (exp (k * I))) = P.roots.countP (‖·‖ < 1) := by
  have e : (fun k : ℝ => P.eval (exp (k * I)))
      = fun k : ℝ => P.leadingCoeff * (P.roots.map fun a => exp (k * I) - a).prod := by
    funext k
    exact (IsAlgClosed.splits P).eval_eq_prod_roots _
  rw [e]
  exact (loopWinding_prod (leadingCoeff_ne_zero.2 hP) _ h).2

end PhysicsMath.Mathematics

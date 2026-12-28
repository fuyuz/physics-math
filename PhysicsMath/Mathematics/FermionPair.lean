module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing

/-!
# Rotations in the algebra of a nilpotent partial isometry, and two fermion modes

Let `b` be an element of a complex `*`-algebra with `b² = 0` and `b b* b = b`. Then `b* b` and
`b b*` are orthogonal projections, and for `u² + |v|² = 1`

`U = 1 + (u - 1)(b* b + b b*) + v b* - v̄ b`

is unitary: it rotates in the two-dimensional space that `b` connects and leaves the rest alone.
It diagonalizes `ξ (b* b - b b*) - Δ̄ b - Δ b*`.

For two anticommuting fermion modes `a`, `d` the product `b = d a` is such an element, and `U`
turns `a` into `u a - v d*`: this is the canonical transformation of Bogoliubov and Valatin.

Pure algebra; no physical assumption is used.

## Main results
- `pairRotation_mem_unitary`
- `mul_pairRotation`: the diagonalization; `mul_pairRotation_self`: `b` in the rotated basis
- `pairRotation_mul_mode`, `pairRotation_mul_otherMode`: the transformation of the two modes
-/

@[expose] public section

open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- The rotation by `(u, v)` in the two-dimensional space that `b` connects. -/
def pairRotation (b : A) (u : ℝ) (v : ℂ) : A :=
  1 + ((u : ℂ) - 1) • (star b * b + b * star b) + v • star b - conj v • b

theorem star_pairRotation (b : A) (u : ℝ) (v : ℂ) :
    star (pairRotation b u v) = pairRotation b u (-v) := by
  simp only [pairRotation, star_sub, star_add, star_smul, star_one, star_mul, star_star,
    Complex.star_def, map_neg, Complex.conj_ofReal, Complex.conj_conj]
  module

omit [StarModule ℂ A] in
/-- Replacing `b` by `-b` and `v` by `-v` gives the same rotation. -/
theorem pairRotation_neg (b : A) (u : ℝ) (v : ℂ) :
    pairRotation (-b) u (-v) = pairRotation b u v := by
  simp only [pairRotation, star_neg, neg_mul_neg, neg_smul_neg, map_neg]

section

variable {b : A} (hb : b * b = 0) (hbsb : b * star b * b = b)
include hb hbsb

omit [Algebra ℂ A] [StarModule ℂ A] in
private theorem words :
    star b * star b = 0 ∧ (∀ x, b * (b * x) = 0) ∧ (∀ x, star b * (star b * x) = 0)
      ∧ b * (star b * b) = b ∧ star b * (b * star b) = star b
      ∧ (∀ x, b * (star b * (b * x)) = b * x)
      ∧ (∀ x, star b * (b * (star b * x)) = star b * x) := by
  have hs : star b * star b = 0 := by rw [← star_mul, hb, star_zero]
  have h1 : b * (star b * b) = b := by rw [← mul_assoc, hbsb]
  have h2 : star b * (b * star b) = star b := by
    have := congrArg star hbsb
    simpa only [star_mul, star_star] using this
  refine ⟨hs, fun x => ?_, fun x => ?_, h1, h2, fun x => ?_, fun x => ?_⟩
  · rw [← mul_assoc, hb, zero_mul]
  · rw [← mul_assoc, hs, zero_mul]
  · rw [← mul_assoc (star b), ← mul_assoc, h1]
  · rw [← mul_assoc b, ← mul_assoc, h2]

/-- **The rotation is unitary** for `u² + |v|² = 1`. -/
theorem pairRotation_mem_unitary {u : ℝ} {v : ℂ} (h : u ^ 2 + Complex.normSq v = 1) :
    pairRotation b u v ∈ unitary A := by
  obtain ⟨hs, hbx, hsx, h1, h2, h3, h4⟩ := words hb hbsb
  have key : ∀ w : ℂ, Complex.normSq w = Complex.normSq v →
      pairRotation b u (-w) * pairRotation b u w = 1 := by
    intro w hw
    have h' : (u : ℂ) ^ 2 + w * conj w = 1 := by
      rw [Complex.mul_conj, hw]
      exact_mod_cast h
    simp only [pairRotation, map_neg, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, mul_assoc, hb, hs, hbx, hsx, h1, h2,
      mul_zero, smul_zero, add_zero, zero_add, sub_zero]
    match_scalars
    all_goals first | ring1 | linear_combination h'
  rw [Unitary.mem_iff, star_pairRotation]
  refine ⟨key v rfl, ?_⟩
  have := key (-v) (Complex.normSq_neg v)
  rwa [neg_neg] at this

omit [StarModule ℂ A] in
/-- **The rotation diagonalizes** `ξ (b* b - b b*) - Δ̄ b - Δ b*`: it has the eigenvalues `±E` on
the space that `b` connects, if `(u, v)` solves the eigenvalue equations. -/
theorem mul_pairRotation {ξ E u : ℝ} {v Δ : ℂ} (h1' : (ξ : ℂ) * u + conj Δ * v = E * u)
    (h2' : Δ * u = (ξ + E) * v) :
    ((ξ : ℂ) • (star b * b - b * star b) - conj Δ • b - Δ • star b) * pairRotation b u v
      = pairRotation b u v * ((E : ℂ) • (star b * b - b * star b)) := by
  obtain ⟨hs, hbx, hsx, h1, h2, h3, h4⟩ := words hb hbsb
  have h1'' : (ξ : ℂ) * u + Δ * conj v = E * u := by
    have := congrArg conj h1'
    simpa only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj] using this
  have h2'' : conj Δ * u = (ξ + E) * conj v := by
    have := congrArg conj h2'
    simpa only [map_add, map_mul, Complex.conj_ofReal] using this
  simp only [pairRotation, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_assoc, smul_add, smul_sub, hb, hs, hbx, hsx, h1, h2,
    mul_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub]
  match_scalars
  all_goals first
    | linear_combination h1' | linear_combination -h1'
    | linear_combination h1'' | linear_combination -h1''
    | linear_combination h2' | linear_combination -h2'
    | linear_combination h2'' | linear_combination -h2''

omit [StarModule ℂ A] in
/-- The operator `b` in the rotated basis: `b U = U (u² b - v² b* + u v (b b* - b* b))`. -/
theorem mul_pairRotation_self {u : ℝ} {v : ℂ} (h : u ^ 2 + Complex.normSq v = 1) :
    b * pairRotation b u v = pairRotation b u v
      * (((u : ℂ) ^ 2) • b - (v ^ 2) • star b + ((u : ℂ) * v) • (b * star b - star b * b)) := by
  obtain ⟨hs, hbx, hsx, h1, h2, h3, h4⟩ := words hb hbsb
  have h' : (u : ℂ) ^ 2 + v * conj v = 1 := by
    rw [Complex.mul_conj]
    exact_mod_cast h
  simp only [pairRotation, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_assoc, smul_add, smul_sub, hb, hs, hbx, hsx, h1, h2,
    mul_zero, smul_zero, add_zero, zero_add, sub_zero]
  match_scalars
  · linear_combination -(u : ℂ) * h'
  · linear_combination -v * h'
  · ring
  · ring

end

/-! ### Two fermion modes -/

/-- Two different fermion modes, given by their annihilation operators `a` and `d`: the canonical
anticommutation relations. -/
structure IsFermionPair (a d : A) : Prop where
  /-- `a² = 0`. -/
  sq_left : a * a = 0
  /-- `d² = 0`. -/
  sq_right : d * d = 0
  /-- `{a, d} = 0`. -/
  anticomm : a * d + d * a = 0
  /-- `{a, d*} = 0`. -/
  anticomm_star : a * star d + star d * a = 0
  /-- `{a, a*} = 1`. -/
  car_left : a * star a + star a * a = 1
  /-- `{d, d*} = 1`. -/
  car_right : d * star d + star d * d = 1

namespace IsFermionPair

variable {a d : A} (h : IsFermionPair a d)
include h

omit [Algebra ℂ A] [StarModule ℂ A] in
/-- The two modes can be exchanged. -/
theorem symm : IsFermionPair d a where
  sq_left := h.sq_right
  sq_right := h.sq_left
  anticomm := by rw [add_comm, h.anticomm]
  anticomm_star := by
    have := congrArg star h.anticomm_star
    rwa [star_add, star_mul, star_mul, star_star, star_zero] at this
  car_left := h.car_right
  car_right := h.car_left

omit [Algebra ℂ A] [StarModule ℂ A] in
private theorem rules :
    d * a = -(a * d) ∧ star d * a = -(a * star d) ∧ star d * star a = -(star a * star d)
      ∧ a * star a * a = a ∧ d * star d * d = d
      ∧ a * (star d * d) = star d * d * a ∧ star a * (star d * d) = star d * d * star a := by
  have h1 : d * a = -(a * d) := eq_neg_of_add_eq_zero_right h.anticomm
  have h2 : star d * a = -(a * star d) := eq_neg_of_add_eq_zero_right h.anticomm_star
  have h3 : star d * star a = -(star a * star d) := by
    have := congrArg star h.anticomm
    rw [star_add, star_mul, star_mul, star_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  have h5 : star a * d = -(d * star a) := eq_neg_of_add_eq_zero_right h.symm.anticomm_star
  have hself : ∀ x y : A, x * x = 0 → x * y + y * x = 1 → x * y * x = x := by
    intro x y hx hxy
    have := congrArg (· * x) hxy
    simpa only [add_mul, one_mul, mul_assoc y, hx, mul_zero, add_zero] using this
  refine ⟨h1, h2, h3, hself _ _ h.sq_left h.car_left, hself _ _ h.sq_right h.car_right, ?_, ?_⟩
  · have e1 : a * star d = -(star d * a) := eq_neg_of_add_eq_zero_left h.anticomm_star
    have e2 : a * d = -(d * a) := eq_neg_of_add_eq_zero_left h.anticomm
    rw [← mul_assoc, e1, neg_mul, mul_assoc, e2, mul_neg, neg_neg, mul_assoc]
  · have e1 : star a * star d = -(star d * star a) := by rw [h3, neg_neg]
    rw [← mul_assoc, e1, neg_mul, mul_assoc, h5, mul_neg, neg_neg, mul_assoc]

omit [Algebra ℂ A] [StarModule ℂ A] in
/-- The pair `d a` squares to zero. -/
theorem pair_sq : d * a * (d * a) = 0 := by
  obtain ⟨h1, -⟩ := rules h
  rw [mul_assoc, ← mul_assoc a, show a * d = -(d * a) by rw [h1, neg_neg], neg_mul, mul_neg,
    mul_assoc d, h.sq_left, mul_zero, mul_zero, neg_zero]

omit [Algebra ℂ A] [StarModule ℂ A] in
/-- The pair `d a` is a partial isometry. -/
theorem pair_mul_star_mul : d * a * star (d * a) * (d * a) = d * a := by
  obtain ⟨-, -, -, haa, hdd, hcomm, -⟩ := rules h
  calc d * a * star (d * a) * (d * a) = d * a * star a * (star d * d * a) := by
        simp only [star_mul, mul_assoc]
    _ = d * (a * star a * a) * (star d * d) := by
        rw [← hcomm]
        simp only [mul_assoc]
    _ = d * (a * (star d * d)) := by rw [haa, mul_assoc]
    _ = d * star d * d * a := by
        rw [hcomm]
        simp only [mul_assoc]
    _ = d * a := by rw [hdd]

omit [Algebra ℂ A] [StarModule ℂ A] in
private theorem pair_rules :
    let b := d * a
    a * (b * star b) = 0 ∧ star d * (star b * b) = 0
      ∧ star d * star b = 0 ∧ star d * (b * star b) = a * star b
      ∧ b * star b * a = a - star d * b ∧ star d * b = a * (star b * b)
      ∧ star b * a = a * star b - star d := by
  intro b
  obtain ⟨h1, h2, h3, haa, hdd, hcomm, hcomm'⟩ := rules h
  have hb : star b = star a * star d := star_mul d a
  have hsd : star d * star d = 0 := by rw [← star_mul, h.sq_right, star_zero]
  have hds : star d * star b = 0 := by
    rw [hb, ← mul_assoc, h3, neg_mul, mul_assoc, hsd, mul_zero, neg_zero]
  -- the number operator of `d` commutes with `a` and `a*`
  have hn : ∀ x : A, x * (star d * d) = star d * d * x → ∀ y, x * (star d * (d * y))
      = star d * (d * (x * y)) := fun x hx y => by
    rw [← mul_assoc (star d), ← mul_assoc, hx]
    simp only [mul_assoc]
  refine ⟨?_, ?_, hds, ?_, ?_, ?_, ?_⟩
  · simp only [b, mul_assoc]
    rw [← mul_assoc a d, show a * d = -(d * a) by rw [h1, neg_neg], neg_mul, mul_assoc,
      ← mul_assoc a a, h.sq_left, zero_mul, mul_zero, neg_zero]
  · rw [← mul_assoc, hds, zero_mul]
  · calc star d * (b * star b) = star d * (d * (a * (star a * star d))) := by
          simp only [hb, b, mul_assoc]
      _ = a * (star d * (d * (star a * star d))) := (hn a hcomm _).symm
      _ = a * (star a * (star d * d * star d)) := by
          rw [← hn (star a) hcomm']
          simp only [mul_assoc]
      _ = a * star b := by
          rw [hb]
          congr 2
          have := congrArg star hdd
          simpa only [star_mul, star_star, ← mul_assoc] using this
  · have e : a * star d = -(star d * a) := eq_neg_of_add_eq_zero_left h.anticomm_star
    have hdd' : d * star d = 1 - star d * d := eq_sub_of_add_eq h.car_right
    calc b * star b * a = d * (a * star a * (star d * a)) := by
          simp only [hb, b, mul_assoc]
      _ = -(d * (a * star a * a * star d)) := by
          rw [h2, mul_neg, mul_neg]
          simp only [mul_assoc]
      _ = d * star d * a := by
          rw [haa, e, mul_neg, neg_neg, mul_assoc]
      _ = a - star d * b := by rw [hdd', sub_mul, one_mul, mul_assoc]
  · symm
    calc a * (star b * b) = a * (star a * (star d * (d * a))) := by
          simp only [hb, b, mul_assoc]
      _ = a * star a * (star d * d * a) := by simp only [mul_assoc]
      _ = a * star a * a * (star d * d) := by
          rw [← hcomm]
          simp only [mul_assoc]
      _ = star d * b := by
          rw [haa, hcomm, mul_assoc]
  · have haa' : a * star a = 1 - star a * a := eq_sub_of_add_eq h.car_left
    have e : a * star d = -(star d * a) := eq_neg_of_add_eq_zero_left h.anticomm_star
    rw [hb, ← mul_assoc a, haa', sub_mul, one_mul, mul_assoc (star a), h2, mul_assoc (star a) a,
      mul_neg]
    abel

omit [StarModule ℂ A] in
/-- **The Bogoliubov transformation of the first mode**: `U a = (u a - v d*) U`. -/
theorem pairRotation_mul_mode {u : ℝ} {v : ℂ} (huv : u ^ 2 + Complex.normSq v = 1) :
    pairRotation (d * a) u v * a
      = ((u : ℂ) • a - v • star d) * pairRotation (d * a) u v := by
  obtain ⟨r2, r3, r4, r5, r6, r7, r8⟩ := pair_rules h
  set b := d * a with hbdef
  have h' : (u : ℂ) ^ 2 + v * conj v = 1 := by
    rw [Complex.mul_conj]
    exact_mod_cast huv
  have hba : b * a = 0 := by rw [hbdef, mul_assoc, h.sq_left, mul_zero]
  have hab : a * b = 0 := by
    obtain ⟨h1, -⟩ := rules h
    rw [hbdef, ← mul_assoc, show a * d = -(d * a) by rw [h1, neg_neg], neg_mul, mul_assoc,
      h.sq_left, mul_zero, neg_zero]
  have l : pairRotation b u v * a
      = star d * b + (u : ℂ) • (a - star d * b) + v • (a * star b - star d) := by
    have r6' : b * (star b * a) = a - star d * b := by rw [← mul_assoc, r6]
    simp only [pairRotation, add_mul, sub_mul, one_mul, smul_mul_assoc, hba, smul_zero, sub_zero,
      mul_assoc (star b), mul_assoc b, mul_zero, zero_add]
    rw [r6', r8]
    module
  have r : ((u : ℂ) • a - v • star d) * pairRotation b u v
      = (u : ℂ) • a + ((u : ℂ) * ((u : ℂ) - 1)) • (star d * b) + ((u : ℂ) * v) • (a * star b)
        - v • star d - (v * ((u : ℂ) - 1)) • (a * star b) + (v * conj v) • (star d * b) := by
    simp only [pairRotation, mul_add, mul_sub, sub_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_add, hab, r2, r3, r4, r5, ← r7, smul_zero, sub_zero,
      zero_sub]
    module
  rw [l, r]
  match_scalars
  all_goals first | ring1 | linear_combination h' | linear_combination -h'

omit [StarModule ℂ A] in
/-- **The Bogoliubov transformation of the second mode**: `U d = (u d + v a*) U`. -/
theorem pairRotation_mul_otherMode {u : ℝ} {v : ℂ} (huv : u ^ 2 + Complex.normSq v = 1) :
    pairRotation (d * a) u v * d
      = ((u : ℂ) • d + v • star a) * pairRotation (d * a) u v := by
  have h' := h.symm.pairRotation_mul_mode (u := u) (v := -v) (by rwa [Complex.normSq_neg])
  have e : a * d = -(d * a) := eq_neg_of_add_eq_zero_left h.anticomm
  rwa [e, pairRotation_neg, neg_smul, sub_neg_eq_add] at h'

end IsFermionPair

end PhysicsMath.Mathematics

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Lee–Yang circle theorem

For a finite set `V`, pairs `p = (u, v)` with weights `-1 ≤ a p ≤ 1` and variables `z x`, the
polynomial `∑_{S ⊆ V} (∏_{p separated by S} a p) ∏_{x ∈ S} z x` has no zero with all
`‖z x‖ < 1`. In one variable, all its zeros lie on the unit circle. The proof multiplies in one
pair at a time and uses Asano's contraction. It is pure algebra; no physical assumption is used.

## Main results
- `asano_contraction`: Asano's contraction of two variables
- `leeYang_ne_zero`: no zeros in the open polydisc
- `norm_eq_one_of_leeYang_eq_zero`: the circle theorem

## References
- T. D. Lee, C. N. Yang, *Statistical theory of equations of state and phase transitions. II.
  Lattice gas and Ising model*, Phys. Rev. **87**, 410 (1952)
- T. Asano, *Theorems on the partition functions of the Heisenberg ferromagnets*, J. Phys. Soc.
  Japan **29**, 350 (1970)
-/

@[expose] public section

open Finset

namespace PhysicsMath.Mathematics

/-- **Asano's contraction**: if `α + β x + γ y + δ x y` has no zero with `‖x‖, ‖y‖ < 1`, then
`α + δ x` has no zero with `‖x‖ < 1`. -/
theorem asano_contraction {α β γ δ : ℂ}
    (h : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → α + β * x + γ * y + δ * x * y ≠ 0) :
    ∀ x : ℂ, ‖x‖ < 1 → α + δ * x ≠ 0 := by
  intro x hx h0
  have hα : α ≠ 0 := by simpa using h 0 0 (by simp) (by simp)
  have hδ : δ ≠ 0 := by
    rintro rfl
    exact hα (by simpa using h0)
  -- The two roots of `δ z² + (β + γ) z + α` have product `α / δ`, which lies in the disc.
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((β + γ) ^ 2 - 4 * δ * α) two_pos
  set r₁ := (-(β + γ) + s) / (2 * δ) with hr₁
  set r₂ := (-(β + γ) - s) / (2 * δ) with hr₂
  have hroot : ∀ r : ℂ, r = r₁ ∨ r = r₂ → α + β * r + γ * r + δ * r * r = 0 := by
    have hfac : ∀ r : ℂ, α + β * r + γ * r + δ * r * r = δ * (r - r₁) * (r - r₂) := by
      intro r
      rw [hr₁, hr₂]
      field_simp
      linear_combination hs
    rintro r (rfl | rfl) <;> rw [hfac] <;> ring
  have hprod : r₁ * r₂ = -x := by
    have hx' : α = -(δ * x) := eq_neg_of_add_eq_zero_left h0
    rw [hr₁, hr₂]
    field_simp
    linear_combination -hs + 4 * δ * hx'
  have hsmall : ‖r₁‖ < 1 ∨ ‖r₂‖ < 1 := by
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    have := one_le_mul_of_one_le_of_one_le hc.1 hc.2
    rw [← norm_mul, hprod, norm_neg] at this
    exact this.not_gt hx
  rcases hsmall with hr | hr
  · exact h r₁ r₁ hr hr (hroot _ (.inl rfl))
  · exact h r₂ r₂ hr hr (hroot _ (.inr rfl))

/-- The polynomial of one pair, `1 + a x + a y + x y`, has no zero in the open bidisc. -/
theorem pair_polynomial_ne_zero {a : ℝ} (ha : |a| ≤ 1) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    1 + a * x + a * y + x * y ≠ 0 := by
  intro h
  have h' : x * (a + y) = -(1 + a * y) := by linear_combination h
  have ha2 : a ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one a).mpr ha
  have hy2 : Complex.normSq y < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact (sq_lt_one_iff₀ (norm_nonneg _)).mpr hy
  have hle : ‖(a : ℂ) + y‖ ≤ ‖1 + a * y‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have : Complex.normSq (1 + a * y) - Complex.normSq (a + y)
        = (1 - a ^ 2) * (1 - Complex.normSq y) := by
      simp [Complex.normSq_apply]
      ring
    nlinarith [mul_nonneg (sub_nonneg.mpr ha2) (sub_nonneg.mpr hy2.le)]
  by_cases h0 : (a : ℂ) + y = 0
  · have hy' : y = -a := by linear_combination h0
    have : (1 : ℂ) + a * y = 0 := by
      rw [h0, mul_zero] at h'
      exact neg_eq_zero.mp h'.symm
    rw [hy'] at this hy
    have h1 : a ^ 2 = 1 := by
      have : (a : ℂ) ^ 2 = 1 := by linear_combination -this
      exact_mod_cast this
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at hy
    exact hy.ne ((sq_eq_one_iff.mp h1).elim (by rintro rfl; simp) (by rintro rfl; simp))
  · have := congrArg norm h'
    rw [norm_mul, norm_neg] at this
    have hlt := mul_lt_mul_of_pos_right hx (norm_pos_iff.mpr h0)
    rw [one_mul, this] at hlt
    exact hlt.not_ge hle

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weight of the pair `p` for the set `S`: `a p` if `S` separates the two points of `p`, and
`1` otherwise. -/
def pairWeight (a : V × V → ℝ) (p : V × V) (S : Finset V) : ℝ :=
  if (p.1 ∈ S ↔ p.2 ∈ S) then 1 else a p

/-- The polynomial `∑_S (∏_{p ∈ E} pairWeight p S) ∏_{x ∈ S} z x`. -/
def leeYangPolynomial (E : Finset (V × V)) (a : V × V → ℝ) (z : V → ℂ) : ℂ :=
  ∑ S : Finset V, (∏ p ∈ E, (pairWeight a p S : ℂ)) * ∏ x ∈ S, z x

private theorem sum_split {u v : V} (huv : u ≠ v) (F : Finset V → ℂ) :
    ∑ S : Finset V, F S = ∑ S ∈ ((univ.erase u).erase v).powerset,
      (F S + F (insert v S) + (F (insert u S) + F (insert u (insert v S)))) := by
  set W := (univ.erase u).erase v with hW
  have huW : u ∉ insert v W := by simp [hW, huv]
  have hvW : v ∉ W := by simp [hW]
  have huniv : (univ : Finset V) = insert u (insert v W) := by
    rw [hW, insert_erase (mem_erase.mpr ⟨huv.symm, mem_univ _⟩), insert_erase (mem_univ _)]
  rw [← powerset_univ, huniv, sum_powerset_insert huW, sum_powerset_insert hvW,
    sum_powerset_insert hvW]
  simp only [sum_add_distrib]

/-- The polynomial as an affine function of each of two of its variables, and the effect of one
more pair. -/
private theorem leeYang_insert {E : Finset (V × V)} {a : V × V → ℝ} {p : V × V} (hp : p ∉ E)
    (huv : p.1 ≠ p.2) (z : V → ℂ) : ∃ A B C D : ℂ,
      (∀ x y, leeYangPolynomial E a (Function.update (Function.update z p.1 x) p.2 y)
        = A + B * x + C * y + D * x * y)
      ∧ leeYangPolynomial (insert p E) a z
        = A + a p * B * z p.1 + a p * C * z p.2 + D * z p.1 * z p.2 := by
  obtain ⟨u, v⟩ := p
  dsimp only at huv ⊢
  set W := (univ.erase u).erase v with hW
  set c : Finset V → ℂ := fun S => ∏ q ∈ E, (pairWeight a q S : ℂ) with hc
  refine ⟨∑ S ∈ W.powerset, c S * ∏ x ∈ S, z x,
    ∑ S ∈ W.powerset, c (insert u S) * ∏ x ∈ S, z x,
    ∑ S ∈ W.powerset, c (insert v S) * ∏ x ∈ S, z x,
    ∑ S ∈ W.powerset, c (insert u (insert v S)) * ∏ x ∈ S, z x, ?_⟩
  have hnot : ∀ S ∈ W.powerset, u ∉ S ∧ v ∉ S ∧ u ∉ insert v S := fun S hS => by
    rw [mem_powerset] at hS
    have hu : u ∉ S := fun h => by simpa [hW] using hS h
    have hv : v ∉ S := fun h => by simpa [hW] using hS h
    exact ⟨hu, hv, by simp [hu, huv]⟩
  constructor
  · intro x y
    set z' := Function.update (Function.update z u x) v y with hz'
    have hz'u : z' u = x := by rw [hz', Function.update_of_ne huv, Function.update_self]
    have hz'v : z' v = y := by rw [hz', Function.update_self]
    have hz'S : ∀ S ∈ W.powerset, ∏ w ∈ S, z' w = ∏ w ∈ S, z w := fun S hS =>
      prod_congr rfl fun w hw => by
        rw [hz', Function.update_of_ne fun h => (hnot S hS).2.1 (by rwa [← h]),
          Function.update_of_ne fun h => (hnot S hS).1 (by rwa [← h])]
    rw [leeYangPolynomial, sum_split huv]
    simp only [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun S hS => ?_
    obtain ⟨hu, hv, hu'⟩ := hnot S hS
    rw [prod_insert hv, prod_insert hu', prod_insert hu, prod_insert hv, hz'S S hS, hz'u, hz'v]
    simp only [hc]
    ring
  · rw [leeYangPolynomial, sum_split huv]
    simp only [mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun S hS => ?_
    obtain ⟨hu, hv, hu'⟩ := hnot S hS
    have h0 : pairWeight a (u, v) S = 1 := by simp [pairWeight, hu, hv]
    have hv1 : pairWeight a (u, v) (insert v S) = a (u, v) := by
      simp [pairWeight, hu, huv]
    have hu1 : pairWeight a (u, v) (insert u S) = a (u, v) := by
      simp [pairWeight, hv, huv.symm]
    have h2 : pairWeight a (u, v) (insert u (insert v S)) = 1 := by simp [pairWeight]
    rw [prod_insert hv, prod_insert hu', prod_insert hu, prod_insert hv]
    simp only [prod_insert hp, h0, hv1, hu1, h2, hc, Complex.ofReal_one]
    ring

/-- **Lee–Yang**: the polynomial has no zero with all variables in the open unit disc. -/
theorem leeYang_ne_zero (E : Finset (V × V)) {a : V × V → ℝ} (ha : ∀ p, |a p| ≤ 1) {z : V → ℂ}
    (hz : ∀ x, ‖z x‖ < 1) : leeYangPolynomial E a z ≠ 0 := by
  induction E using Finset.induction_on generalizing z with
  | empty =>
    have : leeYangPolynomial ∅ a z = ∏ x, (z x + 1) := by
      simp [leeYangPolynomial, prod_add_one, powerset_univ]
    rw [this, prod_ne_zero_iff]
    intro x _ h
    have := hz x
    rw [eq_neg_of_add_eq_zero_left h] at this
    simp at this
  | insert p E hp ih =>
    by_cases huv : p.1 = p.2
    · have : leeYangPolynomial (insert p E) a z = leeYangPolynomial E a z :=
        sum_congr rfl fun S _ => by
          rw [prod_insert hp, pairWeight, huv, ite_eq_left Iff.rfl, Complex.ofReal_one, one_mul]
      rw [this]
      exact ih hz
    obtain ⟨A, B, C, D, haff, hins⟩ := leeYang_insert (a := a) hp huv z
    have hP : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → A + B * x + C * y + D * x * y ≠ 0 := by
      intro x y hx hy
      rw [← haff]
      refine ih fun w => ?_
      rw [Function.update_apply, Function.update_apply]
      split_ifs
      exacts [hy, hx, hz w]
    -- Contract the variable of the first point, then that of the second.
    have h1 : ∀ x y y' : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → ‖y'‖ < 1 →
        (A + C * y) * (1 + a p * y') + (B + D * y) * (a p + y') * x ≠ 0 := by
      intro x y y' hx hy hy'
      refine asano_contraction (β := (B + D * y) * (1 + a p * y'))
        (γ := (A + C * y) * (a p + y')) (fun s t hs ht => ?_) x hx
      have := mul_ne_zero (hP s y hs hy) (pair_polynomial_ne_zero (ha p) ht hy')
      intro h
      exact this (by linear_combination h)
    have h2 := asano_contraction (α := A + a p * B * z p.1) (β := C + D * a p * z p.1)
      (γ := a p * A + B * z p.1) (δ := a p * C + D * z p.1) (fun y y' hy hy' h =>
        h1 (z p.1) y y' (hz _) hy hy' (by linear_combination h)) (z p.2) (hz _)
    rw [hins]
    intro h
    exact h2 (by linear_combination h)

/-- **The Lee–Yang circle theorem**: with all variables equal, every zero has modulus one. -/
theorem norm_eq_one_of_leeYang_eq_zero (E : Finset (V × V)) {a : V × V → ℝ} (ha : ∀ p, |a p| ≤ 1)
    {z : ℂ} (h : leeYangPolynomial E a (fun _ => z) = 0) : ‖z‖ = 1 := by
  have hdisc : ∀ w : ℂ, leeYangPolynomial E a (fun _ => w) = 0 → 1 ≤ ‖w‖ := fun w hw =>
    not_lt.mp fun hlt => leeYang_ne_zero E ha (fun _ => hlt) hw
  refine le_antisymm ?_ (hdisc z h)
  have hz : z ≠ 0 := by
    rintro rfl
    have := hdisc 0 h
    norm_num at this
  -- Exchanging `S` with its complement shows that `1 / z` is a zero too.
  have hinv : leeYangPolynomial E a (fun _ => z⁻¹) = 0 := by
    have key : leeYangPolynomial E a (fun _ => z)
        = z ^ Fintype.card V * leeYangPolynomial E a (fun _ => z⁻¹) := by
      simp only [leeYangPolynomial, prod_const, mul_sum]
      refine (Fintype.sum_bijective compl compl_involutive.bijective _ _ fun S => ?_).symm
      have hw : ∀ p, pairWeight a p Sᶜ = pairWeight a p S := fun p => by
        simp only [pairWeight, mem_compl, not_iff_not]
      simp only [hw]
      rw [← card_add_card_compl S, pow_add, inv_pow]
      field_simp
    rw [h] at key
    exact (mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hz)
  have := hdisc _ hinv
  rw [norm_inv] at this
  exact (one_le_inv₀ (norm_pos_iff.mpr hz)).mp this

end PhysicsMath.Mathematics

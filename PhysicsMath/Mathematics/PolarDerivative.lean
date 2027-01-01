module

public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Laguerre's theorem on polar derivatives, for a half-plane

A point of the Riemann sphere is a vector `v ≠ 0` of `ℂ²`, which stands for `v₀ / v₁`. The form
`Re (v₀ v₁*)` is non-negative exactly on the closed right half-plane with the point at infinity.
The linear form `w₀ v₀ + w₁ v₁` has no zero there if `Re (w₀ w₁*) > 0`.

Let `p` be a polynomial of degree `M` without a zero in the closed right half-plane. Its polar
derivative `z₀ p' + z₁ (M p - X p')` with respect to a point `z` of this half-plane has the degree
`M - 1` and again no zero there (Laguerre). The proof shows that `∑ w(z) / w(v)`, over the linear
factors `w` of `p`, is not zero: the linear forms `w` with `w(v) > 0` and `Re (w₀ w₁*) > 0` are
closed under addition. Pure mathematics; no physical assumption is used.

## Main definitions
- `halfForm v`: the form `Re (v₀ v₁*)`
- `IsRightStable M p`: `p` has the degree `M` and no zero in the closed right half-plane
- `polarDerivative M z p`: the polar derivative

## Main results
- `dotProduct_ne_zero_of_halfForm`: where a linear form has no zero
- `sum_dotProduct_div_ne_zero`: the sum over the linear factors is not zero
- `IsRightStable.polarDerivative`: **Laguerre's theorem** for the half-plane

## References
- M. Marden, *Geometry of Polynomials*, Mathematical Surveys and Monographs 3, American
  Mathematical Society (1949), https://doi.org/10.1090/surv/003
-/

@[expose] public section

open Polynomial Matrix
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

/-- The form `Re (v₀ v₁*)`. It is non-negative on the closed right half-plane `Re (v₀ / v₁) ≥ 0`
with the point at infinity. -/
def halfForm (v : Fin 2 → ℂ) : ℝ := (v 0 * conj (v 1)).re

theorem halfForm_eq (v : Fin 2 → ℂ) :
    halfForm v = (v 0).re * (v 1).re + (v 0).im * (v 1).im := by
  simp [halfForm]

theorem halfForm_smul (c : ℂ) (v : Fin 2 → ℂ) :
    halfForm (c • v) = Complex.normSq c * halfForm v := by
  simp only [halfForm_eq, Complex.normSq_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re,
    Complex.mul_im]
  ring

/-- A linear form that vanishes at a point of the closed half-plane has `Re (n₀ n₁*) ≤ 0`. -/
theorem halfForm_nonpos_of_dotProduct_eq_zero {n v : Fin 2 → ℂ} (hv : 0 ≤ halfForm v)
    (hv0 : v ≠ 0) (h : n ⬝ᵥ v = 0) : halfForm n ≤ 0 := by
  have hpos : 0 < Complex.normSq (v 0) + Complex.normSq (v 1) := by
    refine lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      fun h0 => hv0 ?_
    have h1 := Complex.normSq_nonneg (v 0)
    have h2 := Complex.normSq_nonneg (v 1)
    exact funext (Fin.forall_fin_two.2 ⟨Complex.normSq_eq_zero.1 (by linarith),
      Complex.normSq_eq_zero.1 (by linarith)⟩)
  rw [dotProduct, Fin.sum_univ_two] at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.zero_re, Complex.add_im, Complex.mul_im,
    Complex.zero_im] at hr hi
  have key : halfForm n * (Complex.normSq (v 0) + Complex.normSq (v 1))
      = -((Complex.normSq (n 0) + Complex.normSq (n 1)) * halfForm v) := by
    simp only [halfForm_eq, Complex.normSq_apply]
    linear_combination ((n 1).re * (v 0).re - (n 1).im * (v 0).im + (n 0).re * (v 1).re
      - (n 0).im * (v 1).im) * hr + ((n 1).re * (v 0).im + (n 1).im * (v 0).re
      + (n 0).re * (v 1).im + (n 0).im * (v 1).re) * hi
  have h3 : 0 ≤ (Complex.normSq (n 0) + Complex.normSq (n 1)) * halfForm v :=
    mul_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) hv
  by_contra hn
  linarith [mul_pos (not_le.1 hn) hpos]

/-- A linear form with `Re (w₀ w₁*) > 0` has no zero in the closed half-plane. -/
theorem dotProduct_ne_zero_of_halfForm {w v : Fin 2 → ℂ} (hw : 0 < halfForm w)
    (hv : 0 ≤ halfForm v) (hv0 : v ≠ 0) : w ⬝ᵥ v ≠ 0 := fun h =>
  hw.not_ge (halfForm_nonpos_of_dotProduct_eq_zero hv hv0 h)

/-- The linear forms with `Re (w₀ w₁*) > 0` and a positive value at a fixed point of the closed
half-plane are closed under addition. -/
theorem halfForm_add_pos {w w' v : Fin 2 → ℂ} (hv : 0 ≤ halfForm v) (hv0 : v ≠ 0)
    (hw : 0 < halfForm w) (hw' : 0 < halfForm w') {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b')
    (h : w ⬝ᵥ v = b) (h' : w' ⬝ᵥ v = b') : 0 < halfForm (w + w') := by
  have h1 : halfForm ((b' : ℂ) • w - (b : ℂ) • w') ≤ 0 := by
    refine halfForm_nonpos_of_dotProduct_eq_zero hv hv0 ?_
    rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, h, h', smul_eq_mul, smul_eq_mul]
    ring
  have e : halfForm ((b' : ℂ) • w - (b : ℂ) • w') = b' * (b + b') * halfForm w
      + b * (b + b') * halfForm w' - b * b' * halfForm (w + w') := by
    simp only [halfForm_eq, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  have h2 : 0 < b' * (b + b') * halfForm w + b * (b + b') * halfForm w' := by positivity
  exact pos_of_mul_pos_right (by linarith : 0 < b * b' * halfForm (w + w')) (by positivity)

/-- **The sum over the linear factors**: for linear forms `w` with `Re (w₀ w₁*) > 0` and two
points `z`, `v` of the closed half-plane, `∑ w(z) / w(v)` is not zero. -/
theorem sum_dotProduct_div_ne_zero {s : Multiset (Fin 2 → ℂ)} (hs : s ≠ 0)
    (hw : ∀ w ∈ s, 0 < halfForm w) {v z : Fin 2 → ℂ}
    (hv : 0 ≤ halfForm v) (hv0 : v ≠ 0) (hz : 0 ≤ halfForm z) (hz0 : z ≠ 0) :
    (s.map fun w => w ⬝ᵥ z / w ⬝ᵥ v).sum ≠ 0 := by
  -- the sum is the value at `z` of one linear form `W` with `W(v) > 0`
  obtain ⟨W, b, -, h1, -, h2⟩ : ∃ (W : Fin 2 → ℂ) (b : ℝ), 0 < b ∧ 0 < halfForm W ∧
      W ⬝ᵥ v = b ∧ W ⬝ᵥ z = (s.map fun w => w ⬝ᵥ z / w ⬝ᵥ v).sum := by
    refine Multiset.sum_induction_nonempty (fun c => ∃ (W : Fin 2 → ℂ) (b : ℝ), 0 < b ∧
      0 < halfForm W ∧ W ⬝ᵥ v = b ∧ W ⬝ᵥ z = c) ?_ (by simpa using hs) fun c hc => ?_
    · rintro _ _ ⟨W, b, hb, h1, h2, rfl⟩ ⟨W', b', hb', h1', h2', rfl⟩
      exact ⟨W + W', b + b', add_pos hb hb', halfForm_add_pos hv hv0 h1 h1' hb hb' h2 h2', by
        rw [add_dotProduct, h2, h2', Complex.ofReal_add], add_dotProduct _ _ _⟩
    · obtain ⟨w, hws, rfl⟩ := Multiset.mem_map.1 hc
      have hne := dotProduct_ne_zero_of_halfForm (hw w hws) hv hv0
      refine ⟨(w ⬝ᵥ v)⁻¹ • w, 1, one_pos, ?_, ?_, ?_⟩
      · rw [halfForm_smul]
        exact mul_pos (Complex.normSq_pos.2 (inv_ne_zero hne)) (hw w hws)
      · rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hne, Complex.ofReal_one]
      · rw [smul_dotProduct, smul_eq_mul, div_eq_inv_mul]
  exact h2 ▸ dotProduct_ne_zero_of_halfForm h1 hz hz0

/-! ## Polar derivatives -/

/-- The polynomial `p` has the degree `M` and no zero in the closed right half-plane. -/
def IsRightStable (M : ℕ) (p : ℂ[X]) : Prop :=
  p.natDegree = M ∧ ∀ v : ℂ, 0 ≤ v.re → p.eval v ≠ 0

/-- The polar derivative of a polynomial of degree at most `M` with respect to the point `z`:
`z₀ p' + z₁ (M p - X p')`. -/
noncomputable def polarDerivative (M : ℕ) (z : Fin 2 → ℂ) (p : ℂ[X]) : ℂ[X] :=
  C (z 0) * derivative p + C (z 1) * ((M : ℂ[X]) * p - X * derivative p)

theorem coeff_polarDerivative (M : ℕ) (z : Fin 2 → ℂ) (p : ℂ[X]) (a : ℕ) :
    (polarDerivative M z p).coeff a
      = z 0 * ((a + 1) * p.coeff (a + 1)) + z 1 * ((M - a) * p.coeff a) := by
  rw [polarDerivative, coeff_add, coeff_C_mul, coeff_C_mul, coeff_sub, coeff_derivative,
    ← C_eq_natCast, coeff_C_mul]
  cases a with
  | zero => simp only [coeff_X_mul_zero, Nat.cast_zero, sub_zero]; ring
  | succ a => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- **Laguerre's theorem** for the closed right half-plane: the polar derivative with respect to a
point of the half-plane has one degree less and no zero in the half-plane. -/
theorem IsRightStable.polarDerivative {M : ℕ} {p : ℂ[X]} (hp : IsRightStable (M + 1) p)
    {z : Fin 2 → ℂ} (hz : 0 ≤ halfForm z) (hz0 : z ≠ 0) :
    IsRightStable M (polarDerivative (M + 1) z p) := by
  obtain ⟨hd, hne⟩ := hp
  have hsp : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = M + 1 := by rw [← hd]; exact hsp.natDegree_eq_card_roots.symm
  have hp0 : p ≠ 0 := fun h => by simp [h] at hd
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp0
  -- the linear factors `v₀ - r v₁`
  set s : Multiset (Fin 2 → ℂ) := p.roots.map fun r => ![1, -r] with hs
  have hs0 : s ≠ 0 := by
    rw [hs, Ne, Multiset.map_eq_zero, ← Multiset.card_eq_zero, hcard]
    exact M.succ_ne_zero
  have hpos : ∀ w ∈ s, 0 < halfForm w := by
    intro w hw
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hw
    have h1 : ¬0 ≤ r.re := fun h => hne r h (isRoot_of_mem_roots hr)
    simpa [halfForm_eq] using h1
  have key : ∀ {v : Fin 2 → ℂ}, 0 ≤ halfForm v → v ≠ 0 →
      (p.roots.map fun r => (z 0 - r * z 1) / (v 0 - r * v 1)).sum ≠ 0 := by
    intro v hv hv0
    have h := sum_dotProduct_div_ne_zero hs0 hpos hv hv0 hz hz0
    rw [hs, Multiset.map_map] at h
    simpa [Function.comp_def, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using h
  refine ⟨?_, fun v hv => ?_⟩
  · have h1 := key (v := ![1, 0]) (by simp [halfForm_eq]) (by simp)
    have h2 : (PhysicsMath.Mathematics.polarDerivative (M + 1) z p).coeff M ≠ 0 := by
      have h3 : p.coeff M = -p.leadingCoeff * p.roots.sum := by
        rw [← hsp.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff, nextCoeff, hd]
        simp
      have h4 : p.coeff (M + 1) = p.leadingCoeff := by rw [leadingCoeff, hd]
      have h5 : (p.roots.map fun r => (z 0 - r * z 1) / ((![1, 0] : Fin 2 → ℂ) 0
          - r * (![1, 0] : Fin 2 → ℂ) 1)).sum = (M + 1) * z 0 - p.roots.sum * z 1 := by
        simp only [cons_val_zero, cons_val_one, mul_zero, sub_zero, div_one, Multiset.sum_map_sub,
          Multiset.map_const', Multiset.sum_replicate, hcard, Multiset.sum_map_mul_right,
          Multiset.map_id', nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [h5] at h1
      rw [coeff_polarDerivative, h3, h4]
      have h6 := mul_ne_zero hlc h1
      convert h6 using 1
      push_cast
      ring
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.2 fun a ha => ?_)
      (le_natDegree_of_ne_zero h2)
    rw [coeff_polarDerivative, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < a + 1)]
    rcases (Nat.succ_le_iff.2 ha).eq_or_lt with h | h
    · rw [← h]; push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < a)]; ring
  · have h1 := key (v := ![v, 1]) (by simpa [halfForm_eq] using hv) (by simp)
    have hv' := hne v hv
    have h2 : (PhysicsMath.Mathematics.polarDerivative (M + 1) z p).eval v
        = p.eval v * (p.roots.map fun r => (z 0 - r * z 1) / ((![v, 1] : Fin 2 → ℂ) 0
          - r * (![v, 1] : Fin 2 → ℂ) 1)).sum := by
      have h3 : (p.roots.map fun r => (z 0 - r * z 1) / ((![v, 1] : Fin 2 → ℂ) 0
          - r * (![v, 1] : Fin 2 → ℂ) 1)).sum
          = (p.roots.map fun r => (z 0 - v * z 1) * (1 / (v - r)) + z 1).sum := by
        refine congrArg _ (Multiset.map_congr rfl fun r hr => ?_)
        have h4 : v - r ≠ 0 := fun h => hv' (sub_eq_zero.1 h ▸ isRoot_of_mem_roots hr)
        simp only [cons_val_zero, cons_val_one, mul_one]
        field_simp
        ring
      rw [h3, Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.map_const',
        Multiset.sum_replicate, hcard, mul_add, mul_left_comm,
        ← hsp.eval_derivative_eq_eval_mul_sum hv']
      simp only [PhysicsMath.Mathematics.polarDerivative, eval_add, eval_mul, eval_C, eval_sub,
        eval_natCast, eval_X, nsmul_eq_mul]
      ring
    rw [h2]
    exact mul_ne_zero hv' h1

end PhysicsMath.Mathematics

module

public import PhysicsMath.Mathematics.ZonalConvolutionThree

/-!
# The zeros of a convolution of zonal polynomials on the circle

Let `f` and `g` be real polynomials whose zeros are all real and at most `-1`. Then the same holds
for their convolution `f ⋆ g` over the unit circle, that is for `δ = 1/2`. In other variables this
is a theorem of Malo on the products `∑ aₖ bₖ zᵏ`.

Write `2t = p² + q²` with `p q = 1` and `Re p > 0`. For `f = ∏ (t + x)` and `g = ∏ (t + y)` of
degrees with the sum `M`, the number `2ᴹ (f ⋆ g)(t)` is the coefficient of `zᴹ` in
`∏ (p z² + 2 x z + q) ∏ (q z² + 2 y z + p)`. For `x, y ≥ 1` all zeros of this polynomial lie in the
open left half-plane, and then none of its coefficients vanishes. Pure mathematics; no physical
assumption is used.

## Main results
- `IsRightStable.coeff_ne_zero`: a polynomial without zeros in the closed right half-plane has no
  vanishing coefficient
- `coeff_eq_zonalConv_half`: the convolution as a coefficient
- `ZerosLeNegOne.zonalConv_half`: **the convolution on the circle preserves the polynomials with
  real zeros at most `-1`**

## Not covered
- The spheres of `ℝᴺ` with `N ≥ 4`; see `ZonalConvolutionThree.lean`.

## References
- T. S. Tomar, *Positive correlation of bond energies in the O(3) and O(4) models*, preprint
  (November 2026, version 5), Lemma 4.6, with a proof by Malo's theorem,
  https://www.alphaxiv.org/abs/2612.bond-energy-correlation-o3-o4
- I. D'Ambrosio, *Partition function zeros of ferromagnetic classical rotors with any number of
  components are purely imaginary*, preprint (December 2026, version 2), Theorem 4.1,
  https://hexagonmath.org/abs/2612.05780v2
- J. Damböck, *Series closure for all entire inputs via the sphere contraction theorem, in every
  dimension at least two*, public note (December 2026),
  https://github.com/OpenRSI-Foundation/physics-commons/issues/10434
-/

@[expose] public section

open Polynomial Matrix Finset
open scoped Nat

namespace PhysicsMath.Mathematics

/-- **No coefficient vanishes** if a polynomial has no zero in the closed right half-plane. -/
theorem IsRightStable.coeff_ne_zero {M : ℕ} {p : ℂ[X]} (hp : IsRightStable M p) {k : ℕ}
    (hk : k ≤ M) : p.coeff k ≠ 0 := by
  have hcard : (Multiset.replicate k ![(1 : ℂ), 0] + Multiset.replicate (M - k) ![0, 1]).card = M :=
    by rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate]; omega
  have h := fischerPairing_prod_ne_zero (p := p)
    (Z := Multiset.replicate k ![1, 0] + Multiset.replicate (M - k) ![0, 1]) (fun z hz => by
      rcases Multiset.mem_add.1 hz with hz | hz <;> rw [Multiset.eq_of_mem_replicate hz] <;>
        simp [halfForm_eq]) (by rwa [hcard])
  rw [hcard, Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate, Multiset.prod_add,
    Multiset.prod_replicate, Multiset.prod_replicate] at h
  intro h0
  refine h (sum_eq_zero fun a _ => ?_)
  by_cases hak : a = k
  · rw [hak, h0, mul_zero, mul_zero]
  · simp [linearFactor, coeff_X_pow, hak]

/-- The quadratic polynomials `p z² + 2 x z + q` with `p q = 1`, `Re p > 0` and `x ≥ 1` have no
zero in the closed right half-plane. -/
theorem isRightStable_quadratic {p q : ℂ} (hpq : p * q = 1) (hp : 0 < p.re) {x : ℝ} (hx : 1 ≤ x) :
    IsRightStable 2 (C p * X ^ 2 + C (2 * x : ℂ) * X + C q) := by
  have hp0 : p ≠ 0 := left_ne_zero_of_mul_eq_one hpq
  refine ⟨natDegree_quadratic hp0, fun v hv h => ?_⟩
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at h
  -- the zeros are `-r q` with real `r > 0`
  have h1 : (p * v + x) ^ 2 = ((x ^ 2 - 1 : ℝ) : ℂ) := by
    push_cast
    linear_combination p * h - hpq
  have h2 : 0 ≤ x ^ 2 - 1 := by nlinarith
  obtain ⟨s, hs, hsv⟩ : ∃ s : ℝ, s ^ 2 = x ^ 2 - 1 ∧ p * v + x = s := by
    have h3 : (p * v + x) ^ 2 = ((√(x ^ 2 - 1) : ℝ) : ℂ) ^ 2 := by
      rw [h1, ← Complex.ofReal_pow, Real.sq_sqrt h2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
    · exact ⟨_, Real.sq_sqrt h2, h4⟩
    · exact ⟨-√(x ^ 2 - 1), by rw [neg_sq, Real.sq_sqrt h2], by rw [h4, Complex.ofReal_neg]⟩
  have hsx : s < x := by nlinarith
  have h3 : p * v = ((s - x : ℝ) : ℂ) := by push_cast; linear_combination hsv
  have hr := congrArg Complex.re h3
  have hi := congrArg Complex.im h3
  rw [Complex.mul_re, Complex.ofReal_re] at hr
  rw [Complex.mul_im, Complex.ofReal_im] at hi
  have h4 : Complex.normSq p * v.re = p.re * (s - x) := by
    rw [Complex.normSq_apply, ← hr]
    linear_combination p.im * hi
  have h5 : 0 ≤ Complex.normSq p * v.re := mul_nonneg (Complex.normSq_nonneg p) hv
  nlinarith [mul_pos hp (sub_pos.2 hsx)]

/-! ## The convolution as a coefficient -/

/-- The coefficient of `zⁱ⁺ʲ` in `(p z² + q)ⁱ (q z² + p)ʲ`. -/
noncomputable def circleCoeff (p q : ℂ) (i j : ℕ) : ℂ :=
  ((C p * X ^ 2 + C q) ^ i * (C q * X ^ 2 + C p) ^ j).coeff (i + j)

theorem circleCoeff_comm (p q : ℂ) (i j : ℕ) : circleCoeff p q i j = circleCoeff q p j i := by
  rw [circleCoeff, circleCoeff, mul_comm ((C p * X ^ 2 + C q) ^ i), add_comm i j]

/-- The recursion of the coefficients: the coefficient of `zᴸ` in `z P' - L P` is zero. -/
theorem circleCoeff_rec {p q t : ℂ} (hpq : p * q = 1) (ht : 2 * t = p ^ 2 + q ^ 2) (i j : ℕ) :
    (i + j + 1) * circleCoeff p q (i + 1) j
      = 4 * (i * circleCoeff p q (i - 1) j + j * t * circleCoeff p q i (j - 1)) := by
  set A : ℂ[X] := C p * X ^ 2 + C q with hA
  set B : ℂ[X] := C q * X ^ 2 + C p with hB
  have hpq' : (C p * C q : ℂ[X]) = 1 := by rw [← C_mul, hpq, C_1]
  have ht' : (C 2 * C t : ℂ[X]) = C p ^ 2 + C q ^ 2 := by
    rw [← C_mul, ht, C_add, C_pow, C_pow]
  have h0 : ∀ (P : ℂ[X]) (L : ℕ), (X * derivative P - C (L : ℂ) * P).coeff L = 0 := fun P L => by
    rw [coeff_sub, coeff_C_mul]
    cases L with
    | zero => simp
    | succ L => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  have h1 : ∀ i : ℕ, X * derivative (A ^ i) = C (2 * i : ℂ) * (C p * X ^ 2 * A ^ (i - 1)) :=
    fun i => by
      rw [derivative_pow, hA]
      simp only [derivative_add, derivative_C_mul_X_pow, derivative_C, C_mul, map_natCast,
        map_ofNat]
      push_cast
      ring
  have h2 : ∀ j : ℕ, X * derivative (B ^ j) = C (2 * j : ℂ) * (C q * X ^ 2 * B ^ (j - 1)) :=
    fun i => by
      rw [derivative_pow, hB]
      simp only [derivative_add, derivative_C_mul_X_pow, derivative_C, C_mul, map_natCast,
        map_ofNat]
      push_cast
      ring
  have hdi : ∀ i : ℕ, C (i : ℂ) * (A * A ^ (i - 1)) = C (i : ℂ) * A ^ i := fun i => by
    rcases i with _ | i
    · simp
    · rw [Nat.add_sub_cancel, ← pow_succ']
  have hdj : ∀ j : ℕ, C (j : ℂ) * (B * B ^ (j - 1)) = C (j : ℂ) * B ^ j := fun i => by
    rcases i with _ | i
    · simp
    · rw [Nat.add_sub_cancel, ← pow_succ']
  have h3 := h0 ((C p * X ^ 2 - C q) * (A ^ i * B ^ j)) (i + j + 1)
  have h4 : X * derivative ((C p * X ^ 2 - C q) * (A ^ i * B ^ j))
      - C ((i + j + 1 : ℕ) : ℂ) * ((C p * X ^ 2 - C q) * (A ^ i * B ^ j))
      = C (i + j + 1 : ℂ) * (A ^ (i + 1) * B ^ j)
        - X ^ 2 * (C (4 * i : ℂ) * (A ^ (i - 1) * B ^ j) + C (4 * (j * t) : ℂ)
          * (A ^ i * B ^ (j - 1))) := by
    have e1 := h1 i
    have e2 := h2 j
    have e3 := hdi i
    have e4 := hdj j
    have e5 : derivative (C p * X ^ 2 - C q) = C p * (C 2 * X) := by
      rw [derivative_sub, derivative_C_mul, derivative_X_sq, derivative_C, sub_zero]
    rw [derivative_mul, derivative_mul, e5]
    simp only [C_mul, C_add, map_ofNat, C_1, map_natCast] at e1 e2 e3 e4 ht' ⊢
    push_cast
    linear_combination (C p * X ^ 2 - C q) * B ^ j * e1 + (C p * X ^ 2 - C q) * A ^ i * e2
      + 2 * C p * X ^ 2 * B ^ j * e3 + 2 * C p * X ^ 2 * A ^ i * e4
      - 4 * (i : ℂ[X]) * X ^ 2 * A ^ (i - 1) * B ^ j * hpq'
      + 2 * (j : ℂ[X]) * X ^ 2 * A ^ i * B ^ (j - 1) * ht'
  rw [h4, coeff_sub, coeff_C_mul, coeff_X_pow_mul'] at h3
  have h5 : (i + j + 1 : ℂ) * circleCoeff p q (i + 1) j
      = (i + j + 1) * (A ^ (i + 1) * B ^ j).coeff (i + j + 1) := by
    rw [circleCoeff, ← hA, ← hB, show i + 1 + j = i + j + 1 by ring]
  rw [h5, sub_eq_zero.1 h3]
  rcases Nat.eq_zero_or_pos (i + j) with h6 | h6
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp
  · rw [ite_eq_left (by omega), coeff_add, coeff_C_mul, coeff_C_mul]
    have h7 : (i : ℂ) * (A ^ (i - 1) * B ^ j).coeff (i + j + 1 - 2)
        = i * circleCoeff p q (i - 1) j := by
      rcases i with _ | i
      · simp
      · rw [circleCoeff, ← hA, ← hB, show i + 1 + j + 1 - 2 = i + 1 - 1 + j by omega]
    have h8 : (j : ℂ) * (A ^ i * B ^ (j - 1)).coeff (i + j + 1 - 2)
        = j * circleCoeff p q i (j - 1) := by
      rcases j with _ | j
      · simp
      · rw [circleCoeff, ← hA, ← hB, show i + (j + 1) + 1 - 2 = i + (j + 1 - 1) by omega]
    linear_combination 4 * h7 + 4 * t * h8

/-- The coefficients are the values of the convolution for `δ = 1/2` on the powers of `X`, because
both solve the same recursions. -/
theorem circleCoeff_eq_zonalConv {p q t : ℂ} (hpq : p * q = 1) (ht : 2 * t = p ^ 2 + q ^ 2)
    (i j : ℕ) :
    circleCoeff p q i j = 2 ^ (i + j) * aeval t (zonalConv (1 / 2) (X ^ i) (X ^ j)) := by
  set E : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℂ := (basisMonomials ℝ).constr ℝ fun i =>
    (basisMonomials ℝ).constr ℝ fun j => circleCoeff p q i j / 2 ^ (i + j) with hE
  have hv : ∀ i j : ℕ, E (X ^ i) (X ^ j) = circleCoeff p q i j / 2 ^ (i + j) := fun i j => by
    have e : ∀ i : ℕ, (X ^ i : ℝ[X]) = basisMonomials ℝ i := fun i => by
      simp [coe_basisMonomials, monomial_one_right_eq_X_pow]
    rw [e, e, hE, Module.Basis.constr_basis, Module.Basis.constr_basis]
  have h2 : ∀ n : ℕ, (2 : ℂ) ^ n ≠ 0 := fun n => pow_ne_zero n two_ne_zero
  have left : ∀ {p q : ℂ}, p * q = 1 → 2 * t = p ^ 2 + q ^ 2 → ∀ i j : ℕ,
      (i + j + 1 : ℂ) * (circleCoeff p q (i + 1) j / 2 ^ (i + 1 + j))
        = i * (circleCoeff p q (i - 1) j / 2 ^ (i - 1 + j))
          + j * t * (circleCoeff p q i (j - 1) / 2 ^ (i + (j - 1))) := by
    intro p q hpq ht i j
    have h := circleCoeff_rec hpq ht i j
    have h3 : (i : ℂ) * (circleCoeff p q (i - 1) j / 2 ^ (i - 1 + j))
        = 2 * (i * circleCoeff p q (i - 1) j) / 2 ^ (i + j) := by
      rcases i with _ | i
      · simp
      · rw [Nat.add_sub_cancel, show i + 1 + j = i + j + 1 by ring, pow_succ]
        field_simp
    have h4 : (j : ℂ) * (circleCoeff p q i (j - 1) / 2 ^ (i + (j - 1)))
        = 2 * (j * circleCoeff p q i (j - 1)) / 2 ^ (i + j) := by
      rcases j with _ | j
      · simp
      · rw [Nat.add_sub_cancel, ← add_assoc, pow_succ]
        field_simp
    rw [mul_right_comm (j : ℂ), h4, h3, show i + 1 + j = i + j + 1 by ring, pow_succ]
    have := h2 (i + j)
    field_simp
    linear_combination h
  suffices h : IsZonalPairing (1 / 2) t E by
    rw [← h.eq_zonalConv one_half_pos, hv, mul_div_cancel₀ _ (h2 _)]
  refine ⟨?_, fun i j => ?_, fun i j => ?_⟩
  · simpa [circleCoeff] using hv 0 0
  · rw [hv, hv, hv, ← left hpq ht]
    push_cast
    ring
  · have h := left (p := q) (q := p) (by rw [mul_comm, hpq]) (by rw [ht, add_comm]) j i
    rw [hv, hv, hv, circleCoeff_comm p q, circleCoeff_comm p q, circleCoeff_comm p q,
      show i + (j + 1) = j + 1 + i by ring, show i + (j - 1) = j - 1 + i by ring,
      show i - 1 + j = j + (i - 1) by ring, ← h]
    push_cast
    ring

/-- **The convolution on the circle as a coefficient**: for `f = ∏ (X + x)` and `g = ∏ (X + y)` of
degrees with the sum `M`, and `2t = p² + q²` with `p q = 1`, the coefficient of `zᴹ` in
`∏ (p z² + 2 x z + q) ∏ (q z² + 2 y z + p)` is `2ᴹ (f ⋆ g)(t)`. -/
theorem coeff_eq_zonalConv_half {p q t : ℂ} (hpq : p * q = 1) (ht : 2 * t = p ^ 2 + q ^ 2)
    (x y : Multiset ℝ) :
    ((x.map fun r : ℝ => C p * X ^ 2 + C (2 * r : ℂ) * X + C q).prod
        * (y.map fun r : ℝ => C q * X ^ 2 + C (2 * r : ℂ) * X + C p).prod).coeff (x.card + y.card)
      = 2 ^ (x.card + y.card) * aeval t (zonalConv (1 / 2) (x.map fun r => X + C r).prod
          (y.map fun r => X + C r).prod) := by
  set A : ℂ[X] := C p * X ^ 2 + C q with hA
  set B : ℂ[X] := C q * X ^ 2 + C p with hB
  set F : Multiset ℝ → ℂ[X] := fun x =>
    (x.map fun r : ℝ => C p * X ^ 2 + C (2 * r : ℂ) * X + C q).prod with hF
  set G : Multiset ℝ → ℂ[X] := fun y =>
    (y.map fun r : ℝ => C q * X ^ 2 + C (2 * r : ℂ) * X + C p).prod with hG
  set f : Multiset ℝ → ℝ[X] := fun x => (x.map fun r => X + C r).prod with hf
  have hlin : ∀ (r : ℝ) (x : Multiset ℝ) (m : ℕ),
      f (r ::ₘ x) * X ^ m = f x * X ^ (m + 1) + r • (f x * X ^ m) := fun r x m => by
    simp only [hf, Multiset.map_cons, Multiset.prod_cons, smul_eq_C_mul]
    ring
  have key : ∀ (x y : Multiset ℝ) (m n : ℕ),
      (F x * G y * (A ^ m * B ^ n)).coeff (x.card + y.card + (m + n))
        = 2 ^ (x.card + y.card + (m + n))
          * aeval t (zonalConv (1 / 2) (f x * X ^ m) (f y * X ^ n)) := by
    intro x
    induction x using Multiset.induction_on with
    | empty =>
      intro y
      induction y using Multiset.induction_on with
      | empty =>
        intro m n
        have h := circleCoeff_eq_zonalConv hpq ht m n
        rw [circleCoeff, ← hA, ← hB] at h
        simpa only [hF, hG, hf, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, one_mul,
          zero_add] using h
      | cons r y ih =>
        intro m n
        have h1 := ih m (n + 1)
        have h2 := ih m n
        have e1 : F 0 * G (r ::ₘ y) * (A ^ m * B ^ n) = F 0 * G y * (A ^ m * B ^ (n + 1))
            + C (2 * r : ℂ) * (X * (F 0 * G y * (A ^ m * B ^ n))) := by
          simp only [hG, hB, Multiset.map_cons, Multiset.prod_cons]
          ring
        have e2 : Multiset.card (0 : Multiset ℝ) + (r ::ₘ y).card + (m + n)
            = Multiset.card (0 : Multiset ℝ) + y.card + (m + n) + 1 := by
          rw [Multiset.card_cons]; ring
        rw [← add_assoc m n 1, ← add_assoc] at h1
        rw [hlin, e1, e2, coeff_add, coeff_C_mul, coeff_X_mul, h1, h2, map_add, map_smul, map_add,
          map_smul, Complex.real_smul]
        ring
    | cons r x ih =>
      intro y m n
      have h1 := ih y (m + 1) n
      have h2 := ih y m n
      have e1 : F (r ::ₘ x) * G y * (A ^ m * B ^ n) = F x * G y * (A ^ (m + 1) * B ^ n)
          + C (2 * r : ℂ) * (X * (F x * G y * (A ^ m * B ^ n))) := by
        simp only [hF, hA, Multiset.map_cons, Multiset.prod_cons]
        ring
      have e2 : (r ::ₘ x).card + y.card + (m + n) = x.card + y.card + (m + n) + 1 := by
        rw [Multiset.card_cons]; ring
      rw [show m + 1 + n = m + n + 1 by ring, ← add_assoc] at h1
      rw [hlin, e1, e2, coeff_add, coeff_C_mul, coeff_X_mul, h1, h2, map_add,
        LinearMap.add_apply, LinearMap.map_smul₂, map_add, map_smul, Complex.real_smul]
      ring
  simpa only [pow_zero, mul_one, add_zero] using key x y 0 0

theorem IsRightStable.mul {M N : ℕ} {p q : ℂ[X]} (hp : IsRightStable M p)
    (hq : IsRightStable N q) : IsRightStable (M + N) (p * q) := by
  have h0 : ∀ {M : ℕ} {p : ℂ[X]}, IsRightStable M p → p ≠ 0 := fun h h1 =>
    h.2 0 le_rfl (by rw [h1, eval_zero])
  refine ⟨by rw [natDegree_mul (h0 hp) (h0 hq), hp.1, hq.1], fun v hv => ?_⟩
  rw [eval_mul]
  exact mul_ne_zero (hp.2 v hv) (hq.2 v hv)

/-- **The convolution on the circle preserves the polynomials with real zeros at most `-1`.** -/
theorem ZerosLeNegOne.zonalConv_half {f g : ℝ[X]} (hf : ZerosLeNegOne f) (hg : ZerosLeNegOne g) :
    ZerosLeNegOne (zonalConv (1 / 2) f g) := by
  refine zonalConv_of_prod one_half_pos (fun x y hx hy t ht => ?_) hf hg
  obtain ⟨p, hp, h2t⟩ := exists_half_sq_add_inv_sq ht
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hpq : p * p⁻¹ = 1 := mul_inv_cancel₀ hp0
  have hq : 0 < p⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos hp (Complex.normSq_pos.2 hp0)
  have hprod : ∀ {p q : ℂ}, p * q = 1 → 0 < p.re → ∀ x : Multiset ℝ, (∀ r ∈ x, 1 ≤ r) →
      IsRightStable (2 * x.card)
        (x.map fun r : ℝ => C p * X ^ 2 + C (2 * r : ℂ) * X + C q).prod := by
    intro p q hpq hp x hx
    induction x using Multiset.induction_on with
    | empty => exact ⟨by simp, fun v _ => by simp⟩
    | cons r x ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_add, mul_one, add_comm]
      exact (isRightStable_quadratic hpq hp (hx r (Multiset.mem_cons_self r x))).mul
        (ih fun s hs => hx s (Multiset.mem_cons_of_mem hs))
  have h := ((hprod hpq hp x hx).mul (hprod (by rw [mul_comm, hpq]) hq y hy)).coeff_ne_zero
    (k := x.card + y.card) (by omega)
  rw [coeff_eq_zonalConv_half hpq h2t] at h
  exact right_ne_zero_of_mul h

end PhysicsMath.Mathematics

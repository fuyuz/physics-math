module

public import PhysicsMath.Mathematics.BandPolynomialGaps

/-!
# The slowest zero belongs to a polynomial without gaps

Let `μ` be a zero of `p - c` in the closed upper half-plane, where `p` is a band polynomial
(`BandPolynomial.lean`), and let `Re (u μ)` have the smallest value in the whole class
(`IsSlowestZero`), with `Re u > 0` and `Im u > 0`. Then `|p| = 2` at all critical points of `p`: all
gaps are closed. So the extremal polynomials are those of Chebyshev (`ChebyshevBand.lean`).

If a gap at `ξ` is opened by a small amount `ε`, then `μ` moves by `ε m` with `m = μ²/(μ - ξ)`.
- A zero on the real axis is a double zero at a critical point. If its gap is closed by a small
  amount, two complex zeros leave the axis, and `Re (u μ)` decreases.
- If `Re (u m) < 0`, opening the gap decreases `Re (u μ)`.
- If `Re (u m) > 0`, closing it decreases `Re (u μ)`, unless it is already closed.
- If `Re (u m) = 0`, then `ξ` is the last critical point. By `re_second_order_neg` the change to the
  second order is negative.

Pure mathematics; no physical assumption is used.

## Main results
- `IsSlowestZero.im_pos`: the slowest zero is not real
- `IsSlowestZero.re_mul_nonneg`: **opening a gap does not decrease `Re (u μ)`**
- `IsSlowestZero.abs_eval_eq_two`: **all gaps are closed**
-/

@[expose] public section

open Filter Finset Polynomial
open scoped Topology

namespace PhysicsMath.Mathematics

variable {n m : ℕ} {c b : ℝ} {p : ℝ[X]} {u μ : ℂ}

/-- The expansion of `exists_expansion` for real polynomials at complex points. -/
theorem exists_aeval_expansion (p f g : ℝ[X]) (x y z : ℂ) :
    ∃ G : ℝ → ℂ, Continuous G ∧ ∀ ε : ℝ,
      aeval (x + (ε * y + ε ^ 2 * z)) (p + C ε * f + C (ε ^ 2) * g)
        = aeval x p + ε * (aeval x p.derivative * y + aeval x f)
          + ε ^ 2 * (aeval x p.derivative * z + aeval x p.derivative.derivative / 2 * y ^ 2
            + aeval x f.derivative * y + aeval x g) + ε ^ 3 * G ε := by
  obtain ⟨G, hG⟩ := exists_expansion (p.map (algebraMap ℝ ℂ)) (f.map (algebraMap ℝ ℂ))
    (g.map (algebraMap ℝ ℂ)) x y z
  refine ⟨fun ε => G.eval (ε : ℂ), G.continuous.comp Complex.continuous_ofReal, fun ε => ?_⟩
  have h := hG ε
  simp only [derivative_map, eval_map_algebraMap] at h
  rw [← h]
  simp

/-- A complex number off the real axis is different from all real numbers. -/
theorem sub_ofReal_ne_zero (h : μ.im ≠ 0) (x : ℝ) : μ - x ≠ 0 := fun h0 => h (by
  simpa using congrArg Complex.im h0)

namespace IsSlowestZero

/-- There is no path `p + ε f + ε² g` on which `Re (u μ)` decreases, neither to the first order
(`k = 1`) nor to the second (`k = 2`). The zero moves by `ε y + ε² z`. -/
theorem not_path (h : IsSlowestZero n c b u p μ) (him : 0 < μ.im) {f g : ℝ[X]}
    (hP : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBandPolynomial n c b (p + C ε * f + C (ε ^ 2) * g))
    (hp : aeval μ p.derivative ≠ 0) {y z e : ℂ} {k : ℕ} {ρ : ℝ}
    (hy : aeval μ p.derivative * y + aeval μ f = 0)
    (hz : ∀ ε : ℝ, (ε : ℂ) ^ 2 * (aeval μ p.derivative * z + aeval μ p.derivative.derivative / 2
      * y ^ 2 + aeval μ f.derivative * y + aeval μ g) = (ε : ℂ) ^ (k + 1) * e) (hk : k ≤ 2)
    (hu : ∀ ε : ℝ, ε * (u * y).re + ε ^ 2 * (u * z).re = ε ^ k * ρ) (hρ : ρ < 0) : False := by
  obtain ⟨G, cG, hG⟩ := exists_aeval_expansion p f g μ y z
  obtain ⟨G', cG', hG'⟩ := exists_aeval_expansion p.derivative f.derivative g.derivative μ y z
  have hk2 : ∀ ε : ℝ, (ε : ℂ) ^ 3 = (ε : ℂ) ^ (k + 1) * (ε : ℂ) ^ (2 - k) := fun ε => by
    rw [← pow_add]
    congr 1
    omega
  refine h.not_descent (j := k) (l := 0) (Z := fun ε => μ + (ε * y + ε ^ 2 * z))
    (E := fun ε => e + ε ^ (2 - k) * G ε)
    (D := fun ε => aeval μ p.derivative + ε * (aeval μ p.derivative.derivative * y
      + aeval μ f.derivative) + ε ^ 2 * (aeval μ p.derivative.derivative * z
        + aeval μ p.derivative.derivative.derivative / 2 * y ^ 2
        + aeval μ f.derivative.derivative * y + aeval μ g.derivative) + ε ^ 3 * G' ε)
    (ρ := fun _ => ρ) (ι := fun ε => (μ + (ε * y + ε ^ 2 * z)).im) (Nat.zero_le _) hP
    (fun ε => ?_) (fun ε => ?_) (fun ε => ?_) (fun ε => ?_) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by simpa using hp) hρ (by simpa using him)
  · rw [hG, h.aeval_eq, hy, hz, hk2, zero_add]
    ring
  · have e : (p + C ε * f + C (ε ^ 2) * g).derivative
        = p.derivative + C ε * f.derivative + C (ε ^ 2) * g.derivative := by simp
    rw [e, hG', pow_zero, one_mul]
  · have e : u * (μ + (ε * y + ε ^ 2 * z))
        = u * μ + (ε : ℂ) * (u * y) + ((ε ^ 2 : ℝ) : ℂ) * (u * z) := by
      push_cast
      ring
    rw [e, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← hu,
      add_assoc]
  · rw [pow_zero, one_mul]

/-- **The slowest zero is not real**: a double zero on the axis can be split into two complex ones
by closing its gap. -/
theorem im_pos (h : IsSlowestZero n c b u p μ) (hc : 2 < c) (hb : 0 < b) (hu : 0 < u.im) :
    0 < μ.im := by
  refine h.im_nonneg.lt_of_ne' fun him => ?_
  have hp := h.isBandPolynomial
  obtain ⟨m, ξ, a, t, hξ⟩ := hp.exists_critical hb
  have hcast : ∀ q : ℝ[X], aeval μ q = ((q.eval μ.re : ℝ) : ℂ) := fun q => by
    have e : μ = (algebraMap ℝ ℂ) μ.re := Complex.ext rfl him
    conv_lhs => rw [e, aeval_algebraMap_apply, coe_aeval_eq_eval]
    rfl
  have h1 : p.derivative.eval μ.re = 0 := by
    have := h.aeval_derivative him
    rw [hcast] at this
    exact_mod_cast this
  have h2 : p.eval μ.re = c := by
    have := h.aeval_eq
    rw [hcast] at this
    exact_mod_cast this
  obtain ⟨j, hj⟩ : ∃ j, μ.re = ξ j := by
    rw [hξ.derivative_eq, eval_mul, eval_C, eval_prod] at h1
    obtain ⟨j, -, hj⟩ := prod_eq_zero_iff.1 ((mul_eq_zero.1 h1).resolve_left hξ.ne_zero)
    exact ⟨j, by simpa [sub_eq_zero] using hj⟩
  have hopen : 2 < (-1) ^ ((j : ℕ) + 1) * p.eval (ξ j) := by
    have h3 := hξ.two_le j
    rw [← hj, h2] at h3 ⊢
    rcases neg_one_pow_eq_or ℝ ((j : ℕ) + 1) with h4 | h4 <;> rw [h4] at h3 ⊢ <;> linarith
  set Q := a * ∏ l ∈ univ.erase j, (ξ j - ξ l) with hQ
  have hQ0 : Q ≠ 0 := fun h0 => (hξ.sign_neg hp hb j).ne (by rw [← hQ, h0, mul_zero])
  have e2 : p.derivative.derivative.eval μ.re = Q := by
    rw [hj, eval_derivative_derivative hξ.derivative_eq]
  have e3 : (gapDirection ξ a j).eval μ.re = ξ j ^ 2 * Q := by rw [hj, eval_gapDirection]
  set y : ℂ := (√2 * ξ j : ℝ) * Complex.I with hy
  have hy2 : y ^ 2 = -2 * (ξ j : ℂ) ^ 2 := by
    have : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
    rw [hy, mul_pow, Complex.I_sq, Complex.ofReal_mul, mul_pow, this]
    ring
  have hpos : 0 < √2 * ξ j := mul_pos (Real.sqrt_pos.2 two_pos) (hξ.pos j)
  obtain ⟨G, cG, hG⟩ := exists_aeval_expansion p 0 (gapDirection ξ a j) μ y 0
  obtain ⟨G', cG', hG'⟩ := exists_aeval_expansion p.derivative 0
    (gapDirection ξ a j).derivative μ y 0
  refine h.not_descent (j := 1) (l := 1) (Z := fun ε => μ + (ε * y + ε ^ 2 * 0))
    (E := G) (D := fun ε => Q * y + ε * (aeval μ p.derivative.derivative.derivative / 2 * y ^ 2
      + aeval μ (gapDirection ξ a j).derivative) + ε ^ 2 * G' ε)
    (ρ := fun _ => -(u.im * (√2 * ξ j))) (ι := fun _ => √2 * ξ j) le_rfl
    (eventually_close_gap hp hc hξ hopen).2
    (fun ε => ?_) (fun ε => ?_) (fun ε => ?_) (fun ε => ?_) cG (by fun_prop)
    (by fun_prop) (by fun_prop) ?_ (neg_neg_of_pos (mul_pos hu hpos)) hpos
  · rw [hG, h.aeval_eq, h.aeval_derivative him, hcast p.derivative.derivative, e2,
      hcast (gapDirection ξ a j), e3, hy2]
    simp only [map_zero]
    push_cast
    ring
  · have e : (p + C ε * 0 + C (ε ^ 2) * gapDirection ξ a j).derivative
        = p.derivative + C ε * 0 + C (ε ^ 2) * (gapDirection ξ a j).derivative := by simp
    rw [e, hG', h.aeval_derivative him, hcast p.derivative.derivative, e2]
    simp only [map_zero]
    ring
  · have e : u * (μ + (ε * y + ε ^ 2 * 0))
        = u * μ + ((ε * (√2 * ξ j) : ℝ) : ℂ) * (u * Complex.I) := by
      rw [hy]
      push_cast
      ring
    rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.mul_I_re]
    ring
  · rw [hy]
    simp [him, ← Complex.ofReal_pow]
  · simpa [hy, hQ0, Complex.I_ne_zero] using (hξ.pos j).ne'

/-- The values of `p'`, `p''` and of the change of the gap at `ξ j` at a complex point, in terms of
`q = p'/(z - ξ j)` and `q'/q`. -/
theorem _root_.PhysicsMath.Mathematics.HasCriticalPoints.aeval_eq {ξ : Fin m → ℝ} {a t : ℝ}
    (hξ : HasCriticalPoints p ξ a t) (him : μ.im ≠ 0) (j : Fin m) :
    ∃ Q : ℂ, Q ≠ 0 ∧ aeval μ p.derivative = (μ - ξ j) * Q
      ∧ aeval μ p.derivative.derivative
        = Q + (μ - ξ j) * (Q * ∑ i ∈ univ.erase j, 1 / (μ - ξ i))
      ∧ aeval μ (gapDirection ξ a j) = μ ^ 2 * Q
      ∧ aeval μ (gapDirection ξ a j).derivative
        = 2 * μ * Q + μ ^ 2 * (Q * ∑ i ∈ univ.erase j, 1 / (μ - ξ i))
      ∧ ∀ ρ : Fin m → ℝ, aeval μ (X ^ 2 * gapCorrection (univ.erase j) ξ a ρ)
        = μ ^ 2 * (Q * ∑ i ∈ univ.erase j, (ρ i : ℂ) / (μ - ξ i)) := by
  have hne := sub_ofReal_ne_zero him
  have e1 : aeval μ (X - C (ξ j)) = μ - ξ j := by simp
  refine ⟨aeval μ (C a * ∏ l ∈ univ.erase j, (X - C (ξ l))), ?_, ?_, ?_, ?_, ?_, fun ρ => ?_⟩
  · rw [map_mul, aeval_C, map_prod]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 hξ.ne_zero) (prod_ne_zero_iff.2 fun l _ => ?_)
    simpa using hne (ξ l)
  · rw [derivative_eq_sub_mul hξ.derivative_eq j, map_mul, e1]
  · rw [derivative_eq_sub_mul hξ.derivative_eq j, derivative_mul, derivative_X_sub_C, one_mul,
      map_add, map_mul _ (X - C (ξ j)), e1, aeval_derivative_prod _ _ _ fun i _ => hne (ξ i)]
  · rw [gapDirection, map_mul, map_pow, aeval_X]
  · rw [gapDirection, derivative_mul, derivative_X_pow, map_add, map_mul, map_mul _ (X ^ 2),
      aeval_derivative_prod _ _ _ fun i _ => hne (ξ i)]
    simp
  · rw [map_mul, aeval_gapCorrection _ _ _ _ fun i _ => hne (ξ i), map_pow, aeval_X]

/-- **Opening a gap does not decrease `Re (u μ)`**, which changes by `ε Re (u μ²/(μ - ξ))`. -/
theorem re_mul_nonneg (h : IsSlowestZero n c b u p μ) (hc : 2 < c) (hb : 0 < b) (him : 0 < μ.im)
    {ξ : Fin m → ℝ} {a t : ℝ} (hξ : HasCriticalPoints p ξ a t) (j : Fin m) :
    0 ≤ (u * (μ ^ 2 / (μ - ξ j))).re := by
  by_contra! h0
  obtain ⟨Q, hQ, e1, -, e3, -⟩ := hξ.aeval_eq him.ne' j
  have hne := sub_ofReal_ne_zero him.ne' (ξ j)
  refine h.not_path him (eventually_open_gap h.isBandPolynomial hc hb hξ j)
    (by rw [e1]; exact mul_ne_zero hne hQ) (y := μ ^ 2 / (μ - ξ j)) (z := 0) (k := 1)
    (e := aeval μ p.derivative.derivative / 2 * (μ ^ 2 / (μ - ξ j)) ^ 2
      + aeval μ (-gapDirection ξ a j).derivative * (μ ^ 2 / (μ - ξ j))) ?_
    (fun ε => ?_) one_le_two (fun ε => ?_) h0
  · rw [e1, map_neg, e3]
    field_simp
    ring
  · rw [mul_zero, zero_add, map_zero, add_zero]
  · simp

/-- **All gaps are closed at the slowest zero**: if `Re (u μ) > 0`, then `p = 2` or `p = -2` at every
critical point of `p`. -/
theorem abs_eval_eq_two (h : IsSlowestZero n c b u p μ) (hc : 2 < c) (hb : 0 < b) (hu : 0 < u.re)
    (hu' : 0 < u.im) (hG : 0 < (u * μ).re) {x : ℝ} (hx : p.derivative.eval x = 0) :
    |p.eval x| = 2 := by
  have him := h.im_pos hc hb hu'
  have hp := h.isBandPolynomial
  obtain ⟨m, ξ, a, t, hξ⟩ := hp.exists_critical hb
  obtain ⟨j, rfl⟩ : ∃ j, x = ξ j := by
    rw [hξ.derivative_eq, eval_mul, eval_C, eval_prod] at hx
    obtain ⟨j, -, hj⟩ := prod_eq_zero_iff.1 ((mul_eq_zero.1 hx).resolve_left hξ.ne_zero)
    exact ⟨j, by simpa [sub_eq_zero] using hj⟩
  by_contra hopen
  replace hopen : 2 < (-1) ^ ((j : ℕ) + 1) * p.eval (ξ j) := by
    refine (hξ.two_le j).lt_of_ne fun h1 => hopen ?_
    have h2 := congrArg abs h1
    rwa [abs_two, abs_mul, abs_neg_one_pow, one_mul, eq_comm] at h2
  have hnn := h.re_mul_nonneg hc hb him hξ
  obtain ⟨Q, hQ, e1, e2, e3, e4, e5⟩ := hξ.aeval_eq him.ne' j
  have hne := sub_ofReal_ne_zero him.ne' (ξ j)
  have hp' : aeval μ p.derivative ≠ 0 := by rw [e1]; exact mul_ne_zero hne hQ
  rcases (hnn j).eq_or_lt with h0 | h0
  · -- the first-order change vanishes, and `ξ j` is the last critical point
    have hlast : ∀ i, i ≠ j → ξ i < ξ j := fun i hij => by
      refine lt_of_le_of_ne (le_of_re_nonneg him.ne' hG (hξ.pos j) h0.symm (hnn i)) fun h1 => ?_
      exact hij (hξ.strictMono.injective h1)
    have hD : 0 < Complex.normSq (μ - ξ j) := Complex.normSq_pos.2 hne
    obtain ⟨δ, hδ0, hδ⟩ : ∃ δ, 0 < δ ∧ δ * (2 * Complex.normSq (μ - ξ j)) = ξ j * μ.im ^ 2 := by
      have := hξ.pos j
      exact ⟨_, by positivity, div_mul_cancel₀ _ (by positivity)⟩
    have hμ : μ ≠ 0 := fun h1 => him.ne' (by rw [h1, Complex.zero_im])
    obtain ⟨w, hw⟩ : ∃ w, w = _ := ⟨_, rfl⟩
    refine h.not_path him (eventually_open_last_gap hp hc hb hξ hopen hlast hδ0) hp'
      (y := μ ^ 2 / (μ - ξ j)) (z := w) (e := 0) (k := 2) ?_ (fun ε => ?_) le_rfl (fun ε => ?_)
      (re_second_order_neg (univ.erase j) ξ him hu hu'.le hG (hξ.pos j) h0.symm
        (fun i hi => ⟨hξ.pos i, hlast i (ne_of_mem_erase hi)⟩) hδ rfl hw)
    · rw [e1, map_neg, e3]
      field_simp
      ring
    · rw [e1, e2, derivative_neg, map_neg, e4, e5, hw]
      field_simp
      ring
    · rw [← h0, mul_zero, zero_add]
  · refine h.not_path him (eventually_close_gap hp hc hξ hopen).1 hp'
      (y := -(μ ^ 2 / (μ - ξ j))) (z := 0) (k := 1)
      (e := aeval μ p.derivative.derivative / 2 * (-(μ ^ 2 / (μ - ξ j))) ^ 2
        + aeval μ (gapDirection ξ a j).derivative * -(μ ^ 2 / (μ - ξ j)))
      ?_ (fun ε => ?_) one_le_two (fun ε => ?_) (ρ := (u * -(μ ^ 2 / (μ - ξ j))).re) (by rw [mul_neg, Complex.neg_re]; linarith)
    · rw [e1, e3]
      field_simp
      ring
    · rw [mul_zero, zero_add, map_zero, add_zero]
    · simp

end IsSlowestZero

end PhysicsMath.Mathematics

module

public import PhysicsMath.Mathematics.LimitZonalConvolution

/-!
# Convolutions of derivatives on spheres of any dimension

The derivative of a convolution on the sphere of `ℝᴺ` is, up to a factor, the convolution of the
derivatives on the sphere of `ℝᴺ⁺²`. So the theorem on zeros for the circle and for the sphere of
`ℝ³` gives a theorem for every `N ≥ 2`, for those functions that are derivatives of sufficiently
high order of functions of the class of `LimitZerosLeNegOne.lean`. The exponentials `e^{Jt}` are
such functions, and the convolution does not leave this smaller class. Pure mathematics; no
physical assumption is used.

## Main definitions
- `LimitZerosDerivative m W`: `W` is an `m`-th derivative of a function of the class, and does not
  vanish at `1`

## Main results
- `LimitZerosLeNegOne.iterate_deriv`: derivatives of functions of the class belong to the class
- `LimitZerosDerivative.exp`: **exponentials are derivatives of any order**
- `LimitZerosDerivative.exists_average_eq`: **the convolution on the sphere of `ℝ^(N₀ + 2m)`**,
  `N₀ = 2` or `N₀ = 3`, of two `m`-th derivatives is an `m`-th derivative

## References
- T. S. Tomar, *Positive correlation of bond energies in the O(3) and O(4) models*, preprint
  (November 2026, version 5), Lemma 4.7 and Section 4.4 (chains for even `N`),
  https://www.alphaxiv.org/abs/2612.bond-energy-correlation-o3-o4
-/

@[expose] public section

open MeasureTheory Polynomial Filter Metric Set
open scoped Topology InnerProductSpace

namespace PhysicsMath.Mathematics

private theorem iterate_deriv_const_mul (c : ℂ) (V : ℂ → ℂ) (m : ℕ) :
    deriv^[m] (fun z => c * V z) = fun z => c * deriv^[m] V z := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, deriv_const_mul_field',
      Function.iterate_succ_apply']

/-- Locally uniform limits of polynomials can be differentiated. -/
theorem tendstoLocallyUniformly_iterate_derivative {p : ℕ → ℝ[X]} {W : ℂ → ℂ}
    (h : TendstoLocallyUniformly (fun j z => aeval z (p j)) W atTop) (m : ℕ) :
    TendstoLocallyUniformly (fun j z => aeval z (derivative^[m] (p j))) (deriv^[m] W) atTop := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [← tendstoLocallyUniformlyOn_univ] at ih ⊢
    have h1 := ih.deriv (.of_forall fun j =>
      (Polynomial.differentiable_aeval (derivative^[m] (p j))).differentiableOn) isOpen_univ
    simp only [Function.iterate_succ_apply']
    refine h1.congr fun j z _ => ?_
    exact Polynomial.deriv_aeval _

namespace LimitZerosLeNegOne

variable {W : ℂ → ℂ}

/-- Positive multiples of functions of the class belong to the class. -/
theorem const_mul (hW : LimitZerosLeNegOne W) {c : ℝ} (hc : 0 < c) :
    LimitZerosLeNegOne fun t => c * W t := by
  have h := (of_polynomial (ZerosLeNegOne.const hc)).mul hW
  simpa using h

/-- **The derivatives** of a function of the class belong to the class, if they do not vanish
at `1`. -/
theorem iterate_deriv (hW : LimitZerosLeNegOne W) {m : ℕ} (h1 : deriv^[m] W 1 ≠ 0) :
    LimitZerosLeNegOne (deriv^[m] W) := by
  obtain ⟨p, hp, hlim⟩ := hW.exists_tendsto
  have h := tendstoLocallyUniformly_iterate_derivative hlim m
  have hne : ∀ᶠ j in atTop, derivative^[m] (p j) ≠ 0 := by
    have h2 := ((tendstoLocallyUniformlyOn_univ.2 h).tendsto_at (mem_univ 1)).eventually_ne h1
    exact h2.mono fun j hj h0 => hj (by rw [h0, map_zero])
  obtain ⟨M, hM⟩ := eventually_atTop.1 hne
  have hmem : ∀ {f : ℝ[X]}, ZerosLeNegOne f → ∀ k, derivative^[k] f ≠ 0 →
      ZerosLeNegOne (derivative^[k] f) := by
    intro f hf k
    induction k with
    | zero => exact fun _ => hf
    | succ k ih =>
      intro h0
      rw [Function.iterate_succ_apply'] at h0 ⊢
      have h3 : derivative^[k] f ≠ 0 := fun h => h0 (by rw [h, derivative_zero])
      refine (ih h3).derivative fun hd => h0 ?_
      rw [eq_C_of_natDegree_eq_zero hd, derivative_C]
  refine ⟨⟨fun j => derivative^[m] (p (j + M)), fun j => hmem (hp _) m (hM _ (by omega)), ?_⟩, h1⟩
  rw [tendstoLocallyUniformly_iff_closedBall] at h ⊢
  exact fun R => fun u hu => (tendsto_add_atTop_nat M).eventually (h R u hu)

end LimitZerosLeNegOne

/-- `W` is an `m`-th derivative of an entire function that is a limit of polynomials with real zeros
at most `-1`, and `W` does not vanish at `1`. -/
structure LimitZerosDerivative (m : ℕ) (W : ℂ → ℂ) : Prop where
  /-- The function whose derivative is taken. -/
  exists_eq : ∃ V : ℂ → ℂ, LimitZerosLeNegOne V ∧ W = deriv^[m] V
  /-- The derivative is not the zero function. -/
  apply_one_ne_zero : W 1 ≠ 0

namespace LimitZerosDerivative

variable {m : ℕ} {W : ℂ → ℂ}

/-- An `m`-th derivative of a function of the class belongs to the class. -/
theorem limitZerosLeNegOne (hW : LimitZerosDerivative m W) : LimitZerosLeNegOne W := by
  obtain ⟨⟨V, hV, rfl⟩, h1⟩ := hW
  exact hV.iterate_deriv h1

/-- **The exponentials** `e^{Jt}`, `J ≥ 0`, are derivatives of any order. -/
theorem exp (m : ℕ) {J : ℝ} (hJ : 0 ≤ J) :
    LimitZerosDerivative m fun t => Complex.exp (J * t) := by
  refine ⟨?_, Complex.exp_ne_zero _⟩
  rcases hJ.eq_or_lt with rfl | hJ
  · have h1 : ZerosLeNegOne ((m.factorial : ℝ)⁻¹ • (X + C 1) ^ m : ℝ[X]) :=
      ((ZerosLeNegOne.X_add_C le_rfl).pow m).smul (by positivity)
    refine ⟨_, .of_polynomial h1, ?_⟩
    have h2 : ∀ k (f : ℝ[X]), deriv^[k] (fun z : ℂ => aeval z f)
        = fun z => aeval z (derivative^[k] f) := by
      intro k f
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        funext z
        exact Polynomial.deriv_aeval _
    rw [h2, iterate_derivative_smul, iterate_derivative_X_add_pow]
    funext z
    have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
    simp [Nat.descFactorial_self, hm]
  · refine ⟨fun t => ((J⁻¹ ^ m : ℝ) : ℂ) * Complex.exp (J * t),
      (LimitZerosLeNegOne.exp hJ.le).const_mul (by positivity), ?_⟩
    have h : ∀ k : ℕ, deriv^[k] (fun t : ℂ => Complex.exp (J * t))
        = fun t => (J : ℂ) ^ k * Complex.exp (J * t) := by
      intro k
      induction k with
      | zero => funext t; simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        funext t
        have h1 := ((hasDerivAt_id t).const_mul (J : ℂ)).cexp.const_mul ((J : ℂ) ^ k)
        refine h1.deriv.trans ?_
        simp only [id, mul_one, pow_succ]
        ring
    rw [iterate_deriv_const_mul, h]
    funext t
    have hJ' : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hJ.ne'
    push_cast
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hJ', one_pow, one_mul]

end LimitZerosDerivative

/-- The derivatives of a convolution are, up to a positive factor, the convolutions of the
derivatives in a higher dimension. -/
theorem exists_iterate_derivative_zonalConv {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ f g : ℝ[X], derivative^[m] (zonalConv δ f g)
      = c • zonalConv (δ + m) (derivative^[m] f) (derivative^[m] g) := by
  induction m with
  | zero => exact ⟨1, one_pos, fun f g => by simp⟩
  | succ m ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c * (2 * (δ + m) + 1)⁻¹, by positivity, fun f g => ?_⟩
    rw [Function.iterate_succ_apply', h, derivative_smul,
      derivative_zonalConv (by positivity), smul_smul, Nat.cast_succ, add_assoc]
    simp only [Function.iterate_succ_apply']

/-- **The convolution on a sphere of higher dimension**: on the sphere of `ℝ^(N₀ + 2m)` with
`N₀ = 2` or `N₀ = 3` the average of `W₁(a·n) W₂(b·n)`, for two `m`-th derivatives of functions of
the class, is `W(a·b)` with an `m`-th derivative `W` of a function of the class. -/
theorem LimitZerosDerivative.exists_average_eq {N₀ m N : ℕ} (hN₀ : N₀ = 2 ∨ N₀ = 3)
    (hN : N = N₀ + 2 * m) {W₁ W₂ : ℂ → ℂ} (h₁ : LimitZerosDerivative m W₁)
    (h₂ : LimitZerosDerivative m W₂) :
    ∃ W : ℂ → ℂ, LimitZerosDerivative m W ∧ ∀ a b : EuclideanSpace ℝ (Fin N), ‖a‖ = 1 → ‖b‖ = 1 →
      W ⟪a, b⟫_ℝ = ⨍ n, W₁ ⟪a, n⟫_ℝ * W₂ ⟪b, n⟫_ℝ ∂unitSphereMeasure N := by
  have : NeZero N := ⟨by omega⟩
  have hδ : (0 : ℝ) < (N₀ - 1) / 2 := by rcases hN₀ with rfl | rfl <;> norm_num
  have hδN : ((N₀ : ℝ) - 1) / 2 + m = (N - 1) / 2 := by rw [hN]; push_cast; ring
  obtain ⟨⟨V₁, hV₁, e₁⟩, h11⟩ := id h₁
  obtain ⟨⟨V₂, hV₂, e₂⟩, h21⟩ := id h₂
  obtain ⟨p, hp, hplim⟩ := hV₁.exists_tendsto
  obtain ⟨q, hq, hqlim⟩ := hV₂.exists_tendsto
  obtain ⟨V, hV, hVval⟩ := exists_tendsto_zonalConv (by omega : 2 ≤ N₀) hplim hqlim
  obtain ⟨W, hW, hWval⟩ := exists_tendsto_zonalConv (by omega : 2 ≤ N)
    (tendstoLocallyUniformly_iterate_derivative hplim m)
    (tendstoLocallyUniformly_iterate_derivative hqlim m)
  obtain ⟨c, hc, hconv⟩ := exists_iterate_derivative_zonalConv hδ m
  rw [hδN] at hconv
  -- the two limits are proportional
  have hVW : deriv^[m] V = fun z => (c : ℂ) * W z := by
    have h := tendstoLocallyUniformly_iterate_derivative hV m
    simp only [hconv, map_smul, Complex.real_smul] at h
    funext z
    exact tendsto_nhds_unique ((tendstoLocallyUniformlyOn_univ.2 h).tendsto_at (mem_univ z))
      (((tendstoLocallyUniformlyOn_univ.2 hW).tendsto_at (mem_univ z)).const_mul _)
  have hVmem : LimitZerosLeNegOne V := by
    have : NeZero N₀ := ⟨by omega⟩
    refine ⟨⟨_, fun j => (hp j).zonalConv_of_dimension hN₀ (hq j), hV⟩, ?_⟩
    have ha1 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin N₀))‖ = 1 := by simp
    have h := hVval _ _ ha1 ha1
    rw [real_inner_self_eq_norm_sq, ha1, one_pow, Complex.ofReal_one] at h
    rw [h]
    exact hV₁.average_mul_ne_zero hV₂ ha1
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  rw [← e₁, ← e₂] at hWval
  refine ⟨W, ⟨⟨fun z => ((c⁻¹ : ℝ) : ℂ) * V z, hVmem.const_mul (inv_pos.2 hc), ?_⟩, ?_⟩, hWval⟩
  · rw [iterate_deriv_const_mul, hVW]
    funext z
    rw [← mul_assoc, Complex.ofReal_inv, inv_mul_cancel₀ hc', one_mul]
  · have ha1 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin N))‖ = 1 := by simp
    have h := hWval _ _ ha1 ha1
    rw [real_inner_self_eq_norm_sq, ha1, one_pow, Complex.ofReal_one] at h
    rw [h]
    exact h₁.limitZerosLeNegOne.average_mul_ne_zero h₂.limitZerosLeNegOne ha1

end PhysicsMath.Mathematics

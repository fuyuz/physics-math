module

public import PhysicsMath.Mathematics.LimitZerosLeNegOne
public import PhysicsMath.Mathematics.SphereZonalConvolution
public import PhysicsMath.Mathematics.ZonalConvolutionTwo

/-!
# The zeros of the convolution of two entire functions on a sphere

For entire functions `W₁`, `W₂` in the class of `LimitZerosLeNegOne.lean`, for instance
exponentials `e^{Jt}`, the average of `W₁(a·n) W₂(b·n)` over the unit vectors `n` of `ℝ²` or `ℝ³`
is `W(a·b)` with a function `W` of the same class. So `W` has no complex zero outside
`(-∞, -1]`. Pure mathematics; no physical assumption is used.

## Main results
- `ZerosLeNegOne.zonalConv_of_dimension`: polynomials, for `N = 2` and `N = 3`
- `exists_tendsto_zonalConv`: convolutions of convergent polynomials converge locally uniformly
- `LimitZerosLeNegOne.exists_average_eq`: **the class is closed under the convolution** for
  `N = 2` and `N = 3`

## Not covered
- That the class is closed under the convolution for `N ≥ 4`. This is claimed for entire functions
  and every `N ≥ 2` by Damböck, as a consequence of a theorem of D'Ambrosio.

## References
- T. S. Tomar, *Positive correlation of bond energies in the O(3) and O(4) models*, preprint
  (November 2026, version 5), Lemma 4.6 (`N = 2`) and Conjecture 4.11
  (`N = 4`), https://www.alphaxiv.org/abs/2612.bond-energy-correlation-o3-o4
- I. D'Ambrosio, *Partition function zeros of ferromagnetic classical rotors with any number of
  components are purely imaginary*, preprint (December 2026, version 2), Theorem 4.1,
  https://hexagonmath.org/abs/2612.05780v2
- J. Damböck, *Series closure for all entire inputs via the sphere contraction theorem, in every
  dimension at least two*, public note (December 2026),
  https://github.com/OpenRSI-Foundation/physics-commons/issues/10434
-/

@[expose] public section

open MeasureTheory Polynomial Filter Metric Set
open scoped Topology InnerProductSpace

namespace PhysicsMath.Mathematics

variable {N : ℕ}

/-- **The convolution on the circle and on the sphere of `ℝ³`** preserves the polynomials with
real zeros at most `-1`. -/
theorem ZerosLeNegOne.zonalConv_of_dimension (hN : N = 2 ∨ N = 3) {f g : ℝ[X]}
    (hf : ZerosLeNegOne f) (hg : ZerosLeNegOne g) :
    ZerosLeNegOne (zonalConv ((N - 1) / 2) f g) := by
  rcases hN with rfl | rfl
  · rw [show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by norm_num]
    exact hf.zonalConv_half hg
  · rw [show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num]
    exact hf.zonalConv_one hg

/-- **Convolutions of convergent polynomials converge**: if `p j → W₁` and `q j → W₂` locally
uniformly on the complex plane, then `p j ⋆ q j` converges locally uniformly, and the limit at
`a·b` is the average of `W₁(a·n) W₂(b·n)` over the sphere. -/
theorem exists_tendsto_zonalConv (hN : 2 ≤ N) {p q : ℕ → ℝ[X]} {W₁ W₂ : ℂ → ℂ}
    (h₁ : TendstoLocallyUniformly (fun j z => aeval z (p j)) W₁ atTop)
    (h₂ : TendstoLocallyUniformly (fun j z => aeval z (q j)) W₂ atTop) :
    ∃ W : ℂ → ℂ, TendstoLocallyUniformly
        (fun j z => aeval z (zonalConv ((N - 1) / 2) (p j) (q j))) W atTop ∧
      ∀ a b : EuclideanSpace ℝ (Fin N), ‖a‖ = 1 → ‖b‖ = 1 →
        W ⟪a, b⟫_ℝ = ⨍ n, W₁ ⟪a, n⟫_ℝ * W₂ ⟪b, n⟫_ℝ ∂unitSphereMeasure N := by
  have : NeZero N := ⟨by omega⟩
  -- a bound on a disc for almost all polynomials
  have hbound : ∀ {p : ℕ → ℝ[X]} {W : ℂ → ℂ}, TendstoLocallyUniformly (fun j z => aeval z (p j)) W
      atTop → ∀ R : ℝ, ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, ∀ z : ℂ, ‖z‖ ≤ R → ‖aeval z (p j)‖ ≤ A := by
    intro p W h R
    have hc : Continuous W := h.continuous
      (.of_forall fun j => Polynomial.continuous_aeval (p j))
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨|C| + 1, by positivity, ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.1
      (tendstoLocallyUniformly_iff_closedBall.1 h R) 1 one_pos] with j hj z hz
    have hz' : z ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.2 hz
    have h1 := hj z hz'
    rw [dist_comm, dist_eq_norm] at h1
    have h2 := norm_le_norm_add_norm_sub' (aeval z (p j)) (W z)
    linarith [hC z hz', le_abs_self C]
  -- differences of the polynomials
  have hdiff : ∀ {p : ℕ → ℝ[X]} {W : ℂ → ℂ}, TendstoLocallyUniformly (fun j z => aeval z (p j)) W
      atTop → ∀ R ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ j ≥ M, ∀ k ≥ M, ∀ z : ℂ, ‖z‖ ≤ R →
        ‖aeval z (p j - p k)‖ ≤ ε := by
    intro p W h R ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1
      (tendstoLocallyUniformly_iff_closedBall.1 h R) (ε / 2) (half_pos hε))
    refine ⟨M, fun j hj k hk z hz => ?_⟩
    have hz' : z ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.2 hz
    have h1 := hM j hj z hz'
    have h2 := hM k hk z hz'
    rw [map_sub, ← dist_eq_norm]
    linarith [dist_triangle_left (aeval z (p j)) (aeval z (p k)) (W z)]
  have hcauchy : ∀ R : ℝ, UniformCauchySeqOn
      (fun j z => aeval z (zonalConv ((N - 1) / 2) (p j) (q j))) atTop (closedBall (0 : ℂ) R) := by
    intro R
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨A, hA0, hA⟩ := hbound h₁ (1 + 2 * R)
    obtain ⟨B, hB0, hB⟩ := hbound h₂ (1 + 2 * R)
    obtain ⟨M₁, hM₁⟩ := hdiff h₁ (1 + 2 * R) (ε / (4 * B)) (by positivity)
    obtain ⟨M₂, hM₂⟩ := hdiff h₂ (1 + 2 * R) (ε / (4 * A)) (by positivity)
    obtain ⟨M₃, hM₃⟩ := eventually_atTop.1 (hA.and hB)
    refine ⟨max M₁ (max M₂ M₃), fun j hj k hk z hz => ?_⟩
    simp only [ge_iff_le, max_le_iff] at hj hk
    have hz' : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 hz
    have h1 := norm_aeval_zonalConv_le hN (hM₁ j hj.1 k hk.1) (hM₃ j hj.2.2).2 hz'
    have h2 := norm_aeval_zonalConv_le hN (hM₃ k hk.2.2).1 (hM₂ j hj.2.1 k hk.2.1) hz'
    have e : aeval z (zonalConv ((N - 1) / 2) (p j) (q j))
        - aeval z (zonalConv ((N - 1) / 2) (p k) (q k))
        = aeval z (zonalConv ((N - 1) / 2) (p j - p k) (q j))
          + aeval z (zonalConv ((N - 1) / 2) (p k) (q j - q k)) := by
      rw [map_sub, map_sub, LinearMap.sub_apply, map_sub, map_sub]
      ring
    rw [dist_eq_norm, e]
    refine (norm_add_le _ _).trans_lt ?_
    have h3 : ε / (4 * B) * B = ε / 4 := by field_simp
    have h4 : A * (ε / (4 * A)) = ε / 4 := by field_simp
    linarith
  have hpt : ∀ z : ℂ, ∃ w : ℂ, Tendsto
      (fun j => aeval z (zonalConv ((N - 1) / 2) (p j) (q j))) atTop (𝓝 w) := fun z =>
    cauchySeq_tendsto_of_complete
      ((hcauchy ‖z‖).cauchySeq (mem_closedBall_zero_iff.2 le_rfl))
  choose W hW using hpt
  refine ⟨W, tendstoLocallyUniformly_iff_closedBall.2 fun R =>
    (hcauchy R).tendstoUniformlyOn_of_tendsto fun z _ => hW z, fun a b ha hb => ?_⟩
  refine tendsto_nhds_unique (hW ⟪a, b⟫_ℝ) ?_
  simp only [← average_aeval_inner_eq_zonalConv hN ha hb]
  have hμ : IsProbabilityMeasure ((unitSphereMeasure N univ)⁻¹ • unitSphereMeasure N) := by
    have : NeZero (unitSphereMeasure N) := ⟨unitSphereMeasure_ne_zero N⟩
    infer_instance
  obtain ⟨A, hA0, hA⟩ := hbound h₁ 1
  obtain ⟨B, hB0, hB⟩ := hbound h₂ 1
  have hlim : ∀ {p : ℕ → ℝ[X]} {W : ℂ → ℂ}, TendstoLocallyUniformly (fun j z => aeval z (p j)) W
      atTop → ∀ z : ℂ, Tendsto (fun j => aeval z (p j)) atTop (𝓝 (W z)) := fun h z =>
    (tendstoLocallyUniformlyOn_univ.2 h).tendsto_at (mem_univ z)
  have hinner : ∀ a : EuclideanSpace ℝ (Fin N), ‖a‖ = 1 → ∀ n : EuclideanSpace ℝ (Fin N),
      ‖n‖ = 1 → ‖(⟪a, n⟫_ℝ : ℂ)‖ ≤ 1 := fun a ha n hn => by
    rw [Complex.norm_real]
    simpa [ha, hn] using norm_inner_le_norm (𝕜 := ℝ) a n
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => A * B)
    (.of_forall fun j => ?_) ?_ (integrable_const _)
    (.of_forall fun n => (hlim h₁ _).mul (hlim h₂ _))
  · exact (((Polynomial.continuous_aeval (p j)).comp (by fun_prop)).mul
      ((Polynomial.continuous_aeval (q j)).comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards [hA, hB] with j hjA hjB
    refine Measure.ae_smul_measure ((ae_norm_unitSphereMeasure N).mono fun n hn => ?_) _
    rw [norm_mul]
    exact mul_le_mul (hjA _ (hinner a ha n hn)) (hjB _ (hinner b hb n hn)) (norm_nonneg _) hA0.le

/-- A continuous function that is non-negative on the unit sphere, and positive except at the point
`n` with `a·n = -1`, has a positive average. -/
theorem average_unitSphere_pos [NeZero N] {a : EuclideanSpace ℝ (Fin N)}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : Continuous F) (h0 : ∀ n, ‖n‖ = 1 → 0 ≤ F n)
    (hpos : ∀ n, ‖n‖ = 1 → ⟪a, n⟫_ℝ ≠ -1 → 0 < F n) :
    0 < ⨍ n, F n ∂unitSphereMeasure N := by
  have hne := unitSphereMeasure_ne_zero N
  have hnn : 0 ≤ᵐ[unitSphereMeasure N] F := (ae_norm_unitSphereMeasure N).mono h0
  have hi := integrable_unitSphereMeasure_of_continuous hF
  rw [average_eq, smul_eq_mul]
  refine mul_pos (inv_pos.2 (measureReal_nonneg.lt_of_ne'
    ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 (by simpa using hne))))
    ((integral_nonneg_of_ae hnn).lt_of_ne' fun h => hne ?_)
  have h1 := (integral_eq_zero_iff_of_nonneg_ae hnn hi).1 h
  have h2 : ∀ᵐ n ∂unitSphereMeasure N, ⟪a, n⟫_ℝ = -1 := by
    filter_upwards [h1, ae_norm_unitSphereMeasure N] with n hn hn1
    by_contra h3
    exact (hpos n hn1 h3).ne' hn
  have h3 := (measurePreserving_unitSphereMeasure N
    (LinearIsometryEquiv.neg ℝ)).quasiMeasurePreserving.ae h2
  have h4 : ∀ᵐ n ∂unitSphereMeasure N, False := by
    filter_upwards [h2, h3] with n hn hn'
    rw [LinearIsometryEquiv.coe_neg, inner_neg_right, hn] at hn'
    norm_num at hn'
  rwa [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h4

/-- The average of a product of two functions of the class does not vanish at `a = b`. -/
theorem LimitZerosLeNegOne.average_mul_ne_zero [NeZero N] {W₁ W₂ : ℂ → ℂ}
    (h₁ : LimitZerosLeNegOne W₁) (h₂ : LimitZerosLeNegOne W₂) {a : EuclideanSpace ℝ (Fin N)}
    (ha : ‖a‖ = 1) : ⨍ n, W₁ ⟪a, n⟫_ℝ * W₂ ⟪a, n⟫_ℝ ∂unitSphereMeasure N ≠ 0 := by
  have hinner : ∀ n : EuclideanSpace ℝ (Fin N), ‖n‖ = 1 → -1 ≤ ⟪a, n⟫_ℝ := fun n hn => by
    have h := abs_real_inner_le_norm a n
    rw [ha, hn, one_mul] at h
    exact (abs_le.1 h).1
  have hcont : ∀ {W : ℂ → ℂ}, LimitZerosLeNegOne W →
      Continuous fun n : EuclideanSpace ℝ (Fin N) => (W ⟪a, n⟫_ℝ).re := fun hW =>
    Complex.continuous_re.comp (hW.differentiable.continuous.comp
      (Complex.continuous_ofReal.comp (by fun_prop)))
  have h := average_unitSphere_pos (a := a) ((hcont h₁).mul (hcont h₂))
    (fun n hn => mul_nonneg (h₁.re_nonneg (hinner n hn)) (h₂.re_nonneg (hinner n hn)))
    fun n hn hne => mul_pos (h₁.re_pos ((hinner n hn).lt_of_ne' hne))
      (h₂.re_pos ((hinner n hn).lt_of_ne' hne))
  have e : ∀ n : EuclideanSpace ℝ (Fin N), W₁ ⟪a, n⟫_ℝ * W₂ ⟪a, n⟫_ℝ
      = (((W₁ ⟪a, n⟫_ℝ).re * (W₂ ⟪a, n⟫_ℝ).re : ℝ) : ℂ) := fun n => by
    rw [Complex.ofReal_mul, h₁.ofReal_re, h₂.ofReal_re]
  rw [average, integral_congr_ae (.of_forall e), integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.2 h.ne'

/-- **The class is closed under the convolution** on the circle and on the sphere of `ℝ³`: the
average of `W₁(a·n) W₂(b·n)` is `W(a·b)` with a function `W` of the class. -/
theorem LimitZerosLeNegOne.exists_average_eq (hN : N = 2 ∨ N = 3) {W₁ W₂ : ℂ → ℂ}
    (h₁ : LimitZerosLeNegOne W₁) (h₂ : LimitZerosLeNegOne W₂) :
    ∃ W : ℂ → ℂ, LimitZerosLeNegOne W ∧ ∀ a b : EuclideanSpace ℝ (Fin N), ‖a‖ = 1 → ‖b‖ = 1 →
      W ⟪a, b⟫_ℝ = ⨍ n, W₁ ⟪a, n⟫_ℝ * W₂ ⟪b, n⟫_ℝ ∂unitSphereMeasure N := by
  obtain ⟨p, hp, hplim⟩ := h₁.exists_tendsto
  obtain ⟨q, hq, hqlim⟩ := h₂.exists_tendsto
  obtain ⟨W, hW, hval⟩ := exists_tendsto_zonalConv (by omega : 2 ≤ N) hplim hqlim
  have : NeZero N := ⟨by omega⟩
  refine ⟨W, ⟨⟨_, fun j => (hp j).zonalConv_of_dimension hN (hq j), hW⟩, ?_⟩, hval⟩
  set a : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single 0 1 with ha
  have ha1 : ‖a‖ = 1 := by simp [ha]
  have h := hval a a ha1 ha1
  rw [real_inner_self_eq_norm_sq, ha1, one_pow, Complex.ofReal_one] at h
  rw [h]
  exact h₁.average_mul_ne_zero h₂ ha1

end PhysicsMath.Mathematics

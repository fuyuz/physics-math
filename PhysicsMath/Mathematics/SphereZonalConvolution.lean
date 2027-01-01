module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import PhysicsMath.Mathematics.SphereGaussianMoments
public import PhysicsMath.Mathematics.ZonalConvolution

/-!
# The convolution of zonal polynomials is an average over the sphere

For real polynomials `f`, `g` and unit vectors `a`, `b` of `ℝᴺ`, `N ≥ 2`, the average of
`f(a·n) g(b·n)` over the unit vectors `n` is `(f ⋆ g)(a·b)` with the convolution of
`ZonalConvolution.lean` for `δ = (N - 1)/2`. The same formula holds for complex vectors `a`, `b`
with `a·a = b·b = 1`, which gives the values of `f ⋆ g` at all complex numbers. Pure mathematics;
no physical assumption is used.

## Main results
- `average_complexForm_eq_zonalConv`: the formula for complex vectors
- `average_inner_eq_zonalConv`: **`⨍ f(a·n) g(b·n) dn = (f ⋆ g)(a·b)`** for unit vectors
- `norm_aeval_zonalConv_le`: a bound for `f ⋆ g` on a disc of the complex plane
-/

@[expose] public section

open MeasureTheory Polynomial Matrix
open scoped InnerProductSpace

namespace PhysicsMath.Mathematics

variable {N : ℕ}

/-- Every number of `[-1, 1]` is the scalar product of two unit vectors. -/
theorem exists_unit_inner_eq (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ a c : EuclideanSpace ℝ (Fin N), ‖a‖ = 1 ∧ ‖c‖ = 1 ∧ ⟪a, c⟫_ℝ = t := by
  have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hi : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 1 := by simp
  have hj : ⟪EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 1 := by simp
  have h0 : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0 :=
    EuclideanSpace.orthonormal_single.2 hij
  have h0' : ⟪EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 0 := by
    rw [real_inner_comm, h0]
  refine ⟨EuclideanSpace.single i 1,
    t • EuclideanSpace.single i 1 + √(1 - t ^ 2) • EuclideanSpace.single j 1, by simp, ?_, ?_⟩
  · rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← real_inner_self_eq_norm_sq,
      inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right, hi, hj, h0, h0']
    linear_combination Real.mul_self_sqrt h1
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hi, h0]
    ring

/-- A continuous function is integrable over the unit sphere. -/
theorem integrable_unitSphereMeasure_of_continuous {G : Type*} [NormedAddCommGroup G]
    {F : EuclideanSpace ℝ (Fin N) → G} (hF : Continuous F) :
    Integrable F (unitSphereMeasure N) := by
  unfold unitSphereMeasure
  exact (MeasurableEmbedding.subtypeVal Metric.isClosed_sphere.measurableSet).integrable_map_iff.2
    ((hF.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

/-- **The average over the sphere is the convolution**, for complex vectors `a`, `b` with
`a·a = b·b = 1`. -/
theorem average_complexForm_eq_zonalConv (hN : 2 ≤ N) {a b : Fin N → ℂ} (ha : a ⬝ᵥ a = 1)
    (hb : b ⬝ᵥ b = 1) (f g : ℝ[X]) :
    ⨍ n, aeval (complexForm a n) f * aeval (complexForm b n) g ∂unitSphereMeasure N
      = aeval (a ⬝ᵥ b) (zonalConv ((N - 1) / 2) f g) := by
  have : NeZero N := ⟨by omega⟩
  have hδ : (0 : ℝ) < (N - 1) / 2 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hcont : ∀ (a : Fin N → ℂ) (f : ℝ[X]), Continuous fun n => aeval (complexForm a n) f :=
    fun a f => (Polynomial.continuous_aeval f).comp (complexForm a).continuous
  have hint : ∀ f g : ℝ[X], Integrable (fun n => aeval (complexForm a n) f
      * aeval (complexForm b n) g) ((unitSphereMeasure N Set.univ)⁻¹ • unitSphereMeasure N) :=
    fun f g => (integrable_unitSphereMeasure_of_continuous
      ((hcont a f).mul (hcont b g))).smul_measure
      (ENNReal.inv_ne_top.2 (by simpa using unitSphereMeasure_ne_zero N))
  set E : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℂ := LinearMap.mk₂ ℝ (fun f g =>
    ⨍ n, aeval (complexForm a n) f * aeval (complexForm b n) g ∂unitSphereMeasure N)
    (fun f f' g => by
      simp only [map_add, add_mul]
      exact integral_add (hint f g) (hint f' g))
    (fun c f g => by
      simp only [map_smul, smul_mul_assoc]
      exact integral_smul c _)
    (fun f g g' => by
      simp only [map_add, mul_add]
      exact integral_add (hint f g) (hint f g'))
    (fun c f g => by
      simp only [map_smul, mul_smul_comm]
      exact integral_smul c _) with hE
  have hv : ∀ i j : ℕ, E (X ^ i) (X ^ j) = ((unitSphereMeasure N).real Set.univ : ℂ)⁻¹
      * ∫ n, complexForm a n ^ i * complexForm b n ^ j ∂unitSphereMeasure N := fun i j => by
    rw [hE, LinearMap.mk₂_apply, average_eq, Complex.real_smul, Complex.ofReal_inv]
    simp only [map_pow, aeval_X]
  have h : IsZonalPairing ((N - 1) / 2) (a ⬝ᵥ b) E := by
    have e : ((2 * ((N - 1) / 2 : ℝ) : ℝ) : ℂ) = N - 1 := by
      rw [mul_div_cancel₀ _ two_ne_zero]
      push_cast
      ring
    have hswap : ∀ i j : ℕ, ∫ n, complexForm a n ^ i * complexForm b n ^ j ∂unitSphereMeasure N
        = ∫ n, complexForm b n ^ j * complexForm a n ^ i ∂unitSphereMeasure N := fun i j =>
      integral_congr_ae (.of_forall fun n => mul_comm _ _)
    push_cast at e
    refine ⟨?_, fun i j => ?_, fun i j => ?_⟩
    · have h1 : (unitSphereMeasure N).real Set.univ ≠ 0 :=
        (measureReal_ne_zero_iff (measure_ne_top _ _)).2
          (by simpa using unitSphereMeasure_ne_zero N)
      have h2 := hv 0 0
      simp only [pow_zero, mul_one, integral_const, Complex.real_smul] at h2
      rw [h2, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 h1)]
    · push_cast
      rw [e, hv, hv, hv]
      linear_combination ((unitSphereMeasure N).real Set.univ : ℂ)⁻¹
        * integral_complexForm_succ hN (b := b) ha i j
    · push_cast
      rw [e, hv, hv, hv, hswap, hswap, hswap]
      have h1 := integral_complexForm_succ hN (b := a) hb j i
      rw [dotProduct_comm b a] at h1
      linear_combination ((unitSphereMeasure N).real Set.univ : ℂ)⁻¹ * h1
  rw [← h.eq_zonalConv hδ, hE, LinearMap.mk₂_apply]

/-- The average of `f(a·n) g(b·n)` for unit vectors `a`, `b` of `ℝᴺ`, as a complex number. -/
theorem average_aeval_inner_eq_zonalConv (hN : 2 ≤ N) {a b : EuclideanSpace ℝ (Fin N)}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (f g : ℝ[X]) :
    ⨍ n, aeval (⟪a, n⟫_ℝ : ℂ) f * aeval (⟪b, n⟫_ℝ : ℂ) g ∂unitSphereMeasure N
      = aeval (⟪a, b⟫_ℝ : ℂ) (zonalConv ((N - 1) / 2) f g) := by
  have hc : ∀ a b : EuclideanSpace ℝ (Fin N),
      (fun k => (a k : ℂ)) ⬝ᵥ (fun k => (b k : ℂ)) = (⟪a, b⟫_ℝ : ℂ) := fun a b => by
    rw [PiLp.inner_apply, dotProduct]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  have hform : ∀ a n : EuclideanSpace ℝ (Fin N),
      complexForm (fun k => (a k : ℂ)) n = (⟪a, n⟫_ℝ : ℂ) := fun a n => by
    rw [complexForm_apply, ← hc, dotProduct]
  have h := average_complexForm_eq_zonalConv hN (a := fun k => (a k : ℂ)) (b := fun k => (b k : ℂ))
    (by rw [hc, real_inner_self_eq_norm_sq, ha]; norm_num)
    (by rw [hc, real_inner_self_eq_norm_sq, hb]; norm_num) f g
  simpa only [hform, hc] using h

/-- **The average over the sphere is the convolution**: for unit vectors `a`, `b` of `ℝᴺ` the
average of `f(a·n) g(b·n)` is `(f ⋆ g)(a·b)`. -/
theorem average_inner_eq_zonalConv (hN : 2 ≤ N) {a b : EuclideanSpace ℝ (Fin N)} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (f g : ℝ[X]) :
    ⨍ n, f.eval ⟪a, n⟫_ℝ * g.eval ⟪b, n⟫_ℝ ∂unitSphereMeasure N
      = (zonalConv ((N - 1) / 2) f g).eval ⟪a, b⟫_ℝ := by
  have hval : ∀ (p : ℝ[X]) (x : ℝ), aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) := fun p x => by
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval]
  have h := average_aeval_inner_eq_zonalConv hN ha hb f g
  simp only [hval, ← Complex.ofReal_mul] at h
  rw [average, integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

/-- **A bound for the convolution** on a disc of the complex plane by bounds for the two factors on
a larger disc. -/
theorem norm_aeval_zonalConv_le (hN : 2 ≤ N) {f g : ℝ[X]} {R A B : ℝ}
    (hf : ∀ z : ℂ, ‖z‖ ≤ 1 + 2 * R → ‖aeval z f‖ ≤ A)
    (hg : ∀ z : ℂ, ‖z‖ ≤ 1 + 2 * R → ‖aeval z g‖ ≤ B) {t : ℂ} (ht : ‖t‖ ≤ R) :
    ‖aeval t (zonalConv ((N - 1) / 2) f g)‖ ≤ A * B := by
  have : NeZero N := ⟨by omega⟩
  have hR : 0 ≤ R := (norm_nonneg t).trans ht
  -- complex vectors with the product `t`
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 - t ^ 2) two_pos
  have hs1 : ‖s‖ ≤ 1 + R := by
    have h1 : ‖s‖ ^ 2 ≤ 1 + R ^ 2 := by
      rw [← norm_pow, hs]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_pow]
      have := pow_le_pow_left₀ (norm_nonneg t) ht 2
      linarith
    nlinarith [norm_nonneg s]
  set k : Fin N := ⟨0, by omega⟩ with hk
  set l : Fin N := ⟨1, by omega⟩ with hl
  have hkl : k ≠ l := by simp [hk, hl]
  set a : Fin N → ℂ := Pi.single l 1 with ha
  set b : Fin N → ℂ := Pi.single k s + Pi.single l t with hb
  have haa : a ⬝ᵥ a = 1 := by simp [ha]
  have hbb : b ⬝ᵥ b = 1 := by
    simp only [hb, add_dotProduct, single_dotProduct, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hkl, Pi.single_eq_of_ne hkl.symm]
    linear_combination hs
  have hab : a ⬝ᵥ b = t := by simp [ha, hb, hkl]
  have hform : ∀ (i : Fin N) (c : ℂ) (n : EuclideanSpace ℝ (Fin N)),
      complexForm (Pi.single i c) n = c * n i := fun i c n => by
    rw [complexForm_apply, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj,
      zero_mul]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
  have hadd : ∀ n, complexForm b n = s * n k + t * n l := fun n => by
    rw [← hform, ← hform]
    simp only [complexForm_apply, hb, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [← hab, ← average_complexForm_eq_zonalConv hN haa hbb f g]
  have hμ : IsProbabilityMeasure ((unitSphereMeasure N Set.univ)⁻¹ • unitSphereMeasure N) := by
    have : NeZero (unitSphereMeasure N) := ⟨unitSphereMeasure_ne_zero N⟩
    infer_instance
  refine (norm_integral_le_of_norm_le_const (C := A * B) ?_).trans_eq
    (by rw [probReal_univ, mul_one])
  refine Measure.ae_smul_measure ((ae_norm_unitSphereMeasure N).mono fun n hn => ?_) _
  have hn1 : ∀ i, ‖(n i : ℂ)‖ ≤ 1 := fun i => by
    rw [Complex.norm_real, ← hn]
    exact PiLp.norm_apply_le n i
  rw [norm_mul]
  refine mul_le_mul (hf _ ?_) (hg _ ?_) (norm_nonneg _) ((norm_nonneg _).trans (hf 0 ?_))
  · rw [ha, hform, one_mul]
    linarith [hn1 l]
  · rw [hadd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul hs1 (hn1 k) (norm_nonneg _) (by linarith)
    have h2 := mul_le_mul ht (hn1 l) (norm_nonneg _) hR
    linarith
  · rw [norm_zero]
    linarith

end PhysicsMath.Mathematics

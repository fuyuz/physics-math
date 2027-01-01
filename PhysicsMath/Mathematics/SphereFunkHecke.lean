module

public import Mathlib.Order.Interval.Set.ProjIcc
public import PhysicsMath.Mathematics.CircularVectors
public import PhysicsMath.Mathematics.LegendreProjection
public import PhysicsMath.Mathematics.SolidHarmonicOrthogonality
public import PhysicsMath.Mathematics.SphereZonal

/-!
# The theorem of Funk and Hecke

For a solid harmonic `Y` of degree `l` in three variables, a unit vector `a` and a function `f`
continuous on `[-1, 1]`,

`∫ f(n·a) Y(n) dn = (2π ∫_{-1}^{1} f P_l) Y(a)`.

The proof does not use the addition theorem: the mean of `Y` over the circle `n·a = z` is a
polynomial of degree at most `l` in `z`, and it is orthogonal to `z^k` for `k < l`, because
harmonics of degree `l` are orthogonal to all polynomials of lower degree. So it is a multiple of
`P_l(z)`. Pure mathematics; no physical assumption is used.

## Main results
- `exists_integral_sphere_eq_axis`: height and longitude about any axis
- `integral_sphere_zonal_of_continuousOn`: `∫ g(n·a) dn = 2π ∫ g` for `g` with values in a
  normed space
- `integral_polyFun_mul_eq_zero_of_degree_lt`: harmonics are orthogonal to lower degrees
- `funk_hecke`: **the theorem of Funk and Hecke**

## References
- E. M. Stein, G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Ch. IV
-/

@[expose] public section

open Real MeasureTheory Set Matrix MvPolynomial
open scoped Real

namespace PhysicsMath.Mathematics

/-- Height `z` and longitude `φ` about an axis `a`: there are two unit vectors `e₁, e₂` orthogonal
to `a` such that `∫ G(n) dn = ∫∫ G(z a + √(1-z²) (cos φ e₁ + sin φ e₂)) dφ dz`. -/
theorem exists_integral_sphere_eq_axis {a : Space3} (ha : a ⬝ᵥ a = 1) :
    ∃ e₁ e₂ : Space3, e₁ ⬝ᵥ a = 0 ∧ e₂ ⬝ᵥ a = 0 ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (G : Space3 → E),
        Continuous G → ∫ n, G n ∂sphereMeasure 3 = ∫ z in (-1 : ℝ)..1, ∫ φ in (-π)..π,
          G (z • a + √(1 - z ^ 2) • (cos φ • e₁ + sin φ • e₂)) := by
  obtain ⟨L, hL⟩ := exists_isometryMap_eq_axis a
  have hr : radius a = 1 := by rw [radius, radiusSq_eq_dotProduct_self, ha, sqrt_one]
  rw [hr] at hL
  have ha' : a = isometryMap L.symm ![0, 0, 1] := by rw [← hL, isometryMap_symm_apply]
  have horth : ∀ v : Space3, v 2 = 0 → isometryMap L.symm v ⬝ᵥ a = 0 := by
    intro v hv
    rw [ha', dotProduct_isometryMap]
    simp [dotProduct, Fin.sum_univ_three, hv]
  refine ⟨isometryMap L.symm ![1, 0, 0], isometryMap L.symm ![0, 1, 0], horth _ (by simp),
    horth _ (by simp), fun {E} _ _ _ G hG => ?_⟩
  have hframe : ∀ z φ, isometryMap L.symm (spherePoint z φ)
      = z • a + √(1 - z ^ 2) • (cos φ • isometryMap L.symm ![1, 0, 0]
        + sin φ • isometryMap L.symm ![0, 1, 0]) := by
    intro z φ
    have e : spherePoint z φ = z • ![0, 0, 1]
        + √(1 - z ^ 2) • (cos φ • ![1, 0, 0] + sin φ • ![0, 1, 0]) := by
      funext i
      fin_cases i <;> simp [spherePoint]
    rw [e, ha']
    simp only [isometryMap_add, isometryMap_smul]
  have hF : Continuous fun n => G (isometryMap L.symm n) :=
    hG.comp (continuous_isometryMap _)
  have hrot : ∫ n, G n ∂sphereMeasure 3 = ∫ n, G (isometryMap L.symm n) ∂sphereMeasure 3 := by
    have hmp := measurePreserving_isometryMap_sphereMeasure L.symm
    conv_lhs => rw [← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable hG.aestronglyMeasurable]
  have hm : Measurable fun p : ℝ × ℝ => spherePoint p.2 p.1 :=
    measurable_spherePoint.comp measurable_swap
  have hi := integrable_sphereMeasure_of_continuous (d := 3) hF
  rw [hrot]
  rw [sphereMeasure_three_eq_map] at hi ⊢
  have hi' := (integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable).1 hi
  rw [integral_map hm.aemeasurable hF.aestronglyMeasurable,
    integral_prod_symm (fun p : ℝ × ℝ => G (isometryMap L.symm (spherePoint p.2 p.1))) hi',
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo]
  simp only [hframe]

private theorem ae_sphere_eq_IccExtend {E : Type*} {a : Space3} (ha : a ⬝ᵥ a = 1) (g : ℝ → E) :
    ∀ᵐ n ∂sphereMeasure 3,
      g (n ⬝ᵥ a)
        = IccExtend (by norm_num : (-1 : ℝ) ≤ 1) ((Icc (-1) 1).domRestrict g) (n ⬝ᵥ a) := by
  filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
  rw [IccExtend_of_mem _ _ (show n ⬝ᵥ a ∈ Icc (-1 : ℝ) 1 from dotProduct_mem_Icc_of_unit hn ha)]
  rfl

private theorem continuous_IccExtend_restrict {E : Type*} [TopologicalSpace E] {g : ℝ → E}
    (hg : ContinuousOn g (Icc (-1) 1)) :
    Continuous (IccExtend (by norm_num : (-1 : ℝ) ≤ 1) ((Icc (-1) 1).domRestrict g)) :=
  hg.domRestrict.Icc_extend'

/-- A function of `n·a` that is continuous on `[-1, 1]` is integrable over the sphere. -/
theorem integrable_sphere_zonal {E : Type*} [NormedAddCommGroup E] {a : Space3} (ha : a ⬝ᵥ a = 1)
    {g : ℝ → E} (hg : ContinuousOn g (Icc (-1) 1)) :
    Integrable (fun n => g (n ⬝ᵥ a)) (sphereMeasure 3) :=
  (integrable_sphereMeasure_of_continuous ((continuous_IccExtend_restrict hg).comp
    (continuous_id.dotProduct continuous_const))).congr
    ((ae_sphere_eq_IccExtend ha g).mono fun _ h => h.symm)

/-- **Zonal integral** for functions with values in a normed space that are continuous on
`[-1, 1]`: `∫ g(n·a) dn = 2π ∫_{-1}^{1} g(z) dz`. -/
theorem integral_sphere_zonal_of_continuousOn {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a : Space3} (ha : a ⬝ᵥ a = 1) {g : ℝ → E}
    (hg : ContinuousOn g (Icc (-1) 1)) :
    ∫ n, g (n ⬝ᵥ a) ∂sphereMeasure 3 = (2 * π) • ∫ z in (-1 : ℝ)..1, g z := by
  set G := IccExtend (by norm_num : (-1 : ℝ) ≤ 1) ((Icc (-1) 1).domRestrict g) with hG
  have hGc : Continuous G := continuous_IccExtend_restrict hg
  obtain ⟨e₁, e₂, h₁, h₂, h⟩ := exists_integral_sphere_eq_axis ha
  rw [integral_congr_ae (ae_sphere_eq_IccExtend ha g), ← hG,
    h (fun n => G (n ⬝ᵥ a)) (hGc.comp (continuous_id.dotProduct continuous_const)),
    ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
  have e : ∀ φ : ℝ, (z • a + √(1 - z ^ 2) • (cos φ • e₁ + sin φ • e₂)) ⬝ᵥ a = z := fun φ => by
    simp only [add_dotProduct, smul_dotProduct, ha, h₁, h₂, smul_eq_mul, mul_zero, add_zero,
      mul_one]
  simp only [e, intervalIntegral.integral_const]
  rw [hG, IccExtend_of_mem _ _ hz, sub_neg_eq_add, ← two_mul]
  rfl

/-- The values on the sphere of a homogeneous polynomial of degree lower than `l` are orthogonal
to the solid harmonics of degree `l`. -/
theorem integral_polyFun_mul_eq_zero_of_degree_lt {k l : ℕ} {q p : MvPolynomial (Fin 3) ℂ}
    (hq : q.IsHomogeneous k) (hp : IsSolidHarmonic l p) (hkl : k < l) :
    ∫ n, polyFun q (WithLp.toLp 2 n) * polyFun p (WithLp.toLp 2 n) ∂sphereMeasure 3 = 0 := by
  have hint : ∀ f g : MvPolynomial (Fin 3) ℂ, Integrable
      (fun n : Space3 => polyFun f (WithLp.toLp 2 n) * polyFun g (WithLp.toLp 2 n))
      (sphereMeasure 3) := fun f g => integrable_sphereMeasure_of_continuous
    (((continuous_polyFun f).comp (PiLp.continuous_toLp 2 _)).mul
      ((continuous_polyFun g).comp (PiLp.continuous_toLp 2 _)))
  induction k generalizing l q p with
  | zero =>
    have hC : q = C (q.coeff 0) :=
      totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hq.totalDegree_le)
    have h := integral_sphere_conj_mul_eq_zero isSolidHarmonic_one hp (by omega)
    simp only [polyFun, map_one, one_mul] at h
    rw [hC]
    simp only [polyFun, eval_C]
    rw [integral_const_mul, h, mul_zero]
  | succ k ih =>
    have mono : ∀ d ∈ q.support, ∫ n, polyFun (monomial d (q.coeff d)) (WithLp.toLp 2 n)
        * polyFun p (WithLp.toLp 2 n) ∂sphereMeasure 3 = 0 := by
      intro d hd
      have hdeg : d.degree = k + 1 := by
        rw [Finsupp.degree_eq_weight_one]
        exact hq (mem_support_iff.1 hd)
      obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra h
        push Not at h
        have : d = 0 := Finsupp.ext h
        simp [this] at hdeg
      set d' := d - Finsupp.single i 1 with hd'
      have hsplit : d = Finsupp.single i 1 + d' :=
        (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm
      have hdeg' : d'.degree = k := by
        rw [hsplit, map_add, Finsupp.degree_single] at hdeg
        omega
      obtain ⟨q₁, q₂, h₁, h₂, -, he⟩ := exists_isSolidHarmonic_coord_mul hp i
      have hm : (monomial d' (q.coeff d)).IsHomogeneous k := isHomogeneous_monomial _ hdeg'
      have e : ∀ᵐ n ∂sphereMeasure 3,
          polyFun (monomial d (q.coeff d)) (WithLp.toLp 2 n) * polyFun p (WithLp.toLp 2 n)
          = polyFun (monomial d' (q.coeff d)) (WithLp.toLp 2 n) * polyFun q₁ (WithLp.toLp 2 n)
            + polyFun (monomial d' (q.coeff d)) (WithLp.toLp 2 n)
              * polyFun q₂ (WithLp.toLp 2 n) := by
        filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
        have hmon : monomial d (q.coeff d) = X i * monomial d' (q.coeff d) := by
          conv_lhs => arg 1; arg 1; rw [hsplit]
          rw [monomial_single_add, pow_one]
        have hr : polyFun radiusSqPoly (WithLp.toLp 2 n) = 1 := by
          rw [polyFun_radiusSqPoly, EuclideanSpace.real_norm_sq_eq]
          simp only [dotProduct, ← sq] at hn
          simp [hn]
        have h := congrArg (eval fun j => ((n j : ℝ) : ℂ)) he
        simp only [map_add, map_mul, eval_X] at h
        simp only [polyFun] at hr ⊢
        rw [hr, one_mul] at h
        rw [hmon, map_mul, eval_X, ← mul_add, ← h]
        ring
      rw [integral_congr_ae e, integral_add (hint _ _) (hint _ _),
        ih hm h₁ (by omega) , ih hm h₂ (by omega), add_zero]
    have hsum : ∀ n : Space3, polyFun q (WithLp.toLp 2 n)
        = ∑ d ∈ q.support, polyFun (monomial d (q.coeff d)) (WithLp.toLp 2 n) := fun n => by
      conv_lhs => rw [q.as_sum]
      simp only [polyFun, map_sum]
    simp only [hsum, Finset.sum_mul]
    rw [integral_finsetSum _ fun d _ => hint _ _]
    exact Finset.sum_eq_zero mono

/-- The integral over a whole turn of a function that changes sign after half a turn vanishes. -/
private theorem integral_eq_zero_of_antiperiodic {g : ℝ → ℂ} (h : Function.Antiperiodic g π) :
    ∫ φ in (-π)..π, g φ = 0 := by
  have hper : Function.Periodic g (2 * π) := h.periodic_two_mul
  have h1 : ∫ φ in (-π)..π, g (φ + π) = ∫ φ in (-π)..π, g φ := by
    rw [intervalIntegral.integral_comp_add_right, neg_add_cancel, ← two_mul]
    have := hper.intervalIntegral_add_eq 0 (-π)
    rwa [zero_add, show -π + 2 * π = π by ring] at this
  simp only [h _, intervalIntegral.integral_neg] at h1
  linear_combination (-1 / 2 : ℂ) * h1

/-- The integral of a monomial over the circle of height `z` about the axis `a` is a polynomial
in `z` of at most the same degree. -/
private theorem exists_polynomial_circle_monomial (a e₁ e₂ : Space3) (d : Fin 3 → ℕ) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ ∑ i, d i ∧ ∀ z ∈ Icc (-1 : ℝ) 1,
      ∫ φ in (-π)..π, ∏ i,
        (((z • a + √(1 - z ^ 2) • (cos φ • e₁ + sin φ • e₂) : Space3) i : ℝ) : ℂ) ^ d i
        = Q.eval (z : ℂ) := by
  set w : ℝ → Space3 := fun φ => cos φ • e₁ + sin φ • e₂ with hw
  have hwc : ∀ i, Continuous fun φ => w φ i := fun i => by
    simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hanti : ∀ φ, w (φ + π) = -w φ := fun φ => by
    simp only [hw, cos_add_pi, sin_add_pi, neg_smul, neg_add]
  set T := Fintype.piFinset fun i => Finset.range (d i + 1) with hT
  set m : (Fin 3 → ℕ) → ℕ := fun t => ∑ i, (d i - t i) with hm
  set I : (Fin 3 → ℕ) → ℂ := fun t => ∫ φ in (-π)..π, ∏ i, ((w φ i : ℝ) : ℂ) ^ (d i - t i) with hI
  set B : (Fin 3 → ℕ) → ℂ := fun t => ∏ i, ((a i : ℂ) ^ t i * ((d i).choose (t i) : ℂ)) with hB
  set Q : (Fin 3 → ℕ) → Polynomial ℂ := fun t =>
    Polynomial.C (B t * I t) * Polynomial.X ^ (∑ i, t i)
      * (1 - Polynomial.X ^ 2) ^ (m t / 2) with hQ
  have hIodd : ∀ t, Odd (m t) → I t = 0 := by
    intro t ht
    refine integral_eq_zero_of_antiperiodic fun φ => ?_
    have e : ∀ i, ((w (φ + π) i : ℝ) : ℂ) ^ (d i - t i)
        = (-1) ^ (d i - t i) * ((w φ i : ℝ) : ℂ) ^ (d i - t i) := fun i => by
      rw [hanti, Pi.neg_apply, Complex.ofReal_neg, neg_pow]
    simp only [e, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [show (-1 : ℂ) ^ (∑ i, (d i - t i)) = -1 from ht.neg_one_pow, neg_one_mul]
  refine ⟨∑ t ∈ T, Q t, Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht => ?_,
    fun z hz => ?_⟩
  · have hle : ∀ i, t i ≤ d i := fun i => by
      have := Fintype.mem_piFinset.1 ht i
      rw [Finset.mem_range] at this
      omega
    have h1 : (1 - Polynomial.X ^ 2 : Polynomial ℂ).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have h2 : ∑ i, t i + m t = ∑ i, d i := by
      rw [hm, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Nat.add_sub_cancel' (hle i)
    have h3 : ((1 - Polynomial.X ^ 2 : Polynomial ℂ) ^ (m t / 2)).natDegree ≤ m t := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      exact (Nat.mul_le_mul_left _ h1).trans (Nat.div_mul_le_self _ _)
    refine Polynomial.natDegree_mul_le.trans ?_
    exact (Nat.add_le_add (Polynomial.natDegree_C_mul_X_pow_le _ _) h3).trans h2.le
  have hs : √(1 - z ^ 2) ^ 2 = 1 - z ^ 2 := sq_sqrt (by nlinarith [hz.1, hz.2])
  have expand : ∀ φ : ℝ, ∏ i, (((z • a + √(1 - z ^ 2) • w φ : Space3) i : ℝ) : ℂ) ^ d i
      = ∑ t ∈ T, B t * (z : ℂ) ^ (∑ i, t i) * (√(1 - z ^ 2) : ℂ) ^ m t
        * ∏ i, ((w φ i : ℝ) : ℂ) ^ (d i - t i) := by
    intro φ
    have e : ∀ i, (((z • a + √(1 - z ^ 2) • w φ : Space3) i : ℝ) : ℂ) ^ d i
        = ∑ j ∈ Finset.range (d i + 1), ((z : ℂ) * a i) ^ j
          * ((√(1 - z ^ 2) : ℂ) * (w φ i : ℂ)) ^ (d i - j) * ((d i).choose j : ℂ) := fun i => by
      rw [← add_pow]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_mul]
    simp only [e]
    rw [Finset.prod_univ_sum, ← hT]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hB, hm, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  simp only [hw] at expand
  simp only [expand]
  rw [intervalIntegral.integral_finsetSum, Polynomial.eval_finsetSum]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [intervalIntegral.integral_const_mul]
    have hIt : ∫ φ in (-π)..π, ∏ i, (((cos φ • e₁ + sin φ • e₂ : Space3) i : ℝ) : ℂ) ^ (d i - t i)
        = I t := rfl
    rw [hIt]
    simp only [hQ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
    rcases Nat.even_or_odd (m t) with he | ho
    · have : (√(1 - z ^ 2) : ℂ) ^ m t = (1 - (z : ℂ) ^ 2) ^ (m t / 2) := by
        conv_lhs => rw [← Nat.two_mul_div_two_of_even he, pow_mul]
        rw [← Complex.ofReal_pow, hs]
        push_cast
        rfl
      rw [this]
      ring
    · rw [hIodd t ho]
      ring
  · intro t _
    refine Continuous.intervalIntegrable (continuous_const.mul ?_) _ _
    exact continuous_finsetProd _ fun i _ =>
      (Complex.continuous_ofReal.comp (hwc i)).pow _

/-- **The theorem of Funk and Hecke**: a solid harmonic `Y` of degree `l` is reproduced by every
zonal kernel, `∫ f(n·a) Y(n) dn = (2π ∫_{-1}^{1} f P_l) Y(a)`. -/
theorem funk_hecke {l : ℕ} {p : MvPolynomial (Fin 3) ℂ} (hp : IsSolidHarmonic l p) {a : Space3}
    (ha : a ⬝ᵥ a = 1) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) :
    ∫ n, (f (n ⬝ᵥ a) : ℂ) * polyFun p (WithLp.toLp 2 n) ∂sphereMeasure 3
      = (2 * π * ∫ z in (-1 : ℝ)..1, f z * (legendrePoly l).eval z : ℝ)
        * polyFun p (WithLp.toLp 2 a) := by
  obtain ⟨e₁, e₂, h₁, h₂, hframe⟩ := exists_integral_sphere_eq_axis ha
  set Y : Space3 → ℂ := fun n => polyFun p (WithLp.toLp 2 n) with hY
  have hYc : Continuous Y := (continuous_polyFun p).comp (PiLp.continuous_toLp 2 _)
  set pt : ℝ → ℝ → Space3 := fun z φ => z • a + √(1 - z ^ 2) • (cos φ • e₁ + sin φ • e₂) with hpt
  have hpa : ∀ z φ, pt z φ ⬝ᵥ a = z := fun z φ => by
    simp only [hpt, add_dotProduct, smul_dotProduct, ha, h₁, h₂, smul_eq_mul, mul_zero, add_zero,
      mul_one]
  have hmain : ∀ G : ℝ → ℝ, Continuous G → ∫ n, (G (n ⬝ᵥ a) : ℂ) * Y n ∂sphereMeasure 3
      = ∫ z in (-1 : ℝ)..1, (G z : ℂ) * ∫ φ in (-π)..π, Y (pt z φ) := by
    intro G hG
    rw [hframe (fun n => (G (n ⬝ᵥ a) : ℂ) * Y n) ((Complex.continuous_ofReal.comp
      (hG.comp (continuous_id.dotProduct continuous_const))).mul hYc)]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have := hpa z φ
    simp only [hpt] at this ⊢
    rw [this]
  -- the mean over the circle of height `z` is a polynomial in `z`
  have hmono : ∀ d ∈ p.support, ∃ Q : Polynomial ℂ, Q.natDegree ≤ l ∧ ∀ z ∈ Icc (-1 : ℝ) 1,
      ∫ φ in (-π)..π, ∏ i, (((pt z φ) i : ℝ) : ℂ) ^ d i = Q.eval (z : ℂ) := by
    intro d hd
    have hdeg : ∑ i, d i = l := by
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
      exact hp.isHomogeneous (mem_support_iff.1 hd)
    obtain ⟨Q, hQ, h⟩ := exists_polynomial_circle_monomial a e₁ e₂ d
    exact ⟨Q, hQ.trans hdeg.le, h⟩
  choose! Q hQdeg hQ using hmono
  set A : Polynomial ℂ := ∑ d ∈ p.support, Polynomial.C (p.coeff d) * Q d with hA
  have hAdeg : A.natDegree ≤ l := Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
    (Polynomial.natDegree_C_mul_le _ _).trans (hQdeg d hd)
  have hAz : ∀ z ∈ Icc (-1 : ℝ) 1, ∫ φ in (-π)..π, Y (pt z φ) = A.eval (z : ℂ) := by
    intro z hz
    have e : ∀ φ, Y (pt z φ) = ∑ d ∈ p.support, p.coeff d * ∏ i, (((pt z φ) i : ℝ) : ℂ) ^ d i :=
      fun φ => by rw [hY]; exact eval_eq' _ _
    simp only [e]
    rw [intervalIntegral.integral_finsetSum, hA, Polynomial.eval_finsetSum]
    · refine Finset.sum_congr rfl fun d hd => ?_
      rw [intervalIntegral.integral_const_mul, hQ d hd z hz, Polynomial.eval_mul,
        Polynomial.eval_C]
    · intro d _
      refine Continuous.intervalIntegrable (continuous_const.mul
        (continuous_finsetProd _ fun i _ => (Complex.continuous_ofReal.comp ?_).pow _)) _ _
      simp only [hpt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
  have hint : ∀ G : ℝ → ℝ, Continuous G → ∫ n, (G (n ⬝ᵥ a) : ℂ) * Y n ∂sphereMeasure 3
      = ∫ z in (-1 : ℝ)..1, (G z : ℂ) * A.eval (z : ℂ) := by
    intro G hG
    rw [hmain G hG]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    simp only [hAz z hz]
  -- it is orthogonal to all lower powers
  have horth : ∀ k < l, ∫ z in (-1 : ℝ)..1, A.eval (z : ℂ) * (z : ℂ) ^ k = 0 := by
    intro k hk
    have h := hint (fun z => z ^ k) (continuous_pow k)
    simp only [mul_comm (A.eval _), ← Complex.ofReal_pow]
    rw [← h]
    set q : MvPolynomial (Fin 3) ℂ := (∑ i, C (a i : ℂ) * X i) ^ k with hq
    have hqh : q.IsHomogeneous k := by
      have h1 : (∑ i, C (a i : ℂ) * X i : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
        IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ i
      simpa [hq] using h1.pow k
    have e : ∀ n : Space3, (((n ⬝ᵥ a) ^ k : ℝ) : ℂ) = polyFun q (WithLp.toLp 2 n) := fun n => by
      simp [polyFun, hq, dotProduct, mul_comm]
    simp only [e, hY]
    exact integral_polyFun_mul_eq_zero_of_degree_lt hqh hp hk
  -- hence it is a multiple of `P_l`
  have hone : A.eval 1 = 2 * π * Y a := by
    have h := hAz 1 (right_mem_Icc.2 (by norm_num))
    have e : ∀ φ, pt 1 φ = a := fun φ => by simp [hpt]
    simp only [e, intervalIntegral.integral_const, sub_neg_eq_add, Complex.ofReal_one] at h
    rw [← h, Complex.real_smul]
    push_cast
    ring
  have hAP : A = Polynomial.C (A.eval 1) * (legendrePoly l).map (algebraMap ℝ ℂ) := by
    -- real and imaginary parts separately
    set Ar : Polynomial ℝ := ∑ j ∈ Finset.range (l + 1), Polynomial.monomial j (A.coeff j).re
    set Ai : Polynomial ℝ := ∑ j ∈ Finset.range (l + 1), Polynomial.monomial j (A.coeff j).im
    have hsplit : A = Ar.map (algebraMap ℝ ℂ)
        + Polynomial.C Complex.I * Ai.map (algebraMap ℝ ℂ) := by
      conv_lhs => rw [A.as_sum_range' (l + 1) (Nat.lt_succ_of_le hAdeg)]
      simp only [Ar, Ai, Polynomial.map_sum, Polynomial.map_monomial, Finset.mul_sum,
        Polynomial.C_mul_monomial, ← Finset.sum_add_distrib, ← map_add, Complex.coe_algebraMap]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_comm Complex.I, Complex.re_add_im]
    have hdeg : ∀ c : ℕ → ℝ,
        (∑ j ∈ Finset.range (l + 1), Polynomial.monomial j (c j)).natDegree ≤ l := fun c =>
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
        (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    have heval : ∀ x : ℝ,
        A.eval (x : ℂ) = ((Ar.eval x : ℝ) : ℂ) + Complex.I * ((Ai.eval x : ℝ) : ℂ) := by
      intro x
      conv_lhs => rw [hsplit]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        ← Complex.coe_algebraMap, Polynomial.eval_map_apply, Polynomial.eval_map_apply]
    have parts : ∀ k < l, (∫ z in (-1 : ℝ)..1, Ar.eval z * z ^ k) = 0 ∧
        (∫ z in (-1 : ℝ)..1, Ai.eval z * z ^ k) = 0 := by
      intro k hk
      have h := horth k hk
      have e : ∀ z : ℝ, A.eval (z : ℂ) * (z : ℂ) ^ k
          = ((Ar.eval z * z ^ k : ℝ) : ℂ) + Complex.I * ((Ai.eval z * z ^ k : ℝ) : ℂ) := fun z => by
        rw [heval]
        push_cast
        ring
      have hic : ∀ R : Polynomial ℝ, IntervalIntegrable
          (fun z => ((R.eval z * z ^ k : ℝ) : ℂ)) volume (-1) 1 := fun R =>
        (Complex.continuous_ofReal.comp (R.continuous.mul (continuous_pow k))).intervalIntegrable
          _ _
      simp only [e] at h
      rw [intervalIntegral.integral_add (hic Ar) ((hic Ai).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_ofReal, mul_comm] at h
      refine ⟨?_, ?_⟩
      · simpa using congrArg Complex.re h
      · simpa using congrArg Complex.im h
    have hr := eq_C_eval_one_mul_legendrePoly (hdeg _) fun k hk => (parts k hk).1
    have hi := eq_C_eval_one_mul_legendrePoly (hdeg _) fun k hk => (parts k hk).2
    have h1 := heval 1
    rw [Complex.ofReal_one] at h1
    conv_lhs => rw [hsplit, show Ar = _ from hr, show Ai = _ from hi]
    rw [h1, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      map_add, map_mul, Complex.coe_algebraMap]
    ring
  set F := IccExtend (by norm_num : (-1 : ℝ) ≤ 1) ((Icc (-1) 1).domRestrict f) with hF
  have hFc : Continuous F := continuous_IccExtend_restrict hf
  have hFf : ∀ z ∈ Icc (-1 : ℝ) 1, F z = f z := fun z hz => by
    rw [hF, IccExtend_of_mem _ _ hz]
    rfl
  have hae : ∀ᵐ n ∂sphereMeasure 3, (f (n ⬝ᵥ a) : ℂ) * Y n = (F (n ⬝ᵥ a) : ℂ) * Y n := by
    filter_upwards [ae_sphere_eq_IccExtend ha f] with n hn
    rw [hn]
  rw [integral_congr_ae hae, hint F hFc]
  have e : ∀ z ∈ uIcc (-1 : ℝ) 1, (F z : ℂ) * A.eval (z : ℂ)
      = ((f z * (legendrePoly l).eval z : ℝ) : ℂ) * (2 * π * Y a) := by
    intro z hz
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    conv_lhs => rw [hAP]
    rw [Polynomial.eval_mul, Polynomial.eval_C, ← Complex.coe_algebraMap,
      Polynomial.eval_map_apply, Complex.coe_algebraMap, hone, hFf z hz]
    push_cast
    ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal]
  simp only [hY, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

end PhysicsMath.Mathematics

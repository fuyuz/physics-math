module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import PhysicsMath.Mathematics.L2NormIntegral
public import PhysicsMath.Mathematics.Laguerre
public import PhysicsMath.Mathematics.PolarCoordinatesThree
public import PhysicsMath.Mathematics.RadialLaplacian
public import PhysicsMath.Mathematics.Yosida

/-!
# Solid harmonics of different degrees are orthogonal

The solid harmonics of different degrees are orthogonal on the unit sphere, and the product of a
coordinate with a solid harmonic of degree `l` splits into solid harmonics of the degrees `l + 1`
and `l - 1`: `x_i P = Q₁ + r² Q₂`. Hence `∫ x_i P conj(Q)` vanishes on the sphere unless the degree
of `Q` is `l ± 1`. Pure mathematics; no physical assumption is used.

The orthogonality follows from the symmetry of the Laplacian on `L²(ℝ³)`, applied to
`P(x) e^{-|x|}` and `Q(x) e^{-|x|}`.

## Main results
- `polyFun_smul`: a homogeneous polynomial function is homogeneous
- `integral_mul_radial_eq_zero`: a homogeneous function with vanishing integral over the sphere is
  orthogonal to all radial functions
- `integral_sphere_conj_mul_eq_zero`: **orthogonality of solid harmonics**
- `exists_isSolidHarmonic_coord_mul`: the decomposition of `x_i P`
- `integral_sphere_coord_mul_eq_zero`: `∫ n_i P(n) conj Q(n) dn = 0` unless `deg Q = deg P ± 1`

## References
- E. M. Stein, G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Ch. IV
-/

@[expose] public section

open MeasureTheory Set MvPolynomial Polynomial
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.Mathematics

/-- A homogeneous polynomial function of degree `l` is homogeneous of degree `l`. -/
theorem polyFun_smul {p : MvPolynomial (Fin 3) ℂ} {l : ℕ} (hp : p.IsHomogeneous l) (t : ℝ)
    (x : ℝ³) : polyFun p (t • x) = (t : ℂ) ^ l * polyFun p x := by
  rw [polyFun, polyFun, MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ j, d j = l := by
    have h1 := hp (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
    simpa using h1
  have e : ∏ j, (((t • x) j : ℝ) : ℂ) ^ d j = (t : ℂ) ^ l * ∏ j, ((x j : ℝ) : ℂ) ^ d j := by
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [e]
  ring

/-- Almost every point of the sphere measure has norm `1`. -/
private theorem ae_norm_toLp : ∀ᵐ n ∂sphereMeasure 3, ‖WithLp.toLp 2 n‖ = 1 := by
  filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
  have h2 : ‖WithLp.toLp 2 n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [dotProduct, sq] using hn
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

/-- **Separation of the radius**: for `F(rn) = r^m F(n)` the integral of `F(x) h(|x|)` is a radial
integral times the integral of `F` over the sphere. -/
theorem integral_mul_radial {F : ℝ³ → ℂ} {m : ℕ}
    (hF : ∀ (r : ℝ) (n : ℝ³), 0 < r → ‖n‖ = 1 → F (r • n) = (r : ℂ) ^ m * F n)
    {h : ℝ → ℂ} (hint : Integrable fun x => F x * h ‖x‖) :
    ∫ x, F x * h ‖x‖
      = (∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (m + 2) * h r)
        * ∫ n, F (WithLp.toLp 2 n) ∂sphereMeasure 3 := by
  rw [integral_eq_integral_Ioi_sphereMeasure hint, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have e : ∫ n, F (r • WithLp.toLp 2 n) * h ‖r • WithLp.toLp 2 n‖ ∂sphereMeasure 3
      = (r : ℂ) ^ m * h r * ∫ n, F (WithLp.toLp 2 n) ∂sphereMeasure 3 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_norm_toLp] with n hn
    rw [hF r _ hr hn, norm_smul, hn, mul_one, Real.norm_of_nonneg hr.le]
    ring
  simp only [e, Complex.real_smul]
  push_cast
  ring

/-- A homogeneous function whose integral over the sphere vanishes is orthogonal to every radial
function. -/
theorem integral_mul_radial_eq_zero {F : ℝ³ → ℂ} {m : ℕ}
    (hF : ∀ (r : ℝ) (n : ℝ³), 0 < r → ‖n‖ = 1 → F (r • n) = (r : ℂ) ^ m * F n)
    (h0 : ∫ n, F (WithLp.toLp 2 n) ∂sphereMeasure 3 = 0) (h : ℝ → ℂ) :
    ∫ x, F x * h ‖x‖ = 0 := by
  by_cases hint : Integrable fun x => F x * h ‖x‖
  · rw [integral_mul_radial hF hint, h0, mul_zero]
  · exact integral_undef hint

/-- **Solid harmonics of different degrees are orthogonal on the unit sphere.** -/
theorem integral_sphere_conj_mul_eq_zero {p q : MvPolynomial (Fin 3) ℂ} {l l' : ℕ}
    (hp : IsSolidHarmonic l p) (hq : IsSolidHarmonic l' q) (hll : l ≠ l') :
    ∫ n, conj (polyFun p (WithLp.toLp 2 n)) * polyFun q (WithLp.toLp 2 n) ∂sphereMeasure 3 = 0 := by
  obtain ⟨A, hg⟩ := exists_isDecayingProfile_polynomial_mul_exp (1 : ℝ[X]) one_pos
  set g : ℝ → ℝ := fun r => (1 : ℝ[X]).eval r * Real.exp (-1 * r) with hgdef
  set g₁ : ℝ → ℝ := fun r => (derivative (1 : ℝ[X]) - Polynomial.C 1 * 1).eval r * Real.exp (-1 * r)
    with hg₁
  set g₂ : ℝ → ℝ := fun r => (derivative (derivative (1 : ℝ[X]) - Polynomial.C 1 * 1)
    - Polynomial.C 1 * (derivative (1 : ℝ[X]) - Polynomial.C 1 * 1)).eval r * Real.exp (-1 * r)
      with hg₂
  have eg : ∀ r, g r = Real.exp (-r) := fun r => by simp [hgdef]
  have eg₁ : ∀ r, g₁ r = -Real.exp (-r) := fun r => by simp [hg₁]
  have eg₂ : ∀ r, g₂ r = Real.exp (-r) := fun r => by simp [hg₂]
  obtain ⟨h1, e1⟩ := mem_domain_negLaplacian_radial zero_le_one hp hg
  obtain ⟨h2, e2⟩ := mem_domain_negLaplacian_radial zero_le_one hq hg
  have hsym := isFormalAdjoint_of_isSelfAdjoint (isSelfAdjoint_negLaplacian (E := ℝ³) 1)
    ⟨_, h1⟩ ⟨_, h2⟩
  rw [e1, e2, inner_smul_left, inner_smul_right, map_neg, Complex.conj_ofReal] at hsym
  have hsym' := mul_left_cancel₀ (neg_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr one_ne_zero)) hsym
  set u := (memLp_radialFun hp.isHomogeneous hg)
  set v := (memLp_radialFun hq.isHomogeneous hg)
  set Du := (memLp_radialLaplacian hp.isHomogeneous hg)
  set Dv := (memLp_radialLaplacian hq.isHomogeneous hg)
  have inner_eq : ∀ {a b : ℝ³ → ℂ} (ha : MemLp a 2) (hb : MemLp b 2),
      ⟪ha.toLp a, hb.toLp b⟫_ℂ = ∫ x, conj (a x) * b x ∧
        Integrable fun x => conj (a x) * b x := by
    intro a b ha hb
    have hae : (fun x => ⟪ha.toLp a x, hb.toLp b x⟫_ℂ) =ᵐ[volume] fun x => conj (a x) * b x := by
      filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm]
    refine ⟨?_, ?_⟩
    · rw [L2.inner_def]
      exact integral_congr_ae hae
    · exact (L2.integrable_inner (ha.toLp a) (hb.toLp b)).congr hae
  obtain ⟨a1, i1⟩ := inner_eq Du v
  obtain ⟨a2, i2⟩ := inner_eq u Dv
  rw [a1, a2, ← sub_eq_zero, ← integral_sub i1 i2] at hsym'
  -- the difference is a multiple of `conj P Q e^{-2r}/r`
  set F : ℝ³ → ℂ := fun x => conj (polyFun p x) * polyFun q x with hFdef
  set k : ℝ → ℂ := fun r => ((Real.exp (-r) ^ 2 / r : ℝ) : ℂ) with hk
  have hdiff : ∀ x : ℝ³, conj (radialLaplacian p l g₁ g₂ x) * radialFun q g x
      - conj (radialFun p g x) * radialLaplacian q l' g₁ g₂ x
      = (2 * ((l' : ℂ) - l)) * (F x * k ‖x‖) := by
    intro x
    simp only [radialLaplacian, radialFun, map_mul, Complex.conj_ofReal, eg, eg₁, eg₂, hFdef, hk]
    push_cast
    ring
  simp only [hdiff] at hsym'
  rw [integral_const_mul] at hsym'
  have hne : (2 * ((l' : ℂ) - l)) ≠ 0 :=
    mul_ne_zero two_ne_zero (sub_ne_zero.mpr fun h => hll (by exact_mod_cast h.symm))
  have h0 := (mul_eq_zero.mp hsym').resolve_left hne
  have hint : Integrable fun x : ℝ³ => F x * k ‖x‖ := by
    have h := (i1.sub i2).const_mul (2 * ((l' : ℂ) - l))⁻¹
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, hdiff]
    rw [inv_mul_cancel_left₀ hne]
  have hF : ∀ (r : ℝ) (n : ℝ³), 0 < r → ‖n‖ = 1 → F (r • n) = (r : ℂ) ^ (l + l') * F n := by
    intro r n _ _
    simp only [hFdef, polyFun_smul hp.isHomogeneous, polyFun_smul hq.isHomogeneous, map_mul,
      map_pow, Complex.conj_ofReal]
    rw [pow_add]
    ring
  rw [integral_mul_radial hF hint] at h0
  refine (mul_eq_zero.mp h0).resolve_left ?_
  -- the radial integral is positive
  have hpos : 0 < ∫ r in Ioi (0 : ℝ), r ^ (l + l' + 1) * Real.exp (-r) ^ 2 := by
    have hi : IntegrableOn (fun r : ℝ => r ^ (l + l' + 1) * Real.exp (-r) ^ 2) (Ioi 0) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := ((l + l' + 1 : ℕ) : ℝ))
        (b := 2) (lt_of_lt_of_le neg_one_lt_zero (Nat.cast_nonneg _)) one_pos two_pos
      refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
      have e : Real.exp (-2 * r) = Real.exp (-r) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      simp only [Real.rpow_natCast, Real.rpow_one, e]
    have hp0 : ∀ r ∈ Ioi (0 : ℝ), 0 < r ^ (l + l' + 1) * Real.exp (-r) ^ 2 :=
      fun r (hr : 0 < r) => mul_pos (pow_pos hr _) (pow_pos (Real.exp_pos _) _)
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => (hp0 r hr).le) hi).mpr ?_
    have hs : Function.support (fun r : ℝ => r ^ (l + l' + 1) * Real.exp (-r) ^ 2) ∩ Ioi 0
        = Ioi 0 := inter_eq_right.mpr fun r hr => (hp0 r hr).ne'
    rw [hs, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  have e : ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (l + l' + 2) * k r
      = ((∫ r in Ioi (0 : ℝ), r ^ (l + l' + 1) * Real.exp (-r) ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    simp only [hk]
    push_cast
    field_simp
    ring
  rw [e]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- The squared radius `x² + y² + z²` as a polynomial. -/
noncomputable def radiusSqPoly : MvPolynomial (Fin 3) ℂ := ∑ j : Fin 3, X j ^ 2

/-- On the unit sphere the squared radius is `1`. -/
theorem polyFun_radiusSqPoly (x : ℝ³) : polyFun radiusSqPoly x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← sum_coord_sq]
  simp [polyFun, radiusSqPoly]

/-- `∂ⱼ r² = 2xⱼ`. -/
private theorem pderiv_radiusSqPoly (j : Fin 3) :
    pderiv j radiusSqPoly = 2 * X j := by
  fin_cases j <;> simp [radiusSqPoly, Fin.sum_univ_three, pderiv_X]

/-- **The decomposition of `x_i P`** for a solid harmonic `P` of degree `l`:
`x_i P = Q₁ + r² Q₂` with `Q₂ = ∂_i P/(2l+1)`, `Q₁` of degree `l + 1` and `Q₂` of degree `l - 1`. -/
theorem exists_isSolidHarmonic_coord_mul {p : MvPolynomial (Fin 3) ℂ} {l : ℕ}
    (hp : IsSolidHarmonic l p) (i : Fin 3) :
    ∃ q₁ q₂ : MvPolynomial (Fin 3) ℂ, IsSolidHarmonic (l + 1) q₁ ∧ IsSolidHarmonic (l - 1) q₂ ∧
      (l = 0 → q₂ = 0) ∧ X i * p = q₁ + radiusSqPoly * q₂ := by
  set c : ℂ := (2 * l + 1 : ℂ)⁻¹ with hc
  set q₂ := MvPolynomial.C c * pderiv i p with hq₂
  have h2l : (2 * l + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * l + 1 ≠ 0)
  have hlap : ∑ j, pderiv j (pderiv j p) = 0 := hp.laplacian_eq_zero
  have h0 : l = 0 → pderiv i p = 0 := by
    intro hl
    have h := hp.isHomogeneous
    rw [hl, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
    rw [h, pderiv_C]
  have hcomm : ∀ j k : Fin 3, ∀ f : MvPolynomial (Fin 3) ℂ,
      pderiv j (pderiv k f) = pderiv k (pderiv j f) := by
    intro j k f
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f m hf =>
      have hX : ∀ a b : Fin 3, pderiv a (pderiv b (X m : MvPolynomial (Fin 3) ℂ)) = 0 := by
        intro a b
        rw [pderiv_X]
        by_cases h : m = b
        · subst h; simp
        · rw [Pi.single_eq_of_ne h, map_zero]
      simp only [pderiv_mul, map_add, hX, hf, mul_zero, add_zero]
      ring
  have hq₂lap : ∑ j, pderiv j (pderiv j q₂) = 0 := by
    have e : ∀ j, pderiv j (pderiv j q₂)
        = MvPolynomial.C c * pderiv i (pderiv j (pderiv j p)) := fun j => by
      rw [hq₂, pderiv_C_mul, pderiv_C_mul, hcomm j i p, hcomm j i (pderiv j p)]
    simp only [e]
    rw [← Finset.mul_sum, ← map_sum, hlap, map_zero, mul_zero]
  have hq₂hom : q₂.IsHomogeneous (l - 1) :=
    (IsHomogeneous.pderiv hp.isHomogeneous).C_mul c
  have heuler : ∑ j, X j * pderiv j q₂ = ((l - 1 : ℕ) : MvPolynomial (Fin 3) ℂ) * q₂ := by
    rw [hq₂hom.sum_X_mul_pderiv, nsmul_eq_mul]
  have hRhom : (radiusSqPoly * q₂).IsHomogeneous (l + 1) := by
    rcases Nat.eq_zero_or_pos l with hl | hl
    · rw [hq₂, h0 hl, mul_zero, mul_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
    · have hR : radiusSqPoly.IsHomogeneous 2 :=
        IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X ℂ j).pow 2
      have h := hR.mul hq₂hom
      rwa [show 2 + (l - 1) = l + 1 by omega] at h
  have hX : (X i * p).IsHomogeneous (l + 1) := by
    have h := (isHomogeneous_X ℂ i).mul hp.isHomogeneous
    rwa [add_comm] at h
  -- the two Laplacians
  have hA : ∑ j, pderiv j (pderiv j (X i * p)) = 2 * pderiv i p := by
    have e : ∀ j, pderiv j (pderiv j (X i * p))
        = X i * pderiv j (pderiv j p) + 2 * (pderiv j (X i) * pderiv j p) := fun j => by
      have hXX : pderiv j (pderiv j (X i : MvPolynomial (Fin 3) ℂ)) = 0 := by
        rw [pderiv_X]
        by_cases h : i = j
        · subst h; simp
        · rw [Pi.single_eq_of_ne h, map_zero]
      simp only [pderiv_mul, map_add, hXX, zero_mul, zero_add]
      ring
    have e2 : ∑ j, pderiv j (X i) * pderiv j p = pderiv i p := by
      rw [Finset.sum_eq_single i]
      · rw [pderiv_X_self, one_mul]
      · intro j _ hj
        rw [pderiv_X_of_ne (Ne.symm hj), zero_mul]
      · simp
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlap, e2, mul_zero, zero_add]
  have hB : ∑ j, pderiv j (pderiv j (radiusSqPoly * q₂)) = 2 * pderiv i p := by
    rcases Nat.eq_zero_or_pos l with hl | hl
    · simp [hq₂, h0 hl]
    have key : ∀ (f : MvPolynomial (Fin 3) ℂ) (j : Fin 3),
        pderiv j (pderiv j (radiusSqPoly * f))
          = 2 * f + 4 * (X j * pderiv j f) + radiusSqPoly * pderiv j (pderiv j f) := fun f j => by
      have h2 : pderiv j (2 * X j : MvPolynomial (Fin 3) ℂ) = 2 := by
        rw [two_mul, map_add, pderiv_X_self, one_add_one_eq_two]
      rw [pderiv_mul, map_add, pderiv_mul, pderiv_mul, pderiv_radiusSqPoly, h2]
      ring
    have e := key q₂
    simp only [e]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, heuler, ← Finset.mul_sum, hq₂lap,
      mul_zero, add_zero]
    have e1 : ((3 : ℕ) : MvPolynomial (Fin 3) ℂ) * (2 * q₂)
        + 4 * (((l - 1 : ℕ) : MvPolynomial (Fin 3) ℂ) * q₂)
        = (2 * MvPolynomial.C ((2 * l + 1 : ℂ))) * q₂ := by
      have el : ((l - 1 : ℕ) : MvPolynomial (Fin 3) ℂ) = (l : MvPolynomial (Fin 3) ℂ) - 1 := by
        rw [Nat.cast_sub hl, Nat.cast_one]
      have en : MvPolynomial.C ((2 * l + 1 : ℂ)) = (2 * l + 1 : MvPolynomial (Fin 3) ℂ) := by
        rw [map_add, map_mul, map_one, map_ofNat, map_natCast]
      rw [el, en]
      push_cast
      ring
    rw [e1, hq₂, mul_assoc, ← mul_assoc (MvPolynomial.C _), ← map_mul, hc,
      mul_inv_cancel₀ h2l, map_one, one_mul]
  refine ⟨X i * p - radiusSqPoly * q₂, q₂, ⟨hX.sub hRhom, ?_⟩, ⟨hq₂hom, hq₂lap⟩,
    fun hl => by rw [hq₂, h0 hl, mul_zero], by ring⟩
  simp only [map_sub, Finset.sum_sub_distrib, hA, hB, sub_self]

private theorem integrable_sphere_conj_mul (p q : MvPolynomial (Fin 3) ℂ) :
    Integrable (fun n => conj (polyFun p (WithLp.toLp 2 n)) * polyFun q (WithLp.toLp 2 n))
      (sphereMeasure 3) := by
  have hc : Continuous fun n : Fin 3 → ℝ =>
      conj (polyFun p (WithLp.toLp 2 n)) * polyFun q (WithLp.toLp 2 n) :=
    (Complex.continuous_conj.comp ((continuous_polyFun p).comp (PiLp.continuous_toLp 2 _))).mul
      ((continuous_polyFun q).comp (PiLp.continuous_toLp 2 _))
  unfold sphereMeasure
  refine (integrable_map_measure hc.aestronglyMeasurable
    measurable_ofLp_sphere.aemeasurable).mpr ?_
  exact (hc.comp ((PiLp.continuous_ofLp 2 fun _ : Fin 3 => ℝ).comp
    continuous_subtypeVal)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The selection rule on the sphere**: `∫ n_i P(n) conj Q(n) dn = 0` for solid harmonics `P`,
`Q` of the degrees `l`, `l'`, unless `l' = l + 1` or `l = l' + 1`. -/
theorem integral_sphere_coord_mul_eq_zero {p q : MvPolynomial (Fin 3) ℂ} {l l' : ℕ}
    (hp : IsSolidHarmonic l p) (hq : IsSolidHarmonic l' q) (h1 : l' ≠ l + 1) (h2 : l ≠ l' + 1)
    (i : Fin 3) :
    ∫ n, (n i : ℂ) * polyFun p (WithLp.toLp 2 n) * conj (polyFun q (WithLp.toLp 2 n))
      ∂sphereMeasure 3 = 0 := by
  obtain ⟨q₁, q₂, hq₁, hq₂, h0, he⟩ := exists_isSolidHarmonic_coord_mul hp i
  have e : ∀ᵐ n ∂sphereMeasure 3,
      (n i : ℂ) * polyFun p (WithLp.toLp 2 n) * conj (polyFun q (WithLp.toLp 2 n))
        = conj (polyFun q (WithLp.toLp 2 n)) * polyFun q₁ (WithLp.toLp 2 n)
          + conj (polyFun q (WithLp.toLp 2 n)) * polyFun q₂ (WithLp.toLp 2 n) := by
    filter_upwards [ae_norm_toLp] with n hn
    have h := congrArg (MvPolynomial.eval fun j => (((WithLp.toLp 2 n) j : ℝ) : ℂ)) he
    rw [map_add, map_mul, map_mul, MvPolynomial.eval_X] at h
    have hr : MvPolynomial.eval (fun j => (((WithLp.toLp 2 n) j : ℝ) : ℂ)) radiusSqPoly = 1 := by
      have h' := polyFun_radiusSqPoly (WithLp.toLp 2 n)
      rw [hn, one_pow, Complex.ofReal_one] at h'
      exact h'
    rw [hr, one_mul] at h
    change (n i : ℂ) * polyFun p (WithLp.toLp 2 n)
      = polyFun q₁ (WithLp.toLp 2 n) + polyFun q₂ (WithLp.toLp 2 n) at h
    rw [h]
    ring
  rw [integral_congr_ae e, integral_add (integrable_sphere_conj_mul q q₁)
    (integrable_sphere_conj_mul q q₂), integral_sphere_conj_mul_eq_zero hq hq₁ h1, zero_add]
  rcases Nat.eq_zero_or_pos l with hl | hl
  · simp [h0 hl, polyFun]
  · exact integral_sphere_conj_mul_eq_zero hq hq₂ (by omega)

end PhysicsMath.Mathematics

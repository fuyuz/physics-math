module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.Mathematics.BesselOne
public import PhysicsMath.Optics.Diffraction.Apertures

/-!
# The round opening: Airy's pattern

A round opening of radius `a` in a plane wave has far away the amplitude proportional to
`∫_disc e^{-iq·y} dy = a² ∫₀^{2π} cos² θ cos (ua sin θ) dθ = 2πa² J₁(u)/u` with `u = a|q|`, where
`|q| = k sin θ` is the transverse wave number. The pattern has no zero for `u ≤ 3.8` and a zero
between `3.8` and `3.9`: the first dark ring lies at `sin θ = c λ/(2a)` with `1.20 < c < 1.25`.
This is the limit of the resolving power of a telescope.

## Physical assumptions
Those of `Apertures.lean`.

## Main results
- `openingPattern_disc`: **Airy's pattern**
- `exists_first_dark_ring`: **the first dark ring** at `sin θ = c λ/(2a)`, `1.20 < c < 1.25`

## Not covered
The value `c = 1.2197`, and the higher rings.

## References
- M. Born, E. Wolf, *Principles of Optics*
-/

@[expose] public section

open Complex PhysicsMath.Mathematics MeasureTheory Set
open scoped Real Matrix

namespace PhysicsMath.Optics.Diffraction

/-- The round opening of radius `a` about the origin. -/
def discOpening (a : ℝ) : Set (Fin 2 → ℝ) :=
  {y | radius y ≤ a}

theorem measurableSet_discOpening (a : ℝ) : MeasurableSet (discOpening a) :=
  (isClosed_le (by fun_prop : Continuous fun y : Fin 2 → ℝ => radius y)
    continuous_const).measurableSet

theorem isBounded_discOpening (a : ℝ) : Bornology.IsBounded (discOpening a) := by
  refine isBounded_iff_forall_norm_le.2 ⟨a, fun y (hy : radius y ≤ a) => ?_⟩
  refine le_trans ?_ hy
  refine (pi_norm_le_iff_of_nonneg (radius_nonneg y)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun i => y i ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- **Rotating** the wave vector to the first axis does not change the pattern of the disc. -/
private theorem openingPattern_disc_rotate (a : ℝ) (q : Fin 2 → ℝ) :
    openingPattern (discOpening a) q = openingPattern (discOpening a) ![radius q, 0] := by
  rcases eq_or_ne q 0 with rfl | hq
  · have h : (![radius (0 : Fin 2 → ℝ), 0] : Fin 2 → ℝ) = 0 := by
      rw [radius_eq_zero.2 rfl]
      funext i
      fin_cases i <;> rfl
    rw [h]
  have hr := radius_pos hq
  set c := q 0 / radius q with hc
  set d := q 1 / radius q with hd
  have hcd : c ^ 2 + d ^ 2 = 1 := by
    have h := radius_sq q
    rw [radiusSq, Fin.sum_univ_two] at h
    rw [hc, hd, div_pow, div_pow, ← add_div, ← h, div_self (pow_ne_zero 2 hr.ne')]
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![c, d; -d, c] with hM
  have hdet : M.det = 1 := by
    rw [hM, Matrix.det_fin_two_of]
    linear_combination hcd
  have hmp : MeasurePreserving (Matrix.toLin' M) volume volume := by
    refine ⟨(Matrix.toLin' M).continuous_of_finiteDimensional.measurable, ?_⟩
    have h := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := M) (by rw [hdet]; exact one_ne_zero)
    rw [hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at h
    exact h
  have hemb : MeasurableEmbedding (Matrix.toLin' M) := by
    have hinj : Function.Injective (Matrix.toLin' M) := by
      rw [Matrix.toLin'_apply']
      exact Matrix.mulVec_injective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det M).2 (by rw [hdet]; exact isUnit_one))
    exact (Matrix.toLin' M).continuous_of_finiteDimensional.measurableEmbedding hinj
  have happ : ∀ y : Fin 2 → ℝ, Matrix.toLin' M y = ![c * y 0 + d * y 1, -d * y 0 + c * y 1] := by
    intro y
    funext i
    fin_cases i <;> simp [hM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hrad : ∀ y : Fin 2 → ℝ, radius (Matrix.toLin' M y) = radius y := by
    intro y
    rw [radius, radius]
    congr 1
    simp only [radiusSq, happ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination (y 0 ^ 2 + y 1 ^ 2) * hcd
  have hdot : ∀ y : Fin 2 → ℝ, ![radius q, 0] ⬝ᵥ Matrix.toLin' M y = q ⬝ᵥ y := by
    intro y
    rw [happ, dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul,
      add_zero, hc, hd]
    field_simp
  rw [openingPattern, openingPattern, ← integral_indicator (measurableSet_discOpening a),
    ← integral_indicator (measurableSet_discOpening a), eq_comm, ← hmp.integral_comp hemb]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hmem : Matrix.toLin' M y ∈ discOpening a ↔ y ∈ discOpening a := by
    simp only [discOpening, mem_ofPred_eq, hrad]
  by_cases hy : y ∈ discOpening a
  · simp only [indicator_of_mem (hmem.2 hy), indicator_of_mem hy, hdot]
  · simp only [indicator_of_notMem (mt hmem.1 hy), indicator_of_notMem hy]

/-- `∫_{-π/2}^{π/2} 2a² cos² θ e^{-iκa sin θ} dθ = a² ∫₀^{2π} cos² θ cos (κa sin θ) dθ`. -/
private theorem integral_cos_sq_mul_exp (a κ : ℝ) :
    ∫ θ in -(π / 2)..π / 2, ((2 * a ^ 2 : ℝ) : ℂ) * ((Real.cos θ ^ 2 : ℝ) : ℂ)
        * exp (-(I * (κ * (a * Real.sin θ) : ℝ)))
      = (a ^ 2 * cosSqIntegral (κ * a) : ℝ) := by
  set F : ℝ → ℝ := fun θ => Real.cos θ ^ 2 * Real.cos (κ * a * Real.sin θ) with hF
  set G : ℝ → ℝ := fun θ => Real.cos θ ^ 2 * Real.sin (κ * a * Real.sin θ) with hG
  have hFc : Continuous F := by fun_prop
  have hGc : Continuous G := by fun_prop
  have h1 : ∀ θ : ℝ, ((2 * a ^ 2 : ℝ) : ℂ) * ((Real.cos θ ^ 2 : ℝ) : ℂ)
        * exp (-(I * (κ * (a * Real.sin θ) : ℝ)))
      = ((2 * a ^ 2 : ℝ) : ℂ) * (F θ : ℝ) - ((2 * a ^ 2 : ℝ) : ℂ) * I * (G θ : ℝ) := by
    intro θ
    have e : -(I * (κ * (a * Real.sin θ) : ℝ)) = ((-(κ * a * Real.sin θ) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [e, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, hF, hG]
    push_cast
    ring
  -- the odd part vanishes
  have hodd : ∫ θ in -(π / 2)..π / 2, G θ = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -(π / 2)) (b := π / 2) G
    have e : (fun θ => G (-θ)) = fun θ => -G θ := by
      funext θ
      simp only [hG, Real.cos_neg, Real.sin_neg, mul_neg]
    rw [e, neg_neg, intervalIntegral.integral_neg] at h
    linarith
  -- the even part is half the integral over a period
  have heven : ∫ θ in (0 : ℝ)..2 * π, F θ = 2 * ∫ θ in -(π / 2)..π / 2, F θ := by
    have hp : Function.Periodic F (2 * π) := by
      intro θ
      simp only [hF, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have h := hp.intervalIntegral_add_eq 0 (-(π / 2))
    rw [zero_add] at h
    have h2 : ∫ θ in π / 2..-(π / 2) + 2 * π, F θ = ∫ θ in -(π / 2)..π / 2, F θ := by
      have h3 := intervalIntegral.integral_comp_sub_left (a := -(π / 2)) (b := π / 2) F π
      have e : (fun θ => F (π - θ)) = F := by
        funext θ
        simp only [hF, Real.cos_pi_sub, Real.sin_pi_sub, neg_sq]
      rw [e, sub_neg_eq_add] at h3
      rw [h3]
      congr 1 <;> ring
    rw [h, ← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
      (hFc.intervalIntegrable _ _) (hFc.intervalIntegrable _ _), h2, two_mul]
  simp only [h1]
  have hi : ∀ H : ℝ → ℝ, Continuous H → ∀ z : ℂ,
      IntervalIntegrable (fun θ => z * (H θ : ℂ)) volume (-(π / 2)) (π / 2) :=
    fun H hH z => (continuous_const.mul (continuous_ofReal.comp hH)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hi F hFc _) (hi G hGc _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hodd, ofReal_zero,
    mul_zero, sub_zero]
  have e : cosSqIntegral (κ * a) = ∫ θ in (0 : ℝ)..2 * π, F θ := rfl
  rw [e, heven]
  push_cast
  ring

/-- The pattern of the disc for a wave vector along the first axis. -/
private theorem openingPattern_disc_axis {a : ℝ} (ha : 0 ≤ a) (κ : ℝ) :
    openingPattern (discOpening a) ![κ, 0] = (a ^ 2 * cosSqIntegral (κ * a) : ℝ) := by
  set g : ℝ → ℂ := fun x => exp (-(I * (κ * x : ℝ))) with hg
  have hgc : Continuous g := by fun_prop
  set S : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ a ^ 2} with hS
  have hSm : MeasurableSet S :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have h1 : openingPattern (discOpening a) ![κ, 0]
      = ∫ p : ℝ × ℝ, S.indicator (fun p => g p.1) p := by
    rw [openingPattern, ← integral_indicator (measurableSet_discOpening a),
      ← ((volume_preserving_finTwoArrow ℝ).symm).integral_comp
        (MeasurableEquiv.measurableEmbedding _)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have hy : (MeasurableEquiv.finTwoArrow (α := ℝ)).symm p = ![p.1, p.2] := by
      funext i
      fin_cases i <;> rfl
    have hmem : ![p.1, p.2] ∈ discOpening a ↔ p ∈ S := by
      simp only [discOpening, hS, mem_ofPred_eq, radius, radiusSq, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact Real.sqrt_le_left ha
    simp only [hy]
    by_cases hp : p ∈ S
    · rw [indicator_of_mem (hmem.2 hp), indicator_of_mem hp]
      simp [hg, dotProduct, Fin.sum_univ_two]
    · rw [indicator_of_notMem (mt hmem.1 hp), indicator_of_notMem hp]
  have hint : Integrable (S.indicator fun p : ℝ × ℝ => g p.1) (volume.prod volume) := by
    rw [integrable_indicator_iff hSm]
    have hsub : S ⊆ Icc (-a) a ×ˢ Icc (-a) a := by
      intro p (hp : p.1 ^ 2 + p.2 ^ 2 ≤ a ^ 2)
      exact ⟨abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) ha),
        abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) ha)⟩
    exact ((hgc.comp continuous_fst).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  have h2 : ∀ x : ℝ, ∫ y : ℝ, S.indicator (fun p => g p.1) (x, y)
      = (Icc (-a) a).indicator (fun x => (2 * √(a ^ 2 - x ^ 2)) • g x) x := by
    intro x
    by_cases hx : x ∈ Icc (-a) a
    · have hx2 : 0 ≤ a ^ 2 - x ^ 2 := by
        have := sq_le_sq' hx.1 hx.2
        linarith
      have e : (fun y => S.indicator (fun p : ℝ × ℝ => g p.1) (x, y))
          = (Icc (-√(a ^ 2 - x ^ 2)) √(a ^ 2 - x ^ 2)).indicator fun _ => g x := by
        funext y
        have hmem : (x, y) ∈ S ↔ y ∈ Icc (-√(a ^ 2 - x ^ 2)) √(a ^ 2 - x ^ 2) := by
          rw [mem_Icc, ← Real.sq_le hx2, hS, mem_ofPred_eq]
          exact ⟨fun h => by linarith, fun h => by linarith⟩
        by_cases hy : (x, y) ∈ S
        · rw [indicator_of_mem hy, indicator_of_mem (hmem.1 hy)]
        · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.2 hy)]
      rw [e, indicator_of_mem hx, integral_indicator_const _ measurableSet_Icc,
        Real.volume_real_Icc_of_le (by linarith [Real.sqrt_nonneg (a ^ 2 - x ^ 2)])]
      congr 1
      ring
    · have e : ∀ y, (x, y) ∉ S := by
        intro y (hy : x ^ 2 + y ^ 2 ≤ a ^ 2)
        exact hx (abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) ha))
      simp [indicator_of_notMem (e _), indicator_of_notMem hx]
  rw [h1, Measure.volume_eq_prod, integral_prod _ hint]
  simp only [h2]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
  -- substitute `x = a sin θ`
  have hsub := intervalIntegral.integral_deriv_smul_comp' (a := -(π / 2)) (b := π / 2)
    (f := fun θ => a * Real.sin θ) (f' := fun θ => a * Real.cos θ)
    (g := fun x => (2 * √(a ^ 2 - x ^ 2)) • g x)
    (fun θ _ => (Real.hasDerivAt_sin θ).const_mul a) (by fun_prop) (by fun_prop)
  simp only [Real.sin_neg, Real.sin_pi_div_two, mul_one, mul_neg] at hsub
  rw [← hsub]
  have h3 : ∫ θ in -(π / 2)..π / 2, (a * Real.cos θ)
        • ((fun x => (2 * √(a ^ 2 - x ^ 2)) • g x) ∘ fun θ => a * Real.sin θ) θ
      = ∫ θ in -(π / 2)..π / 2,
          ((2 * a ^ 2 : ℝ) : ℂ) * ((Real.cos θ ^ 2 : ℝ) : ℂ) * g (a * Real.sin θ) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
    have hs : √(a ^ 2 - (a * Real.sin θ) ^ 2) = a * Real.cos θ := by
      rw [show a ^ 2 - (a * Real.sin θ) ^ 2 = (a * Real.cos θ) ^ 2 by
        rw [mul_pow, mul_pow, Real.cos_sq']
        ring, Real.sqrt_sq (mul_nonneg ha hc)]
    simp only [Function.comp_apply, hs, real_smul]
    push_cast
    ring
  rw [h3, integral_cos_sq_mul_exp]

/-- **Airy's pattern**: `∫_disc e^{-iq·y} dy = a² ∫₀^{2π} cos² θ cos (ua sin θ) dθ`, which is
`2πa² J₁(u)/u`, `u = a|q|`. -/
theorem openingPattern_disc {a : ℝ} (ha : 0 ≤ a) (q : Fin 2 → ℝ) :
    openingPattern (discOpening a) q = (a ^ 2 * cosSqIntegral (radius q * a) : ℝ) := by
  rw [openingPattern_disc_rotate, openingPattern_disc_axis ha]

/-- For `u = a|q| ≠ 0` Airy's pattern is `2πa² J₁(u)/u`. -/
theorem openingPattern_disc_besselOne {a : ℝ} (ha : 0 < a) {q : Fin 2 → ℝ} (hq : q ≠ 0) :
    openingPattern (discOpening a) q
      = (2 * π * a ^ 2 * (besselOne (radius q * a) / (radius q * a)) : ℝ) := by
  have h : radius q * a ≠ 0 := (mul_pos (radius_pos hq) ha).ne'
  rw [openingPattern_disc ha.le]
  congr 1
  rw [mul_right_comm, mul_div_assoc', two_pi_mul_besselOne]
  have hr := (radius_pos hq).ne'
  have ha' := ha.ne'
  field_simp

/-! ### The first dark ring -/

/-- **The first dark ring** (Airy). In light of wavelength `l` there is a number `c` with
`1.20 < c < 1.25` such that the pattern of the round opening of radius `a` does not vanish on the
directions with `sin θ < c l/(2a)` and vanishes at `sin θ = c l/(2a)`. -/
theorem exists_first_dark_ring {a l : ℝ} (ha : 0 < a) (hl : 0 < l) :
    ∃ c ∈ Ioo (1.20 : ℝ) 1.25,
      (∀ q : Fin 2 → ℝ, radius q < 2 * π / l * (c * l / (2 * a)) →
        openingPattern (discOpening a) q ≠ 0) ∧
      ∀ q : Fin 2 → ℝ, radius q = 2 * π / l * (c * l / (2 * a)) →
        openingPattern (discOpening a) q = 0 := by
  -- the first zero
  set Z : Set ℝ := Icc 3.8 3.9 ∩ cosSqIntegral ⁻¹' {0} with hZ
  have hZc : IsCompact Z :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage continuous_cosSqIntegral)
  have hZne : Z.Nonempty := by
    obtain ⟨u, hu, h0⟩ := exists_cosSqIntegral_eq_zero
    exact ⟨u, Ioo_subset_Icc_self hu, h0⟩
  obtain ⟨u, ⟨hu, h0⟩, hmin⟩ := hZc.exists_isLeast hZne
  have h0' : cosSqIntegral u = 0 := h0
  have hpos : ∀ v, 0 ≤ v → v < u → cosSqIntegral v ≠ 0 := by
    intro v hv hvu h
    rcases le_or_gt v 3.8 with h38 | h38
    · exact (cosSqIntegral_pos hv h38).ne' h
    · exact hvu.not_ge (hmin ⟨⟨h38.le, hvu.le.trans hu.2⟩, h⟩)
  have h38 : 3.8 < u := by
    refine lt_of_le_of_ne hu.1 fun h => ?_
    exact (cosSqIntegral_pos (by norm_num) le_rfl).ne' (h ▸ h0')
  have h39 : u < 3.9 :=
    lt_of_le_of_ne hu.2 fun h => cosSqIntegral_neg.ne (h ▸ h0')
  have e : ∀ c : ℝ, 2 * π / l * (c * l / (2 * a)) = π * c / a := by
    intro c
    field_simp
  refine ⟨u / π, ⟨?_, ?_⟩, fun q hq => ?_, fun q hq => ?_⟩
  · rw [lt_div_iff₀ Real.pi_pos]
    nlinarith [Real.pi_lt_d2]
  · rw [div_lt_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_d2]
  · rw [e, mul_div_cancel₀ u Real.pi_ne_zero, lt_div_iff₀ ha] at hq
    rw [openingPattern_disc ha.le, ne_eq, ofReal_eq_zero, mul_eq_zero, not_or]
    exact ⟨pow_ne_zero 2 ha.ne', hpos _ (mul_nonneg (radius_nonneg q) ha.le) hq⟩
  · rw [e, mul_div_cancel₀ u Real.pi_ne_zero] at hq
    rw [openingPattern_disc ha.le, hq, div_mul_cancel₀ u ha.ne', h0', mul_zero, ofReal_zero]

end PhysicsMath.Optics.Diffraction

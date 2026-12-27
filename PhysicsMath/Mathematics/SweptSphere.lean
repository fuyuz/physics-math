module

public import PhysicsMath.Mathematics.SphereThree

/-!
# The region swept by a ball along a segment

Coordinates for the centres of the balls of radius `ε` that a point moving on a line runs into,
and the volume of the `ε`-neighbourhood of a segment. Pure mathematics; no physical assumption is
used.

## Main results
- `lintegral_sweep_le`: the change of variables `c = y + s w - ε n`, with the Jacobian
  `ε² (w·n)₋`
- `volume_capsule_le`: the centres within `ε` of the segment `y + [0, ℓ] w` have volume at most
  `π ε² (|w| ℓ + 2 ε)`
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

namespace PhysicsMath.Mathematics

theorem lintegral_comp_mul_add {f : ℝ → ℝ≥0∞} (hf : Measurable f) {r : ℝ} (hr : r ≠ 0) (q : ℝ) :
    ∫⁻ s, f (s * r + q) = ENNReal.ofReal |r⁻¹| * ∫⁻ h, f h := by
  have hf' : Measurable fun x => f (x + q) := hf.comp (measurable_add_const q)
  rw [← lintegral_map hf' (measurable_mul_const r), Real.map_volume_mul_right hr,
    lintegral_smul_measure, smul_eq_mul, lintegral_add_right_eq_self f q]

theorem lintegral_comp_mul_plane {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) {a : ℝ} (ha : a ≠ 0) :
    ∫⁻ q : ℝ × ℝ, F (q.1 * a, q.2 * a) = ENNReal.ofReal (a ^ 2)⁻¹ * ∫⁻ q, F q := by
  have h1 : ∀ x, ∫⁻ y, F (x * a, y * a) = ENNReal.ofReal |a⁻¹| * ∫⁻ y, F (x * a, y) := by
    intro x
    simpa using lintegral_comp_mul_add (f := fun y => F (x * a, y))
      (hF.comp measurable_prodMk_left) ha 0
  have h2 : Measurable fun x => ∫⁻ y, F (x, y) := hF.lintegral_prod_right'
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
    lintegral_prod (fun q : ℝ × ℝ => F (q.1 * a, q.2 * a)) (hF.comp
      (by fun_prop : Measurable fun q : ℝ × ℝ => (q.1 * a, q.2 * a))).aemeasurable,
    lintegral_prod F hF.aemeasurable]
  rw [lintegral_congr h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h3 := lintegral_comp_mul_add h2 ha 0
  simp only [add_zero] at h3
  rw [h3, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, ← mul_inv, ← sq,
    abs_of_nonneg (inv_nonneg.2 (sq_nonneg a))]

private theorem lintegral_sweep_axis_le {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) {g : Space3 → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ n, ENNReal.ofReal (ε ^ 2 * -(![0, 0, r] ⬝ᵥ n))
        * g (s • ![0, 0, r] - ε • n) ∂sphereMeasure 3 ≤ ∫⁻ c, g c := by
  set K : ℝ × ℝ → ℝ≥0∞ := fun q => ∫⁻ s in Ioi (0 : ℝ),
    g ![q.1 * -ε, q.2 * -ε, s * r + ε * √(1 - q.1 ^ 2 - q.2 ^ 2)] with hKdef
  have hgv : Measurable fun p : ℝ × ℝ × ℝ => g ![p.1, p.2.1, p.2.2] := hg.comp measurable_vec3
  have hK : Measurable K := by
    have : Measurable fun p : (ℝ × ℝ) × ℝ =>
        g ![p.1.1 * -ε, p.1.2 * -ε, p.2 * r + ε * √(1 - p.1.1 ^ 2 - p.1.2 ^ 2)] :=
      hgv.comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ =>
        (p.1.1 * -ε, p.1.2 * -ε, p.2 * r + ε * √(1 - p.1.1 ^ 2 - p.1.2 ^ 2)))
    exact this.lintegral_prod_right'
  have hdot : ∀ n : Space3, ![0, 0, r] ⬝ᵥ n = r * n 2 := fun n => by
    simp [dotProduct, Fin.sum_univ_three]
  have hm : Measurable fun p : ℝ × Space3 => ENNReal.ofReal (ε ^ 2 * -(![0, 0, r] ⬝ᵥ p.2))
      * g (p.1 • ![0, 0, r] - ε • p.2) := by
    refine Measurable.mul ?_ (hg.comp (by fun_prop))
    simp only [hdot]
    fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have h1 : ∫⁻ n, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (ε ^ 2 * -(![0, 0, r] ⬝ᵥ n))
        * g (s • ![0, 0, r] - ε • n) ∂volume ∂sphereMeasure 3
      = ENNReal.ofReal (ε ^ 2 * r)
        * ∫⁻ n, ENNReal.ofReal (-n 2) * K (n 0, n 1) ∂sphereMeasure 3 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    have hgn : Measurable fun s : ℝ => g (s • ![0, 0, r] - ε • n) := hg.comp (by fun_prop)
    rw [lintegral_const_mul _ hgn, hdot, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    by_cases h2 : n 2 ≤ 0
    · have hsq : √(1 - n 0 ^ 2 - n 1 ^ 2) = -n 2 := by
        have : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
          rw [← hn]
          simp [dotProduct, Fin.sum_univ_three, sq]
        rw [show 1 - n 0 ^ 2 - n 1 ^ 2 = (-n 2) ^ 2 by linear_combination -this,
          sqrt_sq (by linarith)]
      congr 1
      · congr 1
        ring
      · refine lintegral_congr fun s => congrArg g ?_
        dsimp only
        rw [hsq]
        funext i
        fin_cases i <;> simp <;> ring
    · have h3 : 0 ≤ r * n 2 := mul_nonneg hr.le (le_of_not_ge h2)
      have e1 : ε ^ 2 * r * -n 2 ≤ 0 := by
        have := mul_nonneg (sq_nonneg ε) h3
        linear_combination this
      have e2 : ε ^ 2 * -(r * n 2) ≤ 0 := by linear_combination e1
      simp only [ENNReal.ofReal_of_nonpos e1, ENNReal.ofReal_of_nonpos e2, zero_mul]
  set J : ℝ × ℝ → ℝ≥0∞ := fun q => ∫⁻ h, g ![q.1, q.2, h] with hJdef
  have hJ : Measurable J := by
    have : Measurable fun p : (ℝ × ℝ) × ℝ => g ![p.1.1, p.1.2, p.2] :=
      hgv.comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2))
    exact this.lintegral_prod_right'
  have hKJ : ∀ q, K q ≤ ENNReal.ofReal r⁻¹ * J (q.1 * -ε, q.2 * -ε) := by
    intro q
    have hf : Measurable fun h => g ![q.1 * -ε, q.2 * -ε, h] :=
      hgv.comp (by fun_prop : Measurable fun h : ℝ => (q.1 * -ε, q.2 * -ε, h))
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    rw [lintegral_comp_mul_add hf hr.ne', abs_of_pos (inv_pos.2 hr)]
  have h2 : ∫⁻ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}, K q
      ≤ ENNReal.ofReal r⁻¹ * (ENNReal.ofReal (ε ^ 2)⁻¹ * ∫⁻ q, J q) := by
    refine (setLIntegral_le_lintegral _ _).trans ((lintegral_mono hKJ).trans_eq ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_comp_mul_plane hJ (neg_ne_zero.2 hε.ne'), neg_sq]
  have h3 : ∫⁻ q, J q = ∫⁻ c, g c := by
    rw [lintegral_space3 hg, lintegral_lintegral_swap]
    exact (hgv.comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ =>
      (p.1.1, p.1.2, p.2))).aemeasurable
  rw [h1, lintegral_sphereMeasure_lower hK]
  refine (mul_le_mul_right h2 _).trans_eq ?_
  rw [h3, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  have : ε ^ 2 * r * r⁻¹ * (ε ^ 2)⁻¹ = 1 := by
    field_simp
  rw [this, ENNReal.ofReal_one, one_mul]

/-- **The change of variables of one collision.** A point starts at `y` with the velocity `w` and
hits the ball with the centre `c` at the time `s`, at the point `y + s w = c + ε n`. The map
`(s, n) ↦ c` has the Jacobian `ε² (w·n)₋` and is injective on the normals with `w·n < 0`, so the
integral over the times and normals is at most the integral over the centres. -/
theorem lintegral_sweep_le {w : Space3} (hw : w ≠ 0) {ε : ℝ} (hε : 0 < ε) (y : Space3)
    {g : Space3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ n, ENNReal.ofReal (ε ^ 2 * -(w ⬝ᵥ n))
        * g (y + s • w - ε • n) ∂sphereMeasure 3 ≤ ∫⁻ c, g c := by
  obtain ⟨L, hL⟩ := exists_isometryMap_eq_axis w
  set M := L.symm with hM
  have hw' : w = isometryMap M ![0, 0, radius w] := by
    rw [← hL, hM, isometryMap_symm_apply]
  set g' : Space3 → ℝ≥0∞ := fun x => g (y + isometryMap M x) with hg'
  have hg'm : Measurable g' :=
    hg.comp ((measurable_isometryMap M).const_add y)
  have h1 : ∀ s : ℝ, ∫⁻ n, ENNReal.ofReal (ε ^ 2 * -(w ⬝ᵥ n)) * g (y + s • w - ε • n)
        ∂sphereMeasure 3
      = ∫⁻ n, ENNReal.ofReal (ε ^ 2 * -(![0, 0, radius w] ⬝ᵥ n))
        * g' (s • ![0, 0, radius w] - ε • n) ∂sphereMeasure 3 := by
    intro s
    have hF : Measurable fun n : Space3 =>
        ENNReal.ofReal (ε ^ 2 * -(w ⬝ᵥ n)) * g (y + s • w - ε • n) := by
      refine Measurable.mul ?_ (hg.comp (by fun_prop))
      unfold dotProduct
      fun_prop
    rw [← lintegral_sphereMeasure_isometryMap M hF]
    refine lintegral_congr fun n => ?_
    have e1 : w ⬝ᵥ isometryMap M n = ![0, 0, radius w] ⬝ᵥ n := by
      conv_lhs => rw [hw']
      rw [dotProduct_isometryMap]
    have e2 : y + s • w - ε • isometryMap M n
        = y + isometryMap M (s • ![0, 0, radius w] - ε • n) := by
      rw [isometryMap_sub, isometryMap_smul, isometryMap_smul, ← hw', add_sub_assoc]
    rw [e1, e2]
  have h2 : ∫⁻ c, g' c = ∫⁻ c, g c := by
    have hgy : Measurable fun x => g (y + x) := hg.comp (measurable_const_add y)
    rw [hg', (measurePreserving_isometryMap M).lintegral_comp hgy, lintegral_add_left_eq_self]
  simp_rw [h1]
  exact (lintegral_sweep_axis_le (radius_pos hw) hε hg'm).trans_eq h2

/-- The centres of the balls of radius `ε` that meet the segment `y + [0, ℓ] w`. -/
def capsule (ε ℓ : ℝ) (y w : Space3) : Set Space3 :=
  {c | ∃ τ ∈ Icc 0 ℓ, radiusSq (c - (y + τ • w)) ≤ ε ^ 2}

theorem volume_disk_le {ε : ℝ} (hε : 0 ≤ ε) :
    volume {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ ε ^ 2} ≤ ENNReal.ofReal (π * ε ^ 2) := by
  have hD : MeasurableSet {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ ε ^ 2} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [← lintegral_indicator_one hD, lintegral_plane (measurable_one.indicator hD)]
  have h : ∀ r ∈ Ioi (0 : ℝ), ∫⁻ φ in Ioo (-π) π, ENNReal.ofReal r *
        {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ ε ^ 2}.indicator 1 (r * cos φ, r * sin φ)
      = (Iic ε).indicator (fun r => ENNReal.ofReal r * ENNReal.ofReal (2 * π)) r := by
    intro r hr
    have hr0 : 0 < r := hr
    have hiff : ∀ φ, (r * cos φ, r * sin φ) ∈ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ ε ^ 2}
        ↔ r ≤ ε := by
      intro φ
      have : (r * cos φ) ^ 2 + (r * sin φ) ^ 2 = r ^ 2 := by
        linear_combination r ^ 2 * cos_sq_add_sin_sq φ
      rw [mem_ofPred_eq, this]
      exact pow_le_pow_iff_left₀ hr0.le hε two_ne_zero
    by_cases h : r ≤ ε
    · rw [indicator_of_mem (show r ∈ Iic ε from h)]
      simp only [indicator_of_mem ((hiff _).2 h), Pi.one_apply, mul_one, lintegral_const,
        Measure.restrict_apply_univ, volume_Ioo]
      congr 2
      ring
    · rw [indicator_of_notMem (show r ∉ Iic ε from h)]
      simp [indicator_of_notMem (mt (hiff _).1 h)]
  rw [setLIntegral_congr_fun measurableSet_Ioi h, setLIntegral_indicator measurableSet_Iic,
    Iic_inter_Ioi, lintegral_mul_const _ (by fun_prop)]
  have hint : ∫⁻ r in Ioc (0 : ℝ) ε, ENNReal.ofReal r = ENNReal.ofReal (ε ^ 2 / 2) := by
    have hi : IntegrableOn (fun x : ℝ => x) (Ioc 0 ε) := continuous_id.integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => le_of_lt hx.1),
      ← intervalIntegral.integral_of_le hε, integral_id]
    norm_num
  rw [hint, ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (congrArg _ (by ring))

theorem volume_capsule_le {ε ℓ : ℝ} (hε : 0 ≤ ε) (y w : Space3) :
    volume (capsule ε ℓ y w) ≤ ENNReal.ofReal (π * ε ^ 2 * (radius w * ℓ + 2 * ε)) := by
  obtain ⟨L, hL⟩ := exists_isometryMap_eq_axis w
  set D := {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ ε ^ 2} with hDdef
  set I := Icc (-ε) (radius w * ℓ + ε) with hI
  set Z : Set Space3 := {x | (x 0, x 1) ∈ D ∧ x 2 ∈ I} with hZdef
  have hD : MeasurableSet D := measurableSet_le (by fun_prop) measurable_const
  have hZ : MeasurableSet Z :=
    (hD.preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))).inter
      (measurableSet_Icc.preimage (measurable_pi_apply 2))
  have hsub : capsule ε ℓ y w ⊆ (fun c => isometryMap L (-y + c)) ⁻¹' Z := by
    rintro c ⟨τ, hτ, h⟩
    set x := isometryMap L (-y + c) with hx
    have h' : radiusSq (x - τ • ![0, 0, radius w]) ≤ ε ^ 2 := by
      have : x - τ • ![0, 0, radius w] = isometryMap L (c - (y + τ • w)) := by
        rw [hx, ← hL, ← isometryMap_smul, ← isometryMap_sub]
        congr 1
        abel
      rwa [this, radiusSq_isometryMap]
    have h3 : x 0 ^ 2 + x 1 ^ 2 + (x 2 - τ * radius w) ^ 2 ≤ ε ^ 2 := by
      simpa [radiusSq, Fin.sum_univ_three] using h'
    have h4 : |x 2 - τ * radius w| ≤ ε :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]) hε
    rw [abs_le] at h4
    have h5 : τ * radius w ≤ radius w * ℓ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hτ.2 (radius_nonneg w)
    have h6 : 0 ≤ τ * radius w := mul_nonneg hτ.1 (radius_nonneg w)
    refine ⟨show x 0 ^ 2 + x 1 ^ 2 ≤ ε ^ 2 by nlinarith [sq_nonneg (x 2 - τ * radius w)], ?_, ?_⟩
    · linarith [h4.1]
    · linarith [h4.2]
  have hmp : MeasurePreserving (fun c => isometryMap L (-y + c)) :=
    (measurePreserving_isometryMap L).comp (measurePreserving_add_left volume (-y))
  refine (measure_mono hsub).trans ?_
  rw [hmp.measure_preimage hZ.nullMeasurableSet, ← lintegral_indicator_one hZ,
    lintegral_space3 (measurable_one.indicator hZ)]
  have h : ∀ h : ℝ, ∫⁻ q : ℝ × ℝ, Z.indicator 1 ![q.1, q.2, h]
      = I.indicator (fun _ => volume D) h := by
    intro h
    by_cases hh : h ∈ I
    · rw [indicator_of_mem hh, ← lintegral_indicator_one hD]
      refine lintegral_congr fun q => ?_
      by_cases hq : q ∈ D
      · rw [indicator_of_mem hq, indicator_of_mem]
        · rfl
        · exact ⟨hq, hh⟩
      · rw [indicator_of_notMem hq, indicator_of_notMem]
        exact fun h => hq (And.left h)
    · rw [indicator_of_notMem hh, ← lintegral_zero (μ := (volume : Measure (ℝ × ℝ)))]
      exact lintegral_congr fun q => indicator_of_notMem (fun h => hh (And.right h)) _
  rw [lintegral_congr h, lintegral_indicator_const measurableSet_Icc, volume_Icc,
    ENNReal.ofReal_mul (by positivity : 0 ≤ π * ε ^ 2),
    show radius w * ℓ + ε - -ε = radius w * ℓ + 2 * ε by ring]
  exact mul_le_mul_left (volume_disk_le hε) _

end PhysicsMath.Mathematics

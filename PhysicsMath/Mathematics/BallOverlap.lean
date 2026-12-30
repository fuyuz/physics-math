module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.SphereArchimedes
public import PhysicsMath.Mathematics.SphereThree

/-!
# The overlap of balls of `ℝ³`

The volume of the intersection of two balls of equal radius, the volume of a union of balls of
which no three have a common point, and the radius below which three balls cannot meet. Pure
mathematics; no physical assumption is used.

## Main definitions
- `ball3 c R`: the closed Euclidean ball in `Fin 3 → ℝ`
- `lensVolume R r`: `(4π/3) R³ (1 - 3r/(4R) + r³/(16R³))` for `r ≤ 2R`, zero beyond

## Main results
- `volume_ball3_inter`: the volume of the intersection of two balls
- `volume_ball3`: the volume of a ball
- `measureReal_biUnion_of_no_triple`: inclusion–exclusion without triple intersections
- `not_mem_three_balls`: three balls of radius `R' < 2R/√3` whose centres are `2R` apart have no
  common point
-/

@[expose] public section

open Real MeasureTheory Set Matrix
open scoped ENNReal

namespace PhysicsMath.Mathematics

/-- The closed Euclidean ball of radius `R` around `c`, for `R ≥ 0`. -/
def ball3 (c : Space3) (R : ℝ) : Set Space3 := {x | radiusSq (x - c) ≤ R ^ 2}

/-- The volume of the lens shared by two balls of radius `R` whose centres are `r` apart. -/
noncomputable def lensVolume (R r : ℝ) : ℝ :=
  if r ≤ 2 * R then 4 * π / 3 * R ^ 3 * (1 - 3 * r / (4 * R) + r ^ 3 / (16 * R ^ 3)) else 0

/-- Up to the distance `2R` the volume of the lens is `(π/12) (2R - r)² (4R + r)`. -/
theorem lensVolume_eq_mul {R r : ℝ} (hR : 0 < R) (h : r ≤ 2 * R) :
    lensVolume R r = π / 12 * ((2 * R - r) ^ 2 * (4 * R + r)) := by
  rw [lensVolume, ite_eq_left h]
  have := hR.ne'
  field_simp
  ring

theorem lensVolume_nonneg {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) : 0 ≤ lensVolume R r := by
  by_cases h : r ≤ 2 * R
  swap
  · rw [lensVolume, ite_eq_right h]
  rcases hR.eq_or_lt with rfl | hR0
  · simp [lensVolume]
  rw [lensVolume_eq_mul hR0 h]
  exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (by positivity))

theorem measurableSet_ball3 (c : Space3) (R : ℝ) : MeasurableSet (ball3 c R) := by
  refine (isClosed_le ?_ continuous_const).measurableSet
  unfold radiusSq
  fun_prop

/-- The area of the disk `x² + y² ≤ s`, which is empty for `s < 0`. -/
private theorem volume_disk_sq (s : ℝ) :
    volume {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ s} = ENNReal.ofReal (π * s) := by
  rcases lt_or_ge s 0 with hs | hs
  · have : {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ s} = ∅ :=
      eq_empty_of_forall_notMem fun q (hq : _ ≤ s) => by
        nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    rw [this, measure_empty, ENNReal.ofReal_of_nonpos]
    exact mul_nonpos_of_nonneg_of_nonpos pi_pos.le hs.le
  have h : Complex.measurableEquivRealProd ⁻¹' {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ s}
      = Metric.closedBall (0 : ℂ) (√s) := by
    ext z
    rw [mem_preimage, mem_closedBall_zero_iff, Complex.norm_def, sqrt_le_sqrt_iff hs,
      Complex.normSq_apply]
    simp only [mem_ofPred_eq, Complex.measurableEquivRealProd_apply, sq]
  have hm : MeasurableSet {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ s} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet, h,
    Complex.volume_closedBall, ← ENNReal.ofReal_pow (sqrt_nonneg _), sq_sqrt hs,
    ENNReal.ofReal_mul pi_pos.le, mul_comm, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]

/-- The intersection of two balls with centres on the third axis, sliced into disks. -/
private theorem volume_inter_axis (R r : ℝ) :
    volume (ball3 0 R ∩ ball3 ![0, 0, r] R)
      = ∫⁻ h, ENNReal.ofReal (π * min (R ^ 2 - h ^ 2) (R ^ 2 - (h - r) ^ 2)) := by
  have hm : MeasurableSet (ball3 0 R ∩ ball3 ![0, 0, r] R) :=
    (measurableSet_ball3 _ _).inter (measurableSet_ball3 _ _)
  rw [← lintegral_indicator_one hm, lintegral_space3 (measurable_one.indicator hm)]
  refine lintegral_congr fun h => ?_
  have hd : MeasurableSet
      {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ min (R ^ 2 - h ^ 2) (R ^ 2 - (h - r) ^ 2)} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [← volume_disk_sq, ← lintegral_indicator_one hd]
  refine lintegral_congr fun q => ?_
  have hmem : (![q.1, q.2, h] : Space3) ∈ ball3 0 R ∩ ball3 ![0, 0, r] R
      ↔ q ∈ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ min (R ^ 2 - h ^ 2) (R ^ 2 - (h - r) ^ 2)} := by
    simp only [ball3, mem_inter_iff, mem_ofPred_eq, radiusSq, Fin.sum_univ_three,
      Pi.sub_apply, Pi.zero_apply, sub_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, le_min_iff, le_sub_iff_add_le]
  classical
  rw [indicator_apply, indicator_apply]
  exact if_congr hmem rfl rfl

private theorem volume_inter_axis_value {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) :
    volume (ball3 0 R ∩ ball3 ![0, 0, r] R) = ENNReal.ofReal (lensVolume R r) := by
  set f : ℝ → ℝ := fun h => π * min (R ^ 2 - h ^ 2) (R ^ 2 - (h - r) ^ 2) with hf
  rw [volume_inter_axis]
  by_cases h2 : r ≤ 2 * R
  swap
  · rw [lensVolume, ite_eq_right h2, ENNReal.ofReal_zero]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun h => ?_)
    refine ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos pi_pos.le ?_)
    rcases le_total h (r / 2) with h3 | h3
    · exact (min_le_right _ _).trans (by nlinarith)
    · exact (min_le_left _ _).trans (by nlinarith)
  have hfc : Continuous f := by fun_prop
  have hsupp : (fun h => ENNReal.ofReal (f h))
      = (Icc (r - R) R).indicator fun h => ENNReal.ofReal (f h) := by
    refine (indicator_eq_self.2 fun h hh => ?_).symm
    have h3 : 0 < f h := ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hh)
    have h4 := pos_of_mul_pos_right h3 pi_pos.le
    rw [lt_min_iff] at h4
    have h5 := abs_le_of_sq_le_sq' (le_of_lt (sub_pos.1 h4.1)) hR
    have h6 := abs_le_of_sq_le_sq' (le_of_lt (sub_pos.1 h4.2)) hR
    exact ⟨by linarith [h6.1], h5.2⟩
  have hnonneg : ∀ h ∈ Icc (r - R) R, 0 ≤ f h := by
    intro h hh
    refine mul_nonneg pi_pos.le (le_min ?_ ?_)
    · nlinarith [hh.1, hh.2]
    · nlinarith [hh.1, hh.2]
  have hle : r - R ≤ R := by linarith
  change ∫⁻ h, ENNReal.ofReal (f h) = _
  rw [hsupp, lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
    (hfc.integrableOn_Icc) ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hnonneg)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    ← intervalIntegral.integral_add_adjacent_intervals (b := r / 2)
      (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)]
  congr 1
  have h1 : ∫ h in (r - R)..(r / 2), f h = ∫ h in (r - R)..(r / 2), π * (R ^ 2 - (h - r) ^ 2) := by
    refine intervalIntegral.integral_congr fun h hh => ?_
    rw [uIcc_of_le (by linarith : r - R ≤ r / 2)] at hh
    simp only [hf]
    rw [min_eq_right (by nlinarith [hh.2])]
  have h2' : ∫ h in (r / 2)..R, f h = ∫ h in (r / 2)..R, π * (R ^ 2 - h ^ 2) := by
    refine intervalIntegral.integral_congr fun h hh => ?_
    rw [uIcc_of_le (by linarith : r / 2 ≤ R)] at hh
    simp only [hf]
    rw [min_eq_left (by nlinarith [hh.1])]
  have hcap : ∀ a b : ℝ, ∫ h in a..b, π * (R ^ 2 - h ^ 2)
      = π * (R ^ 2 * (b - a) - (b ^ 3 - a ^ 3) / 3) := by
    intro a b
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, integral_pow, smul_eq_mul]
    push_cast
    ring
  rw [h1, h2', intervalIntegral.integral_comp_sub_right (fun h => π * (R ^ 2 - h ^ 2)), hcap,
    hcap, lensVolume, ite_eq_left h2]
  rcases hR.eq_or_lt with rfl | hR0
  · obtain rfl : r = 0 := by linarith
    ring
  have := hR0.ne'
  field_simp
  ring

/-- **The volume of the intersection of two balls** of radius `R` whose centres are `r` apart is
`(4π/3) R³ (1 - 3r/(4R) + r³/(16R³))` for `r ≤ 2R`, and zero beyond. -/
theorem volume_ball3_inter (c c' : Space3) {R : ℝ} (hR : 0 ≤ R) :
    volume (ball3 c R ∩ ball3 c' R) = ENNReal.ofReal (lensVolume R (radius (c' - c))) := by
  obtain ⟨L, hL⟩ := exists_isometryMap_eq_axis (c' - c)
  set r := radius (c' - c) with hr
  have hmp : MeasurePreserving (fun x => isometryMap L (x - c)) volume volume :=
    (measurePreserving_isometryMap L).comp (measurePreserving_sub_right volume c)
  have h : ball3 c R ∩ ball3 c' R
      = (fun x => isometryMap L (x - c)) ⁻¹' (ball3 0 R ∩ ball3 ![0, 0, r] R) := by
    ext x
    have h1 : isometryMap L (x - c) - ![0, 0, r] = isometryMap L (x - c') := by
      rw [← hL, ← isometryMap_sub, sub_sub_sub_cancel_right]
    simp only [ball3, mem_inter_iff, mem_preimage, mem_ofPred_eq, sub_zero, h1,
      radiusSq_isometryMap]
  rw [h, hmp.measure_preimage
    ((measurableSet_ball3 _ _).inter (measurableSet_ball3 _ _)).nullMeasurableSet,
    volume_inter_axis_value hR (radius_nonneg _)]

/-- The volume of a ball of radius `R ≥ 0`. -/
theorem volume_ball3 (c : Space3) {R : ℝ} (hR : 0 ≤ R) :
    volume (ball3 c R) = ENNReal.ofReal (4 * π / 3 * R ^ 3) := by
  have h := volume_ball3_inter c c hR
  rw [inter_self, sub_self, radius_zero, lensVolume, ite_eq_left (by linarith)] at h
  rw [h]
  congr 1
  ring

/-! ## Unions without triple intersections -/

/-- **Inclusion–exclusion** for sets of finite measure of which no three have a common point. -/
theorem measureReal_biUnion_of_no_triple {α ι : Type*} [MeasurableSpace α] [LinearOrder ι]
    {μ : Measure α} {B : ι → Set α} (hB : ∀ i, MeasurableSet (B i)) (hμ : ∀ i, μ (B i) ≠ ⊤)
    (s : Finset ι)
    (h3 : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i < j → j < k → ∀ x ∈ B i, x ∈ B j → x ∉ B k) :
    μ.real (⋃ i ∈ s, B i)
      = ∑ i ∈ s, μ.real (B i) - ∑ i ∈ s, ∑ j ∈ s with j < i, μ.real (B j ∩ B i) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hsub : s ⊆ insert a s := Finset.subset_insert _ _
    have hU : μ (⋃ i ∈ s, B i) ≠ ⊤ :=
      (measure_biUnion_lt_top s.finite_toSet fun i _ => (hμ i).lt_top).ne
    have hinter : μ.real (B a ∩ ⋃ i ∈ s, B i) = ∑ j ∈ s, μ.real (B j ∩ B a) := by
      have hfin : ∀ i ∈ s, μ (B a ∩ B i) ≠ ⊤ := fun i _ =>
        ne_top_of_le_ne_top (hμ a) (measure_mono inter_subset_left)
      rw [inter_iUnion₂, measureReal_biUnion_finset (h := hfin)]
      · exact Finset.sum_congr rfl fun j _ => by rw [inter_comm]
      · intro i hi j hj hij
        refine Set.disjoint_left.2 fun x hx hx' => ?_
        rcases hij.lt_or_gt with h | h
        · exact h3 i (hsub hi) j (hsub hj) a (Finset.mem_insert_self _ _) h (ha j hj)
            x hx.2 hx'.2 hx.1
        · exact h3 j (hsub hj) i (hsub hi) a (Finset.mem_insert_self _ _) h (ha i hi)
            x hx'.2 hx.2 hx.1
      · exact fun i _ => (hB a).inter (hB i)
    have hadd := measureReal_union_add_inter (μ := μ) (s := B a)
      (Finset.measurableSet_biUnion s fun i _ => hB i) (hμ a) hU
    have hfa : (insert a s).filter (· < a) = s := by
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl a), Finset.filter_true_of_mem ha]
    have hfi : ∀ i ∈ s, (insert a s).filter (· < i) = s.filter (· < i) := fun i hi => by
      rw [Finset.filter_insert, ite_eq_right (ha i hi).asymm]
    have hih := ih fun i hi j hj k hk => h3 i (hsub hi) j (hsub hj) k (hsub hk)
    have hsum : ∑ i ∈ s, ∑ j ∈ insert a s with j < i, μ.real (B j ∩ B i)
        = ∑ i ∈ s, ∑ j ∈ s with j < i, μ.real (B j ∩ B i) :=
      Finset.sum_congr rfl fun i hi => by rw [hfi i hi]
    rw [Finset.set_biUnion_insert, Finset.sum_insert has, Finset.sum_insert has, hfa, hsum]
    linarith

/-- Three balls of radius `R'` whose centres are pairwise at least `2R` apart have no common point
if `R' < 2R/√3`, the radius of the circle around an equilateral triangle of side `2R`. -/
theorem not_mem_three_balls {R R' : ℝ} (h : 3 * R' ^ 2 < 4 * R ^ 2) {a b c x : Space3}
    (hab : (2 * R) ^ 2 ≤ radiusSq (a - b)) (hac : (2 * R) ^ 2 ≤ radiusSq (a - c))
    (hbc : (2 * R) ^ 2 ≤ radiusSq (b - c)) (ha : x ∈ ball3 a R') (hb : x ∈ ball3 b R') :
    x ∉ ball3 c R' := by
  intro hc
  have key : radiusSq (a - b) + radiusSq (a - c) + radiusSq (b - c)
      + radiusSq ((x - a) + (x - b) + (x - c))
      = 3 * (radiusSq (x - a) + radiusSq (x - b) + radiusSq (x - c)) := by
    simp only [radiusSq, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply]
    ring
  have := radiusSq_nonneg ((x - a) + (x - b) + (x - c))
  simp only [ball3, mem_ofPred_eq] at ha hb hc
  nlinarith

end PhysicsMath.Mathematics

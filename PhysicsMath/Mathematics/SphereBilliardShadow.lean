module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Group.Prod
public import PhysicsMath.Mathematics.SphereBilliard
public import PhysicsMath.Mathematics.SweptSphere

/-!
# The starts that lead to a collision with a ball

The change of variables of one reflection as an equality: the starts `r` from which the ray
`r + s u` reaches the sphere are `r = ε n - s u`, with `dr = ε² (u·n)₋ ds dn`. Pure mathematics; no
physical assumption is used.

## Main definitions
- `shadow ε u`: the starts strictly outside the ball from which the velocity `u` leads to a
  transversal collision

## Main results
- `lintegral_shadow`: `∫_{shadow ε u} g = ∫_0^∞ ∫ ε² (u·n)₋ g (ε n - s u) dn ds`
-/

@[expose] public section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology

namespace PhysicsMath.Mathematics

variable {ε t : ℝ}

/-- The starts strictly outside the ball from which a point with the velocity `u` crosses the
sphere. -/
def shadow (ε : ℝ) (u : Space3) : Set Space3 :=
  {r | ε ^ 2 < r ⬝ᵥ r ∧ r ⬝ᵥ u < 0 ∧ (u ⬝ᵥ u) * (r ⬝ᵥ r - ε ^ 2) < (r ⬝ᵥ u) ^ 2}

theorem measurableSet_shadow (ε : ℝ) (u : Space3) : MeasurableSet (shadow ε u) := by
  have h1 : Continuous fun r : Space3 => r ⬝ᵥ r := by unfold dotProduct; fun_prop
  have h2 : Continuous fun r : Space3 => r ⬝ᵥ u := by unfold dotProduct; fun_prop
  refine (measurableSet_lt measurable_const h1.measurable).inter
    ((measurableSet_lt h2.measurable measurable_const).inter
      (measurableSet_lt (measurable_const.mul (h1.measurable.sub_const _))
        (h2.measurable.pow_const 2)))

theorem smul_sub_mem_shadow {u n : Space3} {s : ℝ} (hε : 0 < ε) (hn : n ⬝ᵥ n = 1)
    (hu : u ⬝ᵥ n < 0) (hs : 0 < s) : ε • n - s • u ∈ shadow ε u := by
  have ha : 0 ≤ u ⬝ᵥ u := dotProduct_self_nonneg_three u
  have h1 : (ε • n - s • u) ⬝ᵥ (ε • n - s • u)
      = ε ^ 2 - 2 * s * ε * (u ⬝ᵥ n) + s ^ 2 * (u ⬝ᵥ u) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hn,
      dotProduct_comm n u]
    ring
  have h2 : (ε • n - s • u) ⬝ᵥ u = ε * (u ⬝ᵥ n) - s * (u ⬝ᵥ u) := by
    simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm n u]
  have h3 : ε * (u ⬝ᵥ n) < 0 := mul_neg_of_pos_of_neg hε hu
  have h4 : 0 < -(2 * s * ε * (u ⬝ᵥ n)) := by
    have := mul_neg_of_pos_of_neg hs h3
    linear_combination 2 * this
  have h5 := mul_nonneg (sq_nonneg s) ha
  refine ⟨by rw [h1]; linarith, ?_, ?_⟩
  · rw [h2]
    have := mul_nonneg hs.le ha
    linarith
  · rw [h1, h2]
    have h6 : 0 < (ε * (u ⬝ᵥ n)) ^ 2 := by
      have := mul_pos (neg_pos.2 h3) (neg_pos.2 h3)
      linear_combination this
    linear_combination h6

/-- The change of variables for the velocity along the third axis. -/
private theorem lintegral_shadow_axis {ρ : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) {g : Space3 → ℝ≥0∞}
    (hg : Measurable g)
    (hsupp : ∀ c, g c ≠ 0 → c 0 ^ 2 + c 1 ^ 2 < ε ^ 2 ∧ √(ε ^ 2 - c 0 ^ 2 - c 1 ^ 2) < c 2) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ n, ENNReal.ofReal (ε ^ 2 * -(![0, 0, ρ] ⬝ᵥ n))
        * g (s • ![0, 0, ρ] - ε • n) ∂sphereMeasure 3 = ∫⁻ c, g c := by
  set K : ℝ × ℝ → ℝ≥0∞ := fun q => ∫⁻ s in Ioi (0 : ℝ),
    g ![q.1 * -ε, q.2 * -ε, s * ρ + ε * √(1 - q.1 ^ 2 - q.2 ^ 2)] with hKdef
  have hgv : Measurable fun p : ℝ × ℝ × ℝ => g ![p.1, p.2.1, p.2.2] := hg.comp measurable_vec3
  have hK : Measurable K := by
    have : Measurable fun p : (ℝ × ℝ) × ℝ =>
        g ![p.1.1 * -ε, p.1.2 * -ε, p.2 * ρ + ε * √(1 - p.1.1 ^ 2 - p.1.2 ^ 2)] :=
      hgv.comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ =>
        (p.1.1 * -ε, p.1.2 * -ε, p.2 * ρ + ε * √(1 - p.1.1 ^ 2 - p.1.2 ^ 2)))
    exact this.lintegral_prod_right'
  have hdot : ∀ n : Space3, ![0, 0, ρ] ⬝ᵥ n = ρ * n 2 := fun n => by
    simp [dotProduct, Fin.sum_univ_three]
  have hm : Measurable fun p : ℝ × Space3 => ENNReal.ofReal (ε ^ 2 * -(![0, 0, ρ] ⬝ᵥ p.2))
      * g (p.1 • ![0, 0, ρ] - ε • p.2) := by
    refine Measurable.mul ?_ (hg.comp (by fun_prop))
    simp only [hdot]
    fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have h1 : ∫⁻ n, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (ε ^ 2 * -(![0, 0, ρ] ⬝ᵥ n))
        * g (s • ![0, 0, ρ] - ε • n) ∂volume ∂sphereMeasure 3
      = ENNReal.ofReal (ε ^ 2 * ρ)
        * ∫⁻ n, ENNReal.ofReal (-n 2) * K (n 0, n 1) ∂sphereMeasure 3 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    have hgn : Measurable fun s : ℝ => g (s • ![0, 0, ρ] - ε • n) := hg.comp (by fun_prop)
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
    · have h3 : 0 ≤ ρ * n 2 := mul_nonneg hρ.le (le_of_not_ge h2)
      have e1 : ε ^ 2 * ρ * -n 2 ≤ 0 := by
        have := mul_nonneg (sq_nonneg ε) h3
        linear_combination this
      have e2 : ε ^ 2 * -(ρ * n 2) ≤ 0 := by linear_combination e1
      simp only [ENNReal.ofReal_of_nonpos e1, ENNReal.ofReal_of_nonpos e2, zero_mul]
  set J : ℝ × ℝ → ℝ≥0∞ := fun q => ∫⁻ h, g ![q.1, q.2, h] with hJdef
  have hJ : Measurable J := by
    have : Measurable fun p : (ℝ × ℝ) × ℝ => g ![p.1.1, p.1.2, p.2] :=
      hgv.comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2))
    exact this.lintegral_prod_right'
  -- outside the disk nothing of the support is met
  have hdisk : ∀ q : ℝ × ℝ, ¬q.1 ^ 2 + q.2 ^ 2 < 1 → ∀ h, g ![q.1 * -ε, q.2 * -ε, h] = 0 := by
    intro q hq h
    by_contra hne
    have h1 := (hsupp _ hne).1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    refine hq (lt_of_mul_lt_mul_left ?_ (sq_nonneg ε))
    linear_combination h1
  have hKJ : ∀ q, K q = ENNReal.ofReal ρ⁻¹ * J (q.1 * -ε, q.2 * -ε) := by
    intro q
    have hf : Measurable fun h => g ![q.1 * -ε, q.2 * -ε, h] :=
      hgv.comp (by fun_prop : Measurable fun h : ℝ => (q.1 * -ε, q.2 * -ε, h))
    have hall : K q = ∫⁻ s, g ![q.1 * -ε, q.2 * -ε, s * ρ + ε * √(1 - q.1 ^ 2 - q.2 ^ 2)] := by
      refine setLIntegral_eq_of_support_subset fun s hs => ?_
      have h1 := (hsupp _ hs).2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at h1
      have h2 : √(ε ^ 2 - (q.1 * -ε) ^ 2 - (q.2 * -ε) ^ 2)
          = ε * √(1 - q.1 ^ 2 - q.2 ^ 2) := by
        rw [show ε ^ 2 - (q.1 * -ε) ^ 2 - (q.2 * -ε) ^ 2 = ε ^ 2 * (1 - q.1 ^ 2 - q.2 ^ 2) by ring,
          sqrt_mul (sq_nonneg ε), sqrt_sq hε.le]
      rw [h2] at h1
      exact pos_of_mul_pos_left (by linarith : 0 < s * ρ) hρ.le
    rw [hall, lintegral_comp_mul_add hf hρ.ne', abs_of_pos (inv_pos.2 hρ)]
  have h2 : ∫⁻ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}, K q
      = ENNReal.ofReal ρ⁻¹ * (ENNReal.ofReal (ε ^ 2)⁻¹ * ∫⁻ q, J q) := by
    have h3 : ∫⁻ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}, K q = ∫⁻ q, K q := by
      refine setLIntegral_eq_of_support_subset fun q hq => ?_
      by_contra h
      refine hq ?_
      simp only [hKdef, hdisk q h, lintegral_zero]
    rw [h3, lintegral_congr hKJ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_comp_mul_plane hJ (neg_ne_zero.2 hε.ne'), neg_sq]
  have h3 : ∫⁻ q, J q = ∫⁻ c, g c := by
    rw [lintegral_space3 hg, lintegral_lintegral_swap]
    exact (hgv.comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ =>
      (p.1.1, p.1.2, p.2))).aemeasurable
  rw [h1, lintegral_sphereMeasure_lower hK, h2, h3, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have : ε ^ 2 * ρ * ρ⁻¹ * (ε ^ 2)⁻¹ = 1 := by
    field_simp
  rw [this, ENNReal.ofReal_one, one_mul]

/-- **The change of variables of one collision**, `dr = ε² (u·n)₋ ds dn`: the starts from which
the velocity `u` leads to the ball are `r = ε n - s u` with `s > 0` and `u·n < 0`. -/
theorem lintegral_shadow (hε : 0 < ε) (u : Space3) {g : Space3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ r in shadow ε u, g r = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ n,
      ENNReal.ofReal (ε ^ 2 * -(u ⬝ᵥ n)) * g (ε • n - s • u) ∂sphereMeasure 3 := by
  rcases eq_or_ne u 0 with rfl | hu
  · have h0 : shadow ε 0 = ∅ := eq_empty_of_forall_notMem fun r hr => by
      have := hr.2.1
      rw [dotProduct_zero] at this
      exact lt_irrefl _ this
    simp [h0]
  set g' : Space3 → ℝ≥0∞ := (shadow ε u).indicator g with hg'
  have hg'm : Measurable g' := hg.indicator (measurableSet_shadow ε u)
  obtain ⟨L, hL⟩ := exists_isometryMap_eq_axis u
  set M := L.symm with hM
  have hu' : u = isometryMap M ![0, 0, radius u] := by
    rw [← hL, hM, isometryMap_symm_apply]
  set G : Space3 → ℝ≥0∞ := fun c => g' (-isometryMap M c) with hG
  have hGm : Measurable G := hg'm.comp (measurable_isometryMap M).neg
  have hsupp : ∀ c, G c ≠ 0 →
      c 0 ^ 2 + c 1 ^ 2 < ε ^ 2 ∧ √(ε ^ 2 - c 0 ^ 2 - c 1 ^ 2) < c 2 := by
    intro c hc
    have hmem : -isometryMap M c ∈ shadow ε u := by
      by_contra h
      exact hc (indicator_of_notMem h _)
    obtain ⟨h1, h2, h3⟩ := hmem
    have e1 : (-isometryMap M c) ⬝ᵥ (-isometryMap M c) = c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 := by
      rw [neg_dotProduct_neg, dotProduct_isometryMap]
      simp [dotProduct, Fin.sum_univ_three, sq]
    have e2 : (-isometryMap M c) ⬝ᵥ u = -(c 2 * radius u) := by
      rw [neg_dotProduct]
      conv_lhs => rw [hu']
      rw [dotProduct_isometryMap]
      simp [dotProduct, Fin.sum_univ_three]
    have e3 : u ⬝ᵥ u = radius u ^ 2 := by
      rw [radius_sq, radiusSq_eq_dotProduct_self]
    rw [e1] at h1
    rw [e2] at h2
    rw [e1, e2, e3] at h3
    have hρ := radius_pos hu
    have hc2 : 0 < c 2 := pos_of_mul_pos_left (by linarith : 0 < c 2 * radius u) hρ.le
    have h4 : c 0 ^ 2 + c 1 ^ 2 < ε ^ 2 := by
      have h4 : radius u ^ 2 * (c 0 ^ 2 + c 1 ^ 2) < radius u ^ 2 * ε ^ 2 := by
        linear_combination h3
      exact lt_of_mul_lt_mul_left h4 (sq_nonneg _)
    refine ⟨h4, ?_⟩
    rw [sqrt_lt' hc2]
    linarith
  have h1 : ∀ s : ℝ, ∫⁻ n, ENNReal.ofReal (ε ^ 2 * -(u ⬝ᵥ n)) * g' (ε • n - s • u)
        ∂sphereMeasure 3
      = ∫⁻ n, ENNReal.ofReal (ε ^ 2 * -(![0, 0, radius u] ⬝ᵥ n))
        * G (s • ![0, 0, radius u] - ε • n) ∂sphereMeasure 3 := by
    intro s
    have hF : Measurable fun n : Space3 =>
        ENNReal.ofReal (ε ^ 2 * -(u ⬝ᵥ n)) * g' (ε • n - s • u) := by
      refine Measurable.mul ?_ (hg'm.comp (by fun_prop))
      unfold dotProduct
      fun_prop
    rw [← lintegral_sphereMeasure_isometryMap M hF]
    refine lintegral_congr fun n => ?_
    have e1 : u ⬝ᵥ isometryMap M n = ![0, 0, radius u] ⬝ᵥ n := by
      conv_lhs => rw [hu']
      rw [dotProduct_isometryMap]
    have e2 : ε • isometryMap M n - s • u
        = -isometryMap M (s • ![0, 0, radius u] - ε • n) := by
      rw [isometryMap_sub, isometryMap_smul, isometryMap_smul, ← hu', neg_sub]
    rw [e1, e2]
  have h2 : ∫⁻ c, G c = ∫⁻ r, g' r := by
    have hneg : Measurable fun x => g' (-x) := hg'm.comp measurable_neg
    rw [hG, (measurePreserving_isometryMap M).lintegral_comp hneg]
    exact (Measure.measurePreserving_neg volume).lintegral_comp hg'm
  have h3 : ∫⁻ r in shadow ε u, g r = ∫⁻ r, g' r :=
    (lintegral_indicator (measurableSet_shadow ε u) g).symm
  rw [h3, ← h2, ← lintegral_shadow_axis (radius_pos hu) hε hGm hsupp]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
  rw [← h1 s]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
  by_cases h : u ⬝ᵥ n < 0
  · rw [hg', indicator_of_mem (smul_sub_mem_shadow hε hn h hs)]
  · have : ε ^ 2 * -(u ⬝ᵥ n) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) (neg_nonpos.2 (not_lt.1 h))
    simp only [ENNReal.ofReal_of_nonpos this, zero_mul]

end PhysicsMath.Mathematics

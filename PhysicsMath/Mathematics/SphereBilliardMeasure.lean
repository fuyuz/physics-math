module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Group.Prod
public import PhysicsMath.Mathematics.SphereBilliard
public import PhysicsMath.Mathematics.SweptSphere

/-!
# The billiard outside a ball preserves the volume

The change of variables of one reflection as an equality: the starts `r` from which the ray
`r + s u` reaches the sphere are `r = ε n - s u`, with `dr = ε² (u·n)₋ ds dn`. With it the map
`billiard ε t` preserves the Lebesgue measure `dr du` outside the ball. Pure mathematics; no
physical assumption is used.

## Main definitions
- `shadow ε u`: the starts strictly outside the ball from which the velocity `u` leads to a
  transversal collision

## Main results
- `lintegral_shadow`: `∫_{shadow ε u} g = ∫_0^∞ ∫ ε² (u·n)₋ g (ε n - s u) dn ds`
- `measurePreserving_billiard`: the billiard preserves the Lebesgue measure outside the ball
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

/-! ## Null sets -/

/-- The level sets `|L r| = c`, `c > 0`, of the length of a linear image have measure zero. -/
theorem volume_radius_linearMap_eq (L : Space3 →ₗ[ℝ] Space3) {c : ℝ} (hc : 0 < c) :
    volume {r : Space3 | radius (L r) = c} = 0 := by
  have hconv : Convex ℝ {r : Space3 | radius (L r) ≤ c} := by
    intro x hx y hy a b ha hb hab
    have h : radius (L (a • x + b • y)) ≤ a * c + b * c := by
      rw [map_add, map_smul, map_smul]
      refine (radius_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [radius_smul, abs_of_nonneg ha]
        exact mul_le_mul_of_nonneg_left hx ha
      · rw [radius_smul, abs_of_nonneg hb]
        exact mul_le_mul_of_nonneg_left hy hb
    rwa [← add_mul, hab, one_mul] at h
  refine measure_mono_null (fun r (hr : radius (L r) = c) => ?_) (hconv.addHaar_frontier volume)
  refine ⟨subset_closure hr.le, fun hint => ?_⟩
  have h1 : ∀ᶠ a in 𝓝 (1 : ℝ), a • r ∈ {r : Space3 | radius (L r) ≤ c} := by
    have h2 : Tendsto (fun a : ℝ => a • r) (𝓝 1) (𝓝 r) := by
      have := (by fun_prop : Continuous fun a : ℝ => a • r).tendsto 1
      rwa [one_smul] at this
    exact h2.eventually (mem_interior_iff_mem_nhds.1 hint)
  obtain ⟨a, ha, ha1⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists
  have ha1' : 1 < a := ha1
  have h3 : radius (L (a • r)) ≤ c := ha
  rw [map_smul, radius_smul, abs_of_pos (one_pos.trans ha1'), hr] at h3
  exact absurd h3 (not_le.2 (lt_mul_of_one_lt_left hc ha1'))

theorem volume_dotProduct_self_eq (hε : 0 < ε) : volume {r : Space3 | r ⬝ᵥ r = ε ^ 2} = 0 := by
  refine measure_mono_null (fun r (hr : r ⬝ᵥ r = ε ^ 2) => ?_)
    (volume_radius_linearMap_eq LinearMap.id hε)
  show radius r = ε
  rw [radius, radiusSq_eq_dotProduct_self, hr, sqrt_sq hε.le]

private theorem continuous_dot_fst_snd :
    Continuous (fun p : Space3 × Space3 => p.1 ⬝ᵥ p.2)
      ∧ Continuous (fun p : Space3 × Space3 => p.1 ⬝ᵥ p.1)
      ∧ Continuous (fun p : Space3 × Space3 => p.2 ⬝ᵥ p.2) := by
  unfold dotProduct
  exact ⟨by fun_prop, by fun_prop, by fun_prop⟩

/-- The pairs `(r, u)` for which the line `r + s u` touches the sphere without crossing it. -/
def grazing (ε : ℝ) : Set (Space3 × Space3) :=
  {p | (p.2 ⬝ᵥ p.2) * (p.1 ⬝ᵥ p.1 - ε ^ 2) = (p.1 ⬝ᵥ p.2) ^ 2}

theorem measurableSet_grazing (ε : ℝ) : MeasurableSet (grazing ε) := by
  obtain ⟨h1, h2, h3⟩ := continuous_dot_fst_snd
  exact (isClosed_eq (h3.mul (h2.sub continuous_const)) (h1.pow 2)).measurableSet

theorem volume_grazing (hε : 0 < ε) : volume (grazing ε) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (measurableSet_grazing ε),
    lintegral_eq_zero_iff (measurable_measure_prodMk_right (measurableSet_grazing ε))]
  filter_upwards [Measure.ae_ne volume (0 : Space3)] with u hu
  have ha : 0 < u ⬝ᵥ u :=
    (dotProduct_self_nonneg_three u).lt_of_ne fun h =>
      hu (dotProduct_self_eq_zero_three.1 h.symm)
  set L : Space3 →ₗ[ℝ] Space3 :=
    { toFun := fun r => (u ⬝ᵥ u) • r - (r ⬝ᵥ u) • u
      map_add' := fun x y => by rw [add_dotProduct]; module
      map_smul' := fun a x => by
        rw [smul_dotProduct, smul_eq_mul, RingHom.id_apply]; module } with hL
  refine measure_mono_null (fun r hr => ?_)
    (volume_radius_linearMap_eq L (mul_pos hε ha))
  have hr' : (u ⬝ᵥ u) * (r ⬝ᵥ r - ε ^ 2) = (r ⬝ᵥ u) ^ 2 := hr
  have h : L r ⬝ᵥ L r = (ε * (u ⬝ᵥ u)) ^ 2 := by
    have : L r ⬝ᵥ L r = (u ⬝ᵥ u) * ((u ⬝ᵥ u) * (r ⬝ᵥ r) - (r ⬝ᵥ u) ^ 2) := by
      simp only [hL, LinearMap.coe_mk, AddHom.coe_mk, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm u r]
      ring
    rw [this]
    linear_combination (u ⬝ᵥ u) * hr'
  show radius (L r) = ε * (u ⬝ᵥ u)
  rw [radius, radiusSq_eq_dotProduct_self, h, sqrt_sq (mul_pos hε ha).le]

/-! ## Preservation of the volume -/

/-- The free flight `(x, v) ↦ (x + t v, v)` preserves the volume. -/
theorem measurePreserving_shear (c : ℝ) :
    MeasurePreserving (fun p : Space3 × Space3 => (p.1 + c • p.2, p.2)) volume volume := by
  have h : MeasurePreserving (fun p : Space3 × Space3 => (p.1, c • p.1 + p.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun x y => c • x + y)
      (by fun_prop) (Filter.Eventually.of_forall fun x => (measurePreserving_add_left volume
        (c • x)).map_eq)
  have h' := (Measure.measurePreserving_swap.comp h).comp
    (Measure.measurePreserving_swap (μ := (volume : Measure Space3))
      (ν := (volume : Measure Space3)))
  rw [Measure.volume_eq_prod]
  convert h' using 1
  funext p
  simp [Function.comp_def, add_comm]

private theorem measurePreserving_flip :
    MeasurePreserving (fun p : Space3 × Space3 => (p.1, -p.2)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

private theorem measurePreserving_reflect {n : Space3} (hn : n ⬝ᵥ n = 1) :
    MeasurePreserving (reflect n) volume volume := by
  let L : Space3 →ₗ[ℝ] Space3 :=
    { toFun := reflect n
      map_add' := fun x y => by simp only [reflect, add_dotProduct]; module
      map_smul' := fun a x => by
        simp only [reflect, smul_dotProduct, smul_eq_mul, RingHom.id_apply]; module }
  have hinv : L ∘ₗ L = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    show reflect n (reflect n x) = x
    rw [reflect, reflect_dotProduct hn, reflect]
    module
  have hdet : LinearMap.det L * LinearMap.det L = 1 := by
    rw [← LinearMap.det_comp, hinv, LinearMap.det_id]
  have h0 : LinearMap.det L ≠ 0 := fun h => by simp [h] at hdet
  have habs : |(LinearMap.det L)⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.1 hdet with h | h <;> simp [h]
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Space3) h0
  rw [habs, ENNReal.ofReal_one, one_smul] at h
  exact h

/-- The starts from which the billiard makes a transversal collision up to the time `t`. -/
private def collided (ε t : ℝ) : Set (Space3 × Space3) :=
  {p | p.1 ∈ shadow ε p.2 ∧ hitTime ε p.1 p.2 ≤ t}

private theorem measurableSet_shadow_prod (ε : ℝ) :
    MeasurableSet {p : Space3 × Space3 | p.1 ∈ shadow ε p.2} := by
  obtain ⟨h1, h2, h3⟩ := continuous_dot_fst_snd
  exact (measurableSet_lt measurable_const h2.measurable).inter
    ((measurableSet_lt h1.measurable measurable_const).inter
      (measurableSet_lt (h3.measurable.mul (h2.measurable.sub_const _))
        (h1.measurable.pow_const 2)))

private theorem measurableSet_collided (ε t : ℝ) : MeasurableSet (collided ε t) :=
  (measurableSet_shadow_prod ε).inter (measurableSet_le (measurable_hitTime ε) measurable_const)

private theorem hits_of_mem_shadow {r u : Space3} (h : r ∈ shadow ε u) : Hits ε r u :=
  ⟨h.2.1, h.2.2.le⟩

private theorem hitTime_smul_sub {u n : Space3} {s : ℝ} (hε : 0 < ε) (hn : n ⬝ᵥ n = 1)
    (hu : u ⬝ᵥ n < 0) :
    hitTime ε (ε • n - s • u) u = s ∧ hitNormal ε (ε • n - s • u) u = n := by
  have ha : 0 < u ⬝ᵥ u := by
    refine (dotProduct_self_nonneg_three u).lt_of_ne fun h => ?_
    rw [eq_comm, dotProduct_self_eq_zero_three] at h
    rw [h, zero_dotProduct] at hu
    exact lt_irrefl _ hu
  have h1 : (ε • n - s • u) ⬝ᵥ (ε • n - s • u)
      = ε ^ 2 - 2 * s * ε * (u ⬝ᵥ n) + s ^ 2 * (u ⬝ᵥ u) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hn,
      dotProduct_comm n u]
    ring
  have h2 : (ε • n - s • u) ⬝ᵥ u = ε * (u ⬝ᵥ n) - s * (u ⬝ᵥ u) := by
    simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm n u]
  have h3 : √(((ε • n - s • u) ⬝ᵥ u) ^ 2
      - (u ⬝ᵥ u) * ((ε • n - s • u) ⬝ᵥ (ε • n - s • u) - ε ^ 2)) = -(ε * (u ⬝ᵥ n)) := by
    rw [h1, h2, show (ε * (u ⬝ᵥ n) - s * (u ⬝ᵥ u)) ^ 2
        - (u ⬝ᵥ u) * (ε ^ 2 - 2 * s * ε * (u ⬝ᵥ n) + s ^ 2 * (u ⬝ᵥ u) - ε ^ 2)
        = (-(ε * (u ⬝ᵥ n))) ^ 2 by ring]
    exact sqrt_sq (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hε.le hu.le))
  have h4 : hitTime ε (ε • n - s • u) u = s := by
    rw [hitTime, h3, h2, div_eq_iff ha.ne']
    ring
  refine ⟨h4, ?_⟩
  rw [hitNormal, h4, sub_add_cancel, inv_smul_smul₀ hε.ne']

/-- The integral over the starts that collide, in the coordinates of the collision. -/
private theorem lintegral_collided (hε : 0 < ε) {H : Space3 × Space3 → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p in collided ε t, H p = ∫⁻ u, ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ n,
      ENNReal.ofReal (ε ^ 2 * -(u ⬝ᵥ n)) * H (ε • n - s • u, u) ∂sphereMeasure 3 := by
  have hA := measurableSet_collided ε t
  rw [← lintegral_indicator hA, Measure.volume_eq_prod,
    lintegral_prod_symm _ (hH.indicator hA).aemeasurable]
  refine lintegral_congr fun u => ?_
  set g : Space3 → ℝ≥0∞ := fun r => (collided ε t).indicator H (r, u) with hg
  have hgm : Measurable g := (hH.indicator hA).comp measurable_prodMk_right
  have h1 : ∫⁻ r, g r = ∫⁻ r in shadow ε u, g r := by
    refine (setLIntegral_eq_of_support_subset fun r hr => ?_).symm
    by_contra h
    exact hr (indicator_of_notMem (fun h' => h (And.left h')) _)
  rw [h1, lintegral_shadow hε u hgm, ← Ioi_inter_Iic, inter_comm,
    ← setLIntegral_indicator measurableSet_Iic]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
  have hn : ∀ᵐ n ∂sphereMeasure 3, ENNReal.ofReal (ε ^ 2 * -(u ⬝ᵥ n)) * g (ε • n - s • u)
      = (Iic t).indicator (fun s => ENNReal.ofReal (ε ^ 2 * -(u ⬝ᵥ n))
        * H (ε • n - s • u, u)) s := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    by_cases h : u ⬝ᵥ n < 0
    swap
    · have : ε ^ 2 * -(u ⬝ᵥ n) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) (neg_nonpos.2 (not_lt.1 h))
      simp only [ENNReal.ofReal_of_nonpos this, zero_mul, indicator_zero]
    have hτ := (hitTime_smul_sub (s := s) hε hn h).1
    have hmem : (ε • n - s • u, u) ∈ collided ε t ↔ s ≤ t :=
      ⟨fun h' => hτ ▸ h'.2, fun h' => ⟨smul_sub_mem_shadow hε hn h hs, hτ.le.trans h'⟩⟩
    by_cases hst : s ≤ t
    · rw [indicator_of_mem (show s ∈ Iic t from hst), hg]
      simp only [indicator_of_mem (hmem.2 hst)]
    · rw [indicator_of_notMem (show s ∉ Iic t from hst), hg]
      simp only [indicator_of_notMem (mt hmem.1 hst), mul_zero]
  rw [lintegral_congr_ae hn]
  by_cases hst : s ∈ Iic t
  · simp only [indicator_of_mem hst]
  · simp only [indicator_of_notMem hst, lintegral_zero]

/-- After the collision the integral over the collisions is that over the collisions of the
reversed motion: `u ↦ reflect n u`, `s ↦ t - s`, `u ↦ -u`. -/
private theorem lintegral_collision_reverse (hε : 0 < ε) {F : Space3 × Space3 → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ u, ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ n, ENNReal.ofReal (ε ^ 2 * -(u ⬝ᵥ n))
        * F (billiard ε t (ε • n - s • u, u)) ∂sphereMeasure 3
      = ∫⁻ u, ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ n, ENNReal.ofReal (ε ^ 2 * -(u ⬝ᵥ n))
        * F (ε • n - s • u, -u) ∂sphereMeasure 3 := by
  have hdot : Measurable fun p : Space3 × Space3 => p.1 ⬝ᵥ p.2 := by
    unfold dotProduct; fun_prop
  -- joint measurability of the integrands, in `(u, s, n)`
  have hw : Measurable fun p : (Space3 × ℝ) × Space3 => p.1.1 ⬝ᵥ p.2 :=
    hdot.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hL : Measurable fun p : (Space3 × ℝ) × Space3 => ENNReal.ofReal (ε ^ 2 * -(p.1.1 ⬝ᵥ p.2))
      * F (ε • p.2 + (t - p.1.2) • reflect p.2 p.1.1, reflect p.2 p.1.1) := by
    have hr : Measurable fun p : (Space3 × ℝ) × Space3 => reflect p.2 p.1.1 :=
      measurable_reflect.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    refine (hw.neg.const_mul _).ennreal_ofReal.mul (hF.comp (Measurable.prodMk ?_ hr))
    exact (measurable_snd.const_smul ε).add
      ((measurable_const.sub (measurable_snd.comp measurable_fst)).smul hr)
  have hR : Measurable fun p : (Space3 × ℝ) × Space3 => ENNReal.ofReal (ε ^ 2 * -(p.1.1 ⬝ᵥ p.2))
      * F (ε • p.2 - p.1.2 • p.1.1, -p.1.1) :=
    (hw.neg.const_mul _).ennreal_ofReal.mul (hF.comp (by fun_prop))
  set K : ℝ → ℝ≥0∞ := fun s => ∫⁻ n, ∫⁻ v, ENNReal.ofReal (ε ^ 2 * (v ⬝ᵥ n))
    * F (ε • n + s • v, v) ∂volume ∂sphereMeasure 3 with hK
  have hKm : Measurable K := by
    have : Measurable fun p : (ℝ × Space3) × Space3 => ENNReal.ofReal (ε ^ 2 * (p.2 ⬝ᵥ p.1.2))
        * F (ε • p.1.2 + p.1.1 • p.2, p.2) := by
      refine ((hdot.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).const_mul
        _).ennreal_ofReal.mul (hF.comp (by fun_prop))
    exact Measurable.lintegral_prod_right' (ν := sphereMeasure 3)
      (Measurable.lintegral_prod_right' (ν := (volume : Measure Space3)) this)
  have h1 : ∫⁻ u, ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ n, ENNReal.ofReal (ε ^ 2 * -(u ⬝ᵥ n))
        * F (billiard ε t (ε • n - s • u, u)) ∂sphereMeasure 3
      = ∫⁻ u, ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ n, ENNReal.ofReal (ε ^ 2 * -(u ⬝ᵥ n))
        * F (ε • n + (t - s) • reflect n u, reflect n u) ∂sphereMeasure 3 := by
    refine lintegral_congr fun u => setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    refine lintegral_congr_ae ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    by_cases h : u ⬝ᵥ n < 0
    swap
    · have : ε ^ 2 * -(u ⬝ᵥ n) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) (neg_nonpos.2 (not_lt.1 h))
      simp only [ENNReal.ofReal_of_nonpos this, zero_mul]
    have h' := hitTime_smul_sub (s := s) hε hn h
    have hh := hits_of_mem_shadow (smul_sub_mem_shadow hε hn h hs.1)
    have h2 : hitTime ε (ε • n - s • u) u ≤ t := h'.1.le.trans hs.2
    have hb := billiard_of_hits (t := t) (p := (ε • n - s • u, u)) hh h2
    simp only [h'.1, h'.2, sub_add_cancel] at hb
    rw [hb]
  have h2 : ∫⁻ u, ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ n, ENNReal.ofReal (ε ^ 2 * -(u ⬝ᵥ n))
        * F (ε • n + (t - s) • reflect n u, reflect n u) ∂sphereMeasure 3
      = ∫⁻ s in Ioc (0 : ℝ) t, K (t - s) := by
    rw [lintegral_lintegral_swap (hL.lintegral_prod_right').aemeasurable]
    refine lintegral_congr fun s => ?_
    have hr : Measurable fun q : Space3 × Space3 => reflect q.2 q.1 :=
      measurable_reflect.comp (measurable_snd.prodMk measurable_fst)
    have hs : Measurable fun q : Space3 × Space3 => ENNReal.ofReal (ε ^ 2 * -(q.1 ⬝ᵥ q.2))
        * F (ε • q.2 + (t - s) • reflect q.2 q.1, reflect q.2 q.1) :=
      (hdot.neg.const_mul _).ennreal_ofReal.mul
        (hF.comp (((measurable_snd.const_smul ε).add (hr.const_smul (t - s))).prodMk hr))
    rw [lintegral_lintegral_swap hs.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    have hm : Measurable fun u : Space3 => ENNReal.ofReal (ε ^ 2 * -(u ⬝ᵥ n))
        * F (ε • n + (t - s) • reflect n u, reflect n u) := by
      have h := hs.comp (measurable_prodMk_right (α := Space3) (y := n))
      exact h
    rw [← (measurePreserving_reflect hn).lintegral_comp hm]
    refine lintegral_congr fun v => ?_
    have e1 : reflect n (reflect n v) = v := by
      rw [reflect, reflect_dotProduct hn, reflect]
      module
    rw [e1, reflect_dotProduct hn, neg_neg]
  have h3 : ∫⁻ s in Ioc (0 : ℝ) t, K (t - s) = ∫⁻ s in Ioc (0 : ℝ) t, K s := by
    have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).setLIntegral_comp_preimage
      (measurableSet_Ico (a := 0) (b := t)) hKm
    rw [preimage_const_sub_Ico, sub_self, sub_zero] at h
    rw [h]
    exact setLIntegral_congr Ico_ae_eq_Ioc
  have h4 : ∫⁻ s in Ioc (0 : ℝ) t, K s = ∫⁻ u, ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ n,
      ENNReal.ofReal (ε ^ 2 * -(u ⬝ᵥ n)) * F (ε • n - s • u, -u) ∂sphereMeasure 3 := by
    symm
    rw [lintegral_lintegral_swap (hR.lintegral_prod_right').aemeasurable]
    refine lintegral_congr fun s => ?_
    have hs : Measurable fun q : Space3 × Space3 => ENNReal.ofReal (ε ^ 2 * -(q.1 ⬝ᵥ q.2))
        * F (ε • q.2 - s • q.1, -q.1) :=
      (hdot.neg.const_mul _).ennreal_ofReal.mul
        (hF.comp (((measurable_snd.const_smul ε).sub (measurable_fst.const_smul s)).prodMk
          measurable_fst.neg))
    rw [lintegral_lintegral_swap hs.aemeasurable]
    refine lintegral_congr fun n => ?_
    have hm : Measurable fun v : Space3 => ENNReal.ofReal (ε ^ 2 * (v ⬝ᵥ n))
        * F (ε • n + s • v, v) := by
      have : Measurable fun v : Space3 => v ⬝ᵥ n := hdot.comp measurable_prodMk_right
      exact (this.const_mul _).ennreal_ofReal.mul (hF.comp (by fun_prop))
    rw [← (Measure.measurePreserving_neg (volume : Measure Space3)).lintegral_comp hm]
    refine lintegral_congr fun u => ?_
    rw [neg_dotProduct, smul_neg, ← sub_eq_add_neg]
  rw [h1, h2, h3, h4]

/-- **The billiard outside a ball preserves the volume** `dr du`: the integral form. -/
theorem lintegral_billiard (hε : 0 < ε) (ht : 0 ≤ t) {F : Space3 × Space3 → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ p in {p : Space3 × Space3 | ε ^ 2 < p.1 ⬝ᵥ p.1}, F (billiard ε t p)
      = ∫⁻ p in {p : Space3 × Space3 | ε ^ 2 < p.1 ⬝ᵥ p.1}, F p := by
  obtain ⟨-, h2, -⟩ := continuous_dot_fst_snd
  set D : Set (Space3 × Space3) := {p | ε ^ 2 < p.1 ⬝ᵥ p.1} with hD
  have hDm : MeasurableSet D := measurableSet_lt measurable_const h2.measurable
  set A := collided ε t with hAdef
  have hAm : MeasurableSet A := measurableSet_collided ε t
  have hAD : A ⊆ D := fun p hp => hp.1.1
  set A' : Set (Space3 × Space3) := (fun p => (p.1, -p.2)) ⁻¹' A with hA'
  have hA'm : MeasurableSet A' := measurePreserving_flip.measurable hAm
  have hA'D : A' ⊆ D := fun p hp => hp.1.1
  have hFB : Measurable fun p => F (billiard ε t p) := hF.comp (measurable_billiard ε t)
  have hflip : Measurable fun p : Space3 × Space3 => F (p.1, -p.2) :=
    hF.comp measurePreserving_flip.measurable
  -- the part that collides
  have h1 : ∫⁻ p in A, F (billiard ε t p) = ∫⁻ p in A', F p := by
    have h3 : ∫⁻ p in A', F p = ∫⁻ p in A, F (p.1, -p.2) := by
      rw [← measurePreserving_flip.setLIntegral_comp_preimage hAm hflip]
      simp only [neg_neg, Prod.mk.eta]
      rfl
    rw [h3, lintegral_collided hε hFB, lintegral_collided hε hflip]
    exact lintegral_collision_reverse hε hF
  -- the part that moves freely
  have h4 : ∫⁻ p in D \ A, F (billiard ε t p) = ∫⁻ p in D \ A', F p := by
    have hae : ∀ᵐ p : Space3 × Space3, p ∉ grazing ε :=
      measure_eq_zero_iff_ae_notMem.1 (volume_grazing hε)
    have hfree : ∀ p ∉ grazing ε,
        (p ∈ D \ A ↔ ∀ s ∈ Icc 0 t, ε ^ 2 < (p.1 + s • p.2) ⬝ᵥ (p.1 + s • p.2)) := by
      intro p hp
      constructor
      · rintro ⟨hpD, hpA⟩ s hs
        by_cases hh : Hits ε p.1 p.2
        · have hsh : p.1 ∈ shadow ε p.2 := ⟨hpD, hh.1, hh.2.lt_of_ne hp⟩
          have hτ : t < hitTime ε p.1 p.2 := not_le.1 fun h => hpA ⟨hsh, h⟩
          exact hh.lt_dotProduct_self (hs.2.trans_lt hτ)
        · have hge := le_dotProduct_self_of_not_hits hh (le_of_lt hpD) hs.1
          refine hge.lt_of_ne fun heq => ?_
          rw [dotProduct_self_add_smul] at heq
          have hpD' : ε ^ 2 < p.1 ⬝ᵥ p.1 := hpD
          have ha := dotProduct_self_nonneg_three p.2
          by_cases hb : p.1 ⬝ᵥ p.2 < 0
          · have h5 : (p.1 ⬝ᵥ p.2) ^ 2 < (p.2 ⬝ᵥ p.2) * (p.1 ⬝ᵥ p.1 - ε ^ 2) :=
              not_le.1 fun h => hh ⟨hb, h⟩
            have h6 := sq_nonneg ((p.2 ⬝ᵥ p.2) * s + p.1 ⬝ᵥ p.2)
            have h7 : (p.2 ⬝ᵥ p.2) * ε ^ 2 = (p.2 ⬝ᵥ p.2)
                * (p.1 ⬝ᵥ p.1 + 2 * s * (p.1 ⬝ᵥ p.2) + s ^ 2 * (p.2 ⬝ᵥ p.2)) := by rw [← heq]
            linarith
          · have h5 := mul_nonneg hs.1 (not_lt.1 hb)
            have h6 := mul_nonneg (sq_nonneg s) ha
            linarith
      · intro h
        have h0 := h 0 ⟨le_rfl, ht⟩
        rw [zero_smul, add_zero] at h0
        refine ⟨h0, fun hpA => ?_⟩
        have hh := hits_of_mem_shadow hpA.1
        have hτ := (hh.hitTime_pos (admissible_of_lt h0)).le
        exact (h _ ⟨hτ, hpA.2⟩).ne' hh.dotProduct_self_hitTime
    have hshift : ∀ p ∉ grazing ε, (p.1 + (-t) • p.2, p.2) ∉ grazing ε := by
      intro p hp h
      refine hp ?_
      have h' : (p.2 ⬝ᵥ p.2) * ((p.1 + (-t) • p.2) ⬝ᵥ (p.1 + (-t) • p.2) - ε ^ 2)
          = ((p.1 + (-t) • p.2) ⬝ᵥ p.2) ^ 2 := h
      rw [dotProduct_self_add_smul, add_dotProduct, smul_dotProduct, smul_eq_mul] at h'
      show (p.2 ⬝ᵥ p.2) * (p.1 ⬝ᵥ p.1 - ε ^ 2) = (p.1 ⬝ᵥ p.2) ^ 2
      linear_combination h'
    have hflipg : ∀ p ∉ grazing ε, (p.1, -p.2) ∉ grazing ε := by
      intro p hp h
      refine hp ?_
      simpa [grazing, neg_dotProduct, dotProduct_neg] using h
    have hkey : ∀ p ∉ grazing ε, ((p.1 + (-t) • p.2, p.2) ∈ D \ A ↔ (p.1, -p.2) ∈ D \ A) := by
      intro p hp
      rw [hfree _ (hshift p hp), hfree _ (hflipg p hp)]
      have he : ∀ s : ℝ, p.1 + (-t) • p.2 + s • p.2 = p.1 + (t - s) • -p.2 := fun s => by module
      constructor
      · intro h s hs
        have := h (t - s) ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
        dsimp only at this ⊢
        rwa [he, sub_sub_cancel] at this
      · intro h s hs
        have := h (t - s) ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
        dsimp only at this ⊢
        rwa [he]
    have hDA : MeasurableSet (D \ A) := hDm.diff hAm
    have hind : Measurable fun p : Space3 × Space3 =>
        (D \ A).indicator (fun _ => (1 : ℝ≥0∞)) (p.1 + (-t) • p.2, p.2) * F p :=
      ((measurable_const.indicator hDA).comp (measurePreserving_shear (-t)).measurable).mul hF
    have h5 : ∫⁻ p in D \ A, F (billiard ε t p)
        = ∫⁻ p, (D \ A).indicator (fun _ => (1 : ℝ≥0∞)) p * F (p.1 + t • p.2, p.2) := by
      rw [← lintegral_indicator hDA]
      refine lintegral_congr_ae (hae.mono fun p hp => ?_)
      dsimp only
      by_cases h : p ∈ D \ A
      · rw [indicator_of_mem h, indicator_of_mem h, one_mul,
          billiard_of_free fun hh => not_le.1 fun hτ =>
            h.2 ⟨⟨h.1, hh.1, hh.2.lt_of_ne hp⟩, hτ⟩]
      · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
    have h6 : ∫⁻ p, (D \ A).indicator (fun _ => (1 : ℝ≥0∞)) p * F (p.1 + t • p.2, p.2)
        = ∫⁻ p, (D \ A).indicator (fun _ => (1 : ℝ≥0∞)) (p.1 + (-t) • p.2, p.2) * F p := by
      rw [← (measurePreserving_shear t).lintegral_comp hind]
      refine lintegral_congr fun p => ?_
      have : p.1 + t • p.2 + (-t) • p.2 = p.1 := by module
      simp only [this, Prod.mk.eta]
    rw [h5, h6, ← lintegral_indicator (hDm.diff hA'm)]
    refine lintegral_congr_ae (hae.mono fun p hp => ?_)
    have h7 : (p.1 + (-t) • p.2, p.2) ∈ D \ A ↔ p ∈ D \ A' := hkey p hp
    dsimp only
    by_cases h : p ∈ D \ A'
    · rw [indicator_of_mem (h7.2 h), indicator_of_mem h, one_mul]
    · rw [indicator_of_notMem (mt h7.1 h), indicator_of_notMem h, zero_mul]
  rw [← lintegral_inter_add_sdiff (fun p => F (billiard ε t p)) D hAm,
    ← lintegral_inter_add_sdiff F D hA'm, inter_eq_right.2 hAD, inter_eq_right.2 hA'D, h1, h4]

/-- **The billiard preserves the Lebesgue measure outside the ball**, for times `t ≥ 0`. -/
theorem measurePreserving_billiard (hε : 0 < ε) (ht : 0 ≤ t) :
    MeasurePreserving (billiard ε t)
      (volume.restrict {p : Space3 × Space3 | ε ^ 2 < p.1 ⬝ᵥ p.1})
      (volume.restrict {p : Space3 × Space3 | ε ^ 2 < p.1 ⬝ᵥ p.1}) := by
  refine ⟨measurable_billiard ε t, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF (measurable_billiard ε t)]
  exact lintegral_billiard hε ht hF

end PhysicsMath.Mathematics

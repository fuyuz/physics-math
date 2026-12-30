module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PhysicsMath.StatisticalMechanics.Fluids.VirialExpansion

/-!
# The second virial coefficient in a large volume

For regions whose boundary becomes negligible, `b₂(Λ) → ½ ∫ f`. Hence, for cubes of growing size,
`p/T = ρ + B₂ ρ² + O(ρ³)` with `B₂ = -½ ∫ (exp (-β u) - 1)`. All of this is exact: first the
volume is large, then the density small, and the error is stated for both.

## Physical assumptions
As in `VirialExpansion.lean`.

## Main definitions
- `secondVirialCoefficient`: `B₂ = -½ ∫ (e - 1)`
- `cube`: the cube `[0, L]^d`

## Main results
- `tendsto_virialCoefficient`: `b₂(Λ_n) → -B₂` if `vol (Λ_n ∩ (Λ_n + t)) / vol Λ_n → 1`
- `tendsto_volume_cube_inter`: cubes have this property
- `eventually_abs_virial_le`: `|p/T - ρ - B₂ ρ²| ≤ 12 C² ρ³ + ε ρ²` in large cubes

## References
- J. E. Mayer, *The Statistical Mechanics of Condensing Systems. I*, J. Chem. Phys. **5**, 67
  (1937)
-/

@[expose] public section

open MeasureTheory Filter Real
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.Fluids

variable {X : Type*} [AddCommGroup X] [MeasureSpace X] [MeasurableAdd₂ X] [MeasurableSub₂ X]
  [MeasurableNeg X] [SigmaFinite (volume : Measure X)] [(volume : Measure X).IsAddLeftInvariant]
  [(volume : Measure X).IsNegInvariant] {e : X → ℝ}

/-- The **second virial coefficient** `B₂ = -½ ∫ (e(t) - 1) dt` of the Boltzmann factor `e`. -/
noncomputable def secondVirialCoefficient (e : X → ℝ) : ℝ :=
  -(1 / 2) * ∫ t, (e t - 1)

omit [MeasurableSub₂ X] in
/-- `∫∫_{Λ²} f(x - y) = ∫ f(t) vol (Λ ∩ (Λ + t)) dt`. -/
private theorem setIntegral_setIntegral_sub {f : X → ℝ} (hf : Integrable f) (hfm : Measurable f)
    {Λ : Set X} (hm : MeasurableSet Λ) (hΛ : volume Λ ≠ ⊤) :
    ∫ x in Λ, ∫ y in Λ, f (x - y)
      = ∫ t, f t * volume.real (Λ ∩ (fun x => x - t) ⁻¹' Λ) := by
  have h1 : ∀ x, ∫ y in Λ, f (x - y) = ∫ t, Λ.indicator (fun _ => (1 : ℝ)) (x - t) * f t := by
    intro x
    rw [← integral_indicator hm, ← integral_sub_left_eq_self (Λ.indicator fun y => f (x - y))
      volume x]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases h : x - t ∈ Λ <;> simp [h]
  have hi : Integrable (Function.uncurry fun x t : X =>
      Λ.indicator (fun _ => (1 : ℝ)) (x - t) * f t) ((volume.restrict Λ).prod volume) := by
    have : Fact (volume Λ < ⊤) := ⟨hΛ.lt_top⟩
    refine ((integrable_const (1 : ℝ)).mul_prod hf.norm).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (((measurable_const.indicator hm).comp (measurable_fst.sub measurable_snd)).mul
        (hfm.comp measurable_snd)).aestronglyMeasurable
    · rw [Function.uncurry, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases h : p.1 - p.2 ∈ Λ <;> simp [h]
  simp only [h1]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have hmt : MeasurableSet ((fun x => x - t) ⁻¹' Λ) := hm.preimage (measurable_id.sub_const t)
  have h2 : ∀ x, Λ.indicator (fun _ => (1 : ℝ)) (x - t)
      = ((fun x => x - t) ⁻¹' Λ).indicator (fun _ => (1 : ℝ)) x := fun x => by
    by_cases h : x - t ∈ Λ <;> simp [h]
  simp only [h2]
  rw [integral_mul_const, integral_indicator_const _ hmt, measureReal_restrict_apply hmt,
    Set.inter_comm, smul_eq_mul, mul_one, mul_comm]

/-- **The virial coefficient of large regions**: if the part of the region that stays inside
after a shift by `t` tends to the whole, then `b₂(Λ_n) → -B₂`. -/
theorem tendsto_virialCoefficient (h : IsRepulsive e) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {Λ : ι → Set X} (hm : ∀ n, MeasurableSet (Λ n))
    (hΛ : ∀ n, volume (Λ n) ≠ ⊤)
    (hF : ∀ t, Tendsto (fun n => volume.real (Λ n ∩ (fun x => x - t) ⁻¹' Λ n)
      / volume.real (Λ n)) l (𝓝 1)) :
    Tendsto (fun n => virialCoefficient e (Λ n)) l (𝓝 (-secondVirialCoefficient e)) := by
  have hlim : -secondVirialCoefficient e = (∫ t, (e t - 1)) / 2 := by
    rw [secondVirialCoefficient]; ring
  have heq : ∀ n, virialCoefficient e (Λ n)
      = (∫ t, (e t - 1) * (volume.real (Λ n ∩ (fun x => x - t) ⁻¹' Λ n)
          / volume.real (Λ n))) / 2 := fun n => by
    rw [virialCoefficient, setIntegral_setIntegral_sub h.integrable
      (h.measurable.sub_const 1) (hm n) (hΛ n)]
    simp only [mul_div_assoc']
    rw [integral_div, div_div, mul_comm]
  rw [hlim]
  simp only [heq]
  refine Tendsto.div_const (tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖e t - 1‖) (Eventually.of_forall fun n => ?_)
    (Eventually.of_forall fun n => ae_of_all _ fun t => ?_) h.integrable.norm
    (ae_of_all _ fun t => ?_)) 2
  · refine ((h.measurable.sub_const 1).mul (Measurable.div_const ?_ _)).aestronglyMeasurable
    have hs : MeasurableSet {p : X × X | p.2 ∈ Λ n ∧ p.2 - p.1 ∈ Λ n} :=
      (measurable_snd (hm n)).inter ((measurable_snd.sub measurable_fst) (hm n))
    exact (measurable_measure_prodMk_left (ν := volume) hs).ennreal_toReal
  · rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [Real.norm_of_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)]
    exact div_le_one_of_le₀ (measureReal_mono Set.inter_subset_left (hΛ n)) measureReal_nonneg
  · simpa using (hF t).const_mul (e t - 1)

/-! ### Cubes -/

/-- The cube `[0, L]^d`. -/
def cube (d : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc 0 L}

private theorem volume_box {d : ℕ} (a c : Fin d → ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a i) (c i)}
      = ∏ i, ENNReal.ofReal (c i - a i) := by
  have h : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a i) (c i)}
      = WithLp.ofLp ⁻¹' (Set.univ.pi fun i => Set.Icc (a i) (c i)) := by
    ext x
    simp [Pi.le_def, forall_and]
  rw [h, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp

theorem measurableSet_cube (d : ℕ) (L : ℝ) : MeasurableSet (cube d L) := by
  have h : cube d L = ⋂ i, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹' Set.Icc 0 L := by
    ext x; simp [cube]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable

theorem volume_cube (d : ℕ) (L : ℝ) : volume (cube d L) = ENNReal.ofReal L ^ d := by
  simpa [cube] using volume_box (d := d) (fun _ => 0) fun _ => L

theorem volume_real_cube (d : ℕ) {L : ℝ} (hL : 0 ≤ L) : volume.real (cube d L) = L ^ d := by
  rw [Measure.real, volume_cube, ENNReal.toReal_pow, ENNReal.toReal_ofReal hL]

/-- **Cubes of growing size**: the part of the cube that stays inside after a shift tends to the
whole cube. -/
theorem tendsto_volume_cube_inter (d : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun L => volume.real (cube d L ∩ (fun x => x - t) ⁻¹' cube d L)
      / volume.real (cube d L)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun L : ℝ => ∏ i, (1 - |t i| / L)) atTop (𝓝 (∏ _i : Fin d, (1 - 0))) :=
    tendsto_finsetProd _ fun i _ =>
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  simp only [sub_zero, Finset.prod_const_one] at h1
  refine h1.congr' ?_
  have hb : ∀ᶠ L : ℝ in atTop, ∀ i, |t i| ≤ L :=
    eventually_all.2 fun i => eventually_ge_atTop _
  filter_upwards [hb, eventually_gt_atTop 0] with L hL hL0
  have h2 : cube d L ∩ (fun x => x - t) ⁻¹' cube d L
      = {x | ∀ i, x i ∈ Set.Icc (max 0 (t i)) (min L (L + t i))} := by
    ext x
    simp only [cube, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, ← forall_and,
      PiLp.sub_apply, Set.mem_Icc, max_le_iff, le_min_iff]
    refine forall_congr' fun i => ?_
    constructor
    · rintro ⟨⟨a, b⟩, c, d'⟩
      exact ⟨⟨a, by linarith⟩, b, by linarith⟩
    · rintro ⟨⟨a, b⟩, c, d'⟩
      exact ⟨⟨a, c⟩, by linarith, by linarith⟩
  have h3 : ∀ i, min L (L + t i) - max 0 (t i) = L - |t i| := by
    intro i
    rcases le_total 0 (t i) with h | h
    · rw [min_eq_left (le_add_of_nonneg_right h), max_eq_right h, abs_of_nonneg h]
    · rw [min_eq_right (add_le_of_nonpos_right h), max_eq_left h, abs_of_nonpos h]
      ring
  have h4 : ∀ i, 0 ≤ L - |t i| := fun i => sub_nonneg.2 (hL i)
  have h5 : volume.real (cube d L ∩ (fun x => x - t) ⁻¹' cube d L) = ∏ i, (L - |t i|) := by
    rw [Measure.real, h2, volume_box, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [h3, ENNReal.toReal_ofReal (h4 i)]
  have h6 : ∏ _i : Fin d, L = L ^ d := by simp
  rw [h5, volume_real_cube d hL0.le, ← h6, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [sub_div, div_self hL0.ne']

/-- **The virial expansion in a large volume**: `p/T = ρ + B₂ ρ² + O(ρ³)`. In large cubes, for
`z C ≤ ½`, `|p/T - ρ - B₂ ρ²| ≤ 12 C² ρ³ + ε ρ²`, where `p/T = log Ξ/V` and `ρ = N̄/V`. -/
theorem eventually_abs_virial_le {d : ℕ} {e : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsRepulsive e)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ z, 0 ≤ z → z * mayerIntegral e ≤ 1 / 2 →
      |log (partitionSum (volume.restrict (cube d L)) e z) / L ^ d
          - meanDensity (volume.restrict (cube d L)) e (L ^ d) z
          - secondVirialCoefficient e
            * meanDensity (volume.restrict (cube d L)) e (L ^ d) z ^ 2|
        ≤ 12 * mayerIntegral e ^ 2 * meanDensity (volume.restrict (cube d L)) e (L ^ d) z ^ 3
          + ε * meanDensity (volume.restrict (cube d L)) e (L ^ d) z ^ 2 := by
  have hfin : ∀ L : ℝ, volume (cube d L) ≠ ⊤ := fun L => by
    rw [volume_cube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hlim := tendsto_virialCoefficient h (l := atTop) (measurableSet_cube d) hfin
    (tendsto_volume_cube_inter d)
  filter_upwards [(Metric.tendsto_nhds.1 hlim) ε hε, eventually_gt_atTop 0] with L hL hL0
  intro z hz hzC
  have hV : volume (cube d L) ≠ 0 := by
    rw [volume_cube]; exact pow_ne_zero _ (ENNReal.ofReal_pos.2 hL0).ne'
  have h1 := abs_virial_le h hz hzC hV (hfin L)
  rw [volume_real_cube d hL0.le] at h1
  set ρ := meanDensity (volume.restrict (cube d L)) e (L ^ d) z
  set P := log (partitionSum (volume.restrict (cube d L)) e z) / L ^ d
  set b := virialCoefficient e (cube d L)
  set B := secondVirialCoefficient e
  rw [Real.dist_eq, sub_neg_eq_add] at hL
  have h2 : |(b + B) * ρ ^ 2| ≤ ε * ρ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ρ)]
    exact mul_le_mul_of_nonneg_right hL.le (sq_nonneg ρ)
  have h3 : P - ρ - B * ρ ^ 2 = (P - ρ + b * ρ ^ 2) - (b + B) * ρ ^ 2 := by ring
  rw [h3]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

end PhysicsMath.StatisticalMechanics.Fluids

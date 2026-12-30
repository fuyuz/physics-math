module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.Mathematics.PoissonCovering

/-!
# The law of Kolmogorov, Johnson, Mehl, Avrami

Nuclei of the new phase appear in space `ℝ^d` and time, and grow.

## Physical assumptions
The nuclei appear in space-time as a Poisson process with a constant rate `I` per volume and time
(or all at the start, with a constant density `n`), and every nucleus grows as a ball with the
constant radial speed `v ≥ 0`, without obstruction by the others (overlaps count once). These are
inputs that describe the system; within this model the results are exact. Since the Poisson process
of the library has a finite intensity, it is taken on a region `Ω` of space-time of finite volume
that contains the backward cones of all points considered; the result does not depend on `Ω`.

## Main definitions
- `nucleationCone`, `transformedRegion`, `effectiveNuclei`, `unitBallVolume`

## Main results
- `transformedRegion_effectiveNuclei`: nuclei that appear in the transformed region change nothing
- `volume_nucleationCone`: `ω_d v^d t^{d+1}/(d+1)`
- `probability_untransformed`: `e^{−I ω_d v^d t^{d+1}/(d+1)}`
- `avrami`: **the mean transformed fraction is `1 − e^{−I ω_d v^d t^{d+1}/(d+1)}`**;
  `avrami_three` in three dimensions, `avrami_site_saturated` for nuclei present at the start
- `log_neg_log_avrami`: the slope `d + 1` of the Avrami plot

## References
- M. Avrami, *Kinetics of Phase Change. I. General Theory*, J. Chem. Phys. 7, 1103 (1939)
-/

@[expose] public section

open MeasureTheory Metric Set Real
open scoped ENNReal

namespace PhysicsMath.StatisticalMechanics.Nucleation

variable {d : ℕ}

/-- The backward cone of the point `x` at time `t`: the places and times `(y, s)`, `0 ≤ s ≤ t`, at
which a nucleus appears that has reached `x` at time `t`. -/
def nucleationCone (v : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | p.2 ∈ Icc 0 t ∧ dist x p.1 ≤ v * (t - p.2)}

/-- The region that the nuclei of the set `S` have transformed at time `t`. -/
def transformedRegion (v : ℝ) (S : Set (EuclideanSpace ℝ (Fin d) × ℝ)) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ p ∈ S, p ∈ nucleationCone v x t}

/-- The nuclei of `S` that appear at a place which the earlier ones have not transformed. -/
def effectiveNuclei (v : ℝ) (S : Set (EuclideanSpace ℝ (Fin d) × ℝ)) :
    Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p ∈ S | p.1 ∉ transformedRegion v {q ∈ S | q.2 < p.2} p.2}

/-- The volume `ω_d` of the unit ball of `ℝ^d`. -/
noncomputable def unitBallVolume (d : ℕ) : ℝ :=
  volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- **A nucleus that appears in a region that is already transformed changes nothing**: the
transformed region of finitely many nuclei is that of the effective ones. -/
theorem transformedRegion_effectiveNuclei (v : ℝ) {S : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hS : S.Finite) (t : ℝ) :
    transformedRegion v (effectiveNuclei v S) t = transformedRegion v S t := by
  refine Subset.antisymm (fun x ⟨p, hp, h⟩ => ⟨p, hp.1, h⟩) fun x ⟨p₀, hp₀, h₀⟩ => ?_
  -- the earliest nucleus that covers `x`
  obtain ⟨p, ⟨hp, hpx⟩, hmin⟩ := exists_min_image {p ∈ S | p ∈ nucleationCone v x t} Prod.snd
    (hS.subset (sep_subset _ _)) ⟨p₀, hp₀, h₀⟩
  refine ⟨p, ⟨hp, fun ⟨q, ⟨hqS, hqp⟩, hq⟩ => hqp.not_ge (hmin q ⟨hqS, ?_⟩)⟩, hpx⟩
  refine ⟨⟨hq.1.1, hq.1.2.trans hpx.1.2⟩, ?_⟩
  calc dist x q.1 ≤ dist x p.1 + dist p.1 q.1 := dist_triangle _ _ _
    _ ≤ v * (t - p.2) + v * (p.2 - q.2) := add_le_add hpx.2 hq.2
    _ = v * (t - q.2) := by ring

theorem isClosed_nucleationRelation (v t : ℝ) :
    IsClosed {p : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) |
      p.1 ∈ nucleationCone v p.2 t} :=
  (isClosed_Icc.preimage (continuous_snd.comp continuous_fst)).inter
    (isClosed_le (continuous_snd.dist (continuous_fst.comp continuous_fst))
      (continuous_const.mul (continuous_const.sub (continuous_snd.comp continuous_fst))))

theorem measurableSet_nucleationCone (v t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (nucleationCone v x t) :=
  (isClosed_nucleationRelation v t).measurableSet.preimage (measurable_prodMk_right (y := x))

/-- **The volume of the backward cone** is `ω_d v^d t^{d+1}/(d+1)`. -/
theorem volume_nucleationCone {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    volume (nucleationCone v x t)
      = ENNReal.ofReal (unitBallVolume d * v ^ d * t ^ (d + 1) / (d + 1)) := by
  have hslice : ∀ s, volume ((fun y => (y, s)) ⁻¹' nucleationCone v x t)
      = (Icc 0 t).indicator (fun s => ENNReal.ofReal ((v * (t - s)) ^ d)
          * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) s := by
    intro s
    by_cases hs : s ∈ Icc 0 t
    · have e : (fun y => (y, s)) ⁻¹' nucleationCone v x t = closedBall x (v * (t - s)) := by
        ext y
        simp only [nucleationCone, mem_preimage, mem_ofPred_eq, and_iff_right hs, mem_closedBall,
          dist_comm x]
      rw [indicator_of_mem hs, e, Measure.addHaar_closedBall _ _
        (mul_nonneg hv (sub_nonneg.2 hs.2)), finrank_euclideanSpace_fin]
    · have e : (fun y => (y, s)) ⁻¹' nucleationCone v x t = ∅ :=
        eq_empty_of_forall_notMem fun y hy => hs hy.1
      rw [indicator_of_notMem hs, e, measure_empty]
  have hint : ∫ s in Icc 0 t, (v * (t - s)) ^ d = v ^ d * t ^ (d + 1) / (d + 1) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
    simp_rw [mul_pow]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun s => s ^ d), sub_self, sub_zero, integral_pow,
      zero_pow d.succ_ne_zero, sub_zero, mul_div_assoc]
  have hcont : Continuous fun s : ℝ => (v * (t - s)) ^ d := by fun_prop
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (measurableSet_nucleationCone v t x),
    lintegral_congr hslice, lintegral_indicator measurableSet_Icc,
    lintegral_mul_const _ hcont.measurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc, hint, unitBallVolume,
    Measure.real]
  · conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ball_lt_top
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (x := 0) (r := 1)).ne]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · exact (ae_restrict_mem measurableSet_Icc).mono fun s hs =>
      pow_nonneg (mul_nonneg hv (sub_nonneg.2 hs.2)) d

theorem unitBallVolume_nonneg (d : ℕ) : 0 ≤ unitBallVolume d := measureReal_nonneg

theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d :=
  ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

theorem unitBallVolume_three : unitBallVolume 3 = 4 * π / 3 := by
  rw [unitBallVolume, Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one,
    one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The intensity of the nuclei on a region `Ω` of space-time, at the rate `I`. -/
noncomputable def nucleationIntensity (I : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d) × ℝ)) :
    Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  ENNReal.ofReal I • volume.restrict Ω

theorem isFiniteMeasure_nucleationIntensity (I : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hΩ : volume Ω ≠ ∞) : IsFiniteMeasure (nucleationIntensity I Ω) := by
  have : Fact (volume Ω < ∞) := ⟨hΩ.lt_top⟩
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem toReal_nucleationIntensity_cone {I v t : ℝ} (hI : 0 ≤ I) (hv : 0 ≤ v) (ht : 0 ≤ t)
    {Ω : Set (EuclideanSpace ℝ (Fin d) × ℝ)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : nucleationCone v x t ⊆ Ω) :
    (nucleationIntensity I Ω (nucleationCone v x t)).toReal
      = I * unitBallVolume d * v ^ d * t ^ (d + 1) / (d + 1) := by
  have := unitBallVolume_nonneg d
  rw [nucleationIntensity, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_nucleationCone v t x), inter_eq_left.2 hx,
    volume_nucleationCone hv ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal hI,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **The probability that a point is not yet transformed** at time `t`. -/
theorem probability_untransformed {I v t : ℝ} (hI : 0 ≤ I) (hv : 0 ≤ v) (ht : 0 ≤ t)
    {Ω : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hΩ : volume Ω ≠ ∞)
    {x : EuclideanSpace ℝ (Fin d)} (hx : nucleationCone v x t ⊆ Ω) :
    Mathematics.poissonProcess (nucleationIntensity I Ω)
        {c | x ∉ transformedRegion v (range c.2) t}
      = ENNReal.ofReal (exp (-(I * unitBallVolume d * v ^ d * t ^ (d + 1) / (d + 1)))) := by
  have := isFiniteMeasure_nucleationIntensity I hΩ
  have e : {c : Mathematics.Configuration (EuclideanSpace ℝ (Fin d) × ℝ) |
      x ∉ transformedRegion v (range c.2) t} = {c | ∀ i, c.2 i ∉ nucleationCone v x t} := by
    ext c
    simp [transformedRegion]
  rw [e, Mathematics.poissonProcess_avoid _ (measurableSet_nucleationCone v t x),
    toReal_nucleationIntensity_cone hI hv ht hx]

/-- **Avrami's law**: the mean transformed fraction of a region `Λ` of positive finite volume. -/
theorem avrami {I v t : ℝ} (hI : 0 ≤ I) (hv : 0 ≤ v) (ht : 0 ≤ t)
    {Ω : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hΩ : volume Ω ≠ ∞)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : MeasurableSet Λ) (h0 : volume Λ ≠ 0)
    (htop : volume Λ ≠ ∞) (hcone : ∀ x ∈ Λ, nucleationCone v x t ⊆ Ω) :
    ∫ c, volume.real (Λ ∩ transformedRegion v (range c.2) t) / volume.real Λ
        ∂Mathematics.poissonProcess (nucleationIntensity I Ω)
      = 1 - exp (-(I * unitBallVolume d * v ^ d * t ^ (d + 1) / (d + 1))) := by
  have := isFiniteMeasure_nucleationIntensity I hΩ
  have e : ∀ c : Mathematics.Configuration (EuclideanSpace ℝ (Fin d) × ℝ),
      transformedRegion v (range c.2) t = Mathematics.coveredSet
        {p : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) |
          p.1 ∈ nucleationCone v p.2 t} c := by
    intro c
    ext x
    simp [transformedRegion, Mathematics.coveredSet]
  simp_rw [e]
  have := unitBallVolume_nonneg d
  exact Mathematics.integral_covered_fraction _ volume
    (isClosed_nucleationRelation v t).measurableSet hΛ h0 htop (by positivity)
    fun x hx => toReal_nucleationIntensity_cone hI hv ht (hcone x hx)

/-- A bounded region has a region of space-time of finite volume that contains all its cones. -/
theorem exists_region_of_isBounded (v t : ℝ)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : Bornology.IsBounded Λ) :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin d) × ℝ), volume Ω ≠ ∞ ∧
      ∀ x ∈ Λ, nucleationCone v x t ⊆ Ω := by
  obtain ⟨r, hr⟩ := hΛ.subset_closedBall 0
  refine ⟨closedBall 0 (r + |v| * t) ×ˢ Icc 0 t, ?_, fun x hx p hp => ⟨?_, hp.1⟩⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_Icc_lt_top.ne
  · have h1 := mem_closedBall.1 (hr hx)
    have h2 : v * (t - p.2) ≤ |v| * t :=
      (mul_le_mul_of_nonneg_right (le_abs_self v) (sub_nonneg.2 hp.1.2)).trans
        (mul_le_mul_of_nonneg_left (sub_le_self _ hp.1.1) (abs_nonneg v))
    rw [mem_closedBall]
    calc dist p.1 0 ≤ dist p.1 x + dist x 0 := dist_triangle _ _ _
      _ ≤ r + |v| * t := by rw [dist_comm p.1]; linarith [hp.2]

/-- Avrami's law in three dimensions: `1 − e^{−πIv³t⁴/3}`. -/
theorem avrami_three {I v t : ℝ} (hI : 0 ≤ I) (hv : 0 ≤ v) (ht : 0 ≤ t)
    {Ω : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (hΩ : volume Ω ≠ ∞)
    {Λ : Set (EuclideanSpace ℝ (Fin 3))} (hΛ : MeasurableSet Λ) (h0 : volume Λ ≠ 0)
    (htop : volume Λ ≠ ∞) (hcone : ∀ x ∈ Λ, nucleationCone v x t ⊆ Ω) :
    ∫ c, volume.real (Λ ∩ transformedRegion v (range c.2) t) / volume.real Λ
        ∂Mathematics.poissonProcess (nucleationIntensity I Ω)
      = 1 - exp (-(π * I * v ^ 3 * t ^ 4 / 3)) := by
  rw [avrami hI hv ht hΩ hΛ h0 htop hcone, unitBallVolume_three]
  congr 3
  push_cast
  ring

/-- **All nuclei present at the start**, with the density `n`: the mean transformed fraction is
`1 − e^{−n ω_d v^d t^d}`. -/
theorem avrami_site_saturated {n v t : ℝ} (hn : 0 ≤ n) (hv : 0 ≤ v) (ht : 0 ≤ t)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : volume Ω ≠ ∞)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : MeasurableSet Λ) (h0 : volume Λ ≠ 0)
    (htop : volume Λ ≠ ∞) (hball : ∀ x ∈ Λ, closedBall x (v * t) ⊆ Ω) :
    ∫ c, volume.real (Λ ∩ {x | ∃ i, dist x (c.2 i) ≤ v * t}) / volume.real Λ
        ∂Mathematics.poissonProcess (ENNReal.ofReal n • volume.restrict Ω)
      = 1 - exp (-(n * unitBallVolume d * v ^ d * t ^ d)) := by
  have : Fact (volume Ω < ∞) := ⟨hΩ.lt_top⟩
  have : IsFiniteMeasure (ENNReal.ofReal n • volume.restrict Ω) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have := unitBallVolume_nonneg d
  have hvt : 0 ≤ v * t := mul_nonneg hv ht
  have hC : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      dist p.2 p.1 ≤ v * t} :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  refine Mathematics.integral_covered_fraction _ volume hC hΛ h0 htop (by positivity)
    fun x hx => ?_
  have e : {a : EuclideanSpace ℝ (Fin d) | (a, x) ∈
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist p.2 p.1 ≤ v * t}}
        = closedBall x (v * t) := by
    ext a
    simp [dist_comm a]
  rw [e, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_closedBall,
    inter_eq_left.2 (hball x hx), Measure.addHaar_closedBall _ _ hvt, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hn,
    ENNReal.toReal_ofReal (pow_nonneg hvt d), unitBallVolume, Measure.real, mul_pow]
  ring

/-- **The Avrami plot**: `log(−log(1 − X))` is a line in `log t` of slope `d + 1`. -/
theorem log_neg_log_avrami {I v t : ℝ} (hI : I ≠ 0) (hv : v ≠ 0) (ht : t ≠ 0) (d : ℕ) :
    log (-log (1 - (1 - exp (-(I * unitBallVolume d * v ^ d * t ^ (d + 1) / (d + 1))))))
      = log (I * unitBallVolume d * v ^ d / (d + 1)) + (d + 1) * log t := by
  have := (unitBallVolume_pos d).ne'
  rw [sub_sub_cancel, log_exp, neg_neg, mul_div_right_comm,
    log_mul (by positivity) (by positivity), log_pow]
  push_cast
  ring

/-- The Avrami plot for nuclei present at the start has the slope `d`. -/
theorem log_neg_log_site_saturated {n v t : ℝ} (hn : n ≠ 0) (hv : v ≠ 0) (ht : t ≠ 0) (d : ℕ) :
    log (-log (1 - (1 - exp (-(n * unitBallVolume d * v ^ d * t ^ d)))))
      = log (n * unitBallVolume d * v ^ d) + d * log t := by
  have := (unitBallVolume_pos d).ne'
  rw [sub_sub_cancel, log_exp, neg_neg, log_mul (by positivity) (by positivity), log_pow]

end PhysicsMath.StatisticalMechanics.Nucleation

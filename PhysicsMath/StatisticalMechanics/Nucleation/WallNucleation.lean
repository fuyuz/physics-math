module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.Mathematics.SphereArchimedes
public import PhysicsMath.StatisticalMechanics.Nucleation.Barrier

/-!
# Nucleation on a wall

A drop on a flat wall has the form of a spherical cap with the contact angle `θ`.

## Physical assumptions
The work of forming the drop is `σ A_free + (σ_{wall,new} − σ_{wall,old}) A_wall − g V`, with the
surface tensions of the interface between the phases and of the wall in contact with the new and
the old phase, and Young's equation `σ_{wall,old} − σ_{wall,new} = σ cos θ` for the contact angle.
This macroscopic form is an approximation; it is an input. The cap is the part of the ball of radius
`r` above the plane at the height `r cos θ`; its volume and areas are computed exactly. That the cap
is the shape of least work for a given volume is not proved. Among the spherical caps of a given
volume the one with Young's angle has the least surface energy:
`SoftMatter/LiquidSurfaces/Drops.lean`.

## Main definitions
- `capRegion`, `capVolume`, `capWallArea`, `capFreeArea`, `capDropWork`, `capFactor`

## Main results
- `capVolume_eq`, `capWallArea_eq`, `capFreeArea_eq`: `(π/3) r³ (2+c)(1−c)²`, `πr²(1−c²)`,
  `2πr²(1−c)`, with `c = cos θ`
- `capDropWork_eq`: the work is `W(r) f(θ)` with `f = (2+c)(1−c)²/4`: the same critical radius
- `capFactor_mem_Ioo`, `strictMonoOn_capFactor_cos`: `0 < f < 1`, increasing with `θ`
- `capDropWork_le`: the barrier is lower, `f(θ)` times that of a free drop

## References
- R. Becker, W. Döring, *Kinetische Behandlung der Keimbildung in übersättigten Dämpfen*,
  Ann. Phys. 416, 719 (1935)
-/

@[expose] public section

open MeasureTheory Set Metric Real

namespace PhysicsMath.StatisticalMechanics.Nucleation

/-- The cap of the ball of radius `r` above the height `r c`, in the coordinates height and position
parallel to the wall. -/
def capRegion (r c : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  {p | r * c ≤ p.1 ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ r ^ 2}

/-- The volume of the cap. -/
noncomputable def capVolume (r c : ℝ) : ℝ := volume.real (capRegion r c)

/-- The area of the cap on the wall. -/
noncomputable def capWallArea (r c : ℝ) : ℝ := volume.real {w | (r * c, w) ∈ capRegion r c}

/-- The area of the free surface of the cap: `r²` times the measure of the directions `n` with
`n_z ≥ c`. -/
noncomputable def capFreeArea (r c : ℝ) : ℝ :=
  r ^ 2 * (Mathematics.sphereMeasure 3).real {n | c ≤ n 2}

/-- The work of forming a cap: `σ A_free + (σ_new − σ_old) A_wall − g V`. -/
noncomputable def capDropWork (σ σold σnew g c r : ℝ) : ℝ :=
  σ * capFreeArea r c + (σnew - σold) * capWallArea r c - g * capVolume r c

/-- The factor `f = (2+c)(1−c)²/4` of a cap with `c = cos θ`. -/
noncomputable def capFactor (c : ℝ) : ℝ := (2 + c) * (1 - c) ^ 2 / 4

variable {r c : ℝ}

private theorem setOf_norm_sq_le {z : ℝ} (hz : z ^ 2 ≤ r ^ 2) :
    {w : EuclideanSpace ℝ (Fin 2) | z ^ 2 + ‖w‖ ^ 2 ≤ r ^ 2}
      = closedBall 0 √(r ^ 2 - z ^ 2) := by
  ext w
  rw [mem_ofPred_eq, mem_closedBall_zero_iff, le_sqrt (norm_nonneg _) (sub_nonneg.2 hz),
    le_sub_iff_add_le']

private theorem volume_disc {z : ℝ} (hz : z ^ 2 ≤ r ^ 2) :
    volume {w : EuclideanSpace ℝ (Fin 2) | z ^ 2 + ‖w‖ ^ 2 ≤ r ^ 2}
      = ENNReal.ofReal (π * (r ^ 2 - z ^ 2)) := by
  have h := sub_nonneg.2 hz
  rw [setOf_norm_sq_le hz, Measure.addHaar_closedBall_eq_addHaar_ball,
    EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (sqrt_nonneg _), sq_sqrt h,
    ← NNReal.coe_real_pi, ENNReal.ofReal_mul' h, ENNReal.ofReal_coe_nnreal, mul_comm]

/-- **The volume of the cap** is `(π/3) r³ (2+c)(1−c)²`. -/
theorem capVolume_eq (hr : 0 ≤ r) (hc : c ∈ Icc (-1 : ℝ) 1) :
    capVolume r c = π / 3 * r ^ 3 * (2 + c) * (1 - c) ^ 2 := by
  have hle : r * c ≤ r := mul_le_of_le_one_right hr hc.2
  have hge : -r ≤ r * c := by
    have := mul_le_mul_of_nonneg_left hc.1 hr
    rwa [mul_neg_one] at this
  have hsq : ∀ z ∈ Icc (r * c) r, z ^ 2 ≤ r ^ 2 := fun z hz =>
    sq_le_sq' (hge.trans hz.1) hz.2
  have hm : MeasurableSet (capRegion r c) :=
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.norm.pow 2))
        continuous_const)).measurableSet
  have hslice : ∀ z, volume (Prod.mk z ⁻¹' capRegion r c)
      = (Icc (r * c) r).indicator (fun z => ENNReal.ofReal (π * (r ^ 2 - z ^ 2))) z := by
    intro z
    by_cases hz : z ∈ Icc (r * c) r
    · have e : Prod.mk z ⁻¹' capRegion r c
          = {w : EuclideanSpace ℝ (Fin 2) | z ^ 2 + ‖w‖ ^ 2 ≤ r ^ 2} := by
        ext w
        exact and_iff_right hz.1
      rw [indicator_of_mem hz, e, volume_disc (hsq z hz)]
    · have e : Prod.mk z ⁻¹' capRegion r c = ∅ := by
        refine eq_empty_of_forall_notMem fun w hw => hz ⟨hw.1, ?_⟩
        have h1 : z ^ 2 ≤ r ^ 2 := le_of_add_le_of_nonneg_left hw.2 (sq_nonneg _)
        exact (abs_le_of_sq_le_sq' h1 hr).2
      rw [indicator_of_notMem hz, e, measure_empty]
  have hcont : Continuous fun z : ℝ => π * (r ^ 2 - z ^ 2) := by fun_prop
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (r * c) r)] fun z => π * (r ^ 2 - z ^ 2) :=
    (ae_restrict_mem measurableSet_Icc).mono fun z hz =>
      mul_nonneg pi_pos.le (sub_nonneg.2 (hsq z hz))
  have hint : ∫ z in Icc (r * c) r, π * (r ^ 2 - z ^ 2)
      = π / 3 * r ^ 3 * (2 + c) * (1 - c) ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegrable_const (continuous_pow 2 |>.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_pow, smul_eq_mul]
    push_cast
    ring
  rw [capVolume, Measure.real, Measure.volume_eq_prod, Measure.prod_apply hm,
    lintegral_congr hslice, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), hint]

/-- **The area on the wall** is that of a disc, `πr²(1−c²)`. -/
theorem capWallArea_eq (hc : c ∈ Icc (-1 : ℝ) 1) :
    capWallArea r c = π * r ^ 2 * (1 - c ^ 2) := by
  have h1 : c ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]
    exact hc
  have hsq : (r * c) ^ 2 ≤ r ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg r) h1
  have e : {w : EuclideanSpace ℝ (Fin 2) | (r * c, w) ∈ capRegion r c}
      = {w | (r * c) ^ 2 + ‖w‖ ^ 2 ≤ r ^ 2} := by
    ext w
    exact and_iff_right le_rfl
  rw [capWallArea, Measure.real, e, volume_disc hsq,
    ENNReal.toReal_ofReal (mul_nonneg pi_pos.le (sub_nonneg.2 hsq))]
  ring

/-- **The free surface** has the area `2πr²(1−c)` (Archimedes). -/
theorem capFreeArea_eq (hc : c ∈ Icc (-1 : ℝ) 1) : capFreeArea r c = 2 * π * r ^ 2 * (1 - c) := by
  have hm : MeasurableSet {n : Mathematics.Space3 | c ≤ n 2} :=
    measurableSet_le measurable_const (measurable_pi_apply 2)
  have hinner : ∀ φ : ℝ, ∫⁻ z in Ioo (-1 : ℝ) 1,
      {n : Mathematics.Space3 | c ≤ n 2}.indicator 1 (Mathematics.spherePoint z φ)
        = ENNReal.ofReal (1 - c) := by
    intro φ
    have e : ∀ z : ℝ, {n : Mathematics.Space3 | c ≤ n 2}.indicator
        (1 : Mathematics.Space3 → ENNReal) (Mathematics.spherePoint z φ)
          = (Ici c).indicator 1 z := fun z => by
      have h2 : Mathematics.spherePoint z φ 2 = z := by simp [Mathematics.spherePoint]
      by_cases h : c ≤ z
      · have hmem : Mathematics.spherePoint z φ ∈ {n : Mathematics.Space3 | c ≤ n 2} := by
          rwa [mem_ofPred_eq, h2]
        rw [indicator_of_mem hmem, indicator_of_mem (mem_Ici.2 h), Pi.one_apply, Pi.one_apply]
      · have hmem : Mathematics.spherePoint z φ ∉ {n : Mathematics.Space3 | c ≤ n 2} := by
          rwa [mem_ofPred_eq, h2]
        rw [indicator_of_notMem hmem, indicator_of_notMem (mt mem_Ici.1 h)]
    rw [lintegral_congr e, lintegral_indicator_one measurableSet_Ici,
      Measure.restrict_apply measurableSet_Ici]
    have h1 : Ioo c 1 ⊆ Ici c ∩ Ioo (-1) 1 := fun z hz =>
      ⟨hz.1.le, hc.1.trans_lt hz.1, hz.2⟩
    have h2 : Ici c ∩ Ioo (-1) 1 ⊆ Ico c 1 := fun z hz => ⟨hz.1, hz.2.2⟩
    exact le_antisymm ((measure_mono h2).trans_eq volume_Ico)
      (volume_Ioo.symm.trans_le (measure_mono h1))
  rw [capFreeArea, Measure.real, ← lintegral_indicator_one hm,
    Mathematics.lintegral_sphereMeasure_three (measurable_one.indicator hm),
    lintegral_congr hinner, setLIntegral_const, volume_Ioo, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.2 hc.2),
    ENNReal.toReal_ofReal (by linarith [pi_pos])]
  ring

/-- **The work of forming a drop on a wall** is that of a free drop of the same radius times `f`,
if the contact angle satisfies Young's equation. Hence the critical radius is the same. -/
theorem capDropWork_eq {σ σold σnew g θ : ℝ} (hr : 0 ≤ r)
    (young : σold - σnew = σ * cos θ) :
    capDropWork σ σold σnew g (cos θ) r = capFactor (cos θ) * dropWork σ g r := by
  have hc : cos θ ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_le_cos θ, cos_le_one θ⟩
  rw [capDropWork, capFreeArea_eq hc, capWallArea_eq hc, capVolume_eq hr hc,
    show σnew - σold = -(σ * cos θ) by linarith, capFactor, dropWork]
  ring

/-- `0 < f < 1` for a contact angle between `0` and `π`. -/
theorem capFactor_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : capFactor (cos θ) ∈ Ioo (0 : ℝ) 1 := by
  have hs := sin_pos_of_mem_Ioo hθ
  have h := sin_sq_add_cos_sq θ
  have h1 : cos θ ^ 2 < 1 := by nlinarith
  rw [sq_lt_one_iff_abs_lt_one, abs_lt] at h1
  set c := cos θ
  have hp : 0 < (2 + c) * (1 - c) ^ 2 :=
    mul_pos (by linarith [h1.1]) (pow_pos (sub_pos.2 h1.2) 2)
  have hq : 0 < (2 - c) * (1 + c) ^ 2 :=
    mul_pos (by linarith [h1.2]) (pow_pos (by linarith [h1.1]) 2)
  have e : capFactor c = 1 - (2 - c) * (1 + c) ^ 2 / 4 := by
    rw [capFactor]
    ring
  exact ⟨div_pos hp (by norm_num), by rw [e]; linarith⟩

/-- The factor, and with it the barrier, increases with the contact angle. -/
theorem strictMonoOn_capFactor_cos : StrictMonoOn (fun θ => capFactor (cos θ)) (Icc 0 π) := by
  intro a ha b hb hab
  have hcos := strictAntiOn_cos ha hb hab
  have h1 := neg_one_le_cos b
  have h2 := cos_le_one a
  set x := cos b
  set y := cos a
  have e : capFactor x - capFactor y
      = (y - x) * (3 - (x ^ 2 + x * y + y ^ 2)) / 4 := by
    rw [capFactor, capFactor]
    ring
  have h3 : x ^ 2 + x * y + y ^ 2 < 3 := by
    have hx : x < 1 := hcos.trans_le h2
    have hy : -1 < y := h1.trans_lt hcos
    nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 hy), mul_nonneg (sub_nonneg.2 h2)
      (show 0 ≤ 1 + y by linarith), mul_nonneg (sub_nonneg.2 hx.le) (show 0 ≤ 1 + x by linarith)]
  have := mul_pos (sub_pos.2 hcos) (sub_pos.2 h3)
  exact sub_pos.1 (by rw [e]; positivity)

/-- **The barrier on a wall** is `f(θ)` times the barrier of a free drop, reached at the same
radius `2σ/g`. -/
theorem capDropWork_le {σ σold σnew g θ : ℝ} (hσ : 0 ≤ σ) (hg : 0 < g) (hr : 0 ≤ r)
    (young : σold - σnew = σ * cos θ) (hθ : θ ∈ Ioo 0 π) :
    capDropWork σ σold σnew g (cos θ) r ≤ capFactor (cos θ) * nucleationBarrier σ g ∧
      capDropWork σ σold σnew g (cos θ) (criticalDropRadius σ g)
        = capFactor (cos θ) * nucleationBarrier σ g := by
  refine ⟨?_, ?_⟩
  · rw [capDropWork_eq hr young]
    exact mul_le_mul_of_nonneg_left (dropWork_le_barrier hσ hg hr) (capFactor_mem_Ioo hθ).1.le
  · rw [capDropWork_eq (show 0 ≤ criticalDropRadius σ g from
    div_nonneg (mul_nonneg two_pos.le hσ) hg.le) young, dropWork_criticalDropRadius hg.ne']

end PhysicsMath.StatisticalMechanics.Nucleation

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Field

/-!
# The barrier of nucleation

A drop of the stable phase inside the metastable phase.

## Physical assumptions
The work of forming a spherical drop of radius `r` is `W(r) = 4πσr² − (4π/3) g r³`, with the
surface tension `σ > 0` and the gain of free energy per volume `g > 0`. This macroscopic form of
the free energy of a drop is an approximation (it is poor for drops of few molecules); it is an
input that describes the system. Everything below follows exactly from it.

## Main results
- `strictMonoOn_dropWork`, `strictAntiOn_dropWork`, `tendsto_dropWork_atTop`: the work increases up
  to the critical radius `2σ/g` and decreases without bound beyond it
- `dropWork_criticalDropRadius`, `dropWork_le_barrier`: the barrier `16πσ³/(3g²)`

## References
- R. Becker, W. Döring, *Kinetische Behandlung der Keimbildung in übersättigten Dämpfen*,
  Ann. Phys. 416, 719 (1935)
-/

@[expose] public section

open Set Filter Real

namespace PhysicsMath.StatisticalMechanics.Nucleation

/-- The work `4πσr² − (4π/3) g r³` of forming a spherical drop of radius `r`, with surface tension
`σ` and gain of free energy `g` per volume. -/
noncomputable def dropWork (σ g r : ℝ) : ℝ := 4 * π * σ * r ^ 2 - 4 * π / 3 * g * r ^ 3

/-- The critical radius `2σ/g`. -/
noncomputable def criticalDropRadius (σ g : ℝ) : ℝ := 2 * σ / g

/-- The height `16πσ³/(3g²)` of the barrier. -/
noncomputable def nucleationBarrier (σ g : ℝ) : ℝ := 16 * π * σ ^ 3 / (3 * g ^ 2)

variable {σ g : ℝ}

theorem hasDerivAt_dropWork (σ g r : ℝ) :
    HasDerivAt (dropWork σ g) (4 * π * r * (2 * σ - g * r)) r := by
  have h := ((hasDerivAt_pow 2 r).const_mul (4 * π * σ)).sub
    ((hasDerivAt_pow 3 r).const_mul (4 * π / 3 * g))
  refine h.congr_deriv ?_
  norm_num
  ring

theorem continuous_dropWork (σ g : ℝ) : Continuous (dropWork σ g) :=
  continuous_iff_continuousAt.2 fun r => (hasDerivAt_dropWork σ g r).continuousAt

theorem criticalDropRadius_pos (hσ : 0 < σ) (hg : 0 < g) : 0 < criticalDropRadius σ g :=
  div_pos (mul_pos two_pos hσ) hg

/-- Below the critical radius a drop needs more work the larger it is. -/
theorem strictMonoOn_dropWork (hg : 0 < g) :
    StrictMonoOn (dropWork σ g) (Icc 0 (criticalDropRadius σ g)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_dropWork σ g).continuousOn
    fun r hr => ?_
  rw [interior_Icc] at hr
  rw [(hasDerivAt_dropWork σ g r).deriv]
  have h : g * r < 2 * σ := by
    have := (lt_div_iff₀ hg).1 hr.2
    linarith
  exact mul_pos (mul_pos (by positivity) hr.1) (sub_pos.2 h)

/-- Beyond the critical radius a drop needs less work the larger it is. -/
theorem strictAntiOn_dropWork (hσ : 0 ≤ σ) (hg : 0 < g) :
    StrictAntiOn (dropWork σ g) (Ici (criticalDropRadius σ g)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (continuous_dropWork σ g).continuousOn
    fun r hr => ?_
  rw [interior_Ici] at hr
  rw [(hasDerivAt_dropWork σ g r).deriv]
  have h : 2 * σ < g * r := by
    have := (div_lt_iff₀ hg).1 hr
    linarith
  have hr0 : 0 < r := (div_nonneg (mul_nonneg two_pos.le hσ) hg.le).trans_lt hr
  exact mul_neg_of_pos_of_neg (mul_pos (by positivity) hr0) (sub_neg.2 h)

/-- The work of forming a large drop is arbitrarily negative. -/
theorem tendsto_dropWork_atTop (σ : ℝ) (hg : 0 < g) : Tendsto (dropWork σ g) atTop atBot := by
  have h : Tendsto (fun r : ℝ => 4 * π * σ - 4 * π / 3 * g * r) atTop atBot := by
    have h1 := (tendsto_id (α := ℝ) (x := atTop)).const_mul_atTop
      (show (0 : ℝ) < 4 * π / 3 * g by positivity)
    exact tendsto_atBot_add_const_left _ (4 * π * σ) (tendsto_neg_atTop_atBot.comp h1)
  refine (h.atBot_mul_atTop₀ (tendsto_pow_atTop (two_ne_zero))).congr fun r => ?_
  rw [dropWork]
  ring

/-- **The barrier**: the work at the critical radius. -/
theorem dropWork_criticalDropRadius (hg : g ≠ 0) :
    dropWork σ g (criticalDropRadius σ g) = nucleationBarrier σ g := by
  rw [dropWork, criticalDropRadius, nucleationBarrier]
  field_simp
  ring

/-- No drop needs more work than the critical one. -/
theorem dropWork_le_barrier (hσ : 0 ≤ σ) (hg : 0 < g) {r : ℝ} (hr : 0 ≤ r) :
    dropWork σ g r ≤ nucleationBarrier σ g := by
  rw [← dropWork_criticalDropRadius hg.ne']
  have hc : 0 ≤ criticalDropRadius σ g := div_nonneg (mul_nonneg two_pos.le hσ) hg.le
  rcases le_total r (criticalDropRadius σ g) with h | h
  · exact (strictMonoOn_dropWork hg).monotoneOn ⟨hr, h⟩ ⟨hc, le_rfl⟩ h
  · exact (strictAntiOn_dropWork hσ hg).antitoneOn self_mem_Ici h h

end PhysicsMath.StatisticalMechanics.Nucleation

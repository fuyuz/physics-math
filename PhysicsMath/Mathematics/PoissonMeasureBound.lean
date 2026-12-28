module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The Poisson kernel on the line and bounded densities

The integral of the Poisson kernel `η/((t - a)² + η²)` is `π`. Conversely, a finite measure whose
Poisson integrals are bounded by `π c` has a density at most `c`.

## Main results
- `lintegral_poisson_kernel`
- `measure_le_of_lintegral_poisson_le`

## References
- M. Aizenman, S. Warzel, *Random Operators*, Graduate Studies in Mathematics 168, AMS (2015),
  Appendix B
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Filter Set Real
open scoped ENNReal Topology

/-- The change of variables `t = a + η u` for the Lebesgue integral on the line. -/
theorem lintegral_comp_add_mul (g : ℝ → ℝ≥0∞) (hg : Measurable g) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∫⁻ t, g t = ENNReal.ofReal η * ∫⁻ u, g (a + η * u) := by
  have h1 : ∫⁻ u, g (a + η * u) = ENNReal.ofReal η⁻¹ * ∫⁻ t, g (a + t) := by
    rw [← lintegral_map (f := fun t => g (a + t)) (by fun_prop) (measurable_const_mul η),
      Real.map_volume_mul_left hη.ne', lintegral_smul_measure, smul_eq_mul,
      abs_of_pos (inv_pos.2 hη)]
  rw [h1, lintegral_add_left_eq_self g a, ← mul_assoc, ← ENNReal.ofReal_mul hη.le,
    mul_inv_cancel₀ hη.ne', ENNReal.ofReal_one, one_mul]

private theorem lintegral_inv_one_add_sq :
    ∫⁻ u : ℝ, ENNReal.ofReal (1 + u ^ 2)⁻¹ = ENNReal.ofReal π := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq
    (ae_of_all _ fun u => by positivity), integral_univ_inv_one_add_sq]

/-- The Poisson kernel after the change of variables. -/
private theorem poisson_kernel_add_mul (a u : ℝ) {η : ℝ} (hη : 0 < η) :
    ENNReal.ofReal η * ENNReal.ofReal (η / ((a + η * u - a) ^ 2 + η ^ 2))
      = ENNReal.ofReal (1 + u ^ 2)⁻¹ := by
  rw [← ENNReal.ofReal_mul hη.le]
  congr 1
  have h : (0 : ℝ) < 1 + u ^ 2 := by positivity
  rw [add_sub_cancel_left, show (η * u) ^ 2 + η ^ 2 = η ^ 2 * (1 + u ^ 2) by ring]
  field_simp

/-- **The integral of the Poisson kernel** is `π`. -/
theorem lintegral_poisson_kernel (a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∫⁻ t, ENNReal.ofReal (η / ((t - a) ^ 2 + η ^ 2)) = ENNReal.ofReal π := by
  rw [lintegral_comp_add_mul _ (by fun_prop) a hη,
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_inv_one_add_sq]
  exact lintegral_congr fun u => poisson_kernel_add_mul a u hη

/-- **A measure with bounded Poisson integrals has a bounded density**: if
`∫ η/((E - E')² + η²) dm(E') ≤ π c` for all `E` and all `η > 0`, then `m ≤ c · volume`. -/
theorem measure_le_of_lintegral_poisson_le {m : Measure ℝ} [IsFiniteMeasure m] {c : ℝ≥0∞}
    (hc : c ≠ ∞) (h : ∀ E η : ℝ, 0 < η →
      ∫⁻ E', ENNReal.ofReal (η / ((E - E') ^ 2 + η ^ 2)) ∂m ≤ ENNReal.ofReal π * c)
    (B : Set ℝ) : m B ≤ c * volume B := by
  have hopen : ∀ U : Set ℝ, IsOpen U → m U ≤ c * volume U := by
    intro U hU
    set η : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹ with hη
    have hη0 : ∀ k, 0 < η k := fun k => inv_pos.2 (Nat.cast_add_one_pos k)
    have hηlim : Tendsto η atTop (𝓝 0) := by
      simpa only [hη, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    set P : ℕ → ℝ → ℝ → ℝ≥0∞ := fun k E E' =>
      ENNReal.ofReal (η k / ((E - E') ^ 2 + η k ^ 2)) with hP
    have hPm : ∀ k, Measurable (Function.uncurry (P k)) := fun k => by
      simp only [hP, Function.uncurry_def]
      fun_prop
    -- every point of `U` sees the whole kernel in the limit
    have hpt : ∀ E' ∈ U, ENNReal.ofReal π ≤ liminf (fun k => ∫⁻ E in U, P k E E') atTop := by
      intro E' hE'
      have hsub : ∀ k, ∫⁻ E in U, P k E E'
          = ∫⁻ u, U.indicator (fun _ => (1 : ℝ≥0∞)) (E' + η k * u)
              * ENNReal.ofReal (1 + u ^ 2)⁻¹ := by
        intro k
        have hPk : Measurable fun E => P k E E' := (hPm k).comp (measurable_id.prodMk
          measurable_const)
        rw [← lintegral_indicator hU.measurableSet,
          lintegral_comp_add_mul _ (hPk.indicator hU.measurableSet) E' (hη0 k),
          ← lintegral_const_mul _
            (show Measurable fun u => U.indicator (fun E => P k E E') (E' + η k * u)
            from (hPk.indicator hU.measurableSet).comp
              ((measurable_const_mul (η k)).const_add E'))]
        refine lintegral_congr fun u => ?_
        by_cases hu : E' + η k * u ∈ U
        · rw [indicator_of_mem hu, indicator_of_mem hu, one_mul, hP]
          exact poisson_kernel_add_mul E' u (hη0 k)
        · rw [indicator_of_notMem hu, indicator_of_notMem hu, mul_zero, zero_mul]
      have hlim : ∀ u : ℝ, liminf (fun k => U.indicator (fun _ => (1 : ℝ≥0∞)) (E' + η k * u)
          * ENNReal.ofReal (1 + u ^ 2)⁻¹) atTop = ENNReal.ofReal (1 + u ^ 2)⁻¹ := by
        intro u
        refine (tendsto_const_nhds.congr' ?_).liminf_eq
        have ht : Tendsto (fun k => E' + η k * u) atTop (𝓝 E') := by
          simpa using (hηlim.mul_const u).const_add E'
        filter_upwards [ht.eventually (hU.mem_nhds hE')] with k hk
        rw [indicator_of_mem hk, one_mul]
      simp only [hsub]
      rw [← lintegral_inv_one_add_sq]
      refine (lintegral_mono fun u => (hlim u).ge).trans
        (lintegral_liminf_le (u := atTop) fun k => ?_)
      exact ((measurable_const.indicator hU.measurableSet).comp (by fun_prop)).mul (by fun_prop)
    have hmain : ENNReal.ofReal π * m U ≤ ENNReal.ofReal π * (c * volume U) := by
      have hmeas : ∀ k, Measurable fun E' => ∫⁻ E in U, P k E E' := fun k =>
        (hPm k).lintegral_prod_left'
      calc ENNReal.ofReal π * m U = ∫⁻ _ in U, ENNReal.ofReal π ∂m := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ E' in U, liminf (fun k => ∫⁻ E in U, P k E E') atTop ∂m :=
          setLIntegral_mono' hU.measurableSet hpt
        _ ≤ ∫⁻ E', liminf (fun k => ∫⁻ E in U, P k E E') atTop ∂m := setLIntegral_le_lintegral _ _
        _ ≤ liminf (fun k => ∫⁻ E', (∫⁻ E in U, P k E E') ∂m) atTop :=
          lintegral_liminf_le (μ := m) (u := atTop) hmeas
        _ ≤ ENNReal.ofReal π * (c * volume U) := by
          refine liminf_le_of_le (h := fun b hb => ?_)
          obtain ⟨k, hk⟩ := hb.exists
          refine hk.trans ?_
          refine (lintegral_lintegral_swap (μ := m) (ν := volume.restrict U)
            (f := fun E' E => P k E E') ((hPm k).comp measurable_swap).aemeasurable).trans_le ?_
          rw [← mul_assoc]
          refine (lintegral_mono fun E => h E (η k) (hη0 k)).trans_eq ?_
          rw [setLIntegral_const]
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 pi_pos).ne'
      ENNReal.ofReal_ne_top).1 hmain
  have hreg : (c • volume : Measure ℝ).OuterRegular := Measure.OuterRegular.smul volume hc
  have hle : m ≤ c • volume := by
    refine Measure.le_iff.2 fun s _ => ?_
    rw [s.measure_eq_iInf_isOpen (c • volume)]
    refine le_iInf₂ fun U hsU => le_iInf fun hU => (measure_mono hsU).trans ?_
    rw [_root_.smul_apply, smul_eq_mul]
    exact hopen U hU
  calc m B ≤ (c • volume) B := hle B
    _ = c * volume B := by rw [_root_.smul_apply, smul_eq_mul]

end PhysicsMath.Mathematics

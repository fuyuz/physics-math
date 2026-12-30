module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PhysicsMath.ClassicalMechanics.Pendulum.Motion

/-!
# The area in phase space and the period

For a system with one degree of freedom and energy `p²/2 + V(q)` the area `A(E)` of the region of
energy at most `E` in the phase plane has the derivative `A'(E) = T(E)`, the period of the motion
with energy `E`. It is shown here for the harmonic oscillator and for the pendulum with a large
amplitude. The area is, up to `2π`, the action, the adiabatic invariant of `Adiabatic.lean`.

## Physical assumptions
The energy of a particle in a potential (for the pendulum per `mℓ²`, with `p = θ'`), an input
which describes the system.

## Main definitions
- `phaseArea`

## Main results
- `phaseArea_eq_integral`: `A(E) = ∫ 2√(2(E - V(q))) dq`
- `phaseArea_oscillator`, `hasDerivAt_phaseArea_oscillator`: `A = 2πE/ω`, `A' = 2π/ω`
- `hasDerivAt_phaseArea_pendulum`: `A'(E)` is `pendulumPeriod`
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology PhysicsMath.Mathematics
open PhysicsMath.ClassicalMechanics.Pendulum

namespace PhysicsMath.ClassicalMechanics.SlowChanges

/-- The area of the region `p²/2 + V(q) ≤ E` with `q ∈ s` in the plane of `(q, p)`. -/
noncomputable def phaseArea (V : ℝ → ℝ) (s : Set ℝ) (E : ℝ) : ℝ :=
  volume.real {z : ℝ × ℝ | z.1 ∈ s ∧ z.2 ^ 2 / 2 + V z.1 ≤ E}

private theorem volume_slice (V E : ℝ) :
    volume {p : ℝ | p ^ 2 / 2 + V ≤ E} = ENNReal.ofReal (2 * √(2 * (E - V))) := by
  rcases le_or_gt V E with h | h
  · have e : {p : ℝ | p ^ 2 / 2 + V ≤ E} = Icc (-√(2 * (E - V))) (√(2 * (E - V))) := by
      ext p
      rw [mem_ofPred_eq, mem_Icc, ← abs_le, le_sqrt (abs_nonneg _) (by linarith), sq_abs]
      constructor <;> intro h <;> linarith
    rw [e, volume_Icc]
    congr 1
    ring
  · have e : {p : ℝ | p ^ 2 / 2 + V ≤ E} = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      rw [mem_ofPred_eq] at hp
      linarith [sq_nonneg p]
    rw [e, sqrt_eq_zero_of_nonpos (by linarith), mul_zero, ENNReal.ofReal_zero, measure_empty]

/-- The area is the integral of the width of the region in the momentum. -/
theorem phaseArea_eq_integral {V : ℝ → ℝ} (hV : Continuous V) {s : Set ℝ} (hs : IsCompact s)
    (E : ℝ) : phaseArea V s E = ∫ q in s, 2 * √(2 * (E - V q)) := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 ∈ s ∧ z.2 ^ 2 / 2 + V z.1 ≤ E} :=
    ((hs.isClosed.preimage continuous_fst).inter (isClosed_le
      (((continuous_snd.pow 2).div_const 2).add (hV.comp continuous_fst))
      continuous_const)).measurableSet
  have slice : ∀ q, volume (Prod.mk q ⁻¹' {z : ℝ × ℝ | z.1 ∈ s ∧ z.2 ^ 2 / 2 + V z.1 ≤ E})
      = s.indicator (fun q => ENNReal.ofReal (2 * √(2 * (E - V q)))) q := fun q => by
    by_cases hq : q ∈ s
    · rw [indicator_of_mem hq, ← volume_slice]
      congr 1
      ext p
      simp [hq]
    · rw [indicator_of_notMem hq]
      convert measure_empty (μ := volume)
      ext p
      simp [hq]
  have hi : IntegrableOn (fun q => 2 * √(2 * (E - V q))) s :=
    (by fun_prop : Continuous fun q => 2 * √(2 * (E - V q))).continuousOn.integrableOn_compact hs
  rw [phaseArea, measureReal_def, Measure.volume_eq_prod, Measure.prod_apply hm]
  simp only [slice]
  rw [lintegral_indicator hs.measurableSet, ← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun q => by positivity), ENNReal.toReal_ofReal]
  exact integral_nonneg fun q => by positivity

/-! ### The harmonic oscillator -/

/-- The area of the ellipse of energy `E` of the oscillator is `2πE/ω`. -/
theorem phaseArea_oscillator {ω E : ℝ} (hω : 0 < ω) (hE : 0 ≤ E) :
    phaseArea (fun q => ω ^ 2 * q ^ 2 / 2) univ E = 2 * π * E / ω := by
  set Q := √(2 * E) / ω with hQ
  have Q0 : 0 ≤ Q := by positivity
  have hQ2 : ω ^ 2 * Q ^ 2 = 2 * E := by
    rw [hQ, div_pow, sq_sqrt (by linarith)]
    field_simp
  have e : phaseArea (fun q => ω ^ 2 * q ^ 2 / 2) univ E
      = phaseArea (fun q => ω ^ 2 * q ^ 2 / 2) (Icc (-Q) Q) E := by
    unfold phaseArea
    congr 1
    ext z
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨mem_univ _, h.2⟩⟩
    have h1 : (ω * z.1) ^ 2 ≤ (ω * Q) ^ 2 := by
      rw [mul_pow, mul_pow, hQ2]
      linarith [h.2, sq_nonneg z.2]
    have h2 := abs_le_abs_of_sq h1
    rw [abs_mul, abs_mul, abs_of_pos hω, abs_of_nonneg Q0] at h2
    exact abs_le.1 (le_of_mul_le_mul_left h2 hω)
  rw [e, phaseArea_eq_integral (by fun_prop) isCompact_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  rcases Q0.eq_or_lt with h | h
  · have : E = 0 := by
      rw [← h] at hQ2
      linarith
    rw [← h, this]
    simp
  have f : ∀ q, 2 * √(2 * (E - ω ^ 2 * q ^ 2 / 2))
      = 2 * √(2 * E) * √(1 - (q / Q) ^ 2) := fun q => by
    have h2E : 0 ≤ 2 * E := by linarith
    rw [mul_assoc, ← sqrt_mul h2E]
    congr 2
    have : 2 * E * (q / Q) ^ 2 = ω ^ 2 * q ^ 2 := by
      have := h.ne'
      rw [← hQ2]
      field_simp
    linear_combination this
  simp only [f]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun x => √(1 - x ^ 2)) h.ne', neg_div,
    div_self h.ne', integral_sqrt_one_sub_sq, smul_eq_mul, hQ]
  have := mul_self_sqrt (by linarith : 0 ≤ 2 * E)
  field_simp
  linear_combination this
where
  abs_le_abs_of_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) : |a| ≤ |b| := sq_le_sq.1 h

/-- The derivative of the area of the oscillator is the period `2π/ω`. -/
theorem hasDerivAt_phaseArea_oscillator {ω E : ℝ} (hω : 0 < ω) (hE : 0 < E) :
    HasDerivAt (phaseArea (fun q => ω ^ 2 * q ^ 2 / 2) univ) (2 * π / ω) E := by
  have h : HasDerivAt (fun E => 2 * π * E / ω) (2 * π / ω) E := by
    simpa using ((hasDerivAt_id E).const_mul (2 * π)).div_const ω
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hE] with x hx
  exact phaseArea_oscillator hω (le_of_lt hx)

/-! ### The pendulum -/

private theorem radicand_pos {m : ℝ} (hm : m < 1) (h0 : 0 ≤ m) (ψ : ℝ) : 0 < 1 - m * sin ψ ^ 2 :=
  sub_pos.2 ((mul_le_of_le_one_right h0 (sin_sq_le_one ψ)).trans_lt hm)

/-- `∫₀^{π/2} m cos²ψ/√(1 - m sin²ψ) dψ` has the derivative `K(m)/2`. -/
private theorem hasDerivAt_areaIntegral {m : ℝ} (h0 : 0 < m) (h1 : m < 1) :
    HasDerivAt (fun m => ∫ ψ in (0 : ℝ)..π / 2, m * cos ψ ^ 2 * (√(1 - m * sin ψ ^ 2))⁻¹)
      ((∫ ψ in (0 : ℝ)..π / 2, (√(1 - m * sin ψ ^ 2))⁻¹) / 2) m := by
  set b := (m + 1) / 2 with hb
  have mb : m < b := by
    rw [hb]
    linarith
  have b1 : b < 1 := by
    rw [hb]
    linarith
  set F' := fun x ψ : ℝ => cos ψ ^ 2 * (1 - x * sin ψ ^ 2 / 2) / √(1 - x * sin ψ ^ 2) ^ 3 with hF'
  have cont : ∀ x, 0 ≤ x → x < 1 →
      Continuous fun ψ => x * cos ψ ^ 2 * (√(1 - x * sin ψ ^ 2))⁻¹ := fun x x0 x1 =>
    (by fun_prop : Continuous fun ψ => x * cos ψ ^ 2).mul
      ((by fun_prop : Continuous fun ψ => √(1 - x * sin ψ ^ 2)).inv₀
        fun ψ => (sqrt_pos.2 (radicand_pos x1 x0 ψ)).ne')
  have cont' : Continuous (F' m) :=
    (by fun_prop : Continuous fun ψ => cos ψ ^ 2 * (1 - m * sin ψ ^ 2 / 2)).div₀ (by fun_prop)
      fun ψ => pow_ne_zero 3 (sqrt_pos.2 (radicand_pos h1 h0.le ψ)).ne'
  have nhds : Ioo 0 b ∈ 𝓝 m := Ioo_mem_nhds h0 mb
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := (0 : ℝ)) (b := π / 2) (x₀ := m)
    (F := fun x ψ => x * cos ψ ^ 2 * (√(1 - x * sin ψ ^ 2))⁻¹) (F' := F')
    (bound := fun _ => (√(1 - b) ^ 3)⁻¹) (s := Ioo 0 b) nhds
    (by
      filter_upwards [nhds] with x hx
      exact (cont x hx.1.le (hx.2.trans b1)).aestronglyMeasurable)
    ((cont m h0.le h1).intervalIntegrable _ _) cont'.aestronglyMeasurable
    (Eventually.of_forall fun ψ _ x hx => by
      have x1 := hx.2.trans b1
      have r := radicand_pos x1 hx.1.le ψ
      have low : 1 - b ≤ 1 - x * sin ψ ^ 2 :=
        sub_le_sub_left ((mul_le_of_le_one_right hx.1.le (sin_sq_le_one ψ)).trans hx.2.le) _
      have q0 : 0 ≤ x * sin ψ ^ 2 := mul_nonneg hx.1.le (sq_nonneg _)
      have num : |cos ψ ^ 2 * (1 - x * sin ψ ^ 2 / 2)| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith))]
        exact (mul_le_mul (cos_sq_le_one ψ) (by linarith : 1 - x * sin ψ ^ 2 / 2 ≤ 1)
          (by linarith) zero_le_one).trans_eq (one_mul 1)
      have den : √(1 - b) ^ 3 ≤ √(1 - x * sin ψ ^ 2) ^ 3 :=
        pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt low) 3
      have d0 : 0 < √(1 - b) ^ 3 := pow_pos (sqrt_pos.2 (sub_pos.2 b1)) 3
      rw [norm_eq_abs, hF', abs_div, abs_of_pos (pow_pos (sqrt_pos.2 r) 3), inv_eq_one_div]
      exact div_le_div₀ zero_le_one num d0 den)
    intervalIntegrable_const
    (Eventually.of_forall fun ψ _ x hx => by
      have r := radicand_pos (hx.2.trans b1) hx.1.le ψ
      have hs := (sqrt_pos.2 r).ne'
      have hr := ((hasDerivAt_mul_const (sin ψ ^ 2)).const_sub 1 (x := x)).sqrt r.ne'
      refine (((hasDerivAt_mul_const (cos ψ ^ 2)).mul (hr.inv hs))).congr_deriv ?_
      have sq := sq_sqrt r.le
      simp only [hF', Pi.inv_apply]
      field_simp
      rw [sq]
      ring)
  refine key.2.congr_deriv ?_
  -- the difference is the derivative of `sin ψ cos ψ/√(1 - m sin²ψ)`
  set g := fun ψ => sin ψ * cos ψ / √(1 - m * sin ψ ^ 2) with hg
  have dg : ∀ ψ, HasDerivAt g (2 * F' m ψ - (√(1 - m * sin ψ ^ 2))⁻¹) ψ := fun ψ => by
    have r := radicand_pos h1 h0.le ψ
    have hs := (sqrt_pos.2 r).ne'
    have hr := ((((hasDerivAt_sin ψ).pow 2).const_mul m).const_sub 1).sqrt r.ne'
    refine (((hasDerivAt_sin ψ).mul (hasDerivAt_cos ψ)).div hr hs).congr_deriv ?_
    have sq := sq_sqrt r.le
    have c := cos_sq' ψ
    simp only [hF', Pi.mul_apply, Pi.pow_apply]
    generalize √(1 - m * sin ψ ^ 2) = w at hs sq ⊢
    push_cast
    field_simp
    rw [c]
    linear_combination (2 * (1 - sin ψ ^ 2)) * sq
  have ci : Continuous fun ψ => (√(1 - m * sin ψ ^ 2))⁻¹ :=
    (by fun_prop : Continuous fun ψ => √(1 - m * sin ψ ^ 2)).inv₀
      fun ψ => (sqrt_pos.2 (radicand_pos h1 h0.le ψ)).ne'
  have i1 : IntervalIntegrable (fun ψ => 2 * F' m ψ) volume 0 (π / 2) :=
    (continuous_const.mul cont').intervalIntegrable _ _
  have i2 := ci.intervalIntegrable (μ := volume) 0 (π / 2)
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ψ _ => dg ψ) (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul] at z
  have g0 : g (π / 2) - g 0 = 0 := by simp [hg]
  rw [g0] at z
  linarith

/-- The area for the pendulum at the energy `2ν² m` as an elliptic integral. -/
private theorem phaseArea_pendulum {ν m : ℝ} (hν : 0 < ν) (h0 : 0 < m) (h1 : m < 1) :
    phaseArea (fun q => ν ^ 2 * (1 - cos q)) (Icc (-π) π) (2 * ν ^ 2 * m)
      = 16 * ν * ∫ ψ in (0 : ℝ)..π / 2, m * cos ψ ^ 2 * (√(1 - m * sin ψ ^ 2))⁻¹ := by
  set k := √m with hk
  have k0 : 0 < k := sqrt_pos.2 h0
  have k1 : k < 1 := (sqrt_lt' one_pos).2 (by rwa [one_pow])
  have k2 : k ^ 2 = m := sq_sqrt h0.le
  set f := fun q : ℝ => 4 * ν * √(m - sin (q / 2) ^ 2) with hf
  have cf : Continuous f := by fun_prop
  have integrand : ∀ q, 2 * √(2 * (2 * ν ^ 2 * m - ν ^ 2 * (1 - cos q))) = f q := fun q => by
    have c : cos q = 1 - 2 * sin (q / 2) ^ 2 := by
      have := cos_two_mul' (q / 2)
      rw [mul_div_cancel₀ q two_ne_zero, cos_sq'] at this
      linear_combination this
    rw [show 2 * (2 * ν ^ 2 * m - ν ^ 2 * (1 - cos q)) = (2 * ν) ^ 2 * (m - sin (q / 2) ^ 2) by
      rw [c]
      ring, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity), hf]
    ring
  set φ := fun ψ => 2 * arcsin (k * sin ψ) with hφ
  have small : ∀ ψ, -1 < k * sin ψ ∧ k * sin ψ < 1 := fun ψ => by
    refine abs_lt.1 ?_
    rw [abs_mul, abs_of_pos k0]
    exact (mul_le_of_le_one_right k0.le (abs_sin_le_one ψ)).trans_lt k1
  set θ₀ := φ (π / 2) with hθ₀
  have θe : θ₀ = 2 * arcsin k := by simp [hθ₀, hφ]
  have θ0 : 0 ≤ θ₀ := by
    rw [θe]
    exact mul_nonneg zero_le_two (arcsin_nonneg.2 k0.le)
  have θπ : θ₀ ≤ π := by
    rw [θe]
    linarith [arcsin_le_pi_div_two k]
  -- outside the turning points the integrand vanishes
  have out : ∀ q, θ₀ ≤ |q| → |q| ≤ π → f q = 0 := fun q hq hq' => by
    have h : k ≤ sin (|q| / 2) := by
      have a : arcsin k ≤ |q| / 2 := by
        rw [θe] at hq
        linarith
      exact (arcsin_le_iff_le_sin ⟨by linarith, k1.le⟩
        ⟨by linarith [abs_nonneg q, pi_pos], by linarith⟩).1 a
    have e : sin (q / 2) ^ 2 = sin (|q| / 2) ^ 2 := by
      rcases abs_choice q with h | h <;> rw [h]
      rw [neg_div, sin_neg, neg_sq]
    have : m ≤ sin (q / 2) ^ 2 := by
      rw [e, ← k2]
      exact pow_le_pow_left₀ k0.le h 2
    simp only [hf]
    rw [sqrt_eq_zero_of_nonpos (by linarith), mul_zero]
  have whole : ∫ q in (-π)..π, f q = 2 * ∫ q in (0 : ℝ)..θ₀, f q := by
    have i := fun a b => cf.intervalIntegrable (μ := volume) a b
    have z1 : ∫ q in (-π)..-θ₀, f q = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      intro q hq
      rw [uIcc_of_le (neg_le_neg θπ)] at hq
      have a : |q| = -q := abs_of_nonpos (by linarith [hq.2])
      exact out q (by linarith [hq.2]) (by linarith [hq.1])
    have z2 : ∫ q in θ₀..π, f q = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      intro q hq
      rw [uIcc_of_le θπ] at hq
      have a : |q| = q := abs_of_nonneg (θ0.trans hq.1)
      exact out q (by linarith [hq.1]) (by linarith [hq.2])
    have even : ∫ q in -θ₀..0, f q = ∫ q in (0 : ℝ)..θ₀, f q := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := θ₀) f
      rw [neg_zero] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun q _ => ?_
      simp only [hf, neg_div, sin_neg, neg_sq]
    rw [← intervalIntegral.integral_add_adjacent_intervals (i (-π) (-θ₀)) (i (-θ₀) π),
      ← intervalIntegral.integral_add_adjacent_intervals (i (-θ₀) 0) (i 0 π),
      ← intervalIntegral.integral_add_adjacent_intervals (i 0 θ₀) (i θ₀ π), z1, z2, even]
    ring
  -- the substitution `sin(q/2) = k sin ψ`
  have dφ : ∀ ψ, HasDerivAt φ (2 * (k * cos ψ / √(1 - (k * sin ψ) ^ 2))) ψ := fun ψ => by
    have h := (hasDerivAt_arcsin (small ψ).1.ne' (small ψ).2.ne).comp ψ
      ((hasDerivAt_sin ψ).const_mul k)
    refine (h.const_mul 2).congr_deriv ?_
    ring
  have cφ' : Continuous fun ψ => 2 * (k * cos ψ / √(1 - (k * sin ψ) ^ 2)) :=
    continuous_const.mul ((by fun_prop : Continuous fun ψ => k * cos ψ).div₀ (by fun_prop)
      fun ψ => (sqrt_pos.2 (by
        have := (sq_lt_one_iff_abs_lt_one _).2 (abs_lt.2 (small ψ))
        linarith)).ne')
  have sub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π / 2) (g := f)
    (fun ψ _ => dφ ψ) cφ'.continuousOn cf
  have φ0 : φ 0 = 0 := by simp [hφ]
  rw [φ0, ← hθ₀] at sub
  rw [phaseArea_eq_integral (by fun_prop) isCompact_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  simp only [integrand]
  rw [whole, ← sub, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ψ hψ => ?_
  rw [uIcc_of_le pi_div_two_pos.le] at hψ
  have c0 : 0 ≤ cos ψ := cos_nonneg_of_mem_Icc ⟨by linarith [hψ.1, pi_pos], hψ.2⟩
  have s : sin (φ ψ / 2) = k * sin ψ := by
    rw [hφ]
    simp only [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    exact sin_arcsin (small ψ).1.le (small ψ).2.le
  have root : √(m - sin (φ ψ / 2) ^ 2) = k * cos ψ := by
    rw [s, ← k2, show k ^ 2 - (k * sin ψ) ^ 2 = (k * cos ψ) ^ 2 by
      rw [mul_pow, mul_pow, cos_sq']
      ring]
    exact sqrt_sq (mul_nonneg k0.le c0)
  have den : (k * sin ψ) ^ 2 = m * sin ψ ^ 2 := by rw [mul_pow, k2]
  simp only [Function.comp_apply, hf, root, den]
  rw [← k2]
  ring

/-- **The derivative of the area is the period** for the pendulum: at the energy
`ν²(1 - cos θ₀)` of the motion which starts at rest from `θ₀` it is `pendulumPeriod ν θ₀`. -/
theorem hasDerivAt_phaseArea_pendulum {ν θ₀ : ℝ} (hν : 0 < ν) (hθ : θ₀ ∈ Ioo 0 π) :
    HasDerivAt (phaseArea (fun q => ν ^ 2 * (1 - cos q)) (Icc (-π) π)) (pendulumPeriod ν θ₀)
      (ν ^ 2 * (1 - cos θ₀)) := by
  set m := sin (θ₀ / 2) ^ 2 with hm
  have m1 : m < 1 := sin_half_sq_lt_one ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have m0 : 0 < m := pow_pos (sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
    (by linarith [hθ.2, pi_pos])) 2
  have c : cos θ₀ = 1 - 2 * m := by
    have := cos_two_mul' (θ₀ / 2)
    rw [mul_div_cancel₀ θ₀ two_ne_zero, cos_sq'] at this
    rw [hm]
    linear_combination this
  have E : ν ^ 2 * (1 - cos θ₀) = 2 * ν ^ 2 * m := by
    rw [c]
    ring
  have d : 0 < 2 * ν ^ 2 := by positivity
  have em : 2 * ν ^ 2 * m / (2 * ν ^ 2) = m := mul_div_cancel_left₀ _ d.ne'
  have pm : pendulumPeriod ν θ₀
      = 4 * (∫ ψ in (0 : ℝ)..π / 2, (√(1 - m * sin ψ ^ 2))⁻¹) / ν := by
    rw [pendulumPeriod, ellipticF, hm]
  clear_value m
  set G := fun m => ∫ ψ in (0 : ℝ)..π / 2, m * cos ψ ^ 2 * (√(1 - m * sin ψ ^ 2))⁻¹ with hG
  have h : HasDerivAt G ((∫ ψ in (0 : ℝ)..π / 2, (√(1 - m * sin ψ ^ 2))⁻¹) / 2)
      (2 * ν ^ 2 * m / (2 * ν ^ 2)) := by
    rw [em]
    exact hasDerivAt_areaIntegral m0 m1
  have hx : HasDerivAt (fun x : ℝ => x / (2 * ν ^ 2)) (1 / (2 * ν ^ 2)) (2 * ν ^ 2 * m) :=
    (hasDerivAt_id _).div_const _
  have h2 : HasDerivAt (fun x => 16 * ν * G (x / (2 * ν ^ 2))) (pendulumPeriod ν θ₀)
      (2 * ν ^ 2 * m) := by
    refine ((h.comp (2 * ν ^ 2 * m) hx).const_mul (16 * ν)).congr_deriv ?_
    rw [pm]
    have := hν.ne'
    field_simp
    ring
  have ev : phaseArea (fun q => ν ^ 2 * (1 - cos q)) (Icc (-π) π)
      =ᶠ[𝓝 (2 * ν ^ 2 * m)] fun x => 16 * ν * G (x / (2 * ν ^ 2)) := by
    have nhds : Ioo 0 (2 * ν ^ 2) ∈ 𝓝 (2 * ν ^ 2 * m) :=
      Ioo_mem_nhds (mul_pos d m0) (mul_lt_of_lt_one_right d m1)
    filter_upwards [nhds] with x hx
    have e := phaseArea_pendulum hν (div_pos hx.1 d) ((div_lt_one d).2 hx.2)
    rwa [mul_div_cancel₀ x d.ne'] at e
  rw [E]
  exact h2.congr_of_eventuallyEq ev

end PhysicsMath.ClassicalMechanics.SlowChanges

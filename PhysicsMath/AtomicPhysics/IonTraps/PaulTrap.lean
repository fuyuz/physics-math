module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import PhysicsMath.CondensedMatter.Electrons.Hill
public import PhysicsMath.Mathematics.HillWeakCoefficient

/-!
# The Paul trap: an oscillating field traps what a static one cannot

A static quadrupole potential pushes the ion away in one direction (`PenningTrap.lean`). If its
sign oscillates, the equation of motion in one direction is Hill's equation

`x'' + ε V(t) x = 0`,

with `V` continuous, `T`-periodic, of mean zero and not identically zero; `ε` is the amplitude of
the field. Let `D(ε)` be the trace of the map over one period and `U` the primitive of `V` with
mean zero. Then

`(2 - D(ε))/ε² → T ∫₀ᵀ U²`,

so for every small `ε ≠ 0` **all motions are bounded**: the force vanishes on average, but the ion
oscillates slowly, with the frequency `θ/T ≈ |ε| √(⟨U²⟩)` of the Floquet angle `θ`. The same
holds for `-ε`, the other axis of a quadrupole field, so both directions are stable at once. For
Mathieu's equation `x'' - 2q cos(2t) x = 0` one gets `(2 - D(q))/q² → π²/2`.

## Physical assumptions
- Input: Newton's equation for an ion in an oscillating quadrupole potential, one direction at a
  time, without space charge or damping.

## Not covered
The boundary of the stability region for a large amplitude, a static field added (the full
stability diagram), the pseudopotential as an approximation of the motion itself.

## Main definitions
- `paulDiscriminant`

## Main results
- `tendsto_paulDiscriminant`
- `eventually_paul_stable`: **bounded motion for small amplitudes, in both directions**
- `tendsto_secular_frequency`: the slow frequency
- `tendsto_mathieuDiscriminant`

## References
- W. Paul, *Electromagnetic traps for charged and neutral particles*, Rev. Mod. Phys. **62**, 531
  (1990)
-/

@[expose] public section

open Set Filter MeasureTheory Real
open scoped Topology

namespace PhysicsMath.AtomicPhysics.IonTraps

open CondensedMatter.Electrons Mathematics

variable {V U : ℝ → ℝ} {T : ℝ}

/-- The potential of Hill's operator that gives `x'' + ε V x = 0` at the energy zero. -/
theorem continuous_paulDrive (hV : Continuous V) (ε : ℝ) :
    Continuous fun t => -(ε * V t) :=
  (hV.const_smul ε).neg

/-- The trace of the map over one period of `x'' + ε V x = 0`. -/
noncomputable def paulDiscriminant (hV : Continuous V) (T ε : ℝ) : ℝ :=
  discriminant 0 (continuous_paulDrive hV ε) T

/-- A solution with a real initial condition has the real part as a solution. -/
private theorem hasDerivAt_re_of_isHillSolution {W : ℝ → ℝ} {ψ : ℝ → ℂ}
    (h : IsHillSolution W 0 ψ) :
    (∀ t, HasDerivAt (fun t => (ψ t).re) (deriv ψ t).re t) ∧
      ∀ t, HasDerivAt (fun t => (deriv ψ t).re) (W t * (ψ t).re) t := by
  refine ⟨fun t => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt t), fun t => ?_⟩
  have d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.equation t)
  refine d.congr_deriv ?_
  rw [sub_zero, Complex.reCLM_apply, Complex.re_ofReal_mul]

/-- `(2 - D(ε))/ε² → T ∫₀ᵀ U²`, where `U` is the primitive of `V` with mean zero. -/
theorem tendsto_paulDiscriminant (hV : Continuous V) (hT : 0 < T)
    (hU : ∀ t, HasDerivAt U (V t) t) (hV0 : ∫ t in (0 : ℝ)..T, V t = 0)
    (hU0 : ∫ t in (0 : ℝ)..T, U t = 0) :
    Tendsto (fun ε => (2 - paulDiscriminant hV T ε) / ε ^ 2) (𝓝[≠] 0)
      (𝓝 (T * ∫ t in (0 : ℝ)..T, U t ^ 2)) := by
  set c : ℝ → ℝ → ℂ := fun ε => cosSolution 0 (continuous_paulDrive hV ε) with hc
  set s : ℝ → ℝ → ℂ := fun ε => sinSolution 0 (continuous_paulDrive hV ε) with hs
  have hc' : ∀ ε, IsHillSolution (fun t => -(ε * V t)) 0 (c ε) := fun ε =>
    isHillSolution_cos 0 (continuous_paulDrive hV ε)
  have hs' : ∀ ε, IsHillSolution (fun t => -(ε * V t)) 0 (s ε) := fun ε =>
    isHillSolution_sin 0 (continuous_paulDrive hV ε)
  have init : ∀ ε, c ε 0 = 1 ∧ deriv (c ε) 0 = 0 ∧ s ε 0 = 0 ∧ deriv (s ε) 0 = 1 := fun ε =>
    ⟨(exists_isHillSolution (continuous_paulDrive hV ε) 0 1 0).choose_spec.2.1,
      (exists_isHillSolution (continuous_paulDrive hV ε) 0 1 0).choose_spec.2.2,
      (exists_isHillSolution (continuous_paulDrive hV ε) 0 0 1).choose_spec.2.1,
      (exists_isHillSolution (continuous_paulDrive hV ε) 0 0 1).choose_spec.2.2⟩
  have eq : ∀ ε, paulDiscriminant hV T ε = (c ε T).re + (deriv (s ε) T).re := by
    intro ε
    simp only [paulDiscriminant, discriminant, monodromy, Matrix.trace_fin_two_of,
      Complex.add_re, hc, hs]
  simp only [eq]
  refine tendsto_two_sub_trace_div_sq (C := fun ε t => (c ε t).re)
    (C' := fun ε t => (deriv (c ε) t).re) (S := fun ε t => (s ε t).re)
    (S' := fun ε t => (deriv (s ε) t).re) hV hT hU hV0 hU0
    (fun ε => (hasDerivAt_re_of_isHillSolution (hc' ε)).1)
    (fun ε t => ((hasDerivAt_re_of_isHillSolution (hc' ε)).2 t).congr_deriv (by ring))
    (fun ε => (hasDerivAt_re_of_isHillSolution (hs' ε)).1)
    (fun ε t => ((hasDerivAt_re_of_isHillSolution (hs' ε)).2 t).congr_deriv (by ring))
    (fun ε => ?_) (fun ε => ?_) (fun ε => ?_) fun ε => ?_
  · rw [(init ε).1, Complex.one_re]
  · rw [(init ε).2.1, Complex.zero_re]
  · rw [(init ε).2.2.1, Complex.zero_re]
  · rw [(init ε).2.2.2, Complex.one_re]

/-- If `V` is periodic and not identically zero, the limit is positive. -/
theorem integral_sq_primitive_pos (hV : Continuous V) (hT : 0 < T) (per : Function.Periodic V T)
    (hne : ∃ t, V t ≠ 0) (hU : ∀ t, HasDerivAt U (V t) t) :
    0 < ∫ t in (0 : ℝ)..T, U t ^ 2 := by
  have cU : Continuous U := continuous_iff_continuousAt.2 fun t => (hU t).continuousAt
  by_cases h : ∃ t ∈ Icc 0 T, U t ≠ 0
  · obtain ⟨t, ht, h⟩ := h
    exact intervalIntegral.integral_pos hT (cU.pow 2).continuousOn (fun _ _ => sq_nonneg _)
      ⟨t, ht, pow_two_pos_of_ne_zero h⟩
  · push Not at h
    have V0 : EqOn V (fun _ => 0) (Ioo 0 T) := fun t ht => by
      have e : U =ᶠ[𝓝 t] fun _ => 0 :=
        mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun x hx => h x (Ioo_subset_Icc_self hx)
      exact (hU t).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq e)
    have V1 : EqOn V (fun _ => 0) (Icc 0 T) := by
      have := V0.closure hV continuous_const
      rwa [closure_Ioo hT.ne] at this
    obtain ⟨t, ht⟩ := hne
    obtain ⟨y, hy, e⟩ := per.exists_mem_Ico₀ hT t
    exact absurd (e.trans (V1 (Ico_subset_Icc_self hy))) ht

/-- For a small amplitude `|D| < 2`. -/
theorem eventually_abs_paulDiscriminant_lt (hV : Continuous V) (hT : 0 < T)
    (per : Function.Periodic V T) (hne : ∃ t, V t ≠ 0)
    (hV0 : ∫ t in (0 : ℝ)..T, V t = 0) :
    ∀ᶠ ε in 𝓝[≠] 0, |paulDiscriminant hV T ε| < 2 := by
  obtain ⟨U, hU, hU0⟩ := exists_primitive_integral_eq_zero hV hT.ne'
  have lim := tendsto_paulDiscriminant hV hT hU hV0 hU0
  set A := T * ∫ t in (0 : ℝ)..T, U t ^ 2 with hA
  have A0 : 0 < A := mul_pos hT (integral_sq_primitive_pos hV hT per hne hU)
  have small : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ^ 2 * (A + 1) < 4 := by
    have c : Continuous fun ε : ℝ => ε ^ 2 * (A + 1) := by fun_prop
    have h := c.tendsto 0
    rw [zero_pow two_ne_zero, zero_mul] at h
    exact (h.eventually_lt_const (by norm_num : (0 : ℝ) < 4)).filter_mono nhdsWithin_le_nhds
  filter_upwards [lim.eventually_const_lt A0, lim.eventually_lt_const (lt_add_one A), small,
    self_mem_nhdsWithin] with ε h1 h2 h3 h4
  have e : 0 < ε ^ 2 := pow_two_pos_of_ne_zero h4
  rw [lt_div_iff₀ e, zero_mul] at h1
  rw [div_lt_iff₀ e, mul_comm] at h2
  rw [abs_lt]
  constructor <;> linarith

/-- **The Paul trap**: for every small amplitude `ε ≠ 0`, all solutions of `x'' + εVx = 0` and
all solutions of `y'' - εVy = 0` are bounded. -/
theorem eventually_paul_stable (hV : Continuous V) (hT : 0 < T) (per : Function.Periodic V T)
    (hne : ∃ t, V t ≠ 0) (hV0 : ∫ t in (0 : ℝ)..T, V t = 0) :
    ∀ᶠ ε in 𝓝[≠] 0, (∀ x, IsHillSolution (fun t => -(ε * V t)) 0 x → ∃ C, ∀ t, ‖x t‖ ≤ C) ∧
      ∀ y, IsHillSolution (fun t => -(-ε * V t)) 0 y → ∃ C, ∀ t, ‖y t‖ ≤ C := by
  have one : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ x, IsHillSolution (fun t => -(ε * V t)) 0 x →
      ∃ C, ∀ t, ‖x t‖ ≤ C := by
    filter_upwards [eventually_abs_paulDiscriminant_lt hV hT per hne hV0] with ε h
    have hp : Function.Periodic (fun t => -(ε * V t)) T := fun t => by
      simp only [per t]
    obtain ⟨-, -, -, -, -, -, -, -, bounded⟩ :=
      exists_bloch_basis (continuous_paulDrive hV ε) hp hT.ne' h
    exact bounded
  have neg : Tendsto (fun ε : ℝ => -ε) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (continuous_neg (G := ℝ)).tendsto 0
      rw [neg_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε h
      exact neg_ne_zero.2 h
  exact one.and (neg.eventually one)

/-- **The slow oscillation**: for a small amplitude there is a Bloch solution
`x(t + T) = e^{iθ} x(t)` with `θ = arccos(D/2)`, and `θ/(T|ε|) → √(∫₀ᵀ U²/T)`. -/
theorem tendsto_secular_frequency (hV : Continuous V) (hT : 0 < T)
    (per : Function.Periodic V T) (hne : ∃ t, V t ≠ 0) (hU : ∀ t, HasDerivAt U (V t) t)
    (hV0 : ∫ t in (0 : ℝ)..T, V t = 0) (hU0 : ∫ t in (0 : ℝ)..T, U t = 0) :
    (∀ᶠ ε in 𝓝[≠] 0, ∃ x, IsHillSolution (fun t => -(ε * V t)) 0 x ∧ x ≠ 0 ∧
      ∀ t, x (t + T) = Complex.exp (arccos (paulDiscriminant hV T ε / 2) * Complex.I) * x t) ∧
    Tendsto (fun ε => arccos (paulDiscriminant hV T ε / 2) / (T * |ε|)) (𝓝[≠] 0)
      (𝓝 √((∫ t in (0 : ℝ)..T, U t ^ 2) / T)) := by
  have stable := eventually_abs_paulDiscriminant_lt hV hT per hne hV0
  constructor
  · filter_upwards [stable] with ε h
    have hp : Function.Periodic (fun t => -(ε * V t)) T := fun t => by
      simp only [per t]
    obtain ⟨θ, hθ, hcos, x, hx, shift, independent, -⟩ :=
      exists_bloch_basis (continuous_paulDrive hV ε) hp hT.ne' h
    have e : arccos (paulDiscriminant hV T ε / 2) = θ := by
      rw [paulDiscriminant, ← hcos, mul_div_cancel_left₀ _ (two_ne_zero' ℝ),
        arccos_cos hθ.1.le hθ.2.le]
    refine ⟨x, hx, fun h0 => ?_, fun t => by rw [e]; exact shift t⟩
    exact one_ne_zero (independent 1 0 fun t => by simp [h0]).1
  · set I := ∫ t in (0 : ℝ)..T, U t ^ 2 with hI
    have I0 : 0 < I := integral_sq_primitive_pos hV hT per hne hU
    have lim := tendsto_paulDiscriminant hV hT hU hV0 hU0
    rw [← hI] at lim
    -- `w = √(2 - D)/2 = sin(θ/2)`
    set w := fun ε => √(2 - paulDiscriminant hV T ε) / 2 with hw
    have ratio : Tendsto (fun ε => w ε / |ε|) (𝓝[≠] 0) (𝓝 (√(T * I) / 2)) := by
      refine (lim.sqrt.div_const 2).congr fun ε => ?_
      rw [sqrt_div' _ (sq_nonneg ε), sqrt_sq_eq_abs, hw]
      ring
    have pos : ∀ᶠ ε in 𝓝[≠] 0, 0 < w ε := by
      filter_upwards [stable] with ε h
      exact div_pos (sqrt_pos.2 (sub_pos.2 (abs_lt.1 h).2)) two_pos
    have w0 : Tendsto w (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, pos.mono fun ε h => h.ne'⟩
      have a : Tendsto (fun ε : ℝ => |ε|) (𝓝[≠] 0) (𝓝 0) := by
        have h := (continuous_abs (G := ℝ)).tendsto 0
        rw [abs_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      have h := ratio.mul a
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact div_mul_cancel₀ _ (abs_ne_zero.2 hε)
    have asin : Tendsto (fun y => arcsin y / y) (𝓝[≠] 0) (𝓝 1) := by
      have d : HasDerivAt arcsin 1 0 := by
        have h := hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
        simpa using h
      refine (hasDerivAt_iff_tendsto_slope.1 d).congr fun y => ?_
      rw [slope_def_field, arcsin_zero, sub_zero, sub_zero]
    have total := (((asin.comp w0).mul ratio).const_mul 2).div_const T
    have e : 2 * (1 * (√(T * I) / 2)) / T = √(I / T) := by
      have h : √(I / T) = √(T * I) / T := by
        have e : I / T = T * I / T ^ 2 := by
          field_simp
        rw [e, sqrt_div' _ (sq_nonneg T), sqrt_sq hT.le]
      rw [h]
      ring
    rw [e] at total
    refine total.congr' ?_
    filter_upwards [stable, pos, self_mem_nhdsWithin] with ε h hp hε
    obtain ⟨low, high⟩ := abs_lt.1 h
    set D := paulDiscriminant hV T ε with hD
    -- `arccos(D/2) = 2 arcsin w`
    have w2 : w ε ^ 2 = (2 - D) / 4 := by
      simp only [hw, ← hD]
      rw [div_pow, sq_sqrt (by linarith)]
      norm_num
    have w1 : w ε ≤ 1 := by nlinarith
    have angle : arccos (D / 2) = 2 * arcsin (w ε) := by
      have h1 : cos (2 * arcsin (w ε)) = D / 2 := by
        rw [cos_two_mul', cos_sq', sin_arcsin (by linarith) w1, w2]
        ring
      rw [← h1, arccos_cos]
      · exact mul_nonneg two_pos.le (arcsin_nonneg.2 hp.le)
      · linarith [arcsin_le_pi_div_two (w ε)]
    rw [angle]
    have := abs_ne_zero.2 (show ε ≠ 0 from hε)
    have := hp.ne'
    simp only [Function.comp_apply]
    field_simp

/-- The drive of **Mathieu's equation** `x'' - 2q cos(2t) x = 0`. -/
noncomputable def mathieuDrive (t : ℝ) : ℝ := -(2 * cos (2 * t))

theorem continuous_mathieuDrive : Continuous mathieuDrive := by
  unfold mathieuDrive
  fun_prop

/-- **Mathieu's equation**: `(2 - D(q))/q² → π²/2`. -/
theorem tendsto_mathieuDiscriminant :
    Tendsto (fun q => (2 - paulDiscriminant continuous_mathieuDrive π q) / q ^ 2) (𝓝[≠] 0)
      (𝓝 (π ^ 2 / 2)) := by
  have dU : ∀ t, HasDerivAt (fun t => -sin (2 * t)) (mathieuDrive t) t := fun t => by
    have h : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    refine h.sin.neg.congr_deriv ?_
    rw [mathieuDrive]
    ring
  have V0 : ∫ t in (0 : ℝ)..π, mathieuDrive t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dU t)
      (continuous_mathieuDrive.intervalIntegrable _ _)]
    simp [sin_two_pi]
  have U0 : ∫ t in (0 : ℝ)..π, -sin (2 * t) = 0 := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_mul_left _ two_ne_zero,
      integral_sin]
    simp [cos_two_pi]
  have sq : ∫ t in (0 : ℝ)..π, (-sin (2 * t)) ^ 2 = π / 2 := by
    simp only [neg_sq]
    rw [intervalIntegral.integral_comp_mul_left (fun y => sin y ^ 2) two_ne_zero, integral_sin_sq]
    simp [sin_two_pi]
    ring
  have h := tendsto_paulDiscriminant continuous_mathieuDrive pi_pos dU V0 U0
  rw [sq, show π * (π / 2) = π ^ 2 / 2 by ring] at h
  exact h

/-- Mathieu's equation is an instance of the hypotheses above. -/
theorem mathieuDrive_periodic_ne_zero :
    Function.Periodic mathieuDrive π ∧ (∃ t, mathieuDrive t ≠ 0) ∧
      ∫ t in (0 : ℝ)..π, mathieuDrive t = 0 := by
  refine ⟨fun t => ?_, ⟨0, by simp [mathieuDrive]⟩, ?_⟩
  · rw [mathieuDrive, mathieuDrive, mul_add, cos_add_two_pi]
  · unfold mathieuDrive
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left _ two_ne_zero, integral_cos]
    simp [sin_two_pi]

end PhysicsMath.AtomicPhysics.IonTraps

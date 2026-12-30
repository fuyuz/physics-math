module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PhysicsMath.StatisticalMechanics.ActiveMatter.RunAndTumbleStationary

/-!
# Run and tumble in a harmonic trap

In the force `f = -k x` a run-and-tumble particle with the speed `v` stays in `|x| < v/k`, and the
stationary density without flux is

`P(x) ∝ (1 - (k x/v)²)^(γ/k - 1)`.

For `γ > k` the particle is most likely in the middle of the trap, for `γ < k` at its edges, where
the density diverges. For `γ ≠ k` it is not of the form `e^{-β x²}`: no equilibrium state in a
harmonic potential looks like this.

## Physical assumptions
The stationary equations of run and tumble (`IsStationaryRunAndTumble`) with the force `-k x`.

## Main definitions
- `trapProfile`: `(1 - (k x/v)²)^(γ/k - 1)`

## Main results
- `IsStationaryRunAndTumble.density_eq_trap`: every stationary state without flux has this profile
- `isStationaryRunAndTumble_trap`: and it is stationary
- `strictAntiOn_trapProfile`, `strictMonoOn_trapProfile`, `tendsto_trapProfile_edge`
- `intervalIntegrable_trapProfile`: it can be normalized
- `trapProfile_ne_gaussian`: it is not a Boltzmann factor of the potential

## References
- A. Dhar, A. Kundu, S. N. Majumdar, S. Sabhapandit, G. Schehr, *Run-and-tumble particle in
  one-dimensional confining potentials: Steady-state, relaxation, and first-passage properties*,
  Phys. Rev. E **99**, 032132 (2019)
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.ActiveMatter

variable {v g k x : ℝ} {R L : ℝ → ℝ}

/-- The profile `(1 - (k x/v)²)^(γ/k - 1)` of the stationary density in a harmonic trap. -/
noncomputable def trapProfile (v g k x : ℝ) : ℝ := (1 - (k * x / v) ^ 2) ^ (g / k - 1)

private theorem pos_of_mem (hv : 0 < v) (hk : 0 < k) (hx : x ∈ Ioo (-(v / k)) (v / k)) :
    0 < 1 - (k * x / v) ^ 2 := by
  have h : |k * x / v| < 1 := by
    rw [abs_div, abs_mul, abs_of_pos hk, abs_of_pos hv, div_lt_one hv, ← lt_div_iff₀' hk]
    exact abs_lt.2 hx
  have := (sq_lt_one_iff_abs_lt_one (k * x / v)).2 h
  linarith

private theorem abs_force_lt (hk : 0 < k) (hx : x ∈ Ioo (-(v / k)) (v / k)) :
    |-(k * x)| < v := by
  rw [abs_neg, abs_mul, abs_of_pos hk, ← lt_div_iff₀' hk]
  exact abs_lt.2 hx

/-- **The stationary state in a harmonic trap**: without flux, the density is proportional to
`(1 - (k x/v)²)^(γ/k - 1)`. -/
theorem IsStationaryRunAndTumble.density_eq_trap (hv : 0 < v) (hk : 0 < k)
    (h : IsStationaryRunAndTumble (fun _ => g) (fun x => -(k * x) + v) (fun x => v - -(k * x)) R L
      (Ioo (-(v / k)) (v / k)))
    (h0 : R 0 = L 0) (hx : x ∈ Ioo (-(v / k)) (v / k)) :
    R x + L x = (R 0 + L 0) * trapProfile v g k x := by
  have hzero : (0 : ℝ) ∈ Ioo (-(v / k)) (v / k) :=
    ⟨neg_lt_zero.2 (div_pos hv hk), div_pos hv hk⟩
  have hflux : (-(k * 0) + v) * R 0 = (v - -(k * 0)) * L 0 := by
    rw [h0]
    ring
  rw [h.density_eq_force (f := fun x => -(k * x)) (by fun_prop)
    (fun y hy => abs_force_lt hk hy) hzero hflux hx]
  have hsub := ordConnected_Ioo.uIcc_subset hzero hx
  have hden : ∀ y ∈ Ioo (-(v / k)) (v / k), v ^ 2 - (k * y) ^ 2 = v ^ 2 * (1 - (k * y / v) ^ 2) :=
    fun y _ => by
      have := hv.ne'
      field_simp
  have hden0 : ∀ y ∈ Ioo (-(v / k)) (v / k), 0 < v ^ 2 - (k * y) ^ 2 := fun y hy => by
    rw [hden y hy]
    exact mul_pos (pow_pos hv 2) (pos_of_mem hv hk hy)
  have hint : ∫ y in 0..x, -(k * y) / (v ^ 2 - (-(k * y)) ^ 2)
      = log (1 - (k * x / v) ^ 2) / (2 * k) := by
    have hd : ∀ y ∈ Ioo (-(v / k)) (v / k), HasDerivAt
        (fun y => log (v ^ 2 - (k * y) ^ 2) / (2 * k)) (-(k * y) / (v ^ 2 - (-(k * y)) ^ 2)) y := by
      intro y hy
      refine (((((hasDerivAt_id y).const_mul k).pow 2).const_sub (v ^ 2)).log
        (hden0 y hy).ne' |>.div_const (2 * k)).congr_deriv ?_
      have := (hden0 y hy).ne'
      have := hk.ne'
      simp only [Pi.pow_apply, id, neg_sq]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hd y (hsub hy))
      (ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun y hy => by rw [neg_sq]; exact (hden0 y (hsub hy)).ne'))]
    rw [hden x hx, mul_zero, zero_pow two_ne_zero, sub_zero,
      log_mul (pow_ne_zero 2 hv.ne') (pos_of_mem hv hk hx).ne']
    ring
  have hu := pos_of_mem hv hk hx
  rw [hint, trapProfile, rpow_sub hu, rpow_one, rpow_def_of_pos hu, neg_sq, neg_sq, mul_zero,
    zero_pow two_ne_zero, sub_zero, hden x hx,
    show 2 * g * (log (1 - (k * x / v) ^ 2) / (2 * k)) = log (1 - (k * x / v) ^ 2) * (g / k) by
      ring]
  have := hv.ne'
  have := hu.ne'
  field_simp

/-- **The state with this profile is stationary**: `R = (1 + k x/v) P/2`, `L = (1 - k x/v) P/2`
with `P` the profile. -/
theorem isStationaryRunAndTumble_trap (hv : 0 < v) (hk : 0 < k) :
    IsStationaryRunAndTumble (fun _ => g) (fun x => -(k * x) + v) (fun x => v - -(k * x))
      (fun x => (1 + k * x / v) * trapProfile v g k x / 2)
      (fun x => (1 - k * x / v) * trapProfile v g k x / 2) (Ioo (-(v / k)) (v / k)) := by
  -- both fluxes are `v (1 - (kx/v)²)^(γ/k) / 2`
  have hj : ∀ x ∈ Ioo (-(v / k)) (v / k), HasDerivAt
      (fun y => v / 2 * (1 - (k * y / v) ^ 2) ^ (g / k))
      (-(g * ((1 + k * x / v) * trapProfile v g k x / 2
        - (1 - k * x / v) * trapProfile v g k x / 2))) x := by
    intro x hx
    have hu := pos_of_mem hv hk hx
    refine (((((hasDerivAt_id x).const_mul k).div_const v).pow 2).const_sub 1 |>.rpow_const
      (p := g / k) (Or.inl hu.ne') |>.const_mul (v / 2)).congr_deriv ?_
    have := hv.ne'
    have := hk.ne'
    simp only [Pi.pow_apply, id, trapProfile, pow_one, Nat.add_one_sub_one, Nat.cast_ofNat]
    field_simp
    ring
  have hflux : ∀ x ∈ Ioo (-(v / k)) (v / k), v / 2 * (1 - (k * x / v) ^ 2) ^ (g / k)
      = v / 2 * ((1 - (k * x / v) ^ 2) * trapProfile v g k x) := by
    intro x hx
    have hu := pos_of_mem hv hk hx
    rw [trapProfile, rpow_sub hu, rpow_one, mul_div_cancel₀ _ hu.ne']
  constructor
  all_goals
    intro x hx
    refine (hj x hx).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [hflux y hy]
    have := hv.ne'
    field_simp
    ring

private theorem base_lt_base (hv : 0 < v) (hk : 0 < k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    1 - (k * b / v) ^ 2 < 1 - (k * a / v) ^ 2 := by
  have h : k * a / v < k * b / v := by gcongr
  have h0 : 0 ≤ k * a / v := by positivity
  have := pow_lt_pow_left₀ h h0 two_ne_zero
  linarith

private theorem mem_of_mem_Ico (hv : 0 < v) (hk : 0 < k) (hx : x ∈ Ico 0 (v / k)) :
    x ∈ Ioo (-(v / k)) (v / k) :=
  ⟨(neg_lt_zero.2 (div_pos hv hk)).trans_le hx.1, hx.2⟩

/-- **Fast tumbling, `γ > k`**: the density decreases from the middle of the trap to its edge. -/
theorem strictAntiOn_trapProfile (hv : 0 < v) (hk : 0 < k) (hg : k < g) :
    StrictAntiOn (trapProfile v g k) (Ico 0 (v / k)) := fun _ ha _ hb hab =>
  rpow_lt_rpow (pos_of_mem hv hk (mem_of_mem_Ico hv hk hb)).le (base_lt_base hv hk ha.1 hab)
    (sub_pos.2 ((one_lt_div hk).2 hg))

/-- **Slow tumbling, `γ < k`**: the density increases from the middle of the trap to its edge. -/
theorem strictMonoOn_trapProfile (hv : 0 < v) (hk : 0 < k) (hg : g < k) :
    StrictMonoOn (trapProfile v g k) (Ico 0 (v / k)) := fun _ ha _ hb hab =>
  rpow_lt_rpow_of_neg (pos_of_mem hv hk (mem_of_mem_Ico hv hk hb))
    (base_lt_base hv hk ha.1 hab) (sub_neg.2 ((div_lt_one hk).2 hg))

/-- For `γ < k` the density diverges at the edge of the trap. -/
theorem tendsto_trapProfile_edge (hv : 0 < v) (hk : 0 < k) (hg : g < k) :
    Tendsto (trapProfile v g k) (𝓝[<] (v / k)) atTop := by
  have hbase : Tendsto (fun x => 1 - (k * x / v) ^ 2) (𝓝[<] (v / k)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : ContinuousAt (fun x => 1 - (k * x / v) ^ 2) (v / k) := by fun_prop
      have e : 1 - (k * (v / k) / v) ^ 2 = 0 := by
        rw [mul_div_cancel₀ _ hk.ne', div_self hv.ne', one_pow, sub_self]
      exact e ▸ h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (div_pos hv hk)] with x hx
      exact pos_of_mem hv hk (mem_of_mem_Ico hv hk ⟨hx.1.le, hx.2⟩)
  exact (tendsto_rpow_neg_nhdsGT_zero (sub_neg.2 ((div_lt_one hk).2 hg))).comp hbase

/-- **The density can be normalized**: the profile is integrable over the trap. -/
theorem intervalIntegrable_trapProfile (hg : 0 < g) (hk : 0 < k) :
    IntervalIntegrable (trapProfile v g k) volume (-(v / k)) (v / k) := by
  set a := g / k - 1 with ha
  have ha1 : -1 < a := by
    have := div_pos hg hk
    linarith
  have h1 : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ a) volume 0 1 := by
    have h : IntervalIntegrable (fun t : ℝ => (1 - t) ^ a) volume 0 1 := by
      simpa using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) ha1).comp_sub_left
        1).symm
    have hc : ContinuousOn (fun t : ℝ => (1 + t) ^ a) (uIcc 0 1) := by
      refine ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl ?_
      rw [uIcc_of_le zero_le_one] at ht
      exact (by linarith [ht.1] : (0 : ℝ) < 1 + t).ne'
    refine (h.mul_continuousOn hc).congr fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    rw [← mul_rpow (sub_nonneg.2 ht.2) (by linarith [ht.1])]
    ring_nf
  have h2 : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ a) volume (-1) 0 := by
    have := ((IntervalIntegrable.iff_comp_neg (by simp)).1 h1).symm
    simpa only [neg_sq, neg_zero] using this
  have h := (h2.trans h1).comp_mul_left (c := k / v)
  have e1 : -1 / (k / v) = -(v / k) := by rw [neg_div, one_div_div]
  rw [e1, one_div_div] at h
  refine h.congr fun x _ => ?_
  rw [trapProfile, mul_div_right_comm]

/-- **The density is not a Boltzmann factor of the potential**: for `γ ≠ k` the profile is not of
the form `c e^{-β x²}`. -/
theorem trapProfile_ne_gaussian (hv : 0 < v) (hk : 0 < k) (hg : g ≠ k) :
    ¬∃ c β, ∀ x ∈ Ioo (-(v / k)) (v / k), trapProfile v g k x = c * exp (-β * x ^ 2) := by
  rintro ⟨c, β, h⟩
  have hc : c = 1 := by
    have := h 0 ⟨neg_lt_zero.2 (div_pos hv hk), div_pos hv hk⟩
    simpa [trapProfile] using this.symm
  -- evaluate where `(k x/v)² = q`
  have key : ∀ q : ℝ, 0 ≤ q → q < 1 → (g / k - 1) * log (1 - q) = -(β * (v / k) ^ 2) * q := by
    intro q hq hq1
    have hlt : √q < 1 := by simpa using sqrt_lt_sqrt hq hq1
    have hx : v / k * √q ∈ Ico 0 (v / k) :=
      ⟨mul_nonneg (div_pos hv hk).le (sqrt_nonneg _),
        mul_lt_of_lt_one_right (div_pos hv hk) hlt⟩
    have := h _ (mem_of_mem_Ico hv hk hx)
    have e : k * (v / k * √q) / v = √q := by
      have := hk.ne'
      have := hv.ne'
      field_simp
    rw [trapProfile, e, sq_sqrt hq, hc, one_mul] at this
    have := congrArg log this
    rw [log_rpow (sub_pos.2 hq1), log_exp, mul_pow, sq_sqrt hq] at this
    rw [this]
    ring
  have h1 := key (1 / 2) (by norm_num) (by norm_num)
  have h2 := key (3 / 4) (by norm_num) (by norm_num)
  have hlog : log (1 - 3 / 4) = 2 * log (1 - 1 / 2) := by
    rw [show (1 : ℝ) - 3 / 4 = (1 - 1 / 2) ^ 2 by norm_num, log_pow, Nat.cast_ofNat]
  rw [hlog] at h2
  have h3 : (g / k - 1) * log (1 - 1 / 2) = 0 := by linarith
  have h4 : log (1 - 1 / 2 : ℝ) ≠ 0 := (log_neg (by norm_num) (by norm_num)).ne
  have h5 := (mul_eq_zero.1 h3).resolve_right h4
  rw [sub_eq_zero, div_eq_one_iff_eq hk.ne'] at h5
  exact hg h5

end PhysicsMath.StatisticalMechanics.ActiveMatter

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import PhysicsMath.Mathematics.LinearGrowth
public import PhysicsMath.Mathematics.NeumannHeatDecay

/-!
# Spreading of a dissolved substance in a flow (Taylor and Aris)

A substance with the diffusion constant `D` in the flow `u(y) = (3U/2) (1 - y²/h²)` between two
plates at `y = ±h` spreads along the flow faster than by diffusion alone. In terms of the moments
`mₙ(t, y) = ∫ xⁿ c(t, x, y) dx` of the concentration: the centre of the substance moves with the
mean speed `U`, and for large times its variance grows like
`2D (1 + (2/105) (Uh/D)²) t`. The flow helps the spreading along the axis, by `2U²h²/105D`, and
less so the faster the diffusion across the channel is.

## Physical assumptions
The equations describe a system (`IsChannelMoments`); they are not postulates.
- The model is the three equations for the moments `m₀`, `m₁`, `m₂` with insulating walls. They
  follow from the equation `∂_t c + u ∂_x c = D (∂_x² + ∂_y²) c` with `∂_y c = 0` at the walls
  by multiplying with `xⁿ` and integrating by parts in `x`, if `c` decays fast enough in `x`;
  that derivation is **not** carried out here.
- The flow is the given steady flow between the plates, and does not depend on the substance.
- One unit of the substance: the mean of `m₀` over the cross section is `1` at the time `0`.

## Main definitions
- `channelVelocity`, `IsChannelMoments`, `meanPosition`, `variance`, `taylorDiffusivity`

## Main results
- `IsChannelMoments.tendsto_deriv_meanPosition`: the centre moves with the speed `U`
- `IsChannelMoments.meanPosition_eq`: exactly, if `m₀` is uniform at the start
- `IsChannelMoments.tendsto_variance_div`: `variance/t → 2 D (1 + (2/105) (Uh/D)²)`
- `isChannelMoments_uniform`: an explicit solution

## Not covered
The flow in a round tube (Taylor's and Aris' original case, with `1/48` in place of `2/105`),
the shape of the concentration (that it becomes Gaussian), and short times.

## References
- G. I. Taylor, *Dispersion of soluble matter in solvent flowing slowly through a tube*, Proc. R.
  Soc. A **219**, 186 (1953)
- R. Aris, *On the dispersion of a solute in a fluid flowing through a tube*, Proc. R. Soc. A
  **235**, 67 (1956)
-/

@[expose] public section

open MeasureTheory Set Real Filter intervalIntegral PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.FluidDynamics.SlowFlows

/-- The velocity `(3U/2) (1 - y²/h²)` between the plates `y = ±h`, with the mean `U`. -/
noncomputable def channelVelocity (U h y : ℝ) : ℝ := 3 * U / 2 * (1 - (y / h) ^ 2)

/-- The equations of the moments `mₙ(t, y) = ∫ xⁿ c dx` of a substance with the diffusion
constant `D` in the flow between two plates, for `t ≥ 0`. -/
structure IsChannelMoments (D U h : ℝ) (m₀ m₁ m₂ : ℝ → ℝ → ℝ) : Prop where
  contDiff₀ : ContDiff ℝ 2 (Function.uncurry m₀)
  contDiff₁ : ContDiff ℝ 2 (Function.uncurry m₁)
  contDiff₂ : ContDiff ℝ 2 (Function.uncurry m₂)
  eq₀ : ∀ t, 0 ≤ t → ∀ y ∈ Icc (-h) h,
    deriv (fun r => m₀ r y) t = D * deriv (deriv (m₀ t)) y
  eq₁ : ∀ t, 0 ≤ t → ∀ y ∈ Icc (-h) h,
    deriv (fun r => m₁ r y) t = D * deriv (deriv (m₁ t)) y + channelVelocity U h y * m₀ t y
  eq₂ : ∀ t, 0 ≤ t → ∀ y ∈ Icc (-h) h,
    deriv (fun r => m₂ r y) t = D * deriv (deriv (m₂ t)) y
      + (2 * channelVelocity U h y * m₁ t y + 2 * D * m₀ t y)
  wall₀ : ∀ t, 0 ≤ t → deriv (m₀ t) (-h) = 0 ∧ deriv (m₀ t) h = 0
  wall₁ : ∀ t, 0 ≤ t → deriv (m₁ t) (-h) = 0 ∧ deriv (m₁ t) h = 0
  wall₂ : ∀ t, 0 ≤ t → deriv (m₂ t) (-h) = 0 ∧ deriv (m₂ t) h = 0

/-- The mean over the cross section. -/
noncomputable def channelMean (h : ℝ) (f : ℝ → ℝ) : ℝ := (∫ y in (-h)..h, f y) / (2 * h)

/-- The mean position `⟨m₁⟩` of the substance along the channel. -/
noncomputable def meanPosition (h : ℝ) (m₁ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := channelMean h (m₁ t)

/-- The variance `⟨m₂⟩ - ⟨m₁⟩²` of the position along the channel. -/
noncomputable def variance (h : ℝ) (m₁ m₂ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  channelMean h (m₂ t) - meanPosition h m₁ t ^ 2

/-- The diffusivity `D (1 + (2/105) (Uh/D)²)` of Taylor and Aris along the channel. -/
noncomputable def taylorDiffusivity (D U h : ℝ) : ℝ := D * (1 + 2 / 105 * (U * h / D) ^ 2)

/-- What the flow adds to the diffusivity is `2U²h²/105D`: less for faster diffusion. -/
theorem taylorDiffusivity_sub {D : ℝ} (hD : D ≠ 0) (U h : ℝ) :
    taylorDiffusivity D U h - D = 2 * U ^ 2 * h ^ 2 / (105 * D) := by
  unfold taylorDiffusivity
  field_simp
  ring

variable {D U h : ℝ} {m₀ m₁ m₂ : ℝ → ℝ → ℝ}

/-! ### Integrals of the profiles -/

private theorem integral_even_poly (hh : h ≠ 0) (a b c d : ℝ) :
    ∫ y in (-h)..h, (a + b * (y / h) ^ 2 + c * (y / h) ^ 4 + d * (y / h) ^ 6)
      = 2 * h * (a + b / 3 + c / 5 + d / 7) := by
  have i : ∀ (k : ℝ) (n : ℕ), IntervalIntegrable (fun y => k * (y / h) ^ n) volume (-h) h :=
    fun k n => (continuous_const.mul ((continuous_id.div_const h).pow n)).intervalIntegrable _ _
  have v : ∀ (k : ℝ) (n : ℕ), Even n →
      ∫ y in (-h)..h, k * (y / h) ^ n = 2 * h * (k / (n + 1)) := by
    intro k n hn
    have e : (fun y => k * (y / h) ^ n) = fun y => k / h ^ n * y ^ n := by
      funext y
      rw [div_pow]
      ring
    rw [e, intervalIntegral.integral_const_mul, integral_pow, hn.add_one.neg_pow, pow_succ]
    field_simp
    ring
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add, v b 2 even_two, v c 4 (by decide), v d 6 (by decide),
    intervalIntegral.integral_const, smul_eq_mul]
  · push_cast
    ring
  · exact intervalIntegrable_const
  · exact i b 2
  · exact intervalIntegrable_const.add (i b 2)
  · exact i c 4
  · exact (intervalIntegrable_const.add (i b 2)).add (i c 4)
  · exact i d 6

/-- The stationary part of `m₁`: `D g'' = -(u - U)` with `g' = 0` at the walls and mean zero. -/
private noncomputable def profile (D U h y : ℝ) : ℝ :=
  -(U * h ^ 2 / (2 * D)) * ((y / h) ^ 2 / 2 - (y / h) ^ 4 / 4 - 7 / 60)

private theorem hasDerivAt_profile (hh : h ≠ 0) (y : ℝ) :
    HasDerivAt (profile D U h) (-(U * h / (2 * D)) * (y / h - (y / h) ^ 3)) y := by
  have d := (hasDerivAt_id' y).div_const h
  refine (((((d.fun_pow 2).div_const 2).sub ((d.fun_pow 4).div_const 4)).sub_const
    (7 / 60)).const_mul (-(U * h ^ 2 / (2 * D)))).congr_deriv ?_
  push_cast
  field_simp

private theorem deriv_profile (hh : h ≠ 0) :
    deriv (profile D U h) = fun y => -(U * h / (2 * D)) * (y / h - (y / h) ^ 3) :=
  funext fun y => (hasDerivAt_profile hh y).deriv

private theorem deriv_deriv_profile (hh : h ≠ 0) (hD : D ≠ 0) (y : ℝ) :
    D * deriv (deriv (profile D U h)) y = U - channelVelocity U h y := by
  have d := (hasDerivAt_id' y).div_const h
  have h2 := (d.fun_sub (d.fun_pow 3)).const_mul (-(U * h / (2 * D)))
  rw [deriv_profile hh, h2.deriv, channelVelocity]
  push_cast
  field_simp
  ring

private theorem contDiff_profile {n : ℕ∞} : ContDiff ℝ n (profile D U h) := by
  have d : ContDiff ℝ n fun y : ℝ => y / h := contDiff_id.div_const h
  exact contDiff_const.mul ((((d.pow 2).div_const 2).sub ((d.pow 4).div_const 4)).sub
    contDiff_const)

private theorem integral_profile (hh : h ≠ 0) : ∫ y in (-h)..h, profile D U h y = 0 := by
  have e : profile D U h = fun y => (7 / 60 * (U * h ^ 2 / (2 * D)))
      + (-(U * h ^ 2 / (4 * D))) * (y / h) ^ 2 + (U * h ^ 2 / (8 * D)) * (y / h) ^ 4
      + 0 * (y / h) ^ 6 := by
    funext y
    unfold profile
    ring
  rw [e, integral_even_poly hh]
  ring

private theorem integral_velocity (hh : h ≠ 0) :
    ∫ y in (-h)..h, channelVelocity U h y = 2 * h * U := by
  have e : channelVelocity U h = fun y => 3 * U / 2 + (-(3 * U / 2)) * (y / h) ^ 2
      + 0 * (y / h) ^ 4 + 0 * (y / h) ^ 6 := by
    funext y
    unfold channelVelocity
    ring
  rw [e, integral_even_poly hh]
  ring

private theorem integral_velocity_mul_profile (hh : h ≠ 0) :
    ∫ y in (-h)..h, channelVelocity U h y * profile D U h y
      = 2 * h * (2 * U ^ 2 * h ^ 2 / (105 * D)) := by
  have e : (fun y => channelVelocity U h y * profile D U h y)
      = fun y => (3 * U / 2 * (7 / 60 * (U * h ^ 2 / (2 * D))))
        + (3 * U / 2 * (U * h ^ 2 / (2 * D)) * (-(1 / 2) - 7 / 60)) * (y / h) ^ 2
        + (3 * U / 2 * (U * h ^ 2 / (2 * D)) * (3 / 4)) * (y / h) ^ 4
        + (-(3 * U / 2 * (U * h ^ 2 / (2 * D)) * (1 / 4))) * (y / h) ^ 6 := by
    funext y
    unfold channelVelocity profile
    ring
  rw [e, integral_even_poly hh]
  ring

private theorem continuous_channelVelocity : Continuous (channelVelocity U h) :=
  continuous_const.mul (continuous_const.sub ((continuous_id.div_const h).pow 2))

private theorem abs_channelVelocity_le (hh : 0 < h) {y : ℝ} (hy : y ∈ Icc (-h) h) :
    |channelVelocity U h y| ≤ 3 * |U| / 2 := by
  have h1 : (y / h) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hh, div_le_one hh]
    exact abs_le.2 hy
  rw [channelVelocity, abs_mul, abs_div, abs_mul,
    abs_of_nonneg (sub_nonneg.2 h1), abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  exact mul_le_of_le_one_right (by positivity) (by linarith [sq_nonneg (y / h)])

/-! ### The moments -/

private theorem IsChannelMoments.neumann₀ (H : IsChannelMoments D U h m₀ m₁ m₂) :
    IsNeumannHeat D h m₀ fun _ _ => 0 :=
  ⟨H.contDiff₀, continuous_const, fun t ht y hy => by rw [H.eq₀ t ht y hy, add_zero],
    fun t ht => (H.wall₀ t ht).1, fun t ht => (H.wall₀ t ht).2⟩

/-- **The amount of substance is conserved.** -/
theorem IsChannelMoments.channelMean_zeroth (H : IsChannelMoments D U h m₀ m₁ m₂) (hh : 0 < h)
    {t : ℝ} (ht : 0 ≤ t) : channelMean h (m₀ t) = channelMean h (m₀ 0) := by
  have d : ∀ r, 0 ≤ r → HasDerivAt (fun r => ∫ y in (-h)..h, m₀ r y) 0 r := fun r hr => by
    simpa using H.neumann₀.hasDerivAt_integral hh.le hr
  have key := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (f := fun r => ∫ y in (-h)..h, m₀ r y)
    (fun r hr => (d r hr.1).continuousAt.continuousWithinAt)
    (fun r hr => (d r hr.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  rw [channelMean, channelMean, key]

private theorem IsChannelMoments.hasDerivAt_meanPosition (H : IsChannelMoments D U h m₀ m₁ m₂)
    (hh : 0 < h) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (meanPosition h m₁)
      (channelMean h fun y => channelVelocity U h y * m₀ t y) t := by
  have N : IsNeumannHeat D h m₁ fun t y => channelVelocity U h y * m₀ t y :=
    ⟨H.contDiff₁, (continuous_channelVelocity.comp continuous_snd).mul H.contDiff₀.continuous,
      H.eq₁, fun t ht => (H.wall₁ t ht).1, fun t ht => (H.wall₁ t ht).2⟩
  exact (N.hasDerivAt_integral hh.le ht).div_const _

/-- **If the substance is released uniformly over the cross section**, it stays uniform and its
centre moves exactly with the mean speed `U`. -/
theorem IsChannelMoments.meanPosition_eq (H : IsChannelMoments D U h m₀ m₁ m₂) (hD : 0 < D)
    (hh : 0 < h) (h0 : ∀ y ∈ Icc (-h) h, m₀ 0 y = 1) {t : ℝ} (ht : 0 ≤ t) :
    meanPosition h m₁ t = meanPosition h m₁ 0 + U * t := by
  have h2 : 2 * h ≠ 0 := (mul_pos two_pos hh).ne'
  have hIcc : uIcc (-h) h = Icc (-h) h := uIcc_of_le (by linarith)
  have uniform : ∀ r, 0 ≤ r → ∀ y ∈ Icc (-h) h, m₀ r y = 1 := by
    intro r hr y hy
    have mean : channelMean h (m₀ r) = 1 := by
      rw [H.channelMean_zeroth hh hr, channelMean,
        integral_congr (g := fun _ => (1 : ℝ)) (fun y hy => h0 y (hIcc ▸ hy)),
        intervalIntegral.integral_const, smul_eq_mul]
      field_simp
      ring
    have cont : Continuous (m₀ r) := (contDiff_slice (n := 2) H.contDiff₀ r).continuous
    have cw : Continuous fun y => (m₀ r y - 1) ^ 2 := (cont.sub continuous_const).pow 2
    have E0 : deviationEnergy h m₀ 0 = 0 := by
      have : ∀ y ∈ uIcc (-h) h, (m₀ 0 y - (∫ x in (-h)..h, m₀ 0 x) / (2 * h)) ^ 2
          = (0 : ℝ) := by
        intro y hy
        have e : (∫ x in (-h)..h, m₀ 0 x) / (2 * h) = 1 := by
          rw [integral_congr (g := fun _ => (1 : ℝ)) (fun y hy => h0 y (hIcc ▸ hy)),
            intervalIntegral.integral_const, smul_eq_mul]
          field_simp
          ring
        rw [e, h0 y (hIcc ▸ hy), sub_self, zero_pow two_ne_zero]
      rw [deviationEnergy, integral_congr this, intervalIntegral.integral_zero]
    have Er : ∫ y in (-h)..h, (m₀ r y - 1) ^ 2 ≤ 0 := by
      have le := H.neumann₀.energy_le_exp hD hh (fun _ _ => rfl) hr
      rw [E0, zero_mul, deviationEnergy] at le
      rwa [show (∫ x in (-h)..h, m₀ r x) / (2 * h) = 1 from mean] at le
    by_contra hne
    have pos : 0 < ∫ y in (-h)..h, (m₀ r y - 1) ^ 2 :=
      integral_pos (by linarith) cw.continuousOn (fun _ _ => sq_nonneg _)
        ⟨y, hy, sq_pos_of_ne_zero (sub_ne_zero.2 hne)⟩
    exact absurd Er pos.not_ge
  have d : ∀ r, 0 ≤ r → HasDerivAt (fun r => meanPosition h m₁ r - U * r) 0 r := by
    intro r hr
    have e : (channelMean h fun y => channelVelocity U h y * m₀ r y) = U := by
      rw [channelMean, integral_congr (g := channelVelocity U h)
        (fun y hy => by simp only [uniform r hr y (hIcc ▸ hy), mul_one]), integral_velocity hh.ne']
      field_simp
    refine ((H.hasDerivAt_meanPosition hh hr).sub
      ((hasDerivAt_id' r).const_mul U)).congr_deriv ?_
    rw [e, mul_one, sub_self]
  have key := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (f := fun r => meanPosition h m₁ r - U * r)
    (fun r hr => (d r hr.1).continuousAt.continuousWithinAt)
    (fun r hr => (d r hr.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  linear_combination key

/-- The integral of `|w|` over the cross section, by the inequality of Cauchy and Schwarz. -/
private theorem abs_integral_velocity_mul_le (hh : 0 < h) {w : ℝ → ℝ} (hw : Continuous w) :
    |∫ y in (-h)..h, channelVelocity U h y * w y|
      ≤ 3 * |U| / 2 * √(2 * h * ∫ y in (-h)..h, w y ^ 2) := by
  have hab : -h ≤ h := by linarith
  have i1 : IntervalIntegrable (fun y => |channelVelocity U h y * w y|) volume (-h) h :=
    (continuous_channelVelocity.mul hw).abs.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun y => 3 * |U| / 2 * |w y|) volume (-h) h :=
    (continuous_const.mul hw.abs).intervalIntegrable _ _
  refine (abs_integral_le_integral_abs hab).trans ((integral_mono_on hab i1 i2
    fun y hy => ?_).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_channelVelocity_le hh hy) (abs_nonneg _)
  · rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by positivity)
    have cs := sq_intervalIntegral_le hw.abs hab
    simp only [sq_abs] at cs
    rwa [sub_neg_eq_add, ← two_mul] at cs

/-- The mean of the source `u m₀` differs from `U` by a quantity that decays exponentially. -/
private theorem IsChannelMoments.source_decay (H : IsChannelMoments D U h m₀ m₁ m₂)
    (hD : 0 < D) (hh : 0 < h) (h1 : channelMean h (m₀ 0) = 1) :
    ∃ K, 0 ≤ K ∧ ∀ t, 0 ≤ t →
      (∫ y in (-h)..h, (channelVelocity U h y * (m₀ t y - 1)) ^ 2)
          ≤ K * exp (-(2 * (D / (4 * h ^ 2))) * t) ∧
      |(∫ y in (-h)..h, channelVelocity U h y * m₀ t y) - 2 * h * U|
          ≤ K * exp (-(D / (4 * h ^ 2)) * t) := by
  set l := D / (4 * h ^ 2) with hl
  set E := deviationEnergy h m₀ 0 with hE
  have E0 : 0 ≤ E := integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  set K1 := (3 * |U| / 2) ^ 2 * E with hK1
  set K2 := 3 * |U| / 2 * √(2 * h * E) with hK2
  have K10 : 0 ≤ K1 := mul_nonneg (sq_nonneg _) E0
  have K20 : 0 ≤ K2 := by positivity
  refine ⟨K1 + K2, add_nonneg K10 K20, fun t ht => ?_⟩
  have cont : Continuous fun y => m₀ t y - 1 :=
    (contDiff_slice (n := 2) H.contDiff₀ t).continuous.sub continuous_const
  have le : (∫ y in (-h)..h, (m₀ t y - 1) ^ 2) ≤ E * exp (-(2 * l) * t) := by
    have key := H.neumann₀.energy_le_exp hD hh (fun _ _ => rfl) ht
    have mean : (∫ x in (-h)..h, m₀ t x) / (2 * h) = 1 :=
      (H.channelMean_zeroth hh ht).trans h1
    rw [deviationEnergy, mean] at key
    exact key
  constructor
  · have i1 : IntervalIntegrable (fun y => (channelVelocity U h y * (m₀ t y - 1)) ^ 2)
        volume (-h) h := ((continuous_channelVelocity.mul cont).pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun y => (3 * |U| / 2) ^ 2 * (m₀ t y - 1) ^ 2)
        volume (-h) h := (continuous_const.mul (cont.pow 2)).intervalIntegrable _ _
    have mono := integral_mono_on (by linarith : -h ≤ h) i1 i2 fun y hy => by
      rw [mul_pow, ← sq_abs (channelVelocity U h y)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
        (abs_channelVelocity_le hh hy) 2) (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at mono
    refine mono.trans ((mul_le_mul_of_nonneg_left le (sq_nonneg _)).trans ?_)
    rw [← mul_assoc, ← hK1]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right K20) (exp_pos _).le
  · have e : (∫ y in (-h)..h, channelVelocity U h y * m₀ t y) - 2 * h * U
        = ∫ y in (-h)..h, channelVelocity U h y * (m₀ t y - 1) := by
      have i1 : IntervalIntegrable (fun y => channelVelocity U h y * m₀ t y) volume (-h) h :=
        (continuous_channelVelocity.mul
          (contDiff_slice (n := 2) H.contDiff₀ t).continuous).intervalIntegrable _ _
      have i2 : IntervalIntegrable (channelVelocity U h) volume (-h) h :=
        continuous_channelVelocity.intervalIntegrable _ _
      simp only [mul_sub, mul_one]
      rw [intervalIntegral.integral_sub i1 i2, integral_velocity hh.ne']
    rw [e]
    refine (abs_integral_velocity_mul_le hh cont).trans ?_
    have sq : √(2 * h * ∫ y in (-h)..h, (m₀ t y - 1) ^ 2) ≤ √(2 * h * E) * exp (-l * t) := by
      have ex : exp (-(2 * l) * t) = exp (-l * t) ^ 2 := by
        rw [sq, ← exp_add]
        congr 1
        ring
      refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left le (by positivity))).trans_eq ?_
      rw [ex, ← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left sq (by positivity)).trans ?_
    rw [← mul_assoc, ← hK2]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left K10) (exp_pos _).le

/-- **The centre of the substance moves with the mean speed** for large times. -/
theorem IsChannelMoments.tendsto_deriv_meanPosition (H : IsChannelMoments D U h m₀ m₁ m₂)
    (hD : 0 < D) (hh : 0 < h) (h1 : channelMean h (m₀ 0) = 1) :
    Tendsto (deriv (meanPosition h m₁)) atTop (𝓝 U) := by
  have h2 : 2 * h ≠ 0 := (mul_pos two_pos hh).ne'
  obtain ⟨K, K0, hK⟩ := H.source_decay hD hh h1
  have l0 : 0 < D / (4 * h ^ 2) := div_pos hD (by positivity)
  have hz : Tendsto (fun t => K * exp (-(D / (4 * h ^ 2)) * t)) atTop (𝓝 0) := by
    have := tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos l0))
    simpa using this.const_mul K
  have src : Tendsto (fun t => ∫ y in (-h)..h, channelVelocity U h y * m₀ t y) atTop
      (𝓝 (2 * h * U)) := by
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ hz)
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hK t ht).2
  have lim := src.div_const (2 * h)
  rw [mul_div_cancel_left₀ U h2] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (H.hasDerivAt_meanPosition hh ht).deriv.symm

/-- `m₁` minus the drift `Ut` and the stationary profile solves a heat equation whose source
`u (m₀ - 1)` decays. -/
private theorem IsChannelMoments.neumann_fluctuation (H : IsChannelMoments D U h m₀ m₁ m₂)
    (hD : D ≠ 0) (hh : h ≠ 0) :
    IsNeumannHeat D h (fun t y => m₁ t y - U * t - profile D U h y)
      (fun t y => channelVelocity U h y * (m₀ t y - 1)) := by
  have m1c : ∀ t, ContDiff ℝ 2 (m₁ t) := contDiff_slice (n := 2) H.contDiff₁
  have dz : ∀ t, deriv (fun y => m₁ t y - U * t - profile D U h y)
      = fun y => deriv (m₁ t) y - deriv (profile D U h) y := fun t => funext fun y =>
    ((((m1c t).differentiable two_ne_zero y).hasDerivAt.sub_const (U * t)).sub
      ((contDiff_profile (n := 1)).differentiable one_ne_zero y).hasDerivAt).deriv
  have pw : deriv (profile D U h) (-h) = 0 ∧ deriv (profile D U h) h = 0 := by
    simp only [deriv_profile hh, neg_div, div_self hh]
    constructor <;> ring
  obtain ⟨-, d1⟩ := hasDerivAt_fst_of_contDiff (H.contDiff₁.of_le one_le_two)
  refine ⟨?_, (continuous_channelVelocity.comp continuous_snd).mul
    (H.contDiff₀.continuous.sub continuous_const), fun t ht y hy => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · exact (H.contDiff₁.sub (contDiff_const.mul contDiff_fst)).sub
      (contDiff_profile.comp contDiff_snd)
  · have dt : deriv (fun r => m₁ r y - U * r - profile D U h y) t
        = deriv (fun r => m₁ r y) t - U := by
      have := ((d1 t y).sub ((hasDerivAt_id' t).const_mul U)).sub_const (profile D U h y)
      rw [mul_one] at this
      exact this.deriv
    have dd : deriv (deriv fun y => m₁ t y - U * t - profile D U h y) y
        = deriv (deriv (m₁ t)) y - deriv (deriv (profile D U h)) y := by
      rw [dz]
      exact (((((m1c t).deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt).sub
        ((((contDiff_profile (n := 2)).deriv' (n := 1)).differentiable
          one_ne_zero y).hasDerivAt)).deriv
    rw [dt, dd, H.eq₁ t ht y hy, mul_sub, deriv_deriv_profile hh hD]
    ring
  · rw [dz]
    simp only [(H.wall₁ t ht).1, pw.1, sub_zero]
  · rw [dz]
    simp only [(H.wall₁ t ht).2, pw.2, sub_zero]

private theorem IsChannelMoments.hasDerivAt_variance (H : IsChannelMoments D U h m₀ m₁ m₂)
    (hh : 0 < h) (h1 : channelMean h (m₀ 0) = 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (variance h m₁ m₂)
      (2 * channelMean h (fun y => channelVelocity U h y * m₁ t y) + 2 * D
        - 2 * meanPosition h m₁ t * channelMean h fun y => channelVelocity U h y * m₀ t y) t := by
  have h2 : 2 * h ≠ 0 := (mul_pos two_pos hh).ne'
  have N : IsNeumannHeat D h m₂
      fun t y => 2 * channelVelocity U h y * m₁ t y + 2 * D * m₀ t y :=
    ⟨H.contDiff₂, ((continuous_const.mul (continuous_channelVelocity.comp continuous_snd)).mul
      H.contDiff₁.continuous).add (continuous_const.mul H.contDiff₀.continuous), H.eq₂,
      fun t ht => (H.wall₂ t ht).1, fun t ht => (H.wall₂ t ht).2⟩
  refine (((N.hasDerivAt_integral hh.le ht).div_const (2 * h)).sub
    ((H.hasDerivAt_meanPosition hh ht).fun_pow 2)).congr_deriv ?_
  have c1 : Continuous (m₁ t) := (contDiff_slice (n := 2) H.contDiff₁ t).continuous
  have c0 : Continuous (m₀ t) := (contDiff_slice (n := 2) H.contDiff₀ t).continuous
  have i1 : IntervalIntegrable (fun y => 2 * (channelVelocity U h y * m₁ t y)) volume (-h) h :=
    (continuous_const.mul (continuous_channelVelocity.mul c1)).intervalIntegrable _ _
  have i0 : IntervalIntegrable (fun y => 2 * D * m₀ t y) volume (-h) h :=
    (continuous_const.mul c0).intervalIntegrable _ _
  have mass : (∫ y in (-h)..h, m₀ t y) = 2 * h := by
    have := (H.channelMean_zeroth hh ht).trans h1
    rwa [channelMean, div_eq_one_iff_eq h2] at this
  have e : (∫ y in (-h)..h, (2 * channelVelocity U h y * m₁ t y + 2 * D * m₀ t y))
      = 2 * (∫ y in (-h)..h, channelVelocity U h y * m₁ t y) + 2 * D * (2 * h) := by
    simp only [mul_assoc 2 (channelVelocity U h _)]
    rw [intervalIntegral.integral_add i1 i0, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, mass]
  rw [e]
  simp only [channelMean]
  push_cast
  field_simp

/-- **The dispersion of Taylor and Aris**: the variance grows at the rate
`2 D (1 + (2/105) (Uh/D)²)` for large times. -/
theorem IsChannelMoments.tendsto_deriv_variance (H : IsChannelMoments D U h m₀ m₁ m₂)
    (hD : 0 < D) (hh : 0 < h) (h1 : channelMean h (m₀ 0) = 1) :
    Tendsto (deriv (variance h m₁ m₂)) atTop (𝓝 (2 * taylorDiffusivity D U h)) := by
  have h2 : 2 * h ≠ 0 := (mul_pos two_pos hh).ne'
  obtain ⟨K, K0, hK⟩ := H.source_decay hD hh h1
  set l := D / (4 * h ^ 2) with hl
  have l0 : 0 < l := div_pos hD (by positivity)
  -- the fluctuation `z` of `m₁` around `Ut` and the profile
  set z : ℝ → ℝ → ℝ := fun t y => m₁ t y - U * t - profile D U h y with hz
  have N : IsNeumannHeat D h z fun t y => channelVelocity U h y * (m₀ t y - 1) :=
    H.neumann_fluctuation hD.ne' hh.ne'
  set F : ℝ → ℝ := fun t => channelMean h (z t) with hF
  set σ : ℝ → ℝ := fun t => channelMean h (fun y => channelVelocity U h y * m₀ t y) - U with hσ
  set C : ℝ → ℝ := fun t =>
    (∫ y in (-h)..h, channelVelocity U h y * (z t y - F t)) / (2 * h) with hC
  have hzc : ∀ t, Continuous (z t) := fun t => (contDiff_slice (n := 2) N.contDiff t).continuous
  have hm1 : ∀ t, m₁ t = fun y => z t y + (U * t + profile D U h y) := fun t => by
    funext y
    simp only [hz]
    ring
  have hpc : Continuous (profile D U h) := (contDiff_profile (n := 1)).continuous
  -- the mean position and the correlation of `u` with `m₁`
  have mean : ∀ t, meanPosition h m₁ t = U * t + F t := by
    intro t
    have i1 : IntervalIntegrable (z t) volume (-h) h := (hzc t).intervalIntegrable _ _
    have i2 : IntervalIntegrable (profile D U h) volume (-h) h := hpc.intervalIntegrable _ _
    rw [meanPosition, hm1, channelMean, intervalIntegral.integral_add i1
      (intervalIntegrable_const.add i2), intervalIntegral.integral_add intervalIntegrable_const i2,
      intervalIntegral.integral_const, integral_profile hh.ne', smul_eq_mul]
    simp only [hF, channelMean]
    field_simp
    ring
  have corr : ∀ t, channelMean h (fun y => channelVelocity U h y * m₁ t y)
      = C t + U * (U * t + F t) + 2 * U ^ 2 * h ^ 2 / (105 * D) := by
    intro t
    have cu : Continuous (channelVelocity U h) := continuous_channelVelocity
    have i1 : IntervalIntegrable (fun y => channelVelocity U h y * (z t y - F t))
        volume (-h) h := (cu.mul ((hzc t).sub continuous_const)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun y => (U * t + F t) * channelVelocity U h y)
        volume (-h) h := (continuous_const.mul cu).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun y => channelVelocity U h y * profile D U h y)
        volume (-h) h := (cu.mul hpc).intervalIntegrable _ _
    have e : (fun y => channelVelocity U h y * m₁ t y)
        = fun y => channelVelocity U h y * (z t y - F t)
          + (U * t + F t) * channelVelocity U h y
          + channelVelocity U h y * profile D U h y := by
      funext y
      rw [congrFun (hm1 t) y]
      ring
    rw [channelMean, e, intervalIntegral.integral_add (i1.add i2) i3,
      intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      integral_velocity hh.ne', integral_velocity_mul_profile hh.ne']
    simp only [hC]
    field_simp
  -- the three terms that vanish for large times
  have expz : ∀ c > 0, Tendsto (fun t => exp (-c * t)) atTop (𝓝 0) := fun c hc =>
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  have σle : ∀ t, 0 ≤ t → |σ t| ≤ K / (2 * h) * exp (-l * t) := by
    intro t ht
    have e : σ t = ((∫ y in (-h)..h, channelVelocity U h y * m₀ t y) - 2 * h * U) / (2 * h) := by
      simp only [hσ, channelMean]
      field_simp
    rw [e, abs_div, abs_of_pos (mul_pos two_pos hh), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hK t ht).2 (mul_pos two_pos hh).le
  have hF' : ∀ t, 0 ≤ t → HasDerivAt F (σ t) t := by
    intro t ht
    have e : F = fun t => meanPosition h m₁ t - U * t := funext fun t => by
      rw [mean]
      ring
    rw [e]
    refine ((H.hasDerivAt_meanPosition hh ht).sub
      ((hasDerivAt_id' t).const_mul U)).congr_deriv ?_
    rw [mul_one]
  have Fbound : ∀ t, 0 ≤ t → |F t| ≤ |F 0| + K / (2 * h) / l := by
    intro t ht
    set B : ℝ → ℝ := fun t => |F 0| + K / (2 * h) / l * (1 - exp (-l * t)) with hB
    have dB : ∀ x, HasDerivAt B (K / (2 * h) * exp (-l * x)) x := by
      intro x
      refine ((((hasDerivAt_id' x).const_mul (-l)).exp.const_sub 1).const_mul
        (K / (2 * h) / l) |>.const_add |F 0|).congr_deriv ?_
      field_simp
    have le := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t) (f := F)
      (f' := σ) (B := B) (B' := fun x => K / (2 * h) * exp (-l * x))
      (fun x hx => (hF' x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hF' x hx.1).hasDerivWithinAt)
      (by simp [hB]) dB (fun x hx => σle x hx.1) (right_mem_Icc.2 ht)
    refine (le.trans ?_ : |F t| ≤ _)
    simp only [hB]
    refine add_le_add le_rfl (mul_le_of_le_one_right (by positivity) ?_)
    linarith [exp_pos (-l * t)]
  have Ct : Tendsto C atTop (𝓝 0) := by
    set E := deviationEnergy h z 0 + K / l ^ 2 with hE
    have Ele : ∀ t, 0 ≤ t → deviationEnergy h z t ≤ E * exp (-l * t) := fun t ht =>
      N.energy_le_exp_of_source hD hh (fun t ht => (hK t ht).1) ht
    have lim : Tendsto (fun t => 3 * |U| / 2 * √(2 * h * (E * exp (-l * t))) / (2 * h)) atTop
        (𝓝 0) := by
      have := ((((expz l l0).const_mul E).const_mul (2 * h)).sqrt.const_mul
        (3 * |U| / 2)).div_const (2 * h)
      simpa using this
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Real.norm_eq_abs, hC, abs_div, abs_of_pos (mul_pos two_pos hh)]
    refine div_le_div_of_nonneg_right ?_ (mul_pos two_pos hh).le
    refine (abs_integral_velocity_mul_le (w := fun y => z t y - F t) hh
      ((hzc t).sub continuous_const)).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Ele t ht) (by positivity)))
        (by positivity))
  have tσ : Tendsto (fun t => (U * t + F t) * σ t) atTop (𝓝 0) := by
    have t1 : Tendsto (fun t => t * exp (-l * t)) atTop (𝓝 0) := by
      have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 l l0
      simpa using this
    have lim : Tendsto (fun t => |U| * (K / (2 * h)) * (t * exp (-l * t))
        + (|F 0| + K / (2 * h) / l) * (K / (2 * h)) * exp (-l * t)) atTop (𝓝 0) := by
      simpa using (t1.const_mul (|U| * (K / (2 * h)))).add
        ((expz l l0).const_mul ((|F 0| + K / (2 * h) / l) * (K / (2 * h))))
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [eventually_ge_atTop 0] with t ht
    have le : |U * t + F t| ≤ |U| * t + (|F 0| + K / (2 * h) / l) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ (Fbound t ht))
      rw [abs_mul, abs_of_nonneg ht]
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul le (σle t ht) (abs_nonneg _)
      (le_trans (abs_nonneg _) le)).trans_eq ?_
    ring
  have lim := ((Ct.sub tσ).const_mul 2).add_const (2 * taylorDiffusivity D U h)
  rw [sub_zero, mul_zero, zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have eσ : channelMean h (fun y => channelVelocity U h y * m₀ t y) = U + σ t := by
    simp only [hσ]
    ring
  have eD : taylorDiffusivity D U h = D + 2 * U ^ 2 * h ^ 2 / (105 * D) := by
    linear_combination taylorDiffusivity_sub hD.ne' U h
  rw [(H.hasDerivAt_variance hh h1 ht).deriv, corr, mean, eσ, eD]
  ring

/-- **The variance grows like `2 D (1 + (2/105) (Uh/D)²) t`.** -/
theorem IsChannelMoments.tendsto_variance_div (H : IsChannelMoments D U h m₀ m₁ m₂)
    (hD : 0 < D) (hh : 0 < h) (h1 : channelMean h (m₀ 0) = 1) :
    Tendsto (fun t => variance h m₁ m₂ t / t) atTop (𝓝 (2 * taylorDiffusivity D U h)) := by
  refine tendsto_div_atTop_of_tendsto_deriv (f' := deriv (variance h m₁ m₂)) ?_
    (H.tendsto_deriv_variance hD hh h1)
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (H.hasDerivAt_variance hh h1 ht).differentiableAt.hasDerivAt

/-! ### An explicit solution -/

/-- The stationary part of `m₂`. -/
private noncomputable def profile₂ (D U h y : ℝ) : ℝ :=
  2 * U ^ 2 * h ^ 4 / D ^ 2 * ((1 / 105) * (y / h) ^ 2 + (1 / 4) * (-(7 / 120) * (y / h) ^ 2
    + 17 / 240 * (y / h) ^ 4 - 7 / 120 * (y / h) ^ 6 + 3 / 224 * (y / h) ^ 8))

private theorem hasDerivAt_profile₂ (hh : h ≠ 0) (y : ℝ) :
    HasDerivAt (profile₂ D U h)
      (2 * U ^ 2 * h ^ 3 / D ^ 2 * ((2 / 105) * (y / h) + (1 / 4) * (-(7 / 60) * (y / h)
        + 17 / 60 * (y / h) ^ 3 - 7 / 20 * (y / h) ^ 5 + 3 / 28 * (y / h) ^ 7))) y := by
  have d := (hasDerivAt_id' y).div_const h
  refine ((((d.fun_pow 2).const_mul (1 / 105)).add
    (((((d.fun_pow 2).const_mul (-(7 / 120))).add ((d.fun_pow 4).const_mul (17 / 240))).sub
      ((d.fun_pow 6).const_mul (7 / 120))).add ((d.fun_pow 8).const_mul (3 / 224))
        |>.const_mul (1 / 4))).const_mul (2 * U ^ 2 * h ^ 4 / D ^ 2)).congr_deriv ?_
  push_cast
  field_simp
  ring

private theorem deriv_deriv_profile₂ (hh : h ≠ 0) (hD : D ≠ 0) (y : ℝ) :
    D * deriv (deriv (profile₂ D U h)) y = 2 * (taylorDiffusivity D U h - D)
      - 2 * (channelVelocity U h y - U) * profile D U h y := by
  have d := (hasDerivAt_id' y).div_const h
  have d2 := ((d.const_mul (2 / 105)).fun_add
    ((((d.const_mul (-(7 / 60))).fun_add ((d.fun_pow 3).const_mul (17 / 60))).fun_sub
      ((d.fun_pow 5).const_mul (7 / 20))).fun_add ((d.fun_pow 7).const_mul (3 / 28))
        |>.const_mul (1 / 4))).const_mul (2 * U ^ 2 * h ^ 3 / D ^ 2)
  have e : deriv (profile₂ D U h) = fun y => 2 * U ^ 2 * h ^ 3 / D ^ 2
      * ((2 / 105) * (y / h) + (1 / 4) * (-(7 / 60) * (y / h)
        + 17 / 60 * (y / h) ^ 3 - 7 / 20 * (y / h) ^ 5 + 3 / 28 * (y / h) ^ 7)) :=
    funext fun y => (hasDerivAt_profile₂ hh y).deriv
  rw [e, d2.deriv, taylorDiffusivity_sub hD, channelVelocity, profile]
  push_cast
  field_simp
  ring

/-- **The equations of the moments have solutions**: for a substance released uniformly over the
cross section, `m₀ = 1`, with `m₁` and `m₂` given by polynomials. -/
theorem isChannelMoments_uniform (hD : D ≠ 0) (hh : h ≠ 0) (U : ℝ) :
    ∃ m₁ m₂, IsChannelMoments D U h (fun _ _ => 1) m₁ m₂ := by
  have p1 : ∀ t : ℝ, deriv (fun y => U * t + profile D U h y) = deriv (profile D U h) := fun t =>
    funext fun y => deriv_const_add (U * t)
  have c2 : ∀ n : ℕ∞, ContDiff ℝ n (profile₂ D U h) := fun n => by
    have d : ContDiff ℝ n fun y : ℝ => y / h := contDiff_id.div_const h
    exact contDiff_const.mul ((contDiff_const.mul (d.pow 2)).add (contDiff_const.mul
      ((((contDiff_const.mul (d.pow 2)).add (contDiff_const.mul (d.pow 4))).sub
        (contDiff_const.mul (d.pow 6))).add (contDiff_const.mul (d.pow 8)))))
  set m₂ : ℝ → ℝ → ℝ := fun t y => (U * t) ^ 2 + 2 * U * t * profile D U h y
    + 2 * taylorDiffusivity D U h * t + profile₂ D U h y with hm₂
  have dy : ∀ t, deriv (m₂ t)
      = fun y => 2 * U * t * deriv (profile D U h) y + deriv (profile₂ D U h) y := by
    intro t
    funext y
    exact ((((((contDiff_profile (n := 1)).differentiable one_ne_zero y).hasDerivAt.const_mul
      (2 * U * t)).const_add ((U * t) ^ 2)).add_const (2 * taylorDiffusivity D U h * t)).add
      ((c2 1).differentiable one_ne_zero y).hasDerivAt).deriv
  have dt : ∀ t y, deriv (fun r => m₂ r y) t
      = 2 * (U * t) * U + 2 * U * profile D U h y + 2 * taylorDiffusivity D U h := by
    intro t y
    have u := (hasDerivAt_id' t).const_mul U
    refine (((((u.fun_pow 2).add (((hasDerivAt_id' t).const_mul (2 * U)).mul_const
      (profile D U h y))).add ((hasDerivAt_id' t).const_mul
      (2 * taylorDiffusivity D U h))).add_const (profile₂ D U h y)).congr_deriv ?_).deriv
    push_cast
    ring
  have walls : deriv (profile D U h) (-h) = 0 ∧ deriv (profile D U h) h = 0 ∧
      deriv (profile₂ D U h) (-h) = 0 ∧ deriv (profile₂ D U h) h = 0 := by
    simp only [deriv_profile hh, (hasDerivAt_profile₂ hh _).deriv, neg_div, div_self hh]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  refine ⟨fun t y => U * t + profile D U h y, m₂, contDiff_const,
    (contDiff_const.mul contDiff_fst).add (contDiff_profile.comp contDiff_snd), ?_,
    fun t _ y _ => by simp, fun t _ y _ => ?_, fun t _ y _ => ?_, fun t _ => by simp,
    fun t _ => ?_, fun t _ => ?_⟩
  · have p : ContDiff ℝ 2 fun q : ℝ × ℝ => profile D U h q.2 := contDiff_profile.comp contDiff_snd
    exact ((((contDiff_const.mul contDiff_fst).pow 2).add
      ((contDiff_const.mul contDiff_fst).mul p)).add (contDiff_const.mul contDiff_fst)).add
      ((c2 2).comp contDiff_snd)
  · have d : deriv (fun r => U * r + profile D U h y) t = U := by
      exact ((((hasDerivAt_id' t).const_mul U).add_const (profile D U h y)).congr_deriv
        (mul_one U)).deriv
    rw [d, p1, deriv_deriv_profile hh hD]
    ring
  · have dd : deriv (deriv (m₂ t)) y
        = 2 * U * t * deriv (deriv (profile D U h)) y + deriv (deriv (profile₂ D U h)) y := by
      rw [dy]
      exact (((((contDiff_profile (n := 2)).deriv' (n := 1)).differentiable
        one_ne_zero y).hasDerivAt.const_mul (2 * U * t)).add
        (((c2 2).deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt).deriv
    rw [dt, dd]
    linear_combination (-(2 * U * t)) * deriv_deriv_profile (D := D) (U := U) hh hD y
      - deriv_deriv_profile₂ (U := U) hh hD y
  · simp only [p1]
    exact ⟨walls.1, walls.2.1⟩
  · simp only [dy, walls.1, walls.2.1, walls.2.2.1, walls.2.2.2, mul_zero, add_zero, and_self]

end PhysicsMath.FluidDynamics.SlowFlows

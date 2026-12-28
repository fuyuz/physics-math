module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.Mathematics.ExponentialSeriesAsymptotics
public import PhysicsMath.QuantumFieldTheory.Casimir.Modes

/-!
# The Casimir effect between two plates

The electromagnetic field between two perfectly conducting plates at the distance `a`
(`ħ = c = 1`). The modes are plane waves along the plates, with the wave vector `k ∈ ℝ²`, times a
standing wave with the wave number `κ` across the gap, with `ω² = |k|² + κ²`. One polarization
has the Dirichlet wave numbers `πn/a`, `n ≥ 1`, the other one the Neumann wave numbers `πn/a`,
`n ≥ 0`. The energy per area with the cutoff `e^{-εω}` is `3a/(π²ε⁴) - π²/(720a³) + o(1)`; with a
third plate the divergent terms cancel and the plates attract each other with the force
`π²/(240a⁴)` per area.

## Physical assumptions
- Each mode of frequency `ω` contributes the ground state energy `ω/2`.
- The two polarizations of the field between ideal conductors are two scalar fields with
  Dirichlet and with Neumann boundary conditions. This decomposition of the solutions of
  Maxwell's equations is assumed, not derived here.
- The number of wave vectors `k` per area is `d²k/(2π)²`.
- The exponential cutoff `e^{-εω}`.

## Main definitions
- `planarEnergy ε κ`, `plateEnergy ε a`, `plateCasimirEnergy a`

## Main results
- `planarWave_solves`
- `planarEnergy_eq`, `planarEnergy_eq_integral`
- `tendsto_plateEnergy_sub`
- `tendsto_plateEnergy_box`, `tendsto_plateBoxEnergy_atTop`
- `neg_deriv_plateCasimirEnergy`

## Not covered
The derivation of the two polarizations from Maxwell's equations; other cutoff functions; real
materials, temperature.

## References
- H. B. G. Casimir, *On the attraction between two perfectly conducting plates*,
  Proc. K. Ned. Akad. Wet. **51**, 793 (1948)
-/

@[expose] public noncomputable section

open Real Set Filter MeasureTheory PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.QuantumFieldTheory.Casimir

variable {a L ε κ : ℝ}

/-- A plane wave along the plates times a mode across the gap solves the wave equation
`∂ₜ²u = Δu` if `ω² = k₁² + k₂² + κ²`. -/
theorem planarWave_solves {κ ω k₁ k₂ : ℝ} {f : ℝ → ℝ} (h : IsMode κ f)
    (hω : ω ^ 2 = k₁ ^ 2 + k₂ ^ 2 + κ ^ 2) (t x y z : ℝ) :
    let u := fun t x y z => f z * cos (k₁ * x + k₂ * y - ω * t)
    deriv (deriv fun s => u s x y z) t = deriv (deriv fun s => u t s y z) x
      + deriv (deriv fun s => u t x s z) y + deriv (deriv fun s => u t x y s) z := by
  intro u
  have key : ∀ (C b c s₀ : ℝ),
      deriv (deriv fun s => C * cos (b * s + c)) s₀ = -b ^ 2 * (C * cos (b * s₀ + c)) := by
    intro C b c s₀
    have h0 : ∀ s, HasDerivAt (fun s => b * s + c) b s := fun s => by
      simpa using ((hasDerivAt_id' s).const_mul b).add_const c
    have h1 : (deriv fun s => C * cos (b * s + c)) = fun s => C * (-sin (b * s + c) * b) :=
      funext fun s => (((h0 s).cos).const_mul C).deriv
    have h2 : HasDerivAt (fun s => C * (-sin (b * s + c) * b))
        (C * (-(cos (b * s₀ + c) * b) * b)) s₀ := (((h0 s₀).sin).neg.mul_const b).const_mul C
    rw [h1, h2.deriv]
    ring
  have et : (fun s => u s x y z) = fun s => f z * cos (-ω * s + (k₁ * x + k₂ * y)) := by
    funext s
    simp only [u]
    ring_nf
  have ex : (fun s => u t s y z) = fun s => f z * cos (k₁ * s + (k₂ * y - ω * t)) := by
    funext s
    simp only [u]
    ring_nf
  have ey : (fun s => u t x s z) = fun s => f z * cos (k₂ * s + (k₁ * x - ω * t)) := by
    funext s
    simp only [u]
    ring_nf
  have ez : (fun s => u t x y s) = fun s => f s * cos (k₁ * x + k₂ * y - ω * t) := rfl
  have hz : deriv (deriv fun s => u t x y s) z
      = -κ ^ 2 * f z * cos (k₁ * x + k₂ * y - ω * t) := by
    have h1 : (deriv fun s => f s * cos (k₁ * x + k₂ * y - ω * t))
        = fun s => deriv f s * cos (k₁ * x + k₂ * y - ω * t) :=
      funext fun s => deriv_mul_const (h.contDiff.differentiable two_ne_zero s) _
    rw [ez, h1, deriv_mul_const (h.contDiff.differentiable_deriv_two z), h.equation]
  have a1 : -ω * t + (k₁ * x + k₂ * y) = k₁ * x + k₂ * y - ω * t := by ring
  have a2 : k₁ * x + (k₂ * y - ω * t) = k₁ * x + k₂ * y - ω * t := by ring
  have a3 : k₂ * y + (k₁ * x - ω * t) = k₁ * x + k₂ * y - ω * t := by ring
  rw [hz, et, ex, ey, key, key, key, a1, a2, a3, neg_sq, hω]
  ring

/-- The zero-point energy per area of all modes with the wave number `κ` across the gap. -/
def planarEnergy (ε κ : ℝ) : ℝ :=
  (∫ k : EuclideanSpace ℝ (Fin 2),
    √(‖k‖ ^ 2 + κ ^ 2) / 2 * exp (-ε * √(‖k‖ ^ 2 + κ ^ 2))) / (2 * π) ^ 2

/-- A primitive of `-ω² e^{-εω}`, up to the sign. -/
private def tail (ε w : ℝ) : ℝ := exp (-ε * w) * (w ^ 2 / ε + 2 * w / ε ^ 2 + 2 / ε ^ 3)

private theorem hasDerivAt_neg_tail (hε : ε ≠ 0) (w : ℝ) :
    HasDerivAt (fun w => -tail ε w) (w ^ 2 * exp (-ε * w)) w := by
  have h1 : HasDerivAt (fun w => exp (-ε * w)) (exp (-ε * w) * -ε) w := by
    simpa using ((hasDerivAt_id' w).const_mul (-ε)).exp
  have h2 : HasDerivAt (fun w => w ^ 2 / ε + 2 * w / ε ^ 2 + 2 / ε ^ 3)
      (2 * w / ε + 2 / ε ^ 2) w := by
    refine ((((hasDerivAt_pow 2 w).div_const ε).add
      (((hasDerivAt_id' w).const_mul 2).div_const (ε ^ 2))).add_const _).congr_deriv ?_
    push_cast
    ring
  refine (h1.mul h2).neg.congr_deriv ?_
  field_simp
  ring

private theorem tendsto_tail (hε : 0 < ε) : Tendsto (tail ε) atTop (𝓝 0) := by
  have h : ∀ n : ℕ, Tendsto (fun w : ℝ => w ^ n * exp (-ε * w)) atTop (𝓝 0) := fun n => by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n ε hε).congr fun w => ?_
    rw [rpow_natCast]
  have h' := (((h 2).div_const ε).add (((h 1).const_mul 2).div_const (ε ^ 2))).add
    ((h 0).const_mul (2 / ε ^ 3))
  simp only [zero_div, mul_zero, add_zero] at h'
  refine h'.congr fun w => ?_
  rw [tail]
  ring

/-- **The integral over the wave vectors along the plates.** -/
theorem planarEnergy_eq (hε : 0 < ε) (hκ : 0 ≤ κ) :
    planarEnergy ε κ
      = exp (-ε * κ) * (κ ^ 2 / ε + 2 * κ / ε ^ 2 + 2 / ε ^ 3) / (4 * π) := by
  set w : ℝ → ℝ := fun r => √(r ^ 2 + κ ^ 2) with hw
  have hwc : Continuous w := by
    simp only [hw]
    fun_prop
  have hwd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt w (r / w r) r := by
    intro r (hr : 0 < r)
    have h0 : r ^ 2 + κ ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg (pow_pos hr 2) (sq_nonneg κ)).ne'
    refine (((hasDerivAt_pow 2 r).add_const (κ ^ 2)).sqrt h0).congr_deriv ?_
    rw [hw]
    push_cast
    rw [pow_one, mul_div_mul_left _ _ two_ne_zero]
  have hint : ∫ r in Ioi (0 : ℝ), r * w r * exp (-ε * w r) = tail ε κ := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg (g := fun r => -tail ε (w r))
      (g' := fun r => r * w r * exp (-ε * w r)) (a := 0) (l := 0) ?_ ?_ ?_ ?_
    · rw [h, zero_sub, neg_neg, hw]
      beta_reduce
      rw [zero_pow two_ne_zero, zero_add, sqrt_sq hκ]
    · exact ((continuous_iff_continuousAt.2 fun x =>
        (hasDerivAt_neg_tail hε.ne' x).continuousAt).comp hwc).continuousWithinAt
    · intro r hr
      have h0 : w r ≠ 0 := (sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hr 2)
        (sq_nonneg κ))).ne'
      refine ((hasDerivAt_neg_tail hε.ne' (w r)).comp r (hwd r hr)).congr_deriv ?_
      field_simp
    · intro r (hr : 0 < r)
      exact mul_nonneg (mul_nonneg hr.le (sqrt_nonneg _)) (exp_nonneg _)
    · have hinf : Tendsto w atTop atTop :=
        tendsto_atTop_mono (fun r => (le_abs_self r).trans
          (abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg κ)))) tendsto_id
      simpa using ((tendsto_tail hε).comp hinf).neg
  have hrad := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    (fun r => w r / 2 * exp (-ε * w r))
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Metric.ball 0 1) = π := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
    simp [pi_nonneg]
  have hhalf : ∫ y in Ioi (0 : ℝ), y ^ (2 - 1) • (w y / 2 * exp (-ε * w y)) = tail ε κ / 2 := by
    rw [← hint, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    beta_reduce
    rw [show 2 - 1 = 1 from rfl, pow_one, smul_eq_mul]
    ring
  rw [finrank_euclideanSpace_fin, hball, hhalf, nsmul_eq_mul, smul_eq_mul] at hrad
  rw [planarEnergy, hrad, tail]
  have := pi_ne_zero
  push_cast
  ring_nf
  field_simp

/-- The same as an integral over the frequencies. -/
theorem planarEnergy_eq_integral (hε : 0 < ε) (hκ : 0 ≤ κ) :
    planarEnergy ε κ = (∫ ω in Ioi κ, ω ^ 2 * exp (-ε * ω)) / (4 * π) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg (g := fun w => -tail ε w)
    (g' := fun w => w ^ 2 * exp (-ε * w)) (a := κ) (l := 0)
    (hasDerivAt_neg_tail hε.ne' κ).continuousAt.continuousWithinAt
    (fun x _ => hasDerivAt_neg_tail hε.ne' x)
    (fun x _ => mul_nonneg (sq_nonneg x) (exp_nonneg _))
    (by simpa using (tendsto_tail hε).neg)
  rw [planarEnergy_eq hε hκ, h, zero_sub, neg_neg, tail]

/-- The energy per area between two plates at the distance `a`, with the cutoff `e^{-εω}`: both
polarizations. -/
def plateEnergy (ε a : ℝ) : ℝ :=
  (∑' κ : dirichletFrequencies a, planarEnergy ε κ)
    + ∑' κ : neumannFrequencies a, planarEnergy ε κ

/-- The terms of the sum over `n ≥ 1`. -/
private theorem hasSum_planarEnergy_succ (hε : 0 < ε) (ha : 0 < a) :
    HasSum (fun n : ℕ => planarEnergy ε (π * (n + 1) / a))
      (((ε * π / a) ^ 2 * (sinh (ε * π / a) / (2 * (cosh (ε * π / a) - 1) ^ 2))
        + 2 * (ε * π / a) * (1 / (2 * (cosh (ε * π / a) - 1)))
        + 2 * ((sinh (ε * π / a) / (cosh (ε * π / a) - 1) - 1) / 2)) / (4 * π * ε ^ 3)) := by
  set x := ε * π / a with hx
  have hx0 : 0 < x := div_pos (mul_pos hε pi_pos) ha
  refine ((((hasSum_sq_mul_exp_neg hx0).mul_left (x ^ 2)).add
    ((hasSum_mul_exp_neg hx0).mul_left (2 * x))).add
    ((hasSum_exp_neg hx0).mul_left 2)).div_const (4 * π * ε ^ 3) |>.congr_fun fun n => ?_
  rw [planarEnergy_eq hε (div_nonneg (mul_nonneg pi_nonneg n.cast_add_one_pos.le) ha.le)]
  have e : -ε * (π * (n + 1) / a) = -(((n : ℝ) + 1) * x) := by
    rw [hx]
    ring
  have e' : π * (n + 1) / a = ((n : ℝ) + 1) * x / ε := by
    rw [hx]
    have := hε.ne'
    field_simp
  rw [e, e']
  have := hε.ne'
  have := pi_ne_zero
  field_simp

private theorem injective_wavenumber (ha : a ≠ 0) :
    Function.Injective fun n : ℕ => π * n / a := by
  intro m n h
  rw [div_left_inj₀ ha, mul_right_inj' pi_ne_zero] at h
  exact_mod_cast h

private theorem injective_wavenumber_succ (ha : a ≠ 0) :
    Function.Injective fun n : ℕ => π * (n + 1) / a := by
  intro m n h
  rw [div_left_inj₀ ha, mul_right_inj' pi_ne_zero] at h
  exact_mod_cast add_right_cancel h

private theorem hasSum_dirichlet_planarEnergy (hε : 0 < ε) (ha : 0 < a) :
    HasSum (fun κ : dirichletFrequencies a => planarEnergy ε κ)
      (∑' n : ℕ, planarEnergy ε (π * (n + 1) / a)) := by
  rw [dirichletFrequencies_eq ha,
    ← (Equiv.ofInjective _ (injective_wavenumber_succ ha.ne')).hasSum_iff]
  exact (hasSum_planarEnergy_succ hε ha).summable.hasSum

private theorem hasSum_neumann_planarEnergy (hε : 0 < ε) (ha : 0 < a) :
    HasSum (fun κ : neumannFrequencies a => planarEnergy ε κ)
      (planarEnergy ε 0 + ∑' n : ℕ, planarEnergy ε (π * (n + 1) / a)) := by
  rw [neumannFrequencies_eq ha,
    ← (Equiv.ofInjective _ (injective_wavenumber ha.ne')).hasSum_iff]
  have h : HasSum (fun n : ℕ => planarEnergy ε (π * (n + 1 : ℕ) / a))
      (∑' n : ℕ, planarEnergy ε (π * (n + 1) / a)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (hasSum_planarEnergy_succ hε ha).summable.hasSum
  have h' := HasSum.zero_add (f := fun n : ℕ => planarEnergy ε (π * n / a)) h
  rwa [Nat.cast_zero, mul_zero, zero_div] at h'

/-- The regularized energy consists of convergent sums. -/
theorem summable_plateEnergy (hε : 0 < ε) (ha : 0 < a) :
    (Summable fun κ : dirichletFrequencies a => planarEnergy ε κ) ∧
      Summable fun κ : neumannFrequencies a => planarEnergy ε κ :=
  ⟨(hasSum_dirichlet_planarEnergy hε ha).summable, (hasSum_neumann_planarEnergy hε ha).summable⟩

private theorem plateEnergy_eq (hε : 0 < ε) (ha : 0 < a) :
    plateEnergy ε a = (sinh (ε * π / a) / (cosh (ε * π / a) - 1)
      + (ε * π / a) / (cosh (ε * π / a) - 1)
      + (ε * π / a) ^ 2 * sinh (ε * π / a) / (2 * (cosh (ε * π / a) - 1) ^ 2))
        / (2 * π * ε ^ 3) := by
  rw [plateEnergy, (hasSum_dirichlet_planarEnergy hε ha).tsum_eq,
    (hasSum_neumann_planarEnergy hε ha).tsum_eq, (hasSum_planarEnergy_succ hε ha).tsum_eq,
    planarEnergy_eq hε le_rfl, mul_zero, exp_zero]
  generalize sinh (ε * π / a) = s
  generalize cosh (ε * π / a) - 1 = c
  generalize ε * π / a = x
  have := hε.ne'
  have := pi_ne_zero
  ring

/-- **The regularized energy per area** is `3a/(π²ε⁴) - π²/(720a³) + o(1)`. -/
theorem tendsto_plateEnergy_sub (ha : 0 < a) :
    Tendsto (fun ε => plateEnergy ε a - 3 * a / (π ^ 2 * ε ^ 4)) (𝓝[>] 0)
      (𝓝 (-(π ^ 2 / (720 * a ^ 3)))) := by
  have hx : Tendsto (fun ε : ℝ => ε * π / a) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun ε : ℝ => ε * π / a := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (div_pos (mul_pos hε pi_pos) ha).ne'
  have h := (tendsto_coth_combination.comp hx).const_mul (π ^ 2 / (2 * a ^ 3))
  have e : π ^ 2 / (2 * a ^ 3) * -(1 / 360) = -(π ^ 2 / (720 * a ^ 3)) := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Function.comp_apply, plateEnergy_eq hε ha]
  have h1 := pi_ne_zero
  have h2 := ha.ne'
  have h3 := hε.ne'
  set x := ε * π / a with hxdef
  have hε' : ε = x * a / π := by
    rw [hxdef]
    field_simp
  have hx0 : x ≠ 0 := (div_pos (mul_pos hε pi_pos) ha).ne'
  rw [hε']
  field_simp
  ring

/-- The energy per area that is left after the cutoff is removed. -/
def plateCasimirEnergy (a : ℝ) : ℝ := -(π ^ 2 / (720 * a ^ 3))

/-- **The Casimir energy with a third plate**: the divergent terms cancel. -/
theorem tendsto_plateEnergy_box (ha : 0 < a) (haL : a < L) :
    Tendsto (fun ε => plateEnergy ε a + plateEnergy ε (L - a) - plateEnergy ε L)
      (𝓝[>] 0) (𝓝 (plateCasimirEnergy a + plateCasimirEnergy (L - a)
        - plateCasimirEnergy L)) := by
  refine (((tendsto_plateEnergy_sub ha).add (tendsto_plateEnergy_sub (sub_pos.2 haL))).sub
    (tendsto_plateEnergy_sub (ha.trans haL))).congr fun ε => ?_
  ring

/-- If the third plate is far away, the energy of the gap remains. -/
theorem tendsto_plateBoxEnergy_atTop (a : ℝ) :
    Tendsto (fun L => plateCasimirEnergy a + plateCasimirEnergy (L - a) - plateCasimirEnergy L)
      atTop (𝓝 (plateCasimirEnergy a)) := by
  have h : Tendsto plateCasimirEnergy atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 3).const_mul (-(π ^ 2 / 720))
    rw [zero_pow three_ne_zero, mul_zero] at h
    exact h.congr fun L => by rw [plateCasimirEnergy]; ring
  have h1 := h.comp (tendsto_atTop_add_const_right atTop (-a) tendsto_id)
  have h2 := (h1.const_add (plateCasimirEnergy a)).sub h
  rwa [add_zero, sub_zero] at h2

/-- **The Casimir force per area** is `-π²/(240a⁴)`: the plates attract each other. -/
theorem neg_deriv_plateCasimirEnergy (ha : a ≠ 0) :
    -deriv plateCasimirEnergy a = -(π ^ 2 / (240 * a ^ 4)) := by
  have e : plateCasimirEnergy = fun x => -(π ^ 2 / 720) * (x ^ 3)⁻¹ := by
    funext x
    rw [plateCasimirEnergy]
    ring
  have h := ((hasDerivAt_pow 3 a).inv (pow_ne_zero 3 ha)).const_mul (-(π ^ 2 / 720))
  rw [e, (show HasDerivAt (fun x => -(π ^ 2 / 720) * (x ^ 3)⁻¹) _ a from h).deriv]
  field_simp
  ring

end PhysicsMath.QuantumFieldTheory.Casimir

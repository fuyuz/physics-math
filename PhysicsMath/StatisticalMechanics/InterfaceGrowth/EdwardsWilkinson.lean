module

public import PhysicsMath.Mathematics.ElementaryIntegrals
public import PhysicsMath.StatisticalMechanics.BrownianMotion.Solution

/-!
# The equation of Edwards and Wilkinson on a ring

A surface of height `h(t, x)` on a ring of length `L` that is smoothed by surface tension and
roughened by random deposition, `∂ₜh = ν ∂ₓ²h + η`. In the Fourier modes
`√(2/L) cos kx` and `√(2/L) sin kx`, `k = 2πn/L`, `n ≥ 1`, the amplitudes obey independent
Langevin equations `da = -νk² a dt + √(2Δ) dw`. The surface starts flat. The mean height (`n = 0`)
drops out of the width and is left out.

## Physical assumptions
The equation of Edwards and Wilkinson (the equation of Kardar, Parisi and Zhang with `λ = 0`)
with a random source. The source is described mode by mode: its integral over `[0, t]` is
`√(2Δ)` times a Brownian motion for every mode (`IsRandomForce`), with the noise strength `Δ` as an
input. The random motion of each mode is the Langevin equation of `BrownianMotion/`. Only finitely
many modes are summed here; the sum over all modes is taken in `Roughness.lean` for the mean
square of the width.

## Main definitions
- `waveNumber`, `mode`: the orthonormal Fourier modes
- `modeAmplitude`: the amplitude of a mode for a path of the random force
- `surface`: the height built from finitely many modes
- `widthSq`: the square of the width, the spatial average of `(h - h̄)²`

## Main results
- `isLangevinMotion_modeAmplitude`: each amplitude solves a Langevin equation
- `surface_eq_integral`: the surface solves the equation of Edwards and Wilkinson (in integrated
  form)
- `integral_sq_modeAmplitude`: the variance `Δ/(νk²) (1 - e^{-2νk²t})`
- `widthSq_surface`: the width in terms of the amplitudes
- `integral_widthSq_surface`: **the mean square of the width**

The mean does not use the independence of the modes (which determines the distribution of the
width), so independence is not assumed.

## Not covered
The convergence of the random series for the surface itself and the distribution of the width.

## References
- S. F. Edwards, D. R. Wilkinson, *The surface statistics of a granular aggregate*, Proc. R. Soc.
  Lond. A **381**, 17 (1982)
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Set intervalIntegral PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.BrownianMotion
open scoped NNReal

namespace PhysicsMath.StatisticalMechanics.InterfaceGrowth

variable {ν Δ L κ t x : ℝ} {N : ℕ}

/-- The wave number `k = 2π(n + 1)/L` of the mode number `n + 1` on a ring of length `L`. -/
noncomputable def waveNumber (L : ℝ) (n : ℕ) : ℝ :=
  2 * π * (n + 1) / L

theorem waveNumber_pos (hL : 0 < L) (n : ℕ) : 0 < waveNumber L n := by
  unfold waveNumber
  positivity

/-- The modes of the ring, normalized in `L²`: `√(2/L) cos kx` for `i = (n, true)` and
`√(2/L) sin kx` for `i = (n, false)`. -/
noncomputable def mode (L : ℝ) (i : ℕ × Bool) (x : ℝ) : ℝ :=
  √(2 / L) * if i.2 then cos (waveNumber L i.1 * x) else sin (waveNumber L i.1 * x)

@[fun_prop]
theorem continuous_mode (L : ℝ) (i : ℕ × Bool) : Continuous (mode L i) := by
  unfold mode
  split_ifs <;> fun_prop

/-! ### Orthogonality -/

/-- Each mode has the mean `0`. -/
theorem integral_mode (hL : L ≠ 0) (i : ℕ × Bool) : ∫ x in (0 : ℝ)..L, mode L i x = 0 := by
  have h : ∀ x, waveNumber L i.1 * x = 2 * π * ((i.1 + 1 : ℤ)) / L * x := fun x => by
    rw [waveNumber]
    push_cast
    ring
  have hn : (i.1 + 1 : ℤ) ≠ 0 := by positivity
  unfold mode
  simp only [h, intervalIntegral.integral_const_mul]
  split_ifs
  · rw [integral_cos_two_pi_int hL, ite_eq_right hn, mul_zero]
  · rw [integral_sin_two_pi_int hL, mul_zero]

/-- **The modes are orthonormal.** -/
theorem integral_mode_mul_mode (hL : 0 < L) (i j : ℕ × Bool) :
    ∫ x in (0 : ℝ)..L, mode L i x * mode L j x = if i = j then 1 else 0 := by
  obtain ⟨n, a⟩ := i
  obtain ⟨m, b⟩ := j
  have hL' := hL.ne'
  have hs : √(2 / L) * √(2 / L) = 2 / L := mul_self_sqrt (by positivity)
  set d : ℤ := n - m with hd
  set e : ℤ := n + m + 2 with he
  have he0 : e ≠ 0 := by positivity
  have hd0 : d = 0 ↔ n = m := by rw [hd, sub_eq_zero, Nat.cast_inj]
  have hdiff : ∀ x, waveNumber L n * x - waveNumber L m * x = 2 * π * d / L * x := fun x => by
    simp only [waveNumber, hd]
    push_cast
    ring
  have hsum : ∀ x, waveNumber L n * x + waveNumber L m * x = 2 * π * e / L * x := fun x => by
    simp only [waveNumber, he]
    push_cast
    ring
  have hi : ∀ (g : ℝ → ℝ), Continuous g → IntervalIntegrable g volume 0 L :=
    fun g hg => hg.intervalIntegrable _ _
  have key : ∀ (g g' : ℝ → ℝ) (c : ℝ), Continuous g → Continuous g' →
      (∀ x, mode L (n, a) x * mode L (m, b) x = (g x + c * g' x) / L) →
      ∫ x in (0 : ℝ)..L, mode L (n, a) x * mode L (m, b) x
        = ((∫ x in (0 : ℝ)..L, g x) + c * ∫ x in (0 : ℝ)..L, g' x) / L := by
    intro g g' c hg hg' h
    simp only [h]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hi g hg)
      (hi (fun x => c * g' x) (hg'.const_mul c)), intervalIntegral.integral_const_mul]
  have hprod : ∀ p q : ℝ, √(2 / L) * p * (√(2 / L) * q) = 2 * p * q / L := fun p q => by
    rw [mul_mul_mul_comm, hs]
    ring
  cases a <;> cases b
  · rw [key (fun x => cos (2 * π * d / L * x)) (fun x => cos (2 * π * e / L * x)) (-1)
      (by fun_prop) (by fun_prop) fun x => ?_,
      integral_cos_two_pi_int hL', integral_cos_two_pi_int hL',
      ite_eq_right he0]
    · simp only [Prod.mk.injEq, and_true, hd0]
      split_ifs <;> simp [hL']
    · simp only [mode, Bool.false_eq_true, ↓reduceIte, hprod, ← hdiff, ← hsum, cos_sub, cos_add]
      ring
  · rw [key (fun x => sin (2 * π * e / L * x)) (fun x => sin (2 * π * d / L * x)) 1
      (by fun_prop) (by fun_prop) fun x => ?_,
      integral_sin_two_pi_int hL', integral_sin_two_pi_int hL']
    · simp
    · simp only [mode, Bool.false_eq_true, ↓reduceIte, hprod, ← hdiff, ← hsum, sin_sub, sin_add]
      ring
  · rw [key (fun x => sin (2 * π * e / L * x)) (fun x => sin (2 * π * d / L * x)) (-1)
      (by fun_prop) (by fun_prop) fun x => ?_,
      integral_sin_two_pi_int hL', integral_sin_two_pi_int hL']
    · simp
    · simp only [mode, Bool.false_eq_true, ↓reduceIte, hprod, ← hdiff, ← hsum, sin_sub, sin_add]
      ring
  · rw [key (fun x => cos (2 * π * d / L * x)) (fun x => cos (2 * π * e / L * x)) 1
      (by fun_prop) (by fun_prop) fun x => ?_,
      integral_cos_two_pi_int hL', integral_cos_two_pi_int hL',
      ite_eq_right he0]
    · simp only [Prod.mk.injEq, and_true, hd0]
      split_ifs <;> simp [hL']
    · simp only [mode, ↓reduceIte, hprod, ← hdiff, ← hsum, cos_sub, cos_add]
      ring

/-! ### The amplitudes -/

/-- The amplitude at time `t` of the mode with wave number `κ`, which starts at `0` and is driven by
the path `w` of the random force: `√(2Δ) ∫₀ᵗ e^{-νκ²(t-s)} dw(s)`. -/
noncomputable def modeAmplitude (ν Δ κ : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  √(2 * Δ) * noiseIntegral (ν * κ ^ 2) w t

/-- The amplitude of a mode as a Brownian particle of unit mass, with the friction `νκ²` and the
random force of strength `√(2Δ)`. -/
noncomputable def modeParticle (ν Δ κ : ℝ) (hν : 0 < ν) (hκ : 0 < κ) : Particle where
  mass := 1
  friction := ν * κ ^ 2
  noise := √(2 * Δ)
  mass_pos := one_pos
  friction_pos := mul_pos hν (pow_pos hκ 2)

private theorem velocity_modeParticle (hν : 0 < ν) (hκ : 0 < κ) {w : ℝ → ℝ} (hw : Continuous w) :
    velocity (modeParticle ν Δ κ hν hκ) 0 0 w = modeAmplitude ν Δ κ w := by
  funext t
  rw [velocity_eq_add _ (F := 0) continuous_zero hw]
  simp [modeAmplitude, modeParticle, Particle.rate, expConvolution]

/-- **Each amplitude solves the Langevin equation** `da = -νκ² a dt + √(2Δ) dw`. -/
theorem isLangevinMotion_modeAmplitude (hν : 0 < ν) (hκ : 0 < κ) {w : ℝ → ℝ} (hw : Continuous w)
    (hw0 : w 0 = 0) :
    IsLangevinMotion (modeParticle ν Δ κ hν hκ) 0 w
      (position (modeParticle ν Δ κ hν hκ) 0 0 0 w) (modeAmplitude ν Δ κ w) := by
  rw [← velocity_modeParticle hν hκ hw]
  exact isLangevinMotion_velocity _ continuous_zero hw hw0 0 0

private theorem continuous_modeAmplitude (hν : 0 < ν) (hκ : 0 < κ) {w : ℝ → ℝ}
    (hw : Continuous w) : Continuous (modeAmplitude ν Δ κ w) := by
  rw [← velocity_modeParticle hν hκ hw]
  exact continuous_velocity _ continuous_zero hw 0

private theorem modeAmplitude_eq (hν : 0 < ν) (hκ : 0 < κ) {w : ℝ → ℝ} (hw : Continuous w)
    (hw0 : w 0 = 0) (ht : 0 ≤ t) :
    modeAmplitude ν Δ κ w t
      = -(ν * κ ^ 2) * (∫ s in (0 : ℝ)..t, modeAmplitude ν Δ κ w s) + √(2 * Δ) * w t := by
  have h := (isLangevinMotion_modeAmplitude (Δ := Δ) hν hκ hw hw0).momentum t ht
  have h0 : modeAmplitude ν Δ κ w 0 = 0 := by
    rw [← velocity_modeParticle hν hκ hw]
    exact velocity_zero _ _ hw0
  simp only [modeParticle, h0, Pi.zero_apply, intervalIntegral.integral_zero] at h
  linarith

/-! ### The surface -/

/-- The height of the surface built from the modes `n = 1, …, N`, for the paths `w i` of the random
forces. -/
noncomputable def surface (ν Δ L : ℝ) (N : ℕ) (w : ℕ × Bool → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N ×ˢ Finset.univ,
    modeAmplitude ν Δ (waveNumber L i.1) (w i) t * mode L i x

private theorem deriv_deriv_mode (L : ℝ) (i : ℕ × Bool) (x : ℝ) :
    HasDerivAt (mode L i) (deriv (mode L i) x) x
      ∧ HasDerivAt (deriv (mode L i)) (-(waveNumber L i.1) ^ 2 * mode L i x) x := by
  set k := waveNumber L i.1 with hk
  have hlin : ∀ y, HasDerivAt (fun y => k * y) k y := fun y => by
    simpa using (hasDerivAt_id y).const_mul k
  unfold mode
  rw [← hk]
  cases i.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : ∀ y, HasDerivAt (fun y => √(2 / L) * sin (k * y))
        (√(2 / L) * (cos (k * y) * k)) y := fun y => (hlin y).sin.const_mul _
    have h2 : deriv (fun y => √(2 / L) * sin (k * y)) = fun y => √(2 / L) * (cos (k * y) * k) :=
      funext fun y => (h1 y).deriv
    rw [h2]
    refine ⟨h1 x, (((hlin x).cos.mul_const k).const_mul _).congr_deriv ?_⟩
    ring
  · simp only [↓reduceIte]
    have h1 : ∀ y, HasDerivAt (fun y => √(2 / L) * cos (k * y))
        (√(2 / L) * (-sin (k * y) * k)) y := fun y => (hlin y).cos.const_mul _
    have h2 : deriv (fun y => √(2 / L) * cos (k * y)) = fun y => √(2 / L) * (-sin (k * y) * k) :=
      funext fun y => (h1 y).deriv
    rw [h2]
    refine ⟨h1 x, ((((hlin x).sin.fun_neg).mul_const k).const_mul _).congr_deriv ?_⟩
    ring

private theorem deriv_deriv_surface (ν Δ L : ℝ) (N : ℕ) (w : ℕ × Bool → ℝ → ℝ) (t x : ℝ) :
    deriv (deriv (surface ν Δ L N w t)) x
      = ∑ i ∈ Finset.range N ×ˢ Finset.univ,
        modeAmplitude ν Δ (waveNumber L i.1) (w i) t * (-(waveNumber L i.1) ^ 2 * mode L i x) := by
  have h1 : deriv (surface ν Δ L N w t)
      = fun y => ∑ i ∈ Finset.range N ×ˢ Finset.univ,
        modeAmplitude ν Δ (waveNumber L i.1) (w i) t * deriv (mode L i) y :=
    funext fun y => (HasDerivAt.fun_sum fun i _ =>
      (deriv_deriv_mode L i y).1.const_mul _).deriv
  rw [h1]
  exact (HasDerivAt.fun_sum fun i _ => (deriv_deriv_mode L i x).2.const_mul _).deriv

/-- **The surface solves the equation of Edwards and Wilkinson** in integrated form,
`h(t, x) = ∫₀ᵗ ν ∂ₓ²h(s, x) ds + √(2Δ) ∑ wᵢ(t) eᵢ(x)`. -/
theorem surface_eq_integral (hν : 0 < ν) (hL : 0 < L) {w : ℕ × Bool → ℝ → ℝ}
    (hw : ∀ i, Continuous (w i)) (hw0 : ∀ i, w i 0 = 0) (N : ℕ) (ht : 0 ≤ t) (x : ℝ) :
    surface ν Δ L N w t x = (∫ s in (0 : ℝ)..t, ν * deriv (deriv (surface ν Δ L N w s)) x)
      + √(2 * Δ) * ∑ i ∈ Finset.range N ×ˢ Finset.univ, w i t * mode L i x := by
  have hc : ∀ i : ℕ × Bool, Continuous (modeAmplitude ν Δ (waveNumber L i.1) (w i)) :=
    fun i => continuous_modeAmplitude hν (waveNumber_pos hL _) (hw i)
  simp only [deriv_deriv_surface, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    ((hc i).mul_const _).intervalIntegrable _ _, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, surface]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_mul_const,
    modeAmplitude_eq hν (waveNumber_pos hL _) (hw i) (hw0 i) ht]
  ring

/-! ### The width -/

/-- The square of the width of a surface on the ring of length `L`: the spatial average of
`(h - h̄)²`, where `h̄` is the mean height. -/
noncomputable def widthSq (L : ℝ) (h : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..L, (h x - (∫ y in (0 : ℝ)..L, h y) / L) ^ 2) / L

private theorem widthSq_sum_mode (hL : 0 < L) (I : Finset (ℕ × Bool)) (a : ℕ × Bool → ℝ) :
    widthSq L (fun x => ∑ i ∈ I, a i * mode L i x) = (∑ i ∈ I, a i ^ 2) / L := by
  have hmean : ∫ x in (0 : ℝ)..L, ∑ i ∈ I, a i * mode L i x = 0 := by
    rw [intervalIntegral.integral_finsetSum fun i _ =>
      (by fun_prop : Continuous fun x => a i * mode L i x).intervalIntegrable _ _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_mode hL.ne', mul_zero]
  have hsq : ∀ x, (∑ i ∈ I, a i * mode L i x) ^ 2
      = ∑ i ∈ I, ∑ j ∈ I, a i * a j * (mode L i x * mode L j x) := fun x => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hint : ∫ x in (0 : ℝ)..L, (∑ i ∈ I, a i * mode L i x) ^ 2 = ∑ i ∈ I, a i ^ 2 := by
    simp only [hsq]
    rw [intervalIntegral.integral_finsetSum fun i _ =>
      (by fun_prop : Continuous fun x => ∑ j ∈ I, a i * a j * (mode L i x * mode L j x))
        |>.intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      (by fun_prop : Continuous fun x => a i * a j * (mode L i x * mode L j x))
        |>.intervalIntegrable _ _]
    simp only [intervalIntegral.integral_const_mul, integral_mode_mul_mode hL, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, ite_eq_left hi, sq]
  simp only [widthSq, hmean, zero_div, sub_zero, hint]

/-- **The square of the width is the sum of the squares of the amplitudes**, divided by `L`. -/
theorem widthSq_surface (hL : 0 < L) (w : ℕ × Bool → ℝ → ℝ) (N : ℕ) (t : ℝ) :
    widthSq L (surface ν Δ L N w t)
      = (∑ i ∈ Finset.range N ×ˢ Finset.univ,
          modeAmplitude ν Δ (waveNumber L i.1) (w i) t ^ 2) / L :=
  widthSq_sum_mode hL _ _

/-! ### The random surface -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- The random part of an amplitude is Gaussian (`hasLaw_noiseIntegral`). -/
private theorem hasLaw_noiseIntegral_of_isRandomForce (hW : IsRandomForce W P) (hκ : κ ≠ 0)
    (ht : 0 ≤ t) :
    HasLaw (fun ω => noiseIntegral κ (path W ω) t)
      (gaussianReal 0 ((1 - exp (-(2 * κ) * t)) / (2 * κ)).toNNReal) P := by
  have : IsProbabilityMeasure P :=
    hW.brownian.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let E : Ensemble P :=
    { force := W
      initialPosition := 0
      initialVelocity := 0
      isRandomForce := hW
      aemeasurable_initialPosition := aemeasurable_const
      aemeasurable_initialVelocity := aemeasurable_const
      independent := indepFun_const_left (0, 0) _ }
  exact E.hasLaw_noiseIntegral hκ ht

private theorem memLp_modeAmplitude (hW : IsRandomForce W P) (hν : 0 < ν) (hκ : 0 < κ)
    (ht : 0 ≤ t) : MemLp (fun ω => modeAmplitude ν Δ κ (path W ω) t) 2 P := by
  have h := hasLaw_noiseIntegral_of_isRandomForce hW (mul_pos hν (pow_pos hκ 2)).ne' ht
  have h2 : MemLp (id : ℝ → ℝ) 2 (P.map fun ω => noiseIntegral (ν * κ ^ 2) (path W ω) t) := by
    rw [h.map_eq]
    exact memLp_id_gaussianReal 2
  exact (h2.comp_of_map h.aemeasurable).const_mul _

/-- **The variance of a mode** is `Δ/(νκ²) (1 - e^{-2νκ²t})`. -/
theorem integral_sq_modeAmplitude (hW : IsRandomForce W P) (hν : 0 < ν) (hΔ : 0 ≤ Δ)
    (hκ : 0 < κ) (ht : 0 ≤ t) :
    ∫ ω, modeAmplitude ν Δ κ (path W ω) t ^ 2 ∂P
      = Δ / (ν * κ ^ 2) * (1 - exp (-(2 * (ν * κ ^ 2)) * t)) := by
  have hk : 0 < ν * κ ^ 2 := mul_pos hν (pow_pos hκ 2)
  have h := hasLaw_noiseIntegral_of_isRandomForce hW hk.ne' ht
  have hv : 0 ≤ (1 - exp (-(2 * (ν * κ ^ 2)) * t)) / (2 * (ν * κ ^ 2)) := by
    refine div_nonneg (sub_nonneg.2 (exp_le_one_iff.2 ?_)) (by positivity)
    rw [neg_mul, neg_nonpos]
    positivity
  have hmean : ∫ ω, noiseIntegral (ν * κ ^ 2) (path W ω) t ∂P = 0 := by
    rw [h.integral_eq, integral_id_gaussianReal]
  have hsq : ∫ ω, noiseIntegral (ν * κ ^ 2) (path W ω) t ^ 2 ∂P
      = (1 - exp (-(2 * (ν * κ ^ 2)) * t)) / (2 * (ν * κ ^ 2)) := by
    rw [← variance_of_integral_eq_zero h.aemeasurable hmean, h.variance_eq,
      variance_id_gaussianReal, Real.coe_toNNReal _ hv]
  simp only [modeAmplitude, mul_pow, MeasureTheory.integral_const_mul, hsq]
  rw [sq_sqrt (by positivity)]
  have := hν.ne'
  have := hκ.ne'
  field_simp

/-- **The mean square of the width** of the surface built from the modes `n = 1, …, N`:
`(2/L) ∑ Δ/(νk²) (1 - e^{-2νk²t})`. -/
theorem integral_widthSq_surface {W : ℕ × Bool → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsRandomForce (W i) P)
    (hν : 0 < ν) (hΔ : 0 ≤ Δ) (hL : 0 < L) (N : ℕ) (ht : 0 ≤ t) :
    ∫ ω, widthSq L (surface ν Δ L N (fun i => path (W i) ω) t) ∂P
      = 2 / L * ∑ n ∈ Finset.range N, Δ / (ν * waveNumber L n ^ 2)
          * (1 - exp (-(2 * (ν * waveNumber L n ^ 2)) * t)) := by
  simp only [widthSq_surface hL]
  rw [MeasureTheory.integral_div, integral_finsetSum _ fun i _ =>
    (memLp_modeAmplitude (hW i) hν (waveNumber_pos hL _) ht).integrable_sq]
  simp only [integral_sq_modeAmplitude (hW _) hν hΔ (waveNumber_pos hL _) ht, Finset.sum_product,
    Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat,
    ← Finset.mul_sum]
  ring

end PhysicsMath.StatisticalMechanics.InterfaceGrowth

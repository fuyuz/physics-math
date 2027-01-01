module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import PhysicsMath.ClassicalFieldTheory.Solitons.Quartic
public import PhysicsMath.ClassicalFieldTheory.Solitons.Stability

/-!
# Small oscillations of the quartic kink

The linearized equation at the kink of the quartic potential is `-f'' + U''(φ₀) f = ω² f` with
`U''(φ₀) = λ v² (3 tanh² z - 1)`, where `z = m x/2` and `m² = 2 λ v² = U''(±v)` is the square of
the mass of the small oscillations of the vacuum. Besides the zero mode (translations) there is a
further bound state, `sinh z / cosh² z` with `ω² = 3m²/4`: the kink can vibrate. The other
solutions with `ω² = k² + m²` are `e^{ikx} (3 tanh² z - 1 - (2k/m)² - 3i (2k/m) tanh z)`: a wave
passes the kink **without reflection**, and only its phase changes.

## Physical assumptions
The linearization of the field equation of `ScalarField.lean` with the quartic potential.

## Main definitions
- `quarticMesonMass lam v = √(2 λ) v`
- `quarticShapeMode`, `quarticScatteringWave`

## Main results
- `quarticShapeMode_eq`, `integrable_quarticShapeMode_sq`: the vibration of the kink
- `quarticScatteringWave_eq`: the scattering solutions
- `tendsto_quarticScatteringWave_atTop`, `tendsto_quarticScatteringWave_atBot`: they are a single
  plane wave on both sides

## Not covered
The completeness of these solutions, and the quantum correction to the mass of the kink.

## References
- R. F. Dashen, B. Hasslacher, A. Neveu, *Nonperturbative methods and extended-hadron models in
  field theory. II. Two-dimensional models and extended hadrons*, Phys. Rev. D **10**, 4130 (1974)
-/

@[expose] public section

open Real Set Filter MeasureTheory Complex PhysicsMath.Mathematics
open scoped Topology ContDiff

namespace PhysicsMath.ClassicalFieldTheory.Solitons

variable {lam v k : ℝ}

/-- The mass `m = √(2λ) v` of the small oscillations of the vacuum, `m² = U''(±v)`. -/
noncomputable def quarticMesonMass (lam v : ℝ) : ℝ := √(2 * lam) * v

/-- `U''(φ₀) = λ v² (3 tanh² (κx) - 1)` at the kink. -/
theorem deriv_deriv_quarticPotential_kink (lam v x : ℝ) :
    deriv (deriv (quarticPotential lam v)) (quarticKink lam v x)
      = lam * v ^ 2 * (3 * Real.tanh (quarticKinkSlope lam v * x) ^ 2 - 1) := by
  have h1 : deriv (quarticPotential lam v) = fun y => lam * (y ^ 3 - v ^ 2 * y) := by
    funext y
    refine (((((hasDerivAt_pow 2 y).sub_const (v ^ 2)).fun_pow 2).const_mul (lam / 4))
      |>.congr_deriv ?_).deriv
    push_cast
    ring
  have h2 : HasDerivAt (fun y => lam * (y ^ 3 - v ^ 2 * y))
      (lam * (3 * quarticKink lam v x ^ 2 - v ^ 2)) (quarticKink lam v x) := by
    refine (((hasDerivAt_pow 3 _).sub ((hasDerivAt_id _).const_mul (v ^ 2))).const_mul
      lam).congr_deriv ?_
    push_cast
    ring
  rw [h1, h2.deriv, quarticKink]
  ring

private theorem quarticKinkSlope_sq (hlam : 0 ≤ lam) (v : ℝ) :
    quarticKinkSlope lam v ^ 2 = lam * v ^ 2 / 2 := by
  rw [quarticKinkSlope, mul_pow, sq_sqrt (by positivity)]
  ring

private theorem quarticMesonMass_eq (lam v : ℝ) :
    quarticMesonMass lam v = 2 * quarticKinkSlope lam v := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  rw [quarticMesonMass, quarticKinkSlope, sqrt_mul zero_le_two, sqrt_div' _ zero_le_two]
  field_simp
  rw [h2]
  ring

/-- `m²` is the second derivative of the potential at the vacua. -/
theorem quarticMesonMass_sq (hlam : 0 ≤ lam) (v : ℝ) :
    quarticMesonMass lam v ^ 2 = 2 * lam * v ^ 2 := by
  rw [quarticMesonMass, mul_pow, sq_sqrt (by positivity)]

/-- The internal mode `sinh z / cosh² z` with `z = κx = mx/2`. -/
noncomputable def quarticShapeMode (lam v x : ℝ) : ℝ :=
  Real.sinh (quarticKinkSlope lam v * x) / Real.cosh (quarticKinkSlope lam v * x) ^ 2

/-- **The kink can vibrate**: the shape mode solves `-f'' + U''(φ₀) f = (3/4) m² f`. -/
theorem quarticShapeMode_eq (hlam : 0 ≤ lam) (x : ℝ) :
    -deriv (deriv (quarticShapeMode lam v)) x
        + deriv (deriv (quarticPotential lam v)) (quarticKink lam v x) * quarticShapeMode lam v x
      = 3 / 4 * quarticMesonMass lam v ^ 2 * quarticShapeMode lam v x := by
  set κ := quarticKinkSlope lam v with hκ
  have hz : ∀ y, HasDerivAt (fun y => κ * y) κ y := fun y => by
    simpa using (hasDerivAt_id y).const_mul κ
  have hc : ∀ y, Real.cosh (κ * y) ≠ 0 := fun y => (Real.cosh_pos _).ne'
  -- the first derivative is `κ (2 / cosh³ - 1 / cosh)`
  have h1 : deriv (quarticShapeMode lam v)
      = fun y => κ * (2 * (Real.cosh (κ * y))⁻¹ ^ 3 - (Real.cosh (κ * y))⁻¹) := by
    funext y
    have h := ((hz y).sinh).fun_div (((hz y).cosh).fun_pow 2) (pow_ne_zero 2 (hc y))
    refine (h.congr_deriv ?_).deriv
    have h3 := hc y
    field_simp
    rw [Real.sinh_sq]
    ring
  have h2 : HasDerivAt
      (fun y => κ * (2 * (Real.cosh (κ * y))⁻¹ ^ 3 - (Real.cosh (κ * y))⁻¹))
      (κ ^ 2 * Real.sinh (κ * x) / Real.cosh (κ * x) ^ 2
        * (1 - 6 / Real.cosh (κ * x) ^ 2)) x := by
    have hi := ((hz x).cosh).fun_inv (hc x)
    refine ((((hi.fun_pow 3).const_mul 2).sub hi).const_mul κ).congr_deriv ?_
    have h3 := hc x
    field_simp
    ring_nf
    field_simp
  have h3 : κ ^ 2 = lam * v ^ 2 / 2 := hκ ▸ quarticKinkSlope_sq hlam v
  have h4 := hc x
  have h5 : Real.tanh (κ * x) ^ 2 = 1 - 1 / Real.cosh (κ * x) ^ 2 := by
    rw [← one_sub_tanh_sq]
    ring
  rw [h1, h2.deriv, deriv_deriv_quarticPotential_kink, ← hκ, h5,
    quarticMesonMass_sq hlam, quarticShapeMode, ← hκ, h3]
  field_simp
  ring

/-- The shape mode is a bound state: it is square integrable. -/
theorem integrable_quarticShapeMode_sq (hlam : 0 < lam) (hv : 0 < v) :
    Integrable fun x => quarticShapeMode lam v x ^ 2 := by
  have hκ := quarticKinkSlope_pos hlam hv
  have hi : Integrable fun x : ℝ => (1 + x ^ 2)⁻¹ := integrable_inv_one_add_sq
  refine (hi.comp_mul_left' hκ.ne').mono' ?_ (Eventually.of_forall fun x => ?_)
  · unfold quarticShapeMode
    exact ((Continuous.div (by fun_prop) (by fun_prop) fun x =>
      pow_ne_zero 2 (Real.cosh_pos _).ne').pow 2).aestronglyMeasurable
  rw [Real.norm_of_nonneg (sq_nonneg _), quarticShapeMode]
  set y := quarticKinkSlope lam v * x
  have h1 : |y| ≤ |Real.sinh y| := by
    rw [abs_sinh]
    exact self_le_sinh_iff.2 (abs_nonneg _)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, sq_abs] at h2
  have hc := Real.cosh_pos y
  rw [div_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), Real.cosh_sq]
  nlinarith [sq_nonneg (Real.sinh y), sq_nonneg y]

/-- The solution of the linearized equation with `ω² = k² + m²`:
`e^{ikx} (3 tanh² z - 1 - (2k/m)² - 3i (2k/m) tanh z)`, `z = mx/2`. -/
noncomputable def quarticScatteringWave (lam v k x : ℝ) : ℂ :=
  cexp (I * k * x)
    * (3 * (Real.tanh (quarticKinkSlope lam v * x) : ℂ) ^ 2 - 1
      - (2 * k / quarticMesonMass lam v : ℝ) ^ 2
      - 3 * I * (2 * k / quarticMesonMass lam v : ℝ)
        * (Real.tanh (quarticKinkSlope lam v * x) : ℂ))

/-- **The scattering solutions**: `-f'' + U''(φ₀) f = (k² + m²) f`. -/
theorem quarticScatteringWave_eq (hlam : 0 < lam) (hv : 0 < v) (x : ℝ) :
    -deriv (deriv (quarticScatteringWave lam v k)) x
        + ((deriv (deriv (quarticPotential lam v)) (quarticKink lam v x) : ℝ) : ℂ)
          * quarticScatteringWave lam v k x
      = (k ^ 2 + quarticMesonMass lam v ^ 2 : ℝ) * quarticScatteringWave lam v k x := by
  set κ := quarticKinkSlope lam v with hκ
  have hκ0 : 0 < κ := quarticKinkSlope_pos hlam hv
  set q : ℝ := 2 * k / quarticMesonMass lam v with hq
  have hk : k = q * κ := by
    rw [hq, quarticMesonMass_eq, ← hκ]
    field_simp
  set T : ℝ → ℂ := fun y => (Real.tanh (κ * y) : ℂ) with hT
  have hdT : ∀ y, HasDerivAt T (κ * (1 - T y ^ 2)) y := fun y => by
    have h : HasDerivAt (fun y => κ * y) κ y := by
      simpa using (hasDerivAt_id y).const_mul κ
    refine ((hasDerivAt_tanh_one_sub_sq _).comp y h).ofReal_comp.congr_deriv ?_
    simp only [hT]
    push_cast
    ring
  have hE : ∀ y : ℝ, HasDerivAt (fun y : ℝ => cexp (I * k * y)) (cexp (I * k * y) * (I * k)) y :=
    fun y => by
      have h : HasDerivAt (fun y : ℝ => I * k * y) (I * k) y := by
        simpa using ((hasDerivAt_id y).ofReal_comp).const_mul (I * k)
      exact h.cexp
  set g : ℝ → ℂ := fun y => 3 * T y ^ 2 - 1 - q ^ 2 - 3 * I * q * T y with hg
  set g' : ℝ → ℂ := fun y => (6 * T y - 3 * I * q) * (κ * (1 - T y ^ 2)) with hg'
  have hdg : ∀ y, HasDerivAt g (g' y) y := fun y => by
    refine (((((hdT y).fun_pow 2).const_mul 3).sub_const 1 |>.sub_const ((q : ℂ) ^ 2)).sub
      ((hdT y).const_mul (3 * I * q))).congr_deriv ?_
    simp only [hg']
    push_cast
    ring
  have hdg' : HasDerivAt g' (6 * (κ * (1 - T x ^ 2)) ^ 2
      - (6 * T x - 3 * I * q) * (2 * κ ^ 2 * T x * (1 - T x ^ 2))) x := by
    refine ((((hdT x).const_mul 6).sub_const (3 * I * q)).mul
      ((((hdT x).fun_pow 2).const_sub 1).const_mul (κ : ℂ))).congr_deriv ?_
    push_cast
    ring
  have hf : quarticScatteringWave lam v k = fun y : ℝ => cexp (I * k * y) * g y := rfl
  have h1 : deriv (quarticScatteringWave lam v k)
      = fun y : ℝ => cexp (I * k * y) * (I * k * g y + g' y) := by
    rw [hf]
    funext y
    refine (((hE y).mul (hdg y)).congr_deriv ?_).deriv
    ring
  have h2 := (hE x).mul (((hdg x).const_mul (I * k)).add hdg')
  have h3 : κ ^ 2 = lam * v ^ 2 / 2 := hκ ▸ quarticKinkSlope_sq hlam.le v
  have h4 : (lam : ℂ) * v ^ 2 = 2 * κ ^ 2 := by
    exact_mod_cast (show lam * v ^ 2 = 2 * κ ^ 2 by linarith)
  have h5 : quarticMesonMass lam v ^ 2 = 4 * κ ^ 2 := by
    rw [quarticMesonMass_eq, ← hκ]
    ring
  have h6 := h2.deriv
  simp only [Pi.mul_def, Pi.add_def] at h6
  rw [h1, h6, deriv_deriv_quarticPotential_kink, ← hκ, h5, hf]
  have hU : ((lam * v ^ 2 * (3 * Real.tanh (κ * x) ^ 2 - 1) : ℝ) : ℂ)
      = 2 * κ ^ 2 * (3 * T x ^ 2 - 1) := by
    simp only [hT]
    rw [← h4]
    push_cast
    ring
  have hE2 : ((k ^ 2 + 4 * κ ^ 2 : ℝ) : ℂ) = (q ^ 2 + 4) * κ ^ 2 := by
    rw [hk]
    push_cast
    ring
  have hk' : (k : ℂ) = q * κ := by exact_mod_cast hk
  rw [hU, hE2, hk']
  simp only [hg, hg']
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq, neg_one_mul]
  ring_nf
  simp only [I_sq, hI3]
  ring

private theorem tendsto_scatteringFactor {l : Filter ℝ} {s : ℝ}
    (hs : s ^ 2 = 1) (h : Tendsto (fun x => Real.tanh (quarticKinkSlope lam v * x)) l (𝓝 s)) :
    Tendsto (fun x => quarticScatteringWave lam v k x * cexp (-(I * k * x))) l
      (𝓝 (2 - (2 * k / quarticMesonMass lam v : ℝ) ^ 2
        - 3 * I * (2 * k / quarticMesonMass lam v : ℝ) * s)) := by
  set q : ℝ := 2 * k / quarticMesonMass lam v with hq
  have hT : Tendsto (fun x => (Real.tanh (quarticKinkSlope lam v * x) : ℂ)) l (𝓝 (s : ℂ)) :=
    (continuous_ofReal.tendsto _).comp h
  have hs' : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have h' := ((((hT.pow 2).const_mul 3).sub_const 1).sub_const ((q : ℂ) ^ 2)).sub
    (hT.const_mul (3 * I * q))
  rw [hs', show (3 : ℂ) * 1 - 1 = 2 by ring] at h'
  refine h'.congr fun x => ?_
  have he : cexp (I * k * x) * cexp (-(I * k * x)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [quarticScatteringWave, ← hq]
  linear_combination -(3 * (Real.tanh (quarticKinkSlope lam v * x) : ℂ) ^ 2 - 1 - (q : ℂ) ^ 2
    - 3 * I * q * (Real.tanh (quarticKinkSlope lam v * x) : ℂ)) * he

/-- **No reflection**, to the right: the solution is the plane wave `e^{ikx}` times
`2 - q² - 3iq` with `q = 2k/m`. -/
theorem tendsto_quarticScatteringWave_atTop (hlam : 0 < lam) (hv : 0 < v) :
    Tendsto (fun x => quarticScatteringWave lam v k x * cexp (-(I * k * x))) atTop
      (𝓝 (2 - (2 * k / quarticMesonMass lam v : ℝ) ^ 2
        - 3 * I * (2 * k / quarticMesonMass lam v : ℝ))) := by
  have h := tendsto_scatteringFactor (k := k) (l := atTop) (s := 1) (one_pow 2)
    (tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop (quarticKinkSlope_pos hlam hv)))
  simpa using h

/-- **No reflection**, to the left: the solution is the same plane wave `e^{ikx}` times
`2 - q² + 3iq`, with no wave `e^{-ikx}`. -/
theorem tendsto_quarticScatteringWave_atBot (hlam : 0 < lam) (hv : 0 < v) :
    Tendsto (fun x => quarticScatteringWave lam v k x * cexp (-(I * k * x))) atBot
      (𝓝 (2 - (2 * k / quarticMesonMass lam v : ℝ) ^ 2
        + 3 * I * (2 * k / quarticMesonMass lam v : ℝ))) := by
  have h1 : Tendsto (fun x => Real.tanh (quarticKinkSlope lam v * x)) atBot (𝓝 (-1)) := by
    have h := ((tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop
      (quarticKinkSlope_pos hlam hv))).comp tendsto_neg_atBot_atTop).neg
    refine h.congr fun x => ?_
    simp [Real.tanh_neg]
  have h := tendsto_scatteringFactor (k := k) (l := atBot) (s := -1) neg_one_sq h1
  simpa using h

/-- The two factors have the same modulus and do not vanish: the wave is transmitted completely,
and the kink changes only its phase, by the ratio of the two factors. -/
theorem norm_quarticScatteringFactor (q : ℝ) :
    ‖(2 : ℂ) - (q : ℂ) ^ 2 - 3 * I * q‖ = ‖(2 : ℂ) - (q : ℂ) ^ 2 + 3 * I * q‖ ∧
      (2 : ℂ) - (q : ℂ) ^ 2 - 3 * I * q ≠ 0 := by
  constructor
  · rw [← Complex.norm_conj]
    congr 1
    simp only [map_sub, map_mul, map_pow, Complex.conj_ofReal, conj_I, map_ofNat]
    ring
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [sq] at h1 h2
    rw [h2] at h1
    norm_num at h1

end PhysicsMath.ClassicalFieldTheory.Solitons

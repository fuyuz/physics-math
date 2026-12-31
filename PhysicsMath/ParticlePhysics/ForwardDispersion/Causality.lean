module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.SpaceTime.Minkowski.Basic

/-!
# The sign of a quartic coupling from causality

For a scalar field with the Lagrangian `L = P(X)`, `X = ½ ∂φ·∂φ`, consider small disturbances of
a field with a constant gradient `C`. The part of second order of `P(X)` is
`½ (P'(X₀) (∂π)² + P''(X₀) (C·∂π)²)`, and the plane waves of the linear field equation travel
with the squared speed `P'/(P' + C₀² P'')` for a background `(C₀, 0, 0, 0)` and
`(P' - C₁² P'')/P'` along a background `(0, C₁, 0, 0)`. For `P = X + λX²` and a weak background
both are less than one exactly for `λ > 0`; for a negative `λ` these waves are faster than light.

## Physical assumptions
The Lagrangian `P(X)` with `P` twice continuously differentiable, an input; the field equation of
the disturbances is the Euler–Lagrange equation of the quadratic part of `L`,
`P'□π + P'' (C·∂)² π = 0` (`linearisedOperator`); it is written down here and its derivation from
stationary action is not repeated. That no signal travels faster than light is the principle whose
violation is exhibited; it is not used as a hypothesis. Units `c = 1`.

## Main definitions
- `kineticScalar v`
- `linearisedOperator P₁ P₂ C π x`
- `planeWave k`

## Main results
- `deriv_deriv_lagrangian`: **the quadratic part of `P(X)`**
- `planeWave_isSolution_iff`: the dispersion relation
- `speed_sq_timelike`, `speed_sq_spacelike`
- `speed_sq_lt_one_iff_timelike`, `speed_sq_lt_one_iff_spacelike`

## Not covered
The construction of a signal from the plane waves, and backgrounds that are neither along the
time nor along one spatial direction.

## References
- A. Adams, N. Arkani-Hamed, S. Dubovsky, A. Nicolis, R. Rattazzi, *Causality, analyticity and an
  IR obstruction to UV completion*, JHEP **10** (2006) 014, doi 10.1088/1126-6708/2006/10/014
-/

@[expose] public section

open Real

namespace PhysicsMath.ParticlePhysics.ForwardDispersion

open PhysicsMath.SpaceTime.Minkowski

/-- `X = ½ v·v` for the gradient `v` of the field. -/
noncomputable def kineticScalar (v : FourVector) : ℝ := minkowski v v / 2

private theorem kineticScalar_add_smul (C v : FourVector) (ε : ℝ) :
    kineticScalar (C + ε • v)
      = kineticScalar C + minkowski C v * ε + minkowski v v / 2 * ε ^ 2 := by
  simp only [kineticScalar, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, minkowski_comm v C]
  ring

/-- **The quadratic part of `P(X)`** around the gradient `C`: twice the coefficient of `ε²` in
`P(X(C + εv))` is `P'(X₀) v·v + P''(X₀) (C·v)²`. -/
theorem deriv_deriv_lagrangian {P : ℝ → ℝ} (hP : ContDiff ℝ 2 P) (C v : FourVector) :
    deriv (deriv fun ε : ℝ => P (kineticScalar (C + ε • v))) 0
      = deriv P (kineticScalar C) * minkowski v v
        + deriv (deriv P) (kineticScalar C) * minkowski C v ^ 2 := by
  set X : ℝ → ℝ := fun ε =>
    kineticScalar C + minkowski C v * ε + minkowski v v / 2 * ε ^ 2 with hX
  set X' : ℝ → ℝ := fun ε => minkowski C v + minkowski v v * ε with hX'
  have hXd : ∀ ε, HasDerivAt X (X' ε) ε := fun ε => by
    refine ((((hasDerivAt_id' ε).const_mul (minkowski C v)).const_add _).add
      ((hasDerivAt_pow 2 ε).const_mul (minkowski v v / 2))).congr_deriv ?_
    simp only [hX']
    push_cast
    ring
  have hX'd : HasDerivAt X' (minkowski v v) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul (minkowski v v)).const_add
      (minkowski C v)).congr_deriv (mul_one _)
  have hP1 : Differentiable ℝ P := hP.differentiable two_ne_zero
  have hP2 : Differentiable ℝ (deriv P) := hP.differentiable_deriv_two
  have h1 : (deriv fun ε : ℝ => P (kineticScalar (C + ε • v)))
      = fun ε => deriv P (X ε) * X' ε := by
    funext ε
    simp only [kineticScalar_add_smul]
    exact ((hP1 (X ε)).hasDerivAt.comp ε (hXd ε)).deriv
  have h2 := ((hP2 (X 0)).hasDerivAt.comp 0 (hXd 0)).mul hX'd
  have e : (fun ε => deriv P (X ε) * X' ε) = (deriv P ∘ X) * X' := rfl
  rw [h1, e, h2.deriv]
  have h0 : X 0 = kineticScalar C := by simp [hX]
  have h0' : X' 0 = minkowski C v := by simp [hX']
  rw [Function.comp_apply, h0, h0']
  ring

/-- The linear field equation of the disturbances around the gradient `C`,
`P₁ □π + P₂ (C·∂)² π`, as the operator `∑ (P₁ η^{μν} + P₂ C^μ C^ν) ∂_μ∂_ν`. -/
noncomputable def linearisedOperator (P₁ P₂ : ℝ) (C : FourVector) (π' : FourVector → ℝ)
    (x : FourVector) : ℝ :=
  ∑ μ, ∑ ν, (P₁ * (if μ = ν then metricSign μ else 0) + P₂ * C μ * C ν)
    * fderiv ℝ (fderiv ℝ π') x (Pi.single μ 1) (Pi.single ν 1)

/-- The plane wave `cos(k·x)`. -/
noncomputable def planeWave (k x : FourVector) : ℝ := cos (minkowski k x)

private theorem fderiv_fderiv_planeWave (k x u v : FourVector) :
    fderiv ℝ (fderiv ℝ (planeWave k)) x u v
      = -cos (minkowski k x) * minkowski k u * minkowski k v := by
  set l : FourVector →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (minkowski k) with hl
  have hw : planeWave k = cos ∘ l := by
    funext y
    simp [planeWave, hl]
  have h1 : fderiv ℝ (planeWave k) = fun y => (-sin (l y)) • l := by
    rw [hw]
    funext y
    have h := (hasDerivAt_cos (l y)).comp_hasFDerivAt y l.hasFDerivAt
    exact h.fderiv
  have h2 := (((hasDerivAt_sin (l x)).neg).comp_hasFDerivAt x l.hasFDerivAt).smul_const l
  have e : (fun y => (-sin (l y)) • l) = fun y => ((-sin) ∘ l) y • l := rfl
  rw [h1, e, h2.fderiv]
  simp [hl]

theorem linearisedOperator_planeWave (P₁ P₂ : ℝ) (C k x : FourVector) :
    linearisedOperator P₁ P₂ C (planeWave k) x
      = -cos (minkowski k x) * (P₁ * minkowski k k + P₂ * minkowski C k ^ 2) := by
  have hk : ∀ μ, minkowski k (Pi.single μ 1) = metricSign μ * k μ := fun μ => by
    rw [minkowski_eq_sum]
    simp [Pi.single_apply]
  simp only [linearisedOperator, fderiv_fderiv_planeWave, hk]
  rw [minkowski_apply k k, minkowski_apply C k]
  simp only [Fin.sum_univ_four, metricSign, Matrix.cons_val, Fin.reduceEq, ite_false,
    ite_eq_left, mul_zero, zero_add]
  ring

/-- **The dispersion relation**: the plane wave solves the field equation exactly if
`P₁ k·k + P₂ (C·k)² = 0`. -/
theorem planeWave_isSolution_iff (P₁ P₂ : ℝ) (C k : FourVector) :
    (∀ x, linearisedOperator P₁ P₂ C (planeWave k) x = 0)
      ↔ P₁ * minkowski k k + P₂ * minkowski C k ^ 2 = 0 := by
  simp only [linearisedOperator_planeWave]
  refine ⟨fun h => ?_, fun h x => by rw [h, mul_zero]⟩
  have h0 := h 0
  simp only [map_zero, cos_zero] at h0
  linear_combination -h0

/-- **Background in time**: a wave `cos(ωt - qx)` solves the equation around `(C₀, 0, 0, 0)`
exactly if `(ω/q)² = P₁/(P₁ + C₀² P₂)`. -/
theorem speed_sq_timelike {P₁ P₂ C₀ ω q : ℝ} (hq : q ≠ 0) (h : P₁ + C₀ ^ 2 * P₂ ≠ 0) :
    (∀ x, linearisedOperator P₁ P₂ ![C₀, 0, 0, 0] (planeWave ![ω, q, 0, 0]) x = 0)
      ↔ (ω / q) ^ 2 = P₁ / (P₁ + C₀ ^ 2 * P₂) := by
  rw [planeWave_isSolution_iff, div_pow, div_eq_div_iff (pow_ne_zero 2 hq) h, minkowski_apply,
    minkowski_apply]
  simp only [Matrix.cons_val, mul_zero, sub_zero]
  constructor <;> intro h' <;> linear_combination h'

/-- **Background in space**: along `(0, C₁, 0, 0)` the squared speed is `(P₁ - C₁² P₂)/P₁`. -/
theorem speed_sq_spacelike {P₁ P₂ C₁ ω q : ℝ} (hq : q ≠ 0) (h : P₁ ≠ 0) :
    (∀ x, linearisedOperator P₁ P₂ ![0, C₁, 0, 0] (planeWave ![ω, q, 0, 0]) x = 0)
      ↔ (ω / q) ^ 2 = (P₁ - C₁ ^ 2 * P₂) / P₁ := by
  rw [planeWave_isSolution_iff, div_pow, div_eq_div_iff (pow_ne_zero 2 hq) h, minkowski_apply,
    minkowski_apply]
  simp only [Matrix.cons_val, mul_zero, zero_mul, sub_zero, zero_sub]
  constructor <;> intro h' <;> linear_combination h'

/-! ### The quartic coupling `P = X + λX²` -/

theorem deriv_quartic (lam : ℝ) :
    deriv (fun X : ℝ => X + lam * X ^ 2) = fun X => 1 + 2 * lam * X := by
  funext X
  refine (((hasDerivAt_id' X).add ((hasDerivAt_pow 2 X).const_mul lam)).congr_deriv ?_).deriv
  push_cast
  ring

theorem deriv_deriv_quartic (lam : ℝ) :
    deriv (deriv fun X : ℝ => X + lam * X ^ 2) = fun _ => 2 * lam := by
  rw [deriv_quartic]
  funext X
  exact ((((hasDerivAt_id' X).const_mul (2 * lam)).const_add 1).congr_deriv (mul_one _)).deriv

/-- **For a weak background in time**, `|λ| C₀² < 1/3`, the disturbances are slower than light
exactly for `λ > 0`. The squared speed is `(1 + λC₀²)/(1 + 3λC₀²)`. -/
theorem speed_sq_lt_one_iff_timelike {lam C₀ ω q : ℝ} (hC : C₀ ≠ 0) (hq : q ≠ 0)
    (hw : |lam| * C₀ ^ 2 < 1 / 3)
    (h : ∀ x, linearisedOperator
      (deriv (fun X : ℝ => X + lam * X ^ 2) (kineticScalar ![C₀, 0, 0, 0]))
      (deriv (deriv fun X : ℝ => X + lam * X ^ 2) (kineticScalar ![C₀, 0, 0, 0]))
      ![C₀, 0, 0, 0] (planeWave ![ω, q, 0, 0]) x = 0) :
    (ω / q) ^ 2 = (1 + lam * C₀ ^ 2) / (1 + 3 * lam * C₀ ^ 2) ∧ ((ω / q) ^ 2 < 1 ↔ 0 < lam) := by
  have hX : kineticScalar ![C₀, 0, 0, 0] = C₀ ^ 2 / 2 := by
    rw [kineticScalar, minkowski_apply]
    simp only [Matrix.cons_val]
    ring
  rw [deriv_deriv_quartic, deriv_quartic] at h
  simp only [hX] at h
  have h1 : 1 + 2 * lam * (C₀ ^ 2 / 2) = 1 + lam * C₀ ^ 2 := by ring
  have h2 : 1 + lam * C₀ ^ 2 + C₀ ^ 2 * (2 * lam) = 1 + 3 * lam * C₀ ^ 2 := by ring
  have hlo : -(1 / 3) < lam * C₀ ^ 2 := by
    refine (abs_lt.1 ?_).1
    rwa [abs_mul, abs_of_nonneg (sq_nonneg C₀)]
  have hd : 0 < 1 + 3 * lam * C₀ ^ 2 := by linarith
  rw [h1] at h
  have hv := (speed_sq_timelike hq (h2 ▸ hd.ne')).1 h
  rw [h2] at hv
  refine ⟨hv, ?_⟩
  rw [hv, div_lt_one hd, ← mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hC)]
  constructor <;> intro h <;> linarith

/-- **For a weak background in space**, `|λ| C₁² < 1/3`, the disturbances along it are slower
than light exactly for `λ > 0`. The squared speed is `(1 - 3λC₁²)/(1 - λC₁²)`. -/
theorem speed_sq_lt_one_iff_spacelike {lam C₁ ω q : ℝ} (hC : C₁ ≠ 0) (hq : q ≠ 0)
    (hw : |lam| * C₁ ^ 2 < 1 / 3)
    (h : ∀ x, linearisedOperator
      (deriv (fun X : ℝ => X + lam * X ^ 2) (kineticScalar ![0, C₁, 0, 0]))
      (deriv (deriv fun X : ℝ => X + lam * X ^ 2) (kineticScalar ![0, C₁, 0, 0]))
      ![0, C₁, 0, 0] (planeWave ![ω, q, 0, 0]) x = 0) :
    (ω / q) ^ 2 = (1 - 3 * lam * C₁ ^ 2) / (1 - lam * C₁ ^ 2) ∧ ((ω / q) ^ 2 < 1 ↔ 0 < lam) := by
  have hX : kineticScalar ![0, C₁, 0, 0] = -C₁ ^ 2 / 2 := by
    rw [kineticScalar, minkowski_apply]
    simp only [Matrix.cons_val]
    ring
  rw [deriv_deriv_quartic, deriv_quartic] at h
  simp only [hX] at h
  have h1 : 1 + 2 * lam * (-C₁ ^ 2 / 2) = 1 - lam * C₁ ^ 2 := by ring
  have h2 : 1 - lam * C₁ ^ 2 - C₁ ^ 2 * (2 * lam) = 1 - 3 * lam * C₁ ^ 2 := by ring
  have hhi : lam * C₁ ^ 2 < 1 / 3 := by
    refine (abs_lt.1 ?_).2
    rwa [abs_mul, abs_of_nonneg (sq_nonneg C₁)]
  have hd : 0 < 1 - lam * C₁ ^ 2 := by linarith
  rw [h1] at h
  have hv := (speed_sq_spacelike hq hd.ne').1 h
  rw [h2] at hv
  refine ⟨hv, ?_⟩
  rw [hv, div_lt_one hd, ← mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hC)]
  constructor <;> intro h <;> linarith

end PhysicsMath.ParticlePhysics.ForwardDispersion

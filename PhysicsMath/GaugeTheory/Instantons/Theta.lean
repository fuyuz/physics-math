module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import PhysicsMath.Mathematics.FlatFunctions
public import PhysicsMath.Mathematics.PoissonMoments

/-!
# The vacuum angle: the dilute gas of instantons

The action `8π²/g²` of an instanton gives the weight `e^{-8π²/g²}`, which no order of perturbation
theory in `g` can see. In the **dilute gas** instantons and anti-instantons are independent, each
with the weight `z = K e^{-S₀}` per unit volume and the phase `e^{±iθ}`:
`Z = ∑ (zV)^{n + n̄} e^{iθ(n - n̄)}/(n! n̄!) = exp (2zV cos θ)`.

## Physical assumptions
The dilute gas is an **approximation**, taken as the definition of `dilutePartition`; its fugacity
`z` is an input (its value needs the determinant of the fluctuations). The axion potential
`-χ cos (θ + a/f)` and the level of a double well with the energy `ω₀/2` are inputs as well.
The potential `axionEnergy` is the one of the dilute gas; the potential of the chiral model,
`axionPotential`, is in `ParticlePhysics/Axions/PecceiQuinn.lean`.

## Main definitions
- `instantonWeight g`
- `dilutePartition z V θ`, `diluteEnergyDensity z V θ`, `diluteWeight x`
- `axionEnergy χ f θ a`

## Main results
- `instantonWeight_isLittleO`, `iteratedDeriv_instantonWeight_zero`
- `dilutePartition_eq`, `diluteEnergyDensity_eq`, `diluteEnergyDensity_periodic`
- `hasSum_charge`, `hasSum_charge_sq`, `deriv_deriv_diluteEnergyDensity_zero`
- `axionEnergy_isMin_iff`, `deriv_deriv_axionEnergy`
- `hasSum_even_tunnelling`, `hasSum_odd_tunnelling`

## References
- C. G. Callan, R. F. Dashen, D. J. Gross, *The structure of the gauge theory vacuum*,
  Phys. Lett. B **63**, 334 (1976)
- R. Jackiw, C. Rebbi, *Vacuum Periodicity in a Yang-Mills Quantum Theory*, Phys. Rev. Lett.
  **37**, 172 (1976)
-/

@[expose] public section

open Real Set Filter Asymptotics PhysicsMath.Mathematics
open scoped Topology ContDiff Nat

namespace PhysicsMath.GaugeTheory.Instantons

/-! ### The weight of an instanton -/

/-- The weight `e^{-8π²/g²}` of an instanton, `0` at `g = 0`. -/
noncomputable def instantonWeight (g : ℝ) : ℝ := expNegInvGlue (g ^ 2 / (8 * π ^ 2))

theorem instantonWeight_of_ne {g : ℝ} (hg : g ≠ 0) :
    instantonWeight g = exp (-(8 * π ^ 2 / g ^ 2)) := by
  have h : 0 < g ^ 2 / (8 * π ^ 2) := by positivity
  rw [instantonWeight, expNegInvGlue, ite_eq_right h.not_ge, inv_div]

/-- The weight does not vanish for `g ≠ 0`. -/
theorem instantonWeight_pos {g : ℝ} (hg : g ≠ 0) : 0 < instantonWeight g := by
  rw [instantonWeight_of_ne hg]
  exact exp_pos _

theorem contDiff_instantonWeight : ContDiff ℝ ∞ instantonWeight :=
  expNegInvGlue.contDiff.comp ((contDiff_id.pow 2).div_const _)

/-- The weight is smaller than every power of the coupling. -/
theorem instantonWeight_isLittleO (n : ℕ) : instantonWeight =o[𝓝 0] fun g => g ^ n :=
  expNegInvGlue_sq_isLittleO (by positivity) n

/-- **All derivatives of the weight vanish at `g = 0`**: its Taylor series in the coupling is
zero. -/
theorem iteratedDeriv_instantonWeight_zero (n : ℕ) : iteratedDeriv n instantonWeight 0 = 0 :=
  iteratedDeriv_eq_zero_of_forall_isLittleO contDiff_instantonWeight instantonWeight_isLittleO n

/-! ### The dilute gas -/

/-- The partition function of the dilute gas of `n` instantons and `m` anti-instantons with the
fugacity `z` in the volume `V` at the angle `θ`. -/
noncomputable def dilutePartition (z V θ : ℝ) : ℂ :=
  ∑' p : ℕ × ℕ, ((z * V : ℝ) : ℂ) ^ (p.1 + p.2)
    * Complex.exp ((θ * ((p.1 : ℝ) - p.2) : ℝ) * Complex.I) / (p.1 ! * p.2 !)

/-- The **sum of the dilute gas**: `Z = exp (2zV cos θ)`. -/
theorem dilutePartition_eq (z V θ : ℝ) :
    dilutePartition z V θ = (exp (2 * (z * V) * cos θ) : ℝ) := by
  set x : ℂ := ((z * V : ℝ) : ℂ) with hx
  set a : ℂ := x * Complex.exp ((θ : ℂ) * Complex.I) with ha
  set b : ℂ := x * Complex.exp (-(θ : ℂ) * Complex.I) with hb
  have hterm : ∀ p : ℕ × ℕ, x ^ (p.1 + p.2)
      * Complex.exp ((θ * ((p.1 : ℝ) - p.2) : ℝ) * Complex.I) / (p.1 ! * p.2 !)
      = a ^ p.1 / p.1 ! * (b ^ p.2 / p.2 !) := fun p => by
    have h : Complex.exp ((θ * ((p.1 : ℝ) - p.2) : ℝ) * Complex.I)
        = Complex.exp ((θ : ℂ) * Complex.I) ^ p.1 * Complex.exp (-(θ : ℂ) * Complex.I) ^ p.2 := by
      rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h, ha, hb, mul_pow, mul_pow, pow_add]
    ring
  have hs : ∀ c : ℂ, HasSum (fun n : ℕ => c ^ n / n !) (Complex.exp c) := fun c => by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp c
  have hn : ∀ c : ℂ, Summable fun n : ℕ => ‖c ^ n / (n ! : ℂ)‖ := fun c =>
    NormedSpace.norm_expSeries_div_summable c
  have h := ((hs a).mul (hs b) (summable_mul_of_summable_norm (hn a) (hn b))).tsum_eq
  unfold dilutePartition
  rw [← hx, tsum_congr hterm, h, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  rw [ha, hb, ← mul_add]
  have hc : (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I))
      = 2 * Complex.cos θ := (Complex.two_cos _).symm
  rw [hc, hx]
  push_cast
  ring

/-- The energy density `-log Z / V` of the dilute gas in the volume `V` (of space and Euclidean
time). -/
noncomputable def diluteEnergyDensity (z V θ : ℝ) : ℝ := -log (dilutePartition z V θ).re / V

/-- **The energy density of the vacuum at the angle `θ`** is `-2z cos θ`. -/
theorem diluteEnergyDensity_eq {V : ℝ} (hV : V ≠ 0) (z θ : ℝ) :
    diluteEnergyDensity z V θ = -(2 * z * cos θ) := by
  rw [diluteEnergyDensity, dilutePartition_eq, Complex.ofReal_re, log_exp]
  field_simp

theorem diluteEnergyDensity_periodic {V : ℝ} (hV : V ≠ 0) (z : ℝ) :
    Function.Periodic (diluteEnergyDensity z V) (2 * π) := fun θ => by
  rw [diluteEnergyDensity_eq hV, diluteEnergyDensity_eq hV, cos_add_two_pi]

/-- The energy density is smallest at `θ = 0`. -/
theorem diluteEnergyDensity_zero_le {V z : ℝ} (hV : V ≠ 0) (hz : 0 ≤ z) (θ : ℝ) :
    diluteEnergyDensity z V 0 ≤ diluteEnergyDensity z V θ := by
  rw [diluteEnergyDensity_eq hV, diluteEnergyDensity_eq hV, cos_zero]
  have := mul_le_mul_of_nonneg_left (cos_le_one θ) (by positivity : 0 ≤ 2 * z)
  linarith

/-- The weight `x^{n + m}/(n! m!)` of `n` instantons and `m` anti-instantons at `θ = 0`, with
`x = zV`; the sum of the weights is `e^{2x}`. -/
noncomputable def diluteWeight (x : ℝ) (p : ℕ × ℕ) : ℝ := x ^ p.1 / p.1 ! * (x ^ p.2 / p.2 !)

private theorem hasSum_mul_of_real {f g : ℕ → ℝ} {a b : ℝ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : ℕ × ℕ => f p.1 * g p.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

theorem hasSum_diluteWeight (x : ℝ) : HasSum (diluteWeight x) (exp (2 * x)) := by
  rw [two_mul, exp_add]
  exact hasSum_mul_of_real (hasSum_pow_div_factorial x) (hasSum_pow_div_factorial x)

/-- **The mean charge `n - m` vanishes** at `θ = 0`. -/
theorem hasSum_charge (x : ℝ) :
    HasSum (fun p : ℕ × ℕ => ((p.1 : ℝ) - p.2) * diluteWeight x p) 0 := by
  have h := (hasSum_mul_of_real (hasSum_mul_pow_div_factorial x) (hasSum_pow_div_factorial x)).sub
    (hasSum_mul_of_real (hasSum_pow_div_factorial x) (hasSum_mul_pow_div_factorial x))
  rw [show x * exp x * exp x - exp x * (x * exp x) = 0 by ring] at h
  refine h.congr_fun fun p => ?_
  rw [diluteWeight]
  ring

/-- **The variance of the charge** at `θ = 0` is `2zV`: with the sum `e^{2x}` of the weights, the
mean of `(n - m)²` is `2x`. -/
theorem hasSum_charge_sq (x : ℝ) :
    HasSum (fun p : ℕ × ℕ => ((p.1 : ℝ) - p.2) ^ 2 * diluteWeight x p) (2 * x * exp (2 * x)) := by
  have h := ((hasSum_mul_of_real (hasSum_sq_mul_pow_div_factorial x)
      (hasSum_pow_div_factorial x)).sub
    ((hasSum_mul_of_real (hasSum_mul_pow_div_factorial x)
      (hasSum_mul_pow_div_factorial x)).mul_left 2)).add
    (hasSum_mul_of_real (hasSum_pow_div_factorial x) (hasSum_sq_mul_pow_div_factorial x))
  rw [show (x ^ 2 + x) * exp x * exp x - 2 * (x * exp x * (x * exp x))
      + exp x * ((x ^ 2 + x) * exp x) = 2 * x * exp (2 * x) by
    rw [two_mul x, exp_add]; ring] at h
  refine h.congr_fun fun p => ?_
  rw [diluteWeight]
  ring

/-- **The topological susceptibility**: the second derivative of the energy density at `θ = 0` is
the variance of the charge per volume. -/
theorem deriv_deriv_diluteEnergyDensity_zero {V : ℝ} (hV : V ≠ 0) (z : ℝ) :
    deriv (deriv (diluteEnergyDensity z V)) 0
      = (∑' p : ℕ × ℕ, ((p.1 : ℝ) - p.2) ^ 2 * diluteWeight (z * V) p)
        / (∑' p, diluteWeight (z * V) p) / V := by
  have h : diluteEnergyDensity z V = fun θ => -(2 * z) * cos θ :=
    funext fun θ => by rw [diluteEnergyDensity_eq hV]; ring
  have h1 : deriv (fun θ => -(2 * z) * cos θ) = fun θ => 2 * z * sin θ := by
    funext θ
    rw [((hasDerivAt_cos θ).const_mul (-(2 * z))).deriv]
    ring
  rw [h, h1, ((hasDerivAt_sin 0).const_mul (2 * z)).deriv, cos_zero,
    (hasSum_charge_sq _).tsum_eq, (hasSum_diluteWeight _).tsum_eq]
  field_simp

/-! ### The axion -/

/-- The energy density `-χ cos (θ + a/f)` of an axion field `a` with the decay constant `f`. -/
noncomputable def axionEnergy (χ f θ a : ℝ) : ℝ := -(χ * cos (θ + a / f))

/-- **The axion removes the angle**: the energy is smallest exactly where `θ + a/f` is a multiple
of `2π`. -/
theorem axionEnergy_isMin_iff {χ f : ℝ} (hχ : 0 < χ) (hf : f ≠ 0) (θ a : ℝ) :
    (∀ b, axionEnergy χ f θ a ≤ axionEnergy χ f θ b) ↔ ∃ k : ℤ, θ + a / f = k * (2 * π) := by
  have h : (∃ k : ℤ, θ + a / f = k * (2 * π)) ↔ cos (θ + a / f) = 1 := by
    rw [cos_eq_one_iff]
    exact exists_congr fun k => eq_comm
  rw [h]
  constructor
  · intro hmin
    have h1 := hmin (-θ * f)
    have h2 : θ + -θ * f / f = 0 := by
      field_simp
      ring
    rw [axionEnergy, axionEnergy, h2, cos_zero, neg_le_neg_iff] at h1
    exact le_antisymm (cos_le_one _) (le_of_mul_le_mul_left h1 hχ)
  · intro h1 b
    rw [axionEnergy, axionEnergy, h1, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (cos_le_one _) hχ.le

/-- **The mass of the axion**: the curvature of the energy at a minimum is `χ/f²`. -/
theorem deriv_deriv_axionEnergy {χ f θ a : ℝ} (h : cos (θ + a / f) = 1) :
    deriv (deriv (axionEnergy χ f θ)) a = χ / f ^ 2 := by
  have hl : ∀ b, HasDerivAt (fun b => θ + b / f) (1 / f) b := fun b =>
    ((hasDerivAt_id b).div_const f).const_add θ
  have h1 : deriv (axionEnergy χ f θ) = fun b => χ / f * sin (θ + b / f) := by
    funext b
    have := (((hl b).cos).const_mul χ).neg
    refine (this.deriv.trans ?_ : deriv (axionEnergy χ f θ) b = _)
    ring
  rw [h1, (((hl a).sin).const_mul (χ / f)).deriv, h]
  ring

/-! ### Tunnelling between two wells -/

/-- **The splitting of the levels**: the sum over an even number of instantons in the time `T`,
with the fugacity `z` and the weight `e^{-ω₀T/2}` of one well, is the contribution of two levels
`ω₀/2 ∓ z`. -/
theorem hasSum_even_tunnelling (z ω₀ T : ℝ) :
    HasSum (fun k : ℕ => (z * T) ^ (2 * k) / (2 * k)! * exp (-(ω₀ * T / 2)))
      ((exp (-((ω₀ / 2 - z) * T)) + exp (-((ω₀ / 2 + z) * T))) / 2) := by
  have h := (hasSum_cosh (z * T)).mul_right (exp (-(ω₀ * T / 2)))
  have e : cosh (z * T) * exp (-(ω₀ * T / 2))
      = (exp (-((ω₀ / 2 - z) * T)) + exp (-((ω₀ / 2 + z) * T))) / 2 := by
    rw [cosh_eq, div_mul_eq_mul_div, add_mul, ← exp_add, ← exp_add]
    ring_nf
  rwa [e] at h

/-- The sum over an odd number of instantons, which leads to the other well. -/
theorem hasSum_odd_tunnelling (z ω₀ T : ℝ) :
    HasSum (fun k : ℕ => (z * T) ^ (2 * k + 1) / (2 * k + 1)! * exp (-(ω₀ * T / 2)))
      ((exp (-((ω₀ / 2 - z) * T)) - exp (-((ω₀ / 2 + z) * T))) / 2) := by
  have h := (hasSum_sinh (z * T)).mul_right (exp (-(ω₀ * T / 2)))
  have e : sinh (z * T) * exp (-(ω₀ * T / 2))
      = (exp (-((ω₀ / 2 - z) * T)) - exp (-((ω₀ / 2 + z) * T))) / 2 := by
    rw [sinh_eq, div_mul_eq_mul_div, sub_mul, ← exp_add, ← exp_add]
    ring_nf
  rwa [e] at h

end PhysicsMath.GaugeTheory.Instantons

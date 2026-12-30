module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.HomogeneousPolarCoordinates
public import PhysicsMath.Mathematics.SphereMoments
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Postulates
public import PhysicsMath.ParticlePhysics.ElectronSelfEnergy.Bethe

/-!
# The sum rule of Bethe's logarithm for the Coulomb potential

The coefficient `S = ∑ |𝐩_nn'|² (E_n' - E_n)` of the logarithm in the shift of a level
(`Bethe.lean`) is `-½ ∫ ∇V·∇|ψ|²`, which for the Coulomb potential is `2πZα |ψ(0)|²`: only the
`s` states are shifted at this order. With `a = Zαm` the coefficient `(2α/3πm²) S` is
`4α(Zα)⁴m/(3πn³)` for `1s` and `2s`.

## Physical assumptions
The sum rule `S = -½ ∫ ∇V·∇|ψ|²` for the infinitely many states of the hydrogen atom, and the
densities of the states `1s`, `2s`, `2p`, are inputs.

## Main results
- `integral_fderiv_coulomb`: **`-½ ∫ ∇V·∇g = (Zα/2) R(0) ∮ A`** for `g(r n) = R(r) A(n)`
- `sumRule_oneS`, `sumRule_twoS`, `sumRule_twoP`
- `bethe_coefficient_hydrogen`: the coefficient of the logarithm

## References
- H. A. Bethe, *The Electromagnetic Shift of Energy Levels*, Phys. Rev. 72, 339 (1947)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ElectronSelfEnergy

open Matrix Complex MeasureTheory Set Filter PhysicsMath.Mathematics
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped Real Topology RealInnerProductSpace ComplexConjugate

/-! ### The Coulomb potential -/

/-- **`-½ ∫ ∇V·∇g = (Zα/2) R(0) ∮ A`** for `V = -Zα/r`, `∇V = Zα 𝐱/r³`, and a density
`g(r n) = R(r) A(n)`. -/
theorem integral_fderiv_coulomb (Zα : ℝ) {g : Momentum → ℝ} {R R' : ℝ → ℝ} {A : Space3 → ℝ}
    (hA : Continuous A) (hg : ∀ x : Momentum, x ≠ 0 → DifferentiableAt ℝ g x)
    (hsep : ∀ r, 0 < r → ∀ n : Space3, n ⬝ᵥ n = 1 → g (WithLp.toLp 2 (r • n)) = R r * A n)
    (hR : ∀ r ∈ Ici (0 : ℝ), HasDerivAt R (R' r) r) (hR' : IntegrableOn R' (Ioi 0))
    (hlim : Tendsto R atTop (𝓝 0)) :
    -(1 / 2) * ∫ x : Momentum, fderiv ℝ g x ((Zα / ‖x‖ ^ 3) • x)
      = Zα / 2 * R 0 * sphereIntegral A := by
  set w : ℝ → ℝ := fun r => Zα * R' r / r ^ 2 with hw
  have hpt : ∀ x : Momentum, x ≠ 0 → fderiv ℝ g x ((Zα / ‖x‖ ^ 3) • x)
      = w (radius (WithLp.ofLp x)) * A ((radius (WithLp.ofLp x))⁻¹ • WithLp.ofLp x) := by
    intro x hx
    have hr : radius (WithLp.ofLp x) = ‖x‖ := by rw [radius_eq_norm, WithLp.toLp_ofLp]
    have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    set n : Space3 := ‖x‖⁻¹ • WithLp.ofLp x with hn'
    have hn : n ⬝ᵥ n = 1 := by
      have h2 : WithLp.ofLp x ⬝ᵥ WithLp.ofLp x = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp only [dotProduct, sq]
      rw [hn', smul_dotProduct, dotProduct_smul, h2, smul_eq_mul, smul_eq_mul]
      have := h0.ne'
      field_simp
    have hxn : ‖x‖ • WithLp.toLp 2 n = x := by
      rw [hn', ← WithLp.toLp_smul, smul_inv_smul₀ h0.ne', WithLp.toLp_ofLp]
    have h1 : HasDerivAt (fun t : ℝ => g (t • WithLp.toLp 2 n))
        (fderiv ℝ g x (WithLp.toLp 2 n)) ‖x‖ := by
      have hline : HasDerivAt (fun t : ℝ => t • WithLp.toLp 2 n) (WithLp.toLp 2 n) ‖x‖ := by
        simpa using (hasDerivAt_id ‖x‖).smul_const (WithLp.toLp 2 n)
      have hf : HasFDerivAt g (fderiv ℝ g x) (‖x‖ • WithLp.toLp 2 n) := by
        rw [hxn]
        exact (hg x hx).hasFDerivAt
      exact hf.comp_hasDerivAt ‖x‖ hline
    have h2 : HasDerivAt (fun t : ℝ => g (t • WithLp.toLp 2 n)) (R' ‖x‖ * A n) ‖x‖ := by
      refine ((hR ‖x‖ h0.le).mul_const (A n)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h0] with t ht
      rw [← hsep t ht n hn]
      exact congrArg g (WithLp.toLp_smul 2 t n).symm
    have h3 := h1.unique h2
    have e : (Zα / ‖x‖ ^ 3) • x = (Zα / ‖x‖ ^ 2) • WithLp.toLp 2 n := by
      conv_lhs => arg 2; rw [← hxn]
      rw [smul_smul]
      congr 1
      have := h0.ne'
      field_simp
    rw [e, map_smul, h3, smul_eq_mul, hr, hw, ← hn']
    ring
  have hae : ∀ᵐ x : Momentum, fderiv ℝ g x ((Zα / ‖x‖ ^ 3) • x)
      = w (radius (WithLp.ofLp x)) * A ((radius (WithLp.ofLp x))⁻¹ • WithLp.ofLp x) := by
    filter_upwards [Measure.ae_ne volume (0 : Momentum)] with x hx
    exact hpt x hx
  have hw2 : EqOn (fun r => r ^ 2 * w r) (fun r => Zα * R' r) (Ioi 0) := by
    intro r (hr : 0 < r)
    have := hr.ne'
    simp only [hw]
    field_simp
  have hwi : IntegrableOn (fun r => r ^ 2 * w r) (Ioi 0) :=
    (integrableOn_congr_fun hw2 measurableSet_Ioi).2 (hR'.const_mul _)
  have hint : ∫ r in Ioi (0 : ℝ), R' r = -R 0 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hR hR' hlim, zero_sub]
  rw [integral_congr_ae hae, (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
      (fun y => w (radius y) * A ((radius y)⁻¹ • y)),
    integral_radial_mul_direction hA hwi, setIntegral_congr_fun measurableSet_Ioi hw2,
    integral_const_mul, hint]
  ring

private theorem sphereIntegral_const (c : ℝ) : sphereIntegral (fun _ => c) = 4 * π * c := by
  have h : sphereIntegral (fun _ => c) = ∫ _, c ∂sphereMeasure 3 :=
    (integral_map measurable_ofLp_sphere.aemeasurable aestronglyMeasurable_const).symm
  rw [h, integral_const, sphereMeasure_three_real_univ, smul_eq_mul]

private theorem tendsto_pow_mul_exp_neg {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun r : ℝ => r ^ k * Real.exp (-(a * r))) atTop (𝓝 0) := by
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k a ha).congr fun r => ?_
  rw [Real.rpow_natCast, neg_mul]

private theorem integrableOn_pow_mul_exp_neg {a : ℝ} (ha : 0 < a) (k : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-(a * r))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := k) (b := a)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos ha
  refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast, Real.rpow_one, neg_mul]

private theorem differentiableAt_norm' {x : Momentum} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y : Momentum => ‖y‖) x :=
  differentiableAt_id.norm ℝ hx

/-- **The state `1s`**, `|ψ|² = (a³/π) e^(-2ar)`: `S = 2 Zα a³`. -/
theorem sumRule_oneS (Zα : ℝ) {a : ℝ} (ha : 0 < a) :
    -(1 / 2) * ∫ x : Momentum, fderiv ℝ (fun y : Momentum => a ^ 3 / π * Real.exp (-(2 * a * ‖y‖)))
        x ((Zα / ‖x‖ ^ 3) • x)
      = 2 * Zα * a ^ 3 := by
  set R : ℝ → ℝ := fun r => a ^ 3 / π * Real.exp (-(2 * a * r)) with hR
  have h2a : 0 < 2 * a := mul_pos two_pos ha
  have hd : ∀ r : ℝ, HasDerivAt R (-(2 * a) * (a ^ 3 / π) * Real.exp (-(2 * a * r))) r := by
    intro r
    refine ((((hasDerivAt_id r).const_mul (2 * a)).neg.exp).const_mul (a ^ 3 / π)).congr_deriv ?_
    simp only [id, Pi.neg_apply]
    ring
  have hint : IntegrableOn (fun r => -(2 * a) * (a ^ 3 / π) * Real.exp (-(2 * a * r)))
      (Ioi 0) := by
    refine IntegrableOn.congr_fun (Integrable.const_mul (integrableOn_pow_mul_exp_neg h2a 0)
      (-(2 * a) * (a ^ 3 / π))) (fun r _ => ?_) measurableSet_Ioi
    simp only [pow_zero, one_mul]
  have hlim : Tendsto R atTop (𝓝 0) := by
    have := (tendsto_pow_mul_exp_neg h2a 0).const_mul (a ^ 3 / π)
    simpa only [pow_zero, one_mul, mul_zero] using this
  rw [integral_fderiv_coulomb Zα
    (g := fun y : Momentum => a ^ 3 / π * Real.exp (-(2 * a * ‖y‖)))
    (R := R) (A := fun _ => 1) continuous_const
    (fun x hx => ((differentiableAt_norm' hx).const_mul (2 * a)).neg.exp.const_mul _)
    (fun r hr n hn => by
      have h1 : radius n = 1 := by rw [radius, radiusSq_eq_dotProduct, hn, Real.sqrt_one]
      have hnorm : ‖WithLp.toLp 2 (r • n)‖ = r := by
        rw [← radius_eq_norm, radius_smul, h1, mul_one, abs_of_pos hr]
      rw [hnorm, mul_one])
    (fun r _ => hd r) hint hlim, sphereIntegral_const]
  simp only [hR, mul_zero, neg_zero, Real.exp_zero, mul_one]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- **The state `2s`**, `|ψ|² = (a³/32π) (2 - ar)² e^(-ar)`: `S = Zα a³/4`. -/
theorem sumRule_twoS (Zα : ℝ) {a : ℝ} (ha : 0 < a) :
    -(1 / 2) * ∫ x : Momentum, fderiv ℝ (fun y : Momentum =>
        a ^ 3 / (32 * π) * ((2 - a * ‖y‖) ^ 2 * Real.exp (-(a * ‖y‖)))) x ((Zα / ‖x‖ ^ 3) • x)
      = Zα * a ^ 3 / 4 := by
  set C : ℝ := a ^ 3 / (32 * π) with hC
  set R : ℝ → ℝ := fun r => C * ((2 - a * r) ^ 2 * Real.exp (-(a * r))) with hR
  set R' : ℝ → ℝ := fun r => C * (-(8 * a) * (r ^ 0 * Real.exp (-(a * r)))
    + 6 * a ^ 2 * (r ^ 1 * Real.exp (-(a * r)))
    + -a ^ 3 * (r ^ 2 * Real.exp (-(a * r)))) with hR'
  have hd : ∀ r : ℝ, HasDerivAt R (R' r) r := by
    intro r
    have h1 : HasDerivAt (fun r => (2 - a * r) ^ 2) (2 * (2 - a * r) * -a) r := by
      refine ((((hasDerivAt_id r).const_mul a).const_sub 2).pow 2).congr_deriv ?_
      simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    have h2 : HasDerivAt (fun r => Real.exp (-(a * r))) (Real.exp (-(a * r)) * -a) r := by
      refine (((hasDerivAt_id r).const_mul a).neg.exp).congr_deriv ?_
      simp only [id, mul_one, Pi.neg_apply]
    refine ((h1.mul h2).const_mul C).congr_deriv ?_
    rw [hR']
    ring
  have hint : IntegrableOn R' (Ioi 0) :=
    ((((integrableOn_pow_mul_exp_neg ha 0).const_mul _).add
      ((integrableOn_pow_mul_exp_neg ha 1).const_mul _)).add
      ((integrableOn_pow_mul_exp_neg ha 2).const_mul _)).const_mul C
  have hlim : Tendsto R atTop (𝓝 0) := by
    have h := ((((tendsto_pow_mul_exp_neg ha 0).const_mul 4).add
      ((tendsto_pow_mul_exp_neg ha 1).const_mul (-(4 * a)))).add
      ((tendsto_pow_mul_exp_neg ha 2).const_mul (a ^ 2))).const_mul C
    simp only [mul_zero, add_zero] at h
    refine h.congr fun r => ?_
    rw [hR]
    ring
  rw [integral_fderiv_coulomb Zα (g := fun y : Momentum =>
      C * ((2 - a * ‖y‖) ^ 2 * Real.exp (-(a * ‖y‖))))
    (R := R) (A := fun _ => 1) continuous_const
    (fun x hx => ((((differentiableAt_norm' hx).const_mul a).const_sub 2 |>.pow 2).mul
      ((differentiableAt_norm' hx).const_mul a).neg.exp).const_mul _)
    (fun r hr n hn => by
      have h1 : radius n = 1 := by rw [radius, radiusSq_eq_dotProduct, hn, Real.sqrt_one]
      have hnorm : ‖WithLp.toLp 2 (r • n)‖ = r := by
        rw [← radius_eq_norm, radius_smul, h1, mul_one, abs_of_pos hr]
      rw [hnorm, mul_one])
    (fun r _ => hd r) hint hlim, sphereIntegral_const]
  simp only [hR, hC, mul_zero, sub_zero, neg_zero, Real.exp_zero, mul_one]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- **The state `2p`**, `|ψ|² = (a⁵/32π) z² e^(-ar)`, which vanishes at the origin: `S = 0`. -/
theorem sumRule_twoP (Zα : ℝ) {a : ℝ} (ha : 0 < a) :
    -(1 / 2) * ∫ x : Momentum, fderiv ℝ (fun y : Momentum =>
        a ^ 5 / (32 * π) * (y 2 ^ 2 * Real.exp (-(a * ‖y‖)))) x ((Zα / ‖x‖ ^ 3) • x) = 0 := by
  set C : ℝ := a ^ 5 / (32 * π) with hC
  set R : ℝ → ℝ := fun r => C * (r ^ 2 * Real.exp (-(a * r))) with hR
  set R' : ℝ → ℝ := fun r => C * (2 * (r ^ 1 * Real.exp (-(a * r)))
    + -a * (r ^ 2 * Real.exp (-(a * r)))) with hR'
  have hd : ∀ r : ℝ, HasDerivAt R (R' r) r := by
    intro r
    have h2 : HasDerivAt (fun r => Real.exp (-(a * r))) (Real.exp (-(a * r)) * -a) r := by
      refine (((hasDerivAt_id r).const_mul a).neg.exp).congr_deriv ?_
      simp only [id, mul_one, Pi.neg_apply]
    refine (((hasDerivAt_pow 2 r).mul h2).const_mul C).congr_deriv ?_
    rw [hR']
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
    ring
  have hint : IntegrableOn R' (Ioi 0) :=
    (((integrableOn_pow_mul_exp_neg ha 1).const_mul _).add
      ((integrableOn_pow_mul_exp_neg ha 2).const_mul _)).const_mul C
  have hlim : Tendsto R atTop (𝓝 0) := by
    have := (tendsto_pow_mul_exp_neg ha 2).const_mul C
    rwa [mul_zero] at this
  have hcoord : Differentiable ℝ fun y : Momentum => y 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiable
  rw [integral_fderiv_coulomb Zα (g := fun y : Momentum =>
      C * (y 2 ^ 2 * Real.exp (-(a * ‖y‖))))
    (R := R) (A := fun n => n 2 ^ 2) (by fun_prop)
    (fun x hx => (((hcoord x).pow 2).mul
      ((differentiableAt_norm' hx).const_mul a).neg.exp).const_mul _)
    (fun r hr n hn => by
      have h1 : radius n = 1 := by rw [radius, radiusSq_eq_dotProduct, hn, Real.sqrt_one]
      have hnorm : ‖WithLp.toLp 2 (r • n)‖ = r := by
        rw [← radius_eq_norm, radius_smul, h1, mul_one, abs_of_pos hr]
      rw [hnorm, show WithLp.toLp 2 (r • n) 2 = r * n 2 from rfl, hR]
      ring)
    (fun r _ => hd r) hint hlim]
  simp only [hR, zero_pow two_ne_zero, zero_mul, mul_zero]

/-- **The coefficient of the logarithm** `(2α/3πm²) S` with `a = Zαm`: for the values of `S` of
`sumRule_oneS` and `sumRule_twoS` it is `4α(Zα)⁴m/(3πn³)` with `n = 1, 2`. -/
theorem bethe_coefficient_hydrogen (α Zα : ℝ) {m : ℝ} (hm : m ≠ 0) :
    2 * α / (3 * π * m ^ 2) * (2 * Zα * (Zα * m) ^ 3)
        = 4 * α * Zα ^ 4 * m / (3 * π * 1 ^ 3) ∧
      2 * α / (3 * π * m ^ 2) * (Zα * (Zα * m) ^ 3 / 4)
        = 4 * α * Zα ^ 4 * m / (3 * π * 2 ^ 3) := by
  constructor
  · field_simp
    ring
  · field_simp
    ring

end PhysicsMath.ParticlePhysics.ElectronSelfEnergy

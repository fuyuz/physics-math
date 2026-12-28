module

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PhysicsMath.FluidDynamics.Shocks.Burgers

/-!
# The equation of Kardar, Parisi and Zhang

The height `h(t, x)` of a growing surface obeys `∂ₜh = ν ∂ₓ²h + (λ/2)(∂ₓh)² + η`: the surface
tension smooths it, growth along the normal gives the nonlinear term, and `η` is the deposition.
Here `η` is a given function. The equation is Burgers' equation for `u = -λ ∂ₓh`; without source it
is the diffusion equation for `e^{λh/(2ν)}`. It is invariant under tilting the surface, and
rescaling shows which exponents leave the coefficient `λ` of the nonlinear term unchanged:
`α + z = 2`.

## Physical assumptions
The equation of Kardar, Parisi and Zhang, which describes the system (`ν`, `λ` and the source `η`
are inputs). It is not derived from a microscopic model.

## Main definitions
- `KPZAt ν λ η h t x`: the equation at the point `(t, x)`
- `tilt`, `rescale`

## Main results
- `burgersAt_of_kpz`: `u = -λ ∂ₓh` solves Burgers' equation with the source `-λ ∂ₓη`
- `heatAt_exp_iff_kpzAt`: for `η = 0`, `e^{λh/(2ν)}` solves the diffusion equation
- `kpzAt_tilt`: invariance under tilting
- `kpzAt_rescale`: the rescaled height
- `coefficient_invariant_iff`: `λ b^{α+z-2} = λ` for all `b > 0` exactly if `α + z = 2`

## Not covered
White noise as the source: then the nonlinear term is not defined without renormalization, and the
equation is not treated here. Also not covered: the dynamic exponent `z = 3/2` and the fluctuations
of the height in one dimension, and the invariance of the noise under the transformations.

## References
- M. Kardar, G. Parisi, Y.-C. Zhang, *Dynamic scaling of growing interfaces*, Phys. Rev. Lett.
  **56**, 889 (1986)
- D. Forster, D. R. Nelson, M. J. Stephen, *Large-distance and long-time properties of a randomly
  stirred fluid*, Phys. Rev. A **16**, 732 (1977) (invariance and exponents)
-/

@[expose] public section

open Real Filter PhysicsMath.Mathematics PhysicsMath.FluidDynamics.Shocks
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.InterfaceGrowth

variable {ν lam α z b ε t x : ℝ} {η h : ℝ → ℝ → ℝ}

/-- **The equation of Kardar, Parisi and Zhang** `∂ₜh = ν ∂ₓ²h + (λ/2)(∂ₓh)² + η` at the point
`(t, x)`. -/
def KPZAt (ν lam : ℝ) (η h : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  deriv (fun s => h s x) t = ν * deriv (deriv (h t)) x + lam / 2 * deriv (h t) x ^ 2 + η t x

/-! ### Burgers' equation and the diffusion equation -/

/-- `h` solves the equation exactly if `-λh` is a potential of Burgers' equation with the source
`-λη` (for `λ ≠ 0`). -/
theorem potentialBurgersAt_neg_mul_iff (hlam : lam ≠ 0) :
    PotentialBurgersAt ν (fun t x => -lam * η t x) (fun t x => -lam * h t x) t x
      ↔ KPZAt ν lam η h t x := by
  have h1 : deriv (fun y => -lam * h t y) = fun y => -lam * deriv (h t) y :=
    funext fun y => deriv_const_mul_field _
  simp only [PotentialBurgersAt, KPZAt, deriv_const_mul_field, h1]
  refine ⟨fun H => ?_, fun H => by rw [H]; ring⟩
  refine mul_left_cancel₀ (neg_ne_zero.2 hlam) ?_
  linear_combination H

/-- **The slope solves Burgers' equation**: `u = -λ ∂ₓh` obeys
`∂ₜu + u ∂ₓu = ν ∂ₓ²u - λ ∂ₓη`. -/
theorem burgersAt_of_kpz (hh : ContDiffAt ℝ 3 ↿h (t, x))
    (heq : ∀ᶠ y in 𝓝 x, KPZAt ν lam η h t y) :
    BurgersAt ν (fun t x => -lam * deriv (η t) x) (fun t x => -lam * deriv (h t) x) t x := by
  have hpot : ∀ᶠ y in 𝓝 x,
      PotentialBurgersAt ν (fun t x => -lam * η t x) (fun t x => -lam * h t x) t y := by
    filter_upwards [heq] with y hy
    rcases eq_or_ne lam 0 with rfl | hlam
    · have h0 : deriv (fun _ : ℝ => (0 : ℝ)) = 0 := funext fun _ => deriv_const _ _
      simp [PotentialBurgersAt, h0]
    · exact (potentialBurgersAt_neg_mul_iff hlam).2 hy
  have hB := burgersAt_of_potential (contDiffAt_const.mul hh) hpot
  have hsrc : (fun t x => deriv (fun y => -lam * η t y) x)
      = fun t x => -lam * deriv (η t) x := by
    funext s y
    exact deriv_const_mul_field _
  have hu : (fun t x => deriv (fun y => -lam * h t y) x) = fun t x => -lam * deriv (h t) x := by
    funext s y
    exact deriv_const_mul_field _
  rwa [hsrc, hu] at hB

/-- **Without source the equation is the diffusion equation** for `θ = e^{λh/(2ν)}`. -/
theorem heatAt_exp_iff_kpzAt (hν : ν ≠ 0) (hlam : lam ≠ 0) (hh : ContDiffAt ℝ 2 ↿h (t, x)) :
    HeatAt ν (fun t x => exp (lam * h t x / (2 * ν))) t x ↔ KPZAt ν lam 0 h t x := by
  have h1 : (fun t x => exp (lam * h t x / (2 * ν)))
      = fun t x => exp (-(-lam * h t x) / (2 * ν)) := by
    funext s y
    rw [neg_mul, neg_neg]
  have h2 : (0 : ℝ → ℝ → ℝ) = fun t x => -lam * (0 : ℝ → ℝ → ℝ) t x := by
    funext s y
    simp
  rw [h1, heatAt_exp_iff (h := fun t x => -lam * h t x) hν (contDiffAt_const.mul hh),
    ← potentialBurgersAt_neg_mul_iff (η := 0) hlam, ← h2]

/-! ### Tilting -/

/-- The surface tilted by the slope `ε`, seen in a frame that moves with the velocity `-λε`:
`h(t, x + λεt) + εx + λε²t/2`. -/
noncomputable def tilt (lam ε : ℝ) (h : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t x => h t (x + lam * ε * t) + ε * x + lam * ε ^ 2 * t / 2

/-- **Invariance under tilting**: the tilted surface solves the equation with the same
coefficients, and the source in the moving frame. -/
theorem kpzAt_tilt (hh : ContDiffAt ℝ 2 ↿h (t, x + lam * ε * t))
    (heq : KPZAt ν lam η h t (x + lam * ε * t)) :
    KPZAt ν lam (fun t x => η t (x + lam * ε * t)) (tilt lam ε h) t x := by
  set a := lam * ε * t with ha
  have hsp : ContDiffAt ℝ 2 (h t) (x + a) := contDiffAt_space hh
  have htime : HasDerivAt (fun s => tilt lam ε h s x)
      (deriv (fun s => h s (x + a)) t + lam * ε * deriv (h t) (x + a) + lam * ε ^ 2 / 2) t := by
    have hγ : HasDerivAt (fun s => x + lam * ε * s) (lam * ε) t :=
      (((hasDerivAt_id t).const_mul (lam * ε)).const_add x).congr_deriv (mul_one _)
    have h1 := hasDerivAt_along_curve (h := h) (γ := fun s => x + lam * ε * s)
      (hh.differentiableAt two_ne_zero) hγ
    refine ((h1.add_const (ε * x)).add
      (((hasDerivAt_id t).const_mul (lam * ε ^ 2)).div_const 2)).congr_deriv ?_
    rw [mul_one]
  have hfirst : deriv (tilt lam ε h t) =ᶠ[𝓝 x] fun y => deriv (h t) (y + a) + ε := by
    have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (h t) (y + a) :=
      (continuous_add_const a).continuousAt.eventually (hsp.eventually (by simp))
    filter_upwards [hev] with y hy
    have h1 := (hy.differentiableAt two_ne_zero).hasDerivAt.comp_add_const y a
    have h2 := (h1.add ((hasDerivAt_id y).const_mul ε)).add_const (lam * ε ^ 2 * t / 2)
    exact (h2.congr_deriv (by rw [mul_one])).deriv
  have hsecond : deriv (deriv (tilt lam ε h t)) x = deriv (deriv (h t)) (x + a) := by
    rw [hfirst.deriv_eq, deriv_add_const, deriv_comp_add_const]
  unfold KPZAt
  rw [htime.deriv, hsecond, hfirst.eq_of_nhds, heq]
  beta_reduce
  rw [← ha]
  ring

/-! ### Rescaling -/

/-- The rescaled height `b^{-α} h(b^z t, b x)`. -/
noncomputable def rescale (α z b : ℝ) (h : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t x => b ^ (-α) * h (b ^ z * t) (b * x)

/-- **The rescaled height** solves the equation with `ν b^{z-2}`, `λ b^{α+z-2}` and the source
`b^{z-α} η(b^z t, b x)`. -/
theorem kpzAt_rescale (hb : 0 < b) (heq : KPZAt ν lam η h (b ^ z * t) (b * x)) :
    KPZAt (ν * b ^ (z - 2)) (lam * b ^ (α + z - 2))
      (fun t x => b ^ (z - α) * η (b ^ z * t) (b * x)) (rescale α z b h) t x := by
  have htime : deriv (fun s => rescale α z b h s x) t
      = b ^ (-α) * (b ^ z * deriv (fun s => h s (b * x)) (b ^ z * t)) := by
    unfold rescale
    rw [deriv_const_mul_field, deriv_comp_mul_left (b ^ z) (fun s => h s (b * x)), smul_eq_mul]
  have hfirst : deriv (rescale α z b h t)
      = fun y => b ^ (-α) * (b * deriv (h (b ^ z * t)) (b * y)) := by
    funext y
    unfold rescale
    rw [deriv_const_mul_field, deriv_comp_mul_left b (h (b ^ z * t)), smul_eq_mul]
  have hsecond : deriv (deriv (rescale α z b h t)) x
      = b ^ (-α) * (b * (b * deriv (deriv (h (b ^ z * t))) (b * x))) := by
    rw [hfirst, deriv_const_mul_field, deriv_const_mul_field,
      deriv_comp_mul_left b (deriv (h (b ^ z * t))), smul_eq_mul]
  have e1 : b ^ (z - 2) = b ^ z / b ^ 2 := by
    rw [rpow_sub hb, rpow_two]
  have e2 : b ^ (α + z - 2) = b ^ α * b ^ z / b ^ 2 := by
    rw [rpow_sub hb, rpow_add hb, rpow_two]
  have e3 : b ^ (z - α) = b ^ z / b ^ α := rpow_sub hb z α
  unfold KPZAt
  rw [htime, hsecond, hfirst, heq, rpow_neg hb.le, e1, e2, e3]
  have hα := (rpow_pos_of_pos hb α).ne'
  have hb' := hb.ne'
  field_simp

/-- **The coefficient of the nonlinear term is invariant under rescaling** with all `b > 0`
exactly if `α + z = 2` (for `λ ≠ 0`). -/
theorem coefficient_invariant_iff (hlam : lam ≠ 0) :
    (∀ b : ℝ, 0 < b → lam * b ^ (α + z - 2) = lam) ↔ α + z = 2 := by
  constructor
  · intro H
    have h1 := congrArg log ((mul_eq_left₀ hlam).1 (H 2 two_pos))
    rw [log_rpow two_pos, log_one, mul_eq_zero] at h1
    exact sub_eq_zero.1 (h1.resolve_right (log_pos one_lt_two).ne')
  · intro H b _
    rw [H, sub_self, rpow_zero, mul_one]

end PhysicsMath.StatisticalMechanics.InterfaceGrowth

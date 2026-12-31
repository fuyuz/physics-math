module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# An ordered suspension of swimmers is unstable

A suspension of swimmers aligned along `x`, in two dimensions. The director is `(1, θ)` with a
small angle `θ`, each swimmer pushes (`ζ > 0`) or pulls (`ζ < 0`) on the fluid, which gives the
active stress `-ζ (nn - 1/2)`, and the fluid obeys Stokes' equations without inertia. The director
is rotated by the vorticity, aligned by the strain (parameter `λ`) and relaxes by elasticity
(`D = K/γ`). Linearized around the ordered state at rest:

`-∇p + η Δu - ζ (∂_y θ, ∂_x θ) = 0`, `∇·u = 0`,
`∂_t θ = (∂_x u_y - ∂_y u_x)/2 + λ (∂_x u_y + ∂_y u_x)/2 + D Δθ`.

For a plane wave with the wave vector `q (cos φ, sin φ)` the flow is determined by the angle field,
and the amplitude grows at the rate `(ζ/2η) cos 2φ (1 + λ cos 2φ) - D q²`. So pushers are unstable
to bending, `φ = 0`, and pullers to splay, `φ = π/2`: for either sign the ordered state of a large
system is unstable.

## Physical assumptions
The linearized equations above, the hydrodynamic description of Simha and Ramaswamy for a
suspension that fills the plane, at constant concentration. The concentration mode is left out. The
values of the fields are complex; real and imaginary parts are real solutions, since all
coefficients are real.

## Main definitions
- `IsLinearSuspension η ζ lam D θ u w p`
- `planeWave`, `growthRate`

## Main results
- `isLinearSuspension_planeWave_iff`: **the plane waves**: Stokes' equations determine the flow,
  and the amplitude of the angle grows at the rate `growthRate`
- `growthRate_bending_pos_iff`, `growthRate_splay_pos_iff`
- `exists_growing_wave`: **for either sign of the activity the ordered state is unstable**
- `growthRate_bending_neg_of_thin`: waves shorter than a critical length do not grow

## Not covered
The nonlinear stage; boundaries of a film; three dimensions.

## References
- R. Aditi Simha, S. Ramaswamy, *Hydrodynamic Fluctuations and Instabilities in Ordered
  Suspensions of Self-Propelled Particles*, Phys. Rev. Lett. **89**, 058101 (2002)
-/

@[expose] public section

open Complex Filter
open scoped Topology Real

namespace PhysicsMath.StatisticalMechanics.Flocking

/-- A field in the plane that depends on time: `f t x y`. -/
abbrev PlaneField : Type := ℝ → ℝ → ℝ → ℂ

/-- The derivative in `x`. -/
noncomputable def dX (f : PlaneField) : PlaneField := fun t x y => deriv (fun s => f t s y) x

/-- The derivative in `y`. -/
noncomputable def dY (f : PlaneField) : PlaneField := fun t x y => deriv (fun s => f t x s) y

/-- **The linearized equations of an ordered suspension** with viscosity `η`, activity `ζ`, flow
alignment `lam` and rotational diffusivity `D`: angle `θ`, velocity `(u, w)`, pressure `p`. -/
structure IsLinearSuspension (η ζ lam D : ℝ) (θ u w p : PlaneField) : Prop where
  /-- The angle is twice continuously differentiable in space. -/
  smooth_angle : ∀ t, ContDiff ℝ 2 fun z : ℝ × ℝ => θ t z.1 z.2
  /-- So is the velocity along `x`. -/
  smooth_velocity_x : ∀ t, ContDiff ℝ 2 fun z : ℝ × ℝ => u t z.1 z.2
  /-- So is the velocity along `y`. -/
  smooth_velocity_y : ∀ t, ContDiff ℝ 2 fun z : ℝ × ℝ => w t z.1 z.2
  /-- The pressure is continuously differentiable. -/
  smooth_pressure : ∀ t, ContDiff ℝ 1 fun z : ℝ × ℝ => p t z.1 z.2
  /-- Stokes' equation along `x` with the active force. -/
  stokes_x : ∀ t x y, -dX p t x y + η * (dX (dX u) t x y + dY (dY u) t x y)
    - ζ * dY θ t x y = 0
  /-- Stokes' equation along `y` with the active force. -/
  stokes_y : ∀ t x y, -dY p t x y + η * (dX (dX w) t x y + dY (dY w) t x y)
    - ζ * dX θ t x y = 0
  /-- The fluid is incompressible. -/
  incompressible : ∀ t x y, dX u t x y + dY w t x y = 0
  /-- The director is rotated, aligned and relaxes. -/
  director : ∀ t x y, HasDerivAt (fun s => θ s x y)
    ((dX w t x y - dY u t x y) / 2 + lam * (dX w t x y + dY u t x y) / 2
      + D * (dX (dX θ) t x y + dY (dY θ) t x y)) t

/-- The plane wave with the wave vector `(k, l)` and the amplitude `a t`. -/
noncomputable def planeWave (k l : ℝ) (a : ℝ → ℂ) : PlaneField :=
  fun t x y => a t * cexp (I * (k * x + l * y))

/-- The growth rate of the wave with the wave number `q` at the angle `φ` to the director. -/
noncomputable def growthRate (η ζ lam D φ q : ℝ) : ℝ :=
  ζ / (2 * η) * Real.cos (2 * φ) * (1 + lam * Real.cos (2 * φ)) - D * q ^ 2

variable {η ζ lam D k l φ q : ℝ}

private theorem hasDerivAt_phase (c d : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => cexp (I * (c * s + d))) (I * c * cexp (I * (c * s + d))) s := by
  have h : HasDerivAt (fun s : ℝ => I * (c * s + d)) (I * c) s := by
    simpa using ((((hasDerivAt_id' s).ofReal_comp).const_mul c).add_const d).const_mul I
  exact h.cexp.congr_deriv (mul_comm _ _)

theorem dX_planeWave (a : ℝ → ℂ) :
    dX (planeWave k l a) = planeWave k l fun t => I * k * a t := by
  funext t x y
  refine (((hasDerivAt_phase k (l * y) x).const_mul (a t)).congr_deriv ?_).deriv
  simp only [planeWave]
  ring

theorem dY_planeWave (a : ℝ → ℂ) :
    dY (planeWave k l a) = planeWave k l fun t => I * l * a t := by
  funext t x y
  have h := ((hasDerivAt_phase l (k * x) y).const_mul (a t))
  have e : ∀ s : ℝ, (l : ℂ) * s + k * x = k * x + l * s := fun s => add_comm _ _
  simp only [e] at h
  refine (h.congr_deriv ?_).deriv
  simp only [planeWave]
  ring

private theorem contDiff_planeWave (a : ℝ → ℂ) (t : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun z : ℝ × ℝ => planeWave k l a t z.1 z.2 := by
  unfold planeWave
  refine contDiff_const.mul (contDiff_exp.comp (contDiff_const.mul (ContDiff.add ?_ ?_)))
  · exact contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_fst)
  · exact contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_snd)

/-- The equations for plane waves are equations for the amplitudes. -/
private theorem isLinearSuspension_planeWave_iff_amplitudes {A U W P : ℝ → ℂ} :
    IsLinearSuspension η ζ lam D (planeWave k l A) (planeWave k l U) (planeWave k l W)
        (planeWave k l P)
      ↔ ∀ t, -(I * k * P t) - η * (k ^ 2 + l ^ 2) * U t - ζ * (I * l * A t) = 0
        ∧ -(I * l * P t) - η * (k ^ 2 + l ^ 2) * W t - ζ * (I * k * A t) = 0
        ∧ I * (k * U t + l * W t) = 0
        ∧ HasDerivAt A ((I * k * W t - I * l * U t) / 2 + lam * (I * k * W t + I * l * U t) / 2
          - D * (k ^ 2 + l ^ 2) * A t) t := by
  have he : ∀ x y : ℝ, cexp (I * (k * x + l * y)) ≠ 0 := fun x y => Complex.exp_ne_zero _
  have sx : ∀ (t x y : ℝ),
      -dX (planeWave k l P) t x y
          + η * (dX (dX (planeWave k l U)) t x y + dY (dY (planeWave k l U)) t x y)
          - ζ * dY (planeWave k l A) t x y
        = (-(I * k * P t) - η * (k ^ 2 + l ^ 2) * U t - ζ * (I * l * A t))
          * cexp (I * (k * x + l * y)) := fun t x y => by
    simp only [dX_planeWave, dY_planeWave, planeWave]
    linear_combination (η * U t * cexp (I * (k * x + l * y)) * (k ^ 2 + l ^ 2)) * I_sq
  have sy : ∀ (t x y : ℝ),
      -dY (planeWave k l P) t x y
          + η * (dX (dX (planeWave k l W)) t x y + dY (dY (planeWave k l W)) t x y)
          - ζ * dX (planeWave k l A) t x y
        = (-(I * l * P t) - η * (k ^ 2 + l ^ 2) * W t - ζ * (I * k * A t))
          * cexp (I * (k * x + l * y)) := fun t x y => by
    simp only [dX_planeWave, dY_planeWave, planeWave]
    linear_combination (η * W t * cexp (I * (k * x + l * y)) * (k ^ 2 + l ^ 2)) * I_sq
  have inc : ∀ (t x y : ℝ), dX (planeWave k l U) t x y + dY (planeWave k l W) t x y
      = I * (k * U t + l * W t) * cexp (I * (k * x + l * y)) := fun t x y => by
    simp only [dX_planeWave, dY_planeWave, planeWave]
    ring
  have dir : ∀ (t x y : ℝ),
      (dX (planeWave k l W) t x y - dY (planeWave k l U) t x y) / 2
          + lam * (dX (planeWave k l W) t x y + dY (planeWave k l U) t x y) / 2
          + D * (dX (dX (planeWave k l A)) t x y + dY (dY (planeWave k l A)) t x y)
        = ((I * k * W t - I * l * U t) / 2 + lam * (I * k * W t + I * l * U t) / 2
          - D * (k ^ 2 + l ^ 2) * A t) * cexp (I * (k * x + l * y)) := fun t x y => by
    simp only [dX_planeWave, dY_planeWave, planeWave]
    linear_combination (D * A t * cexp (I * (k * x + l * y)) * (k ^ 2 + l ^ 2)) * I_sq
  constructor
  · intro h t
    have h1 := h.stokes_x t 0 0
    have h2 := h.stokes_y t 0 0
    have h3 := h.incompressible t 0 0
    have h4 := h.director t 0 0
    rw [sx, mul_eq_zero, or_iff_left (he 0 0)] at h1
    rw [sy, mul_eq_zero, or_iff_left (he 0 0)] at h2
    rw [inc, mul_eq_zero, or_iff_left (he 0 0)] at h3
    rw [dir] at h4
    simp only [planeWave, ofReal_zero, mul_zero, add_zero, Complex.exp_zero, mul_one] at h4
    exact ⟨h1, h2, h3, h4⟩
  · intro h
    refine ⟨fun t => contDiff_planeWave A t, fun t => contDiff_planeWave U t,
      fun t => contDiff_planeWave W t, fun t => contDiff_planeWave P t, fun t x y => ?_,
      fun t x y => ?_, fun t x y => ?_, fun t x y => ?_⟩
    · rw [sx, (h t).1, zero_mul]
    · rw [sy, (h t).2.1, zero_mul]
    · rw [inc, (h t).2.2.1, zero_mul]
    · rw [dir]
      exact (h t).2.2.2.mul_const _

/-- Stokes' equations and incompressibility solved for one Fourier mode, with `c` and `s` the
cosine and sine of the direction of the wave vector. -/
private theorem amplitudes_iff {η ζ lam D q : ℝ} (hη : η ≠ 0) (hq : q ≠ 0) {c s : ℂ}
    (hcs : c ^ 2 + s ^ 2 = 1) {A U W P : ℝ → ℂ} {t : ℝ} :
    (-(I * (q * c) * P t) - η * q ^ 2 * U t - ζ * (I * (q * s) * A t) = 0
        ∧ -(I * (q * s) * P t) - η * q ^ 2 * W t - ζ * (I * (q * c) * A t) = 0
        ∧ I * (q * c * U t + q * s * W t) = 0
        ∧ HasDerivAt A ((I * (q * c) * W t - I * (q * s) * U t) / 2
            + lam * (I * (q * c) * W t + I * (q * s) * U t) / 2 - D * q ^ 2 * A t) t)
      ↔ (U t = I * (ζ * (c ^ 2 - s ^ 2) * s / (η * q)) * A t
          ∧ W t = -(I * (ζ * (c ^ 2 - s ^ 2) * c / (η * q))) * A t
          ∧ P t = -(ζ * (2 * s * c)) * A t)
        ∧ HasDerivAt A
          ((ζ / (2 * η) * (c ^ 2 - s ^ 2) * (1 + lam * (c ^ 2 - s ^ 2)) - D * q ^ 2) * A t) t := by
  have hη' : (η : ℂ) ≠ 0 := ofReal_ne_zero.2 hη
  have hq' : (q : ℂ) ≠ 0 := ofReal_ne_zero.2 hq
  -- the director equation, once the velocity is known
  have rate : ∀ U W : ℂ, U = I * (ζ * (c ^ 2 - s ^ 2) * s / (η * q)) * A t →
      W = -(I * (ζ * (c ^ 2 - s ^ 2) * c / (η * q))) * A t →
      (I * (q * c) * W - I * (q * s) * U) / 2
          + lam * (I * (q * c) * W + I * (q * s) * U) / 2 - D * q ^ 2 * A t
        = (ζ / (2 * η) * (c ^ 2 - s ^ 2) * (1 + lam * (c ^ 2 - s ^ 2)) - D * q ^ 2) * A t := by
    rintro U W rfl rfl
    field_simp
    rw [I_sq]
    linear_combination (ζ * A t * (c ^ 2 - s ^ 2)) * hcs
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h3' : (q : ℂ) * (c * U t + s * W t) = 0 := by
      have := (mul_eq_zero.1 h3).resolve_left I_ne_zero
      linear_combination this
    have hinc := (mul_eq_zero.1 h3').resolve_left hq'
    have hP : P t = -(ζ * (2 * s * c)) * A t := by
      have h : I * (q : ℂ) * (P t + ζ * (2 * s * c) * A t) = 0 := by
        linear_combination -c * h1 - s * h2 - η * q ^ 2 * hinc - I * q * P t * hcs
      have := (mul_eq_zero.1 h).resolve_left (mul_ne_zero I_ne_zero hq')
      linear_combination this
    have hU : U t = I * (ζ * (c ^ 2 - s ^ 2) * s / (η * q)) * A t := by
      have h : (η : ℂ) * q ^ 2 * U t = I * q * ζ * (c ^ 2 - s ^ 2) * s * A t := by
        rw [hP] at h1
        linear_combination -h1 + (I * q * ζ * s * A t) * hcs
      field_simp
      field_simp at h
      linear_combination h
    have hW : W t = -(I * (ζ * (c ^ 2 - s ^ 2) * c / (η * q))) * A t := by
      have h : (η : ℂ) * q ^ 2 * W t = -(I * q * ζ * (c ^ 2 - s ^ 2) * c * A t) := by
        rw [hP] at h2
        linear_combination -h2 + (I * q * ζ * c * A t) * hcs
      field_simp
      field_simp at h
      linear_combination h
    exact ⟨⟨hU, hW, hP⟩, h4.congr_deriv (rate _ _ hU hW)⟩
  · rintro ⟨⟨hU, hW, hP⟩, h⟩
    refine ⟨?_, ?_, ?_, h.congr_deriv (rate _ _ hU hW).symm⟩
    · have e : (η : ℂ) * q ^ 2 * U t = (I * q * ζ * (c ^ 2 - s ^ 2) * s * A t) := by
        rw [hU]
        field_simp
      rw [hP]
      linear_combination (I * q * ζ * s * A t) * hcs - e
    · have e : (η : ℂ) * q ^ 2 * W t = -(I * q * ζ * (c ^ 2 - s ^ 2) * c * A t) := by
        rw [hW]
        field_simp
      rw [hP]
      linear_combination (I * q * ζ * c * A t) * hcs - e
    · rw [hU, hW]
      ring

/-- **The plane waves.** For the wave vector `q (cos φ, sin φ)` Stokes' equations determine the
velocity and the pressure from the amplitude `A` of the angle, and `A` grows at the rate
`growthRate`. -/
theorem isLinearSuspension_planeWave_iff (hη : η ≠ 0) (hq : q ≠ 0) {A U W P : ℝ → ℂ} :
    IsLinearSuspension η ζ lam D (planeWave (q * Real.cos φ) (q * Real.sin φ) A)
        (planeWave (q * Real.cos φ) (q * Real.sin φ) U)
        (planeWave (q * Real.cos φ) (q * Real.sin φ) W)
        (planeWave (q * Real.cos φ) (q * Real.sin φ) P)
      ↔ (∀ t, U t = I * (ζ * Real.cos (2 * φ) * Real.sin φ / (η * q) : ℝ) * A t
          ∧ W t = -(I * (ζ * Real.cos (2 * φ) * Real.cos φ / (η * q) : ℝ)) * A t
          ∧ P t = -(ζ * Real.sin (2 * φ) : ℝ) * A t)
        ∧ ∀ t, HasDerivAt A (growthRate η ζ lam D φ q * A t) t := by
  rw [isLinearSuspension_planeWave_iff_amplitudes, ← forall_and]
  refine forall_congr' fun t => ?_
  have hcs : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  have hsum : ((q * Real.cos φ : ℝ) : ℂ) ^ 2 + ((q * Real.sin φ : ℝ) : ℂ) ^ 2 = (q : ℂ) ^ 2 := by
    rw [ofReal_mul, ofReal_mul]
    linear_combination (q : ℂ) ^ 2 * hcs
  have e1 : ((ζ * Real.cos (2 * φ) * Real.sin φ / (η * q) : ℝ) : ℂ)
      = ζ * ((Real.cos φ : ℂ) ^ 2 - (Real.sin φ : ℂ) ^ 2) * Real.sin φ / (η * q) := by
    rw [Real.cos_two_mul']
    push_cast
    ring
  have e2 : ((ζ * Real.cos (2 * φ) * Real.cos φ / (η * q) : ℝ) : ℂ)
      = ζ * ((Real.cos φ : ℂ) ^ 2 - (Real.sin φ : ℂ) ^ 2) * Real.cos φ / (η * q) := by
    rw [Real.cos_two_mul']
    push_cast
    ring
  have e3 : ((ζ * Real.sin (2 * φ) : ℝ) : ℂ)
      = ζ * (2 * (Real.sin φ : ℂ) * (Real.cos φ : ℂ)) := by
    rw [Real.sin_two_mul]
    push_cast
    ring
  have eσ : (growthRate η ζ lam D φ q : ℂ)
      = ζ / (2 * η) * ((Real.cos φ : ℂ) ^ 2 - (Real.sin φ : ℂ) ^ 2)
          * (1 + lam * ((Real.cos φ : ℂ) ^ 2 - (Real.sin φ : ℂ) ^ 2)) - D * q ^ 2 := by
    rw [growthRate, Real.cos_two_mul']
    push_cast
    ring
  rw [hsum, e1, e2, e3, eσ, ofReal_mul q, ofReal_mul q]
  exact amplitudes_iff hη hq hcs

/-- Every wave vector carries a solution, with the amplitude `exp (σ t)`. -/
theorem exists_isLinearSuspension_wave (hη : η ≠ 0) (hq : q ≠ 0) (φ : ℝ) :
    ∃ u w p, IsLinearSuspension η ζ lam D
      (planeWave (q * Real.cos φ) (q * Real.sin φ) fun t =>
        cexp (growthRate η ζ lam D φ q * t)) u w p := by
  set A : ℝ → ℂ := fun t => cexp (growthRate η ζ lam D φ q * t) with hA
  refine ⟨_, _, _, (isLinearSuspension_planeWave_iff (U := fun t =>
      I * (ζ * Real.cos (2 * φ) * Real.sin φ / (η * q) : ℝ) * A t) (W := fun t =>
      -(I * (ζ * Real.cos (2 * φ) * Real.cos φ / (η * q) : ℝ)) * A t) (P := fun t =>
      -(ζ * Real.sin (2 * φ) : ℝ) * A t) hη hq).2 ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun t => ?_⟩⟩
  have h : HasDerivAt (fun s : ℝ => (growthRate η ζ lam D φ q : ℂ) * s)
      (growthRate η ζ lam D φ q) t := by
    simpa using ((hasDerivAt_id' t).ofReal_comp).const_mul (growthRate η ζ lam D φ q : ℂ)
  exact h.cexp.congr_deriv (mul_comm _ _)

/-- **Pushers and bending**: the wave along the director grows exactly if
`D q² < ζ (1 + λ) / (2η)`. -/
theorem growthRate_bending_pos_iff :
    0 < growthRate η ζ lam D 0 q ↔ D * q ^ 2 < ζ * (1 + lam) / (2 * η) := by
  rw [growthRate, mul_zero, Real.cos_zero, mul_one, mul_one, sub_pos, div_mul_eq_mul_div]

/-- **Pullers and splay**: the wave across the director grows exactly if
`D q² < -ζ (1 - λ) / (2η)`. -/
theorem growthRate_splay_pos_iff :
    0 < growthRate η ζ lam D (π / 2) q ↔ D * q ^ 2 < -ζ * (1 - lam) / (2 * η) := by
  have e : 2 * (π / 2) = π := by ring
  have e' : ζ / (2 * η) * -1 * (1 + lam * -1) = -ζ * (1 - lam) / (2 * η) := by ring
  rw [growthRate, e, Real.cos_pi, e', sub_pos]

/-- **For either sign of the activity the ordered state of a large system is unstable**: for
`ζ ≠ 0` and `|λ| < 1` there is a direction in which all long waves grow without bound. -/
theorem exists_growing_wave (hη : 0 < η) (hζ : ζ ≠ 0) (hlam : |lam| < 1) :
    ∃ φ q₀ : ℝ, 0 < q₀ ∧ ∀ q, 0 < q → q < q₀ → 0 < growthRate η ζ lam D φ q
      ∧ ∃ θ u w p, IsLinearSuspension η ζ lam D θ u w p
        ∧ ∀ x y : ℝ, Tendsto (fun t => ‖θ t x y‖) atTop atTop := by
  rw [abs_lt] at hlam
  -- choose the direction
  obtain ⟨φ, c, hc, hrate⟩ : ∃ φ c : ℝ, 0 < c ∧ ∀ q, growthRate η ζ lam D φ q = c - D * q ^ 2 := by
    rcases lt_or_gt_of_ne hζ with h | h
    · refine ⟨π / 2, -ζ * (1 - lam) / (2 * η),
        div_pos (mul_pos (neg_pos.2 h) (by linarith)) (mul_pos two_pos hη), fun q => ?_⟩
      have e : 2 * (π / 2) = π := by ring
      rw [growthRate, e, Real.cos_pi]
      ring
    · refine ⟨0, ζ * (1 + lam) / (2 * η),
        div_pos (mul_pos h (by linarith)) (mul_pos two_pos hη), fun q => ?_⟩
      rw [growthRate, mul_zero, Real.cos_zero]
      ring
  have hD : (0 : ℝ) < |D| + 1 := by positivity
  refine ⟨φ, √(c / (|D| + 1)), Real.sqrt_pos.2 (div_pos hc hD), fun q hq0 hq => ?_⟩
  have hpos : 0 < growthRate η ζ lam D φ q := by
    have h := (lt_div_iff₀ hD).1 ((Real.lt_sqrt hq0.le).1 hq)
    have h' : D * q ^ 2 ≤ q ^ 2 * (|D| + 1) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((le_abs_self D).trans (by linarith)) (sq_nonneg q)
    rw [hrate, sub_pos]
    exact h'.trans_lt h
  obtain ⟨u, w, p, h⟩ := exists_isLinearSuspension_wave (ζ := ζ) (lam := lam) (D := D) hη.ne'
    hq0.ne' φ
  refine ⟨hpos, _, u, w, p, h, fun x y => ?_⟩
  have e : ∀ t : ℝ, ‖planeWave (q * Real.cos φ) (q * Real.sin φ)
      (fun t => cexp (growthRate η ζ lam D φ q * t)) t x y‖
        = Real.exp (growthRate η ζ lam D φ q * t) := fun t => by
    rw [planeWave, norm_mul, Complex.norm_exp, Complex.norm_exp]
    simp [mul_re]
  simp only [e]
  exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hpos)

/-- **A thin film is stable against bending**: if the longest wave that fits, `q = π/d`, is above
the critical wave number, no wave with `q ≥ π/d` along the director grows. -/
theorem growthRate_bending_neg_of_thin (hD : 0 < D) {d : ℝ} (hd : 0 < d)
    (h : ζ * (1 + lam) / (2 * η) < D * (π / d) ^ 2) (hq : π / d ≤ q) :
    growthRate η ζ lam D 0 q < 0 := by
  rw [growthRate, mul_zero, Real.cos_zero, mul_one, mul_one, sub_neg, div_mul_eq_mul_div]
  exact h.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg Real.pi_pos.le hd.le) hq 2) hD.le)

end PhysicsMath.StatisticalMechanics.Flocking

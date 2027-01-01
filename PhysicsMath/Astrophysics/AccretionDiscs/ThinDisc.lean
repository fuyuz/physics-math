module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The thin accretion disc

Gas on nearly circular orbits with the angular velocity `Ω(r)` forms a flat disc with the surface
density `σ(t, r)` and a small radial velocity `v(t, r)`. Friction between neighbouring rings
transports angular momentum. For Kepler's rotation the two balance laws become an equation of
diffusion for `σ`.

## Physical assumptions
The equations describe a system (`SolvesThinDisc`); they are inputs, not postulates of this file.
- Balance of mass `∂_t σ + r⁻¹ ∂_r (r σ v) = 0`.
- Balance of angular momentum
  `∂_t (σ r² Ω) + r⁻¹ ∂_r (r σ v r² Ω) = r⁻¹ ∂_r (r³ ν σ ∂_r Ω)`
  with the viscous torque of a kinematic viscosity `ν`. The disc is thin and symmetric about its
  axis, pressure does not change the circular motion, and `ν` is given (in real discs it stands for
  turbulence, and it is not derived here).
- Gravity: Newton's gravity of a central mass, `μ = G M`, for `keplerFrequency`.

## Main definitions
- `SolvesThinDisc Ω ν σ v T R`, `keplerFrequency μ`
- `ringEnergy μ m H`: the energy of a ring of mass `m` and angular momentum `H` on a circular orbit

## Main results
- `SolvesThinDisc.massFlux_eq`: `r σ v ∂_r (r² Ω) = ∂_r (r³ ν σ ∂_r Ω)`
- `SolvesThinDisc.kepler_massFlux`: `r σ v = -3 √r ∂_r (√r ν σ)`
- `SolvesThinDisc.kepler_diffusion`: **`∂_t σ = (3/r) ∂_r (√r ∂_r (√r ν σ))`**
- `solvesThinDisc_of_diffusion`: the converse
- `hasDerivAt_circularEnergy`: `dE = Ω dH` on circular orbits in any central potential
- `hasDerivAt_twoRings`: **moving angular momentum outwards lowers the energy**

## Not covered
The vertical structure, pressure corrections to the rotation, and the origin of the viscosity.

## References
- D. Lynden-Bell, J. E. Pringle, *The evolution of viscous discs and the origin of the nebular
  variables*, Mon. Not. R. Astron. Soc. **168**, 603 (1974)
- J. E. Pringle, *Accretion discs in astrophysics*, Annu. Rev. Astron. Astrophys. **19**, 137 (1981)
-/

@[expose] public section

open Filter Real
open scoped Topology

namespace PhysicsMath.Astrophysics.AccretionDiscs

/-- A **thin disc** with the rotation `Ω(r)`, the kinematic viscosity `ν(t, r)`, the surface density
`σ(t, r)` and the radial velocity `v(t, r)`, for the times in `T` and the radii in the open set
`R`. -/
structure SolvesThinDisc (Ω : ℝ → ℝ) (ν σ v : ℝ → ℝ → ℝ) (T R : Set ℝ) : Prop where
  isOpen_radius : IsOpen R
  radius_pos : ∀ r ∈ R, 0 < r
  differentiable_rotation : ∀ r ∈ R, DifferentiableAt ℝ Ω r
  differentiable_density : ∀ t ∈ T, ∀ r ∈ R, DifferentiableAt ℝ (fun s => σ s r) t
  differentiable_massFlux : ∀ t ∈ T, ∀ r ∈ R,
    DifferentiableAt ℝ (fun x => x * σ t x * v t x) r
  differentiable_torque : ∀ t ∈ T, ∀ r ∈ R,
    DifferentiableAt ℝ (fun x => x ^ 3 * ν t x * σ t x * deriv Ω x) r
  /-- Balance of mass. -/
  mass : ∀ t ∈ T, ∀ r ∈ R,
    deriv (fun s => σ s r) t + 1 / r * deriv (fun x => x * σ t x * v t x) r = 0
  /-- Balance of angular momentum with the viscous torque. -/
  angularMomentum : ∀ t ∈ T, ∀ r ∈ R,
    deriv (fun s => σ s r * (r ^ 2 * Ω r)) t
        + 1 / r * deriv (fun x => x * σ t x * v t x * (x ^ 2 * Ω x)) r
      = 1 / r * deriv (fun x => x ^ 3 * ν t x * σ t x * deriv Ω x) r

variable {Ω : ℝ → ℝ} {ν σ v : ℝ → ℝ → ℝ} {T R : Set ℝ} {μ t r : ℝ}

/-- The two balance laws together: the mass flux times the gradient of the angular momentum per
mass is the gradient of the torque. -/
theorem SolvesThinDisc.massFlux_eq (h : SolvesThinDisc Ω ν σ v T R) (ht : t ∈ T) (hr : r ∈ R) :
    r * σ t r * v t r * deriv (fun x => x ^ 2 * Ω x) r
      = deriv (fun x => x ^ 3 * ν t x * σ t x * deriv Ω x) r := by
  have hr0 := (h.radius_pos r hr).ne'
  have hl : DifferentiableAt ℝ (fun x => x ^ 2 * Ω x) r :=
    (differentiableAt_pow 2).mul (h.differentiable_rotation r hr)
  have hm := h.angularMomentum t ht r hr
  rw [deriv_mul_const (h.differentiable_density t ht r hr),
    deriv_fun_mul (h.differentiable_massFlux t ht r hr) hl] at hm
  have h0 := h.mass t ht r hr
  field_simp at hm h0
  linear_combination hm - r ^ 2 * Ω r * h0

/-! ### Kepler's rotation -/

/-- **Kepler's angular velocity** `Ω = √(μ/r³)` about a mass with `μ = G M`. -/
noncomputable def keplerFrequency (μ r : ℝ) : ℝ := √(μ / r ^ 3)

theorem keplerFrequency_eq (hμ : 0 ≤ μ) (hr : 0 < r) :
    keplerFrequency μ r = √μ / (r * √r) := by
  rw [keplerFrequency, sqrt_div hμ, show r ^ 3 = r ^ 2 * r by ring, sqrt_mul (sq_nonneg r),
    sqrt_sq hr.le]

theorem keplerFrequency_pos (hμ : 0 < μ) (hr : 0 < r) : 0 < keplerFrequency μ r :=
  sqrt_pos.2 (div_pos hμ (pow_pos hr 3))

theorem hasDerivAt_keplerFrequency (hμ : 0 ≤ μ) (hr : 0 < r) :
    HasDerivAt (keplerFrequency μ) (-(3 / 2) * √μ / (r ^ 2 * √r)) r := by
  have he : keplerFrequency μ =ᶠ[𝓝 r] fun x => √μ / (x * √x) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using keplerFrequency_eq hμ hx
  have hs : √r ≠ 0 := (sqrt_pos.2 hr).ne'
  have hd := (hasDerivAt_const r √μ).div ((hasDerivAt_id' r).mul (hasDerivAt_sqrt hr.ne'))
    (mul_ne_zero hr.ne' hs)
  refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
  have hq := sq_sqrt hr.le
  simp only [Pi.mul_apply]
  generalize √r = q at hq hs ⊢
  subst hq
  have hq0 : q ≠ 0 := hs
  field_simp
  ring

/-- The angular momentum per mass `r² Ω = √(μ r)` increases outwards. -/
theorem hasDerivAt_keplerAngularMomentum (hμ : 0 ≤ μ) (hr : 0 < r) :
    HasDerivAt (fun x => x ^ 2 * keplerFrequency μ x) (√μ / (2 * √r)) r := by
  have hs : √r ≠ 0 := (sqrt_pos.2 hr).ne'
  refine ((hasDerivAt_pow 2 r).mul (hasDerivAt_keplerFrequency hμ hr)).congr_deriv ?_
  rw [keplerFrequency_eq hμ hr]
  have hr0 := hr.ne'
  push_cast
  field_simp
  ring

/-- For Kepler's rotation the torque is `-(3/2) √μ √r ν σ`. -/
private theorem keplerTorque_eventuallyEq (hμ : 0 ≤ μ) (hr : 0 < r) (ν σ : ℝ → ℝ) :
    (fun x => x ^ 3 * ν x * σ x * deriv (keplerFrequency μ) x)
      =ᶠ[𝓝 r] fun x => -(3 / 2) * √μ * (√x * ν x * σ x) := by
  filter_upwards [Ioi_mem_nhds hr] with x (hx : 0 < x)
  rw [(hasDerivAt_keplerFrequency hμ hx).deriv]
  have hs : √x ≠ 0 := (sqrt_pos.2 hx).ne'
  have hq := sq_sqrt hx.le
  generalize √x = q at hq hs ⊢
  subst hq
  field_simp

theorem SolvesThinDisc.differentiable_kepler (h : SolvesThinDisc (keplerFrequency μ) ν σ v T R)
    (hμ : 0 < μ) (ht : t ∈ T) (hr : r ∈ R) :
    DifferentiableAt ℝ (fun x => √x * ν t x * σ t x) r := by
  have hc : -(3 / 2) * √μ ≠ 0 := mul_ne_zero (by norm_num) (sqrt_pos.2 hμ).ne'
  have hd := ((h.differentiable_torque t ht r hr).congr_of_eventuallyEq
    (keplerTorque_eventuallyEq hμ.le (h.radius_pos r hr) (ν t) (σ t)).symm).const_mul
    (-(3 / 2) * √μ)⁻¹
  simpa only [inv_mul_cancel_left₀ hc] using hd

/-- **The mass flux of a Keplerian disc**: `r σ v = -3 √r ∂_r (√r ν σ)`. -/
theorem SolvesThinDisc.kepler_massFlux (h : SolvesThinDisc (keplerFrequency μ) ν σ v T R)
    (hμ : 0 < μ) (ht : t ∈ T) (hr : r ∈ R) :
    r * σ t r * v t r = -3 * √r * deriv (fun x => √x * ν t x * σ t x) r := by
  have hr0 := h.radius_pos r hr
  have hf := h.massFlux_eq ht hr
  rw [(hasDerivAt_keplerAngularMomentum hμ.le hr0).deriv,
    (keplerTorque_eventuallyEq hμ.le hr0 (ν t) (σ t)).deriv_eq,
    deriv_const_mul _ (h.differentiable_kepler hμ ht hr)] at hf
  have hs : √r ≠ 0 := (sqrt_pos.2 hr0).ne'
  have hm : √μ ≠ 0 := (sqrt_pos.2 hμ).ne'
  field_simp at hf
  linear_combination hf

/-- **The surface density of a Keplerian disc obeys an equation of diffusion**
`∂_t σ = (3/r) ∂_r (√r ∂_r (√r ν σ))`. -/
theorem SolvesThinDisc.kepler_diffusion (h : SolvesThinDisc (keplerFrequency μ) ν σ v T R)
    (hμ : 0 < μ) (ht : t ∈ T) (hr : r ∈ R) :
    DifferentiableAt ℝ (fun x => √x * deriv (fun y => √y * ν t y * σ t y) x) r ∧
      deriv (fun s => σ s r) t
        = 3 / r * deriv (fun x => √x * deriv (fun y => √y * ν t y * σ t y) x) r := by
  have he : (fun x => √x * deriv (fun y => √y * ν t y * σ t y) x)
      =ᶠ[𝓝 r] fun x => -(1 / 3) * (x * σ t x * v t x) := by
    filter_upwards [h.isOpen_radius.mem_nhds hr] with x hx
    rw [h.kepler_massFlux hμ ht hx]
    ring
  have hF := h.differentiable_massFlux t ht r hr
  refine ⟨(hF.const_mul _).congr_of_eventuallyEq he, ?_⟩
  rw [he.deriv_eq, deriv_const_mul _ hF]
  linear_combination h.mass t ht r hr

/-- **The converse**: a solution of the equation of diffusion with `σ ≠ 0` is a thin disc with the
radial velocity `v = -3 √r ∂_r (√r ν σ)/(r σ)`. -/
theorem solvesThinDisc_of_diffusion (hμ : 0 < μ) (hR : IsOpen R) (hpos : ∀ r ∈ R, 0 < r)
    (hσ : ∀ t ∈ T, ∀ r ∈ R, σ t r ≠ 0)
    (hdt : ∀ t ∈ T, ∀ r ∈ R, DifferentiableAt ℝ (fun s => σ s r) t)
    (hf : ∀ t ∈ T, ∀ r ∈ R, DifferentiableAt ℝ (fun x => √x * ν t x * σ t x) r)
    (hg : ∀ t ∈ T, ∀ r ∈ R,
      DifferentiableAt ℝ (fun x => √x * deriv (fun y => √y * ν t y * σ t y) x) r)
    (heq : ∀ t ∈ T, ∀ r ∈ R, deriv (fun s => σ s r) t
        = 3 / r * deriv (fun x => √x * deriv (fun y => √y * ν t y * σ t y) x) r) :
    SolvesThinDisc (keplerFrequency μ) ν σ
      (fun t r => -3 * √r * deriv (fun y => √y * ν t y * σ t y) r / (r * σ t r)) T R := by
  set v : ℝ → ℝ → ℝ :=
    fun t r => -3 * √r * deriv (fun y => √y * ν t y * σ t y) r / (r * σ t r) with hv
  have hF : ∀ t ∈ T, ∀ r ∈ R, (fun x => x * σ t x * v t x)
      =ᶠ[𝓝 r] fun x => -3 * (√x * deriv (fun y => √y * ν t y * σ t y) x) := by
    intro t ht r hr
    filter_upwards [hR.mem_nhds hr] with x hx
    have hx0 := (hpos x hx).ne'
    have hs := hσ t ht x hx
    simp only [hv]
    field_simp
  have hFd : ∀ t ∈ T, ∀ r ∈ R, DifferentiableAt ℝ (fun x => x * σ t x * v t x) r :=
    fun t ht r hr => ((hg t ht r hr).const_mul _).congr_of_eventuallyEq (hF t ht r hr)
  have hG : ∀ t ∈ T, ∀ r ∈ R,
      DifferentiableAt ℝ (fun x => x ^ 3 * ν t x * σ t x * deriv (keplerFrequency μ) x) r :=
    fun t ht r hr => ((hf t ht r hr).const_mul _).congr_of_eventuallyEq
      (keplerTorque_eventuallyEq hμ.le (hpos r hr) (ν t) (σ t))
  have hmass : ∀ t ∈ T, ∀ r ∈ R,
      deriv (fun s => σ s r) t + 1 / r * deriv (fun x => x * σ t x * v t x) r = 0 := by
    intro t ht r hr
    rw [(hF t ht r hr).deriv_eq, deriv_const_mul _ (hg t ht r hr), heq t ht r hr]
    ring
  refine ⟨hR, hpos,
    fun r hr => (hasDerivAt_keplerFrequency hμ.le (hpos r hr)).differentiableAt,
    hdt, hFd, hG, hmass, fun t ht r hr => ?_⟩
  have hr0 := hpos r hr
  have hl := hasDerivAt_keplerAngularMomentum hμ.le hr0
  rw [deriv_mul_const (hdt t ht r hr), deriv_fun_mul (hFd t ht r hr) hl.differentiableAt,
    hl.deriv, (keplerTorque_eventuallyEq hμ.le hr0 (ν t) (σ t)).deriv_eq,
    deriv_const_mul _ (hf t ht r hr), (hF t ht r hr).eq_of_nhds]
  have h0 := hmass t ht r hr
  have hs : √r ≠ 0 := (sqrt_pos.2 hr0).ne'
  have hq := sq_sqrt hr0.le
  generalize deriv (fun y => √y * ν t y * σ t y) r = D at h0 ⊢
  generalize deriv (fun x => x * σ t x * v t x) r = F' at h0 ⊢
  generalize √r = q at hq hs ⊢
  subst hq
  field_simp at h0 ⊢
  linear_combination 2 * q ^ 4 * keplerFrequency μ (q ^ 2) * h0

/-! ### Why angular momentum moves outwards -/

/-- **`dE = Ω dH` on circular orbits** (per mass): on the circles `r Ω² = Φ'(r)` in a central
potential `Φ`, the energy `(rΩ)²/2 + Φ` changes by `Ω` times the change of the angular momentum
`r² Ω`. -/
theorem hasDerivAt_circularEnergy {Φ : ℝ → ℝ} {Ω' : ℝ} (hΩ : HasDerivAt Ω Ω' r)
    (hΦ : HasDerivAt Φ (r * Ω r ^ 2) r) :
    HasDerivAt (fun x => (x * Ω x) ^ 2 / 2 + Φ x) (Ω r * (2 * r * Ω r + r ^ 2 * Ω')) r ∧
      HasDerivAt (fun x => x ^ 2 * Ω x) (2 * r * Ω r + r ^ 2 * Ω') r := by
  refine ⟨?_, ((hasDerivAt_pow 2 r).mul hΩ).congr_deriv (by push_cast; ring)⟩
  refine (((((hasDerivAt_id' r).mul hΩ).pow 2).div_const 2).add hΦ).congr_deriv ?_
  simp only [Pi.mul_apply]
  push_cast
  ring

/-- The energy `-μ² m³/(2 H²)` of a ring of mass `m` with the angular momentum `H` on a circular
orbit in Newton's gravity. -/
noncomputable def ringEnergy (μ m H : ℝ) : ℝ := -(μ ^ 2 * m ^ 3) / (2 * H ^ 2)

/-- On the circle of radius `r`, with `H = m r² Ω`, the energy of the ring is the sum of kinetic
and potential energy, and its derivative with respect to `H` is the angular velocity. -/
theorem ringEnergy_keplerian {m : ℝ} (hμ : 0 < μ) (hm : 0 < m) (hr : 0 < r) :
    ringEnergy μ m (m * (r ^ 2 * keplerFrequency μ r))
        = m * ((r * keplerFrequency μ r) ^ 2 / 2 - μ / r) ∧
      HasDerivAt (ringEnergy μ m) (keplerFrequency μ r)
        (m * (r ^ 2 * keplerFrequency μ r)) := by
  have hΩ : keplerFrequency μ r ^ 2 = μ / r ^ 3 := sq_sqrt (div_nonneg hμ.le (pow_nonneg hr.le 3))
  have hΩ0 := (keplerFrequency_pos hμ hr).ne'
  have hμ' : μ = keplerFrequency μ r ^ 2 * r ^ 3 := by
    rw [hΩ]
    field_simp
  generalize keplerFrequency μ r = w at hμ' hΩ0 ⊢
  have hH : m * (r ^ 2 * w) ≠ 0 :=
    mul_ne_zero hm.ne' (mul_ne_zero (pow_ne_zero 2 hr.ne') hΩ0)
  constructor
  · rw [ringEnergy, hμ']
    have := hm.ne'
    have := hr.ne'
    field_simp
    ring
  · have hd := (hasDerivAt_const (m * (r ^ 2 * w)) (-(μ ^ 2 * m ^ 3))).div
      ((hasDerivAt_pow 2 (m * (r ^ 2 * w))).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hH))
    refine hd.congr_deriv ?_
    rw [hμ']
    have := hm.ne'
    have := hr.ne'
    push_cast
    field_simp
    ring

/-- **Moving angular momentum outwards lowers the energy**: take `s` from the angular momentum of
the inner ring and give it to the outer one; the energy of the two circular orbits changes at the
rate `Ω₂ - Ω₁ < 0`. -/
theorem hasDerivAt_twoRings {m₁ m₂ r₁ r₂ : ℝ} (hμ : 0 < μ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hr₁ : 0 < r₁) (h : r₁ < r₂) :
    HasDerivAt (fun s => ringEnergy μ m₁ (m₁ * (r₁ ^ 2 * keplerFrequency μ r₁) - s)
        + ringEnergy μ m₂ (m₂ * (r₂ ^ 2 * keplerFrequency μ r₂) + s))
        (keplerFrequency μ r₂ - keplerFrequency μ r₁) 0 ∧
      keplerFrequency μ r₂ - keplerFrequency μ r₁ < 0 := by
  have h₁ := (ringEnergy_keplerian hμ hm₁ hr₁).2
  have h₂ := (ringEnergy_keplerian hμ hm₂ (hr₁.trans h)).2
  constructor
  · rw [← sub_zero (m₁ * _)] at h₁
    rw [← add_zero (m₂ * _)] at h₂
    refine ((h₁.comp_const_sub _ 0).add (h₂.comp_const_add _ 0)).congr_deriv ?_
    ring
  · refine sub_neg.2 (sqrt_lt_sqrt (div_nonneg hμ.le (pow_nonneg (hr₁.trans h).le 3)) ?_)
    exact div_lt_div_of_pos_left hμ (pow_pos hr₁ 3) (pow_lt_pow_left₀ h hr₁.le three_ne_zero)

end PhysicsMath.Astrophysics.AccretionDiscs

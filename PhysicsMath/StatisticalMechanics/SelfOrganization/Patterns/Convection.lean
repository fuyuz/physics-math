module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.QuadraticRoots

/-!
# The onset of convection (Rayleigh)

A horizontal layer of fluid, `0 < z < 1`, heated from below. In units of the layer thickness, the
time of heat diffusion and the temperature difference, the deviations `(u, w)` of the velocity,
`θ` of the temperature and `p` of the pressure from the state of heat conduction at rest obey,
linearized and in two dimensions,
`∂ₜu / Pr = -∂ₓp + Δu`, `∂ₜw / Pr = -∂_z p + Ra θ + Δw`, `∂ₜθ = w + Δθ`, `∂ₓu + ∂_z w = 0`,
with the Prandtl number `Pr` and the Rayleigh number `Ra`.

These equations are the description of the system used here. They contain the approximation of
**Boussinesq** (the density is constant except in the buoyancy force; viscosity, heat conductivity
and expansion coefficient are constant; dissipative heating is neglected) and the linearization.
They are **not** derived from the Navier–Stokes and heat equations of `FluidDynamics`. The
boundaries are **free** (no tangential stress): `w = θ = ∂_z u = 0` at `z = 0, 1`.

## Physical assumptions
None beyond this description.

## Main definitions
- `IsBoussinesqSolution`, `convectionMode`, `IsModeAmplitude`

## Main results
- `isBoussinesqSolution_mode`, `mode_boundary`
- `exists_isModeAmplitude_iff`: the dispersion relation
- `growthRate_real`: for `Ra ≥ 0` the growth rates are real
- `exists_growing_amplitude_iff`: a mode grows exactly if `Ra > (π²n² + k²)³/k²`
- `critical_rayleigh`, `exists_growing_mode_iff_critical`: **`Ra_c = 27π⁴/4`**, at `k = π/√2`

## Not covered
Rigid boundaries, the nonlinear rolls, and that every disturbance is a superposition of these modes.

## References
- Lord Rayleigh, *On convection currents in a horizontal layer of fluid, when the higher
  temperature is on the under side*, Philos. Mag. **32**, 529 (1916)
- M. C. Cross, P. C. Hohenberg, *Pattern formation outside of equilibrium*,
  Rev. Mod. Phys. **65**, 851 (1993)
-/

@[expose] public section

open Real Complex

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open Mathematics

variable {Pr Ra k m : ℝ} {σ U W Θ P : ℂ}

/-- The Laplacian in the `(x, z)` plane. -/
noncomputable def planeLaplacian (f : ℝ → ℝ → ℂ) (x z : ℝ) : ℂ :=
  deriv (deriv fun x => f x z) x + deriv (deriv fun z => f x z) z

/-- The linearized equations of Boussinesq for fields of `t`, `x`, `z`. -/
structure IsBoussinesqSolution (Pr Ra : ℝ) (u w θ p : ℝ → ℝ → ℝ → ℂ) : Prop where
  /-- The horizontal momentum. -/
  momentum_x : ∀ t x z, deriv (fun s => u s x z) t / Pr
    = -deriv (fun y => p t y z) x + planeLaplacian (u t) x z
  /-- The vertical momentum, with the buoyancy `Ra θ`. -/
  momentum_z : ∀ t x z, deriv (fun s => w s x z) t / Pr
    = -deriv (fun y => p t x y) z + Ra * θ t x z + planeLaplacian (w t) x z
  /-- Heat: conduction and transport of the conduction profile. -/
  heat : ∀ t x z, deriv (fun s => θ s x z) t = w t x z + planeLaplacian (θ t) x z
  /-- The fluid is incompressible. -/
  incompressible : ∀ t x z, deriv (fun y => u t y z) x + deriv (fun y => w t x y) z = 0

/-- A field `A e^{σt} f(kx) g(mz)`. -/
noncomputable def separated (σ A : ℂ) (f g : ℝ → ℝ) (k m : ℝ) (t x z : ℝ) : ℂ :=
  A * Complex.exp (σ * t) * f (k * x) * g (m * z)

/-- The amplitude equations of a mode with the wave numbers `k`, `m` and the growth rate `σ`. -/
structure IsModeAmplitude (Pr Ra k m : ℝ) (σ U W Θ P : ℂ) : Prop where
  momentum_x : σ * U / Pr = k * P - (k ^ 2 + m ^ 2 : ℝ) * U
  momentum_z : σ * W / Pr = m * P + Ra * Θ - (k ^ 2 + m ^ 2 : ℝ) * W
  heat : σ * Θ = W - (k ^ 2 + m ^ 2 : ℝ) * Θ
  incompressible : U * k + W * m = 0

private theorem deriv_time (σ A B C : ℂ) (t : ℝ) :
    deriv (fun s : ℝ => A * Complex.exp (σ * s) * B * C) t
      = σ * (A * Complex.exp (σ * t) * B * C) := by
  have h := ((((hasDerivAt_id (t : ℂ)).const_mul σ).cexp.const_mul A).mul_const B
    |>.mul_const C).comp_ofReal
  simp only [id_eq, mul_one] at h
  rw [h.deriv]
  ring

private theorem deriv_space (A : ℂ) {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (k x : ℝ) :
    deriv (fun x => A * (f (k * x) : ℂ)) x = A * k * f' (k * x) := by
  have h : HasDerivAt (fun x => f (k * x)) (f' (k * x) * k) x :=
    (hf (k * x)).comp x (by simpa using (hasDerivAt_id x).const_mul k)
  rw [(h.ofReal_comp.const_mul A).deriv]
  push_cast
  ring

private theorem deriv_cos (A : ℂ) (k : ℝ) :
    deriv (fun x => A * (Real.cos (k * x) : ℂ))
      = fun x => -(A * k) * (Real.sin (k * x) : ℂ) := funext fun x => by
  rw [deriv_space A Real.hasDerivAt_cos]
  push_cast
  ring

private theorem deriv_sin (A : ℂ) (k : ℝ) :
    deriv (fun x => A * (Real.sin (k * x) : ℂ))
      = fun x => A * k * (Real.cos (k * x) : ℂ) := funext fun x =>
  deriv_space A Real.hasDerivAt_sin k x

private theorem laplacian_cos_sin (A : ℂ) (k m x z : ℝ) :
    planeLaplacian (fun x z => A * (Real.cos (k * x) : ℂ) * Real.sin (m * z)) x z
      = -(k ^ 2 + m ^ 2 : ℝ) * (A * Real.cos (k * x) * Real.sin (m * z)) := by
  have h : (fun x => A * (Real.cos (k * x) : ℂ) * Real.sin (m * z))
      = fun x => A * Real.sin (m * z) * (Real.cos (k * x) : ℂ) := funext fun x => by ring
  rw [planeLaplacian, h, deriv_cos, deriv_sin, deriv_sin, deriv_cos]
  push_cast
  ring

private theorem laplacian_sin_cos (A : ℂ) (k m x z : ℝ) :
    planeLaplacian (fun x z => A * (Real.sin (k * x) : ℂ) * Real.cos (m * z)) x z
      = -(k ^ 2 + m ^ 2 : ℝ) * (A * Real.sin (k * x) * Real.cos (m * z)) := by
  have h : (fun x => A * (Real.sin (k * x) : ℂ) * Real.cos (m * z))
      = fun x => A * Real.cos (m * z) * (Real.sin (k * x) : ℂ) := funext fun x => by ring
  rw [planeLaplacian, h, deriv_sin, deriv_cos, deriv_cos, deriv_sin]
  push_cast
  ring

/-- **The modes** `u ∝ sin kx cos mz`, `w, θ ∝ cos kx sin mz`, `p ∝ cos kx cos mz` solve the
linearized equations if their amplitudes obey `IsModeAmplitude`. -/
theorem isBoussinesqSolution_mode (h : IsModeAmplitude Pr Ra k m σ U W Θ P) :
    IsBoussinesqSolution Pr Ra (separated σ U Real.sin Real.cos k m)
      (separated σ W Real.cos Real.sin k m) (separated σ Θ Real.cos Real.sin k m)
      (separated σ P Real.cos Real.cos k m) := by
  constructor <;> intro t x z
  · have h1 : deriv (fun y => separated σ P Real.cos Real.cos k m t y z) x
        = -(P * Complex.exp (σ * t) * Real.cos (m * z) * k) * Real.sin (k * x) := by
      have e : (fun y => separated σ P Real.cos Real.cos k m t y z)
          = fun y => P * Complex.exp (σ * t) * Real.cos (m * z) * (Real.cos (k * y) : ℂ) :=
        funext fun y => by
          rw [separated]
          ring
      rw [e, deriv_cos]
    have h2 := laplacian_sin_cos (U * Complex.exp (σ * t)) k m x z
    unfold separated at h1 ⊢
    rw [deriv_time, h1, h2]
    linear_combination (Complex.exp (σ * t) * Real.sin (k * x) * Real.cos (m * z)) * h.momentum_x
  · have h1 : deriv (fun y => separated σ P Real.cos Real.cos k m t x y) z
        = -(P * Complex.exp (σ * t) * Real.cos (k * x) * m) * Real.sin (m * z) := by
      unfold separated
      rw [deriv_cos]
    have h2 := laplacian_cos_sin (W * Complex.exp (σ * t)) k m x z
    unfold separated at h1 ⊢
    rw [deriv_time, h1, h2]
    linear_combination (Complex.exp (σ * t) * Real.cos (k * x) * Real.sin (m * z)) * h.momentum_z
  · have h2 := laplacian_cos_sin (Θ * Complex.exp (σ * t)) k m x z
    unfold separated
    rw [deriv_time, h2]
    linear_combination (Complex.exp (σ * t) * Real.cos (k * x) * Real.sin (m * z)) * h.heat
  · have h1 : deriv (fun y => separated σ U Real.sin Real.cos k m t y z) x
        = U * Complex.exp (σ * t) * Real.cos (m * z) * k * Real.cos (k * x) := by
      have e : (fun y => separated σ U Real.sin Real.cos k m t y z)
          = fun y => U * Complex.exp (σ * t) * Real.cos (m * z) * (Real.sin (k * y) : ℂ) :=
        funext fun y => by
          rw [separated]
          ring
      rw [e, deriv_sin]
    have h2 : deriv (fun y => separated σ W Real.cos Real.sin k m t x y) z
        = W * Complex.exp (σ * t) * Real.cos (k * x) * m * Real.cos (m * z) := by
      unfold separated
      rw [deriv_sin]
    rw [h1, h2]
    linear_combination (Complex.exp (σ * t) * Real.cos (k * x) * Real.cos (m * z))
      * h.incompressible

/-- With `m = nπ` the modes satisfy the conditions at free boundaries. -/
theorem mode_boundary (n : ℕ) (σ U W Θ : ℂ) (k t x : ℝ) {z : ℝ} (hz : z = 0 ∨ z = 1) :
    separated σ W Real.cos Real.sin k (n * π) t x z = 0
      ∧ separated σ Θ Real.cos Real.sin k (n * π) t x z = 0
      ∧ deriv (fun y => separated σ U Real.sin Real.cos k (n * π) t x y) z = 0 := by
  have h : Real.sin (n * π * z) = 0 := by
    rcases hz with rfl | rfl
    · rw [mul_zero, Real.sin_zero]
    · rw [mul_one, Real.sin_nat_mul_pi]
  refine ⟨by simp [separated, h], by simp [separated, h], ?_⟩
  unfold separated
  rw [deriv_cos]
  dsimp only
  rw [h, ofReal_zero, mul_zero]

/-- **The dispersion relation**: for `k ≠ 0` and `Ra ≠ 0` there is a mode that is not zero with the
growth rate `σ` exactly if `(σ/Pr + a)(σ + a) a = Ra k²`, `a = k² + m²`. -/
theorem exists_isModeAmplitude_iff (hk : k ≠ 0) (hRa : Ra ≠ 0) :
    (∃ U W Θ P : ℂ, (U, W, Θ, P) ≠ 0 ∧ IsModeAmplitude Pr Ra k m σ U W Θ P)
      ↔ (σ / Pr + (k ^ 2 + m ^ 2 : ℝ)) * (σ + (k ^ 2 + m ^ 2 : ℝ)) * (k ^ 2 + m ^ 2 : ℝ)
        = Ra * k ^ 2 := by
  have hkc : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  set a : ℝ := k ^ 2 + m ^ 2 with ha
  have hac : (a : ℂ) = (k : ℂ) ^ 2 + (m : ℂ) ^ 2 := by
    rw [ha]
    push_cast
    ring
  constructor
  · rintro ⟨U, W, Θ, P, hne, h⟩
    have hU : U = -(W * m / k) := by
      field_simp
      linear_combination h.incompressible
    have hW : W ≠ 0 := by
      intro hW
      have hU0 : U = 0 := by rw [hU, hW, zero_mul, zero_div, neg_zero]
      have hP : P = 0 := by
        have h1 := h.momentum_x
        rw [hU0, mul_zero, zero_div, mul_zero, sub_zero] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left hkc
      have hΘ : Θ = 0 := by
        have h1 := h.momentum_z
        rw [hW, hP, mul_zero, zero_div, mul_zero, mul_zero, zero_add, sub_zero] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (ofReal_ne_zero.mpr hRa)
      exact hne (by rw [hU0, hW, hΘ, hP]; rfl)
    have h1 : (k : ℂ) ^ 2 * P = -((σ / Pr + a) * W * m) := by
      have h2 := h.momentum_x
      rw [hU, ← ha] at h2
      field_simp at h2 ⊢
      linear_combination -h2
    have h3 : (σ / Pr + a) * W * a = Ra * k ^ 2 * Θ := by
      have h4 := h.momentum_z
      rw [← ha] at h4
      linear_combination (k : ℂ) ^ 2 * h4 + (m : ℂ) * h1 + (σ / Pr + a) * W * hac
    refine mul_left_cancel₀ hW ?_
    have h5 := h.heat
    rw [← ha] at h5
    linear_combination (σ + a) * h3 + Ra * k ^ 2 * h5
  · intro h
    have hs : σ + a ≠ 0 := fun h0 => by
      rw [h0, mul_zero, zero_mul] at h
      exact mul_ne_zero (ofReal_ne_zero.mpr hRa) (pow_ne_zero 2 hkc) h.symm
    have hq : ∀ A : ℂ, σ * A / Pr = σ / Pr * A := fun A => mul_div_right_comm _ _ _
    set q : ℂ := σ / Pr with hq'
    set W : ℂ := (σ + a) * k ^ 2 with hW
    refine ⟨-(W * m / k), W, k ^ 2, -((q + a) * W * m / k ^ 2), fun h0 => ?_,
      ⟨?_, ?_, ?_, ?_⟩⟩
    · have := congrArg (fun v : ℂ × ℂ × ℂ × ℂ => v.2.2.1) h0
      exact pow_ne_zero 2 hkc this
    · rw [hq, ← ha]
      field_simp
      ring
    · rw [hq, ← ha, hW]
      field_simp
      linear_combination h - (σ + a) * (q + a) * hac
    · rw [← ha, hW]
      ring
    · field_simp
      ring

/-- The dispersion relation as a quadratic equation for `σ`. -/
private theorem dispersion_iff_quadratic (hPr : Pr ≠ 0) {a : ℝ} (ha : a ≠ 0) :
    (σ / Pr + a) * (σ + a) * a = Ra * k ^ 2
      ↔ σ ^ 2 - (-(a * (1 + Pr)) : ℝ) * σ + (Pr * (a ^ 2 - Ra * k ^ 2 / a) : ℝ) = 0 := by
  have hP : (Pr : ℂ) ≠ 0 := ofReal_ne_zero.mpr hPr
  have hA : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha
  have h : σ ^ 2 - (-(a * (1 + Pr)) : ℝ) * σ + (Pr * (a ^ 2 - Ra * k ^ 2 / a) : ℝ)
      = Pr / a * ((σ / Pr + a) * (σ + a) * a - Ra * k ^ 2) := by
    push_cast
    field_simp
    ring
  rw [h, mul_eq_zero, or_iff_right (div_ne_zero hP hA), sub_eq_zero]

/-- **For heating from below the growth rates are real**: no oscillatory onset. -/
theorem growthRate_real (hPr : 0 < Pr) (hRa : 0 ≤ Ra) (hk : k ≠ 0)
    (h : (σ / Pr + (k ^ 2 + m ^ 2 : ℝ)) * (σ + (k ^ 2 + m ^ 2 : ℝ)) * (k ^ 2 + m ^ 2 : ℝ)
      = Ra * k ^ 2) : σ.im = 0 := by
  set a : ℝ := k ^ 2 + m ^ 2 with ha
  have ha0 : 0 < a := by positivity
  rw [dispersion_iff_quadratic hPr.ne' ha0.ne'] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [sq σ, add_re, sub_re, mul_re, ofReal_re, ofReal_im, zero_re, zero_mul,
    sub_zero] at h1
  simp only [sq σ, add_im, sub_im, mul_im, ofReal_re, ofReal_im, zero_im, zero_mul,
    add_zero] at h2
  by_contra him
  have h3 : σ.im * (2 * σ.re + a * (1 + Pr)) = 0 := by linear_combination h2
  have h4 : σ.re = -(a * (1 + Pr)) / 2 := by
    have := (mul_eq_zero.mp h3).resolve_left him
    linarith
  rw [h4] at h1
  have h5 : 0 < σ.im ^ 2 := sq_pos_of_ne_zero him
  have h6 : Pr * (a ^ 2 - Ra * k ^ 2 / a) ≤ Pr * a ^ 2 := by
    have : 0 ≤ Ra * k ^ 2 / a := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hPr.le
  nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (1 - Pr))]

/-- **A mode grows exactly if `Ra > (k² + m²)³/k²`.** -/
theorem exists_growing_amplitude_iff (hPr : 0 < Pr) (hk : k ≠ 0) :
    (∃ σ : ℂ, 0 < σ.re ∧ ∃ U W Θ P : ℂ, (U, W, Θ, P) ≠ 0 ∧ IsModeAmplitude Pr Ra k m σ U W Θ P)
      ↔ (k ^ 2 + m ^ 2) ^ 3 / k ^ 2 < Ra := by
  set a : ℝ := k ^ 2 + m ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have hk2 : 0 < k ^ 2 := by positivity
  have hiff : Pr * (a ^ 2 - Ra * k ^ 2 / a) < 0 ↔ a ^ 3 / k ^ 2 < Ra := by
    rw [div_lt_iff₀ hk2]
    have : Pr * (a ^ 2 - Ra * k ^ 2 / a) = Pr / a * (a ^ 3 - Ra * k ^ 2) := by
      field_simp
    rw [this]
    have hP : 0 < Pr / a := div_pos hPr ha0
    refine ⟨fun h => sub_neg.mp (neg_of_mul_neg_right h hP.le),
      fun h => mul_neg_of_pos_of_neg hP (sub_neg.mpr h)⟩
  have hroot : (∃ σ : ℂ, (σ / Pr + a) * (σ + a) * a = Ra * k ^ 2 ∧ 0 < σ.re)
      ↔ a ^ 3 / k ^ 2 < Ra := by
    simp only [dispersion_iff_quadratic hPr.ne' ha0.ne']
    rw [exists_root_re_pos_iff, or_iff_right (by
      have := mul_pos ha0 (show 0 < 1 + Pr by linarith)
      linarith), hiff]
  rcases eq_or_ne Ra 0 with hRa | hRa
  swap
  · rw [← hroot]
    refine exists_congr fun σ => ?_
    rw [exists_isModeAmplitude_iff hk hRa, ← ha, and_comm]
  -- without buoyancy there is no growing mode
  refine iff_of_false ?_ (by
    rw [hRa]
    exact not_lt.mpr (by positivity))
  rintro ⟨σ, hσ, U, W, Θ, P, hne, h⟩
  have hsa : σ + a ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    rw [add_re, ofReal_re, zero_re] at this
    linarith
  have hsb : σ / Pr + a ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    rw [add_re, ofReal_re, zero_re, div_ofReal_re] at this
    linarith [div_pos hσ hPr]
  have hkc : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hac : (a : ℂ) = (k : ℂ) ^ 2 + (m : ℂ) ^ 2 := by
    rw [ha]
    push_cast
    ring
  have h1 := h.momentum_x
  have h2 := h.momentum_z
  have h3 := h.heat
  have h4 := h.incompressible
  rw [← ha] at h1 h2 h3
  rw [hRa, ofReal_zero, zero_mul, add_zero] at h2
  have hW : W = 0 := by
    have h5 : (σ / Pr + a) * a * W = 0 := by
      linear_combination (k : ℂ) ^ 2 * h2 - (m : ℂ) * k * h1 + (σ / Pr + a) * m * h4
        + (σ / Pr + a) * W * hac
    exact (mul_eq_zero.mp h5).resolve_left (mul_ne_zero hsb (ofReal_ne_zero.mpr ha0.ne'))
  have hU : U = 0 := by
    rw [hW, zero_mul, add_zero] at h4
    exact (mul_eq_zero.mp h4).resolve_right hkc
  have hP : P = 0 := by
    rw [hU, mul_zero, zero_div, mul_zero, sub_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hkc
  have hΘ : Θ = 0 := by
    have h5 : (σ + a) * Θ = 0 := by linear_combination h3 + hW
    exact (mul_eq_zero.mp h5).resolve_left hsa
  exact hne (by rw [hU, hW, hΘ, hP]; rfl)

/-! ### The critical Rayleigh number -/

/-- `(π² + k²)³/k²` is at least `27π⁴/4`, with equality exactly at `k² = π²/2`. -/
theorem critical_rayleigh (hk : k ≠ 0) :
    27 * π ^ 4 / 4 ≤ (k ^ 2 + π ^ 2) ^ 3 / k ^ 2
      ∧ ((k ^ 2 + π ^ 2) ^ 3 / k ^ 2 = 27 * π ^ 4 / 4 ↔ k ^ 2 = π ^ 2 / 2) := by
  have hk2 : 0 < k ^ 2 := by positivity
  have hπ := pi_pos
  have h : (k ^ 2 + π ^ 2) ^ 3 / k ^ 2 - 27 * π ^ 4 / 4
      = (2 * k ^ 2 - π ^ 2) ^ 2 * (k ^ 2 + 4 * π ^ 2) / (4 * k ^ 2) := by
    field_simp
    ring
  have hpos : 0 < k ^ 2 + 4 * π ^ 2 := by positivity
  refine ⟨sub_nonneg.mp (h ▸ by positivity), ?_⟩
  rw [← sub_eq_zero, h, div_eq_zero_iff, or_iff_left (by positivity), mul_eq_zero,
    or_iff_left hpos.ne', pow_eq_zero_iff two_ne_zero, sub_eq_zero]
  constructor <;> intro h <;> linarith

/-- **The onset of convection**: among the modes with `m = nπ`, `n ≥ 1`, and `k ≠ 0` one grows
exactly if `Ra > 27π⁴/4`. -/
theorem exists_growing_mode_iff_critical (hPr : 0 < Pr) :
    (∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℝ, k ≠ 0 ∧ ∃ σ : ℂ, 0 < σ.re ∧ ∃ U W Θ P : ℂ,
      (U, W, Θ, P) ≠ 0 ∧ IsModeAmplitude Pr Ra k (n * π) σ U W Θ P)
      ↔ 27 * π ^ 4 / 4 < Ra := by
  constructor
  · rintro ⟨n, hn, k, hk, h⟩
    rw [exists_growing_amplitude_iff hPr hk] at h
    refine lt_of_le_of_lt ((critical_rayleigh hk).1.trans ?_) h
    have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have h2 : π ≤ n * π := le_mul_of_one_le_left pi_pos.le h1
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 3) (sq_nonneg _)
    have := pow_le_pow_left₀ pi_pos.le h2 2
    linarith
  · intro h
    have hk : π / √2 ≠ 0 := div_ne_zero pi_ne_zero (by positivity)
    refine ⟨1, le_rfl, π / √2, hk, ?_⟩
    rw [exists_growing_amplitude_iff hPr hk, Nat.cast_one, one_mul]
    have h1 : (π / √2) ^ 2 = π ^ 2 / 2 := by rw [div_pow, sq_sqrt (by norm_num)]
    rwa [(critical_rayleigh hk).2.mpr h1]

end PhysicsMath.StatisticalMechanics.SelfOrganization

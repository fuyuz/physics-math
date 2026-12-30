module

public import PhysicsMath.Electromagnetism.GuidedWaves.MeanValues
public import PhysicsMath.Electromagnetism.GuidedWaves.Tube
public import PhysicsMath.Mathematics.ProductModes

/-!
# The rectangular waveguide

In the tube with the cross section `(0, a) × (0, b)` the longitudinal components

`E_z = A sin(mπx/a) sin(nπy/b)`, `B_z = C cos(mπx/a) cos(nπy/b)`

give waves that satisfy the conditions at the four walls, with `γ² = π²(m²/a² + n²/b²)`. A mode of
`E_z` type needs `m, n ≥ 1`, a mode of `B_z` type only `(m, n) ≠ (0, 0)`. For `a > b` the lowest
`γ` is `π/a`, reached only by the mode `m = 1`, `n = 0`, which has no `E_z`. **The energy of every
mode moves with the group velocity**: the mean energy flux through the cross section is `k/ω` times
the mean energy per length.

## Physical assumptions
Those of `Tube.lean`.

## Main definitions
- `rectE a b m n A`, `rectB a b m n C`: the longitudinal components
- `rectGammaSq a b m n`: `γ²`

## Main results
- `isGuideAmplitude_rectangle`, `atWall_rectangle_x`, `atWall_rectangle_y`
- `modeE_lowest`, `modeB_lowest`: the fields of the lowest mode
- `sq_le_rectGammaSq`, `rectGammaSq_eq_lowest_iff`: the lowest cutoff
- `integral_meanFlux_rectangle`: the energy moves with the group velocity

## References
- J. D. Jackson, *Classical Electrodynamics*, §8.4, §8.5
- Lord Rayleigh, *On the passage of electric waves through tubes, or the vibrations of dielectric
  cylinders*, Phil. Mag. **43** (1897) 125
-/

@[expose] public section

open Complex PhysicsMath.Mathematics
open scoped Real

namespace PhysicsMath.Electromagnetism.GuidedWaves

/-- `E_z = A sin(mπx/a) sin(nπy/b)`. -/
noncomputable def rectE (a b : ℝ) (m n : ℕ) (A : ℂ) : Cross → ℂ :=
  separated (fun x => A * sinWave (m * π / a) x) (sinWave (n * π / b))

/-- `B_z = C cos(mπx/a) cos(nπy/b)`. -/
noncomputable def rectB (a b : ℝ) (m n : ℕ) (C : ℂ) : Cross → ℂ :=
  separated (fun x => C * cosWave (m * π / a) x) (cosWave (n * π / b))

/-- `γ² = π²(m²/a² + n²/b²)`. -/
noncomputable def rectGammaSq (a b : ℝ) (m n : ℕ) : ℝ :=
  (m * π / a) ^ 2 + (n * π / b) ^ 2

variable {a b : ℝ} {m n : ℕ} {A C k : ℂ} {ω : ℝ}

theorem contDiff_rectE {r : WithTop ℕ∞} : ContDiff ℝ r (rectE a b m n A) :=
  contDiff_separated (contDiff_const.mul (contDiff_sinWave _)) (contDiff_sinWave _)

theorem contDiff_rectB {r : WithTop ℕ∞} : ContDiff ℝ r (rectB a b m n C) :=
  contDiff_separated (contDiff_const.mul (contDiff_cosWave _)) (contDiff_cosWave _)

private theorem differentiable_const_mul_sinWave (c : ℂ) (q : ℝ) :
    Differentiable ℝ fun x => c * sinWave q x := fun x =>
  ((hasDerivAt_sinWave q x).const_mul c).differentiableAt

private theorem differentiable_const_mul_cosWave (c : ℂ) (q : ℝ) :
    Differentiable ℝ fun x => c * cosWave q x := fun x =>
  ((hasDerivAt_cosWave q x).const_mul c).differentiableAt

private theorem differentiable_sinWave (q : ℝ) : Differentiable ℝ (sinWave q) := fun x =>
  (hasDerivAt_sinWave q x).differentiableAt

private theorem differentiable_cosWave (q : ℝ) : Differentiable ℝ (cosWave q) := fun x =>
  (hasDerivAt_cosWave q x).differentiableAt

private theorem deriv_const_mul_sinWave (c : ℂ) (q : ℝ) :
    (deriv fun x => c * sinWave q x) = fun x => c * q * cosWave q x :=
  funext fun x => by rw [((hasDerivAt_sinWave q x).const_mul c).deriv, mul_assoc]

private theorem deriv_const_mul_cosWave (c : ℂ) (q : ℝ) :
    (deriv fun x => c * cosWave q x) = fun x => -(c * q) * sinWave q x :=
  funext fun x => by
    rw [((hasDerivAt_cosWave q x).const_mul c).deriv]
    ring

private theorem partialDeriv_rectE (p : Cross) :
    partialDeriv 0 (rectE a b m n A) p
        = A * (m * π / a : ℝ) * cosWave (m * π / a) (p 0) * sinWave (n * π / b) (p 1)
      ∧ partialDeriv 1 (rectE a b m n A) p
        = A * (n * π / b : ℝ) * sinWave (m * π / a) (p 0) * cosWave (n * π / b) (p 1) := by
  rw [rectE, partialDeriv_zero_separated (differentiable_const_mul_sinWave _ _)
    (differentiable_sinWave _), partialDeriv_one_separated (differentiable_const_mul_sinWave _ _)
    (differentiable_sinWave _)]
  simp only [separated, deriv_const_mul_sinWave, deriv_sinWave]
  exact ⟨trivial, by ring⟩

private theorem partialDeriv_rectB (p : Cross) :
    partialDeriv 0 (rectB a b m n C) p
        = -(C * (m * π / a : ℝ) * sinWave (m * π / a) (p 0) * cosWave (n * π / b) (p 1))
      ∧ partialDeriv 1 (rectB a b m n C) p
        = -(C * (n * π / b : ℝ) * cosWave (m * π / a) (p 0) * sinWave (n * π / b) (p 1)) := by
  rw [rectB, partialDeriv_zero_separated (differentiable_const_mul_cosWave _ _)
    (differentiable_cosWave _), partialDeriv_one_separated (differentiable_const_mul_cosWave _ _)
    (differentiable_cosWave _)]
  simp only [separated, deriv_const_mul_cosWave, deriv_cosWave]
  exact ⟨by ring, by ring⟩

theorem crossLaplacian_rectE (p : Cross) :
    crossLaplacian (rectE a b m n A) p = -(rectGammaSq a b m n : ℂ) * rectE a b m n A p := by
  have h0 : partialDeriv 0 (rectE a b m n A)
      = separated (fun x => A * (m * π / a : ℝ) * cosWave (m * π / a) x) (sinWave (n * π / b)) :=
    funext fun q => (partialDeriv_rectE q).1
  have h1 : partialDeriv 1 (rectE a b m n A) = separated
      (fun x => A * (n * π / b : ℝ) * sinWave (m * π / a) x) (cosWave (n * π / b)) :=
    funext fun q => (partialDeriv_rectE q).2
  rw [crossLaplacian, h0, h1, partialDeriv_zero_separated (differentiable_const_mul_cosWave _ _)
    (differentiable_sinWave _), partialDeriv_one_separated (differentiable_const_mul_sinWave _ _)
    (differentiable_cosWave _)]
  simp only [rectE, separated, deriv_const_mul_cosWave, deriv_cosWave, rectGammaSq]
  push_cast
  ring

theorem crossLaplacian_rectB (p : Cross) :
    crossLaplacian (rectB a b m n C) p = -(rectGammaSq a b m n : ℂ) * rectB a b m n C p := by
  have h0 : partialDeriv 0 (rectB a b m n C) = separated
      (fun x => -(C * (m * π / a : ℝ)) * sinWave (m * π / a) x) (cosWave (n * π / b)) :=
    funext fun q => by rw [(partialDeriv_rectB q).1, separated]; ring
  have h1 : partialDeriv 1 (rectB a b m n C) = separated
      (fun x => -(C * (n * π / b : ℝ)) * cosWave (m * π / a) x) (sinWave (n * π / b)) :=
    funext fun q => by rw [(partialDeriv_rectB q).2, separated]; ring
  rw [crossLaplacian, h0, h1, partialDeriv_zero_separated (differentiable_const_mul_sinWave _ _)
    (differentiable_cosWave _), partialDeriv_one_separated (differentiable_const_mul_cosWave _ _)
    (differentiable_sinWave _)]
  simp only [rectB, separated, deriv_const_mul_sinWave, deriv_sinWave, rectGammaSq]
  push_cast
  ring

/-- **The modes of the rectangular guide** solve Maxwell's equations. -/
theorem isGuideAmplitude_rectangle (h : gammaSq k ω = rectGammaSq a b m n)
    (h0 : rectGammaSq a b m n ≠ 0) (p : Cross) :
    IsGuideAmplitude k ω (modeE k ω (rectE a b m n A) (rectB a b m n C))
      (modeB k ω (rectE a b m n A) (rectB a b m n C)) p := by
  refine isGuideAmplitude_mode contDiff_rectE.contDiffAt contDiff_rectB.contDiffAt
    (by rw [h]; exact_mod_cast h0) ?_ ?_
  · rw [crossLaplacian_rectE, h]
    ring
  · rw [crossLaplacian_rectB, h]
    ring

private theorem sinWave_wall (ha : a ≠ 0) (m : ℕ) {x : ℝ} (hx : x = 0 ∨ x = a) :
    sinWave (m * π / a) x = 0 := by
  rcases hx with rfl | rfl
  · simp [sinWave]
  · rw [sinWave, div_mul_cancel₀ _ ha, Real.sin_nat_mul_pi, ofReal_zero]

/-- **The conditions at the walls** `x = 0` and `x = a`. -/
theorem atWall_rectangle_x (ha : a ≠ 0) (hγ : gammaSq k ω ≠ 0) {p : Cross}
    (hp : p 0 = 0 ∨ p 0 = a) :
    AtWall ![1, 0] (modeE k ω (rectE a b m n A) (rectB a b m n C) p)
      (modeB k ω (rectE a b m n A) (rectB a b m n C) p) := by
  have s := sinWave_wall ha m hp
  refine (atWall_iff hγ ?_).2 ⟨by simp [rectE, separated, s], ?_⟩
  · simp [normalDeriv, (partialDeriv_rectE p).2, s]
  · simp [normalDeriv, (partialDeriv_rectB p).1, s]

/-- **The conditions at the walls** `y = 0` and `y = b`. -/
theorem atWall_rectangle_y (hb : b ≠ 0) (hγ : gammaSq k ω ≠ 0) {p : Cross}
    (hp : p 1 = 0 ∨ p 1 = b) :
    AtWall ![0, 1] (modeE k ω (rectE a b m n A) (rectB a b m n C) p)
      (modeB k ω (rectE a b m n A) (rectB a b m n C) p) := by
  have s := sinWave_wall hb n hp
  refine (atWall_iff hγ ?_).2 ⟨by simp [rectE, separated, s], ?_⟩
  · simp [normalDeriv, (partialDeriv_rectE p).1, s]
  · simp [normalDeriv, (partialDeriv_rectB p).2, s]

/-! ### The lowest mode -/

theorem rectGammaSq_one_zero (a b : ℝ) : rectGammaSq a b 1 0 = (π / a) ^ 2 := by
  simp [rectGammaSq]

/-- The electric field of the lowest mode, `E_y = iω (a/π) C sin(πx/a)`. -/
theorem modeE_lowest (ha : a ≠ 0) (h : gammaSq k ω = ((π / a) ^ 2 : ℝ)) (p : Cross) :
    modeE k ω 0 (rectB a b 1 0 C) p
      = ![0, I * ω * (a / π : ℝ) * C * sinWave (π / a) (p 0), 0] := by
  have h0 : ∀ i : Fin 2, partialDeriv i (0 : Cross → ℂ) p = 0 :=
    fun i => partialDeriv_const i (0 : ℂ) p
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha
  funext i
  fin_cases i
  · simp [modeE, h0, (partialDeriv_rectB p).2]
  · simp [modeE, h0, (partialDeriv_rectB p).1, h, cosWave]
    field_simp
  · rfl

/-- The magnetic field of the lowest mode, `B_x = -ik (a/π) C sin(πx/a)`,
`B_z = C cos(πx/a)`. -/
theorem modeB_lowest (ha : a ≠ 0) (h : gammaSq k ω = ((π / a) ^ 2 : ℝ)) (p : Cross) :
    modeB k ω 0 (rectB a b 1 0 C) p
      = ![-(I * k * (a / π : ℝ) * C * sinWave (π / a) (p 0)), 0, C * cosWave (π / a) (p 0)] := by
  have h0 : ∀ i : Fin 2, partialDeriv i (0 : Cross → ℂ) p = 0 :=
    fun i => partialDeriv_const i (0 : ℂ) p
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha
  rw [modeB_apply]
  funext i
  fin_cases i
  · simp [h0, (partialDeriv_rectB p).1, h, cosWave]
    field_simp
  · simp [h0, (partialDeriv_rectB p).2]
  · simp [rectB, separated, cosWave]

/-- **The lowest cutoff** of a guide with `b ≤ a` is `γ = π/a`. -/
theorem sq_le_rectGammaSq (ha : 0 < a) (hb : 0 < b) (hab : b ≤ a) (h : (m, n) ≠ (0, 0)) :
    (π / a) ^ 2 ≤ rectGammaSq a b m n := by
  have key : ∀ (c : ℝ), 0 < c → c ≤ a → ∀ l : ℕ, l ≠ 0 → (π / a) ^ 2 ≤ (l * π / c) ^ 2 := by
    intro c hc hca l hl
    have h1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hl
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact div_le_div₀ (by positivity) (le_mul_of_one_le_left Real.pi_pos.le h1) hc hca
  rw [rectGammaSq]
  by_cases hm : m = 0
  · have hn : n ≠ 0 := fun hn => h (by rw [hm, hn])
    exact (key b hb hab n hn).trans (le_add_of_nonneg_left (sq_nonneg _))
  · exact (key a ha le_rfl m hm).trans (le_add_of_nonneg_right (sq_nonneg _))

/-- For `b < a` only the mode `(1, 0)` has the lowest cutoff. -/
theorem rectGammaSq_eq_lowest_iff (ha : 0 < a) (hb : 0 < b) (hab : b < a) :
    rectGammaSq a b m n = (π / a) ^ 2 ↔ m = 1 ∧ n = 0 := by
  constructor
  · intro h
    have e : (m : ℝ) ^ 2 + (n * (a / b)) ^ 2 = 1 := by
      have hπ := Real.pi_ne_zero
      have := h
      rw [rectGammaSq] at this
      field_simp at this ⊢
      linear_combination this
    have hr : 1 < a / b := (one_lt_div hb).2 hab
    have hn : n = 0 := by
      by_contra hn
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      have h2 : 1 < n * (a / b) := hr.trans_le (le_mul_of_one_le_left (by positivity) h1)
      have h3 : 1 < (n * (a / b)) ^ 2 := one_lt_pow₀ h2 two_ne_zero
      linarith [sq_nonneg (m : ℝ)]
    refine ⟨?_, hn⟩
    rw [hn, Nat.cast_zero, zero_mul, zero_pow two_ne_zero, add_zero] at e
    exact_mod_cast (pow_eq_one_iff_of_nonneg (Nat.cast_nonneg m) two_ne_zero).1 e
  · rintro ⟨rfl, rfl⟩
    exact rectGammaSq_one_zero a b

/-! ### Energy -/

private theorem integral_integral_four {a b : ℝ} (c₁ c₂ c₃ c₄ : ℝ)
    {u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ : ℝ → ℝ}
    (hu₁ : Continuous u₁) (hu₂ : Continuous u₂) (hu₃ : Continuous u₃) (hu₄ : Continuous u₄)
    (hv₁ : Continuous v₁) (hv₂ : Continuous v₂) (hv₃ : Continuous v₃) (hv₄ : Continuous v₄) :
    ∫ x in (0 : ℝ)..a, ∫ y in (0 : ℝ)..b,
        (c₁ * (u₁ x * v₁ y) + c₂ * (u₂ x * v₂ y) + c₃ * (u₃ x * v₃ y) + c₄ * (u₄ x * v₄ y))
      = c₁ * ((∫ x in (0 : ℝ)..a, u₁ x) * ∫ y in (0 : ℝ)..b, v₁ y)
        + c₂ * ((∫ x in (0 : ℝ)..a, u₂ x) * ∫ y in (0 : ℝ)..b, v₂ y)
        + c₃ * ((∫ x in (0 : ℝ)..a, u₃ x) * ∫ y in (0 : ℝ)..b, v₃ y)
        + c₄ * ((∫ x in (0 : ℝ)..a, u₄ x) * ∫ y in (0 : ℝ)..b, v₄ y) := by
  have inner : ∀ x, ∫ y in (0 : ℝ)..b,
      (c₁ * (u₁ x * v₁ y) + c₂ * (u₂ x * v₂ y) + c₃ * (u₃ x * v₃ y) + c₄ * (u₄ x * v₄ y))
      = c₁ * (∫ y in (0 : ℝ)..b, v₁ y) * u₁ x + c₂ * (∫ y in (0 : ℝ)..b, v₂ y) * u₂ x
        + c₃ * (∫ y in (0 : ℝ)..b, v₃ y) * u₃ x + c₄ * (∫ y in (0 : ℝ)..b, v₄ y) * u₄ x := by
    intro x
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_add]
    · simp only [intervalIntegral.integral_const_mul]
      ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  simp only [inner]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul]
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- **The energy of a mode moves with the group velocity** `k/ω`: the mean energy flux through the
cross section is `k/ω` times the mean energy per length. -/
theorem integral_meanFlux_rectangle (ha : 0 < a) (hb : 0 < b) {k : ℝ} (hω : ω ≠ 0)
    (h : gammaSq k ω = rectGammaSq a b m n) (h0 : rectGammaSq a b m n ≠ 0) :
    ∫ x in (0 : ℝ)..a, ∫ y in (0 : ℝ)..b,
        meanFlux (modeE k ω (rectE a b m n A) (rectB a b m n C) ![x, y])
          (modeB k ω (rectE a b m n A) (rectB a b m n C) ![x, y]) 2
      = k / ω * ∫ x in (0 : ℝ)..a, ∫ y in (0 : ℝ)..b,
        meanEnergy (modeE k ω (rectE a b m n A) (rectB a b m n C) ![x, y])
          (modeB k ω (rectE a b m n A) (rectB a b m n C) ![x, y]) := by
  set α : ℝ := m * π / a with hα
  set β : ℝ := n * π / b with hβ
  set G : ℝ := (rectGammaSq a b m n)⁻¹ with hG
  -- the amplitudes of the transverse components
  set E₀ : ℂ := I * G * (k * A * α - ω * C * β) with hE₀
  set E₁ : ℂ := I * G * (k * A * β + ω * C * α) with hE₁
  set B₀ : ℂ := I * G * (-(k * C * α) - ω * A * β) with hB₀
  set B₁ : ℂ := I * G * (-(k * C * β) + ω * A * α) with hB₁
  have hIG : I / gammaSq k ω = I * G := by
    rw [h, hG, ofReal_inv, div_eq_mul_inv]
  have hE : ∀ x y : ℝ, modeE k ω (rectE a b m n A) (rectB a b m n C) ![x, y]
      = ![E₀ * (Real.cos (α * x) * Real.sin (β * y) : ℝ),
        E₁ * (Real.sin (α * x) * Real.cos (β * y) : ℝ),
        A * (Real.sin (α * x) * Real.sin (β * y) : ℝ)] := by
    intro x y
    simp only [modeE, hIG, (partialDeriv_rectE _).1, (partialDeriv_rectE _).2,
      (partialDeriv_rectB _).1, (partialDeriv_rectB _).2, ← hα, ← hβ]
    simp only [rectE, separated, sinWave, cosWave, ← hα, ← hβ, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    funext i
    fin_cases i <;> simp [hE₀, hE₁] <;> ring
  have hB : ∀ x y : ℝ, modeB k ω (rectE a b m n A) (rectB a b m n C) ![x, y]
      = ![B₀ * (Real.sin (α * x) * Real.cos (β * y) : ℝ),
        B₁ * (Real.cos (α * x) * Real.sin (β * y) : ℝ),
        C * (Real.cos (α * x) * Real.cos (β * y) : ℝ)] := by
    intro x y
    simp only [modeB_apply, hIG, (partialDeriv_rectE _).1, (partialDeriv_rectE _).2,
      (partialDeriv_rectB _).1, (partialDeriv_rectB _).2, ← hα, ← hβ]
    simp only [rectB, separated, sinWave, cosWave, ← hα, ← hβ, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    funext i
    fin_cases i <;> simp [hB₀, hB₁] <;> ring
  have flux : ∀ x y : ℝ, meanFlux (modeE k ω (rectE a b m n A) (rectB a b m n C) ![x, y])
        (modeB k ω (rectE a b m n A) (rectB a b m n C) ![x, y]) 2
      = (E₀ * star B₁).re / 2 * (Real.cos (α * x) ^ 2 * Real.sin (β * y) ^ 2)
        + -(E₁ * star B₀).re / 2 * (Real.sin (α * x) ^ 2 * Real.cos (β * y) ^ 2)
        + 0 * (0 * 0) + 0 * (0 * 0) := by
    intro x y
    rw [hE, hB]
    simp only [meanFlux, cross_apply, Pi.star_apply, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_mul', RCLike.star_def, conj_ofReal, mul_re, mul_im, sub_re,
      ofReal_re, ofReal_im]
    ring
  have energy : ∀ x y : ℝ, meanEnergy (modeE k ω (rectE a b m n A) (rectB a b m n C) ![x, y])
        (modeB k ω (rectE a b m n A) (rectB a b m n C) ![x, y])
      = (normSq E₀ + normSq B₁) / 4 * (Real.cos (α * x) ^ 2 * Real.sin (β * y) ^ 2)
        + (normSq E₁ + normSq B₀) / 4 * (Real.sin (α * x) ^ 2 * Real.cos (β * y) ^ 2)
        + normSq A / 4 * (Real.sin (α * x) ^ 2 * Real.sin (β * y) ^ 2)
        + normSq C / 4 * (Real.cos (α * x) ^ 2 * Real.cos (β * y) ^ 2) := by
    intro x y
    rw [hE, hB]
    simp only [meanEnergy, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_mul, normSq_ofReal]
    ring
  simp only [flux, energy]
  rw [integral_integral_four _ _ _ _ (by fun_prop) (by fun_prop) continuous_const
      continuous_const (by fun_prop) (by fun_prop) continuous_const continuous_const,
    integral_integral_four _ _ _ _ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)]
  simp only [hα, hβ, integral_sin_sq_eq_ite ha, integral_sin_sq_eq_ite hb,
    integral_cos_sq_eq_ite ha, integral_cos_sq_eq_ite hb, intervalIntegral.integral_zero,
    mul_zero, add_zero]
  have hGγ : G * (α ^ 2 + β ^ 2) = 1 := by
    rw [hG, hα, hβ]
    exact inv_mul_cancel₀ h0
  have hk : k ^ 2 = ω ^ 2 - (α ^ 2 + β ^ 2) := by
    have e : ω ^ 2 - k ^ 2 = rectGammaSq a b m n := by
      rw [gammaSq] at h
      exact_mod_cast h
    rw [rectGammaSq, ← hα, ← hβ] at e
    linear_combination -e
  have hα0 : m = 0 → α = 0 := fun hm => by simp [hα, hm]
  have hβ0 : n = 0 → β = 0 := fun hn => by simp [hβ, hn]
  obtain ⟨A₁, A₂⟩ := A
  obtain ⟨C₁, C₂⟩ := C
  have p₀ : (E₀ * star B₁).re = G ^ 2 * ((k * A₁ * α - ω * C₁ * β) * (-(k * C₁ * β) + ω * A₁ * α)
      + (k * A₂ * α - ω * C₂ * β) * (-(k * C₂ * β) + ω * A₂ * α)) := by
    simp [hE₀, hB₁, mul_re, mul_im]
    ring
  have p₁ : (E₁ * star B₀).re = G ^ 2 * ((k * A₁ * β + ω * C₁ * α) * (-(k * C₁ * α) - ω * A₁ * β)
      + (k * A₂ * β + ω * C₂ * α) * (-(k * C₂ * α) - ω * A₂ * β)) := by
    simp [hE₁, hB₀, mul_re, mul_im]
    ring
  have q₀ : normSq E₀ = G ^ 2 * ((k * A₁ * α - ω * C₁ * β) ^ 2
      + (k * A₂ * α - ω * C₂ * β) ^ 2) := by
    simp [hE₀, normSq_apply, mul_re, mul_im]
    ring
  have q₁ : normSq E₁ = G ^ 2 * ((k * A₁ * β + ω * C₁ * α) ^ 2
      + (k * A₂ * β + ω * C₂ * α) ^ 2) := by
    simp [hE₁, normSq_apply, mul_re, mul_im]
    ring
  have r₀ : normSq B₀ = G ^ 2 * ((-(k * C₁ * α) - ω * A₁ * β) ^ 2
      + (-(k * C₂ * α) - ω * A₂ * β) ^ 2) := by
    simp [hB₀, normSq_apply, mul_re, mul_im]
    ring
  have r₁ : normSq B₁ = G ^ 2 * ((-(k * C₁ * β) + ω * A₁ * α) ^ 2
      + (-(k * C₂ * β) + ω * A₂ * α) ^ 2) := by
    simp [hB₁, normSq_apply, mul_re, mul_im]
    ring
  have nA : normSq (⟨A₁, A₂⟩ : ℂ) = A₁ ^ 2 + A₂ ^ 2 := by
    rw [normSq_mk]
    ring
  have nC : normSq (⟨C₁, C₂⟩ : ℂ) = C₁ ^ 2 + C₂ ^ 2 := by
    rw [normSq_mk]
    ring
  rw [p₀, p₁, q₀, q₁, r₀, r₁, nA, nC, div_mul_eq_mul_div k, eq_div_iff hω]
  by_cases hm : m = 0
  · have hn : n ≠ 0 := fun hn => h0 (by simp [rectGammaSq, hm, hn])
    simp only [hm, hn, ↓reduceIte, hα0 hm, mul_zero, zero_mul, add_zero]
    rw [hα0 hm] at hGγ hk
    have e : G * β ^ 2 = 1 := by linear_combination hGγ
    have e' : k ^ 2 = ω ^ 2 - β ^ 2 := by linear_combination hk
    linear_combination (a * b * k * (C₁ ^ 2 + C₂ ^ 2) / 8)
      * ((G * β ^ 2 + 1) * e - G ^ 2 * β ^ 2 * e')
  · by_cases hn : n = 0
    · simp only [hm, hn, ↓reduceIte, hβ0 hn, mul_zero, add_zero]
      rw [hβ0 hn] at hGγ hk
      have e : G * α ^ 2 = 1 := by linear_combination hGγ
      have e' : k ^ 2 = ω ^ 2 - α ^ 2 := by linear_combination hk
      linear_combination (a * b * k * (C₁ ^ 2 + C₂ ^ 2) / 8)
        * ((G * α ^ 2 + 1) * e - G ^ 2 * α ^ 2 * e')
    · simp only [hm, hn, ↓reduceIte]
      linear_combination (a * b * k * (A₁ ^ 2 + A₂ ^ 2 + C₁ ^ 2 + C₂ ^ 2) / 16)
        * ((G * (α ^ 2 + β ^ 2) + 1) * hGγ - G ^ 2 * (α ^ 2 + β ^ 2) * hk)

end PhysicsMath.Electromagnetism.GuidedWaves

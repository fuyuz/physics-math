module

public import PhysicsMath.Electromagnetism.GuidedWaves.Rectangle

/-!
# The rectangular cavity

In the box `(0, a) × (0, b) × (0, d)` with perfectly conducting walls two waves of the rectangular
guide with the wave numbers `±pπ/d` form a standing wave
`E = e(x, y, z) e^{-iωt}`, `B = b(x, y, z) e^{-iωt}` with `E_z = f(x, y) cos kz`,
`B_z = g(x, y) sin kz`, and

`ω² = π²(m²/a² + n²/b² + p²/d²)`.

A nonzero field needs at most one of `m, n, p` to vanish, so the lowest frequency belongs to the
two longest sides. The mean energies of the electric and of the magnetic field are equal.

## Physical assumptions
Those of `Tube.lean`; the walls at `z = 0` and `z = d` are perfectly conducting as well.

## Main definitions
- `cavityE a b d m n p A C`, `cavityB a b d m n p A C`: the amplitudes of the standing wave

## Main results
- `maxwellAt_cavity`: Maxwell's equations
- `cavityE_wall_x`, `..._y`, `..._z`: the conditions at the six walls
- `sq_frequency_cavity`, `le_sq_frequency_cavity`: the frequencies and the lowest one
- `integral_normSq_cavity`: equipartition of the mean energy

Not covered: that there are no other modes of the box; losses in the walls.

## References
- J. D. Jackson, *Classical Electrodynamics*, §8.7
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski PhysicsMath.Optics.Interfaces
open scoped Real

namespace PhysicsMath.Electromagnetism.GuidedWaves

/-- Maxwell's equations in a medium are linear. -/
theorem maxwellAt_add {M : Medium} {E₁ B₁ E₂ B₂ : VectorField ℂ} {x : FourVector}
    (h₁ : MaxwellAt M E₁ B₁ x) (h₂ : MaxwellAt M E₂ B₂ x) (dE₁ : DifferentiableAt ℝ E₁ x)
    (dB₁ : DifferentiableAt ℝ B₁ x) (dE₂ : DifferentiableAt ℝ E₂ x)
    (dB₂ : DifferentiableAt ℝ B₂ x) : MaxwellAt M (E₁ + E₂) (B₁ + B₂) x := by
  have pd : ∀ {F G : VectorField ℂ}, DifferentiableAt ℝ F x → DifferentiableAt ℝ G x →
      ∀ (μ : Fin 4) (i : Fin 3), partialDeriv μ (fun y => (F + G) y i) x
        = partialDeriv μ (fun y => F y i) x + partialDeriv μ (fun y => G y i) x :=
    fun dF dG μ i => partialDeriv_add (differentiableAt_pi.1 dF i) (differentiableAt_pi.1 dG i)
  have dv : ∀ {F G : VectorField ℂ}, DifferentiableAt ℝ F x → DifferentiableAt ℝ G x →
      spatialDiv (F + G) x = spatialDiv F x + spatialDiv G x := by
    intro F G dF dG
    simp only [spatialDiv, pd dF dG, Finset.sum_add_distrib]
  have cl : ∀ {F G : VectorField ℂ}, DifferentiableAt ℝ F x → DifferentiableAt ℝ G x →
      ∀ i, spatialCurl (F + G) x i = spatialCurl F x i + spatialCurl G x i := by
    intro F G dF dG i
    fin_cases i <;> simp only [spatialCurl, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, pd dF dG] <;> abel
  refine ⟨?_, fun i => ?_, ?_, fun i => ?_⟩
  · rw [dv dE₁ dE₂, smul_add, h₁.gauss, h₂.gauss, add_zero]
  · rw [cl dB₁ dB₂, pd dE₁ dE₂, smul_add, smul_add, h₁.ampere i, h₂.ampere i]
  · rw [dv dB₁ dB₂, h₁.gauss_magnetism, h₂.gauss_magnetism, add_zero]
  · rw [cl dE₁ dE₂, pd dB₁ dB₂, h₁.faraday i, h₂.faraday i, neg_add]

variable (a b d : ℝ) (m n p : ℕ) (A C : ℂ)

/-- The amplitude of the electric field of the standing wave with `k = pπ/d` and
`G = 1/γ²`. -/
noncomputable def cavityE (ω : ℝ) (q : Cross) (z : ℝ) : Fin 3 → ℂ :=
  let k : ℝ := p * π / d
  let G : ℂ := ((rectGammaSq a b m n)⁻¹ : ℝ)
  ![-(G * (k * partialDeriv 0 (rectE a b m n A) q - I * ω * partialDeriv 1 (rectB a b m n C) q))
      * sinWave k z,
    -(G * (k * partialDeriv 1 (rectE a b m n A) q + I * ω * partialDeriv 0 (rectB a b m n C) q))
      * sinWave k z,
    rectE a b m n A q * cosWave k z]

/-- The amplitude of the magnetic field of the standing wave. -/
noncomputable def cavityB (ω : ℝ) (q : Cross) (z : ℝ) : Fin 3 → ℂ :=
  let k : ℝ := p * π / d
  let G : ℂ := ((rectGammaSq a b m n)⁻¹ : ℝ)
  ![G * (k * partialDeriv 0 (rectB a b m n C) q - I * ω * partialDeriv 1 (rectE a b m n A) q)
      * cosWave k z,
    G * (k * partialDeriv 1 (rectB a b m n C) q + I * ω * partialDeriv 0 (rectE a b m n A) q)
      * cosWave k z,
    rectB a b m n C q * sinWave k z]

/-- The field `a(x, y, z) e^{-iωt}`. -/
noncomputable def standingWave (ω : ℝ) (F : Cross → ℝ → Fin 3 → ℂ) : VectorField ℂ :=
  fun x i => F (crossSection x) (x 3) i * exp (-(I * ω * x 0))

variable {a b d m n p A C} {ω : ℝ}

private theorem phase_split (k : ℂ) (x : FourVector) :
    phase ![0, 0, k] ω x = exp (I * k * x 3) * exp (-(I * ω * x 0)) := by
  rw [phase, phaseExponent_apply, ← exp_add]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  ring

private theorem exp_split (k z : ℝ) :
    exp (I * k * z) = cosWave k z + sinWave k z * I
      ∧ exp (I * (-k : ℝ) * z) = cosWave k z - sinWave k z * I := by
  constructor
  · rw [show I * (k : ℂ) * z = (k * z : ℝ) * I by push_cast; ring, exp_mul_I, cosWave, sinWave,
      ofReal_cos, ofReal_sin]
  · rw [show I * ((-k : ℝ) : ℂ) * z = (-(k * z) : ℝ) * I by push_cast; ring, exp_mul_I, cosWave,
      sinWave, ofReal_neg, cos_neg, sin_neg, ofReal_cos, ofReal_sin]
    ring

private theorem partialDeriv_rect_neg (q : Cross) (i : Fin 2) :
    partialDeriv i (rectB a b m n (-C)) q = -partialDeriv i (rectB a b m n C) q := by
  have h : rectB a b m n (-C) = fun q => -rectB a b m n C q := by
    funext q
    simp only [rectB, separated, neg_mul]
  rw [h, partialDeriv_neg]

private theorem partialDeriv_rect_div (q : Cross) (i : Fin 2) (c : ℂ) :
    partialDeriv i (rectE a b m n (A / c)) q = partialDeriv i (rectE a b m n A) q / c
      ∧ partialDeriv i (rectB a b m n (C / c)) q = partialDeriv i (rectB a b m n C) q / c := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, (partialDeriv_rectE q).1, (partialDeriv_rectE q).2,
      (partialDeriv_rectB q).1, (partialDeriv_rectB q).2] <;> constructor <;> ring

/-- The standing wave is the sum of two waves of the guide with the wave numbers `±k`. -/
private theorem standingWave_eq
    (h : gammaSq (p * π / d : ℝ) ω = rectGammaSq a b m n) :
    standingWave ω (cavityE a b d m n p A C ω)
        = guideWave (p * π / d : ℝ) ω (modeE (p * π / d : ℝ) ω (rectE a b m n (A / 2))
            (rectB a b m n (C / (2 * I))))
          + guideWave (-(p * π / d) : ℝ) ω (modeE (-(p * π / d) : ℝ) ω (rectE a b m n (A / 2))
            (rectB a b m n (-(C / (2 * I))))) ∧
      standingWave ω (cavityB a b d m n p A C ω)
        = guideWave (p * π / d : ℝ) ω (modeB (p * π / d : ℝ) ω (rectE a b m n (A / 2))
            (rectB a b m n (C / (2 * I))))
          + guideWave (-(p * π / d) : ℝ) ω (modeB (-(p * π / d) : ℝ) ω (rectE a b m n (A / 2))
            (rectB a b m n (-(C / (2 * I))))) := by
  have h' : gammaSq (-(p * π / d) : ℝ) ω = rectGammaSq a b m n := by
    rw [← h, gammaSq, gammaSq, ofReal_neg, neg_sq]
  have hf : ∀ q, rectE a b m n (A / 2) q = rectE a b m n A q / 2 := fun q => by
    simp only [rectE, separated]
    ring
  have hg : ∀ (c : ℂ) q, rectB a b m n (C / c) q = rectB a b m n C q / c := fun c q => by
    simp only [rectB, separated]
    ring
  have hg' : ∀ (c : ℂ) q, rectB a b m n (-(C / c)) q = -(rectB a b m n C q / c) := fun c q => by
    simp only [rectB, separated]
    ring
  have dg : ∀ q i, partialDeriv i (rectB a b m n (-(C / (2 * I)))) q
      = -(partialDeriv i (rectB a b m n C) q / (2 * I)) := fun q i => by
    rw [partialDeriv_rect_neg, (partialDeriv_rect_div (A := A) q i (2 * I)).2]
  constructor <;> funext x i <;>
    simp only [standingWave, Pi.add_apply, guideWave, phase_split] <;>
    rw [(exp_split (p * π / d) (x 3)).1, (exp_split (p * π / d) (x 3)).2] <;>
    fin_cases i <;>
    simp only [modeE, modeB_apply, h, h'] <;>
    simp only [cavityE, cavityB, hf, hg, hg', dg,
      (partialDeriv_rect_div (C := C) _ _ (2 : ℂ)).1,
      (partialDeriv_rect_div (A := A) _ _ (2 * I)).2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_inv, ofReal_neg] <;>
    field_simp <;> ring_nf <;> simp only [I_sq] <;> ring

/-- **The standing wave solves Maxwell's equations** if `ω² = γ² + k²`, `k = pπ/d`. -/
theorem maxwellAt_cavity (hγ : rectGammaSq a b m n ≠ 0)
    (h : ω ^ 2 = rectGammaSq a b m n + (p * π / d) ^ 2) (x : FourVector) :
    MaxwellAt vacuum (standingWave ω (cavityE a b d m n p A C ω))
      (standingWave ω (cavityB a b d m n p A C ω)) x := by
  have hk : gammaSq (p * π / d : ℝ) ω = rectGammaSq a b m n := by
    rw [gammaSq, ← ofReal_pow, ← ofReal_pow, ← ofReal_sub, h, add_sub_cancel_right]
  have hk' : gammaSq (-(p * π / d) : ℝ) ω = rectGammaSq a b m n := by
    rw [← hk, gammaSq, gammaSq, ofReal_neg, neg_sq]
  have wave : ∀ (k : ℝ), gammaSq k ω = rectGammaSq a b m n → ∀ c c' : ℂ,
      let E := modeE k ω (rectE a b m n c) (rectB a b m n c')
      let B := modeB k ω (rectE a b m n c) (rectB a b m n c')
      MaxwellAt vacuum (guideWave k ω E) (guideWave k ω B) x
        ∧ DifferentiableAt ℝ (guideWave k ω E) x ∧ DifferentiableAt ℝ (guideWave k ω B) x := by
    intro k hk c c' E B
    have dE : ∀ i, DifferentiableAt ℝ (fun q => E q i) (crossSection x) :=
      differentiableAt_modeE contDiff_rectE.contDiffAt contDiff_rectB.contDiffAt
    have dB : ∀ i, DifferentiableAt ℝ (fun q => B q i) (crossSection x) :=
      differentiableAt_modeB contDiff_rectE.contDiffAt contDiff_rectB.contDiffAt
    exact ⟨(maxwellAt_guideWave_iff dE dB).2 (isGuideAmplitude_rectangle hk hγ _),
      differentiableAt_guideWave dE, differentiableAt_guideWave dB⟩
  obtain ⟨h₁, d₁, e₁⟩ := wave _ hk (A / 2) (C / (2 * I))
  obtain ⟨h₂, d₂, e₂⟩ := wave _ hk' (A / 2) (-(C / (2 * I)))
  rw [(standingWave_eq hk).1, (standingWave_eq hk).2]
  exact maxwellAt_add h₁ h₂ d₁ e₁ d₂ e₂

/-! ### The walls -/

/-- At the walls `x = 0` and `x = a`: `E_y = E_z = 0` and `B_x = 0`. -/
theorem cavityE_wall_x (ha : a ≠ 0) {q : Cross} (hq : q 0 = 0 ∨ q 0 = a) (z : ℝ) :
    cavityE a b d m n p A C ω q z 1 = 0 ∧ cavityE a b d m n p A C ω q z 2 = 0
      ∧ cavityB a b d m n p A C ω q z 0 = 0 := by
  have s := sinWave_wall ha m hq
  refine ⟨?_, ?_, ?_⟩
  · simp [cavityE, (partialDeriv_rectE q).2, (partialDeriv_rectB q).1, s]
  · simp [cavityE, rectE, separated, s]
  · simp [cavityB, (partialDeriv_rectE q).2, (partialDeriv_rectB q).1, s]

/-- At the walls `y = 0` and `y = b`: `E_x = E_z = 0` and `B_y = 0`. -/
theorem cavityE_wall_y (hb : b ≠ 0) {q : Cross} (hq : q 1 = 0 ∨ q 1 = b) (z : ℝ) :
    cavityE a b d m n p A C ω q z 0 = 0 ∧ cavityE a b d m n p A C ω q z 2 = 0
      ∧ cavityB a b d m n p A C ω q z 1 = 0 := by
  have s := sinWave_wall hb n hq
  refine ⟨?_, ?_, ?_⟩
  · simp [cavityE, (partialDeriv_rectE q).1, (partialDeriv_rectB q).2, s]
  · simp [cavityE, rectE, separated, s]
  · simp [cavityB, (partialDeriv_rectE q).1, (partialDeriv_rectB q).2, s]

/-- At the walls `z = 0` and `z = d`: `E_x = E_y = 0` and `B_z = 0`. -/
theorem cavityE_wall_z (hd : d ≠ 0) (q : Cross) {z : ℝ} (hz : z = 0 ∨ z = d) :
    cavityE a b d m n p A C ω q z 0 = 0 ∧ cavityE a b d m n p A C ω q z 1 = 0
      ∧ cavityB a b d m n p A C ω q z 2 = 0 := by
  have s := sinWave_wall hd p hz
  refine ⟨?_, ?_, ?_⟩ <;> simp [cavityE, cavityB, s]

/-! ### The frequencies -/

/-- **The frequencies of the box**: `ω² = π²(m²/a² + n²/b² + p²/d²)`. -/
theorem sq_frequency_cavity :
    rectGammaSq a b m n + (p * π / d) ^ 2
      = π ^ 2 * ((m / a) ^ 2 + (n / b) ^ 2 + (p / d) ^ 2) := by
  rw [rectGammaSq]
  ring

/-- **The lowest frequency**: if at most one of `m, n, p` vanishes, `ω²` is at least the value of
one of the modes `(1, 1, 0)`, `(1, 0, 1)`, `(0, 1, 1)`. -/
theorem le_sq_frequency_cavity (h₁ : (m, n) ≠ (0, 0)) (h₂ : (m, p) ≠ (0, 0))
    (h₃ : (n, p) ≠ (0, 0)) :
    π ^ 2 * min (a⁻¹ ^ 2 + b⁻¹ ^ 2) (min (a⁻¹ ^ 2 + d⁻¹ ^ 2) (b⁻¹ ^ 2 + d⁻¹ ^ 2))
      ≤ π ^ 2 * ((m / a) ^ 2 + (n / b) ^ 2 + (p / d) ^ 2) := by
  have key : ∀ (l : ℕ) (c : ℝ), l ≠ 0 → c⁻¹ ^ 2 ≤ (l / c) ^ 2 := by
    intro l c hl
    have h1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hl
    rw [div_eq_mul_inv, mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h1)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  by_cases hm : m = 0
  · have hn : n ≠ 0 := fun hn => h₁ (by rw [hm, hn])
    have hp : p ≠ 0 := fun hp => h₂ (by rw [hm, hp])
    refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    linarith [key n b hn, key p d hp, sq_nonneg ((m : ℝ) / a)]
  by_cases hn : n = 0
  · have hp : p ≠ 0 := fun hp => h₃ (by rw [hn, hp])
    refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    linarith [key m a hm, key p d hp, sq_nonneg ((n : ℝ) / b)]
  · refine (min_le_left _ _).trans ?_
    linarith [key m a hm, key n b hn, sq_nonneg ((p : ℝ) / d)]

/-! ### Equipartition -/

private theorem integral_three_terms {a b d : ℝ} (c₁ c₂ c₃ : ℝ) {u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃ : ℝ → ℝ}
    (hu₁ : Continuous u₁) (hu₂ : Continuous u₂) (hu₃ : Continuous u₃) (hv₁ : Continuous v₁)
    (hv₂ : Continuous v₂) (hv₃ : Continuous v₃) (hw₁ : Continuous w₁) (hw₂ : Continuous w₂)
    (hw₃ : Continuous w₃) :
    ∫ x in (0 : ℝ)..a, ∫ y in (0 : ℝ)..b, ∫ z in (0 : ℝ)..d,
        (c₁ * (u₁ x * v₁ y * w₁ z) + c₂ * (u₂ x * v₂ y * w₂ z) + c₃ * (u₃ x * v₃ y * w₃ z))
      = c₁ * ((∫ x in (0 : ℝ)..a, u₁ x) * (∫ y in (0 : ℝ)..b, v₁ y)
          * ∫ z in (0 : ℝ)..d, w₁ z)
        + c₂ * ((∫ x in (0 : ℝ)..a, u₂ x) * (∫ y in (0 : ℝ)..b, v₂ y)
          * ∫ z in (0 : ℝ)..d, w₂ z)
        + c₃ * ((∫ x in (0 : ℝ)..a, u₃ x) * (∫ y in (0 : ℝ)..b, v₃ y)
          * ∫ z in (0 : ℝ)..d, w₃ z) := by
  have three : ∀ {l : ℝ} (s₁ s₂ s₃ : ℝ) (f₁ f₂ f₃ : ℝ → ℝ), Continuous f₁ → Continuous f₂ →
      Continuous f₃ → ∫ t in (0 : ℝ)..l, (s₁ * f₁ t + s₂ * f₂ t + s₃ * f₃ t)
        = s₁ * (∫ t in (0 : ℝ)..l, f₁ t) + s₂ * (∫ t in (0 : ℝ)..l, f₂ t)
          + s₃ * ∫ t in (0 : ℝ)..l, f₃ t := by
    intro l s₁ s₂ s₃ f₁ f₂ f₃ h₁ h₂ h₃
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
    · simp only [intervalIntegral.integral_const_mul]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have inner : ∀ x y, ∫ z in (0 : ℝ)..d,
      (c₁ * (u₁ x * v₁ y * w₁ z) + c₂ * (u₂ x * v₂ y * w₂ z) + c₃ * (u₃ x * v₃ y * w₃ z))
      = (c₁ * u₁ x * ∫ z in (0 : ℝ)..d, w₁ z) * v₁ y
        + (c₂ * u₂ x * ∫ z in (0 : ℝ)..d, w₂ z) * v₂ y
        + (c₃ * u₃ x * ∫ z in (0 : ℝ)..d, w₃ z) * v₃ y := by
    intro x y
    have e : ∀ z, c₁ * (u₁ x * v₁ y * w₁ z) + c₂ * (u₂ x * v₂ y * w₂ z)
        + c₃ * (u₃ x * v₃ y * w₃ z)
        = (c₁ * u₁ x * v₁ y) * w₁ z + (c₂ * u₂ x * v₂ y) * w₂ z
          + (c₃ * u₃ x * v₃ y) * w₃ z := fun z => by ring
    simp only [e]
    rw [three _ _ _ _ _ _ hw₁ hw₂ hw₃]
    ring
  have middle : ∀ x, ∫ y in (0 : ℝ)..b,
      ((c₁ * u₁ x * ∫ z in (0 : ℝ)..d, w₁ z) * v₁ y
        + (c₂ * u₂ x * ∫ z in (0 : ℝ)..d, w₂ z) * v₂ y
        + (c₃ * u₃ x * ∫ z in (0 : ℝ)..d, w₃ z) * v₃ y)
      = (c₁ * (∫ y in (0 : ℝ)..b, v₁ y) * ∫ z in (0 : ℝ)..d, w₁ z) * u₁ x
        + (c₂ * (∫ y in (0 : ℝ)..b, v₂ y) * ∫ z in (0 : ℝ)..d, w₂ z) * u₂ x
        + (c₃ * (∫ y in (0 : ℝ)..b, v₃ y) * ∫ z in (0 : ℝ)..d, w₃ z) * u₃ x := by
    intro x
    rw [three _ _ _ _ _ _ hv₁ hv₂ hv₃]
    ring
  simp only [inner, middle]
  rw [three _ _ _ _ _ _ hu₁ hu₂ hu₃]
  ring

/-- **Equipartition**: the integrals over the box of `|e|²` and of `|b|²` are equal, so the mean
energies of the electric and of the magnetic field are equal. -/
theorem integral_normSq_cavity (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hγ : rectGammaSq a b m n ≠ 0) (h : ω ^ 2 = rectGammaSq a b m n + (p * π / d) ^ 2) :
    ∫ x in (0 : ℝ)..a, ∫ y in (0 : ℝ)..b, ∫ z in (0 : ℝ)..d,
        ∑ i, normSq (cavityE a b d m n p A C ω ![x, y] z i)
      = ∫ x in (0 : ℝ)..a, ∫ y in (0 : ℝ)..b, ∫ z in (0 : ℝ)..d,
        ∑ i, normSq (cavityB a b d m n p A C ω ![x, y] z i) := by
  set α : ℝ := m * π / a with hα
  set β : ℝ := n * π / b with hβ
  set k : ℝ := p * π / d with hk
  set G : ℝ := (rectGammaSq a b m n)⁻¹ with hG
  obtain ⟨A₁, A₂⟩ := A
  obtain ⟨C₁, C₂⟩ := C
  have nq : ∀ (c : ℂ) (u v w : ℝ),
      normSq (c * ((u : ℂ) * v * w)) = normSq c * (u ^ 2 * v ^ 2 * w ^ 2) := by
    intro c u v w
    simp only [map_mul, normSq_ofReal]
    ring
  have nA : ∀ s t : ℝ, normSq (⟨s, t⟩ : ℂ) = s ^ 2 + t ^ 2 := fun s t => by
    rw [normSq_mk]
    ring
  have nH : ∀ (c₁ c₂ : ℂ) (l₁ l₂ : ℝ),
      normSq ((G : ℂ) * ((l₁ : ℂ) * c₁ + I * (l₂ : ℂ) * c₂))
        = G ^ 2 * ((l₁ * c₁.re - l₂ * c₂.im) ^ 2 + (l₁ * c₁.im + l₂ * c₂.re) ^ 2) := by
    intro c₁ c₂ l₁ l₂
    simp [normSq_apply, mul_re, mul_im]
    ring
  set A : ℂ := ⟨A₁, A₂⟩ with hA
  set C : ℂ := ⟨C₁, C₂⟩ with hC
  have hE : ∀ x y z : ℝ, cavityE a b d m n p A C ω ![x, y] z
      = ![((G : ℂ) * (((-(k * α) : ℝ) : ℂ) * A + I * ((-(ω * β) : ℝ) : ℂ) * C))
          * ((Real.cos (α * x) : ℂ) * Real.sin (β * y) * Real.sin (k * z)),
        ((G : ℂ) * (((-(k * β) : ℝ) : ℂ) * A + I * ((ω * α : ℝ) : ℂ) * C))
          * ((Real.sin (α * x) : ℂ) * Real.cos (β * y) * Real.sin (k * z)),
        A * ((Real.sin (α * x) : ℂ) * Real.sin (β * y) * Real.cos (k * z))] := by
    intro x y z
    simp only [cavityE, (partialDeriv_rectE _).1, (partialDeriv_rectE _).2,
      (partialDeriv_rectB _).1, (partialDeriv_rectB _).2, ← hα, ← hβ, ← hk, ← hG]
    simp only [rectE, separated, sinWave, cosWave, ← hα, ← hβ, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    funext i
    fin_cases i <;> simp <;> ring
  have hB : ∀ x y z : ℝ, cavityB a b d m n p A C ω ![x, y] z
      = ![((G : ℂ) * (((-(k * α) : ℝ) : ℂ) * C + I * ((-(ω * β) : ℝ) : ℂ) * A))
          * ((Real.sin (α * x) : ℂ) * Real.cos (β * y) * Real.cos (k * z)),
        ((G : ℂ) * (((-(k * β) : ℝ) : ℂ) * C + I * ((ω * α : ℝ) : ℂ) * A))
          * ((Real.cos (α * x) : ℂ) * Real.sin (β * y) * Real.cos (k * z)),
        C * ((Real.cos (α * x) : ℂ) * Real.cos (β * y) * Real.sin (k * z))] := by
    intro x y z
    simp only [cavityB, (partialDeriv_rectE _).1, (partialDeriv_rectE _).2,
      (partialDeriv_rectB _).1, (partialDeriv_rectB _).2, ← hα, ← hβ, ← hk, ← hG]
    simp only [rectB, separated, sinWave, cosWave, ← hα, ← hβ, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    funext i
    fin_cases i <;> simp <;> ring
  have eE : ∀ x y z : ℝ, ∑ i, normSq (cavityE a b d m n p A C ω ![x, y] z i)
      = G ^ 2 * ((k * A₁ * α - ω * C₂ * β) ^ 2 + (k * A₂ * α + ω * C₁ * β) ^ 2)
          * (Real.cos (α * x) ^ 2 * Real.sin (β * y) ^ 2 * Real.sin (k * z) ^ 2)
        + G ^ 2 * ((k * A₁ * β + ω * C₂ * α) ^ 2 + (k * A₂ * β - ω * C₁ * α) ^ 2)
          * (Real.sin (α * x) ^ 2 * Real.cos (β * y) ^ 2 * Real.sin (k * z) ^ 2)
        + (A₁ ^ 2 + A₂ ^ 2)
          * (Real.sin (α * x) ^ 2 * Real.sin (β * y) ^ 2 * Real.cos (k * z) ^ 2) := by
    intro x y z
    rw [hE]
    simp only [Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      nq, nH]
    rw [show normSq A = A₁ ^ 2 + A₂ ^ 2 from nA _ _]
    simp only [hA, hC]
    ring
  have eB : ∀ x y z : ℝ, ∑ i, normSq (cavityB a b d m n p A C ω ![x, y] z i)
      = G ^ 2 * ((k * C₁ * α - ω * A₂ * β) ^ 2 + (k * C₂ * α + ω * A₁ * β) ^ 2)
          * (Real.sin (α * x) ^ 2 * Real.cos (β * y) ^ 2 * Real.cos (k * z) ^ 2)
        + G ^ 2 * ((k * C₁ * β + ω * A₂ * α) ^ 2 + (k * C₂ * β - ω * A₁ * α) ^ 2)
          * (Real.cos (α * x) ^ 2 * Real.sin (β * y) ^ 2 * Real.cos (k * z) ^ 2)
        + (C₁ ^ 2 + C₂ ^ 2)
          * (Real.cos (α * x) ^ 2 * Real.cos (β * y) ^ 2 * Real.sin (k * z) ^ 2) := by
    intro x y z
    rw [hB]
    simp only [Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      nq, nH]
    rw [show normSq C = C₁ ^ 2 + C₂ ^ 2 from nA _ _]
    simp only [hA, hC]
    ring
  simp only [eE, eB]
  rw [integral_three_terms, integral_three_terms]
  rotate_left
  iterate 18 fun_prop
  have hGγ : G * (α ^ 2 + β ^ 2) = 1 := by
    rw [hG, hα, hβ]
    exact inv_mul_cancel₀ hγ
  have hω : ω ^ 2 = α ^ 2 + β ^ 2 + k ^ 2 := by
    rw [h, rectGammaSq]
  simp only [hα, hβ, hk, integral_sin_sq_eq_ite ha, integral_sin_sq_eq_ite hb,
    integral_cos_sq_eq_ite ha, integral_cos_sq_eq_ite hb, integral_sin_sq_eq_ite hd,
    integral_cos_sq_eq_ite hd]
  simp only [← hα, ← hβ, ← hk]
  have hα0 : m = 0 → α = 0 := fun hm => by simp [hα, hm]
  have hβ0 : n = 0 → β = 0 := fun hn => by simp [hβ, hn]
  have hk0 : p = 0 → k = 0 := fun hp => by simp [hk, hp]
  clear_value α β k G
  by_cases hm : m = 0
  · have hn : n ≠ 0 := fun hn => hγ (by simp [rectGammaSq, hm, hn])
    rw [hα0 hm] at hGγ hω ⊢
    by_cases hp : p = 0
    · simp [hm, hn, hp, hk0 hp]
    · simp only [hm, hn, hp, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
      linear_combination (a * b * d * (C₁ ^ 2 + C₂ ^ 2) / 4)
        * (G ^ 2 * β ^ 2 * hω + (G * β ^ 2 + 1) * hGγ)
  by_cases hn : n = 0
  · rw [hβ0 hn] at hGγ hω ⊢
    by_cases hp : p = 0
    · simp [hm, hn, hp, hk0 hp]
    · simp only [hm, hn, hp, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
      linear_combination (a * b * d * (C₁ ^ 2 + C₂ ^ 2) / 4)
        * (G ^ 2 * α ^ 2 * hω + (G * α ^ 2 + 1) * hGγ)
  · by_cases hp : p = 0
    · rw [hk0 hp] at hω ⊢
      simp only [hm, hn, hp, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
      linear_combination (-(a * b * d * (A₁ ^ 2 + A₂ ^ 2)) / 4)
        * (G ^ 2 * (α ^ 2 + β ^ 2) * hω + (G * (α ^ 2 + β ^ 2) + 1) * hGγ)
    · simp only [hm, hn, hp, ↓reduceIte]
      linear_combination (a * b * d * (C₁ ^ 2 + C₂ ^ 2 - (A₁ ^ 2 + A₂ ^ 2)) / 8)
        * (G ^ 2 * (α ^ 2 + β ^ 2) * hω + (G * (α ^ 2 + β ^ 2) + 1) * hGγ)

end PhysicsMath.Electromagnetism.GuidedWaves

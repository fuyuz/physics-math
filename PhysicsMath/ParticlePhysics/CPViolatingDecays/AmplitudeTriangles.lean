module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import PhysicsMath.Mathematics.ComplexTriangle

/-!
# Weak phases from rates alone

Relations between decay amplitudes that hold because of a symmetry are triangles in the complex
plane. The lengths of their sides are measured rates, and a triangle is fixed by its sides up to
reflection: weak phases follow from rates, without any knowledge of strong phases.

* **Isospin** (Gronau and London). The two pions in `B → ππ` have isospin `0` or `2`, so
  `A(π⁺π⁻)/√2 + A(π⁰π⁰) = A(π⁺π⁰)`, and the same holds for the antiparticle. The gluonic penguin
  diagrams change only the amplitude with isospin `0`, so `|A(π⁺π⁰)| = |Ā(π⁻π⁰)|`. With
  `Im λ` of the `π⁺π⁻` channel this fixes `e^{2iα}` up to eight values.
* **`B → D K`** (Gronau and Wyler). With `D₊ = (D⁰ + D̄⁰)/√2`,
  `√2 A(D₊K⁺) = A(D⁰K⁺) + A(D̄⁰K⁺)`, the sides of the triangle for `B⁻` have the same lengths, and
  two of them differ in phase by `2γ`. So the rates give `cos (δ + γ)` and `cos (δ - γ)`, and
  `sin² γ` is one of the two roots of a quadratic equation.

## Physical assumptions
Inputs that describe the decays: the decomposition of the `ππ` amplitudes into isospin `0` and
`2` (isospin symmetry of the strong interaction), with the weak phase `γ` in the part with isospin
`2`, which has no gluonic penguin contribution, and `q/p = e^{-2iβ}` for the `B` mesons; for
`B → D K` the amplitudes `a` (`b → c`, without weak phase) and `b e^{i(δ ± γ)}` (`b → u`).

## Main definitions
- `piPiPlusMinus`, `piPiZeroZero`, `piPiPlusZero`
- `dkAmplitude`

## Main results
- `piPi_triangle`, `norm_piPiPlusZero_eq`
- `exp_two_alpha_of_rates`
- `norm_sq_dkAmplitude`, `sin_sq_gamma_quadratic`, `sin_sq_gamma_eq`, `gamma_mem_of_rates`

## Not covered
Electroweak penguins, the breaking of isospin, and the mixing of the `D` mesons.

## References
- M. Gronau, D. London, *Isospin analysis of CP asymmetries in B decays*, Phys. Rev. Lett. **65**,
  3381 (1990)
- M. Gronau, D. Wyler, *On determining a weak phase from charged B decay asymmetries*,
  Phys. Lett. B **265**, 172 (1991)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics
open scoped ComplexConjugate

namespace PhysicsMath.ParticlePhysics.CPViolatingDecays

/-! ### Isospin: `B → ππ` -/

/-- `A(π⁺π⁻) = √2 (A₂ - A₀)`, with the amplitudes `A₀`, `A₂` for isospin `0` and `2`. -/
noncomputable def piPiPlusMinus (A₀ A₂ : ℂ) : ℂ := √2 * (A₂ - A₀)

/-- `A(π⁰π⁰) = 2 A₂ + A₀`. -/
def piPiZeroZero (A₀ A₂ : ℂ) : ℂ := 2 * A₂ + A₀

/-- `A(π⁺π⁰) = 3 A₂`: the charged state has no isospin `0`. -/
def piPiPlusZero (A₂ : ℂ) : ℂ := 3 * A₂

/-- **The isospin triangle**: `A(π⁺π⁻)/√2 + A(π⁰π⁰) = A(π⁺π⁰)`. -/
theorem piPi_triangle (A₀ A₂ : ℂ) :
    piPiPlusMinus A₀ A₂ / √2 + piPiZeroZero A₀ A₂ = piPiPlusZero A₂ := by
  have h : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 two_pos)
  rw [piPiPlusMinus, piPiZeroZero, piPiPlusZero, mul_div_cancel_left₀ _ h]
  ring

/-- With the single weak phase `γ` in the part with isospin `2`, the rates of `π⁺π⁰` and `π⁻π⁰`
agree. -/
theorem norm_piPiPlusZero_eq (γ : ℝ) (t₂ : ℂ) :
    ‖piPiPlusZero (exp (γ * I) * t₂)‖ = ‖piPiPlusZero (exp ((-γ : ℝ) * I) * t₂)‖ := by
  simp only [piPiPlusZero, norm_mul, norm_exp_ofReal_mul_I]

private theorem sqrt_two_ne_zero : ((√2 : ℝ) : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 two_pos)

/-- The charged amplitude of the antiparticle differs from that of the particle by `e^{-2iγ}`. -/
private theorem piPiPlusZero_neg_phase (γ : ℝ) (t₂ : ℂ) :
    piPiPlusZero (exp ((-γ : ℝ) * I) * t₂)
      = exp ((-(2 * γ) : ℝ) * I) * piPiPlusZero (exp (γ * I) * t₂) := by
  have e : exp ((-γ : ℝ) * I) = exp ((-(2 * γ) : ℝ) * I) * exp (γ * I) := by
    rw [← exp_add]
    push_cast
    ring_nf
  simp only [piPiPlusZero, e]
  ring

/-- `λ = e^{2iα} ū/u` for `α = π - β - γ`, with the vertices `u = x/(√2 z)` and `ū = x̄/(√2 z̄)`
of the two triangles and `z̄ = e^{-2iγ} z`. -/
private theorem lambda_eq_exp_two_alpha (β γ : ℝ) {x xbar z : ℂ} (hx : x ≠ 0) (hz : z ≠ 0) :
    exp ((-(2 * β) : ℝ) * I) * (xbar / x)
      = exp ((2 * (Real.pi - β - γ) : ℝ) * I)
        * ((xbar / √2 / (exp ((-(2 * γ) : ℝ) * I) * z)) / (x / √2 / z)) := by
  have e : exp ((2 * (Real.pi - β - γ) : ℝ) * I)
      = exp ((-(2 * β) : ℝ) * I) * exp ((-(2 * γ) : ℝ) * I) := by
    have e' : ((2 * (Real.pi - β - γ) : ℝ) : ℂ) * I
        = 2 * Real.pi * I + (((-(2 * β) : ℝ) : ℂ) * I + ((-(2 * γ) : ℝ) : ℂ) * I) := by
      push_cast
      ring
    rw [e', exp_add, exp_two_pi_mul_I, one_mul, exp_add]
  have hs := sqrt_two_ne_zero
  have hg := exp_ne_zero (((-(2 * γ) : ℝ) : ℂ) * I)
  rw [e]
  field_simp

/-- `z = ±√(|z|² - (Im z)²) + i Im z`: a complex number is fixed by its modulus and its imaginary
part up to a sign. -/
private theorem exists_sign_sqrt_add_im (z : ℂ) :
    ∃ σ ∈ ({1, -1} : Set ℝ), ((σ * √(‖z‖ ^ 2 - z.im ^ 2) : ℝ) : ℂ) + z.im * I = z := by
  have e : ‖z‖ ^ 2 - z.im ^ 2 = z.re ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    ring
  rw [e, Real.sqrt_sq_eq_abs]
  rcases abs_choice z.re with h | h
  · exact ⟨1, Set.mem_insert _ _, by rw [one_mul, h, re_add_im]⟩
  · exact ⟨-1, Set.mem_insert_of_mem _ rfl, by rw [h, neg_one_mul, neg_neg, re_add_im]⟩

/-- **`α` from rates** (Gronau and London). Let `A₀`, `Ā₀` be arbitrary (with all penguin
contributions), `A₂ = e^{iγ} t₂`, `Ā₂ = e^{-iγ} t₂`, `α = π - β - γ`, and
`λ = e^{-2iβ} Ā(π⁺π⁻)/A(π⁺π⁻)`. Then `e^{2iα} = λ u/ū`, where `u` and `ū` are the vertices of
the two isospin triangles, known from the lengths of their sides up to reflection, and
`λ = ±√(|λ|² - (Im λ)²) + i Im λ`. Every quantity on the right is measured: eight values. -/
theorem exp_two_alpha_of_rates (A₀ Abar₀ t₂ : ℂ) (β γ : ℝ) (ht : t₂ ≠ 0)
    (hx : piPiPlusMinus A₀ (exp (γ * I) * t₂) ≠ 0)
    (hxbar : piPiPlusMinus Abar₀ (exp ((-γ : ℝ) * I) * t₂) ≠ 0) :
    let A₂ := exp (γ * I) * t₂
    let Abar₂ := exp ((-γ : ℝ) * I) * t₂
    let l := exp ((-(2 * β) : ℝ) * I) * (piPiPlusMinus Abar₀ Abar₂ / piPiPlusMinus A₀ A₂)
    let ρ := ‖piPiPlusMinus Abar₀ Abar₂‖ / ‖piPiPlusMinus A₀ A₂‖
    let w := triangleVertex (‖piPiPlusMinus A₀ A₂ / √2‖ / ‖piPiPlusZero A₂‖)
      (‖piPiZeroZero A₀ A₂‖ / ‖piPiPlusZero A₂‖)
    let wbar := triangleVertex (‖piPiPlusMinus Abar₀ Abar₂ / √2‖ / ‖piPiPlusZero Abar₂‖)
      (‖piPiZeroZero Abar₀ Abar₂‖ / ‖piPiPlusZero Abar₂‖)
    ∃ u ∈ ({w, conj w} : Set ℂ), ∃ ubar ∈ ({wbar, conj wbar} : Set ℂ), ∃ σ ∈ ({1, -1} : Set ℝ),
      exp ((2 * (Real.pi - β - γ) : ℝ) * I)
        = ((σ * √(ρ ^ 2 - l.im ^ 2) : ℝ) + l.im * I) * u / ubar := by
  intro A₂ Abar₂ l ρ w wbar
  have hz : piPiPlusZero A₂ ≠ 0 :=
    mul_ne_zero three_ne_zero (mul_ne_zero (exp_ne_zero _) ht)
  have hzbar : piPiPlusZero Abar₂ ≠ 0 :=
    mul_ne_zero three_ne_zero (mul_ne_zero (exp_ne_zero _) ht)
  set u := piPiPlusMinus A₀ A₂ / √2 / piPiPlusZero A₂ with hu
  set ubar := piPiPlusMinus Abar₀ Abar₂ / √2 / piPiPlusZero Abar₂ with hubar
  have hubar0 : ubar ≠ 0 := div_ne_zero (div_ne_zero hxbar sqrt_two_ne_zero) hzbar
  have hl : l = exp ((2 * (Real.pi - β - γ) : ℝ) * I) * (ubar / u) := by
    have hbar : piPiPlusZero Abar₂ = exp ((-(2 * γ) : ℝ) * I) * piPiPlusZero A₂ :=
      piPiPlusZero_neg_phase γ t₂
    rw [hu, hubar, hbar]
    exact lambda_eq_exp_two_alpha β γ hx hz
  have hρ : ‖l‖ = ρ := by
    simp only [l, ρ, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_div]
  obtain ⟨σ, hσm, hσ⟩ := exists_sign_sqrt_add_im l
  refine ⟨u, div_eq_triangleVertex_or_conj (piPi_triangle A₀ A₂) hz, ubar,
    div_eq_triangleVertex_or_conj (piPi_triangle Abar₀ Abar₂) hzbar, σ, hσm, ?_⟩
  have hu0 : u ≠ 0 := div_ne_zero (div_ne_zero hx sqrt_two_ne_zero) hz
  rw [← hρ, hσ, hl]
  field_simp

/-! ### `B → D K` -/

/-- The amplitude `(a + b e^{i(δ + γ)})/√2` of `B⁺ → D₊ K⁺`: the sum of `a` for `D̄⁰ K⁺` and
`b e^{i(δ + γ)}` for `D⁰ K⁺`, divided by `√2`. For `B⁻` the weak phase is `-γ`. -/
noncomputable def dkAmplitude (a b δ γ : ℝ) : ℂ := (a + b * exp ((δ + γ : ℝ) * I)) / √2

/-- **The rate into `D₊ K`**: `2 |A|² = a² + b² + 2ab cos (δ + γ)`. -/
theorem norm_sq_dkAmplitude (a b δ γ : ℝ) :
    2 * ‖dkAmplitude a b δ γ‖ ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * Real.cos (δ + γ) := by
  have h : ‖((√2 : ℝ) : ℂ)‖ ^ 2 = 2 := by
    rw [norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt zero_le_two]
  rw [dkAmplitude, norm_div, div_pow, h, mul_div_cancel₀ _ two_ne_zero, Complex.sq_norm,
    normSq_apply, add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  linear_combination b ^ 2 * Real.sin_sq_add_cos_sq (δ + γ)

private theorem cos_mul_cos_dk (δ γ : ℝ) :
    Real.cos (δ + γ) * Real.cos (δ - γ) = Real.cos δ ^ 2 - Real.sin γ ^ 2 := by
  rw [Real.cos_add, Real.cos_sub]
  linear_combination Real.cos δ ^ 2 * Real.sin_sq_add_cos_sq γ
    - Real.sin γ ^ 2 * Real.sin_sq_add_cos_sq δ

/-- **The quadratic equation** for `s = sin² γ`, with `c₁ = cos (δ + γ)` and `c₂ = cos (δ - γ)`:
`s² - (1 - c₁c₂) s + (c₁ - c₂)²/4 = 0`. -/
theorem sin_sq_gamma_quadratic (δ γ : ℝ) :
    (Real.sin γ ^ 2) ^ 2 - (1 - Real.cos (δ + γ) * Real.cos (δ - γ)) * Real.sin γ ^ 2
      + (Real.cos (δ + γ) - Real.cos (δ - γ)) ^ 2 / 4 = 0 := by
  have h : Real.cos (δ + γ) - Real.cos (δ - γ) = -(2 * Real.sin δ * Real.sin γ) := by
    rw [Real.cos_add, Real.cos_sub]
    ring
  rw [cos_mul_cos_dk, h]
  linear_combination Real.sin γ ^ 2 * Real.sin_sq_add_cos_sq δ

/-- The two roots `(1 - c₁c₂ ± √((1 - c₁²)(1 - c₂²)))/2`. -/
noncomputable def dkRoot (σ c₁ c₂ : ℝ) : ℝ :=
  (1 - c₁ * c₂ + σ * √((1 - c₁ ^ 2) * (1 - c₂ ^ 2))) / 2

/-- **`sin² γ` is one of the two roots**; the other one is `sin² δ`. -/
theorem sin_sq_gamma_eq (δ γ : ℝ) :
    Real.sin γ ^ 2 = dkRoot 1 (Real.cos (δ + γ)) (Real.cos (δ - γ)) ∨
      Real.sin γ ^ 2 = dkRoot (-1) (Real.cos (δ + γ)) (Real.cos (δ - γ)) := by
  have hprod : Real.sin (δ + γ) * Real.sin (δ - γ) = Real.sin δ ^ 2 - Real.sin γ ^ 2 := by
    rw [Real.sin_add, Real.sin_sub]
    linear_combination Real.sin δ ^ 2 * Real.sin_sq_add_cos_sq γ
      - Real.sin γ ^ 2 * Real.sin_sq_add_cos_sq δ
  have hsqrt : √((1 - Real.cos (δ + γ) ^ 2) * (1 - Real.cos (δ - γ) ^ 2))
      = |Real.sin δ ^ 2 - Real.sin γ ^ 2| := by
    rw [← Real.sin_sq, ← Real.sin_sq, ← mul_pow, Real.sqrt_sq_eq_abs, hprod]
  have hc : 1 - Real.cos (δ + γ) * Real.cos (δ - γ) = Real.sin δ ^ 2 + Real.sin γ ^ 2 := by
    rw [cos_mul_cos_dk, Real.sin_sq δ]
    ring
  rw [dkRoot, dkRoot, hsqrt, hc]
  rcases abs_choice (Real.sin δ ^ 2 - Real.sin γ ^ 2) with h | h
  · right
    rw [h]
    ring
  · left
    rw [h]
    ring

/-- **`γ` from rates** (Gronau and Wyler): for `0 ≤ γ ≤ π`, the moduli `a`, `b` and the two rates
into `D₊ K` leave four values of `γ`, whatever the strong phase is. -/
theorem gamma_mem_of_rates {a b δ γ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h0 : 0 ≤ γ)
    (hπ : γ ≤ Real.pi) :
    let c₁ := (2 * ‖dkAmplitude a b δ γ‖ ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b)
    let c₂ := (2 * ‖dkAmplitude a b δ (-γ)‖ ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b)
    ∃ σ ∈ ({1, -1} : Set ℝ),
      γ = Real.arcsin √(dkRoot σ c₁ c₂) ∨ γ = Real.pi - Real.arcsin √(dkRoot σ c₁ c₂) := by
  intro c₁ c₂
  have hab : 2 * a * b ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ha) hb
  have h1 : c₁ = Real.cos (δ + γ) := by
    simp only [c₁, norm_sq_dkAmplitude]
    rw [div_eq_iff hab]
    ring
  have h2 : c₂ = Real.cos (δ - γ) := by
    simp only [c₂, norm_sq_dkAmplitude, ← sub_eq_add_neg]
    rw [div_eq_iff hab]
    ring
  have hγ : ∀ v, Real.sin γ ^ 2 = v →
      γ = Real.arcsin √v ∨ γ = Real.pi - Real.arcsin √v := fun v hv => by
    rw [← hv, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ)]
    rcases le_total γ (Real.pi / 2) with h | h
    · left
      rw [Real.arcsin_sin (by linarith [Real.pi_pos]) h]
    · right
      rw [← Real.sin_pi_sub, Real.arcsin_sin (by linarith) (by linarith)]
      ring
  rw [h1, h2]
  rcases sin_sq_gamma_eq δ γ with h | h
  · exact ⟨1, Set.mem_insert _ _, hγ _ h⟩
  · exact ⟨-1, Set.mem_insert_of_mem _ rfl, hγ _ h⟩

end PhysicsMath.ParticlePhysics.CPViolatingDecays

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.PlasmaPhysics.ColdPlasma.Basic

/-!
# The two-stream instability

Two cold beams of electrons, each of density `n₀/2`, stream through a fixed neutralizing background
with the velocities `u` and `-u`. Small longitudinal disturbances `∝ e^{i(kx - ωt)}` obey
`ω⁴ - ω² (2k²u² + ω_p²) + k²u² (k²u² - ω_p²) = 0`, and they grow if and only if `0 < |ku| < ω_p`.

## Physical assumptions
The equations describe a system (`SolvesTwoStream`); they are not postulates of this file.
- Each beam is a cold fluid without collisions: the balance of its number and Newton's law for its
  velocity, `m (∂_t + u_s ∂_x) v_s = -e E`.
- Gauss's law `∂_x E = -e (n₁ + n₂)` in one dimension, Heaviside–Lorentz units; no magnetic field.
- **Linearization** about the two uniform beams; it is not derived here.

The fields are complex; since the equations are linear with real coefficients, their real parts are
solutions too.

## Main results
- `solvesTwoStream_planeWave_iff`: the equations for the amplitudes of a plane wave
- `exists_twoStreamMode_iff`: **the dispersion relation**
- `twoStreamPolynomial_eq_zero_iff_sum`: its form `1 = (ω_p²/2)(1/(ω-ku)² + 1/(ω+ku)²)`
- `exists_growing_twoStreamMode_iff`: **the instability**: a growing mode exists iff
  `0 < |ku| < ω_p`
- `growthRate_le`, `exists_twoStreamMode_maximal_growth`: **the largest growth rate is
  `ω_p/√8`**, reached at `k²u² = 3ω_p²/8`

## Not covered
- The growth of an initial disturbance that is not a single mode, and the nonlinear stage.
- Beams of unequal density, warm beams (see `LandauDamping/` for the criterion of Penrose).

## References
- D. Bohm, E. P. Gross, *Theory of plasma oscillations. B. Excitation and damping of
  oscillations*, Phys. Rev. **75**, 1864 (1949)
-/

@[expose] public section

open Complex

namespace PhysicsMath.PlasmaPhysics

/-- A function of `(t, x)` that is differentiable. -/
def IsSmoothWave (f : ℝ → ℝ → ℂ) : Prop :=
  Differentiable ℝ fun p : ℝ × ℝ => f p.1 p.2

/-- The **linearized equations of two cold beams** with the velocities `u` and `-u`: the densities
`n₁`, `n₂` and velocities `v₁`, `v₂` of the disturbances, and the electric field `E`, as functions
of the time and the position. -/
structure SolvesTwoStream (m e n₀ u : ℝ) (n₁ v₁ n₂ v₂ E : ℝ → ℝ → ℂ) : Prop where
  smooth : IsSmoothWave n₁ ∧ IsSmoothWave v₁ ∧ IsSmoothWave n₂ ∧ IsSmoothWave v₂ ∧
    IsSmoothWave E
  /-- The balance of the number of electrons in the first beam. -/
  continuity₁ : ∀ t x, deriv (fun s => n₁ s x) t + u * deriv (n₁ t) x
    + n₀ / 2 * deriv (v₁ t) x = 0
  /-- Newton's law for the first beam. -/
  momentum₁ : ∀ t x, m * (deriv (fun s => v₁ s x) t + u * deriv (v₁ t) x) = -(e * E t x)
  /-- The balance of the number of electrons in the second beam. -/
  continuity₂ : ∀ t x, deriv (fun s => n₂ s x) t + (-u) * deriv (n₂ t) x
    + n₀ / 2 * deriv (v₂ t) x = 0
  /-- Newton's law for the second beam. -/
  momentum₂ : ∀ t x, m * (deriv (fun s => v₂ s x) t + (-u) * deriv (v₂ t) x) = -(e * E t x)
  /-- Gauss's law. -/
  gauss : ∀ t x, deriv (E t) x = -(e * (n₁ t x + n₂ t x))

/-- The plane wave `a e^{i(kx - ωt)}` with a complex frequency. -/
noncomputable def complexWave (k : ℝ) (ω a : ℂ) (t x : ℝ) : ℂ :=
  a * exp (I * (k * x - ω * t))

variable {m e n₀ u k ωp : ℝ} {ω : ℂ}

theorem hasDerivAt_complexWave_time (k : ℝ) (ω a : ℂ) (t x : ℝ) :
    HasDerivAt (fun s => complexWave k ω a s x) (-(I * ω) * complexWave k ω a t x) t := by
  have h : HasDerivAt (fun s : ℝ => I * (k * x - ω * s)) (I * -ω) t := by
    simpa using (((hasDerivAt_id t).ofReal_comp.const_mul ω).const_sub (k * x : ℂ)).const_mul I
  refine (h.cexp.const_mul a).congr_deriv ?_
  rw [complexWave]
  ring

theorem hasDerivAt_complexWave_space (k : ℝ) (ω a : ℂ) (t x : ℝ) :
    HasDerivAt (complexWave k ω a t) (I * k * complexWave k ω a t x) x := by
  have h : HasDerivAt (fun y : ℝ => I * (k * y - ω * t)) (I * k) x := by
    simpa using (((hasDerivAt_id x).ofReal_comp.const_mul (k : ℂ)).sub_const (ω * t)).const_mul I
  refine (h.cexp.const_mul a).congr_deriv ?_
  rw [complexWave]
  ring

theorem isSmoothWave_complexWave (k : ℝ) (ω a : ℂ) : IsSmoothWave (complexWave k ω a) := by
  have h1 : Differentiable ℝ fun p : ℝ × ℝ => (p.1 : ℂ) :=
    ofRealCLM.differentiable.comp differentiable_fst
  have h2 : Differentiable ℝ fun p : ℝ × ℝ => (p.2 : ℂ) :=
    ofRealCLM.differentiable.comp differentiable_snd
  exact (((h2.const_mul (k : ℂ)).sub (h1.const_mul ω)).const_mul I).cexp.const_mul a

/-- A sum of multiples of one wave vanishes everywhere iff its amplitude does. -/
private theorem forall_mul_complexWave_eq_zero {c : ℂ} :
    (∀ t x, c * complexWave k ω 1 t x = 0) ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h t x => by rw [h, zero_mul]⟩
  simpa [complexWave] using h 0 0

/-- **The amplitudes of a plane wave** in two beams. -/
theorem solvesTwoStream_planeWave_iff (N₁ V₁ N₂ V₂ F : ℂ) :
    SolvesTwoStream m e n₀ u (complexWave k ω N₁) (complexWave k ω V₁) (complexWave k ω N₂)
        (complexWave k ω V₂) (complexWave k ω F) ↔
      (ω - k * u) * N₁ = n₀ / 2 * k * V₁ ∧ I * m * (ω - k * u) * V₁ = e * F ∧
      (ω + k * u) * N₂ = n₀ / 2 * k * V₂ ∧ I * m * (ω + k * u) * V₂ = e * F ∧
      I * k * F = -(e * (N₁ + N₂)) := by
  have hw : ∀ a t x, complexWave k ω a t x = a * complexWave k ω 1 t x := fun a t x => by
    simp [complexWave]
  have dt : ∀ a t x, deriv (fun s => complexWave k ω a s x) t
      = -(I * ω) * complexWave k ω a t x := fun a t x =>
    (hasDerivAt_complexWave_time k ω a t x).deriv
  have dx : ∀ a t x, deriv (complexWave k ω a t) x = I * k * complexWave k ω a t x :=
    fun a t x => (hasDerivAt_complexWave_space k ω a t x).deriv
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  -- the continuity equation and Newton's law of one beam with the velocity `w`
  have hc : ∀ (w : ℝ) (N V : ℂ), (∀ t x, deriv (fun s => complexWave k ω N s x) t
        + w * deriv (complexWave k ω N t) x + n₀ / 2 * deriv (complexWave k ω V t) x = 0) ↔
      (ω - k * w) * N = n₀ / 2 * k * V := by
    intro w N V
    have h : ∀ t x, deriv (fun s => complexWave k ω N s x) t
        + w * deriv (complexWave k ω N t) x + n₀ / 2 * deriv (complexWave k ω V t) x
        = I * (n₀ / 2 * k * V - (ω - k * w) * N) * complexWave k ω 1 t x := by
      intro t x
      rw [dt, dx, dx, hw N, hw V]
      ring
    refine (forall₂_congr fun t x => by rw [h]).trans (forall_mul_complexWave_eq_zero.trans ?_)
    rw [mul_eq_zero, or_iff_right hI, sub_eq_zero, eq_comm]
  have hm : ∀ (w : ℝ) (V : ℂ), (∀ t x, m * (deriv (fun s => complexWave k ω V s x) t
        + w * deriv (complexWave k ω V t) x) = -(e * complexWave k ω F t x)) ↔
      I * m * (ω - k * w) * V = e * F := by
    intro w V
    have h : ∀ t x, m * (deriv (fun s => complexWave k ω V s x) t
          + w * deriv (complexWave k ω V t) x) - -(e * complexWave k ω F t x)
        = (e * F - I * m * (ω - k * w) * V) * complexWave k ω 1 t x := by
      intro t x
      rw [dt, dx, hw V, hw F]
      ring
    have h' : (∀ t x, m * (deriv (fun s => complexWave k ω V s x) t
          + w * deriv (complexWave k ω V t) x) = -(e * complexWave k ω F t x)) ↔
        ∀ t x, (e * F - I * m * (ω - k * w) * V) * complexWave k ω 1 t x = 0 :=
      forall₂_congr fun t x => by rw [← h, sub_eq_zero]
    rw [h', forall_mul_complexWave_eq_zero, sub_eq_zero, eq_comm]
  have hg : (∀ t x, deriv (complexWave k ω F t) x
        = -(e * (complexWave k ω N₁ t x + complexWave k ω N₂ t x))) ↔
      I * k * F = -(e * (N₁ + N₂)) := by
    have h : ∀ t x, deriv (complexWave k ω F t) x
          - -(e * (complexWave k ω N₁ t x + complexWave k ω N₂ t x))
        = (I * k * F - -(e * (N₁ + N₂))) * complexWave k ω 1 t x := by
      intro t x
      rw [dx, hw F, hw N₁, hw N₂]
      ring
    have h' : (∀ t x, deriv (complexWave k ω F t) x
          = -(e * (complexWave k ω N₁ t x + complexWave k ω N₂ t x))) ↔
        ∀ t x, (I * k * F - -(e * (N₁ + N₂))) * complexWave k ω 1 t x = 0 :=
      forall₂_congr fun t x => by rw [← h, sub_eq_zero]
    rw [h', forall_mul_complexWave_eq_zero, sub_eq_zero]
  have hplus : (ω - k * -(u : ℂ)) = ω + k * u := by ring
  have hc₂ := hc (-u) N₂ V₂
  have hm₂ := hm (-u) V₂
  simp only [ofReal_neg, hplus] at hc₂ hm₂
  constructor
  · intro h
    exact ⟨(hc u N₁ V₁).1 h.continuity₁, (hm u V₁).1 h.momentum₁, hc₂.1 h.continuity₂,
      hm₂.1 h.momentum₂, hg.1 h.gauss⟩
  · rintro ⟨e1, e2, e3, e4, e5⟩
    exact ⟨⟨isSmoothWave_complexWave _ _ _, isSmoothWave_complexWave _ _ _,
      isSmoothWave_complexWave _ _ _, isSmoothWave_complexWave _ _ _,
      isSmoothWave_complexWave _ _ _⟩, (hc u N₁ V₁).2 e1, (hm u V₁).2 e2,
      hc₂.2 e3, hm₂.2 e4, hg.2 e5⟩

/-- The polynomial `ω⁴ - ω² (2a² + ω_p²) + a² (a² - ω_p²)` of two beams, with `a = ku`. -/
noncomputable def twoStreamPolynomial (ωp a : ℝ) (ω : ℂ) : ℂ :=
  (ω ^ 2) ^ 2 - (2 * a ^ 2 + ωp ^ 2) * ω ^ 2 + a ^ 2 * (a ^ 2 - ωp ^ 2)

/-- The dispersion relation as a sum over the two beams:
`1 = (ω_p²/2) (1/(ω - ku)² + 1/(ω + ku)²)`. -/
theorem twoStreamPolynomial_eq_zero_iff_sum {a : ℝ} (h1 : ω - a ≠ 0) (h2 : ω + a ≠ 0) :
    twoStreamPolynomial ωp a ω = 0 ↔
      1 = (ωp : ℂ) ^ 2 / 2 * (1 / (ω - a) ^ 2 + 1 / (ω + a) ^ 2) := by
  have h : 1 - (ωp : ℂ) ^ 2 / 2 * (1 / (ω - a) ^ 2 + 1 / (ω + a) ^ 2)
      = twoStreamPolynomial ωp a ω / ((ω - a) ^ 2 * (ω + a) ^ 2) := by
    rw [twoStreamPolynomial]
    field_simp
    ring
  rw [← sub_eq_zero (a := (1 : ℂ)), h, div_eq_zero_iff,
    or_iff_left (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2))]

/-- **The dispersion relation of two beams**: away from `ω = ±ku` there is a plane wave with a
nonzero electric field iff `ω` is a root of `twoStreamPolynomial`. -/
theorem exists_twoStreamMode_iff (hm : 0 < m) (hn : 0 ≤ n₀) (he : e ≠ 0) (hk : k ≠ 0)
    (h1 : ω - (k * u : ℝ) ≠ 0) (h2 : ω + (k * u : ℝ) ≠ 0) :
    (∃ N₁ V₁ N₂ V₂ F : ℂ, F ≠ 0 ∧ SolvesTwoStream m e n₀ u (complexWave k ω N₁)
        (complexWave k ω V₁) (complexWave k ω N₂) (complexWave k ω V₂) (complexWave k ω F)) ↔
      twoStreamPolynomial (plasmaFrequency n₀ e m) (k * u) ω = 0 := by
  rw [twoStreamPolynomial_eq_zero_iff_sum h1 h2]
  simp only [solvesTwoStream_planeWave_iff, ofReal_mul] at h1 h2 ⊢
  have hp : (plasmaFrequency n₀ e m : ℂ) ^ 2 = n₀ * e ^ 2 / m := by
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ))
      (plasmaFrequency_sq (div_nonneg (mul_nonneg hn (sq_nonneg e)) hm.le))
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm.ne'
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
  have he' : (e : ℂ) ≠ 0 := ofReal_ne_zero.2 he
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  rw [hp]
  set a : ℂ := ω - k * u with ha
  set b : ℂ := ω + k * u with hb
  set F₀ : ℂ → ℂ := fun F => e * F / (I * m) with hF₀
  -- Gauss's law with the velocities and densities of the beams
  have key : ∀ F : ℂ, I * k * F
        - -(e * (n₀ / 2 * k * (F₀ F / a) / a + n₀ / 2 * k * (F₀ F / b) / b))
      = I * k * F * (1 - n₀ * e ^ 2 / m / 2 * (1 / a ^ 2 + 1 / b ^ 2)) := by
    intro F
    simp only [hF₀]
    field_simp
    rw [I_sq]
    ring
  constructor
  · rintro ⟨N₁, V₁, N₂, V₂, F, hF, e1, e2, e3, e4, e5⟩
    have hV : ∀ (c V : ℂ), c ≠ 0 → I * m * c * V = e * F → V = F₀ F / c := by
      intro c V hc h
      simp only [hF₀]
      rw [← h]
      field_simp
    have hN : ∀ (c N V : ℂ), c ≠ 0 → c * N = n₀ / 2 * k * V → N = n₀ / 2 * k * V / c := by
      intro c N V hc h
      rw [← h, mul_div_cancel_left₀ _ hc]
    rw [hN a N₁ V₁ h1 e1, hN b N₂ V₂ h2 e3, hV a V₁ h1 e2, hV b V₂ h2 e4] at e5
    have h := key F
    rw [← e5, sub_self] at h
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left
      (mul_ne_zero (mul_ne_zero hI hk') hF)))
  · intro h
    have hV : ∀ c : ℂ, c ≠ 0 → I * m * c * (F₀ 1 / c) = e * 1 := by
      intro c hc
      simp only [hF₀]
      field_simp
    refine ⟨n₀ / 2 * k * (F₀ 1 / a) / a, F₀ 1 / a, n₀ / 2 * k * (F₀ 1 / b) / b, F₀ 1 / b, 1,
      one_ne_zero, mul_div_cancel₀ _ h1, hV a h1, mul_div_cancel₀ _ h2, hV b h2, ?_⟩
    have h' := key 1
    rw [← h, sub_self, mul_zero, sub_eq_zero] at h'
    exact h'

/-- A root with a positive imaginary part is purely imaginary. -/
theorem re_eq_zero_of_twoStreamPolynomial {a : ℝ} (h : twoStreamPolynomial ωp a ω = 0)
    (hi : 0 < ω.im) : ω.re = 0 := by
  have hd : (0 : ℝ) ≤ (ωp ^ 2) ^ 2 + 8 * a ^ 2 * ωp ^ 2 := by positivity
  -- `ω²` is real
  have hs : (2 * ω ^ 2 - (2 * a ^ 2 + ωp ^ 2 : ℝ)) ^ 2
      = (√((ωp ^ 2) ^ 2 + 8 * a ^ 2 * ωp ^ 2) : ℂ) ^ 2 := by
    rw [← ofReal_pow (√_), Real.sq_sqrt hd]
    rw [twoStreamPolynomial] at h
    push_cast
    linear_combination 4 * h
  have him : (ω ^ 2).im = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with h' | h' <;>
    · have := congrArg Complex.im h'
      simp only [sub_im, neg_im, ofReal_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero,
        sub_zero, neg_zero] at this
      linarith
  rw [sq, mul_im] at him
  have : ω.re * ω.im = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_right hi.ne'

/-- The real equation for the growth rate `γ` of a mode `ω = iγ`. -/
private theorem twoStreamPolynomial_I_mul (ωp a γ : ℝ) :
    twoStreamPolynomial ωp a (I * γ)
      = (((γ ^ 2) ^ 2 + (2 * a ^ 2 + ωp ^ 2) * γ ^ 2 + a ^ 2 * (a ^ 2 - ωp ^ 2) : ℝ) : ℂ) := by
  have h : (I * γ : ℂ) ^ 2 = -(γ : ℂ) ^ 2 := by
    rw [mul_pow, I_sq, neg_one_mul]
  rw [twoStreamPolynomial, h]
  push_cast
  ring

private theorem eq_I_mul_im (h : ω.re = 0) : ω = I * ω.im := by
  apply Complex.ext <;> simp [h]

/-- **The criterion of the instability**: a root with `Im ω > 0` exists iff `0 < |a| < ω_p`,
where `a = ku`. -/
theorem exists_growing_root_iff {a : ℝ} (hp : 0 < ωp) :
    (∃ ω : ℂ, 0 < ω.im ∧ twoStreamPolynomial ωp a ω = 0) ↔ 0 < |a| ∧ |a| < ωp := by
  constructor
  · rintro ⟨ω, hi, h⟩
    rw [eq_I_mul_im (re_eq_zero_of_twoStreamPolynomial h hi), twoStreamPolynomial_I_mul,
      ofReal_eq_zero] at h
    have hg : 0 < ω.im ^ 2 := pow_pos hi 2
    have hneg : a ^ 2 * (a ^ 2 - ωp ^ 2) < 0 := by
      have : 0 < (ω.im ^ 2) ^ 2 + (2 * a ^ 2 + ωp ^ 2) * ω.im ^ 2 := by positivity
      linarith
    have ha : a ≠ 0 := by
      rintro rfl
      simp at hneg
    have h2 : a ^ 2 < ωp ^ 2 :=
      sub_neg.1 (neg_of_mul_neg_right hneg (sq_nonneg a))
    exact ⟨abs_pos.2 ha, abs_lt_of_sq_lt_sq h2 hp.le⟩
  · rintro ⟨h0, h1⟩
    have hA : 0 < a ^ 2 := by
      rw [← sq_abs]
      exact pow_pos h0 2
    have hAP : a ^ 2 < ωp ^ 2 := sq_lt_sq.2 (by rwa [abs_of_pos hp])
    set D := (ωp ^ 2) ^ 2 + 8 * a ^ 2 * ωp ^ 2 with hD
    have hD0 : 0 ≤ D := by positivity
    have hlt : 2 * a ^ 2 + ωp ^ 2 < √D := by
      refine Real.lt_sqrt_of_sq_lt ?_
      rw [hD]
      nlinarith [mul_pos hA (sub_pos.2 hAP)]
    set γ := √((√D - (2 * a ^ 2 + ωp ^ 2)) / 2) with hγ
    have hγ2 : γ ^ 2 = (√D - (2 * a ^ 2 + ωp ^ 2)) / 2 := Real.sq_sqrt (by linarith)
    have hγ0 : 0 < γ := Real.sqrt_pos.2 (by linarith)
    refine ⟨I * γ, by simpa using hγ0, ?_⟩
    rw [twoStreamPolynomial_I_mul, ofReal_eq_zero, hγ2]
    linear_combination (1 / 4 : ℝ) * Real.sq_sqrt hD0

/-- **The growth rate is at most `ω_p/√8`.** -/
theorem growthRate_le {a : ℝ} (hp : 0 ≤ ωp) (h : twoStreamPolynomial ωp a ω = 0) :
    ω.im ≤ ωp / √8 := by
  rcases le_or_gt ω.im 0 with hi | hi
  · exact hi.trans (div_nonneg hp (Real.sqrt_nonneg _))
  have hp0 : 0 < ωp := by
    refine hp.lt_of_ne fun h0 => ?_
    have := (exists_growing_root_iff (ωp := ωp) (a := a))
    rw [eq_I_mul_im (re_eq_zero_of_twoStreamPolynomial h hi), twoStreamPolynomial_I_mul,
      ofReal_eq_zero, ← h0] at h
    have hg : 0 < (ω.im ^ 2) ^ 2 := pow_pos (pow_pos hi 2) 2
    nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg ω.im), sq_nonneg (a ^ 2)]
  rw [eq_I_mul_im (re_eq_zero_of_twoStreamPolynomial h hi), twoStreamPolynomial_I_mul,
    ofReal_eq_zero] at h
  -- as a quadratic equation for `a²` this has a real root only if `8γ² ≤ ω_p²`
  have h8 : 8 * ω.im ^ 2 ≤ ωp ^ 2 := by
    have hsq := sq_nonneg (2 * a ^ 2 + 2 * ω.im ^ 2 - ωp ^ 2)
    have : ωp ^ 2 * (8 * ω.im ^ 2) ≤ ωp ^ 2 * ωp ^ 2 := by linear_combination hsq + 4 * h
    exact le_of_mul_le_mul_left this (pow_pos hp0 2)
  rw [le_div_iff₀ (by positivity), ← abs_of_pos (mul_pos hi (Real.sqrt_pos.2 (by norm_num))),
    ← abs_of_pos hp0, ← sq_le_sq, mul_pow, Real.sq_sqrt (by norm_num), mul_comm]
  exact h8

/-- **The largest growth rate is reached**: for `a² = 3ω_p²/8` the frequency `ω = iω_p/√8` is a
root. -/
theorem twoStreamPolynomial_maximal_growth {a : ℝ} (ha : a ^ 2 = 3 * ωp ^ 2 / 8) :
    twoStreamPolynomial ωp a (I * (ωp / √8 : ℝ)) = 0 := by
  have h : (ωp / √8) ^ 2 = ωp ^ 2 / 8 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  rw [twoStreamPolynomial_I_mul, ofReal_eq_zero, h, ha]
  ring

/-- **The two-stream instability**: a plane wave that grows exists iff `0 < |ku| < ω_p`. -/
theorem exists_growing_twoStreamMode_iff (hm : 0 < m) (hn : 0 < n₀) (he : e ≠ 0) (hk : k ≠ 0) :
    (∃ (ω N₁ V₁ N₂ V₂ F : ℂ), 0 < ω.im ∧ F ≠ 0 ∧ SolvesTwoStream m e n₀ u (complexWave k ω N₁)
        (complexWave k ω V₁) (complexWave k ω N₂) (complexWave k ω V₂) (complexWave k ω F)) ↔
      0 < |k * u| ∧ |k * u| < plasmaFrequency n₀ e m := by
  have hp : 0 < plasmaFrequency n₀ e m :=
    Real.sqrt_pos.2 (div_pos (mul_pos hn (by positivity)) hm)
  have hne : ∀ ω : ℂ, 0 < ω.im → ω - (k * u : ℝ) ≠ 0 ∧ ω + (k * u : ℝ) ≠ 0 := by
    intro ω hi
    constructor <;> intro h <;>
    · have := congrArg Complex.im h
      simp only [sub_im, add_im, ofReal_im, zero_im, sub_zero, add_zero] at this
      exact hi.ne' this
  rw [← exists_growing_root_iff hp]
  refine exists_congr fun ω => ?_
  simp only [exists_and_left]
  refine and_congr_right fun hi => ?_
  exact exists_twoStreamMode_iff hm hn.le he hk (hne ω hi).1 (hne ω hi).2

/-- **The fastest growing mode** has `ω = iω_p/√8` and the wave number `k = √(3/8) ω_p/u`. -/
theorem exists_twoStreamMode_maximal_growth (hm : 0 < m) (hn : 0 < n₀) (he : e ≠ 0)
    (hu : u ≠ 0) :
    let ωp := plasmaFrequency n₀ e m
    let k := √(3 / 8) * ωp / u
    let ω : ℂ := I * (ωp / √8 : ℝ)
    ∃ N₁ V₁ N₂ V₂ F : ℂ, F ≠ 0 ∧ SolvesTwoStream m e n₀ u (complexWave k ω N₁)
      (complexWave k ω V₁) (complexWave k ω N₂) (complexWave k ω V₂) (complexWave k ω F) := by
  intro ωp k ω
  have hp : 0 < ωp := Real.sqrt_pos.2 (div_pos (mul_pos hn (by positivity)) hm)
  have hk : k ≠ 0 := div_ne_zero (mul_ne_zero (Real.sqrt_pos.2 (by norm_num)).ne' hp.ne') hu
  have hi : 0 < ω.im := by
    simpa [ω] using div_pos hp (Real.sqrt_pos.2 (show (0 : ℝ) < 8 by norm_num))
  have hne : ω - (k * u : ℝ) ≠ 0 ∧ ω + (k * u : ℝ) ≠ 0 := by
    constructor <;> intro h <;>
    · have := congrArg Complex.im h
      simp only [sub_im, add_im, ofReal_im, zero_im, sub_zero, add_zero] at this
      exact hi.ne' this
  refine (exists_twoStreamMode_iff hm hn.le he hk hne.1 hne.2).2
    (twoStreamPolynomial_maximal_growth ?_)
  have h : k * u = √(3 / 8) * ωp := div_mul_cancel₀ _ hu
  rw [h, mul_pow, Real.sq_sqrt (by norm_num)]
  ring

end PhysicsMath.PlasmaPhysics

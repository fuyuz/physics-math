module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.HyperbolicBounds

/-!
# The Efimov effect: the hyperradial separation and Efimov's number

Three identical bosons at the resonance `a = ±∞` with total angular momentum zero are described by
a function `χ(r, ρ)` of the lengths of two Jacobi coordinates (see `FaddeevContact.lean` for the
condition at contact). It obeys `χ_rr + χ_ρρ = -E χ`. In polar coordinates `r = R cos θ`,
`ρ = R sin θ` the ansatz `χ = f(R) φ(θ)` with `φ'' = κ φ` solves this equation exactly if

`f'' + f'/R + (κ/R²) f = -E f`,

and `φ = sin(sθ)` (`κ = -s²`) fulfils the condition at contact exactly if
`s cos(πs/2) = (8/√3) sin(πs/6)`. This equation has an imaginary solution `s = i s₀`,

`s₀ cosh(πs₀/2) = (8/√3) sinh(πs₀/6)`,

exactly one with `s₀ > 0`, and `1.006 < s₀ < 1.007`. It belongs to `φ = sinh(s₀θ)` and `κ = s₀²`:
an attraction `-s₀²/R²` in the hyperradius.

## Physical assumptions
- Those of `FaddeevContact.lean`: three identical bosons, zero-range interaction with an infinite
  scattering length, total angular momentum zero.

## Main definitions
- `hyperProduct`, `efimovDefect`, `efimovNumber`

## Main results
- `laplacian_hyperProduct`, `waveEquation_hyperProduct_iff`: the separation in polar coordinates
- `efimov_condition_imaginary`: the equation for `s = i s₀`
- `strictAntiOn_sinh_div`, `eq_efimovNumber`, `efimovNumber_bounds`
- `exp_pi_div_efimovNumber_bounds`: `22 < e^{π/s₀} < 23`, `500 < e^{2π/s₀} < 530`

## References
- V. Efimov, *Energy levels arising from resonant two-body forces in a three-body system*,
  Phys. Lett. B **33**, 563 (1970)
- E. Braaten, H.-W. Hammer, *Universality in few-body systems with large scattering length*,
  Phys. Rep. **428**, 259 (2006)
- P. Naidon, S. Endo, *Efimov physics: a review*, Rep. Prog. Phys. **80**, 056001 (2017)
-/

@[expose] public section

open Real Set

namespace PhysicsMath.AtomicPhysics.ResonantCollisions

/-! ### The separation in polar coordinates -/

/-- The function `f(R) φ(θ)` of `(r, ρ)` with `R = √(r² + ρ²)` and `θ = arctan(ρ/r)`. -/
noncomputable def hyperProduct (f φ : ℝ → ℝ) (r ρ : ℝ) : ℝ :=
  f (√(r ^ 2 + ρ ^ 2)) * φ (arctan (ρ / r))

variable {f f' φ φ' : ℝ → ℝ} {f'' κ E r ρ : ℝ}

private theorem hasDerivAt_radius_left (ρ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun r => √(r ^ 2 + ρ ^ 2)) (x / √(x ^ 2 + ρ ^ 2)) x := by
  have h0 : 0 < x ^ 2 + ρ ^ 2 := by positivity
  refine (((hasDerivAt_pow 2 x).add_const (ρ ^ 2)).sqrt h0.ne').congr_deriv ?_
  have := (sqrt_pos.2 h0).ne'
  push_cast
  field_simp

private theorem hasDerivAt_angle_left (ρ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun r => arctan (ρ / r)) (-ρ / (x ^ 2 + ρ ^ 2)) x := by
  have hx0 := hx.ne'
  have h0 : x ^ 2 + ρ ^ 2 ≠ 0 := by positivity
  refine (((hasDerivAt_const x ρ).div (hasDerivAt_id x) hx0).arctan).congr_deriv ?_
  simp only [id_eq, Pi.div_apply]
  field_simp
  ring

private theorem hasDerivAt_radius_right (hr : 0 < r) (y : ℝ) :
    HasDerivAt (fun ρ => √(r ^ 2 + ρ ^ 2)) (y / √(r ^ 2 + y ^ 2)) y := by
  have h0 : 0 < r ^ 2 + y ^ 2 := by positivity
  refine (((hasDerivAt_pow 2 y).const_add (r ^ 2)).sqrt h0.ne').congr_deriv ?_
  have := (sqrt_pos.2 h0).ne'
  push_cast
  field_simp

private theorem hasDerivAt_angle_right (hr : 0 < r) (y : ℝ) :
    HasDerivAt (fun ρ => arctan (ρ / r)) (r / (r ^ 2 + y ^ 2)) y := by
  have hr0 := hr.ne'
  have h0 : r ^ 2 + y ^ 2 ≠ 0 := by positivity
  refine (((hasDerivAt_id y).div_const r).arctan).congr_deriv ?_
  simp only [id_eq]
  field_simp

/-- **The Laplacian in the two lengths** of `f(R) φ(θ)` is `(f'' + f'/R) φ + f φ''/R²`. -/
theorem laplacian_hyperProduct (hf : ∀ R, 0 < R → HasDerivAt f (f' R) R)
    (hf' : HasDerivAt f' f'' (√(r ^ 2 + ρ ^ 2))) (hφ : ∀ θ, HasDerivAt φ (φ' θ) θ) {φ'' : ℝ}
    (hφ' : HasDerivAt φ' φ'' (arctan (ρ / r))) (hr : 0 < r) :
    deriv (deriv fun x => hyperProduct f φ x ρ) r + deriv (deriv fun y => hyperProduct f φ r y) ρ
      = (f'' + f' (√(r ^ 2 + ρ ^ 2)) / √(r ^ 2 + ρ ^ 2)) * φ (arctan (ρ / r))
        + f (√(r ^ 2 + ρ ^ 2)) * φ'' / (r ^ 2 + ρ ^ 2) := by
  set R := √(r ^ 2 + ρ ^ 2) with hR
  set θ := arctan (ρ / r) with hθ
  have h0 : 0 < r ^ 2 + ρ ^ 2 := by positivity
  have hR0 : 0 < R := sqrt_pos.2 h0
  have hR2 : R ^ 2 = r ^ 2 + ρ ^ 2 := sq_sqrt h0.le
  -- first derivative in `r`
  have d1 : ∀ x, 0 < x → HasDerivAt (fun x => hyperProduct f φ x ρ)
      (f' (√(x ^ 2 + ρ ^ 2)) * (x / √(x ^ 2 + ρ ^ 2)) * φ (arctan (ρ / x))
        + f (√(x ^ 2 + ρ ^ 2)) * (φ' (arctan (ρ / x)) * (-ρ / (x ^ 2 + ρ ^ 2)))) x := by
    intro x hx
    have hp : 0 < √(x ^ 2 + ρ ^ 2) := sqrt_pos.2 (by positivity)
    exact (((hf _ hp).comp x (hasDerivAt_radius_left ρ hx)).mul
      ((hφ _).comp x (hasDerivAt_angle_left ρ hx)))
  have d2 : ∀ y, HasDerivAt (fun y => hyperProduct f φ r y)
      (f' (√(r ^ 2 + y ^ 2)) * (y / √(r ^ 2 + y ^ 2)) * φ (arctan (y / r))
        + f (√(r ^ 2 + y ^ 2)) * (φ' (arctan (y / r)) * (r / (r ^ 2 + y ^ 2)))) y := by
    intro y
    have hp : 0 < √(r ^ 2 + y ^ 2) := sqrt_pos.2 (by positivity)
    exact (((hf _ hp).comp y (hasDerivAt_radius_right hr y)).mul
      ((hφ _).comp y (hasDerivAt_angle_right hr y)))
  have e1 : (deriv fun x => hyperProduct f φ x ρ) =ᶠ[nhds r] fun x =>
      f' (√(x ^ 2 + ρ ^ 2)) * (x / √(x ^ 2 + ρ ^ 2)) * φ (arctan (ρ / x))
        + f (√(x ^ 2 + ρ ^ 2)) * (φ' (arctan (ρ / x)) * (-ρ / (x ^ 2 + ρ ^ 2))) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact (d1 x hx).deriv
  have e2 : (deriv fun y => hyperProduct f φ r y) = fun y =>
      f' (√(r ^ 2 + y ^ 2)) * (y / √(r ^ 2 + y ^ 2)) * φ (arctan (y / r))
        + f (√(r ^ 2 + y ^ 2)) * (φ' (arctan (y / r)) * (r / (r ^ 2 + y ^ 2))) :=
    funext fun y => (d2 y).deriv
  rw [e1.deriv_eq, e2]
  -- second derivatives
  have a1 := hf'.comp r (hasDerivAt_radius_left ρ hr)
  have a2 := (hasDerivAt_id r).div (hasDerivAt_radius_left ρ hr) hR0.ne'
  have a3 := (hφ θ).comp r (hasDerivAt_angle_left ρ hr)
  have a4 := (hf R hR0).comp r (hasDerivAt_radius_left ρ hr)
  have a5 := hφ'.comp r (hasDerivAt_angle_left ρ hr)
  have a6 := (hasDerivAt_const r (-ρ)).div ((hasDerivAt_pow 2 r).add_const (ρ ^ 2)) h0.ne'
  have s1 := ((a1.mul a2).mul a3).add (a4.mul (a5.mul a6))
  have b1 := hf'.comp ρ (hasDerivAt_radius_right hr ρ)
  have b2 := (hasDerivAt_id ρ).div (hasDerivAt_radius_right hr ρ) hR0.ne'
  have b3 := (hφ θ).comp ρ (hasDerivAt_angle_right hr ρ)
  have b4 := (hf R hR0).comp ρ (hasDerivAt_radius_right hr ρ)
  have b5 := hφ'.comp ρ (hasDerivAt_angle_right hr ρ)
  have b6 := (hasDerivAt_const ρ r).div ((hasDerivAt_pow 2 ρ).const_add (r ^ 2)) h0.ne'
  have s2 := ((b1.mul b2).mul b3).add (b4.mul (b5.mul b6))
  refine (congrArg₂ (· + ·) s1.deriv s2.deriv).trans ?_
  simp only [Function.comp_apply, Pi.mul_apply, Pi.div_apply, id_eq, ← hR, ← hθ]
  rw [← hR2]
  have := hR0.ne'
  push_cast
  field_simp
  have hρ2 : ρ ^ 2 = R ^ 2 - r ^ 2 := by linarith
  rw [hρ2]
  ring

/-- **The wave equation separates**: `χ = f(R) φ(θ)` with `φ'' = κ φ`, `φ` not identically zero,
solves `χ_rr + χ_ρρ = -E χ` in the quadrant `r, ρ > 0` exactly if
`f'' + f'/R + κ f/R² = -E f`. -/
theorem waveEquation_hyperProduct_iff {f'' : ℝ → ℝ} (hf : ∀ R, 0 < R → HasDerivAt f (f' R) R)
    (hf' : ∀ R, 0 < R → HasDerivAt f' (f'' R) R) (hφ : ∀ θ, HasDerivAt φ (φ' θ) θ)
    (hφ' : ∀ θ, HasDerivAt φ' (κ * φ θ) θ) (hφ0 : ∃ θ ∈ Ioo 0 (π / 2), φ θ ≠ 0) :
    (∀ r ρ, 0 < r → 0 < ρ → deriv (deriv fun x => hyperProduct f φ x ρ) r
        + deriv (deriv fun y => hyperProduct f φ r y) ρ = -E * hyperProduct f φ r ρ)
      ↔ ∀ R, 0 < R → f'' R + f' R / R + κ * f R / R ^ 2 = -E * f R := by
  have key : ∀ r ρ, 0 < r → 0 < ρ → deriv (deriv fun x => hyperProduct f φ x ρ) r
      + deriv (deriv fun y => hyperProduct f φ r y) ρ - -E * hyperProduct f φ r ρ
      = (f'' (√(r ^ 2 + ρ ^ 2)) + f' (√(r ^ 2 + ρ ^ 2)) / √(r ^ 2 + ρ ^ 2)
        + κ * f (√(r ^ 2 + ρ ^ 2)) / √(r ^ 2 + ρ ^ 2) ^ 2 + E * f (√(r ^ 2 + ρ ^ 2)))
        * φ (arctan (ρ / r)) := by
    intro r ρ hr _
    have h0 : 0 < r ^ 2 + ρ ^ 2 := by positivity
    rw [laplacian_hyperProduct hf (hf' _ (sqrt_pos.2 h0)) hφ (hφ' _) hr, sq_sqrt h0.le,
      hyperProduct]
    ring
  constructor
  · intro h R hR
    obtain ⟨θ, hθ, hne⟩ := hφ0
    have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
    have hr := mul_pos hR hc
    have hρ := mul_pos hR hs
    have eR : √((R * cos θ) ^ 2 + (R * sin θ) ^ 2) = R := by
      have e : (R * cos θ) ^ 2 + (R * sin θ) ^ 2 = R ^ 2 := by
        linear_combination R ^ 2 * cos_sq_add_sin_sq θ
      rw [e, sqrt_sq hR.le]
    have eθ : arctan (R * sin θ / (R * cos θ)) = θ := by
      rw [mul_div_mul_left _ _ hR.ne', ← tan_eq_sin_div_cos,
        arctan_tan (by linarith [hθ.1, pi_pos]) hθ.2]
    have k := key _ _ hr hρ
    rw [h _ _ hr hρ, sub_self, eR, eθ] at k
    have := (mul_eq_zero.1 k.symm).resolve_right hne
    linear_combination this
  · intro h r ρ hr hρ
    have h0 : 0 < r ^ 2 + ρ ^ 2 := by positivity
    have k := key r ρ hr hρ
    rw [h _ (sqrt_pos.2 h0)] at k
    exact sub_eq_zero.1 (k.trans (by ring))

/-! ### Efimov's number -/

/-- `s cosh(πs/2) - (8/√3) sinh(πs/6)`. -/
noncomputable def efimovDefect (s : ℝ) : ℝ :=
  s * cosh (π * s / 2) - 8 / √3 * sinh (π * s / 6)

/-- The condition `s cos(πs/2) = (8/√3) sin(πs/6)` at `s = i s₀` is
`s₀ cosh(πs₀/2) = (8/√3) sinh(πs₀/6)`. -/
theorem efimov_condition_imaginary (s : ℝ) :
    (Complex.I * s) * Complex.cos (π * (Complex.I * s) / 2)
        = 8 / √3 * Complex.sin (π * (Complex.I * s) / 6) ↔ efimovDefect s = 0 := by
  have e1 : (π : ℂ) * (Complex.I * s) / 2 = ((π * s / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have e2 : (π : ℂ) * (Complex.I * s) / 6 = ((π * s / 6 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e1, e2, Complex.cos_mul_I, Complex.sin_mul_I, ← sub_eq_zero]
  have e : Complex.I * s * Complex.cosh ((π * s / 2 : ℝ) : ℂ)
      - 8 / √3 * (Complex.sinh ((π * s / 6 : ℝ) : ℂ) * Complex.I)
      = Complex.I * (efimovDefect s : ℂ) := by
    unfold efimovDefect
    push_cast
    ring
  rw [e, mul_eq_zero, or_iff_right Complex.I_ne_zero, Complex.ofReal_eq_zero]

private theorem strictAntiOn_tanh_div : StrictAntiOn (fun a => tanh a / a) (Ioi 0) := by
  have hd : ∀ a : ℝ, 0 < a → HasDerivAt (fun a => tanh a / a)
      ((1 / cosh a ^ 2 * a - tanh a * 1) / a ^ 2) a := by
    intro a ha
    have ht : HasDerivAt tanh (1 / cosh a ^ 2) a := by
      have h := (hasDerivAt_sinh a).div (hasDerivAt_cosh a) (cosh_pos a).ne'
      have e : tanh = sinh / cosh := funext fun x => tanh_eq_sinh_div_cosh x
      rw [e]
      refine h.congr_deriv ?_
      rw [← sq, ← sq, cosh_sq_sub_sinh_sq]
    exact ht.div (hasDerivAt_id a) ha.ne'
  refine strictAntiOn_of_hasDerivWithinAt_neg
    (f' := fun a => (1 / cosh a ^ 2 * a - tanh a * 1) / a ^ 2) (convex_Ioi 0)
    (fun a ha => (hd a ha).continuousAt.continuousWithinAt)
    (fun a ha => (hd a (interior_subset ha)).hasDerivWithinAt) fun a ha => ?_
  have ha0 : 0 < a := interior_subset ha
  have hc := cosh_pos a
  have h1 : a < sinh a * cosh a := by
    have h := self_lt_sinh_iff.2 (show 0 < 2 * a by linarith)
    rw [sinh_two_mul] at h
    linarith
  have e : 1 / cosh a ^ 2 * a - tanh a * 1 = (a - sinh a * cosh a) / cosh a ^ 2 := by
    rw [tanh_eq_sinh_div_cosh]
    field_simp
  rw [e]
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (by positivity))
    (by positivity)

/-- `sinh(πs/6)/(s cosh(πs/2))` decreases strictly for `s > 0`. -/
theorem strictAntiOn_sinh_div :
    StrictAntiOn (fun s => sinh (π * s / 6) / (s * cosh (π * s / 2))) (Ioi 0) := by
  have e : ∀ s : ℝ, 0 < s → sinh (π * s / 6) / (s * cosh (π * s / 2))
      = π / 6 * (tanh (π * s / 6) / (π * s / 6)) / (4 * cosh (π * s / 6) ^ 2 - 3) := by
    intro s hs
    have h3 : π * s / 2 = 3 * (π * s / 6) := by ring
    have h4 : cosh (π * s / 2)
        = cosh (π * s / 6) * (4 * cosh (π * s / 6) ^ 2 - 3) := by
      rw [h3, cosh_three_mul]
      ring
    have hc := cosh_pos (π * s / 6)
    have h5 : 4 * cosh (π * s / 6) ^ 2 - 3 ≠ 0 := by
      have := one_le_cosh (π * s / 6)
      nlinarith
    have := pi_pos.ne'
    have := hs.ne'
    rw [h4, tanh_eq_sinh_div_cosh]
    field_simp
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  change sinh (π * b / 6) / (b * cosh (π * b / 2))
    < sinh (π * a / 6) / (a * cosh (π * a / 2))
  rw [e a ha0, e b hb0]
  have hpa : 0 < π * a / 6 := by positivity
  have hpb : 0 < π * b / 6 := by positivity
  have hlt : π * a / 6 < π * b / 6 := by
    have := mul_lt_mul_of_pos_left hab pi_pos
    linarith
  have h1 := strictAntiOn_tanh_div hpa hpb hlt
  have h2 : 4 * cosh (π * a / 6) ^ 2 - 3 ≤ 4 * cosh (π * b / 6) ^ 2 - 3 := by
    have : cosh (π * a / 6) ≤ cosh (π * b / 6) := by
      rw [cosh_le_cosh, abs_of_pos hpa, abs_of_pos hpb]
      exact hlt.le
    have := cosh_pos (π * a / 6)
    nlinarith
  have h3 : 0 < 4 * cosh (π * a / 6) ^ 2 - 3 := by
    have := one_le_cosh (π * a / 6)
    nlinarith
  have h4 : 0 ≤ π / 6 * (tanh (π * a / 6) / (π * a / 6)) := by
    have : 0 < tanh (π * a / 6) := by
      rw [tanh_eq_sinh_div_cosh]
      exact div_pos (sinh_pos_iff.2 hpa) (cosh_pos _)
    have := pi_pos
    positivity
  calc π / 6 * (tanh (π * b / 6) / (π * b / 6)) / (4 * cosh (π * b / 6) ^ 2 - 3)
      < π / 6 * (tanh (π * a / 6) / (π * a / 6)) / (4 * cosh (π * b / 6) ^ 2 - 3) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h1 (by positivity)) (h3.trans_le h2)
    _ ≤ _ := div_le_div_of_nonneg_left h4 h3 h2

private theorem exp_taylor {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (∑ m ∈ Finset.range 8, x ^ m / m.factorial) ≤ exp x ∧
      exp x ≤ (∑ m ∈ Finset.range 8, x ^ m / m.factorial) + x ^ 8 * 9 / (40320 * 8) := by
  refine ⟨sum_le_exp_of_nonneg h0 8, (exp_bound' h0 h1 (n := 8) (by norm_num)).trans_eq ?_⟩
  norm_num [Nat.factorial]

private theorem sqrt_three_bounds : 4.6188 < 8 / √3 ∧ 8 / √3 < 4.618803 := by
  have h0 : 0 < √3 := sqrt_pos.2 (by norm_num)
  have h1 : 1.73205080 < √3 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : √3 < 1.73205081 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor
  · rw [lt_div_iff₀ h0]
    linarith
  · rw [div_lt_iff₀ h0]
    linarith

private theorem efimovDefect_neg : efimovDefect 1.006 < 0 := by
  have hπ1 := pi_gt_d6
  have hπ2 := pi_lt_d6
  have hc := (sqrt_three_bounds).1
  -- upper bound of `cosh`
  have hC : cosh (π * 1.006 / 2) ≤ 2.53102 := by
    have eu : exp (π * 1.006 / 2) = exp (π * 1.006 / 4) * exp (π * 1.006 / 4) := by
      rw [← exp_add]
      ring_nf
    have up : exp (π * 1.006 / 4) ≤ 2.20365 := by
      refine (exp_le_exp.2 (show π * 1.006 / 4 ≤ 0.790111 by linarith)).trans ?_
      refine (exp_taylor (by norm_num) (by norm_num)).2.trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have lo : 2.2036 ≤ exp (π * 1.006 / 4) := by
      refine le_trans ?_ (exp_le_exp.2 (show 0.79011 ≤ π * 1.006 / 4 by linarith))
      refine le_trans ?_ (exp_taylor (by norm_num) (by norm_num)).1
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have h1 : exp (π * 1.006 / 2) ≤ 4.85608 := by
      rw [eu]
      nlinarith [exp_pos (π * 1.006 / 4)]
    have h2 : exp (-(π * 1.006 / 2)) ≤ 0.20594 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num), eu]
      refine le_trans (b := 2.2036 * 2.2036) (by norm_num) ?_
      exact mul_le_mul lo lo (by norm_num) (exp_pos _).le
    rw [cosh_eq]
    linarith
  -- lower bound of `sinh`
  have hS : 0.55143 ≤ sinh (π * 1.006 / 6) := by
    have lo : 1.69340 ≤ exp (π * 1.006 / 6) := by
      refine le_trans ?_ (exp_le_exp.2 (show 0.52674 ≤ π * 1.006 / 6 by linarith))
      refine le_trans ?_ (exp_taylor (by norm_num) (by norm_num)).1
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have h2 : exp (-(π * 1.006 / 6)) ≤ 0.590528 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      exact le_trans (by norm_num) lo
    rw [sinh_eq]
    linarith
  unfold efimovDefect
  have h3 := mul_le_mul hc.le hS (by norm_num) (by positivity)
  linarith

private theorem efimovDefect_pos : 0 < efimovDefect 1.007 := by
  have hπ1 := pi_gt_d6
  have hπ2 := pi_lt_d6
  have hc := (sqrt_three_bounds).2
  have hC : 2.53457 ≤ cosh (π * 1.007 / 2) := by
    have eu : exp (π * 1.007 / 2) = exp (π * 1.007 / 4) * exp (π * 1.007 / 4) := by
      rw [← exp_add]
      ring_nf
    have up : exp (π * 1.007 / 4) ≤ 2.20538 := by
      refine (exp_le_exp.2 (show π * 1.007 / 4 ≤ 0.790897 by linarith)).trans ?_
      refine (exp_taylor (by norm_num) (by norm_num)).2.trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have lo : 2.20535 ≤ exp (π * 1.007 / 4) := by
      refine le_trans ?_ (exp_le_exp.2 (show 0.790895 ≤ π * 1.007 / 4 by linarith))
      refine le_trans ?_ (exp_taylor (by norm_num) (by norm_num)).1
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have h1 : 4.86356 ≤ exp (π * 1.007 / 2) := by
      rw [eu]
      refine le_trans (b := 2.20535 * 2.20535) (by norm_num) ?_
      exact mul_le_mul lo lo (by norm_num) (exp_pos _).le
    have h2 : 0.20560 ≤ exp (-(π * 1.007 / 2)) := by
      rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _), eu]
      refine le_trans (b := 2.20538 * 2.20538)
        (mul_le_mul up up (exp_pos _).le (by norm_num)) (by norm_num)
    rw [cosh_eq]
    linarith
  have hS : sinh (π * 1.007 / 6) ≤ 0.55205 := by
    have up : exp (π * 1.007 / 6) ≤ 1.69430 := by
      refine (exp_le_exp.2 (show π * 1.007 / 6 ≤ 0.527265 by linarith)).trans ?_
      refine (exp_taylor (by norm_num) (by norm_num)).2.trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have h2 : 0.590214 ≤ exp (-(π * 1.007 / 6)) := by
      rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
      exact le_trans up (by norm_num)
    rw [sinh_eq]
    linarith
  unfold efimovDefect
  have h3 : 8 / √3 * sinh (π * 1.007 / 6) ≤ 4.618803 * 0.55205 :=
    mul_le_mul hc.le hS (sinh_nonneg_iff.2 (by positivity)) (by norm_num)
  linarith

theorem exists_efimovDefect_eq_zero :
    ∃ s, 1.006 < s ∧ s < 1.007 ∧ efimovDefect s = 0 := by
  have hc : Continuous efimovDefect := by
    unfold efimovDefect
    fun_prop
  obtain ⟨s, hs, h0⟩ := intermediate_value_Ioo (by norm_num : (1.006 : ℝ) ≤ 1.007)
    hc.continuousOn ⟨efimovDefect_neg, efimovDefect_pos⟩
  exact ⟨s, hs.1, hs.2, h0⟩

/-- **Efimov's number** `s₀`, the positive solution of `s cosh(πs/2) = (8/√3) sinh(πs/6)`. -/
noncomputable def efimovNumber : ℝ :=
  exists_efimovDefect_eq_zero.choose

theorem efimovNumber_bounds : 1.006 < efimovNumber ∧ efimovNumber < 1.007 :=
  ⟨exists_efimovDefect_eq_zero.choose_spec.1, exists_efimovDefect_eq_zero.choose_spec.2.1⟩

theorem efimovNumber_pos : 0 < efimovNumber :=
  lt_trans (by norm_num) efimovNumber_bounds.1

theorem efimovDefect_efimovNumber : efimovDefect efimovNumber = 0 :=
  exists_efimovDefect_eq_zero.choose_spec.2.2

/-- There is only one positive solution. -/
theorem eq_efimovNumber {s : ℝ} (hs : 0 < s) (h : efimovDefect s = 0) : s = efimovNumber := by
  have key : ∀ t : ℝ, 0 < t → efimovDefect t = 0 →
      sinh (π * t / 6) / (t * cosh (π * t / 2)) = √3 / 8 := by
    intro t ht h
    have h3 : (0 : ℝ) < √3 := sqrt_pos.2 (by norm_num)
    have hc := cosh_pos (π * t / 2)
    unfold efimovDefect at h
    rw [div_eq_div_iff (mul_pos ht hc).ne' (by norm_num)]
    have h8 : 8 / √3 * sinh (π * t / 6) * √3 = 8 * sinh (π * t / 6) := by
      field_simp
    linear_combination -(√3) * h - h8
  exact strictAntiOn_sinh_div.injOn hs efimovNumber_pos
    ((key s hs h).trans (key _ efimovNumber_pos efimovDefect_efimovNumber).symm)

/-- **The scaling factors**: `22 < e^{π/s₀} < 23` in length and `500 < e^{2π/s₀} < 530` in
energy. -/
theorem exp_pi_div_efimovNumber_bounds :
    (22 < exp (π / efimovNumber) ∧ exp (π / efimovNumber) < 23) ∧
      (500 < exp (2 * π / efimovNumber) ∧ exp (2 * π / efimovNumber) < 530) := by
  have hπ1 := pi_gt_d6
  have hπ2 := pi_lt_d6
  have hs := efimovNumber_bounds
  have h0 := efimovNumber_pos
  have lo : 3.119 ≤ π / efimovNumber := by
    rw [le_div_iff₀ h0]
    linarith
  have up : π / efimovNumber ≤ 3.123 := by
    rw [div_le_iff₀ h0]
    linarith
  have e3 : exp 3 = exp 1 * exp 1 * exp 1 := by
    rw [← exp_add, ← exp_add]
    norm_num
  have h1 := exp_one_gt_d9
  have h2 := exp_one_lt_d9
  have b1 : 20.085 ≤ exp 3 := by
    rw [e3]
    refine le_trans (b := 2.7182818 * 2.7182818 * 2.7182818) (by norm_num) ?_
    gcongr <;> linarith
  have b2 : exp 3 ≤ 20.086 := by
    rw [e3]
    refine le_trans (b := 2.7182819 * 2.7182819 * 2.7182819) ?_ (by norm_num)
    gcongr <;> linarith
  have c1 : 1.1263 ≤ exp 0.119 := by
    refine le_trans ?_ (exp_taylor (by norm_num) (by norm_num)).1
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have c2 : exp 0.123 ≤ 1.1309 := by
    refine (exp_taylor (by norm_num) (by norm_num)).2.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have low : 22.6 ≤ exp (π / efimovNumber) := by
    refine le_trans ?_ (exp_le_exp.2 lo)
    rw [show (3.119 : ℝ) = 3 + 0.119 by norm_num, exp_add]
    refine le_trans (b := 20.085 * 1.1263) (by norm_num) ?_
    exact mul_le_mul b1 c1 (by norm_num) (exp_pos _).le
  have high : exp (π / efimovNumber) ≤ 22.72 := by
    refine (exp_le_exp.2 up).trans ?_
    rw [show (3.123 : ℝ) = 3 + 0.123 by norm_num, exp_add]
    refine le_trans (b := 20.086 * 1.1309) ?_ (by norm_num)
    exact mul_le_mul b2 c2 (exp_pos _).le (by norm_num)
  have e2 : exp (2 * π / efimovNumber) = exp (π / efimovNumber) * exp (π / efimovNumber) := by
    rw [← exp_add]
    ring_nf
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> rw [e2] <;> nlinarith

end PhysicsMath.AtomicPhysics.ResonantCollisions

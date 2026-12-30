module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Order.Compact
public import PhysicsMath.ClassicalFieldTheory.KortewegDeVries.Basic
public import PhysicsMath.Mathematics.SechDerivatives

/-!
# The solitary waves of the equation of Korteweg and de Vries

`u = (c/2) / cosh² (½ √c (x - c t - x₀))` is a solution for every `c ≥ 0`: a wave of the height
`c/2` that travels with the speed `c` without change of form, so that higher waves are faster and
narrower. **There are no other solitary waves**: a travelling wave that vanishes with two
derivatives far away is one of these. All statements are exact statements about the equation; for
water the equation itself is an approximation (`Basic.lean`), and in it a wave of the height `a`
has the speed `c₀ (1 + a/2h)` (Russell, Boussinesq, Rayleigh, Korteweg and de Vries).

## Main definitions
- `kdvSoliton c x₀`

## Main results
- `isKdVSolution_kdvSoliton`
- `isWaterKdVSolution_solitaryWave`: the solitary wave on water
- `eq_kdvSoliton_of_travelling`: there are no other solitary waves

## Not covered
The periodic (cnoidal) waves and the stability of the solitary wave.

## References
- D. J. Korteweg, G. de Vries, *On the change of form of long waves advancing in a rectangular
  canal, and on a new type of long stationary waves*, Phil. Mag. **39**, 422 (1895)
- N. J. Zabusky, M. D. Kruskal, *Interaction of "Solitons" in a Collisionless Plasma and the
  Recurrence of Initial States*, Phys. Rev. Lett. **15**, 240 (1965)
-/

@[expose] public section

open Real Filter Set PhysicsMath.Mathematics
open scoped ContDiff Topology NNReal

namespace PhysicsMath.ClassicalFieldTheory.KortewegDeVries

/-- The **solitary wave** `(c/2) / cosh² (½ √c (x - c t - x₀))`. -/
noncomputable def kdvSoliton (c x₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  c / 2 / cosh (√c / 2 * (p.1 - c * p.2 - x₀)) ^ 2

theorem contDiff_kdvSoliton (c x₀ : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (kdvSoliton c x₀) := by
  unfold kdvSoliton
  refine contDiff_const.div (ContDiff.pow (ContDiff.cosh (contDiff_const.mul
    (((contDiff_fst).sub (contDiff_const.mul contDiff_snd)).sub contDiff_const))) 2) fun p => ?_
  exact pow_ne_zero 2 (cosh_pos _).ne'

/-- A travelling wave `f (x - c t)` of a smooth enough profile solves the equation iff the profile
satisfies `-c f' + 6 f f' + f''' = 0`. -/
theorem isKdVSolution_travelling_iff {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (c : ℝ) :
    IsKdVSolution (fun p => f (p.1 - c * p.2))
      ↔ ∀ x, -c * deriv f x + 6 * f x * deriv f x + iteratedDeriv 3 f x = 0 := by
  have hu : ContDiff ℝ 3 fun p : ℝ × ℝ => f (p.1 - c * p.2) :=
    hf.comp (contDiff_fst.sub (contDiff_const.mul contDiff_snd))
  have comp : ∀ F : ℝ → ℝ, Differentiable ℝ F →
      fstDeriv (fun p : ℝ × ℝ => F (p.1 - c * p.2)) = (fun p => deriv F (p.1 - c * p.2)) ∧
        sndDeriv (fun p : ℝ × ℝ => F (p.1 - c * p.2))
          = fun p => -c * deriv F (p.1 - c * p.2) := by
    intro F hF
    have h : Differentiable ℝ fun p : ℝ × ℝ => F (p.1 - c * p.2) :=
      hF.comp (differentiable_fst.sub (differentiable_snd.const_mul c))
    constructor
    · funext p
      refine fstDeriv_eq_of_hasDerivAt (h p) ?_
      exact (hF _).hasDerivAt.comp_sub_const p.1 (c * p.2)
    · funext p
      refine sndDeriv_eq_of_hasDerivAt (h p) ?_
      have d : HasDerivAt (fun y => p.1 - c * y) (-c) p.2 := by
        simpa using ((hasDerivAt_id p.2).const_mul c).const_sub p.1
      exact ((hF _).hasDerivAt.comp p.2 d).congr_deriv (mul_comm _ _)
  have d1 : Differentiable ℝ f := hf.differentiable (by simp)
  have d2 : Differentiable ℝ (deriv f) := by
    have := hf.differentiable_iteratedDeriv 1 (by norm_num)
    rwa [iteratedDeriv_one] at this
  have d3 : Differentiable ℝ (deriv (deriv f)) := by
    have := hf.differentiable_iteratedDeriv 2 (by norm_num)
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
  have e3 : iteratedDeriv 3 f = deriv (deriv (deriv f)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  have eq : ∀ p : ℝ × ℝ, sndDeriv (fun p : ℝ × ℝ => f (p.1 - c * p.2)) p
        + 6 * f (p.1 - c * p.2) * fstDeriv (fun p : ℝ × ℝ => f (p.1 - c * p.2)) p
        + fstDeriv (fstDeriv (fstDeriv fun p : ℝ × ℝ => f (p.1 - c * p.2))) p
      = -c * deriv f (p.1 - c * p.2) + 6 * f (p.1 - c * p.2) * deriv f (p.1 - c * p.2)
        + iteratedDeriv 3 f (p.1 - c * p.2) := by
    intro p
    rw [(comp f d1).2, (comp f d1).1, (comp _ d2).1, (comp _ d3).1, e3]
  constructor
  · intro h x
    have := h.eq (x, 0)
    rw [eq] at this
    simpa using this
  · intro h
    exact ⟨hu, fun p => (eq p).trans (h _)⟩

/-! ### The profile `(c/2) / cosh²` -/

private noncomputable def profile (κ x₀ ξ : ℝ) : ℝ := 2 * κ ^ 2 / cosh (κ * (ξ - x₀)) ^ 2

/-- The derivatives of the profile of a solitary wave. -/
private theorem hasDerivAt_profile (κ x₀ ξ : ℝ) :
    let S := fun ξ => (cosh (κ * (ξ - x₀)) ^ 2)⁻¹
    let T := fun ξ => tanh (κ * (ξ - x₀))
    HasDerivAt (profile κ x₀) (-4 * κ ^ 3 * T ξ * S ξ) ξ ∧
      HasDerivAt (fun ξ => -4 * κ ^ 3 * T ξ * S ξ) (4 * κ ^ 4 * (2 * S ξ - 3 * S ξ ^ 2)) ξ ∧
      HasDerivAt (fun ξ => 4 * κ ^ 4 * (2 * S ξ - 3 * S ξ ^ 2))
        (-16 * κ ^ 5 * T ξ * S ξ * (1 - 3 * S ξ)) ξ := by
  intro S T
  have dy : HasDerivAt (fun ξ => κ * (ξ - x₀)) κ ξ := by
    simpa using ((hasDerivAt_id ξ).sub_const x₀).const_mul κ
  have dT : HasDerivAt T (S ξ * κ) ξ := by
    have := (hasDerivAt_tanh (κ * (ξ - x₀))).comp ξ dy
    rwa [one_div] at this
  have dS : HasDerivAt S (-2 * κ * T ξ * S ξ) ξ := by
    have c := (cosh_pos (κ * (ξ - x₀))).ne'
    refine ((dy.cosh.pow 2).inv (pow_ne_zero 2 c)).congr_deriv ?_
    simp only [S, T, tanh_eq_sinh_div_cosh, Pi.pow_apply]
    push_cast
    field_simp
  have sq : T ξ ^ 2 = 1 - S ξ := by
    have h := one_sub_tanh_sq (κ * (ξ - x₀))
    rw [one_div] at h
    change tanh (κ * (ξ - x₀)) ^ 2 = 1 - (cosh (κ * (ξ - x₀)) ^ 2)⁻¹
    linear_combination -h
  have e : profile κ x₀ = fun ξ => 2 * κ ^ 2 * S ξ := by
    funext ξ
    rw [profile, div_eq_mul_inv]
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    exact (dS.const_mul (2 * κ ^ 2)).congr_deriv (by ring)
  · exact ((dT.const_mul (-4 * κ ^ 3)).mul dS).congr_deriv (by
      linear_combination (8 * κ ^ 4 * S ξ) * sq)
  · exact (((dS.const_mul 2).sub ((dS.pow 2).const_mul 3)).const_mul (4 * κ ^ 4)).congr_deriv (by
      push_cast
      ring)

private theorem profile_eq (c x₀ : ℝ) (hc : 0 ≤ c) (ξ : ℝ) :
    profile (√c / 2) x₀ ξ = c / 2 / cosh (√c / 2 * (ξ - x₀)) ^ 2 := by
  rw [profile, div_pow, sq_sqrt hc]
  ring

private theorem contDiff_profile (κ x₀ : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (profile κ x₀) := by
  unfold profile
  refine contDiff_const.div (ContDiff.pow (ContDiff.cosh (contDiff_const.mul
    (contDiff_id.sub contDiff_const))) 2) fun p => pow_ne_zero 2 (cosh_pos _).ne'

private theorem derivs_profile (κ x₀ : ℝ) :
    deriv (profile κ x₀)
        = (fun ξ => -4 * κ ^ 3 * tanh (κ * (ξ - x₀)) * (cosh (κ * (ξ - x₀)) ^ 2)⁻¹) ∧
      deriv (deriv (profile κ x₀)) = (fun ξ => 4 * κ ^ 4 * (2 * (cosh (κ * (ξ - x₀)) ^ 2)⁻¹
        - 3 * (cosh (κ * (ξ - x₀)) ^ 2)⁻¹ ^ 2)) ∧
      iteratedDeriv 3 (profile κ x₀) = fun ξ => -16 * κ ^ 5 * tanh (κ * (ξ - x₀))
        * (cosh (κ * (ξ - x₀)) ^ 2)⁻¹ * (1 - 3 * (cosh (κ * (ξ - x₀)) ^ 2)⁻¹) := by
  have h1 : deriv (profile κ x₀)
      = fun ξ => -4 * κ ^ 3 * tanh (κ * (ξ - x₀)) * (cosh (κ * (ξ - x₀)) ^ 2)⁻¹ :=
    funext fun ξ => (hasDerivAt_profile κ x₀ ξ).1.deriv
  have h2 : deriv (deriv (profile κ x₀)) = fun ξ => 4 * κ ^ 4 * (2 * (cosh (κ * (ξ - x₀)) ^ 2)⁻¹
      - 3 * (cosh (κ * (ξ - x₀)) ^ 2)⁻¹ ^ 2) := by
    rw [h1]
    exact funext fun ξ => (hasDerivAt_profile κ x₀ ξ).2.1.deriv
  refine ⟨h1, h2, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h2]
  exact funext fun ξ => (hasDerivAt_profile κ x₀ ξ).2.2.deriv

/-- **The solitary waves solve the equation.** -/
theorem isKdVSolution_kdvSoliton {c : ℝ} (hc : 0 ≤ c) (x₀ : ℝ) :
    IsKdVSolution (kdvSoliton c x₀) := by
  have e : kdvSoliton c x₀ = fun p => profile (√c / 2) x₀ (p.1 - c * p.2) := by
    funext p
    rw [profile_eq c x₀ hc, kdvSoliton]
  rw [e, isKdVSolution_travelling_iff (contDiff_profile _ _)]
  intro x
  obtain ⟨h1, -, h3⟩ := derivs_profile (√c / 2) x₀
  have hcκ : c = 4 * (√c / 2) ^ 2 := by
    rw [div_pow, sq_sqrt hc]
    ring
  rw [h3, h1, profile]
  conv_lhs => arg 1; arg 1; arg 1; arg 1; rw [hcκ]
  rw [div_eq_mul_inv]
  ring

/-- **The solitary wave on water** of the height `a` over a depth `h` travels with the speed
`c₀ (1 + a/2h)`. -/
theorem isWaterKdVSolution_solitaryWave {c₀ h a : ℝ} (hc : c₀ ≠ 0) (hh : 0 < h) (ha : 0 ≤ a) :
    IsWaterKdVSolution c₀ h fun p =>
      a / cosh (√(3 * a / (4 * h ^ 3)) * (p.1 - c₀ * (1 + a / (2 * h)) * p.2)) ^ 2 := by
  have h3 : (0 : ℝ) ≤ 3 * a / h := div_nonneg (by linarith) hh.le
  have H := (isKdVSolution_iff_isWaterKdVSolution hc hh.ne' _).1
    (isKdVSolution_kdvSoliton h3 0)
  have hs : √(3 * a / (4 * h ^ 3)) = √(3 * a / h) / (2 * h) := by
    have e : 3 * a / (4 * h ^ 3) = 3 * a / h / (2 * h) ^ 2 := by
      field_simp
      ring
    rw [e, sqrt_div h3, sqrt_sq (by positivity)]
  have e : (fun p : ℝ × ℝ =>
        a / cosh (√(3 * a / (4 * h ^ 3)) * (p.1 - c₀ * (1 + a / (2 * h)) * p.2)) ^ 2)
      = fun p => 2 * h / 3
        * kdvSoliton (3 * a / h) 0 ((p.1 - c₀ * p.2) / h, c₀ * p.2 / (6 * h)) := by
    funext p
    have harg : √(3 * a / h) / 2 * ((p.1 - c₀ * p.2) / h - 3 * a / h * (c₀ * p.2 / (6 * h)) - 0)
        = √(3 * a / (4 * h ^ 3)) * (p.1 - c₀ * (1 + a / (2 * h)) * p.2) := by
      rw [hs]
      field_simp
      ring
    rw [kdvSoliton, harg]
    have := hh.ne'
    field_simp
  rw [e]
  exact H

/-! ### There are no other solitary waves -/

private theorem eq_zero_of_tendsto_of_deriv_zero {G : ℝ → ℝ} (hG : ∀ x, HasDerivAt G 0 x)
    (h : Tendsto G atTop (𝓝 0)) (x : ℝ) : G x = 0 := by
  have c : ∀ y, G y = G x := fun y =>
    is_const_of_deriv_eq_zero (fun z => (hG z).differentiableAt) (fun z => (hG z).deriv) y x
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun y => (c y).symm) h

/-- A function that tends to zero on both sides and is not zero has a point where its absolute
value is largest. -/
private theorem exists_isMaxOn_abs {f : ℝ → ℝ} (hf : Continuous f) (h0 : f ≠ 0)
    (ht : Tendsto f atTop (𝓝 0)) (hb : Tendsto f atBot (𝓝 0)) :
    ∃ x₁, f x₁ ≠ 0 ∧ ∀ x, |f x| ≤ |f x₁| := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  have h : ∀ᶠ x in cocompact ℝ, |f x| ≤ |f y| := by
    rw [cocompact_eq_atBot_atTop]
    have : ∀ l : Filter ℝ, Tendsto f l (𝓝 0) → ∀ᶠ x in l, |f x| ≤ |f y| := fun l hl => by
      have := hl.abs
      rw [abs_zero] at this
      exact this.eventually_le_const (abs_pos.2 hy)
    exact eventually_sup.2 ⟨this _ hb, this _ ht⟩
  obtain ⟨x₁, hx₁⟩ := hf.abs.exists_forall_ge' y h
  refine ⟨x₁, fun e => hy ?_, hx₁⟩
  have := hx₁ y
  rw [e, abs_zero] at this
  exact abs_nonpos_iff.1 this

/-- **There are no other solitary waves**: if a travelling wave `f (x - c t)`, not zero, solves
the equation and `f`, `f'`, `f''` vanish far away, then `c > 0` and `f` is the profile
of a solitary wave. -/
theorem eq_kdvSoliton_of_travelling {f : ℝ → ℝ} {c : ℝ}
    (hsol : IsKdVSolution fun p => f (p.1 - c * p.2)) (h0 : f ≠ 0)
    (ht : Tendsto f atTop (𝓝 0)) (hb : Tendsto f atBot (𝓝 0))
    (ht1 : Tendsto (deriv f) atTop (𝓝 0)) (ht2 : Tendsto (deriv (deriv f)) atTop (𝓝 0)) :
    0 < c ∧ ∃ x₀, ∀ x, f x = c / 2 / cosh (√c / 2 * (x - x₀)) ^ 2 := by
  have hf : ContDiff ℝ 3 f := by
    have h := hsol.contDiff.comp
      (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))) : ContDiff ℝ 3 fun x : ℝ => (x, (0 : ℝ)))
    simpa [Function.comp_def] using h
  have ode := (isKdVSolution_travelling_iff hf c).1 hsol
  have d1 : ∀ x, HasDerivAt f (deriv f x) x := fun x =>
    (hf.differentiable (by simp) x).hasDerivAt
  have d2 : ∀ x, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x => by
    have := hf.differentiable_iteratedDeriv 1 (by norm_num)
    rw [iteratedDeriv_one] at this
    exact (this x).hasDerivAt
  have d3 : ∀ x, HasDerivAt (deriv (deriv f)) (iteratedDeriv 3 f x) x := fun x => by
    have := hf.differentiable_iteratedDeriv 2 (by norm_num)
    rw [iteratedDeriv_succ, iteratedDeriv_one] at this
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    exact (this x).hasDerivAt
  -- integrate once: `f'' = c f - 3 f²`
  have second : ∀ x, deriv (deriv f) x = c * f x - 3 * f x ^ 2 := by
    intro x
    have h := eq_zero_of_tendsto_of_deriv_zero
      (G := fun x => deriv (deriv f) x - c * f x + 3 * f x ^ 2) (fun y => by
        refine (((d3 y).sub ((d1 y).const_mul c)).add (((d1 y).pow 2).const_mul 3)).congr_deriv ?_
        push_cast
        linear_combination ode y) (by
        have := (ht2.sub (ht.const_mul c)).add ((ht.pow 2).const_mul 3)
        simpa using this) x
    linear_combination h
  -- integrate twice: `f'² = c f² - 2 f³`
  have first : ∀ x, deriv f x ^ 2 = c * f x ^ 2 - 2 * f x ^ 3 := by
    intro x
    have h := eq_zero_of_tendsto_of_deriv_zero
      (G := fun x => deriv f x ^ 2 - c * f x ^ 2 + 2 * f x ^ 3) (fun y => by
        refine ((((d2 y).pow 2).sub (((d1 y).pow 2).const_mul c)).add
          (((d1 y).pow 3).const_mul 2)).congr_deriv ?_
        rw [second]
        push_cast
        ring) (by
        have := ((ht1.pow 2).sub ((ht.pow 2).const_mul c)).add ((ht.pow 3).const_mul 2)
        simpa using this) x
    linear_combination h
  obtain ⟨x₁, hx1, hmax⟩ := exists_isMaxOn_abs hf.continuous h0 ht hb
  -- at the largest value the slope vanishes and `f = c/2`
  have slope : deriv f x₁ = 0 := by
    have : IsLocalMax (fun x => f x ^ 2) x₁ :=
      Eventually.of_forall fun x => sq_le_sq.2 (hmax x)
    have h := this.hasDerivAt_eq_zero ((d1 x₁).pow 2)
    rw [mul_eq_zero, mul_eq_zero] at h
    rcases h with (h | h) | h
    · norm_num at h
    · exact absurd (pow_eq_zero_iff'.1 h).1 hx1
    · exact h
  have value : f x₁ = c / 2 := by
    have h := first x₁
    rw [slope] at h
    have : f x₁ ^ 2 * (c - 2 * f x₁) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) hx1
    · linarith
  have hc : 0 < c := by
    refine lt_of_le_of_ne (le_of_not_gt fun hc => ?_) fun e => hx1 (by
      rw [value, ← e, zero_div])
    -- a negative largest value is a minimum, where the curvature is not negative
    have neg : f x₁ < 0 := by
      rw [value]
      linarith
    have curv : deriv (deriv f) x₁ < 0 := by
      have : c * f x₁ - 3 * f x₁ ^ 2 = -(c ^ 2 / 4) := by
        rw [value]
        ring
      rw [second, this, neg_lt_zero]
      exact div_pos (pow_two_pos_of_ne_zero hc.ne) four_pos
    have min : IsMinOn f univ x₁ := fun x _ => by
      have := hmax x
      rw [abs_of_neg neg] at this
      exact neg_le_neg_iff.1 ((neg_le_abs _).trans this)
    have max : IsLocalMax f x₁ := isLocalMax_of_deriv_deriv_neg curv slope
      (d1 x₁).continuousAt
    -- a point that is both a minimum and a local maximum has a locally constant value
    have const : f =ᶠ[𝓝 x₁] fun _ => f x₁ :=
      max.mono fun x hx => le_antisymm hx (min (mem_univ x))
    have : deriv (deriv f) x₁ = 0 := by
      rw [const.deriv.deriv_eq]
      simp
    exact curv.ne this
  refine ⟨hc, x₁, fun x => ?_⟩
  -- uniqueness for `y'' = c y - 3 y²`
  set g := profile (√c / 2) x₁ with hg
  obtain ⟨g1, g2, -⟩ := derivs_profile (√c / 2) x₁
  have hcκ : (√c / 2) ^ 2 = c / 4 := by
    rw [div_pow, sq_sqrt hc.le]
    ring
  have gsecond : ∀ y, deriv (deriv g) y = c * g y - 3 * g y ^ 2 := by
    intro y
    have h4 : (√c / 2) ^ 4 = c ^ 2 / 16 := by
      rw [show (√c / 2) ^ 4 = ((√c / 2) ^ 2) ^ 2 by ring, hcκ]
      ring
    have gy : g y = c / 2 * (cosh (√c / 2 * (y - x₁)) ^ 2)⁻¹ := by
      rw [hg, profile_eq c x₁ hc.le, div_eq_mul_inv]
    rw [g2, gy]
    simp only [h4]
    ring
  set V : ℝ × ℝ → ℝ × ℝ := fun y => (y.2, c * y.1 - 3 * y.1 ^ 2) with hV
  obtain ⟨R, hR⟩ : ∃ R, ∀ y, ‖(f y, deriv f y)‖ ≤ R ∧ ‖(g y, deriv g y)‖ ≤ R := by
    have fb : ∀ y, |f y| ≤ |c / 2| := fun y => value ▸ hmax y
    have db : ∀ y, |deriv f y| ≤ √(|c| * |c / 2| ^ 2 + 2 * |c / 2| ^ 3) := by
      intro y
      refine abs_le_sqrt ?_
      rw [first]
      have h1 : c * f y ^ 2 ≤ |c| * |c / 2| ^ 2 := by
        refine mul_le_mul (le_abs_self c) ?_ (sq_nonneg _) (abs_nonneg _)
        exact sq_le_sq.2 (by rw [abs_abs]; exact fb y)
      have h2 : -f y ^ 3 ≤ |c / 2| ^ 3 := by
        refine (neg_le_abs _).trans ?_
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (fb y) 3
      linarith
    have gb : ∀ y, |g y| ≤ |c / 2| ∧ |deriv g y| ≤ 4 * (√c / 2) ^ 3 := by
      intro y
      have c1 : (cosh (√c / 2 * (y - x₁)) ^ 2)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_cosh _))
      have c0 : 0 ≤ (cosh (√c / 2 * (y - x₁)) ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
      constructor
      · rw [hg, profile_eq c x₁ hc.le, div_eq_mul_inv, abs_mul, abs_of_nonneg c0]
        exact mul_le_of_le_one_right (abs_nonneg _) c1
      · have t1 : |tanh (√c / 2 * (y - x₁))| ≤ 1 :=
          abs_le.2 ⟨(neg_one_lt_tanh _).le, (tanh_lt_one _).le⟩
        have k0 : 0 ≤ (√c / 2) ^ 3 := by positivity
        rw [g1]
        simp only [abs_mul, abs_of_nonneg k0, abs_of_nonneg c0, abs_neg, Nat.abs_ofNat]
        calc 4 * (√c / 2) ^ 3 * |tanh (√c / 2 * (y - x₁))|
              * (cosh (√c / 2 * (y - x₁)) ^ 2)⁻¹
            ≤ 4 * (√c / 2) ^ 3 * 1 * 1 := by gcongr
          _ = 4 * (√c / 2) ^ 3 := by ring
    refine ⟨max |c / 2| (max (√(|c| * |c / 2| ^ 2 + 2 * |c / 2| ^ 3)) (4 * (√c / 2) ^ 3)),
      fun y => ⟨?_, ?_⟩⟩
    · exact max_le_max (fb y) ((db y).trans (le_max_left _ _))
    · exact max_le_max (gb y).1 ((gb y).2.trans (le_max_right _ _))
  have hVs : ContDiff ℝ 1 V :=
    contDiff_snd.prodMk ((contDiff_const.mul contDiff_fst).sub
      (contDiff_const.mul (contDiff_fst.pow 2)))
  obtain ⟨K, hK⟩ := hVs.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : ℝ × ℝ) R) (isCompact_closedBall _ _)
  have dg1 : ∀ y, HasDerivAt g (deriv g y) y := fun y =>
    ((contDiff_profile _ _ (n := 1)).differentiable one_ne_zero y).hasDerivAt
  have dg2 : ∀ y, HasDerivAt (deriv g) (deriv (deriv g) y) y := fun y => by
    have := (contDiff_profile (√c / 2) x₁ (n := 2)).differentiable_iteratedDeriv 1 (by norm_num)
    rw [iteratedDeriv_one] at this
    exact (this y).hasDerivAt
  have g0 : g x₁ = c / 2 := by
    rw [hg, profile_eq c x₁ hc.le]
    simp
  have gs : deriv g x₁ = 0 := by
    rw [g1]
    simp
  have uniq := ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => Metric.closedBall 0 R)
    (K := K) (f := fun y => (f y, deriv f y)) (g := fun y => (g y, deriv g y)) (t₀ := x₁)
    (fun _ => hK)
    (fun y => ⟨(d1 y).prodMk ((d2 y).congr_deriv (second y)),
      mem_closedBall_zero_iff.2 (hR y).1⟩)
    (fun y => ⟨(dg1 y).prodMk ((dg2 y).congr_deriv (gsecond y)),
      mem_closedBall_zero_iff.2 (hR y).2⟩)
    (by rw [value, slope, g0, gs])
  have h := congrArg Prod.fst (congrFun uniq x)
  change f x = g x at h
  rw [h, hg, profile_eq c x₁ hc.le]

end PhysicsMath.ClassicalFieldTheory.KortewegDeVries

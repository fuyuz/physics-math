module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Order.IntermediateValue
public import PhysicsMath.ClassicalFieldTheory.KortewegDeVries.Basic
public import PhysicsMath.Mathematics.SechDerivatives
public import PhysicsMath.Mathematics.AutonomousUniqueness

/-!
# The solitary waves of the equation of Korteweg and de Vries

`u = (c/2) / cosh² (½ √c (x - c t - x₀))` is a solution for every `c ≥ 0`: a wave of the height
`c/2` that travels with the speed `c` without change of form, so that higher waves are faster and
narrower. **There are no other solitary waves**: a travelling wave that vanishes with two
derivatives far ahead is one of these. All statements are exact statements about the equation; for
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
- J. Scott Russell, *Report on waves*, Report of the 14th Meeting of the British Association for
  the Advancement of Science, 311 (1844)
- J. Boussinesq, *Théorie des ondes et des remous qui se propagent le long d'un canal
  rectangulaire horizontal*, J. Math. Pures Appl. **17**, 55 (1872)
- Lord Rayleigh, *On waves*, Phil. Mag. **1**, 257 (1876)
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

/-- A travelling wave that vanishes far away solves `f'' = c f - 3 f²` and
`f'² = c f² - 2 f³`: the two integrals of the travelling equation. -/
private theorem travelling_first_integrals {f : ℝ → ℝ} {c : ℝ} (hf : ContDiff ℝ 3 f)
    (hsol : IsKdVSolution fun p => f (p.1 - c * p.2)) (ht : Tendsto f atTop (𝓝 0))
    (ht1 : Tendsto (deriv f) atTop (𝓝 0)) (ht2 : Tendsto (deriv (deriv f)) atTop (𝓝 0)) :
    (∀ x, deriv (deriv f) x = c * f x - 3 * f x ^ 2) ∧
      ∀ x, deriv f x ^ 2 = c * f x ^ 2 - 2 * f x ^ 3 := by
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
  exact ⟨second, first⟩

/-- A function that is positive and grows at a rate of at least `a > 0` cannot exist on a whole
half-line to the left. -/
private theorem false_of_pos_of_le_deriv {g g' : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hg : ∀ x ≤ 0, HasDerivAt g (g' x) x) (h0 : ∀ x ≤ 0, 0 < g x) (h1 : ∀ x ≤ 0, a ≤ g' x) :
    False := by
  have hx : -(g 0 / a) ≤ 0 := neg_nonpos.2 (div_nonneg (h0 0 le_rfl).le ha.le)
  have h := (convex_Iic (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv (f := g) (C := a)
    (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (hg x (interior_subset hx)).deriv ▸ h1 x (interior_subset hx))
    _ hx 0 self_mem_Iic hx
  rw [zero_sub, neg_neg, mul_div_cancel₀ _ ha.ne'] at h
  linarith [h0 _ hx]

/-- A solitary wave that is not zero vanishes nowhere: at a zero its slope vanishes too, and the
solution with these data is zero. -/
private theorem travelling_ne_zero {f : ℝ → ℝ} {c : ℝ} (hf : ContDiff ℝ 3 f) (h0 : f ≠ 0)
    (second : ∀ x, deriv (deriv f) x = c * f x - 3 * f x ^ 2)
    (first : ∀ x, deriv f x ^ 2 = c * f x ^ 2 - 2 * f x ^ 3) (b : ℝ) : f b ≠ 0 := by
  intro hb
  have slope : deriv f b = 0 := by
    refine (pow_eq_zero_iff two_ne_zero).1 ?_
    rw [first, hb]
    ring
  have d1 : ∀ x, HasDerivAt f (deriv f x) x := fun x =>
    (hf.differentiable (by simp) x).hasDerivAt
  have d2 : ∀ x, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x => by
    have := hf.differentiable_iteratedDeriv 1 (by norm_num)
    rw [iteratedDeriv_one] at this
    exact (this x).hasDerivAt
  have uniq := eq_of_hasDerivAt_contDiff (V := fun y : ℝ × ℝ => (y.2, c * y.1 - 3 * y.1 ^ 2))
    (contDiff_snd.prodMk ((contDiff_const.mul contDiff_fst).sub
      (contDiff_const.mul (contDiff_fst.pow 2))))
    (f := fun y => (f y, deriv f y)) (g := fun _ => (0, 0)) (t₀ := b)
    (fun y => (d1 y).prodMk ((d2 y).congr_deriv (second y)))
    (fun y => (hasDerivAt_const y ((0 : ℝ), (0 : ℝ))).congr_deriv (by simp [Prod.ext_iff]))
    (by rw [hb, slope])
  exact h0 (funext fun x => congrArg Prod.fst (congrFun uniq x))

/-- A solitary wave that is not zero is nowhere negative: a negative wave would blow up at a finite
distance. -/
private theorem travelling_pos {f : ℝ → ℝ} {c : ℝ} (hf : ContDiff ℝ 3 f)
    (ne : ∀ x, f x ≠ 0) (first : ∀ x, deriv f x ^ 2 = c * f x ^ 2 - 2 * f x ^ 3)
    (ht : Tendsto f atTop (𝓝 0)) (x : ℝ) : 0 < f x := by
  refine (ne x).lt_or_gt.resolve_left fun hx => ?_
  have neg : ∀ y, f y < 0 := fun y => (ne y).lt_or_gt.resolve_right fun hy => by
    obtain ⟨z, hz⟩ := intermediate_value_univ x y hf.continuous ⟨hx.le, hy.le⟩
    exact ne z hz
  have le : ∀ y, f y ≤ c / 2 := fun y => by
    have h : 0 ≤ f y ^ 2 * (c - 2 * f y) := by linear_combination sq_nonneg (deriv f y) + first y
    have := nonneg_of_mul_nonneg_right h (pow_two_pos_of_ne_zero (ne y))
    linarith
  have hc : 0 ≤ c := by
    have := le_of_tendsto' ht le
    linarith
  have bound : ∀ y, 2 * (-f y) ^ 3 ≤ deriv f y ^ 2 := fun y => by
    rw [first]
    linear_combination mul_nonneg hc (sq_nonneg (f y))
  have d1 : ∀ y, HasDerivAt f (deriv f y) y := fun y =>
    (hf.differentiable (by simp) y).hasDerivAt
  have cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have dne : ∀ y, deriv f y ≠ 0 := fun y h => by
    have := bound y
    rw [h] at this
    have := pow_pos (neg_pos.2 (neg y)) 3
    linarith
  have dpos : ∀ y, 0 < deriv f y := fun y => (dne y).lt_or_gt.resolve_left fun hy => by
    have anti : Antitone f := antitone_of_deriv_nonpos (fun z => (d1 z).differentiableAt) fun z =>
      le_of_not_gt fun hz => by
        obtain ⟨w, hw⟩ := intermediate_value_univ y z cont ⟨hy.le, hz.le⟩
        exact dne w hw
    exact (neg 0).not_ge (le_of_tendsto ht ((eventually_ge_atTop 0).mono fun z hz => anti hz))
  -- `1/√(-f)` is positive and grows at least at the rate `1/2`
  have root : ∀ y, 0 < √(-f y) := fun y => sqrt_pos.2 (neg_pos.2 (neg y))
  have sq : ∀ y, √(-f y) ^ 2 = -f y := fun y => sq_sqrt (neg_nonneg.2 (neg y).le)
  refine false_of_pos_of_le_deriv (g := fun y => (√(-f y))⁻¹)
    (g' := fun y => deriv f y / (2 * √(-f y) ^ 3)) one_half_pos (fun y _ => ?_)
    (fun y _ => inv_pos.2 (root y)) fun y _ => ?_
  · refine (((d1 y).neg.sqrt (neg_pos.2 (neg y)).ne').inv (root y).ne').congr_deriv ?_
    have := (root y).ne'
    rw [Pi.neg_apply]
    field_simp
  · rw [le_div_iff₀ (mul_pos two_pos (pow_pos (root y) 3))]
    have h : (√(-f y) ^ 3) ^ 2 ≤ deriv f y ^ 2 := by
      have := bound y
      have := pow_pos (neg_pos.2 (neg y)) 3
      rw [← pow_mul, mul_comm, pow_mul, sq]
      linarith
    have := pow_le_pow_iff_left₀ (pow_pos (root y) 3).le (dpos y).le two_ne_zero |>.1 h
    linarith

/-- A solitary wave that is not zero has a crest: a point where the slope vanishes, the value is
`c / 2`, and the speed is positive. -/
private theorem travelling_crest {f : ℝ → ℝ} {c : ℝ} (hf : ContDiff ℝ 3 f)
    (pos : ∀ x, 0 < f x) (first : ∀ x, deriv f x ^ 2 = c * f x ^ 2 - 2 * f x ^ 3)
    (ht : Tendsto f atTop (𝓝 0)) : ∃ x₁, deriv f x₁ = 0 ∧ f x₁ = c / 2 ∧ 0 < c := by
  have value : ∀ x, deriv f x = 0 → f x = c / 2 := fun x h => by
    have h' := first x
    rw [h] at h'
    have : f x ^ 2 * (c - 2 * f x) = 0 := by linear_combination -h'
    have := (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 (pos x).ne')
    linarith
  obtain ⟨x₁, hx⟩ : ∃ x₁, deriv f x₁ = 0 := by
    by_contra! dne
    have d1 : ∀ y, HasDerivAt f (deriv f y) y := fun y =>
      (hf.differentiable (by simp) y).hasDerivAt
    have cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
    have dneg : ∀ y, deriv f y < 0 := fun y => (dne y).lt_or_gt.resolve_right fun hy => by
      have mono : Monotone f := monotone_of_deriv_nonneg (fun z => (d1 z).differentiableAt)
        fun z => le_of_not_gt fun hz => by
          obtain ⟨w, hw⟩ := intermediate_value_univ z y cont ⟨hz.le, hy.le⟩
          exact dne w hw
      exact (pos 0).not_ge (ge_of_tendsto ht ((eventually_ge_atTop 0).mono fun z hz => mono hz))
    have anti : Antitone f := antitone_of_deriv_nonpos (fun z => (d1 z).differentiableAt)
      fun z => (dneg z).le
    -- `k = √(c - 2 f)` is positive and `k' = f`, which is at least `f 0` to the left of `0`
    have gap : ∀ y, 0 < c - 2 * f y := fun y => by
      have h : 0 < f y ^ 2 * (c - 2 * f y) := by
        linear_combination sq_pos_of_ne_zero (dne y) + first y
      exact pos_of_mul_pos_right h (sq_nonneg _)
    have slope : ∀ y, deriv f y = -(f y * √(c - 2 * f y)) := fun y => by
      have h : deriv f y ^ 2 = (f y * √(c - 2 * f y)) ^ 2 := by
        rw [mul_pow, sq_sqrt (gap y).le, first]
        ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
      · exact absurd (h ▸ dneg y)
          (not_lt.2 (mul_nonneg (pos y).le (sqrt_nonneg _)))
      · exact h
    refine false_of_pos_of_le_deriv (g := fun y => √(c - 2 * f y)) (g' := f) (pos 0)
      (fun y _ => ?_) (fun y _ => sqrt_pos.2 (gap y)) fun y hy => anti hy
    refine ((((d1 y).const_mul 2).const_sub c).sqrt (gap y).ne').congr_deriv ?_
    have := (sqrt_pos.2 (gap y)).ne'
    rw [slope]
    field_simp
  refine ⟨x₁, hx, value x₁ hx, ?_⟩
  have := pos x₁
  rw [value x₁ hx] at this
  linarith

/-- **There are no other solitary waves**: if a travelling wave `f (x - c t)`, not zero, solves
the equation and `f`, `f'`, `f''` vanish far ahead, as `x → ∞`, then `c > 0` and `f` is the profile
of a solitary wave. Nothing is assumed about the other side. -/
theorem eq_kdvSoliton_of_travelling {f : ℝ → ℝ} {c : ℝ}
    (hsol : IsKdVSolution fun p => f (p.1 - c * p.2)) (h0 : f ≠ 0)
    (ht : Tendsto f atTop (𝓝 0))
    (ht1 : Tendsto (deriv f) atTop (𝓝 0)) (ht2 : Tendsto (deriv (deriv f)) atTop (𝓝 0)) :
    0 < c ∧ ∃ x₀, ∀ x, f x = c / 2 / cosh (√c / 2 * (x - x₀)) ^ 2 := by
  have hf : ContDiff ℝ 3 f := by
    have h := hsol.contDiff.comp
      (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))) : ContDiff ℝ 3 fun x : ℝ => (x, (0 : ℝ)))
    simpa [Function.comp_def] using h
  obtain ⟨second, first⟩ := travelling_first_integrals hf hsol ht ht1 ht2
  have pos := travelling_pos hf (travelling_ne_zero hf h0 second first) first ht
  obtain ⟨x₁, slope, value, hc⟩ := travelling_crest hf pos first ht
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
  have d1 : ∀ y, HasDerivAt f (deriv f y) y := fun y =>
    (hf.differentiable (by simp) y).hasDerivAt
  have d2 : ∀ y, HasDerivAt (deriv f) (deriv (deriv f) y) y := fun y => by
    have := hf.differentiable_iteratedDeriv 1 (by norm_num)
    rw [iteratedDeriv_one] at this
    exact (this y).hasDerivAt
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
  have uniq := eq_of_hasDerivAt_contDiff (V := fun y : ℝ × ℝ => (y.2, c * y.1 - 3 * y.1 ^ 2))
    (contDiff_snd.prodMk ((contDiff_const.mul contDiff_fst).sub
      (contDiff_const.mul (contDiff_fst.pow 2))))
    (f := fun y => (f y, deriv f y)) (g := fun y => (g y, deriv g y)) (t₀ := x₁)
    (fun y => (d1 y).prodMk ((d2 y).congr_deriv (second y)))
    (fun y => (dg1 y).prodMk ((dg2 y).congr_deriv (gsecond y)))
    (by rw [value, slope, g0, gs])
  have h : f x = g x := congrArg Prod.fst (congrFun uniq x)
  rw [h, hg, profile_eq c x₁ hc.le]

end PhysicsMath.ClassicalFieldTheory.KortewegDeVries

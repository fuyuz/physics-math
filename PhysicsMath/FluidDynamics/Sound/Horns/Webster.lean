module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.LinearOscillator

/-!
# Horns: the equation of Webster

In a horn with the cross-section `S(x)` the amplitude `p(x)` of a tone with `k = ω/c` obeys
`(S p')'/S + k² p = 0`. In the exponential horn `S = S₀e^{2mx}` the function `√S p`, whose square is
the power through the cross-section up to a factor, obeys `q'' + (k² - m²) q = 0`: a solution that
stays bounded along the whole axis exists exactly for `k ≥ |m|`, that is from the cutoff
`ω = |m| c` on. In the cone `S = x²` the solutions are the spherical waves
`(a cos kx + b sin kx)/x`.

## Physical assumptions
- The equation of Webster: the pressure depends on the distance along the axis only, and the
  cross-section changes slowly (an **approximation** and an input; it is not derived here from the
  equations of sound in three dimensions).

## Main definitions
- `IsHornWave S k s p`

## Main results
- `exponentialHorn_exists_bounded_iff`, `exponentialHorn_solution`
- `isHornWave_cone_iff`

## Not covered
The radiation from the mouth, other shapes.

## References
- A. G. Webster, *Acoustical Impedance and the Theory of Horns and of the Phonograph*, Proc. Natl.
  Acad. Sci. USA **5**, 275 (1919), doi 10.1073/pnas.5.7.275
-/

@[expose] public section

open Set Real PhysicsMath.Mathematics

namespace PhysicsMath.FluidDynamics.Sound

/-- A solution of the **equation of Webster** `(S p')'/S + k² p = 0` on the open set `s`. -/
structure IsHornWave (S : ℝ → ℝ) (k : ℝ) (s : Set ℝ) (p : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 2 p s
  equation : ∀ x ∈ s, deriv (fun y => S y * deriv p y) x / S x + k ^ 2 * p x = 0

variable {S₀ m k : ℝ} {p : ℝ → ℝ}

/-- The cross-section `S₀e^{2mx}` of the exponential horn. -/
noncomputable def exponentialHorn (S₀ m x : ℝ) : ℝ := S₀ * exp (2 * m * x)

private theorem hasDerivAt_expm (m x : ℝ) :
    HasDerivAt (fun x => exp (m * x)) (m * exp (m * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id' x).const_mul m).exp

/-- In the exponential horn the equation is `p'' + 2mp' + k²p = 0`. -/
private theorem horn_lhs (hS : S₀ ≠ 0) (hp : ContDiff ℝ 2 p) (x : ℝ) :
    deriv (fun y => exponentialHorn S₀ m y * deriv p y) x / exponentialHorn S₀ m x
      = deriv (deriv p) x + 2 * m * deriv p x := by
  have h2 : HasDerivAt (deriv p) (deriv (deriv p) x) x :=
    ((hp.deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt
  have h := ((hasDerivAt_expm (2 * m) x).const_mul S₀).mul h2
  have e : (fun y => exponentialHorn S₀ m y * deriv p y)
      = (fun y => S₀ * exp (2 * m * y)) * deriv p := rfl
  rw [e, h.deriv, exponentialHorn]
  have := (exp_pos (2 * m * x)).ne'
  field_simp
  ring

/-- `√S p = √S₀ e^{mx} p` in the exponential horn. -/
private theorem sqrt_horn (hS : 0 ≤ S₀) (x : ℝ) :
    √(exponentialHorn S₀ m x) = √S₀ * exp (m * x) := by
  rw [exponentialHorn, sqrt_mul hS, show 2 * m * x = m * x + m * x by ring, exp_add,
    sqrt_mul_self (exp_pos _).le]

/-- **The waves of the exponential horn at and above the cutoff** (`k² ≥ m²`; at
`k² = m²` the term with `b` vanishes):
`p = e^{-mx}(a cos κx + b sin κx)` with `κ = √(k² - m²)`. -/
theorem exponentialHorn_solution (hS : S₀ ≠ 0) (hk : m ^ 2 ≤ k ^ 2) (a b : ℝ) :
    IsHornWave (exponentialHorn S₀ m) k univ fun x =>
      exp (-m * x) * (a * cos (√(k ^ 2 - m ^ 2) * x) + b * sin (√(k ^ 2 - m ^ 2) * x)) := by
  set κ := √(k ^ 2 - m ^ 2) with hκ
  have hκ2 : κ ^ 2 = k ^ 2 - m ^ 2 := sq_sqrt (sub_nonneg.2 hk)
  set p : ℝ → ℝ := fun x => exp (-m * x) * (a * cos (κ * x) + b * sin (κ * x)) with hp
  have hpc : ContDiff ℝ 2 p := by fun_prop
  have hd : ∀ a b x : ℝ, HasDerivAt
      (fun x => exp (-m * x) * (a * cos (κ * x) + b * sin (κ * x)))
      (exp (-m * x) * ((b * κ - m * a) * cos (κ * x) + (-(a * κ) - m * b) * sin (κ * x))) x := by
    intro a b x
    have hl := (hasDerivAt_id' x).const_mul κ
    refine ((hasDerivAt_expm (-m) x).mul ((hl.cos.const_mul a).add
      (hl.sin.const_mul b))).congr_deriv ?_
    simp only [Pi.add_apply]
    ring
  have h1 : deriv p = fun x => exp (-m * x) * ((b * κ - m * a) * cos (κ * x)
      + (-(a * κ) - m * b) * sin (κ * x)) := funext fun x => (hd a b x).deriv
  refine ⟨hpc.contDiffOn, fun x _ => ?_⟩
  rw [horn_lhs hS hpc, h1, (hd _ _ x).deriv]
  simp only [hp]
  linear_combination (-(exp (-m * x) * (a * cos (κ * x) + b * sin (κ * x)))) * hκ2

/-- **The cutoff**: the exponential horn has a wave `p ≠ 0` with `√S p` bounded along the whole
axis exactly if `|m| ≤ |k|`. -/
theorem exponentialHorn_exists_bounded_iff (hS : 0 < S₀) :
    (∃ p : ℝ → ℝ, IsHornWave (exponentialHorn S₀ m) k univ p ∧ p ≠ 0 ∧
      ∃ C, ∀ x, |√(exponentialHorn S₀ m x) * p x| ≤ C) ↔ |m| ≤ |k| := by
  rw [← sq_le_sq]
  constructor
  · rintro ⟨p, hp, hne, C, hC⟩
    by_contra hlt
    rw [not_le] at hlt
    have hpc : ContDiff ℝ 2 p := contDiffOn_univ.1 hp.contDiffOn
    set q : ℝ → ℝ := fun x => exp (m * x) * p x with hq
    set q' : ℝ → ℝ := fun x => exp (m * x) * (m * p x + deriv p x) with hq'
    have hp1 : ∀ x, HasDerivAt p (deriv p x) x := fun x =>
      (hpc.differentiable two_ne_zero x).hasDerivAt
    have hp2 : ∀ x, HasDerivAt (deriv p) (deriv (deriv p) x) x := fun x =>
      ((hpc.deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt
    have dq : ∀ x, HasDerivAt q (q' x) x := fun x => by
      refine ((hasDerivAt_expm m x).mul (hp1 x)).congr_deriv ?_
      simp only [hq']
      ring
    have dq' : ∀ x, HasDerivAt q' (-(k ^ 2 - m ^ 2) * q x) x := fun x => by
      have e := hp.equation x (mem_univ x)
      rw [horn_lhs hS.ne' hpc] at e
      refine ((hasDerivAt_expm m x).mul (((hp1 x).const_mul m).add (hp2 x))).congr_deriv ?_
      simp only [hq, Pi.add_apply]
      linear_combination (exp (m * x)) * e
    have hμ : k ^ 2 - m ^ 2 < 0 := sub_neg.2 hlt
    set κ := √(-(k ^ 2 - m ^ 2)) with hκ
    have hκ0 : 0 < κ := sqrt_pos.2 (neg_pos.2 hμ)
    set A := (q 0 + q' 0 / κ) / 2 with hA
    set B := (q 0 - q' 0 / κ) / 2 with hB
    have hsol : ∀ x, q x = A * exp (κ * x) + B * exp (-(κ * x)) := fun x => by
      rw [eq_cosMode_add_sinMode dq dq' x, cosMode_of_neg hμ, sinMode_of_neg hμ, ← hκ]
      simp only [cosh_eq, sinh_eq, hA, hB]
      ring
    have hbound : ∀ x, |q x| ≤ C / √S₀ := fun x => by
      have h := hC x
      rw [sqrt_horn hS.le, mul_assoc, abs_mul, abs_of_nonneg (sqrt_nonneg _), mul_comm] at h
      exact (le_div_iff₀ (sqrt_pos.2 hS)).2 h
    -- a growing exponential cannot be bounded
    have hzero : ∀ A B κ : ℝ, 0 < κ → (∀ x, |A * exp (κ * x) + B * exp (-(κ * x))| ≤ C / √S₀) →
        A = 0 := by
      intro A B κ hκ h
      have ht : Filter.Tendsto (fun x => exp (-(κ * x))) Filter.atTop (nhds 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop hκ)
      have h1 : Filter.Tendsto (fun x => (A * exp (κ * x) + B * exp (-(κ * x))) * exp (-(κ * x)))
          Filter.atTop (nhds 0) := by
        refine squeeze_zero_norm (a := fun x => C / √S₀ * exp (-(κ * x))) (fun x => ?_)
          (by simpa using ht.const_mul (C / √S₀))
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_mul_of_nonneg_right (h x) (exp_pos _).le
      have h2 : Filter.Tendsto (fun x => A + B * (exp (-(κ * x)) * exp (-(κ * x)))) Filter.atTop
          (nhds 0) := by
        refine h1.congr fun x => ?_
        have e : exp (κ * x) * exp (-(κ * x)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
        linear_combination A * e
      have h3 := ((ht.mul ht).const_mul B).const_add A
      rw [mul_zero, mul_zero, add_zero] at h3
      exact tendsto_nhds_unique h3 h2
    have hA0 : A = 0 := hzero A B κ hκ0 fun x => hsol x ▸ hbound x
    have hB0 : B = 0 := hzero B A κ hκ0 fun x => by
      have h := hbound (-x)
      rwa [hsol (-x), mul_neg, neg_neg, add_comm] at h
    refine hne (funext fun x => ?_)
    have h := hsol x
    rw [hA0, hB0, zero_mul, zero_mul, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (exp_pos _).ne'
  · intro hk
    refine ⟨_, exponentialHorn_solution hS.ne' hk 1 0, fun h => ?_, √S₀, fun x => ?_⟩
    · have := congrFun h 0
      simp at this
    · rw [sqrt_horn hS.le]
      have e : √S₀ * exp (m * x) * (exp (-m * x) * (1 * cos (√(k ^ 2 - m ^ 2) * x)
            + 0 * sin (√(k ^ 2 - m ^ 2) * x))) = √S₀ * cos (√(k ^ 2 - m ^ 2) * x) := by
        have h : exp (m * x) * exp (-m * x) = 1 := by
          rw [← exp_add, neg_mul, add_neg_cancel, exp_zero]
        linear_combination (√S₀ * cos (√(k ^ 2 - m ^ 2) * x)) * h
      rw [e, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)

/-- **The cone**: with `S = x²` the waves are the spherical waves `(a cos kx + b sin kx)/x`. -/
theorem isHornWave_cone_iff (hk : k ≠ 0) :
    IsHornWave (fun x => x ^ 2) k (Ioi 0) p ↔
      ∃ a b : ℝ, EqOn p (fun x => (a * cos (k * x) + b * sin (k * x)) / x) (Ioi 0) := by
  have hl : ∀ x : ℝ, HasDerivAt (fun x => k * x) k x := fun x => by
    simpa using (hasDerivAt_id' x).const_mul k
  constructor
  · intro hp
    have hp1 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt p (deriv p x) x := fun x hx =>
      ((hp.contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt two_ne_zero).hasDerivAt
    have hp2 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (deriv p) (deriv (deriv p) x) x := fun x hx => by
      have h := (hp.contDiffOn.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num))
      exact ((h.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt
    -- `w = x p` obeys `w'' = -k² w`
    set w : ℝ → ℝ := fun x => x * p x with hw
    set w' : ℝ → ℝ := fun x => p x + x * deriv p x with hw'
    have dw : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt w (w' x) x := fun x hx => by
      refine ((hasDerivAt_id' x).mul (hp1 x hx)).congr_deriv ?_
      simp only [hw', one_mul]
    have dw' : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt w' (-k ^ 2 * w x) x := fun x hx => by
      have hx0 : x ≠ 0 := (show 0 < x from hx).ne'
      have e := hp.equation x hx
      have hS : HasDerivAt (fun y => y ^ 2 * deriv p y)
          (2 * x * deriv p x + x ^ 2 * deriv (deriv p) x) x := by
        refine ((hasDerivAt_pow 2 x).mul (hp2 x hx)).congr_deriv ?_
        simp
      rw [hS.deriv] at e
      refine ((hp1 x hx).add ((hasDerivAt_id' x).mul (hp2 x hx))).congr_deriv ?_
      field_simp at e
      simp only [hw, one_mul]
      linear_combination e
    set E : ℝ → ℝ := fun x => w x * cos (k * x) - w' x * sin (k * x) / k with hE
    set F : ℝ → ℝ := fun x => w x * sin (k * x) + w' x * cos (k * x) / k with hF
    have dE : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt E 0 x := fun x hx => by
      refine (((dw x hx).mul (hl x).cos).sub
        (((dw' x hx).mul (hl x).sin).div_const k)).congr_deriv ?_
      field_simp
      ring
    have dF : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F 0 x := fun x hx => by
      refine (((dw x hx).mul (hl x).sin).add
        (((dw' x hx).mul (hl x).cos).div_const k)).congr_deriv ?_
      field_simp
      ring
    have hconst : ∀ {G : ℝ → ℝ}, (∀ x ∈ Ioi (0 : ℝ), HasDerivAt G 0 x) →
        ∀ x ∈ Ioi (0 : ℝ), G x = G 1 := fun {G} hG x hx =>
      isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected
        (fun y hy => (hG y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hG y hy).deriv) hx (mem_Ioi.2 one_pos)
    refine ⟨E 1, F 1, fun x hx => ?_⟩
    have hx0 : x ≠ 0 := (show 0 < x from hx).ne'
    have e : E 1 * cos (k * x) + F 1 * sin (k * x) = w x := by
      rw [← hconst dE x hx, ← hconst dF x hx]
      simp only [hE, hF]
      linear_combination (w x) * cos_sq_add_sin_sq (k * x)
    change p x = (E 1 * cos (k * x) + F 1 * sin (k * x)) / x
    rw [e, hw, mul_div_cancel_left₀ _ hx0]
  · rintro ⟨a, b, h⟩
    set g : ℝ → ℝ := fun x => (a * cos (k * x) + b * sin (k * x)) / x with hg
    have hgc : ContDiffOn ℝ 2 g (Ioi 0) := by
      refine ContDiffOn.div (by fun_prop) contDiffOn_id fun x hx => (show 0 < x from hx).ne'
    have hev : ∀ x ∈ Ioi (0 : ℝ), p =ᶠ[nhds x] g := fun x hx =>
      h.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx)
    refine ⟨hgc.congr h, fun x hx => ?_⟩
    have hx0 : x ≠ 0 := (show 0 < x from hx).ne'
    -- `x² p'` near `x`
    set N : ℝ → ℝ := fun x => (-(a * k) * sin (k * x) + b * k * cos (k * x)) * x
      - (a * cos (k * x) + b * sin (k * x)) with hN
    have hflux : (fun y => y ^ 2 * deriv p y) =ᶠ[nhds x] N := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      have hy0 : y ≠ 0 := (show 0 < y from hy).ne'
      have hd : HasDerivAt g (N y / y ^ 2) y := by
        have hn := (((hl y).cos.const_mul a).add ((hl y).sin.const_mul b))
        refine (hn.div (hasDerivAt_id' y) hy0).congr_deriv ?_
        simp only [hN, Pi.add_apply]
        ring
      rw [(hev y hy).deriv_eq, hd.deriv, mul_div_cancel₀ _ (pow_ne_zero 2 hy0)]
    have dN : HasDerivAt N (-k ^ 2 * (a * cos (k * x) + b * sin (k * x)) * x) x := by
      have h1 := (((hl x).sin.const_mul (-(a * k))).add ((hl x).cos.const_mul (b * k))).mul
        (hasDerivAt_id' x)
      have h2 := ((hl x).cos.const_mul a).add ((hl x).sin.const_mul b)
      refine (h1.sub h2).congr_deriv ?_
      simp only [Pi.add_apply]
      ring
    rw [hflux.deriv_eq, dN.deriv, h hx]
    simp only [hg]
    field_simp
    ring

end PhysicsMath.FluidDynamics.Sound

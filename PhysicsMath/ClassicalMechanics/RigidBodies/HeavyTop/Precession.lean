module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.ClassicalMechanics.RigidBodies.HeavyTop.Conservation

/-!
# Steady precession of the symmetric top

A symmetric top (`I₁ = I₂`, `d = M g ρ = λ e₃`, `λ = M g ℓ`) can precess with a constant nutation
angle `θ` and a constant rate of precession `p = φ̇`. The body then turns about its axis with the
constant rate `ψ̇`, and the spin component of the angular velocity is `Ω₃ = ψ̇ + p cos θ`. In the
body frame

`Γ = (sin θ sin ψ̇t, sin θ cos ψ̇t, cos θ)`, `Ω = p Γ + ψ̇ e₃`, `ψ̇ = Ω₃ - p cos θ`.

This is a solution exactly if `I₁ cos θ p² - I₃ Ω₃ p + λ = 0` (for `sin θ ≠ 0`). Hence for
`cos θ > 0` such a precession exists exactly if `(I₃ Ω₃)² ≥ 4 I₁ λ cos θ`, and for fast spin the
slower of the two rates tends to `λ/(I₃ Ω₃)`.

## Physical assumptions
- The equations `IsHeavyTop`, derived from Newton's laws in `HeavyTop/Equations.lean`.

No friction at the support, no rolling or sliding tip, no air resistance.

## Main results
- `isHeavyTop_steady_iff`: the condition for the explicit solution
- `steady_condition_of_precession`: every motion with constant `θ` and `p` satisfies it
- `exists_steady_rate_iff`: existence of a rate
- `isRoot_slowRate`, `tendsto_slowRate`: the slow precession

## References
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Springer, 2nd ed. 1989, §30
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §35
-/

@[expose] public section

open Real Set Filter
open scoped InnerProductSpace Topology

namespace PhysicsMath.ClassicalMechanics.RigidBodies

open Kepler

variable {I : Space →L[ℝ] Space} {J : Fin 3 → ℝ} {lam θ p W : ℝ} {s : Set ℝ} {Ω Γ : ℝ → Space}

/-- The direction of the vertical in the body frame during a steady precession. -/
noncomputable def steadyVertical (θ p W t : ℝ) : Space :=
  WithLp.toLp 2 ![sin θ * sin ((W - p * cos θ) * t), sin θ * cos ((W - p * cos θ) * t), cos θ]

/-- The angular velocity `Ω = p Γ + ψ̇ e₃` during a steady precession. -/
noncomputable def steadyVelocity (θ p W t : ℝ) : Space :=
  WithLp.toLp 2 ![p * (sin θ * sin ((W - p * cos θ) * t)),
    p * (sin θ * cos ((W - p * cos θ) * t)), W]

theorem norm_steadyVertical (θ p W t : ℝ) : ‖steadyVertical θ p W t‖ = 1 := by
  have h : ‖steadyVertical θ p W t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (sin θ * sin ((W - p * cos θ) * t)) ^ 2 + (sin θ * cos ((W - p * cos θ) * t)) ^ 2
      + cos θ ^ 2 = 1
    linear_combination sin θ ^ 2 * sin_sq_add_cos_sq ((W - p * cos θ) * t)
      + sin_sq_add_cos_sq θ
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

private theorem hasDerivAt_toLp {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun r => (WithLp.toLp 2 ![f r, g r, h r] : Space))
      (WithLp.toLp 2 ![f', g', h']) t := by
  have h1 : HasDerivAt (fun r i => ![f r, g r, h r] i) (fun i => ![f', g', h'] i) t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hf
    · exact hg
    · exact hh
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t h1

/-- **Steady precession**: for `sin θ ≠ 0` the explicit motion solves the equations of the
symmetric top exactly if `I₁ cos θ p² - I₃ Ω₃ p + λ = 0`. -/
theorem isHeavyTop_steady_iff (hI : HasPrincipalMoments I J) (hsym : J 1 = J 0)
    (hθ : sin θ ≠ 0) :
    IsHeavyTop I (lam • unit 2) univ (steadyVelocity θ p W) (steadyVertical θ p W)
      ↔ J 0 * cos θ * p ^ 2 - J 2 * W * p + lam = 0 := by
  set q := W - p * cos θ with hq
  have hlin : ∀ t : ℝ, HasDerivAt (fun r => q * r) q t := fun t => by
    simpa using (hasDerivAt_id t).const_mul q
  have hΩ : ∀ t, HasDerivAt (steadyVelocity θ p W)
      (WithLp.toLp 2 ![p * (sin θ * (cos (q * t) * q)), p * (sin θ * (-sin (q * t) * q)), 0]) t :=
    fun t => hasDerivAt_toLp (((hlin t).sin.const_mul (sin θ)).const_mul p)
      (((hlin t).cos.const_mul (sin θ)).const_mul p) (hasDerivAt_const t W)
  have hΓ : ∀ t, HasDerivAt (steadyVertical θ p W)
      (cross (steadyVertical θ p W t) (steadyVelocity θ p W t)) t := by
    intro t
    refine (hasDerivAt_toLp ((hlin t).sin.const_mul (sin θ)) ((hlin t).cos.const_mul (sin θ))
      (hasDerivAt_const t (cos θ))).congr_deriv ?_
    ext i
    fin_cases i
    · change _ = cross (steadyVertical θ p W t) (steadyVelocity θ p W t) 0
      rw [cross_apply_zero]
      change sin θ * (cos (q * t) * q) = sin θ * cos (q * t) * W
        - cos θ * (p * (sin θ * cos (q * t)))
      rw [hq]
      ring
    · change _ = cross (steadyVertical θ p W t) (steadyVelocity θ p W t) 1
      rw [cross_apply_one]
      change sin θ * (-sin (q * t) * q) = cos θ * (p * (sin θ * sin (q * t)))
        - sin θ * sin (q * t) * W
      rw [hq]
      ring
    · change _ = cross (steadyVertical θ p W t) (steadyVelocity θ p W t) 2
      rw [cross_apply_two]
      change (0 : ℝ) = sin θ * sin (q * t) * (p * (sin θ * cos (q * t)))
        - sin θ * cos (q * t) * (p * (sin θ * sin (q * t)))
      ring
  have key : ∀ t : ℝ, I (WithLp.toLp 2
        ![p * (sin θ * (cos (q * t) * q)), p * (sin θ * (-sin (q * t) * q)), 0])
        + cross (steadyVelocity θ p W t) (I (steadyVelocity θ p W t))
        - cross (steadyVertical θ p W t) (lam • unit 2)
      = (-(J 0 * cos θ * p ^ 2 - J 2 * W * p + lam) * sin θ) •
        WithLp.toLp 2 ![cos (q * t), -sin (q * t), 0] := by
    intro t
    ext i
    fin_cases i
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Fin.zero_eta,
        cross_apply_zero, hI.apply, hsym]
      simp [steadyVelocity, steadyVertical, ← hq]
      rw [hq]
      ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Fin.mk_one,
        cross_apply_one, hI.apply, hsym]
      simp [steadyVelocity, steadyVertical, ← hq]
      rw [hq]
      ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Fin.reduceFinMk,
        cross_apply_two, hI.apply, hsym]
      simp [steadyVelocity, steadyVertical, ← hq]
      ring
  constructor
  · intro h
    obtain ⟨V, hV, heq, -⟩ := h 0 (mem_univ 0)
    rw [hV.unique (hΩ 0)] at heq
    have h0 := congrArg (fun y : Space => y 0) (key 0)
    rw [heq, sub_self] at h0
    simp only [PiLp.zero_apply, PiLp.smul_apply, mul_zero, cos_zero, smul_eq_mul] at h0
    have h1 : -(J 0 * cos θ * p ^ 2 - J 2 * W * p + lam) * sin θ = 0 := by
      have : (![(1 : ℝ), -sin 0, 0] : Fin 3 → ℝ) 0 = 1 := rfl
      rw [this, mul_one] at h0
      exact h0.symm
    exact neg_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hθ)
  · intro h t _
    refine ⟨_, hΩ t, ?_, hΓ t⟩
    have h0 := key t
    rw [h, neg_zero, zero_mul, zero_smul, sub_eq_zero] at h0
    exact h0

/-- Every motion of the symmetric top with constant nutation angle `θ` (`sin θ ≠ 0`), constant
spin `Ω₃` and constant rate of precession `p` satisfies `I₁ cos θ p² - I₃ Ω₃ p + λ = 0`. The rate
of precession is expressed by `Γ₁Ω₁ + Γ₂Ω₂ = p (1 - cos² θ)`, see `azimuth_rate`. -/
theorem steady_condition_of_precession (h : IsHeavyTop I (lam • unit 2) s Ω Γ)
    (hI : HasPrincipalMoments I J) (hsym : J 1 = J 0) (hs : IsOpen s) {t : ℝ} (ht : t ∈ s)
    (hθ : sin θ ≠ 0) (hΓ : ∀ r ∈ s, ‖Γ r‖ = 1) (hu : ∀ r ∈ s, Γ r 2 = cos θ)
    (hW : ∀ r ∈ s, Ω r 2 = W)
    (hp : ∀ r ∈ s, Γ r 0 * Ω r 0 + Γ r 1 * Ω r 1 = p * (1 - cos θ ^ 2)) :
    J 0 * cos θ * p ^ 2 - J 2 * W * p + lam = 0 := by
  have hsum : ∀ r ∈ s, Γ r 0 ^ 2 + Γ r 1 ^ 2 = 1 - cos θ ^ 2 := by
    intro r hr
    have h := EuclideanSpace.real_norm_sq_eq (Γ r)
    rw [hΓ r hr, one_pow, Fin.sum_univ_three, hu r hr] at h
    linear_combination -h
  have hne : 1 - cos θ ^ 2 ≠ 0 := by
    rw [← sin_sq]
    exact pow_ne_zero 2 hθ
  -- the horizontal parts of `Ω` and `Γ` are parallel
  have hpar : ∀ r ∈ s, Ω r 0 = p * Γ r 0 ∧ Ω r 1 = p * Γ r 1 := by
    intro r hr
    have h0 : HasDerivAt (fun r => Γ r 2) 0 r :=
      (hasDerivAt_const r (cos θ)).congr_of_eventuallyEq <| by
        filter_upwards [hs.mem_nhds hr] with x hx using hu x hx
    have h1 := (h.hasDerivAt_cos_nutation hr).unique h0
    have h2 := hp r hr
    have h3 := hsum r hr
    have e0 : (Ω r 0 - p * Γ r 0) * (1 - cos θ ^ 2) = 0 := by
      linear_combination (Γ r 0) * h2 - (Γ r 1) * h1 - (Ω r 0) * h3
    have e1 : (Ω r 1 - p * Γ r 1) * (1 - cos θ ^ 2) = 0 := by
      linear_combination (Γ r 1) * h2 + (Γ r 0) * h1 - (Ω r 1) * h3
    exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 e0).resolve_right hne),
      sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_right hne)⟩
  obtain ⟨V, hV, e0, e1, -, hΓd⟩ := h.symmetric_components hI hsym ht
  have hd : ∀ k : Fin 3, (∀ r ∈ s, Ω r k = p * Γ r k) → V k = p * cross (Γ t) (Ω t) k := by
    intro k hk
    refine (hasDerivAt_component hV k).unique
      (((hasDerivAt_component hΓd k).const_mul p).congr_of_eventuallyEq ?_)
    filter_upwards [hs.mem_nhds ht] with x hx using hk x hx
  have hV0 := hd 0 fun r hr => (hpar r hr).1
  have hV1 := hd 1 fun r hr => (hpar r hr).2
  rw [cross_apply_zero, hu t ht, hW t ht, (hpar t ht).2] at hV0
  rw [cross_apply_one, hu t ht, hW t ht, (hpar t ht).1] at hV1
  rw [hV0, hW t ht, (hpar t ht).2] at e0
  rw [hV1, hW t ht, (hpar t ht).1] at e1
  have h0 : (J 0 * cos θ * p ^ 2 - J 2 * W * p + lam) * Γ t 1 = 0 := by
    linear_combination -e0
  have h1 : (J 0 * cos θ * p ^ 2 - J 2 * W * p + lam) * Γ t 0 = 0 := by
    linear_combination e1
  have h2 : (J 0 * cos θ * p ^ 2 - J 2 * W * p + lam) * (1 - cos θ ^ 2) = 0 := by
    rw [← hsum t ht]
    linear_combination (Γ t 0) * h1 + (Γ t 1) * h0
  exact (mul_eq_zero.1 h2).resolve_right hne

/-- For `cos θ > 0` there is a rate of steady precession exactly if
`(I₃ Ω₃)² ≥ 4 I₁ λ cos θ`. -/
theorem exists_steady_rate_iff {J₁ J₃ : ℝ} (hJ : 0 < J₁) (hc : 0 < cos θ) :
    (∃ p, J₁ * cos θ * p ^ 2 - J₃ * W * p + lam = 0)
      ↔ 4 * J₁ * lam * cos θ ≤ (J₃ * W) ^ 2 := by
  have hA : 0 < J₁ * cos θ := mul_pos hJ hc
  constructor
  · rintro ⟨p, hp⟩
    have h : (J₃ * W) ^ 2 - 4 * J₁ * lam * cos θ = (2 * (J₁ * cos θ) * p - J₃ * W) ^ 2 := by
      linear_combination (-(4 * J₁ * cos θ)) * hp
    linarith [sq_nonneg (2 * (J₁ * cos θ) * p - J₃ * W)]
  · intro h
    have hD : 0 ≤ (J₃ * W) ^ 2 - 4 * J₁ * lam * cos θ := by linarith
    refine ⟨(J₃ * W + √((J₃ * W) ^ 2 - 4 * J₁ * lam * cos θ)) / (2 * (J₁ * cos θ)), ?_⟩
    have hs := sq_sqrt hD
    set D := √((J₃ * W) ^ 2 - 4 * J₁ * lam * cos θ)
    have := hA.ne'
    have := hJ.ne'
    have := hc.ne'
    field_simp
    linear_combination hs

/-- The slower rate of steady precession, `(B - √(B² - 4 A λ))/(2 A)` with `A = I₁ cos θ` and
`B = I₃ Ω₃`. -/
noncomputable def slowRate (J₁ J₃ lam θ W : ℝ) : ℝ :=
  (J₃ * W - √((J₃ * W) ^ 2 - 4 * J₁ * lam * cos θ)) / (2 * (J₁ * cos θ))

theorem isRoot_slowRate {J₁ J₃ : ℝ} (hJ : 0 < J₁) (hc : 0 < cos θ)
    (h : 4 * J₁ * lam * cos θ ≤ (J₃ * W) ^ 2) :
    J₁ * cos θ * slowRate J₁ J₃ lam θ W ^ 2 - J₃ * W * slowRate J₁ J₃ lam θ W + lam = 0 := by
  have hD : 0 ≤ (J₃ * W) ^ 2 - 4 * J₁ * lam * cos θ := by linarith
  have hs := sq_sqrt hD
  unfold slowRate
  set D := √((J₃ * W) ^ 2 - 4 * J₁ * lam * cos θ)
  have := hJ.ne'
  have := hc.ne'
  field_simp
  linear_combination hs

/-- **Fast spin**: the slow rate of precession is asymptotically `λ/(I₃ Ω₃)`. -/
theorem tendsto_slowRate {J₁ J₃ : ℝ} (hJ : 0 < J₁) (hJ3 : 0 < J₃) (hc : 0 < cos θ) :
    Tendsto (fun W => slowRate J₁ J₃ lam θ W * (J₃ * W)) atTop (𝓝 lam) := by
  set A := J₁ * cos θ with hA
  have hA0 : 0 < A := mul_pos hJ hc
  have hB : Tendsto (fun W => J₃ * W) atTop atTop := tendsto_id.const_mul_atTop hJ3
  have hlim : Tendsto (fun W => 2 * lam / (1 + √(1 - 4 * A * lam * ((J₃ * W)⁻¹) ^ 2))) atTop
      (𝓝 (2 * lam / (1 + √(1 - 4 * A * lam * 0 ^ 2)))) := by
    have h0 := tendsto_inv_atTop_zero.comp hB
    refine tendsto_const_nhds.div ?_ ?_
    · exact ((((h0.pow 2).const_mul (4 * A * lam)).const_sub 1).sqrt).const_add 1
    · exact (add_pos_of_pos_of_nonneg one_pos (sqrt_nonneg _)).ne'
  have hval : 2 * lam / (1 + √(1 - 4 * A * lam * 0 ^ 2)) = lam := by
    rw [zero_pow two_ne_zero, mul_zero, sub_zero, sqrt_one]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0,
    hB.eventually_gt_atTop (max 0 (√(|4 * A * lam|)))] with W hW hbig
  set B := J₃ * W with hBdef
  have hB0 : 0 < B := (le_max_left _ _).trans_lt hbig
  have hdisc : 4 * A * lam ≤ B ^ 2 := by
    have h1 : √(|4 * A * lam|) < B := (le_max_right _ _).trans_lt hbig
    have h2 := pow_lt_pow_left₀ h1 (sqrt_nonneg _) two_ne_zero
    rw [sq_sqrt (abs_nonneg _)] at h2
    exact (le_abs_self _).trans h2.le
  have hsq : √(B ^ 2 - 4 * J₁ * lam * cos θ) = B * √(1 - 4 * A * lam * (B⁻¹) ^ 2) := by
    have h : B ^ 2 - 4 * J₁ * lam * cos θ = B ^ 2 * (1 - 4 * A * lam * (B⁻¹) ^ 2) := by
      rw [hA]
      field_simp
    rw [h, sqrt_mul (sq_nonneg _), sqrt_sq hB0.le]
  set S := √(1 - 4 * A * lam * (B⁻¹) ^ 2) with hS
  have hS2 : S ^ 2 = 1 - 4 * A * lam * (B⁻¹) ^ 2 := by
    refine sq_sqrt ?_
    have h : 4 * A * lam * (B⁻¹) ^ 2 = 4 * A * lam / B ^ 2 := by
      rw [inv_pow, div_eq_mul_inv]
    rw [h, sub_nonneg, div_le_one (pow_pos hB0 2)]
    exact hdisc
  have hS0 : 0 ≤ S := sqrt_nonneg _
  have hS1 : 1 + S ≠ 0 := (add_pos_of_pos_of_nonneg one_pos hS0).ne'
  have h4 : 4 * A * lam = B ^ 2 * (1 - S ^ 2) := by
    rw [hS2]
    field_simp
    ring
  rw [slowRate, ← hBdef, hsq, ← hA, div_mul_eq_mul_div,
    div_eq_div_iff hS1 (mul_ne_zero two_ne_zero hA0.ne')]
  linear_combination h4

end PhysicsMath.ClassicalMechanics.RigidBodies

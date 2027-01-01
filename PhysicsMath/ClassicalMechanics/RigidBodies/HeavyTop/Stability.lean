module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.ClassicalMechanics.RigidBodies.HeavyTop.Conservation

/-!
# The sleeping top

A symmetric top (`I₁ = I₂`, `d = M g ρ = λ e₃`) that stands upright and turns about its axis,
`Ω = Ω₃ e₃`, `Γ = e₃`. This rotation is **stable** in the sense of Lyapunov for `(Ω, Γ)` if
`(I₃ Ω₃)² > 4 I₁ λ`: a combination of the energy, the vertical angular momentum, `‖Γ‖²` and `Ω₃`
controls the distance from it. It is **unstable** if `(I₃ Ω₃)² < 4 I₁ λ`: there are exact
solutions that start arbitrarily close to the upright rotation and later reach a fixed distance from
it. With `a = I₃ Ω₃/I₁`, `β = 2λ/I₁`, `μ² = 2β - a²`, `S = 1/cosh(μt/2)`, `T = tanh(μt/2)` and
`κ = a/2 - Ω₃` the solution is

`Ω = (μ S cos κt, μ S sin κt, Ω₃)`,
`Γ = ((μ/β) S (a cos κt + μ T sin κt), (μ/β) S (a sin κt - μ T cos κt), 1 - (μ²/β) S²)`,

for which `u = Γ₃` satisfies `u̇² = (1 - u)² (β (1 + u) - a²)`.

The case `(I₃ Ω₃)² = 4 I₁ λ` is not treated.

## Physical assumptions
- The equations `IsHeavyTop`, derived from Newton's laws in `HeavyTop/Equations.lean`.

No friction at the support, no rolling or sliding tip, no air resistance. With friction a real top
loses spin until it falls.

## Main results
- `stable_sleepingTop`
- `isHeavyTop_fall`: the explicit solution
- `unstable_sleepingTop`

## References
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Springer, 2nd ed. 1989, §30
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §35
-/

@[expose] public section

open Real Set Filter
open scoped InnerProductSpace Topology

namespace PhysicsMath.ClassicalMechanics.RigidBodies

open Mathematics

open Kepler

variable {I : Space →L[ℝ] Space} {J : Fin 3 → ℝ} {lam W : ℝ}

/-- The integral `2H - I₃Ω₃² - 2σ IΩ·Γ + ν‖Γ‖²` of the symmetric top from which the Lyapunov
function of the sleeping top is built. -/
private noncomputable def sleepingIntegral (I : Space →L[ℝ] Space) (J₃ lam σ ν : ℝ)
    (a c : Space) : ℝ :=
  2 * topEnergy I (lam • unitVec 2) a c - J₃ * a 2 ^ 2 - 2 * σ * verticalMomentum I a c
    + ν * ‖c‖ ^ 2

private theorem continuous_sleepingIntegral (I : Space →L[ℝ] Space) (J₃ lam σ ν : ℝ) :
    Continuous fun p : Space × Space => sleepingIntegral I J₃ lam σ ν p.1 p.2 := by
  unfold sleepingIntegral topEnergy verticalMomentum
  fun_prop

private theorem sleepingIntegral_eq_of_isHeavyTop (hI : HasPrincipalMoments I J)
    (hsym : J 1 = J 0) (hJ2 : J 2 ≠ 0) {σ ν : ℝ} {s : Set ℝ} {Ω Γ : ℝ → Space} (hs : IsOpen s)
    (hs' : IsPreconnected s) (h : IsHeavyTop I (lam • unitVec 2) s Ω Γ) {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s)
    (h₂ : t₂ ∈ s) :
    sleepingIntegral I (J 2) lam σ ν (Ω t₁) (Γ t₁)
      = sleepingIntegral I (J 2) lam σ ν (Ω t₂) (Γ t₂) := by
  simp only [sleepingIntegral, h.energy_eq hI.isSymmetric hs hs' h₁ h₂,
    h.verticalMomentum_eq hs hs' h₁ h₂, h.norm_vertical_eq hs hs' h₁ h₂,
    h.spin_eq hI hsym hJ2 hs hs' h₁ h₂]

/-- With `σ = I₃W/(2I₁)` the difference of the integral from its value at the upright rotation is,
up to a term which is linear in `Ω₃ - W`, a sum of squares in the departures. -/
private theorem sleepingIntegral_identity (hI : HasPrincipalMoments I J) (hsym : J 1 = J 0)
    (hJ0 : J 0 ≠ 0) {σ ν : ℝ} (hσ : σ = J 2 * W / (2 * J 0)) (hν : ν = σ * (J 2 * W) - lam)
    (a c : Space) :
    J 0 * ((a 0 - σ * c 0) ^ 2 + (a 1 - σ * c 1) ^ 2)
        + (ν - σ ^ 2 * J 0) * (c 0 ^ 2 + c 1 ^ 2) + ν * (c 2 - 1) ^ 2
      = (sleepingIntegral I (J 2) lam σ ν a c
          - sleepingIntegral I (J 2) lam σ ν (W • unitVec 2) (unitVec 2))
        + 2 * σ * J 2 * (a 2 - W) * c 2 := by
  have hE : ∀ a c : Space, sleepingIntegral I (J 2) lam σ ν a c
      = J 0 * (a 0 ^ 2 + a 1 ^ 2) + 2 * lam * c 2
        - 2 * σ * (J 0 * (a 0 * c 0 + a 1 * c 1) + J 2 * a 2 * c 2)
        + ν * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) := by
    intro a c
    rw [sleepingIntegral, EuclideanSpace.real_norm_sq_eq c, Fin.sum_univ_three]
    simp only [topEnergy, verticalMomentum, real_inner_smul_left,
      EuclideanSpace.inner_single_left, inner_eq, hI.apply, hsym, map_one, one_mul]
    ring
  rw [hE, hE]
  simp
  rw [hν, hσ]
  field_simp
  ring

/-- A bound `g` on the positive form of the sleeping top bounds the departures. -/
private theorem le_of_sleepingForm_le {J₁ κ ν σ g a₀ a₁ c₀ c₁ c₂ : ℝ} (hJ : 0 < J₁) (hκ : 0 < κ)
    (hν : 0 < ν) (h : J₁ * ((a₀ - σ * c₀) ^ 2 + (a₁ - σ * c₁) ^ 2) + κ * (c₀ ^ 2 + c₁ ^ 2)
      + ν * (c₂ - 1) ^ 2 ≤ g) :
    a₀ ^ 2 + a₁ ^ 2 ≤ 2 * (g / J₁) + 2 * σ ^ 2 * (g / κ)
      ∧ c₀ ^ 2 + c₁ ^ 2 + (c₂ - 1) ^ 2 ≤ g / κ + g / ν := by
  have h1 : 0 ≤ J₁ * ((a₀ - σ * c₀) ^ 2 + (a₁ - σ * c₁) ^ 2) := by positivity
  have h2 : 0 ≤ κ * (c₀ ^ 2 + c₁ ^ 2) := by positivity
  have h3 : 0 ≤ ν * (c₂ - 1) ^ 2 := by positivity
  have hperp : c₀ ^ 2 + c₁ ^ 2 ≤ g / κ := by
    rw [le_div_iff₀ hκ, mul_comm]
    linarith
  have haxis : (c₂ - 1) ^ 2 ≤ g / ν := by
    rw [le_div_iff₀ hν, mul_comm]
    linarith
  have hrot : (a₀ - σ * c₀) ^ 2 + (a₁ - σ * c₁) ^ 2 ≤ g / J₁ := by
    rw [le_div_iff₀ hJ, mul_comm]
    linarith
  refine ⟨?_, add_le_add hperp haxis⟩
  have h4 : a₀ ^ 2 + a₁ ^ 2 ≤ 2 * ((a₀ - σ * c₀) ^ 2 + (a₁ - σ * c₁) ^ 2)
      + 2 * σ ^ 2 * (c₀ ^ 2 + c₁ ^ 2) := by
    nlinarith [sq_nonneg (a₀ - 2 * σ * c₀), sq_nonneg (a₁ - 2 * σ * c₁)]
  have h5 : 2 * σ ^ 2 * (c₀ ^ 2 + c₁ ^ 2) ≤ 2 * σ ^ 2 * (g / κ) :=
    mul_le_mul_of_nonneg_left hperp (by positivity)
  linarith

/-- **The sleeping top is stable** if `(I₃ Ω₃)² > 4 I₁ λ`: every solution that starts close enough
to the upright rotation stays close to it. -/
theorem stable_sleepingTop (hI : HasPrincipalMoments I J) (hsym : J 1 = J 0) (hJ0 : 0 < J 0)
    (hJ2 : J 2 ≠ 0) (hW : 4 * J 0 * lam < (J 2 * W) ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (s : Set ℝ) (Ω Γ : ℝ → Space), IsOpen s → IsPreconnected s →
      IsHeavyTop I (lam • unitVec 2) s Ω Γ → ∀ t₀ ∈ s, ‖Ω t₀ - W • unitVec 2‖ < δ →
      ‖Γ t₀ - unitVec 2‖ < δ → ∀ t ∈ s, ‖Ω t - W • unitVec 2‖ < ε ∧ ‖Γ t - unitVec 2‖ < ε := by
  -- the multiplier and the coefficients of the Lyapunov function
  set σ := J 2 * W / (2 * J 0) with hσ
  set ν := σ * (J 2 * W) - lam with hν
  set κ := ν - σ ^ 2 * J 0 with hκ
  have hJ0' := hJ0.ne'
  have hκ0 : 0 < κ := by
    have h : κ = ((J 2 * W) ^ 2 - 4 * J 0 * lam) / (4 * J 0) := by
      rw [hκ, hν, hσ]
      field_simp
      ring
    rw [h]
    exact div_pos (by linarith) (by linarith)
  have hν0 : 0 < ν := by
    have : 0 ≤ σ ^ 2 * J 0 := mul_nonneg (sq_nonneg _) hJ0.le
    linarith
  set V : Space → Space → ℝ := sleepingIntegral I (J 2) lam σ ν with hV
  set G : Space × Space → ℝ := fun p =>
    |V p.1 p.2 - V (W • unitVec 2) (unitVec 2)| + |2 * σ * J 2 * (p.1 2 - W)| * ‖p.2‖ with hG
  set F : Space × Space → ℝ := fun p =>
    2 * (G p / J 0) + 2 * σ ^ 2 * (G p / κ) + (p.1 2 - W) ^ 2 with hF
  set F' : Space × Space → ℝ := fun p => G p / κ + G p / ν with hF'
  have hGc : Continuous G := by
    have hVc : Continuous fun p : Space × Space => V p.1 p.2 :=
      continuous_sleepingIntegral I (J 2) lam σ ν
    fun_prop
  have hFc : Continuous F := by fun_prop
  have hF'c : Continuous F' := by fun_prop
  -- at the equilibrium all vanish
  set p₀ : Space × Space := (W • unitVec 2, unitVec 2) with hp₀
  have hW₀ : p₀.1 2 = W := by simp [hp₀]
  have hG0 : G p₀ = 0 := by
    simp only [hG, hW₀, sub_self, mul_zero, abs_zero, zero_mul, add_zero]
    simp [hp₀]
  have hF0 : F p₀ = 0 := by simp [hF, hG0, hW₀]
  have hF'0 : F' p₀ = 0 := by simp [hF', hG0]
  -- the distance from the equilibrium in terms of `F` and `F'`
  have hbound : ∀ a c : Space, ‖a - W • unitVec 2‖ ^ 2 ≤ F (a, c)
      ∧ ‖c - unitVec 2‖ ^ 2 ≤ F' (a, c) := by
    intro a c
    have hle : J 0 * ((a 0 - σ * c 0) ^ 2 + (a 1 - σ * c 1) ^ 2)
        + κ * (c 0 ^ 2 + c 1 ^ 2) + ν * (c 2 - 1) ^ 2 ≤ G (a, c) := by
      rw [sleepingIntegral_identity hI hsym hJ0' hσ hν a c]
      refine add_le_add (le_abs_self _) ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le c 2) (abs_nonneg _)
    obtain ⟨h1, h2⟩ := le_of_sleepingForm_le hJ0 hκ0 hν0 hle
    have hnormsq : ∀ y : Space, ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := fun y => by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have ea : ‖a - W • unitVec 2‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + (a 2 - W) ^ 2 := by
      rw [hnormsq]
      simp
    have ec : ‖c - unitVec 2‖ ^ 2 = c 0 ^ 2 + c 1 ^ 2 + (c 2 - 1) ^ 2 := by
      rw [hnormsq]
      simp
    rw [ea, ec]
    exact ⟨add_le_add_left h1 _, h2⟩
  have hnear : ∀ᶠ p in 𝓝 p₀, F p < ε ^ 2 ∧ F' p < ε ^ 2 :=
    (hFc.continuousAt.eventually_lt continuousAt_const (by rw [hF0]; positivity)).and
      (hF'c.continuousAt.eventually_lt continuousAt_const (by rw [hF'0]; positivity))
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 hnear
  refine ⟨δ, hδ, fun s Ω Γ hs hs' h t₀ h₀ hΩ hΓ t ht => ?_⟩
  -- the conservation laws
  have hspin : Ω t 2 = Ω t₀ 2 := h.spin_eq hI hsym hJ2 hs hs' ht h₀
  have hnorm : ‖Γ t‖ = ‖Γ t₀‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (h.norm_vertical_eq hs hs' ht h₀)
  have hGt : G (Ω t, Γ t) = G (Ω t₀, Γ t₀) := by
    simp only [hG, hV, sleepingIntegral_eq_of_isHeavyTop hI hsym hJ2 hs hs' h ht h₀, hnorm, hspin]
  have hclose : F (Ω t₀, Γ t₀) < ε ^ 2 ∧ F' (Ω t₀, Γ t₀) < ε ^ 2 := by
    refine hsub ?_
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨hΩ, hΓ⟩
  have hFt : F (Ω t, Γ t) = F (Ω t₀, Γ t₀) := by simp only [hF, hGt, hspin]
  have hF't : F' (Ω t, Γ t) = F' (Ω t₀, Γ t₀) := by simp only [hF', hGt]
  obtain ⟨b1, b2⟩ := hbound (Ω t) (Γ t)
  exact ⟨lt_of_pow_lt_pow_left₀ 2 hε.le (b1.trans_lt (hFt ▸ hclose.1)),
    lt_of_pow_lt_pow_left₀ 2 hε.le (b2.trans_lt (hF't ▸ hclose.2))⟩

/-! ### The unstable case -/

/-- `μ = √(2β - a²)` with `a = I₃Ω₃/I₁` and `β = 2λ/I₁`: the rate at which a fast-enough
perturbation of an unstable sleeping top grows. -/
noncomputable def fallRate (J₁ J₃ lam W : ℝ) : ℝ := √(2 * (2 * lam / J₁) - (J₃ * W / J₁) ^ 2)

/-- The angular velocity of the solution that is asymptotic to the upright rotation. -/
noncomputable def fallVelocity (J₁ J₃ lam W t : ℝ) : Space :=
  WithLp.toLp 2
    ![fallRate J₁ J₃ lam W / cosh (fallRate J₁ J₃ lam W * t / 2)
        * cos ((J₃ * W / J₁ / 2 - W) * t),
      fallRate J₁ J₃ lam W / cosh (fallRate J₁ J₃ lam W * t / 2)
        * sin ((J₃ * W / J₁ / 2 - W) * t), W]

/-- The direction of the vertical of the solution that is asymptotic to the upright rotation. -/
noncomputable def fallVertical (J₁ J₃ lam W t : ℝ) : Space :=
  WithLp.toLp 2
    ![fallRate J₁ J₃ lam W / (2 * lam / J₁) / cosh (fallRate J₁ J₃ lam W * t / 2)
        * (J₃ * W / J₁ * cos ((J₃ * W / J₁ / 2 - W) * t)
          + fallRate J₁ J₃ lam W * tanh (fallRate J₁ J₃ lam W * t / 2)
            * sin ((J₃ * W / J₁ / 2 - W) * t)),
      fallRate J₁ J₃ lam W / (2 * lam / J₁) / cosh (fallRate J₁ J₃ lam W * t / 2)
        * (J₃ * W / J₁ * sin ((J₃ * W / J₁ / 2 - W) * t)
          - fallRate J₁ J₃ lam W * tanh (fallRate J₁ J₃ lam W * t / 2)
            * cos ((J₃ * W / J₁ / 2 - W) * t)),
      1 - fallRate J₁ J₃ lam W ^ 2 / (2 * lam / J₁)
        / cosh (fallRate J₁ J₃ lam W * t / 2) ^ 2]

private theorem lam_pos_of_unstable {J₁ J₃ : ℝ} (hJ : 0 < J₁) (hW : (J₃ * W) ^ 2 < 4 * J₁ * lam) :
    0 < lam := by
  have h : 0 < 4 * J₁ * lam := (sq_nonneg _).trans_lt hW
  exact pos_of_mul_pos_right h (by linarith)

private theorem fallRate_sq {J₁ J₃ : ℝ} (hJ : 0 < J₁) (hW : (J₃ * W) ^ 2 < 4 * J₁ * lam) :
    0 < fallRate J₁ J₃ lam W
      ∧ fallRate J₁ J₃ lam W ^ 2 = 2 * (2 * lam / J₁) - (J₃ * W / J₁) ^ 2 := by
  have h : 0 < 2 * (2 * lam / J₁) - (J₃ * W / J₁) ^ 2 := by
    have e : 2 * (2 * lam / J₁) - (J₃ * W / J₁) ^ 2 = (4 * J₁ * lam - (J₃ * W) ^ 2) / J₁ ^ 2 := by
      have := hJ.ne'
      field_simp
      ring
    rw [e]
    exact div_pos (by linarith) (pow_pos hJ 2)
  exact ⟨sqrt_pos.2 h, sq_sqrt h.le⟩

/-- **The solution that is asymptotic to the upright rotation**, for `(I₃ Ω₃)² < 4 I₁ λ`. -/
theorem isHeavyTop_fall (hI : HasPrincipalMoments I J) (hsym : J 1 = J 0) (hJ0 : 0 < J 0)
    (hW : (J 2 * W) ^ 2 < 4 * J 0 * lam) :
    IsHeavyTop I (lam • unitVec 2) univ (fallVelocity (J 0) (J 2) lam W)
      (fallVertical (J 0) (J 2) lam W) := by
  intro t _
  have hlam := lam_pos_of_unstable hJ0 hW
  obtain ⟨hμ0, hμ2⟩ := fallRate_sq hJ0 hW
  have hJ := hJ0.ne'
  have hlam' := hlam.ne'
  set μ := fallRate (J 0) (J 2) lam W with hμ
  set a := J 2 * W / J 0 with ha
  set β := 2 * lam / J 0 with hβ
  set κ := a / 2 - W with hκ
  have hβ0 : β ≠ 0 := (div_pos (mul_pos two_pos hlam) hJ0).ne'
  have hx : HasDerivAt (fun r => μ * r / 2) (μ / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul μ).div_const 2
  have hθ : HasDerivAt (fun r => κ * r) κ t := by
    simpa using (hasDerivAt_id t).const_mul κ
  set x := μ * t / 2 with hxdef
  have hc : cosh x ≠ 0 := (cosh_pos x).ne'
  have hsech : ∀ A : ℝ, HasDerivAt (fun r => A / cosh (μ * r / 2))
      (-(A * (sinh x * (μ / 2))) / cosh x ^ 2) t := fun A =>
    ((hasDerivAt_const t A).fun_div hx.cosh hc).congr_deriv (by rw [← hxdef]; ring)
  have htanh : HasDerivAt (fun r => tanh (μ * r / 2)) (μ / 2 / cosh x ^ 2) t := by
    have heq : (fun r => tanh (μ * r / 2))
        = fun r => sinh (μ * r / 2) / cosh (μ * r / 2) :=
      funext fun r => tanh_eq_sinh_div_cosh _
    rw [heq]
    refine (hx.sinh.fun_div hx.cosh hc).congr_deriv ?_
    rw [← hxdef]
    have h1 := cosh_sq_sub_sinh_sq x
    field_simp
    linear_combination h1
  have hsech2 : HasDerivAt (fun r => 1 - μ ^ 2 / β / cosh (μ * r / 2) ^ 2)
      (μ ^ 3 / β * sinh x / cosh x ^ 3) t := by
    refine (((hasDerivAt_const t (μ ^ 2 / β)).fun_div (hx.cosh.fun_pow 2)
      (pow_ne_zero 2 hc)).const_sub 1).congr_deriv ?_
    rw [← hxdef]
    push_cast
    field_simp
    ring
  have hΩ0 := (hsech μ).mul hθ.cos
  have hΩ1 := (hsech μ).mul hθ.sin
  have hΓ0 := (hsech (μ / β)).mul ((hθ.cos.const_mul a).add ((htanh.const_mul μ).mul hθ.sin))
  have hΓ1 := (hsech (μ / β)).mul ((hθ.sin.const_mul a).sub ((htanh.const_mul μ).mul hθ.cos))
  have hΩ := hasDerivAt_toLp hΩ0 hΩ1 (hasDerivAt_const t W)
  have hΓ := hasDerivAt_toLp hΓ0 hΓ1 hsech2
  have hJa : J 2 * W = J 0 * a := by
    rw [ha]
    field_simp
  have hlamβ : lam = J 0 * β / 2 := by
    rw [hβ]
    field_simp
  have hW0 : fallVelocity (J 0) (J 2) lam W t
      = WithLp.toLp 2 ![μ / cosh x * cos (κ * t), μ / cosh x * sin (κ * t), W] := rfl
  have hG0 : fallVertical (J 0) (J 2) lam W t
      = WithLp.toLp 2 ![μ / β / cosh x * (a * cos (κ * t) + μ * tanh x * sin (κ * t)),
        μ / β / cosh x * (a * sin (κ * t) - μ * tanh x * cos (κ * t)),
        1 - μ ^ 2 / β / cosh x ^ 2] := rfl
  have h1 := cosh_sq_sub_sinh_sq x
  refine ⟨_, hΩ, ?_, ?_⟩
  · rw [hW0, hG0]
    ext i
    fin_cases i
    · simp only [PiLp.add_apply, Fin.zero_eta, cross_apply_zero, hI.apply, hsym,
        cross_smul_right, PiLp.smul_apply, smul_eq_mul]
      simp [← hxdef]
      rw [hlamβ, tanh_eq_sinh_div_cosh, hκ]
      linear_combination (norm := (field_simp; ring)) (μ * sin ((a / 2 - W) * t) / cosh x) * hJa
    · simp only [PiLp.add_apply, Fin.mk_one, cross_apply_one, hI.apply, hsym,
        cross_smul_right, PiLp.smul_apply, smul_eq_mul]
      simp [← hxdef]
      rw [hlamβ, tanh_eq_sinh_div_cosh, hκ]
      linear_combination (norm := (field_simp; ring)) (-(μ * cos ((a / 2 - W) * t) / cosh x)) * hJa
    · simp only [PiLp.add_apply, Fin.reduceFinMk, cross_apply_two, hI.apply, hsym,
        cross_smul_right, PiLp.smul_apply, smul_eq_mul]
      simp
      ring
  · refine hΓ.congr_deriv ?_
    rw [hW0, hG0]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, cross_apply_zero]
      simp [← hxdef]
      rw [tanh_eq_sinh_div_cosh, hκ]
      linear_combination (norm := (field_simp; ring))
        (-(μ * sin ((a / 2 - W) * t) / (2 * β * cosh x))) * hμ2
          + (μ ^ 3 * sin ((a / 2 - W) * t) / (2 * β * cosh x ^ 3)) * h1
    · simp only [Fin.mk_one, cross_apply_one]
      simp [← hxdef]
      rw [tanh_eq_sinh_div_cosh, hκ]
      linear_combination (norm := (field_simp; ring))
        (μ * cos ((a / 2 - W) * t) / (2 * β * cosh x)) * hμ2
          - (μ ^ 3 * cos ((a / 2 - W) * t) / (2 * β * cosh x ^ 3)) * h1
    · simp only [Fin.reduceFinMk, cross_apply_two]
      simp [← hxdef]
      rw [tanh_eq_sinh_div_cosh]
      linear_combination (norm := (field_simp; ring))
        (-(μ ^ 3 * sinh x / (β * cosh x ^ 3))) * sin_sq_add_cos_sq (κ * t)

private theorem norm_sq_eq_three (y : Space) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- The vertical of the solution that is asymptotic to the upright rotation is a unit vector. -/
private theorem norm_fallVertical {J₁ J₃ : ℝ} (hJ : 0 < J₁)
    (hW : (J₃ * W) ^ 2 < 4 * J₁ * lam) (t : ℝ) : ‖fallVertical J₁ J₃ lam W t‖ = 1 := by
  have hlam := lam_pos_of_unstable hJ hW
  obtain ⟨-, hμ2⟩ := fallRate_sq hJ hW
  set μ := fallRate J₁ J₃ lam W with hμ
  set a := J₃ * W / J₁ with ha
  set β := 2 * lam / J₁ with hβ
  have hβ0 : 0 < β := div_pos (mul_pos two_pos hlam) hJ
  have h : ‖fallVertical J₁ J₃ lam W t‖ ^ 2 = 1 := by
    set x := μ * t / 2 with hx
    set θ := (a / 2 - W) * t with hθ
    have hc := (cosh_pos x).ne'
    have hid : μ ^ 2 = 2 * β - a ^ 2 := hμ2
    have h1 := cosh_sq_sub_sinh_sq x
    rw [norm_sq_eq_three]
    change (fallVertical J₁ J₃ lam W t 0) ^ 2
      + (fallVertical J₁ J₃ lam W t 1) ^ 2
      + (fallVertical J₁ J₃ lam W t 2) ^ 2 = 1
    have e0 : fallVertical J₁ J₃ lam W t 0
        = μ / β / cosh x * (a * cos θ + μ * tanh x * sin θ) := rfl
    have e1 : fallVertical J₁ J₃ lam W t 1
        = μ / β / cosh x * (a * sin θ - μ * tanh x * cos θ) := rfl
    have e2 : fallVertical J₁ J₃ lam W t 2 = 1 - μ ^ 2 / β / cosh x ^ 2 := rfl
    rw [e0, e1, e2, tanh_eq_sinh_div_cosh]
    have hsum : (μ / β / cosh x * (a * cos θ + μ * (sinh x / cosh x) * sin θ)) ^ 2
        + (μ / β / cosh x * (a * sin θ - μ * (sinh x / cosh x) * cos θ)) ^ 2
        = (μ / β / cosh x) ^ 2 * (a ^ 2 + μ ^ 2 * (sinh x / cosh x) ^ 2) := by
      linear_combination (μ / β / cosh x) ^ 2 * (a ^ 2 + μ ^ 2 * (sinh x / cosh x) ^ 2)
        * sin_sq_add_cos_sq θ
    rw [hsum]
    have hβ' := hβ0.ne'
    linear_combination (norm := (field_simp; ring))
      (μ ^ 2 / (β ^ 2 * cosh x ^ 2)) * hid - (μ ^ 4 / (β ^ 2 * cosh x ^ 4)) * h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The squared distances of the asymptotic solution from the upright rotation. -/
private theorem norm_sq_fall_sub (J₁ J₃ lam W t : ℝ) :
    let μ := fallRate J₁ J₃ lam W
    let a := J₃ * W / J₁
    let β := 2 * lam / J₁
    ‖fallVelocity J₁ J₃ lam W t - W • unitVec 2‖ ^ 2 = μ ^ 2 * (cosh (μ * t / 2))⁻¹ ^ 2
      ∧ ‖fallVertical J₁ J₃ lam W t - unitVec 2‖ ^ 2
        = (μ / β) ^ 2 * (cosh (μ * t / 2))⁻¹ ^ 2 * (a ^ 2 + μ ^ 2 * tanh (μ * t / 2) ^ 2)
          + (μ ^ 2 / β) ^ 2 * (cosh (μ * t / 2))⁻¹ ^ 4 := by
  intro μ a β
  set x := μ * t / 2 with hx
  set θ := (a / 2 - W) * t with hθ
  constructor
  · have e : fallVelocity J₁ J₃ lam W t - W • unitVec 2
        = WithLp.toLp 2 ![μ / cosh x * cos θ, μ / cosh x * sin θ, 0] := by
      ext i
      fin_cases i <;> simp [fallVelocity, μ, a, ← hx, ← hθ]
    rw [e, norm_sq_eq_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (μ / cosh x) ^ 2 * sin_sq_add_cos_sq θ
  · have e : fallVertical J₁ J₃ lam W t - unitVec 2
        = WithLp.toLp 2 ![μ / β / cosh x * (a * cos θ + μ * tanh x * sin θ),
          μ / β / cosh x * (a * sin θ - μ * tanh x * cos θ), -(μ ^ 2 / β / cosh x ^ 2)] := by
      ext i
      fin_cases i <;> simp [fallVertical, μ, a, β, ← hx, ← hθ]
    rw [e, norm_sq_eq_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (μ / β / cosh x) ^ 2 * (a ^ 2 + μ ^ 2 * tanh x ^ 2)
      * sin_sq_add_cos_sq θ

/-- The equations of the heavy top do not depend on the time: a shifted solution is a solution. -/
theorem IsHeavyTop.comp_sub {I : Space →L[ℝ] Space} {d : Space} {Ω Γ : ℝ → Space}
    (h : IsHeavyTop I d univ Ω Γ) (T : ℝ) :
    IsHeavyTop I d univ (fun t => Ω (t - T)) fun t => Γ (t - T) := by
  intro t _
  obtain ⟨V, hV, heq, hΓ⟩ := h (t - T) (mem_univ _)
  exact ⟨V, hV.comp_sub_const t T, heq, hΓ.comp_sub_const t T⟩

/-- **The sleeping top is unstable** if `(I₃ Ω₃)² < 4 I₁ λ`: for every `δ > 0` there is a motion
that starts within `δ` of the upright rotation and later is at least the distance `μ²/β` away from
it, which does not depend on `δ`. The spin `Ω₃` of this motion is that of the upright rotation. -/
theorem unstable_sleepingTop (hI : HasPrincipalMoments I J) (hsym : J 1 = J 0) (hJ0 : 0 < J 0)
    (hW : (J 2 * W) ^ 2 < 4 * J 0 * lam) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Ω Γ : ℝ → Space, IsHeavyTop I (lam • unitVec 2) univ Ω Γ
      ∧ (∀ t, ‖Γ t‖ = 1) ∧ (∀ t, Ω t 2 = W)
      ∧ ‖Ω 0 - W • unitVec 2‖ < δ ∧ ‖Γ 0 - unitVec 2‖ < δ
      ∧ ∃ t, 0 < t ∧ fallRate (J 0) (J 2) lam W ^ 2 / (2 * lam / J 0) ≤ ‖Γ t - unitVec 2‖ := by
  have hlam := lam_pos_of_unstable hJ0 hW
  obtain ⟨hμ0, hμ2⟩ := fallRate_sq hJ0 hW
  set μ := fallRate (J 0) (J 2) lam W with hμ
  set a := J 2 * W / J 0 with ha
  set β := 2 * lam / J 0 with hβ
  have hβ0 : 0 < β := div_pos (mul_pos two_pos hlam) hJ0
  have hsol := isHeavyTop_fall hI hsym hJ0 hW
  -- long before the fall the solution is close to the upright rotation
  have hinv : Tendsto (fun T => (cosh (μ * -T / 2))⁻¹) atTop (𝓝 0) := by
    have hc : Tendsto (fun T => cosh (μ * -T / 2)) atTop atTop := by
      have h1 : Tendsto (fun T => exp (μ / 2 * T) / 2) atTop atTop :=
        (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (half_pos hμ0))).atTop_div_const
          two_pos
      refine tendsto_atTop_mono (fun T => ?_) h1
      have e : μ * -T / 2 = -(μ / 2 * T) := by ring
      rw [e, cosh_neg, cosh_eq]
      have := (exp_pos (-(μ / 2 * T))).le
      linarith
    exact hc.inv_tendsto_atTop
  set K := μ ^ 2 + (μ / β) ^ 2 * (a ^ 2 + μ ^ 2) + (μ ^ 2 / β) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hlim : Tendsto (fun T => K * (cosh (μ * -T / 2))⁻¹ ^ 2) atTop (𝓝 0) := by
    have h := (hinv.pow 2).const_mul K
    rwa [zero_pow two_ne_zero, mul_zero] at h
  obtain ⟨T, hsmall, hT⟩ := ((hlim.eventually (eventually_lt_nhds (pow_pos hδ 2))).and
    (eventually_gt_atTop 0)).exists
  have hbound : ‖fallVelocity (J 0) (J 2) lam W (-T) - W • unitVec 2‖ ^ 2
        ≤ K * (cosh (μ * -T / 2))⁻¹ ^ 2
      ∧ ‖fallVertical (J 0) (J 2) lam W (-T) - unitVec 2‖ ^ 2
        ≤ K * (cosh (μ * -T / 2))⁻¹ ^ 2 := by
    obtain ⟨h1, h2⟩ := norm_sq_fall_sub (J 0) (J 2) lam W (-T)
    rw [h1, h2, ← hμ, ← ha, ← hβ]
    set y := (cosh (μ * -T / 2))⁻¹ with hy
    have hy0 : 0 ≤ y := inv_nonneg.2 (cosh_pos _).le
    have hy1 : y ≤ 1 := inv_le_one_of_one_le₀ (one_le_cosh _)
    have ht : tanh (μ * -T / 2) ^ 2 ≤ 1 := by
      have h := (abs_tanh_lt_one (μ * -T / 2)).le
      have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs, one_pow] at h'
    have hy4 : y ^ 4 ≤ y ^ 2 := pow_le_pow_of_le_one hy0 hy1 (by norm_num)
    have e1 : (μ / β) ^ 2 * y ^ 2 * (a ^ 2 + μ ^ 2 * tanh (μ * -T / 2) ^ 2)
        ≤ (μ / β) ^ 2 * (a ^ 2 + μ ^ 2) * y ^ 2 := by
      have : μ ^ 2 * tanh (μ * -T / 2) ^ 2 ≤ μ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) ht
      calc _ ≤ (μ / β) ^ 2 * y ^ 2 * (a ^ 2 + μ ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    have e2 : (μ ^ 2 / β) ^ 2 * y ^ 4 ≤ (μ ^ 2 / β) ^ 2 * y ^ 2 :=
      mul_le_mul_of_nonneg_left hy4 (sq_nonneg _)
    have n1 : 0 ≤ (μ / β) ^ 2 * (a ^ 2 + μ ^ 2) * y ^ 2 := by positivity
    have n2 : 0 ≤ (μ ^ 2 / β) ^ 2 * y ^ 2 := by positivity
    have n3 : 0 ≤ μ ^ 2 * y ^ 2 := by positivity
    have eK : K * y ^ 2 = μ ^ 2 * y ^ 2 + (μ / β) ^ 2 * (a ^ 2 + μ ^ 2) * y ^ 2
        + (μ ^ 2 / β) ^ 2 * y ^ 2 := by
      rw [hK]
      ring
    constructor <;> linarith
  refine ⟨_, _, hsol.comp_sub T, fun t => ?_, fun t => rfl, ?_, ?_, T, hT, ?_⟩
  · exact norm_fallVertical hJ0 hW (t - T)
  · rw [zero_sub]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (hbound.1.trans_lt hsmall)
  · rw [zero_sub]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (hbound.2.trans_lt hsmall)
  · have h := PiLp.norm_apply_le (fallVertical (J 0) (J 2) lam W (T - T) - unitVec 2) 2
    have e : (fallVertical (J 0) (J 2) lam W (T - T) - unitVec 2) 2 = -(μ ^ 2 / β) := by
      rw [sub_self]
      simp [fallVertical, ← hμ, ← hβ]
    rwa [e, norm_neg, Real.norm_of_nonneg (by positivity)] at h

end PhysicsMath.ClassicalMechanics.RigidBodies

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Electromagnetism.ParticleBeams.Focusing.HillEquation

/-!
# The amplitude function `β(s)` (Courant and Snyder)

Transporting the invariant ellipse of the map over one period along the orbit gives at every place
`s` numbers `α(s)`, `β(s)`, `γ(s)` with `βγ - α² = 1`. The amplitude function `β` has the period of
the lattice, `β' = -2α`, it solves `½ββ'' - ¼β'² + Kβ² = 1`, and every motion obeys
`x(s)² ≤ ε β(s)`. Conversely every positive solution of this equation gives all motions,
`x = a √β cos(ψ + φ)` with the phase `ψ' = 1/β`; for a periodic `β` the matrix over one period is
`cos Ψ + J sin Ψ` with `Ψ = ∫₀ᴸ ds/β`.

Note that the matrix fixes the phase advance only up to multiples of `2π`; the integral is the
phase advance that the particle has really run through.

## Physical assumptions
Those of `HillEquation.lean`.

## Main definitions
- `betaFunction`, `alphaFunction`, `gammaFunction`
- `IsBetaFunction K β β' β''`

## Main results
- `IsHillBasis.isBetaFunction`, `IsHillBasis.sq_le_betaFunction`, `IsHillBasis.periodic_beta`
- `IsBetaFunction.isHillMotion`, `IsBetaFunction.exists_eq_cos`
- `IsBetaFunction.transferMatrix_period`, `IsBetaFunction.exists_integral_eq`

## References
- E. D. Courant, H. S. Snyder, *Theory of the alternating-gradient synchrotron*, Ann. Phys. **3**,
  1 (1958), doi 10.1016/0003-4916(58)90012-5
-/

@[expose] public section

open Matrix Function Real

namespace PhysicsMath.Electromagnetism.ParticleBeams

variable {K x v c c' d d' : ℝ → ℝ} {L μ α β γ : ℝ}

/-- The amplitude function `β(s)` obtained by transporting the ellipse `(α, β, γ)` from `0`. -/
def betaFunction (α β γ : ℝ) (c d : ℝ → ℝ) (s : ℝ) : ℝ :=
  β * c s ^ 2 - 2 * α * c s * d s + γ * d s ^ 2

/-- The function `α(s)` of the transported ellipse. -/
def alphaFunction (α β γ : ℝ) (c c' d d' : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(β * c s * c' s - α * (c s * d' s + d s * c' s) + γ * d s * d' s)

/-- The function `γ(s)` of the transported ellipse. -/
def gammaFunction (α β γ : ℝ) (c' d' : ℝ → ℝ) (s : ℝ) : ℝ :=
  betaFunction α β γ c' d' s

namespace IsHillBasis

/-- The transported ellipse stays normalized: `β(s) γ(s) - α(s)² = 1`. -/
theorem beta_mul_gamma_sub (h : IsHillBasis K c c' d d') (hn : β * γ - α ^ 2 = 1) (s : ℝ) :
    betaFunction α β γ c d s * gammaFunction α β γ c' d' s
      - alphaFunction α β γ c c' d d' s ^ 2 = 1 := by
  simp only [betaFunction, gammaFunction, alphaFunction]
  linear_combination (c s * d' s - d s * c' s) ^ 2 * hn
    + (c s * d' s - d s * c' s + 1) * h.wronskian s

theorem betaFunction_pos (h : IsHillBasis K c c' d d') (hβ : 0 < β) (hn : β * γ - α ^ 2 = 1)
    (s : ℝ) : 0 < betaFunction α β γ c d s := by
  have key : β * betaFunction α β γ c d s = (β * c s - α * d s) ^ 2 + d s ^ 2 := by
    rw [betaFunction]
    linear_combination d s ^ 2 * hn
  refine pos_of_mul_pos_right (key ▸ ?_) hβ.le
  rcases eq_or_ne (d s) 0 with hd | hd
  · have hc : c s ≠ 0 := fun hc => by
      have w := h.wronskian s
      rw [hc, hd] at w
      norm_num at w
    rw [hd, mul_zero, sub_zero, zero_pow two_ne_zero, add_zero]
    exact pow_two_pos_of_ne_zero (mul_ne_zero hβ.ne' hc)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero hd)

/-- **The envelope**: `x(s)² ≤ ε β(s)` with the Courant–Snyder invariant `ε` of the motion. -/
theorem sq_le_betaFunction (h : IsHillBasis K c c' d d') (hm : IsHillMotion K x v)
    (hK : Continuous K) (hn : β * γ - α ^ 2 = 1) (s : ℝ) :
    x s ^ 2 ≤ courantSnyderForm α β γ ![x 0, v 0] * betaFunction α β γ c d s := by
  have key : courantSnyderForm α β γ ![x 0, v 0] * betaFunction α β γ c d s
      = x s ^ 2 + (c s * (α * x 0 + β * v 0) - d s * (γ * x 0 + α * v 0)) ^ 2 := by
    rw [congrFun (h.eq_add hm hK).1 s]
    simp only [courantSnyderForm, betaFunction, cons_val_zero, cons_val_one]
    linear_combination (x 0 * c s + v 0 * d s) ^ 2 * hn
  exact key ▸ le_add_of_nonneg_right (sq_nonneg _)

theorem hasDerivAt_betaFunction (h : IsHillBasis K c c' d d') (s : ℝ) :
    HasDerivAt (betaFunction α β γ c d) (-2 * alphaFunction α β γ c c' d d' s) s := by
  have hc := h.cosine.hasDerivAt_position s
  have hd := h.sine.hasDerivAt_position s
  refine ((((hc.pow 2).const_mul β).sub ((hc.const_mul (2 * α)).mul hd)).add
    ((hd.pow 2).const_mul γ)).congr_deriv ?_
  rw [alphaFunction]
  push_cast
  ring

theorem hasDerivAt_alphaFunction (h : IsHillBasis K c c' d d') (s : ℝ) :
    HasDerivAt (alphaFunction α β γ c c' d d')
      (K s * betaFunction α β γ c d s - gammaFunction α β γ c' d' s) s := by
  have hc := h.cosine.hasDerivAt_position s
  have hd := h.sine.hasDerivAt_position s
  have hc' := h.cosine.hasDerivAt_slope s
  have hd' := h.sine.hasDerivAt_slope s
  refine (((((hc.const_mul β).mul hc').sub (((hc.mul hd').add (hd.mul hc')).const_mul α)).add
    ((hd.const_mul γ).mul hd')).neg).congr_deriv ?_
  simp only [betaFunction, gammaFunction]
  ring

/-- The form of the ellipse is invariant under the transposed map of one period. -/
private theorem ellipse_vecMul (hn : β * γ - α ^ 2 = 1) (p q : ℝ) :
    let M := oneTurnMatrix μ α β γ
    β * (p * M 0 0 + q * M 1 0) ^ 2 - 2 * α * (p * M 0 0 + q * M 1 0) * (p * M 0 1 + q * M 1 1)
      + γ * (p * M 0 1 + q * M 1 1) ^ 2 = β * p ^ 2 - 2 * α * p * q + γ * q ^ 2 := by
  intro M
  simp only [M, oneTurnMatrix, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  linear_combination ((β * p ^ 2 - 2 * α * p * q + γ * q ^ 2) * sin μ ^ 2) * hn
    + (β * p ^ 2 - 2 * α * p * q + γ * q ^ 2) * sin_sq_add_cos_sq μ

/-- **The amplitude function has the period of the lattice**, if `(μ, α, β, γ)` are the Twiss
parameters of the map over one period. -/
theorem periodic_beta (h : IsHillBasis K c c' d d') (hK : Continuous K) (hper : Periodic K L)
    (ht : IsTwiss (transferMatrix c c' d d' L) μ α β γ) :
    Periodic (betaFunction α β γ c d) L := by
  intro s
  have hc := congrFun (h.eq_add (h.cosine.comp_add_period hper) hK).1 s
  have hd := congrFun (h.eq_add (h.sine.comp_add_period hper) hK).1 s
  simp only [zero_add] at hc hd
  have e00 : c L = oneTurnMatrix μ α β γ 0 0 := by simp [← ht.eq, transferMatrix]
  have e01 : d L = oneTurnMatrix μ α β γ 0 1 := by simp [← ht.eq, transferMatrix]
  have e10 : c' L = oneTurnMatrix μ α β γ 1 0 := by simp [← ht.eq, transferMatrix]
  have e11 : d' L = oneTurnMatrix μ α β γ 1 1 := by simp [← ht.eq, transferMatrix]
  have key := ellipse_vecMul (μ := μ) ht.normalized (c s) (d s)
  simp only [← e00, ← e01, ← e10, ← e11] at key
  rw [betaFunction, betaFunction, hc, hd]
  linear_combination key

end IsHillBasis

/-- A positive solution of the envelope equation `½ββ'' - ¼β'² + Kβ² = 1`. -/
structure IsBetaFunction (K β β' β'' : ℝ → ℝ) : Prop where
  /-- The amplitude function is positive. -/
  pos : ∀ s, 0 < β s
  hasDerivAt_beta : ∀ s, HasDerivAt β (β' s) s
  hasDerivAt_deriv : ∀ s, HasDerivAt β' (β'' s) s
  /-- The envelope equation. -/
  equation : ∀ s, β s * β'' s / 2 - β' s ^ 2 / 4 + K s * β s ^ 2 = 1

/-- The transported ellipse gives a solution of the envelope equation, with `β' = -2α`. -/
theorem IsHillBasis.isBetaFunction (h : IsHillBasis K c c' d d') (hβ : 0 < β)
    (hn : β * γ - α ^ 2 = 1) :
    IsBetaFunction K (betaFunction α β γ c d) (fun s => -2 * alphaFunction α β γ c c' d d' s)
      (fun s => -2 * (K s * betaFunction α β γ c d s - gammaFunction α β γ c' d' s)) where
  pos := h.betaFunction_pos hβ hn
  hasDerivAt_beta := h.hasDerivAt_betaFunction
  hasDerivAt_deriv s := (h.hasDerivAt_alphaFunction s).const_mul (-2)
  equation s := by
    linear_combination h.beta_mul_gamma_sub hn s

namespace IsBetaFunction

variable {b b' b'' ψ : ℝ → ℝ}

theorem continuous (h : IsBetaFunction K b b' b'') : Continuous b :=
  continuous_iff_continuousAt.2 fun s => (h.hasDerivAt_beta s).continuousAt

/-- The phase `ψ(s) = ∫₀ˢ 1/β` exists. -/
theorem hasDerivAt_phase (h : IsBetaFunction K b b' b'') (s : ℝ) :
    HasDerivAt (fun s => ∫ t in (0 : ℝ)..s, (b t)⁻¹) (b s)⁻¹ s := by
  have hc : Continuous fun t => (b t)⁻¹ := h.continuous.inv₀ fun t => (h.pos t).ne'
  exact hc.integral_hasStrictDerivAt 0 s |>.hasDerivAt

/-- `x = √β (P cos ψ + Q sin ψ)` with `ψ' = 1/β` solves the equation of motion. -/
theorem isHillMotion (h : IsBetaFunction K b b' b'') (hψ : ∀ s, HasDerivAt ψ (b s)⁻¹ s)
    (P Q : ℝ) :
    IsHillMotion K (fun s => √(b s) * (P * cos (ψ s) + Q * sin (ψ s)))
      (fun s => (b' s / 2 * (P * cos (ψ s) + Q * sin (ψ s))
        + (Q * cos (ψ s) - P * sin (ψ s))) / √(b s)) := by
  have hw : ∀ s, HasDerivAt (fun s => √(b s)) (b' s / (2 * √(b s))) s := fun s =>
    (h.hasDerivAt_beta s).sqrt (h.pos s).ne'
  have hu : ∀ s, HasDerivAt (fun s => P * cos (ψ s) + Q * sin (ψ s))
      ((Q * cos (ψ s) - P * sin (ψ s)) * (b s)⁻¹) s := fun s => by
    refine (((hψ s).cos.const_mul P).add ((hψ s).sin.const_mul Q)).congr_deriv ?_
    ring
  have hu' : ∀ s, HasDerivAt (fun s => Q * cos (ψ s) - P * sin (ψ s))
      (-(P * cos (ψ s) + Q * sin (ψ s)) * (b s)⁻¹) s := fun s => by
    refine (((hψ s).cos.const_mul Q).sub ((hψ s).sin.const_mul P)).congr_deriv ?_
    ring
  refine ⟨fun s => ?_, fun s => ?_⟩
  all_goals
    have hr : 0 < √(b s) := sqrt_pos.2 (h.pos s)
    have hbs : b s = √(b s) ^ 2 := (sq_sqrt (h.pos s).le).symm
  · refine ((hw s).mul (hu s)).congr_deriv ?_
    generalize P * cos (ψ s) + Q * sin (ψ s) = U
    generalize Q * cos (ψ s) - P * sin (ψ s) = V
    rw [show (b s)⁻¹ = (√(b s) ^ 2)⁻¹ from congrArg _ hbs]
    field_simp
  · have hb'' := (h.hasDerivAt_deriv s).div_const 2
    refine (((hb''.mul (hu s)).add (hu' s)).div (hw s) hr.ne').congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply]
    have he := h.equation s
    generalize P * cos (ψ s) + Q * sin (ψ s) = U
    generalize Q * cos (ψ s) - P * sin (ψ s) = V
    generalize b' s = b1 at he ⊢
    generalize b'' s = b2 at he ⊢
    rw [hbs] at he
    rw [show (b s)⁻¹ = (√(b s) ^ 2)⁻¹ from congrArg _ hbs]
    generalize √(b s) = r at he hr ⊢
    field_simp
    linear_combination (4 * U) * he

/-- **These are all motions**: `x = a √β cos(ψ + φ)`. -/
theorem exists_eq_cos (h : IsBetaFunction K b b' b'') (hψ : ∀ s, HasDerivAt ψ (b s)⁻¹ s)
    (hm : IsHillMotion K x v) (hK : Continuous K) :
    ∃ a φ : ℝ, ∀ s, x s = a * √(b s) * cos (ψ s + φ) := by
  have hr : 0 < √(b 0) := sqrt_pos.2 (h.pos 0)
  -- the constants `P`, `Q` that fit position and slope at `0`
  set U := x 0 / √(b 0) with hU
  set V := v 0 * √(b 0) - b' 0 / 2 * U with hV
  set P := U * cos (ψ 0) - V * sin (ψ 0) with hP
  set Q := U * sin (ψ 0) + V * cos (ψ 0) with hQ
  have hU' : P * cos (ψ 0) + Q * sin (ψ 0) = U := by
    rw [hP, hQ]
    linear_combination U * sin_sq_add_cos_sq (ψ 0)
  have hV' : Q * cos (ψ 0) - P * sin (ψ 0) = V := by
    rw [hP, hQ]
    linear_combination V * sin_sq_add_cos_sq (ψ 0)
  have e := (h.isHillMotion hψ P Q).unique hm hK (by
      rw [hU', hU, mul_div_cancel₀ _ hr.ne']) (by
      rw [hU', hV', hV]
      field_simp
      ring)
  set z : ℂ := ⟨P, -Q⟩ with hz
  refine ⟨‖z‖, z.arg, fun s => ?_⟩
  have h1 : ‖z‖ * cos z.arg = P := Complex.norm_mul_cos_arg z
  have h2 : ‖z‖ * sin z.arg = -Q := Complex.norm_mul_sin_arg z
  rw [← congrFun e.1 s, cos_add]
  linear_combination (-(√(b s) * cos (ψ s))) * h1 + (√(b s) * sin (ψ s)) * h2

/-- **The phase advance is `∫ ds/β`**: for a periodic amplitude function the matrix over one
period is `cos Ψ + J sin Ψ` with `Ψ = ∫₀ᴸ 1/β`, `α = -β'(0)/2` and `β = β(0)`. -/
theorem transferMatrix_period (h : IsBetaFunction K b b' b'') (hb : IsHillBasis K c c' d d')
    (hK : Continuous K) (hL : b L = b 0) (hL' : b' L = b' 0) :
    transferMatrix c c' d d' L = oneTurnMatrix (∫ s in (0 : ℝ)..L, (b s)⁻¹) (-(b' 0) / 2) (b 0)
      ((1 + (b' 0 / 2) ^ 2) / b 0) := by
  obtain ⟨ψ, hψ, hψ0, hψL⟩ : ∃ ψ : ℝ → ℝ, (∀ s, HasDerivAt ψ (b s)⁻¹ s) ∧ ψ 0 = 0 ∧
      ψ L = ∫ s in (0 : ℝ)..L, (b s)⁻¹ :=
    ⟨_, h.hasDerivAt_phase, intervalIntegral.integral_same, rfl⟩
  have hr : 0 < √(b 0) := sqrt_pos.2 (h.pos 0)
  have hr2 : √(b 0) ^ 2 = b 0 := sq_sqrt (h.pos 0).le
  have hc := (h.isHillMotion hψ (√(b 0))⁻¹ (-(b' 0 / 2) / √(b 0))).unique
    hb.cosine hK (by
      simp only [hψ0, cos_zero, sin_zero, hb.cos_zero]
      field_simp
      ring) (by
      simp only [hψ0, cos_zero, sin_zero, hb.cos_slope_zero]
      field_simp
      ring)
  have hd := (h.isHillMotion hψ 0 (√(b 0))).unique hb.sine hK (by
      simp only [hψ0, sin_zero, hb.sin_zero]
      ring) (by
      simp only [hψ0, cos_zero, sin_zero, hb.sin_slope_zero]
      field_simp
      ring)
  rw [← hψL, transferMatrix, ← hc.1, ← hc.2, ← hd.1, ← hd.2]
  simp only [hL, hL', oneTurnMatrix]
  obtain ⟨r, hr', hbr⟩ : ∃ r, 0 < r ∧ b 0 = r ^ 2 := ⟨_, hr, hr2.symm⟩
  rw [hbr, sqrt_sq hr'.le]
  generalize b' 0 = b1
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one] <;> field_simp <;> ring

/-- The phase advance of the Twiss parameters agrees with `∫ ds/β` up to a multiple of `2π`. -/
theorem exists_integral_eq (h : IsBetaFunction K b b' b'') (hb : IsHillBasis K c c' d d')
    (hK : Continuous K) (hL : b L = b 0) (hL' : b' L = b' 0)
    (ht : IsTwiss (transferMatrix c c' d d' L) μ (-(b' 0) / 2) (b 0)
      ((1 + (b' 0 / 2) ^ 2) / b 0)) :
    ∃ k : ℤ, ∫ s in (0 : ℝ)..L, (b s)⁻¹ = μ + 2 * π * k := by
  set Ψ := ∫ s in (0 : ℝ)..L, (b s)⁻¹
  have e := (h.transferMatrix_period hb hK hL hL').symm.trans ht.eq
  have e01 := congrFun (congrFun e 0) 1
  have e00 := congrFun (congrFun e 0) 0
  simp only [oneTurnMatrix, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one] at e00 e01
  have hs : sin Ψ = sin μ := mul_left_cancel₀ (h.pos 0).ne' e01
  have hc : cos Ψ = cos μ := by
    rw [hs] at e00
    exact add_right_cancel e00
  have hA : (Ψ : Real.Angle) = μ := Real.Angle.cos_sin_inj hc hs
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hA
  exact ⟨k, by linear_combination hk⟩

end IsBetaFunction

end PhysicsMath.Electromagnetism.ParticleBeams

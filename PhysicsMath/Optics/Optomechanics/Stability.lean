module

public import PhysicsMath.Optics.Optomechanics.Linearization
public import PhysicsMath.Optics.Optomechanics.OpticalSpring

/-!
# When is a stationary state stable?

The criterion of Routh and Hurwitz for the quartic of `Linearization.lean` reads, with
`D = κ²/4 + δ²`:

`0 < Ω² D + w` and `w (κ + Γ)² < Γ κ ((D - Ω²)² + (κ + Γ)(Γ D + κ Ω²))`.

So for red detuning the state is stable exactly if its static spring constant `m (Ω² D + w)/D` is
positive, and for blue detuning it is unstable above a power of the light.

## Physical assumptions
Those of `RadiationPressure.lean`, linearized about a stationary state.

## Main results
- **`Setup.isLinearlyStable_iff`**
- `Setup.isLinearlyStable_iff_of_red`, `Setup.isLinearlyStable_iff_of_blue`,
  `Setup.not_isLinearlyStable_of_blue_of_undamped`
- `Setup.exists_growing_motion`: a negative static spring constant makes the state unstable
- `Setup.stability_of_three_states`: **the middle one of three stationary states is unstable**,
  the lower one is stable

## Not covered
The nonlinear motion after an instability (self-sustained oscillations); whether the upper state
of three is stable depends on the parameters, by `isLinearlyStable_iff`.

## References
- M. Aspelmeyer, T. J. Kippenberg, F. Marquardt, *Cavity optomechanics*, Rev. Mod. Phys. 86, 1391
  (2014)
-/

@[expose] public section

open Complex Set PhysicsMath.Mathematics

namespace PhysicsMath.Optics.Optomechanics.Setup

variable (S : Setup) (α₀ : ℂ) (δ E : ℝ)

/-! ### The criterion of Routh and Hurwitz -/

/-- **The stability criterion** for every detuning: the static spring constant is positive, and
the light feeds in less than the losses of cavity and mirror take out. -/
theorem isLinearlyStable_iff :
    S.IsLinearlyStable α₀ δ ↔ 0 < S.freq ^ 2 * S.lorentzDenom δ + S.stiffness α₀ δ
      ∧ S.stiffness α₀ δ * (S.loss + S.damping) ^ 2
        < S.damping * S.loss * ((S.lorentzDenom δ - S.freq ^ 2) ^ 2
          + (S.loss + S.damping) * (S.damping * S.lorentzDenom δ + S.loss * S.freq ^ 2)) := by
  have hκ := S.loss_pos
  have hΓ := S.damping_nonneg
  have hΩ := S.freq_pos
  have hD := S.lorentzDenom_pos δ
  have h3 : 0 < S.loss + S.damping := by linarith
  have h1 : 0 < S.damping * S.lorentzDenom δ + S.loss * S.freq ^ 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hΓ hD.le) (by positivity)
  rw [isLinearlyStable_iff_roots]
  simp only [charPoly_eq]
  rw [forall_re_neg_of_quartic_iff, and_iff_right h3, and_iff_right h1]
  refine and_congr_right fun _ => ?_
  rw [← sub_pos, ← sub_pos (b := S.stiffness α₀ δ * (S.loss + S.damping) ^ 2)]
  refine Iff.of_eq (congrArg (0 < ·) ?_)
  ring

/-- **Red detuning**: stable exactly if the static spring constant is positive. -/
theorem isLinearlyStable_iff_of_red (hδ : δ < 0) (hα : α₀ ≠ 0) :
    S.IsLinearlyStable α₀ δ ↔ 0 < S.freq ^ 2 * S.lorentzDenom δ + S.stiffness α₀ δ := by
  have hκ := S.loss_pos
  have hΓ := S.damping_nonneg
  have hD := S.lorentzDenom_pos δ
  have hw : S.stiffness α₀ δ < 0 := by
    have := S.hbar_pos
    have := S.pull_pos
    have := norm_pos_iff.2 hα
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hδ) S.mass_pos
  rw [isLinearlyStable_iff, and_iff_left_of_imp]
  intro _
  refine (mul_neg_of_neg_of_pos hw (pow_pos (by linarith) 2)).trans_le ?_
  have h1 : 0 ≤ S.damping * S.lorentzDenom δ + S.loss * S.freq ^ 2 :=
    add_nonneg (mul_nonneg hΓ hD.le) (mul_nonneg hκ.le (sq_nonneg _))
  exact mul_nonneg (mul_nonneg hΓ hκ.le)
    (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) h1))

/-- **Blue or no detuning**: the static spring is stiffened, and the state is stable exactly below
a power of the light. -/
theorem isLinearlyStable_iff_of_blue (hδ : 0 ≤ δ) :
    S.IsLinearlyStable α₀ δ ↔ S.stiffness α₀ δ * (S.loss + S.damping) ^ 2
      < S.damping * S.loss * ((S.lorentzDenom δ - S.freq ^ 2) ^ 2
        + (S.loss + S.damping) * (S.damping * S.lorentzDenom δ + S.loss * S.freq ^ 2)) := by
  have hw : 0 ≤ S.stiffness α₀ δ := by
    have := S.hbar_pos
    have := S.mass_pos
    unfold stiffness
    positivity
  have := S.freq_pos
  have := S.lorentzDenom_pos δ
  rw [isLinearlyStable_iff, and_iff_right]
  positivity

/-- A mirror without damping is not stable on the blue side or at resonance, `δ ≥ 0`: blue
detuned light makes the motion grow, and without light it does not decay. -/
theorem not_isLinearlyStable_of_blue_of_undamped (hΓ : S.damping = 0) (hδ : 0 ≤ δ) :
    ¬S.IsLinearlyStable α₀ δ := by
  have hw : 0 ≤ S.stiffness α₀ δ := by
    have := S.hbar_pos
    have := S.mass_pos
    unfold stiffness
    positivity
  rw [S.isLinearlyStable_iff_of_blue α₀ δ hδ, hΓ, zero_mul, zero_mul, not_lt]
  positivity

/-! ### Static instability and the three states -/

/-- **A negative static spring constant** gives a motion that grows exponentially. -/
theorem exists_growing_motion (h : S.freq ^ 2 * S.lorentzDenom δ + S.stiffness α₀ δ < 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ c v, S.IsLinearMotion α₀ δ c (fun t => Real.exp (r * t)) v := by
  set f : ℝ → ℝ := fun r => (r ^ 2 + S.damping * r + S.freq ^ 2)
    * ((r + S.loss / 2) ^ 2 + δ ^ 2) + S.stiffness α₀ δ with hf
  have hκ := S.loss_pos
  have hΓ := S.damping_nonneg
  have h0 : f 0 < 0 := by
    have e : f 0 = S.freq ^ 2 * S.lorentzDenom δ + S.stiffness α₀ δ := by
      simp only [hf, lorentzDenom]
      ring
    rwa [e]
  set M := max 1 (-S.stiffness α₀ δ) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hfM : 0 ≤ f M := by
    have h1 : M ^ 2 ≤ M ^ 2 + S.damping * M + S.freq ^ 2 := by
      linarith [mul_nonneg hΓ hM0, sq_nonneg S.freq]
    have h2 : M ^ 2 ≤ (M + S.loss / 2) ^ 2 + δ ^ 2 := by
      linarith [pow_le_pow_left₀ hM0 (show M ≤ M + S.loss / 2 by linarith) 2, sq_nonneg δ]
    have h3 := mul_le_mul h1 h2 (sq_nonneg M) (le_trans (sq_nonneg M) h1)
    have h4 : M ≤ M ^ 2 * M ^ 2 := by
      rw [← pow_add]
      exact le_self_pow₀ hM1 four_ne_zero
    have h5 : -S.stiffness α₀ δ ≤ M := le_max_right _ _
    simp only [hf]
    linarith
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Ioc hM0 (f := f)
    (by fun_prop : Continuous f).continuousOn ⟨h0, hfM⟩
  have hroot : S.charPoly α₀ δ r = 0 := by
    have : ((f r : ℝ) : ℂ) = 0 := by rw [hfr, ofReal_zero]
    rw [← this]
    simp only [hf, charPoly]
    push_cast
    ring
  obtain ⟨c, v, hm⟩ := S.exists_motion_of_root α₀ δ hroot (by
    rw [ofReal_re]
    linarith [hr.1])
  have e : (fun t : ℝ => (exp ((r : ℂ) * t)).re) = fun t => Real.exp (r * t) := by
    funext t
    rw [← ofReal_mul, exp_ofReal_re]
  exact ⟨r, hr.1, c, v, e ▸ hm⟩

/-- The static spring constant of the linearized equations about a mirror at rest is that of
`OpticalSpring.lean`. -/
theorem static_stiffness_eq (x : ℝ) :
    S.freq ^ 2 * S.lorentzDenom (S.detuning + S.pull * x)
        + S.stiffness (S.staticField E x) (S.detuning + S.pull * x)
      = S.lorentzDenom (S.detuning + S.pull * x) * S.springConstant E x / S.mass := by
  have hm := S.mass_pos.ne'
  have hD := (S.lorentzDenom_pos (S.detuning + S.pull * x)).ne'
  rw [stiffness, springConstant, norm_sq_staticField]
  field_simp

/-- **Of three stationary states the middle one is unstable**, and the one with the least light
shift is stable. -/
theorem stability_of_three_states (h : S.Bistable)
    (h2 : S.cubic S.foldHigh < S.kerrShift * E ^ 2)
    (h1 : S.kerrShift * E ^ 2 < S.cubic S.foldLow) :
    ∃ x₁ x₂ x₃ : ℝ, x₁ < x₂ ∧ x₂ < x₃
      ∧ (∀ x ∈ ({x₁, x₂, x₃} : Set ℝ), S.mass * S.freq ^ 2 * x = S.lightForce E x)
      ∧ S.IsLinearlyStable (S.staticField E x₁) (S.detuning + S.pull * x₁)
      ∧ ∃ r : ℝ, 0 < r ∧ ∃ c v, S.IsLinearMotion (S.staticField E x₂)
          (S.detuning + S.pull * x₂) c (fun t => Real.exp (r * t)) v := by
  have hG := S.pull_pos
  obtain ⟨a, b, c, ha, hab, hbc, hfa, hfb, hfc⟩ := S.three_states_iff.2 ⟨h, h2, h1⟩
  obtain ⟨o1, o2, o3, o4⟩ := S.order_of_three_states ha hab hbc hfa hfb hfc
  obtain ⟨_, h12, hd⟩ := S.fold_properties h
  have hE : E ≠ 0 := by
    rintro rfl
    have := S.cubic_pos ((S.fold_properties h).1.trans h12)
    rw [zero_pow two_ne_zero, mul_zero] at h2
    exact (this.trans h2).false
  have hx : ∀ u : ℝ, S.pull * (u / S.pull) = u := fun u => mul_div_cancel₀ u hG.ne'
  have hrest : ∀ u, S.cubic u = S.kerrShift * E ^ 2 →
      S.mass * S.freq ^ 2 * (u / S.pull) = S.lightForce E (u / S.pull) := fun u hu => by
    rw [← sub_eq_zero, potential_slope_eq, hx, hu, sub_self, mul_zero]
  have hslope : ∀ u, S.cubic u = S.kerrShift * E ^ 2 → ∃ k > 0,
      S.springConstant E (u / S.pull) = k * ((u - S.foldLow) * (u - S.foldHigh)) :=
    fun u hu => by
    have hk : 0 < S.mass * S.freq ^ 2 / S.lorentzDenom (S.detuning + u) * 3 := by
      have := S.mass_pos
      have := S.freq_pos
      have := S.lorentzDenom_pos (S.detuning + u)
      positivity
    refine ⟨_, hk, ?_⟩
    rw [S.springConstant_eq_of_rest E (by rw [hx, hu]), hx,
      (S.hasDerivAt_cubic u).unique (hd u)]
    ring
  have hfield : ∀ x, S.staticField E x ≠ 0 := fun x => div_ne_zero (ofReal_ne_zero.2 hE)
    (by simpa using S.staticDenom_ne_zero (S.detuning + S.pull * x))
  have hsign : ∀ x, 0 < S.lorentzDenom (S.detuning + S.pull * x) / S.mass := fun x =>
    div_pos (S.lorentzDenom_pos _) S.mass_pos
  refine ⟨a / S.pull, b / S.pull, c / S.pull, div_lt_div_of_pos_right hab hG,
    div_lt_div_of_pos_right hbc hG, ?_, ?_, ?_⟩
  · rintro x (rfl | rfl | rfl)
    exacts [hrest a hfa, hrest b hfb, hrest c hfc]
  · have hred : S.detuning + S.pull * (a / S.pull) < 0 := by
      have hΔ : S.detuning < 0 := by
        have : 0 ≤ √3 / 2 * S.loss := by
          have := S.loss_pos
          positivity
        exact h.trans_le (neg_nonpos.2 this)
      have : S.foldLow < -S.detuning := by
        have := Real.sqrt_nonneg (S.detuning ^ 2 - 3 * S.loss ^ 2 / 4)
        unfold foldLow
        linarith
      rw [hx]
      linarith
    rw [S.isLinearlyStable_iff_of_red _ _ hred (hfield _), static_stiffness_eq,
      mul_div_right_comm]
    obtain ⟨k, hk, e⟩ := hslope a hfa
    rw [e]
    exact mul_pos (hsign _) (mul_pos hk (mul_pos_of_neg_of_neg (by linarith) (by linarith)))
  · refine S.exists_growing_motion _ _ ?_
    rw [static_stiffness_eq, mul_div_right_comm]
    obtain ⟨k, hk, e⟩ := hslope b hfb
    rw [e]
    exact mul_neg_of_pos_of_neg (hsign _)
      (mul_neg_of_pos_of_neg hk (mul_neg_of_pos_of_neg (by linarith) (by linarith)))

end PhysicsMath.Optics.Optomechanics.Setup

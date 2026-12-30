module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Electromagnetism.ChargesInFields.AxialSymmetry
public import PhysicsMath.Mathematics.AdiabaticOscillator

/-!
# The magnetic moment as an adiabatic invariant

A charge in a uniform magnetic field `b(εt)` along `z` that changes slowly in time, with the
induced electric field. In the frame that turns with half the gyration frequency the motion across
the field is that of an oscillator with the frequency `|q| b/(2m)`, and the magnetic moment
`μ = m v_⊥²/(2b)` is, up to a constant of the motion, `|q|/2` times the action of that oscillator.
Hence `μ` changes only by `O(ε)` during times of order `1/ε`, in which the field changes by a
factor of order one.

## Physical assumptions
- The equations of motion of `Motion.lean`.
- The field is given: uniform, with the potential `b(εt) (-y, x, 0)/2` of
  `AxialSymmetry.lean`. The induced electric field has an axis, which is part of the input. It is
  the quasi-static field: the current that would drive it is neglected.

Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `magneticMomentOf m b v`

## Main results
- `axialFields_uniform`
- `adiabatic_magneticMoment`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*
- T. G. Northrop, E. Teller, *Stability of the adiabatic motion of charged particles in the
  earth's field*, Phys. Rev. **117**, 215 (1960), doi 10.1103/PhysRev.117.215
-/

@[expose] public section

open Set Matrix PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped InnerProductSpace

namespace PhysicsMath.Electromagnetism.ChargesInFields

variable {q m ε : ℝ} {b : ℝ → ℝ} {x v : ℝ → Space}

/-- The magnetic moment `m v_⊥²/(2B)` of the gyration in the field `B` along `z`. -/
noncomputable def magneticMomentOf (m B : ℝ) (v : Space) : ℝ :=
  m * (v 0 ^ 2 + v 1 ^ 2) / (2 * B)

/-- The potential `α = b(εt)/2` gives the uniform field `b(εt)` along `z` and the induced field
`(ε b'/2) (y, -x, 0)`. -/
theorem axialFields_uniform (hb : Differentiable ℝ b) (ε t : ℝ) (y : Space) :
    axialElectric (fun t _ _ => b (ε * t) / 2) t y
        = (ε * deriv b (ε * t) / 2) • ![y 1, -y 0, 0] ∧
      axialMagnetic (fun t _ _ => b (ε * t) / 2) t y = ![0, 0, b (ε * t)] := by
  have hα : Differentiable ℝ fun p : ℝ × ℝ × ℝ => b (ε * p.1) / 2 := by fun_prop
  obtain ⟨hE, hB⟩ := axialFields_eq (α := fun t _ _ => b (ε * t) / 2) hα t y
  set p : ℝ × ℝ × ℝ := (t, y 0 ^ 2 + y 1 ^ 2, y 2)
  have hf : HasFDerivAt (fun p : ℝ × ℝ × ℝ => b (ε * p.1) / 2)
      ((ε * deriv b (ε * t) / 2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p := by
    have h1 : HasDerivAt (fun s => b (ε * s) / 2) (ε * deriv b (ε * t) / 2) t := by
      refine (((hb (ε * t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_mul ε)).div_const
        2).congr_deriv ?_
      ring
    exact h1.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p))
  refine ⟨?_, ?_⟩
  · rw [hE, hf.fderiv]
    simp
  · rw [hB, hf.fderiv]
    funext i
    fin_cases i <;> simp; ring

/-- **The magnetic moment is an adiabatic invariant**: for a field `b(εt)` with a `C²` positive
`b`, fixed initial data and a fixed `T`, there is a constant `C` such that for all small `ε` and
all times up to `T/ε` the magnetic moment of the motion differs from its initial value by at most
`C ε`. -/
theorem adiabatic_magneticMoment (hm : 0 < m) (hq : q ≠ 0) (hb : ContDiff ℝ 2 b)
    (hb0 : ∀ s, 0 < b s) (x₀ v₀ : Space) {T : ℝ} (hT : 0 < T) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ x v : ℝ → Space,
      IsChargeMotion q m (axialElectric fun t _ _ => b (ε * t) / 2)
        (axialMagnetic fun t _ _ => b (ε * t) / 2) x v → x 0 = x₀ → v 0 = v₀ →
      ∀ t ∈ Icc 0 (T / ε),
        |magneticMomentOf m (b (ε * t)) (v t) - magneticMomentOf m (b 0) v₀| ≤ C * ε := by
  have hbd : Differentiable ℝ b := hb.differentiable two_ne_zero
  have hb1 : ContDiff ℝ 1 (deriv b) := ((contDiff_succ_iff_deriv (n := 1)).1 hb).2.2
  have hq' : 0 < |q| := abs_pos.2 hq
  -- `h = b'/b²` and its derivative are bounded on `[0, T]`
  set h : ℝ → ℝ := fun s => deriv b s / b s ^ 2 with hh
  have hhc : ContDiff ℝ 1 h :=
    hb1.div ((hb.of_le one_le_two).pow 2) fun s => pow_ne_zero 2 (hb0 s).ne'
  obtain ⟨H, hH⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hhc.continuous.continuousOn
  obtain ⟨H1, hH1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hhc.continuous_deriv le_rfl).continuousOn
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 h0T)
  have hH10 : 0 ≤ H1 := (norm_nonneg _).trans (hH1 0 h0T)
  set a := m / |q| * H with ha
  set k := m / |q| * H1 with hk
  have ha0 : 0 ≤ a := mul_nonneg (div_nonneg hm.le hq'.le) hH0
  have hk0 : 0 ≤ k := mul_nonneg (div_nonneg hm.le hq'.le) hH10
  -- the initial action
  set w₀ : ℝ := q * b 0 / (2 * m) with hw₀
  set Ω₀ : ℝ := |q| * b 0 / (2 * m) with hΩ₀
  set I₀ : ℝ := oscillatorAction Ω₀ ((x₀ 0 : ℂ) + x₀ 1 * Complex.I)
    (((v₀ 0 - w₀ * x₀ 1 : ℝ) : ℂ) + (v₀ 1 + w₀ * x₀ 0 : ℝ) * Complex.I) with hI₀
  have hΩ₀0 : 0 < Ω₀ := div_pos (mul_pos hq' (hb0 0)) (mul_pos two_pos hm)
  have hI₀0 : 0 ≤ I₀ := (abs_nonneg _).trans (abs_inner_le_oscillatorAction hΩ₀0 _ _)
  set X := Real.exp (2 * k * T) with hX
  refine ⟨|q| / 2 * ((a * (4 * X + 1) + 4 * k * T * X) * I₀), min 1 (1 / (2 * a + 1)),
    lt_min one_pos (by positivity), fun ε hε hε₀ x v hmot hx hv t ht => ?_⟩
  have hε1 : ε ≤ 1 := hε₀.trans (min_le_left _ _)
  have haε : ε * a ≤ 1 / 2 := by
    have h1 := hε₀.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith [mul_nonneg hε.le ha0]
  -- the turning frame
  set θ' : ℝ → ℝ := fun s => q * b (ε * s) / (2 * m) with hθ'
  have hθ'c : Continuous θ' :=
    (continuous_const.mul (hbd.continuous.comp (continuous_const_mul ε))).div_const _
  set θ : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, θ' u with hθ
  have hθd : ∀ s, HasDerivAt θ (θ' s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hθ'c.intervalIntegrable _ _)
      (hθ'c.stronglyMeasurableAtFilter _ _) hθ'c.continuousAt
  have hθ0 : θ 0 = 0 := by simp [hθ]
  have hbε : ∀ s, HasDerivAt (fun s => b (ε * s)) (ε * deriv b (ε * s)) s := fun s => by
    refine ((hbd (ε * s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_mul ε)).congr_deriv ?_
    ring
  set θ'' : ℝ → ℝ := fun s => q * (ε * deriv b (ε * s)) / (2 * m) with hθ''
  have hθ'd : ∀ s, HasDerivAt θ' (θ'' s) s := fun s => ((hbε s).const_mul q).div_const _
  set η0 : ℝ → ℝ := fun s => Real.cos (θ s) * x s 0 - Real.sin (θ s) * x s 1 with hη0
  set η1 : ℝ → ℝ := fun s => Real.sin (θ s) * x s 0 + Real.cos (θ s) * x s 1 with hη1
  set p0 : ℝ → ℝ := fun s => Real.cos (θ s) * v s 0 - Real.sin (θ s) * v s 1 - θ' s * η1 s
    with hp0
  set p1 : ℝ → ℝ := fun s => Real.sin (θ s) * v s 0 + Real.cos (θ s) * v s 1 + θ' s * η0 s
    with hp1
  have hxd := fun s => hasDerivAt_pi.1 (hmot.position s)
  have hη0d : ∀ s, HasDerivAt η0 (p0 s) s := fun s => by
    refine (((hθd s).cos.mul (hxd s 0)).sub ((hθd s).sin.mul (hxd s 1))).congr_deriv ?_
    simp only [hp0, hη1]
    ring
  have hη1d : ∀ s, HasDerivAt η1 (p1 s) s := fun s => by
    refine (((hθd s).sin.mul (hxd s 0)).add ((hθd s).cos.mul (hxd s 1))).congr_deriv ?_
    simp only [hp1, hη0]
    ring
  have hvd : ∀ s, HasDerivAt (fun s => v s 0) (θ'' s * x s 1 + 2 * θ' s * v s 1) s ∧
      HasDerivAt (fun s => v s 1) (-(θ'' s * x s 0) - 2 * θ' s * v s 0) s := by
    intro s
    have h1 := hasDerivAt_pi.1 (hmot.hasDerivAt_velocity hm.ne' s)
    obtain ⟨hE, hB⟩ := axialFields_uniform hbd ε s (x s)
    have hm' := hm.ne'
    constructor
    · refine (h1 0).congr_deriv ?_
      simp only [hE, hB, hθ', hθ'', Pi.smul_apply, Pi.add_apply, smul_eq_mul, cross_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, sub_zero]
      field_simp
    · refine (h1 1).congr_deriv ?_
      simp only [hE, hB, hθ', hθ'', Pi.smul_apply, Pi.add_apply, smul_eq_mul, cross_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_sub]
      field_simp
      ring
  have hp0d : ∀ s, HasDerivAt p0 (-(θ' s ^ 2) * η0 s) s := fun s => by
    refine ((((hθd s).cos.mul (hvd s).1).sub ((hθd s).sin.mul (hvd s).2)).sub
      ((hθ'd s).mul (hη1d s))).congr_deriv ?_
    simp only [hp1, hη0, hη1]
    ring
  have hp1d : ∀ s, HasDerivAt p1 (-(θ' s ^ 2) * η1 s) s := fun s => by
    refine ((((hθd s).sin.mul (hvd s).1).add ((hθd s).cos.mul (hvd s).2)).add
      ((hθ'd s).mul (hη0d s))).congr_deriv ?_
    simp only [hp0, hη0, hη1]
    ring
  set η : ℝ → ℂ := fun s => (η0 s : ℂ) + η1 s * Complex.I with hη
  set p : ℝ → ℂ := fun s => (p0 s : ℂ) + p1 s * Complex.I with hp
  have hηd : ∀ s, HasDerivAt η (p s) s := fun s =>
    (hη0d s).ofReal_comp.add ((hη1d s).ofReal_comp.mul_const _)
  set Ω : ℝ → ℝ := fun s => |q| * b (ε * s) / (2 * m) with hΩ
  have hΩsq : ∀ s, Ω s ^ 2 = θ' s ^ 2 := fun s => by
    simp only [hΩ, hθ', div_pow, mul_pow, sq_abs]
  have hpd : ∀ s, HasDerivAt p (-(Ω s ^ 2) • η s) s := fun s => by
    refine ((hp0d s).ofReal_comp.add ((hp1d s).ofReal_comp.mul_const _)).congr_deriv ?_
    rw [hΩsq, Complex.real_smul, hη]
    push_cast
    ring
  have hΩ0 : ∀ s, 0 < Ω s := fun s => div_pos (mul_pos hq' (hb0 _)) (mul_pos two_pos hm)
  have hΩd : ∀ s, HasDerivAt Ω (|q| * (ε * deriv b (ε * s)) / (2 * m)) s := fun s =>
    ((hbε s).const_mul |q|).div_const _
  have hg : ∀ s, |q| * (ε * deriv b (ε * s)) / (2 * m) / (2 * Ω s ^ 2)
      = ε * (m / |q|) * h (ε * s) := fun s => by
    have := (hb0 (ε * s)).ne'
    have := hm.ne'
    have := hq'.ne'
    simp only [hΩ, hh]
    field_simp
  have hgd : ∀ s, HasDerivAt (fun s => |q| * (ε * deriv b (ε * s)) / (2 * m) / (2 * Ω s ^ 2))
      (ε * (m / |q|) * (ε * deriv h (ε * s))) s := fun s => by
    simp only [hg]
    refine ((((hhc.differentiable one_ne_zero) (ε * s)).hasDerivAt.comp s
      ((hasDerivAt_id' s).const_mul ε)).const_mul _).congr_deriv ?_
    ring
  have hrange : ∀ s ∈ Icc 0 (T / ε), ε * s ∈ Icc 0 T := fun s hs =>
    ⟨mul_nonneg hε.le hs.1, by
      have := (le_div_iff₀ hε).1 hs.2
      linarith⟩
  have hmq : 0 ≤ m / |q| := div_nonneg hm.le hq'.le
  have key := abs_oscillatorAction_sub_le (τ := T / ε) (γ := ε * a) (κ := ε ^ 2 * k) hηd hpd
    (fun s _ => hΩ0 s) (fun s _ => hΩd s) (fun s _ => hgd s)
    (fun s hs => by
      rw [hg, abs_mul, abs_of_nonneg (mul_nonneg hε.le hmq), ha, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hH _ (hrange s hs)) (mul_nonneg hε.le hmq))
    haε
    (fun s hs => by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hε.le hmq), abs_mul ε, abs_of_pos hε, hk]
      have h1 : |deriv h (ε * s)| ≤ H1 := hH1 _ (hrange s hs)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hε.le)
        (mul_nonneg hε.le hmq)).trans_eq (by ring))
    ht
  -- the initial values do not depend on `ε`
  have hinit : oscillatorAction (Ω 0) (η 0) (p 0) = I₀ := by
    have hxc : x 0 0 = x₀ 0 ∧ x 0 1 = x₀ 1 := by rw [hx]; exact ⟨rfl, rfl⟩
    have hvc : v 0 0 = v₀ 0 ∧ v 0 1 = v₀ 1 := by rw [hv]; exact ⟨rfl, rfl⟩
    simp only [hI₀, hΩ, hη, hp, hp0, hp1, hη0, hη1, hθ', hθ0, mul_zero, Real.cos_zero,
      Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add, hxc.1, hxc.2, hvc.1,
      hvc.2, ← hw₀, ← hΩ₀]
  -- the angular momentum in the turning frame is constant
  set Λ : ℝ → ℝ := fun s => η0 s * p1 s - η1 s * p0 s with hΛ
  have hΛd : ∀ s, HasDerivAt Λ 0 s := fun s => by
    refine (((hη0d s).mul (hp1d s)).sub ((hη1d s).mul (hp0d s))).congr_deriv ?_
    ring
  have hΛc : Λ t = Λ 0 :=
    is_const_of_deriv_eq_zero (fun s => (hΛd s).differentiableAt) (fun s => (hΛd s).deriv) t 0
  have hμ : ∀ s, magneticMomentOf m (b (ε * s)) (v s)
      = |q| / 2 * oscillatorAction (Ω s) (η s) (p s) - q / 2 * Λ s := by
    intro s
    have hn : ∀ a b : ℝ, ‖(a : ℂ) + b * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I]
    have hv2 : v s 0 ^ 2 + v s 1 ^ 2
        = p0 s ^ 2 + p1 s ^ 2 + θ' s ^ 2 * (η0 s ^ 2 + η1 s ^ 2) - 2 * θ' s * Λ s := by
      simp only [hΛ, hp0, hp1, hη0, hη1]
      linear_combination (-(v s 0 ^ 2 + v s 1 ^ 2)) * Real.cos_sq_add_sin_sq (θ s)
    have h1 := (hb0 (ε * s)).ne'
    have h2 := hm.ne'
    have h3 := hq'.ne'
    rw [magneticMomentOf, hv2, oscillatorAction, hη, hp]
    simp only [hn, ← hΩsq]
    simp only [hΩ, hθ', div_pow, mul_pow, sq_abs]
    field_simp
    rw [sq_abs]
    ring
  have hμ0 : magneticMomentOf m (b 0) v₀ = |q| / 2 * I₀ - q / 2 * Λ 0 := by
    have h1 := hμ 0
    rwa [mul_zero, hv, hinit] at h1
  have hsub : magneticMomentOf m (b (ε * t)) (v t) - magneticMomentOf m (b 0) v₀
      = |q| / 2 * (oscillatorAction (Ω t) (η t) (p t) - I₀) := by
    rw [hμ, hμ0, hΛc]
    ring
  rw [hsub, abs_mul, abs_of_nonneg (div_nonneg hq'.le zero_le_two)]
  rw [hinit] at key
  refine (mul_le_mul_of_nonneg_left key (div_nonneg hq'.le zero_le_two)).trans ?_
  have hexp : 2 * (ε ^ 2 * k) * (T / ε) = 2 * k * T * ε := by
    field_simp
  have hexp' : 4 * (ε ^ 2 * k) * (T / ε) = 4 * k * T * ε := by
    field_simp
  have hE : Real.exp (2 * (ε ^ 2 * k) * (T / ε)) ≤ X := by
    rw [hexp]
    exact Real.exp_le_exp.2 (mul_le_of_le_one_right (by positivity) hε1)
  rw [hexp']
  have hstep : (ε * a * (4 * Real.exp (2 * (ε ^ 2 * k) * (T / ε)) + 1)
      + 4 * k * T * ε * Real.exp (2 * (ε ^ 2 * k) * (T / ε))) * I₀
      ≤ (ε * a * (4 * X + 1) + 4 * k * T * ε * X) * I₀ := by
    refine mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hε.le ha0))
      (mul_le_mul_of_nonneg_left hE (by positivity))) hI₀0
  exact (mul_le_mul_of_nonneg_left hstep (div_nonneg hq'.le zero_le_two)).trans_eq (by ring)

end PhysicsMath.Electromagnetism.ChargesInFields

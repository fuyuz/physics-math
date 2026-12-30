module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import PhysicsMath.Electromagnetism.ChargesInFields.Motion
public import PhysicsMath.Mathematics.AutonomousUniqueness
public import PhysicsMath.Mathematics.PeriodicPhase

/-!
# The drift in a magnetic field with a gradient

A charge in the field `B = B₀ (1 + x/ℓ)` along `z`. The speed across the field is constant and the
direction `θ` of the velocity turns with the frequency `ω₀ (1 + x/ℓ)`, `ω₀ = q B₀/m`, while
`(1 + x/ℓ)² = 1 + 2 (P - V cos θ)/(ω₀ ℓ)` with a constant `P`. So for an orbit that is small
compared with `ℓ` the motion is solved exactly: `x` and the velocity are periodic, and in each
period the particle moves by the same step along `y`. For `ℓ → ∞` the mean velocity is
`V²/(2 ω₀ ℓ) = m V²/(2 q B₀ ℓ)`: the drift of the gradient of `B`, of opposite signs for opposite
charges.

## Physical assumptions
- The equations of motion of `Motion.lean`.
- The field is given. `B = (0, 0, B₀ (1 + x/ℓ))` has `∇ · B = 0` but `∇ × B ≠ 0`: it needs a
  current, or is the first approximation of a field near a point.

Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `gradientField B₀ ℓ`
- `perpSpeed v₀`, `IsSmallOrbit ω₀ ℓ x₀ v₀`, `meanDrift ω₀ ℓ x₀ v₀`

## Main results
- `exists_gradientMotion`, `gradientMotion_unique`
- `IsChargeMotion.periodic_drift`: the periodic motion and the step along `y`
- `tendsto_meanDrift`, `gradient_drift`

## References
- J. D. Jackson, *Classical Electrodynamics*
- T. G. Northrop, E. Teller, *Stability of the adiabatic motion of charged particles in the
  earth's field*, Phys. Rev. **117**, 215 (1960), doi 10.1103/PhysRev.117.215
-/

@[expose] public section

open MeasureTheory Filter Set Matrix PhysicsMath.Mathematics
open PhysicsMath.Electromagnetism.Electrostatics
open scoped Real Topology

namespace PhysicsMath.Electromagnetism.ChargesInFields

variable {q m B₀ ℓ ω₀ : ℝ} {x₀ v₀ : Space} {x v : ℝ → Space}

/-- The magnetic field `B₀ (1 + x/ℓ)` along `z`. -/
noncomputable def gradientField (B₀ ℓ : ℝ) : ℝ → Space → Space :=
  fun _ y => ![0, 0, B₀ * (1 + y 0 / ℓ)]

/-- The speed across the field. -/
noncomputable def perpSpeed (v₀ : Space) : ℝ :=
  √(v₀ 0 ^ 2 + v₀ 1 ^ 2)

/-- The orbit that starts at `x₀` with `v₀` is small compared with the length `ℓ` over which the
field changes. -/
structure IsSmallOrbit (ω₀ ℓ : ℝ) (x₀ v₀ : Space) : Prop where
  /-- The length on which the field varies is positive. -/
  length_pos : 0 < ℓ
  /-- The field at the initial position is positive. -/
  field_pos : 0 < 1 + x₀ 0 / ℓ
  /-- The orbit is small enough to stay where the field is positive. -/
  small : 4 * perpSpeed v₀ / (|ω₀| * ℓ) < (1 + x₀ 0 / ℓ) ^ 2

/-- `(1 + x/ℓ)²` as a function of the direction `u` of the velocity. -/
noncomputable def fieldSq (ω₀ ℓ : ℝ) (x₀ v₀ : Space) (u : ℝ) : ℝ :=
  (1 + x₀ 0 / ℓ) ^ 2 + 2 * (v₀ 1 - perpSpeed v₀ * Real.cos u) / (ω₀ * ℓ)

/-- The mean velocity along `y`: `V ∫ cos u/s du / ∫ du/s` with `s = 1 + x/ℓ`. -/
noncomputable def meanDrift (ω₀ ℓ : ℝ) (x₀ v₀ : Space) : ℝ :=
  perpSpeed v₀ * (∫ u in (0 : ℝ)..2 * π, Real.cos u * (√(fieldSq ω₀ ℓ x₀ v₀ u))⁻¹)
    / ∫ u in (0 : ℝ)..2 * π, (√(fieldSq ω₀ ℓ x₀ v₀ u))⁻¹

theorem IsSmallOrbit.fieldSq_pos (h : IsSmallOrbit ω₀ ℓ x₀ v₀) (hω : ω₀ ≠ 0) (u : ℝ) :
    0 < fieldSq ω₀ ℓ x₀ v₀ u := by
  have hV : |v₀ 1| ≤ perpSpeed v₀ := by
    rw [perpSpeed, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have h1 : |v₀ 1 - perpSpeed v₀ * Real.cos u| ≤ 2 * perpSpeed v₀ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show 0 ≤ perpSpeed v₀ from Real.sqrt_nonneg _), two_mul]
    exact add_le_add hV
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one u))
  have hd : 0 < |ω₀| * ℓ := mul_pos (abs_pos.2 hω) h.length_pos
  have h2 : |2 * (v₀ 1 - perpSpeed v₀ * Real.cos u) / (ω₀ * ℓ)|
      ≤ 4 * perpSpeed v₀ / (|ω₀| * ℓ) := by
    rw [abs_div, abs_mul, abs_mul ω₀, abs_two, abs_of_pos h.length_pos]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  have h3 := (abs_le.1 h2).1
  rw [fieldSq]
  linarith [h.small]

private theorem perpSpeed_mul_sin_cos (v₀ : Space) :
    ∃ θ₀ : ℝ, perpSpeed v₀ * Real.sin θ₀ = v₀ 0 ∧ perpSpeed v₀ * Real.cos θ₀ = v₀ 1 := by
  set z : ℂ := ⟨v₀ 1, v₀ 0⟩ with hz
  have hn : ‖z‖ = perpSpeed v₀ := by
    rw [perpSpeed, Complex.norm_def, Complex.normSq_apply, hz]
    congr 1
    ring
  exact ⟨z.arg, by rw [← hn, Complex.norm_mul_sin_arg],
    by rw [← hn, Complex.norm_mul_cos_arg]⟩

/-- **The exact motion** of a small orbit: it exists, `x` and the velocity have a period
`K/ω₀`, `K = ∫ du/s`, and in one period the particle moves by `V ∫ cos u/s du/ω₀` along `y`. -/
theorem exists_gradientMotion (hm : m ≠ 0) (hω : q * B₀ / m ≠ 0)
    (h : IsSmallOrbit (q * B₀ / m) ℓ x₀ v₀) :
    ∃ x v : ℝ → Space, IsChargeMotion q m 0 (gradientField B₀ ℓ) x v ∧ x 0 = x₀ ∧ v 0 = v₀ ∧
      ∀ t, x (t + (∫ u in (0 : ℝ)..2 * π, (√(fieldSq (q * B₀ / m) ℓ x₀ v₀ u))⁻¹)
            / (q * B₀ / m)) 0 = x t 0 ∧
        v (t + (∫ u in (0 : ℝ)..2 * π, (√(fieldSq (q * B₀ / m) ℓ x₀ v₀ u))⁻¹)
            / (q * B₀ / m)) = v t ∧
        x (t + (∫ u in (0 : ℝ)..2 * π, (√(fieldSq (q * B₀ / m) ℓ x₀ v₀ u))⁻¹)
            / (q * B₀ / m)) 1 - x t 1
          = perpSpeed v₀ * (∫ u in (0 : ℝ)..2 * π,
              Real.cos u * (√(fieldSq (q * B₀ / m) ℓ x₀ v₀ u))⁻¹) / (q * B₀ / m) := by
  set ω := q * B₀ / m with hωd
  set V := perpSpeed v₀ with hV
  set s : ℝ → ℝ := fun u => √(fieldSq ω ℓ x₀ v₀ u) with hs
  have hD : ∀ u, 0 < fieldSq ω ℓ x₀ v₀ u := h.fieldSq_pos hω
  have hspos : ∀ u, 0 < s u := fun u => Real.sqrt_pos.2 (hD u)
  have hsc : Continuous s := by
    simp only [hs, fieldSq]
    fun_prop
  have hsper : Function.Periodic s (2 * π) := fun u => by
    simp only [hs, fieldSq, Real.cos_add_two_pi]
  obtain ⟨θ₀, hsin, hcos⟩ := perpSpeed_mul_sin_cos v₀
  rw [← hV] at hsin hcos
  obtain ⟨θ, hθ0, hθd, hθper⟩ := exists_periodicPhase hsc hspos Real.two_pi_pos hsper ω θ₀
  set T := (∫ u in (0 : ℝ)..2 * π, (s u)⁻¹) / ω with hT
  have hθT := hθper hω
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun t => (hθd t).continuousAt
  have hcc : Continuous fun t => V * Real.cos (θ t) :=
    continuous_const.mul (Real.continuous_cos.comp hθc)
  set Y : ℝ → ℝ := fun t => x₀ 1 + ∫ τ in (0 : ℝ)..t, V * Real.cos (θ τ) with hY
  have hYd : ∀ t, HasDerivAt Y (V * Real.cos (θ t)) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hcc.intervalIntegrable _ _)
      (hcc.stronglyMeasurableAtFilter _ _) hcc.continuousAt).const_add _
  set X : ℝ → Space := fun t => ![ℓ * (s (θ t) - 1), Y t, x₀ 2 + v₀ 2 * t] with hX
  set W : ℝ → Space := fun t => ![V * Real.sin (θ t), V * Real.cos (θ t), v₀ 2] with hW
  have hℓ := h.length_pos.ne'
  have hfield : ∀ t, gradientField B₀ ℓ t (X t) = ![0, 0, B₀ * s (θ t)] := by
    intro t
    have e : 1 + ℓ * (s (θ t) - 1) / ℓ = s (θ t) := by
      rw [mul_div_cancel_left₀ _ hℓ]
      ring
    simp only [gradientField, hX, Matrix.cons_val_zero, e]
  have hsd : ∀ t, HasDerivAt (fun t => s (θ t)) (V * Real.sin (θ t) / ℓ) t := by
    intro t
    have h1 : HasDerivAt (fun t => fieldSq ω ℓ x₀ v₀ (θ t))
        (2 * (V * Real.sin (θ t) * (ω * s (θ t))) / (ω * ℓ)) t := by
      refine ((((((hθd t).cos).const_mul V).const_sub (v₀ 1)).const_mul 2).div_const
        (ω * ℓ)).const_add ((1 + x₀ 0 / ℓ) ^ 2) |>.congr_deriv ?_
      ring
    refine (h1.sqrt (hD _).ne').congr_deriv ?_
    have := (hspos (θ t)).ne'
    change _ / (2 * s (θ t)) = _
    field_simp
  refine ⟨X, W, ⟨fun t => hasDerivAt_pi.2 fun i => ?_, fun t => hasDerivAt_pi.2 fun i => ?_⟩,
    ?_, ?_, fun t => ⟨?_, ?_, ?_⟩⟩
  · fin_cases i
    · refine (((hsd t).sub_const 1).const_mul ℓ).congr_deriv ?_
      simp only [hW, Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
    · exact hYd t
    · refine (((hasDerivAt_id' t).const_mul (v₀ 2)).const_add (x₀ 2)).congr_deriv ?_
      simp [hW]
  · rw [hfield]
    fin_cases i
    · refine ((((hθd t).sin).const_mul V).const_mul m).congr_deriv ?_
      simp only [hW, hωd, cross_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add,
        mul_zero, sub_zero]
      field_simp
    · refine ((((hθd t).cos).const_mul V).const_mul m).congr_deriv ?_
      simp only [hW, hωd, cross_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add,
        mul_zero, zero_sub]
      field_simp
    · refine (hasDerivAt_const t (m * v₀ 2)).congr_deriv ?_
      simp [cross_apply, hW]
  · have h0 : s θ₀ = 1 + x₀ 0 / ℓ := by
      have e : fieldSq ω ℓ x₀ v₀ θ₀ = (1 + x₀ 0 / ℓ) ^ 2 := by
        rw [fieldSq, ← hV, hcos, sub_self, mul_zero, zero_div, add_zero]
      simp only [hs, e]
      exact Real.sqrt_sq h.field_pos.le
    funext i
    fin_cases i
    · simp only [hX, hθ0, h0, Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp [hX, hY]
    · simp [hX]
  · funext i
    fin_cases i <;> simp [hW, hθ0, hsin, hcos]
  · simp only [hX, Matrix.cons_val_zero, hθT, hsper (θ t)]
  · simp only [hW, hθT, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · have hper : Function.Periodic (fun t => V * Real.cos (θ t)) T := fun u => by
      simp only [hθT, Real.cos_add_two_pi]
    have hstep : Y (t + T) - Y t = ∫ τ in (0 : ℝ)..T, V * Real.cos (θ τ) := by
      have h1 := hper.intervalIntegral_add_eq t 0
      rw [zero_add] at h1
      simp only [hY]
      rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
        (hcc.intervalIntegrable _ _) (hcc.intervalIntegrable _ _), h1]
    have hsubst : ∫ τ in (0 : ℝ)..T, V * Real.cos (θ τ)
        = V * (∫ u in (0 : ℝ)..2 * π, Real.cos u * (s u)⁻¹) / ω := by
      set g : ℝ → ℝ := fun u => V * (Real.cos u * (s u)⁻¹) / ω with hg
      have hgc : Continuous g :=
        (continuous_const.mul (Real.continuous_cos.mul (hsc.inv₀ fun u => (hspos u).ne'))).div_const
          ω
      have hgper : Function.Periodic g (2 * π) := fun u => by
        simp only [hg, Real.cos_add_two_pi, hsper u]
      have h1 := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := T) (f := θ)
        (f' := fun t => ω * s (θ t)) (g := g) (fun t _ => hθd t)
        ((continuous_const.mul (hsc.comp hθc)).continuousOn) hgc
      have h2 : ∀ τ, (g ∘ θ) τ * (ω * s (θ τ)) = V * Real.cos (θ τ) := fun τ => by
        have := (hspos (θ τ)).ne'
        simp only [hg, Function.comp_apply]
        field_simp
      have h3 : θ T = θ₀ + 2 * π := by
        have := hθT 0
        rwa [zero_add, hθ0] at this
      have h4 := hgper.intervalIntegral_add_eq θ₀ 0
      rw [zero_add] at h4
      simp only [h2, hθ0, h3] at h1
      rw [h1, h4]
      simp only [hg]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
    simp only [hX, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hstep, hsubst]

/-- There is only one motion with given initial position and velocity. -/
theorem gradientMotion_unique (hm : m ≠ 0) {y w : ℝ → Space}
    (h : IsChargeMotion q m 0 (gradientField B₀ ℓ) x v)
    (h' : IsChargeMotion q m 0 (gradientField B₀ ℓ) y w) (hx : x 0 = y 0) (hv : v 0 = w 0) :
    x = y ∧ v = w := by
  set F : Space × Space → Space × Space := fun p =>
    (p.2, (q / m) • (p.2 ⨯₃ ![0, 0, B₀ * (1 + p.1 0 / ℓ)])) with hF
  have hFc : ContDiff ℝ 1 F := by
    refine contDiff_snd.prodMk (ContDiff.const_smul _ (contDiff_pi.2 fun i => ?_))
    have h1 : ∀ k, ContDiff ℝ 1 fun p : Space × Space => p.2 k := fun k =>
      contDiff_pi.1 contDiff_snd k
    have h2 : ContDiff ℝ 1 fun p : Space × Space => B₀ * (1 + p.1 0 / ℓ) :=
      contDiff_const.mul (contDiff_const.add ((contDiff_pi.1 contDiff_fst 0).div_const ℓ))
    fin_cases i <;>
      simp only [cross_apply, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, sub_zero, zero_sub, sub_self]
    · exact (h1 1).mul h2
    · exact ((h1 0).mul h2).neg
    · exact contDiff_const
  have hsol : ∀ {x v : ℝ → Space}, IsChargeMotion q m 0 (gradientField B₀ ℓ) x v →
      ∀ t, HasDerivAt (fun t => (x t, v t)) (F (x t, v t)) t := by
    intro x v h t
    refine (h.position t).prodMk ((h.hasDerivAt_velocity hm t).congr_deriv ?_)
    simp only [gradientField, Pi.zero_apply, zero_add]
  have := eq_of_hasDerivAt_contDiff hFc (hsol h) (hsol h') (t₀ := 0) (by rw [hx, hv])
  exact ⟨funext fun t => congrArg Prod.fst (congrFun this t),
    funext fun t => congrArg Prod.snd (congrFun this t)⟩

/-- **Every motion of a small orbit is periodic across the gradient and drifts along `y`**: there
is a period `T > 0` of `x` and of the velocity, and in each period the particle moves by
`meanDrift · T`. -/
theorem IsChargeMotion.periodic_drift (hm : m ≠ 0) (hω : q * B₀ / m ≠ 0)
    (h : IsChargeMotion q m 0 (gradientField B₀ ℓ) x v)
    (hs : IsSmallOrbit (q * B₀ / m) ℓ (x 0) (v 0)) :
    ∃ T > 0, Function.Periodic (fun t => x t 0) T ∧ Function.Periodic v T ∧
      ∀ t, x (t + T) 1 - x t 1 = meanDrift (q * B₀ / m) ℓ (x 0) (v 0) * T := by
  obtain ⟨y, w, hy, hx0, hv0, hper⟩ := exists_gradientMotion hm hω hs
  obtain ⟨rfl, rfl⟩ := gradientMotion_unique hm h hy hx0.symm hv0.symm
  set ω := q * B₀ / m
  set K := ∫ u in (0 : ℝ)..2 * π, (√(fieldSq ω ℓ (x 0) (v 0) u))⁻¹ with hK
  have hK0 : 0 < K := by
    refine intervalIntegral.intervalIntegral_pos_of_pos ?_ (fun u => ?_) Real.two_pi_pos
    · refine Continuous.intervalIntegrable (Continuous.inv₀ ?_ fun u => ?_) _ _
      · simp only [fieldSq]
        fun_prop
      · exact (Real.sqrt_pos.2 (hs.fieldSq_pos hω u)).ne'
    · exact inv_pos.2 (Real.sqrt_pos.2 (hs.fieldSq_pos hω u))
  have hstep : meanDrift ω ℓ (x 0) (v 0) * (K / ω) = perpSpeed (v 0)
      * (∫ u in (0 : ℝ)..2 * π, Real.cos u * (√(fieldSq ω ℓ (x 0) (v 0) u))⁻¹) / ω := by
    rw [meanDrift, ← hK]
    field_simp
  have h0 : Function.Periodic (fun t => x t 0) (K / ω) := fun t => (hper t).1
  have h1 : Function.Periodic v (K / ω) := fun t => (hper t).2.1
  have h2 : ∀ t, x (t + K / ω) 1 - x t 1 = meanDrift ω ℓ (x 0) (v 0) * (K / ω) := fun t => by
    rw [hstep]
    exact (hper t).2.2
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · refine ⟨-(K / ω), neg_pos.2 (div_neg_of_pos_of_neg hK0 hneg), h0.neg, h1.neg, fun t => ?_⟩
    have := h2 (t + -(K / ω))
    rw [neg_add_cancel_right] at this
    linear_combination -this
  · exact ⟨K / ω, div_pos hK0 hpos, h0, h1, h2⟩

/-- A given orbit is small if the field changes slowly enough. -/
theorem eventually_isSmallOrbit (hω : ω₀ ≠ 0) (x₀ v₀ : Space) :
    ∀ᶠ ℓ in atTop, IsSmallOrbit ω₀ ℓ x₀ v₀ := by
  have h1 : Tendsto (fun ℓ : ℝ => 1 + x₀ 0 / ℓ) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).const_add (1 : ℝ)
  have h2 : Tendsto (fun ℓ : ℝ => 4 * perpSpeed v₀ / (|ω₀| * ℓ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (abs_pos.2 hω))
  have h3 : ∀ᶠ ℓ in atTop, 4 * perpSpeed v₀ / (|ω₀| * ℓ) < (1 + x₀ 0 / ℓ) ^ 2 :=
    h2.eventually_lt (h1.pow 2) (by norm_num)
  filter_upwards [eventually_gt_atTop 0, h1.eventually_const_lt one_pos, h3] with ℓ a b c
  exact ⟨a, b, c⟩

/-- **The drift of the gradient**: the ratio of the mean velocity to `V²/(2 ω₀ ℓ)` tends to `1` for
`ℓ → ∞`. -/
theorem tendsto_meanDrift (hω : ω₀ ≠ 0) (x₀ : Space) (hv : perpSpeed v₀ ≠ 0) :
    Tendsto (fun ℓ => meanDrift ω₀ ℓ x₀ v₀ / (perpSpeed v₀ ^ 2 / (2 * ω₀ * ℓ))) atTop (𝓝 1) := by
  set V := perpSpeed v₀ with hV
  -- in terms of `ε = 1/ℓ`
  set D : ℝ → ℝ → ℝ := fun ε u => (1 + x₀ 0 * ε) ^ 2 + 2 * (v₀ 1 - V * Real.cos u) / ω₀ * ε
    with hD
  have hDf : ∀ ℓ u, fieldSq ω₀ ℓ x₀ v₀ u = D ℓ⁻¹ u := fun ℓ u => by
    simp only [fieldSq, hD, ← hV, div_eq_mul_inv, mul_inv]
    ring
  set N : ℝ → ℝ → ℝ := fun ε u =>
    2 * x₀ 0 + x₀ 0 ^ 2 * ε + 2 * (v₀ 1 - V * Real.cos u) / ω₀ with hN
  have hDN : ∀ ε u, D ε u = 1 + ε * N ε u := fun ε u => by
    simp only [hD, hN]
    ring
  -- `r` is `√D` near `ε = 0`, and continuous and positive everywhere
  set r : ℝ → ℝ → ℝ := fun ε u => √(max (D ε u) (1 / 4)) with hr
  have hrpos : ∀ ε u, 0 < r ε u := fun ε u =>
    Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hDc : Continuous (Function.uncurry D) := by
    simp only [hD, Function.uncurry_def]
    fun_prop
  have hNc : Continuous (Function.uncurry N) := by
    simp only [hN, Function.uncurry_def]
    fun_prop
  have hrc : Continuous (Function.uncurry r) := (hDc.max continuous_const).sqrt
  set G : ℝ → ℝ → ℝ := fun ε u => -(Real.cos u * N ε u / (r ε u * (1 + r ε u))) with hG
  have hGc : Continuous (Function.uncurry G) :=
    (((Real.continuous_cos.comp continuous_snd).mul hNc).div
      (hrc.mul (continuous_const.add hrc)) fun p =>
        (mul_pos (hrpos p.1 p.2) (add_pos one_pos (hrpos p.1 p.2))).ne').neg
  have hD0 : ∀ u, D 0 u = 1 := fun u => by simp [hD]
  have hr0 : ∀ u, r 0 u = 1 := fun u => by
    simp only [hr, hD0]
    rw [max_eq_left (by norm_num), Real.sqrt_one]
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ u ∈ uIcc 0 (2 * π), 1 / 4 ≤ D ε u := by
    refine isCompact_uIcc.eventually_forall_of_forall_eventually fun u _ => ?_
    have h : (1 : ℝ) / 4 < Function.uncurry D (0, u) := by
      rw [Function.uncurry_apply_pair, hD0]
      norm_num
    exact (hDc.continuousAt.eventually_const_lt h).mono fun p hp => hp.le
  -- the limit of the two integrals
  have hK : Tendsto (fun ε => ∫ u in (0 : ℝ)..2 * π, (r ε u)⁻¹) (𝓝 0) (𝓝 (2 * π)) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ε u => (r ε u)⁻¹) (hrc.inv₀ fun p => (hrpos p.1 p.2).ne') 0 (2 * π)).tendsto'
      _ _ (by simp [hr0])
  have hJ : Tendsto (fun ε => ∫ u in (0 : ℝ)..2 * π, G ε u) (𝓝 0) (𝓝 (π * V / ω₀)) := by
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGc 0
      (2 * π)).tendsto' _ _ ?_
    have e : ∀ u, G 0 u = -((x₀ 0 + v₀ 1 / ω₀) * Real.cos u) + V / ω₀ * Real.cos u ^ 2 := by
      intro u
      simp only [hG, hr0, hN]
      ring
    simp only [e]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos,
      integral_cos_sq]
    simp only [Real.sin_two_pi, Real.sin_zero, Real.cos_two_pi, Real.cos_zero]
    ring
  have hsqrt : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ u ∈ uIcc 0 (2 * π), √(D ε u) = r ε u :=
    hsmall.mono fun ε h u hu => by simp only [hr, max_eq_left (h u hu)]
  -- `∫ cos u/√D = ε ∫ G`
  have hid : ∀ᶠ ε in 𝓝 (0 : ℝ), ∫ u in (0 : ℝ)..2 * π, Real.cos u * (r ε u)⁻¹
      = ε * ∫ u in (0 : ℝ)..2 * π, G ε u := by
    filter_upwards [hsmall] with ε hε
    have e : EqOn (fun u => Real.cos u * (r ε u)⁻¹) (fun u => ε * G ε u + Real.cos u)
        (uIcc 0 (2 * π)) := fun u hu => by
      have h1 : r ε u ^ 2 = 1 + ε * N ε u := by
        rw [hr, Real.sq_sqrt (le_trans (by norm_num) (le_max_right (D ε u) (1 / 4))),
          max_eq_left (hε u hu), hDN]
      have h2 := (hrpos ε u).ne'
      have h3 := (add_pos one_pos (hrpos ε u)).ne'
      simp only [hG]
      field_simp
      linear_combination (-Real.cos u) * h1
    have hGε : Continuous (G ε) := hGc.uncurry_left ε
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_add
      (f := fun u => ε * G ε u) ((continuous_const.mul hGε).intervalIntegrable _ _)
      (Real.continuous_cos.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self, add_zero]
  have hlim : Tendsto (fun ε => (2 * ω₀ / V) * (∫ u in (0 : ℝ)..2 * π, G ε u)
      / ∫ u in (0 : ℝ)..2 * π, (r ε u)⁻¹) (𝓝 0) (𝓝 1) := by
    have h := (hJ.const_mul (2 * ω₀ / V)).div hK Real.two_pi_pos.ne'
    have e : 2 * ω₀ / V * (π * V / ω₀) / (2 * π) = 1 := by
      have := Real.pi_ne_zero
      field_simp
    rwa [e] at h
  refine (hlim.comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [tendsto_inv_atTop_zero.eventually hid, tendsto_inv_atTop_zero.eventually hsqrt,
    eventually_gt_atTop 0] with ℓ h1 h2 hℓ
  have e1 : ∫ u in (0 : ℝ)..2 * π, Real.cos u * (√(D ℓ⁻¹ u))⁻¹
      = ∫ u in (0 : ℝ)..2 * π, Real.cos u * (r ℓ⁻¹ u)⁻¹ :=
    intervalIntegral.integral_congr fun u hu => by simp only [h2 u hu]
  have e2 : ∫ u in (0 : ℝ)..2 * π, (√(D ℓ⁻¹ u))⁻¹ = ∫ u in (0 : ℝ)..2 * π, (r ℓ⁻¹ u)⁻¹ :=
    intervalIntegral.integral_congr fun u hu => by simp only [h2 u hu]
  simp only [Function.comp_apply, meanDrift, hDf, e1, e2, h1, ← hV]
  have := hℓ.ne'
  field_simp

/-- **The drift in a slowly varying field**: for motions with fixed initial data in fields with
growing lengths `ℓ`, each is periodic across the gradient, and the ratio of its mean velocity along
`y` to `m V²/(2 q B₀ ℓ)` tends to `1`. -/
theorem gradient_drift (hm : m ≠ 0) (hω : q * B₀ / m ≠ 0) {x v : ℝ → ℝ → Space}
    (h : ∀ᶠ ℓ in atTop, IsChargeMotion q m 0 (gradientField B₀ ℓ) (x ℓ) (v ℓ) ∧
      x ℓ 0 = x₀ ∧ v ℓ 0 = v₀) (hv : perpSpeed v₀ ≠ 0) :
    ∃ T : ℝ → ℝ, (∀ᶠ ℓ in atTop, 0 < T ℓ ∧ Function.Periodic (fun t => x ℓ t 0) (T ℓ) ∧
        Function.Periodic (v ℓ) (T ℓ)) ∧
      Tendsto (fun ℓ => (x ℓ (T ℓ) 1 - x ℓ 0 1) / T ℓ
        / (perpSpeed v₀ ^ 2 / (2 * (q * B₀ / m) * ℓ))) atTop (𝓝 1) := by
  have key : ∀ᶠ ℓ in atTop, ∃ T > 0, Function.Periodic (fun t => x ℓ t 0) T ∧
      Function.Periodic (v ℓ) T ∧
      (x ℓ T 1 - x ℓ 0 1) / T = meanDrift (q * B₀ / m) ℓ x₀ v₀ := by
    filter_upwards [h, eventually_isSmallOrbit hω x₀ v₀] with ℓ ⟨hmot, hx0, hv0⟩ hs
    obtain ⟨T, hT, h1, h2, h3⟩ := hmot.periodic_drift hm hω (by rwa [hx0, hv0])
    refine ⟨T, hT, h1, h2, ?_⟩
    have h4 := h3 0
    rw [zero_add, hx0, hv0] at h4
    rw [hx0, h4, mul_div_cancel_right₀ _ hT.ne']
  choose! T hT using fun ℓ (hℓ : ∃ T > 0, Function.Periodic (fun t => x ℓ t 0) T ∧
    Function.Periodic (v ℓ) T ∧ (x ℓ T 1 - x ℓ 0 1) / T = meanDrift (q * B₀ / m) ℓ x₀ v₀) => hℓ
  refine ⟨T, key.mono fun ℓ hℓ => ⟨(hT ℓ hℓ).1, (hT ℓ hℓ).2.1, (hT ℓ hℓ).2.2.1⟩,
    (tendsto_meanDrift hω x₀ hv).congr' ?_⟩
  filter_upwards [key] with ℓ hℓ
  rw [(hT ℓ hℓ).2.2.2]

end PhysicsMath.Electromagnetism.ChargesInFields

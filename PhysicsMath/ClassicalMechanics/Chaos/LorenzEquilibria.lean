module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PhysicsMath.ClassicalMechanics.Chaos.Lorenz
public import PhysicsMath.Mathematics.RouthHurwitzCubic

/-!
# The steady states of the equations of Lorenz and their stability

For `r < 1` every solution tends to `0`, the state of rest. For `r > 1` the state of rest is
unstable and there are two further steady states, `x = y = ±√(b(r-1))`, `z = r - 1`, the
convection rolls turning one way or the other. All eigenvalues of the linearized equations at
these states have a negative real part exactly if `r (σ - b - 1) < σ (σ + b + 3)`; for
`σ = 10`, `b = 8/3` this is `r < 470/19 ≈ 24.74`.

## Physical assumptions
The equations of Lorenz (`Lorenz`), which are an input.

## Main definitions
- `lorenzConvection`: the two states of steady convection

## Main results
- `tendsto_lorenzSolution_zero`: for `r < 1` every solution tends to `0`
- `exists_forall_norm_gt_of_one_lt`: for `r > 1` the state of rest is unstable
- `lorenzField_eq_zero_iff`: the steady states
- `lorenz_convection_eigenvalues_iff`: the criterion of Routh and Hurwitz

## Not covered
That eigenvalues with negative real parts imply stability of the nonlinear system, the case
`r = 1`, and the Hopf bifurcation.

## References
- E. N. Lorenz, *Deterministic nonperiodic flow*, J. Atmos. Sci. **20**, 130 (1963)
-/

@[expose] public section

open Set Filter Real Matrix PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.ClassicalMechanics.Chaos

variable {σ r b : ℝ} {x : ℝ → Fin 3 → ℝ}

/-- A function with `f' ≥ c f` for `t ≥ 0` grows at least like `e^{ct}`. -/
private theorem mul_exp_le_of_mul_le_deriv {f f' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (h : ∀ t, 0 ≤ t → c * f t ≤ f' t)
    {t : ℝ} (ht : 0 ≤ t) : f 0 * exp (c * t) ≤ f t := by
  set g : ℝ → ℝ := fun t => f t * exp (-(c * t)) with hg
  have hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt g ((f' t - c * f t) * exp (-(c * t))) (Ici 0) t := by
    intro t ht
    have h1 := (hf t ht).mul (((hasDerivWithinAt_id t (Ici 0)).const_mul c).neg.exp)
    refine h1.congr_deriv ?_
    simp only [Pi.neg_apply, id]
    ring
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    exact mul_nonneg (sub_nonneg.2 (h t (interior_subset ht))) (exp_pos _).le
  have h1 := hmono self_mem_Ici ht ht
  simp only [hg, mul_zero, neg_zero, exp_zero, mul_one] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (c * t)).le
  rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h2

/-- **Below the onset of convection** every solution tends to the state of rest. -/
theorem tendsto_lorenzSolution_zero (hσ : 0 < σ) (hr1 : r < 1) (hb : 0 < b)
    (hx : IsLorenzSolution σ r b x) : Tendsto x atTop (𝓝 0) := by
  -- the weight `k` of `x²` in the function of Lyapunov keeps the mixed term small
  set k := max 1 (-r) with hk
  have hk1 : 1 ≤ k := le_max_left _ _
  have hs0 : 0 ≤ k + r := by linarith [le_max_right 1 (-r)]
  have hs2 : 0 < 2 - (k + r) := by
    have : k < 2 - r := max_lt (by linarith) (by linarith)
    linarith
  set c := min ((2 - (k + r)) * σ) (min (2 - (k + r)) (2 * b)) with hc
  have hc0 : 0 < c := lt_min (mul_pos hs2 hσ) (lt_min hs2 (by positivity))
  set E : ℝ → ℝ := fun t => k * (x t 0 ^ 2 / σ) + x t 1 ^ 2 + x t 2 ^ 2 with hE
  have hEd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => -E t)
      (-(-2 * k * x t 0 ^ 2 + 2 * (k + r) * x t 0 * x t 1 - 2 * x t 1 ^ 2 - 2 * b * x t 2 ^ 2))
      (Ici 0) t := by
    intro t ht
    have h := hasDerivWithinAt_pi.1 (hx t ht)
    have h' := (((((h 0).pow 2).div_const σ).const_mul k).add ((h 1).pow 2)).add ((h 2).pow 2)
    refine h'.neg.congr_deriv ?_
    simp [lorenzField]
    field_simp
    ring
  have hdecay : ∀ t, 0 ≤ t → E t ≤ E 0 * exp (-c * t) := by
    intro t ht
    have h := mul_exp_le_of_mul_le_deriv (c := -c) hEd (fun s _ => ?_) ht
    · rw [neg_mul (E 0)] at h
      exact neg_le_neg_iff.1 h
    have h1 : c ≤ (2 - (k + r)) * σ := min_le_left _ _
    have h2 : c ≤ 2 - (k + r) := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : c ≤ 2 * b := (min_le_right _ _).trans (min_le_right _ _)
    have h4 : c * (k * (x s 0 ^ 2 / σ)) ≤ (2 * k - (k + r)) * x s 0 ^ 2 := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hσ]
      have h := mul_le_mul_of_nonneg_right h1 (mul_nonneg (zero_le_one.trans hk1)
        (sq_nonneg (x s 0)))
      have := mul_nonneg (mul_nonneg hs0 (sub_nonneg.2 hk1)) (mul_nonneg hσ.le (sq_nonneg (x s 0)))
      linarith
    have h5 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (x s 1))
    have h6 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (x s 2))
    have h7 := mul_nonneg hs0 (sq_nonneg (x s 0 - x s 1))
    simp only [hE]
    nlinarith
  have hx0 : ∀ t, 0 ≤ k * (x t 0 ^ 2 / σ) := fun t =>
    mul_nonneg (zero_le_one.trans hk1) (div_nonneg (sq_nonneg _) hσ.le)
  have hE0 : Tendsto E atTop (𝓝 0) := by
    have hlim : Tendsto (fun t => E 0 * exp (-c * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t => exp (-c * t)) atTop (𝓝 0) :=
        tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc0))
      simpa using h1.const_mul (E 0)
    refine squeeze_zero' (Eventually.of_forall fun t => ?_)
      ((eventually_ge_atTop 0).mono hdecay) hlim
    have := hx0 t
    have := sq_nonneg (x t 1)
    have := sq_nonneg (x t 2)
    simp only [hE]
    linarith
  -- each component is bounded by `E`
  have hcomp : ∀ (i : Fin 3) (k : ℝ), (∀ t, x t i ^ 2 ≤ k * E t) →
      Tendsto (fun t => x t i) atTop (𝓝 0) := by
    intro i k h
    have h1 : Tendsto (fun t => x t i ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun t => sq_nonneg _) h (by simpa using hE0.const_mul k)
    have h2 := h1.sqrt
    rw [sqrt_zero] at h2
    simp only [sqrt_sq_eq_abs] at h2
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 h2
  refine tendsto_pi_nhds.2 fun i => ?_
  fin_cases i
  · refine hcomp 0 σ fun t => ?_
    have e : x t 0 ^ 2 = σ * (x t 0 ^ 2 / σ) := (mul_div_cancel₀ _ hσ.ne').symm
    refine e.trans_le (mul_le_mul_of_nonneg_left ?_ hσ.le)
    refine (le_mul_of_one_le_left (div_nonneg (sq_nonneg _) hσ.le) hk1).trans ?_
    simp only [hE]
    linarith [sq_nonneg (x t 1), sq_nonneg (x t 2)]
  · refine hcomp 1 1 fun t => ?_
    simp only [hE]
    linarith [sq_nonneg (x t 2), hx0 t]
  · refine hcomp 2 1 fun t => ?_
    simp only [hE]
    linarith [sq_nonneg (x t 1), hx0 t]

/-- **Above the onset of convection the state of rest is unstable**: there is a distance `δ`
such that solutions that start arbitrarily close to `0` get farther than `δ` from it. -/
theorem exists_forall_norm_gt_of_one_lt (hσ : 0 < σ) (hr1 : 1 < r) :
    ∃ δ > 0, ∀ ε > 0, ∃ w : Fin 3 → ℝ, ‖w‖ < ε ∧
      ∀ x, IsLorenzSolution σ r b x → x 0 = w → ∃ t, 0 ≤ t ∧ δ < ‖x t‖ := by
  -- the two eigenvalues of the linearized equations for `(x, y)`
  set D := √((σ + 1) ^ 2 + 4 * σ * (r - 1)) with hD
  have hpos : 0 < 4 * σ * (r - 1) := mul_pos (by positivity) (sub_pos.2 hr1)
  have hD2 : D ^ 2 = (σ + 1) ^ 2 + 4 * σ * (r - 1) := sq_sqrt (by positivity)
  have hDσ : σ + 1 < D := by
    rw [hD]
    exact lt_sqrt_of_sq_lt (by linarith)
  set μ := (-(σ + 1) + D) / 2 with hμ
  set ν := (-(σ + 1) - D) / 2 with hν
  have hμ0 : 0 < μ := by rw [hμ]; linarith
  have hν0 : ν < 0 := by rw [hν]; linarith
  have hμν : 0 < μ - ν := by linarith
  have hroot : ∀ l, l = μ ∨ l = ν → l ^ 2 + (σ + 1) * l + σ * (1 - r) = 0 := by
    rintro l (rfl | rfl)
    · rw [hμ]
      linear_combination (1 / 4 : ℝ) * hD2
    · rw [hν]
      linear_combination (1 / 4 : ℝ) * hD2
  set m := min μ (-ν) with hm
  have hm0 : 0 < m := lt_min hμ0 (neg_pos.2 hν0)
  set δ := m * (μ - ν) / (4 * σ) with hδ
  have hδ0 : 0 < δ := div_pos (mul_pos hm0 hμν) (by positivity)
  refine ⟨δ, hδ0, fun ε hε => ?_⟩
  -- the start on the unstable direction
  set v : Fin 3 → ℝ := ![1, -(ν + 1) / σ, 0] with hv
  set s := ε / (‖v‖ + 1) with hs
  have hs0 : 0 < s := div_pos hε (by positivity)
  refine ⟨s • v, ?_, fun x hx hx0 => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hs0.le, hs, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_one _) hε
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  set p : ℝ → ℝ := fun t => (μ + 1) * x t 0 + σ * x t 1 with hp
  set q : ℝ → ℝ := fun t => (ν + 1) * x t 0 + σ * x t 1 with hq
  have hlin : ∀ l, l = μ ∨ l = ν → ∀ t, 0 ≤ t →
      HasDerivWithinAt (fun t => (l + 1) * x t 0 + σ * x t 1)
        (l * ((l + 1) * x t 0 + σ * x t 1) - σ * x t 0 * x t 2) (Ici 0) t := by
    intro l hl t ht
    have h := hasDerivWithinAt_pi.1 (hx t ht)
    refine (((h 0).const_mul (l + 1)).add ((h 1).const_mul σ)).congr_deriv ?_
    simp [lorenzField]
    linear_combination -(x t 0) * hroot l hl
  have hPd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => p t ^ 2 - q t ^ 2)
      (2 * p t * (μ * p t - σ * x t 0 * x t 2) - 2 * q t * (ν * q t - σ * x t 0 * x t 2))
      (Ici 0) t := by
    intro t ht
    refine (((hlin μ (Or.inl rfl) t ht).pow 2).sub
      ((hlin ν (Or.inr rfl) t ht).pow 2)).congr_deriv ?_
    simp only [hp, hq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hgrow : ∀ t, 0 ≤ t → m * (p t ^ 2 - q t ^ 2)
      ≤ 2 * p t * (μ * p t - σ * x t 0 * x t 2)
        - 2 * q t * (ν * q t - σ * x t 0 * x t 2) := by
    intro t ht
    have hx0' : x t 0 = (p t - q t) / (μ - ν) := by
      rw [eq_div_iff hμν.ne']
      simp only [hp, hq]
      ring
    have hz : |x t 2| ≤ δ := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (x t) 2).trans (hcon t ht)
    set k := σ * x t 2 / (μ - ν) with hk
    have hkm : |k| ≤ m / 4 := by
      rw [hk, abs_div, abs_mul, abs_of_pos hσ, abs_of_pos hμν, div_le_iff₀ hμν]
      refine (mul_le_mul_of_nonneg_left hz hσ.le).trans_eq ?_
      rw [hδ]
      field_simp
    have e : 2 * p t * (μ * p t - σ * x t 0 * x t 2)
        - 2 * q t * (ν * q t - σ * x t 0 * x t 2)
        = 2 * μ * p t ^ 2 + 2 * -ν * q t ^ 2 - 2 * k * (p t - q t) ^ 2 := by
      rw [hk, hx0']
      field_simp
      ring
    have h1 : 2 * k * (p t - q t) ^ 2 ≤ m * (p t ^ 2 + q t ^ 2) := by
      have h2 : (p t - q t) ^ 2 ≤ 2 * (p t ^ 2 + q t ^ 2) := by
        nlinarith [sq_nonneg (p t + q t)]
      calc 2 * k * (p t - q t) ^ 2 ≤ m / 2 * (p t - q t) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self k]) (sq_nonneg _)
        _ ≤ m / 2 * (2 * (p t ^ 2 + q t ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = m * (p t ^ 2 + q t ^ 2) := by ring
    have h3 := mul_le_mul_of_nonneg_right (min_le_left μ (-ν)) (sq_nonneg (p t))
    have h4 := mul_le_mul_of_nonneg_right (min_le_right μ (-ν)) (sq_nonneg (q t))
    rw [← hm] at h3 h4
    rw [e]
    linarith [mul_nonneg hm0.le (sq_nonneg (q t))]
  -- at the start `q = 0` and `p > 0`
  have hP0 : 0 < p 0 ^ 2 - q 0 ^ 2 := by
    have hp0 : p 0 = (μ - ν) * s := by
      simp only [hp, hx0, hv, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one]
      field_simp
      ring
    have hq0 : q 0 = 0 := by
      simp only [hq, hx0, hv, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one]
      field_simp
      ring
    rw [hp0, hq0, zero_pow two_ne_zero, sub_zero]
    exact pow_pos (mul_pos hμν hs0) 2
  -- so `p² - q²` grows exponentially, although it is bounded in the ball
  set B := ((μ + 1 + σ) * δ) ^ 2 with hB
  have hbound : ∀ t, 0 ≤ t → p t ^ 2 - q t ^ 2 ≤ B := by
    intro t ht
    have h0 : |x t 0| ≤ δ := (norm_le_pi_norm (x t) 0).trans (hcon t ht)
    have h1 : |x t 1| ≤ δ := (norm_le_pi_norm (x t) 1).trans (hcon t ht)
    have hp' : |p t| ≤ (μ + 1 + σ) * δ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < μ + 1), abs_of_pos hσ]
      nlinarith [mul_le_mul_of_nonneg_left h0 (by linarith : (0 : ℝ) ≤ μ + 1),
        mul_le_mul_of_nonneg_left h1 hσ.le]
    have := pow_le_pow_left₀ (abs_nonneg _) hp' 2
    rw [sq_abs] at this
    linarith [sq_nonneg (q t)]
  obtain ⟨t, ht1, ht0⟩ : ∃ t, B < (p 0 ^ 2 - q 0 ^ 2) * exp (m * t) ∧ 0 ≤ t := by
    have h : Tendsto (fun t => (p 0 ^ 2 - q 0 ^ 2) * exp (m * t)) atTop atTop :=
      (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hm0)).const_mul_atTop hP0
    exact ((h.eventually_gt_atTop B).and (eventually_ge_atTop 0)).exists
  exact ht1.not_ge ((mul_exp_le_of_mul_le_deriv hPd hgrow ht0).trans (hbound t ht0))

/-- The two states of steady convection, `x = y = ±√(b(r-1))`, `z = r - 1`; the sign is `ε`. -/
noncomputable def lorenzConvection (r b ε : ℝ) : Fin 3 → ℝ :=
  ![ε * √(b * (r - 1)), ε * √(b * (r - 1)), r - 1]

/-- **The steady states** for `r ≥ 1`: rest, and convection in either sense (both equal to rest at
`r = 1`). -/
theorem lorenzField_eq_zero_iff (hσ : σ ≠ 0) (hr : 1 ≤ r) (hb : 0 < b) (w : Fin 3 → ℝ) :
    lorenzField σ r b w = 0
      ↔ w = 0 ∨ w = lorenzConvection r b 1 ∨ w = lorenzConvection r b (-1) := by
  set s := √(b * (r - 1)) with hs
  have hs2 : s ^ 2 = b * (r - 1) := sq_sqrt (mul_nonneg hb.le (sub_nonneg.2 hr))
  have hvec : w = ![w 0, w 1, w 2] := by
    funext i
    fin_cases i <;> rfl
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [lorenzField, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons,
      Pi.zero_apply] at h0 h1 h2
    have e : w 1 = w 0 := sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hσ)
    rw [e] at h1 h2 hvec
    have h3 : w 0 * (r - 1 - w 2) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h3 with h4 | h4
    · left
      rw [h4, zero_mul, zero_sub, neg_eq_zero] at h2
      have h5 : w 2 = 0 := (mul_eq_zero.1 h2).resolve_left hb.ne'
      rw [hvec, h4, h5]
      funext i
      fin_cases i <;> rfl
    · right
      have h5 : w 2 = r - 1 := (sub_eq_zero.1 h4).symm
      have h6 : w 0 ^ 2 = s ^ 2 := by
        rw [hs2]
        rw [h5] at h2
        linear_combination h2
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h6 with h7 | h7
      · left
        rw [hvec, h7, h5, lorenzConvection, ← hs, one_mul]
      · right
        rw [hvec, h7, h5, lorenzConvection, ← hs, neg_one_mul]
  · have key : ∀ ε : ℝ, ε ^ 2 = 1 → lorenzField σ r b (lorenzConvection r b ε) = 0 := by
      intro ε hε
      funext i
      fin_cases i <;> simp [lorenzField, lorenzConvection, ← hs]
      · ring
      · linear_combination (s ^ 2) * hε + hs2
    rintro (rfl | rfl | rfl)
    · funext i
      fin_cases i <;> simp [lorenzField]
    · exact key 1 (one_pow 2)
    · exact key (-1) neg_one_sq

/-- **The stability of steady convection** (Routh and Hurwitz): all eigenvalues of the
linearized equations have a negative real part exactly if `r (σ - b - 1) < σ (σ + b + 3)`. -/
theorem lorenz_convection_eigenvalues_iff (hσ : 0 < σ) (hr : 1 < r) (hb : 0 < b) {ε : ℝ}
    (hε : ε ^ 2 = 1) :
    (∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ)
        - (lorenzJacobian σ r b (lorenzConvection r b ε)).map (algebraMap ℝ ℂ)).det = 0
        → z.re < 0)
      ↔ r * (σ - b - 1) < σ * (σ + b + 3) := by
  set s := ε * √(b * (r - 1)) with hs
  have hs2 : (s : ℂ) ^ 2 = b * (r - 1) := by
    have h : s ^ 2 = b * (r - 1) := by
      rw [hs, mul_pow, hε, one_mul, sq_sqrt (mul_nonneg hb.le (sub_nonneg.2 hr.le))]
    exact_mod_cast h
  have hdet : ∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ)
        - (lorenzJacobian σ r b (lorenzConvection r b ε)).map (algebraMap ℝ ℂ)).det
      = z ^ 3 + ((σ + b + 1 : ℝ) : ℂ) * z ^ 2 + ((b * (r + σ) : ℝ) : ℂ) * z
        + ((2 * σ * b * (r - 1) : ℝ) : ℂ) := by
    intro z
    have hM : z • (1 : Matrix (Fin 3) (Fin 3) ℂ)
          - (lorenzJacobian σ r b (lorenzConvection r b ε)).map (algebraMap ℝ ℂ)
        = !![z + σ, -σ, 0; -1, z + 1, s; -s, -s, z + b] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [lorenzJacobian, lorenzConvection, ← hs]
    rw [hM, det_fin_three]
    simp [-mul_eq_zero]
    linear_combination (z + 2 * σ) * hs2
  have h2 : 0 < σ + b + 1 := by positivity
  have h1 : 0 < b * (r + σ) := mul_pos hb (by linarith)
  have h0 : 0 < 2 * σ * b * (r - 1) := mul_pos (by positivity) (sub_pos.2 hr)
  simp only [hdet]
  rw [forall_re_neg_of_cubic_iff h2 h1 h0, ← sub_pos,
    ← sub_pos (a := σ * (σ + b + 3))]
  have e : (σ + b + 1) * (b * (r + σ)) - 2 * σ * b * (r - 1)
      = b * (σ * (σ + b + 3) - r * (σ - b - 1)) := by ring
  rw [e, mul_pos_iff_of_pos_left hb]

/-- For Lorenz's values `σ = 10`, `b = 8/3` steady convection is linearly stable exactly for
`1 < r < 470/19 ≈ 24.74`. -/
theorem lorenz_convection_eigenvalues_classic (hr : 1 < r) {ε : ℝ} (hε : ε ^ 2 = 1) :
    (∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ)
        - (lorenzJacobian 10 r (8 / 3) (lorenzConvection r (8 / 3) ε)).map
          (algebraMap ℝ ℂ)).det = 0 → z.re < 0)
      ↔ r < 470 / 19 := by
  rw [lorenz_convection_eigenvalues_iff (by norm_num) hr (by norm_num) hε]
  constructor <;> intro h <;> linarith

end PhysicsMath.ClassicalMechanics.Chaos

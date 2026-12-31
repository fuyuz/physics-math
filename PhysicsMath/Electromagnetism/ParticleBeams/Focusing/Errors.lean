module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import PhysicsMath.Electromagnetism.ParticleBeams.Focusing.ThinLenses

/-!
# Errors of the magnets: tune shift, resonances, closed orbit

A thin lens error of strength `q` at a place where the amplitude function is `β` changes the trace
of the map over one turn from `2 cos μ` to `2 cos μ - qβ sin μ`. So the phase advance changes by
`dμ/dq = β/2`, and near `μ = kπ` an arbitrarily small error of the right sign makes the motion
unstable (half integer resonance). A dipole error that changes the slope by `θ` once per turn has
exactly one closed orbit if `μ/2π` is not an integer, with the displacement
`(βθ/2) cot(μ/2)` at the kick; at an integer the amplitude grows with every turn.

## Physical assumptions
- Input that describes the system: the errors are thin, a change `x' ↦ x' - qx` (gradient) or
  `x' ↦ x' + θ` (kick) at one place of the ring.

## Main results
- `trace_lensMatrix_mul_oneTurnMatrix`, `exists_tune_shift`
- `two_lt_abs_trace_of_near_resonance`, `exists_unbounded_of_near_resonance`
- `closedOrbit_iff`, `kick_iterate_amplitude`

## References
- E. D. Courant, H. S. Snyder, *Theory of the alternating-gradient synchrotron*, Ann. Phys. **3**,
  1 (1958), doi 10.1016/0003-4916(58)90012-5
-/

@[expose] public section

open Matrix Real Filter
open scoped Topology

namespace PhysicsMath.Electromagnetism.ParticleBeams

variable {μ α β γ q θ δ : ℝ}

/-- **A gradient error** changes the trace by `-qβ sin μ`. -/
theorem trace_lensMatrix_mul_oneTurnMatrix (q μ α β γ : ℝ) :
    (lensMatrix q * oneTurnMatrix μ α β γ).trace = 2 * cos μ - q * β * sin μ := by
  simp only [lensMatrix, oneTurnMatrix, mul_fin_two, trace_fin_two_of]
  ring

/-- **The shift of the tune**: there is a phase advance `m(q)` of the disturbed ring,
`2 cos m(q) = tr`, that starts at `μ` with `dm/dq = β/2`. -/
theorem exists_tune_shift (hs : sin μ ≠ 0) (α β γ : ℝ) :
    ∃ m : ℝ → ℝ, m 0 = μ ∧ HasDerivAt m (β / 2) 0 ∧
      ∀ᶠ q in 𝓝 0, 2 * cos (m q) = (lensMatrix q * oneTurnMatrix μ α β γ).trace := by
  set c : ℝ → ℝ := fun q => cos μ - q * β * sin μ / 2 with hc
  set σ : ℝ := if 0 < sin μ then 1 else -1 with hσ
  have hc0 : c 0 = cos μ := by simp [hc]
  have hsq : sin μ ^ 2 = 1 - cos μ ^ 2 := sin_sq μ
  have hlt : cos μ ^ 2 < 1 := by
    have := pow_two_pos_of_ne_zero hs
    linarith
  have h1 : -1 < cos μ := by nlinarith
  have h2 : cos μ < 1 := by nlinarith
  have hsqrt : √(1 - cos μ ^ 2) = σ * sin μ := by
    rw [← hsq, sqrt_sq_eq_abs, hσ]
    split_ifs with h
    · rw [abs_of_pos h, one_mul]
    · rw [abs_of_nonpos (not_lt.1 h), neg_one_mul]
  have hσ2 : σ * σ = 1 := by
    rw [hσ]
    split_ifs <;> norm_num
  refine ⟨fun q => μ + σ * (arccos (c q) - arccos (cos μ)), by simp [hc0], ?_, ?_⟩
  · have hcd : HasDerivAt c (-(β * sin μ / 2)) 0 := by
      refine ((((hasDerivAt_id' (0 : ℝ)).mul_const β).mul_const (sin μ)).div_const 2
        |>.const_sub (cos μ)).congr_deriv ?_
      ring
    have ha := (hasDerivAt_arccos (x := c 0) (by rw [hc0]; exact h1.ne')
      (by rw [hc0]; exact h2.ne)).comp 0 hcd
    refine (((ha.sub_const _).const_mul σ).const_add μ).congr_deriv ?_
    have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ2
    rw [hc0, hsqrt]
    field_simp
  · have hcont : Continuous c := by fun_prop
    have hmem : ∀ᶠ q in 𝓝 0, c q ∈ Set.Ioo (-1 : ℝ) 1 :=
      hcont.continuousAt.preimage_mem_nhds (by rw [hc0]; exact Ioo_mem_nhds h1 h2)
    filter_upwards [hmem] with q hq
    have hA : ((σ * arccos (cos μ) : ℝ) : Real.Angle) = μ := by
      refine Real.Angle.cos_sin_inj ?_ ?_
      · rw [hσ]
        split_ifs <;> simp [cos_arccos h1.le h2.le]
      · have : sin (arccos (cos μ)) = σ * sin μ := by rw [sin_arccos, hsqrt]
        rw [hσ] at this ⊢
        split_ifs at this ⊢ <;> simp [this]
    have hcos : cos (μ + σ * (arccos (c q) - arccos (cos μ))) = cos (σ * arccos (c q)) := by
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hA
      have e : μ + σ * (arccos (c q) - arccos (cos μ))
          = σ * arccos (c q) - k * (2 * π) := by linear_combination -hk
      rw [e, cos_sub_int_mul_two_pi]
    have hcos' : cos (σ * arccos (c q)) = c q := by
      rw [hσ]
      split_ifs <;> simp [cos_arccos hq.1.le hq.2.le]
    rw [hcos, hcos', trace_lensMatrix_mul_oneTurnMatrix, hc]
    ring

/-- **The half integer resonance**: for `μ = kπ + δ` an error with `q sin δ < 0` and
`|q| β > 2 |tan(δ/2)|` gives `|tr| > 2`. -/
theorem two_lt_abs_trace_of_near_resonance (k : ℤ) (hδ : |δ| < π)
    (hsign : q * sin δ < 0) (hsize : 2 * |tan (δ / 2)| < |q| * β) (α γ : ℝ) :
    2 < |(lensMatrix q * oneTurnMatrix (δ + k * π) α β γ).trace| := by
  rw [trace_lensMatrix_mul_oneTurnMatrix, cos_add_int_mul_pi, sin_add_int_mul_pi]
  have e : 2 * ((-1) ^ k * cos δ) - q * β * ((-1) ^ k * sin δ)
      = (-1) ^ k * (2 * cos δ - q * β * sin δ) := by ring
  rw [e, abs_mul, abs_neg_one_zpow, one_mul]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  obtain ⟨h1, h2⟩ := abs_lt.1 hδ
  have hc : 0 < cos (δ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : sin δ = 2 * sin (δ / 2) * cos (δ / 2) := by
    rw [← sin_two_mul, mul_div_cancel₀ δ two_ne_zero]
  have hcos : cos δ = 1 - 2 * sin (δ / 2) ^ 2 := by
    have h := cos_two_mul (δ / 2)
    rw [mul_div_cancel₀ δ two_ne_zero] at h
    linear_combination h + 2 * sin_sq_add_cos_sq (δ / 2)
  have hsize' : 2 * |sin (δ / 2)| < |q| * β * cos (δ / 2) := by
    rw [tan_eq_sin_div_cos, abs_div, abs_of_pos hc, mul_div_assoc'] at hsize
    exact (div_lt_iff₀ hc).1 hsize
  have hs0 : 0 < |sin (δ / 2)| := by
    refine abs_pos.2 fun h => ?_
    rw [hsin, h] at hsign
    simp at hsign
  have hkey : -(q * β * sin δ) = |q| * β * (2 * |sin (δ / 2)| * cos (δ / 2)) := by
    have : -(q * sin δ) = |q| * |sin δ| := by rw [← abs_mul, abs_of_neg hsign]
    rw [hsin, abs_mul, abs_mul, abs_two, abs_of_pos hc] at this
    rw [hsin]
    linear_combination β * this
  have hmul := mul_lt_mul_of_pos_right hsize' (mul_pos two_pos hs0)
  have hsq : |sin (δ / 2)| ^ 2 = sin (δ / 2) ^ 2 := sq_abs _
  nlinarith

/-- Near the resonance the disturbed ring has a motion that grows without bound. -/
theorem exists_unbounded_of_near_resonance (k : ℤ) (hn : β * γ - α ^ 2 = 1)
    (hδ : |δ| < π) (hsign : q * sin δ < 0) (hsize : 2 * |tan (δ / 2)| < |q| * β) :
    ∃ y : Fin 2 → ℝ, ∀ C, ∃ n : ℕ,
      C < ‖(lensMatrix q * oneTurnMatrix (δ + k * π) α β γ) ^ n *ᵥ y‖ :=
  exists_unbounded_of_two_lt_abs_trace
    (by rw [det_mul, det_lensMatrix, det_oneTurnMatrix hn, one_mul])
    (two_lt_abs_trace_of_near_resonance k hδ hsign hsize α γ)

/-- **Errors of a given size**: every error `q ≠ 0` makes the motion unstable if the phase
advance is close enough to `kπ` on the side with `q sin δ < 0`. -/
theorem eventually_two_lt_abs_trace (k : ℤ) (hβ : 0 < β) (hq : q ≠ 0) (α γ : ℝ) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), q * sin δ < 0 →
      2 < |(lensMatrix q * oneTurnMatrix (δ + k * π) α β γ).trace| := by
  have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), |δ| < π :=
    continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using pi_pos))
  have h2 : ∀ᶠ δ in 𝓝 (0 : ℝ), 2 * |tan (δ / 2)| < |q| * β := by
    have hc : ContinuousAt (fun δ : ℝ => 2 * |tan (δ / 2)|) 0 := by
      have ht : ContinuousAt tan 0 := Real.continuousAt_tan.2 (by simp)
      have hd : ContinuousAt (fun δ : ℝ => δ / 2) 0 := by fun_prop
      exact continuousAt_const.mul (ht.comp_of_eq hd (zero_div 2)).abs
    exact hc.preimage_mem_nhds (Iio_mem_nhds (by
      simpa using mul_pos (abs_pos.2 hq) hβ))
  filter_upwards [h1, h2] with δ hδ hsize hsign
  exact two_lt_abs_trace_of_near_resonance k hδ hsign hsize α γ

/-- **The closed orbit** with a kick `θ` once per turn: if `μ/2π` is not an integer there is
exactly one state that returns, with the displacement `(βθ/2) cot(μ/2)`. -/
theorem closedOrbit_iff (hn : β * γ - α ^ 2 = 1) (hμ : sin (μ / 2) ≠ 0) (y : Fin 2 → ℝ) :
    oneTurnMatrix μ α β γ *ᵥ y + ![0, θ] = y ↔
      y = ![β * θ / 2 * (cos (μ / 2) / sin (μ / 2)),
        θ / 2 * (1 - α * (cos (μ / 2) / sin (μ / 2)))] := by
  set t := cos (μ / 2) / sin (μ / 2) with ht
  have hsin : sin μ = 2 * sin (μ / 2) * cos (μ / 2) := by
    rw [← sin_two_mul, mul_div_cancel₀ μ two_ne_zero]
  have hcos : cos μ = 1 - 2 * sin (μ / 2) ^ 2 := by
    have h := cos_two_mul (μ / 2)
    rw [mul_div_cancel₀ μ two_ne_zero] at h
    linear_combination h + 2 * sin_sq_add_cos_sq (μ / 2)
  have h1 : sin μ * t = 1 + cos μ := by
    rw [ht, hsin, hcos]
    field_simp
    linear_combination 2 * sin_sq_add_cos_sq (μ / 2)
  have h2 : (1 - cos μ) * t = sin μ := by
    rw [ht, hsin, hcos]
    field_simp
    ring
  -- the fixed point
  set z : Fin 2 → ℝ := ![β * θ / 2 * t, θ / 2 * (1 - α * t)] with hz
  have hfix : oneTurnMatrix μ α β γ *ᵥ z + ![0, θ] = z := by
    funext i
    fin_cases i <;>
      simp only [hz, oneTurnMatrix, mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, of_apply,
        cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Fin.zero_eta, Fin.mk_one]
    · linear_combination (-(β * θ / 2)) * h2
    · linear_combination (-(θ / 2)) * h1 + (α * θ / 2) * h2 - (θ / 2 * t * sin μ) * hn
  refine ⟨fun h => ?_, fun h => h ▸ hfix⟩
  have hw : (oneTurnMatrix μ α β γ - 1) *ᵥ (y - z) = 0 := by
    rw [sub_mulVec, one_mulVec, mulVec_sub, sub_eq_zero]
    calc _ = (oneTurnMatrix μ α β γ *ᵥ y + ![0, θ])
          - (oneTurnMatrix μ α β γ *ᵥ z + ![0, θ]) := by abel
      _ = y - z := by rw [h, hfix]
  have hdet : (oneTurnMatrix μ α β γ - 1).det ≠ 0 := by
    have e : (oneTurnMatrix μ α β γ - 1).det = 4 * sin (μ / 2) ^ 2 := by
      rw [det_fin_two]
      simp only [oneTurnMatrix, Matrix.sub_apply, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one, one_apply_eq,
        one_apply_ne (zero_ne_one : (0 : Fin 2) ≠ 1),
        one_apply_ne (one_ne_zero : (1 : Fin 2) ≠ 0), sub_zero]
      linear_combination sin μ ^ 2 * hn + sin_sq_add_cos_sq μ - 2 * hcos
    rw [e]
    exact mul_ne_zero four_ne_zero (pow_ne_zero 2 hμ)
  exact sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero hdet hw)

/-- **Integer resonance**: at `μ = 2πk` the map over one turn is the identity, and a kick
`θ ≠ 0` per turn makes the amplitude `√(εβ)` grow linearly with the number of turns. -/
theorem kick_iterate_amplitude (hβ : 0 < β) (hn : β * γ - α ^ 2 = 1) (k : ℤ) (y : Fin 2 → ℝ)
    (n : ℕ) :
    let z := (fun y => oneTurnMatrix (k * (2 * π)) α β γ *ᵥ y + ![0, θ])^[n] y
    n * (β * |θ|) - |α * y 0 + β * y 1| ≤ √(courantSnyderForm α β γ z * β) := by
  intro z
  have h1 : oneTurnMatrix (k * (2 * π)) α β γ = 1 := by
    have hs : sin (k * (2 * π)) = 0 := by
      have h := sin_int_mul_pi (2 * k)
      push_cast at h
      rwa [show (k : ℝ) * (2 * π) = 2 * k * π by ring]
    rw [oneTurnMatrix, cos_int_mul_two_pi, hs, one_fin_two]
    simp
  have hz : z = y + (n : ℝ) • ![0, θ] := by
    have : ∀ m : ℕ, (fun y : Fin 2 → ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y + ![0, θ])^[m] y
        = y + (m : ℝ) • ![0, θ] := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, one_mulVec, Nat.cast_succ, add_smul, one_smul,
          add_assoc]
    simp only [z, h1, this]
  have hz0 : z 0 = y 0 := by
    rw [hz, Pi.add_apply, Pi.smul_apply, cons_val_zero, smul_zero, add_zero]
  have hz1 : z 1 = y 1 + n * θ := by
    rw [hz, Pi.add_apply, Pi.smul_apply, cons_val_one, cons_val_fin_one, smul_eq_mul]
  have key : (α * y 0 + β * y 1 + n * (β * θ)) ^ 2 ≤ courantSnyderForm α β γ z * β := by
    rw [mul_comm _ β, mul_courantSnyderForm hn, hz0, hz1]
    refine le_of_eq_of_le (b := (α * y 0 + β * (y 1 + n * θ)) ^ 2) (by ring)
      (le_add_of_nonneg_left (sq_nonneg _))
  refine le_trans ?_ (abs_le_sqrt key)
  have h := abs_sub_abs_le_abs_add (n * (β * θ)) (α * y 0 + β * y 1)
  rwa [abs_mul, abs_mul, Nat.abs_cast, abs_of_pos hβ, add_comm (n * (β * θ))] at h

end PhysicsMath.Electromagnetism.ParticleBeams

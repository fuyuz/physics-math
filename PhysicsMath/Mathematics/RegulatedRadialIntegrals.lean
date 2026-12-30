module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import PhysicsMath.Mathematics.ComplexRadialIntegrals

/-!
# Regulated integrals over `ℝ³`

Finite sums `∑ c_i (|x|² + Δ_i - iε)^e` with weights of vanishing sum decay faster than each term,
and faster still if `∑ c_i Δ_i = 0`. The `Δ_i` are real numbers of any sign. Pure mathematics; no
physical assumption is used.

## Main results
- `exists_norm_sum_shifted_cpow_le`, `exists_norm_sum_shifted_cpow_le_two`: the decay
- `integral_sum_shifted_cpow_neg_three_halves`:
  `∫ d³x ∑ c_i (|x|² + Δ_i - iε)^(-3/2) = -2π ∑ c_i log (Δ_i - iε)`
- `integral_sum_shifted_surface`:
  `∫ d³x ∑ c_i [(|x|² + Δ_i - iε)^(-1/2) - (|x|²/3) (|x|² + Δ_i - iε)^(-3/2)] = 0`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Filter Complex Set
open scoped Real Topology

/-- `|x|² + Δ - iε` stays away from zero like `1 + |x|²`, uniformly for `Δ` bounded below. -/
theorem exists_mul_one_add_sq_le_norm_shifted (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∀ Δ, -B ≤ Δ → ∀ r : ℝ, κ * (1 + r ^ 2) ≤ ‖((r ^ 2 + Δ : ℝ) : ℂ) - ε * I‖ := by
  set K : ℝ := max ((2 * B + 2) / ε) 2 with hK
  have hK0 : 0 < K := two_pos.trans_le (le_max_right _ _)
  refine ⟨K⁻¹, inv_pos.2 hK0, fun Δ hΔ r => ?_⟩
  have h := one_add_sq_le_mul_norm_sq_sub (t := r) (u := -Δ) (B := B) (neg_le.1 hΔ) hε
  have e : (r : ℂ) ^ 2 - (((-Δ : ℝ) : ℂ) - ε * I)
      = (starRingEnd ℂ) (((r ^ 2 + Δ : ℝ) : ℂ) - ε * I) := by
    rw [map_sub, map_mul, conj_ofReal, conj_ofReal, conj_I]
    push_cast
    ring
  rw [e, norm_conj, ← hK] at h
  rwa [inv_mul_le_iff₀ hK0]

private theorem hasDerivAt_shifted_cpow (r : ℝ) {ε : ℝ} (hε : 0 < ε) (e : ℂ) (d : ℝ) :
    HasDerivAt (fun d : ℝ => (((r ^ 2 + d : ℝ) : ℂ) - ε * I) ^ e)
      (e * (((r ^ 2 + d : ℝ) : ℂ) - ε * I) ^ (e - 1)) d := by
  have h1 : HasDerivAt (fun d : ℝ => ((r ^ 2 + d : ℝ) : ℂ) - ε * I) 1 d :=
    (((hasDerivAt_id d).const_add (r ^ 2)).ofReal_comp).sub_const _
  have h2 := HasDerivAt.cpow_const (c := e) (hasDerivAt_id (((r ^ 2 + d : ℝ) : ℂ) - ε * I))
    (ofReal_sub_mul_I_mem_slitPlane _ hε)
  refine (HasDerivAt.comp d h2 h1).congr_deriv ?_
  simp only [id, mul_one]

private theorem norm_shifted_cpow_le {B ε κ e r d : ℝ} (hκ : 0 < κ)
    (h : ∀ Δ, -B ≤ Δ → ∀ r : ℝ, κ * (1 + r ^ 2) ≤ ‖((r ^ 2 + Δ : ℝ) : ℂ) - ε * I‖)
    (he : e ≤ 0) (hd : -B ≤ d) :
    ‖(((r ^ 2 + d : ℝ) : ℂ) - ε * I) ^ (e : ℂ)‖ ≤ κ ^ e * (1 + r ^ 2) ^ e := by
  rw [norm_cpow_real, ← Real.mul_rpow hκ.le (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (h d hd r) he

/-- The first and second differences of one power, for `|d| ≤ B`. -/
private theorem exists_norm_taylor_le (B : ℝ) (hB : 0 ≤ B) {ε : ℝ} (hε : 0 < ε) {e : ℝ}
    (he : e ≤ 1) :
    ∃ C : ℝ, ∀ r d : ℝ, |d| ≤ B →
      ‖(((r ^ 2 + d : ℝ) : ℂ) - ε * I) ^ (e : ℂ) - (((r ^ 2 + 0 : ℝ) : ℂ) - ε * I) ^ (e : ℂ)‖
          ≤ C * (1 + r ^ 2) ^ (e - 1) ∧
        ‖(((r ^ 2 + d : ℝ) : ℂ) - ε * I) ^ (e : ℂ)
            - (((r ^ 2 + 0 : ℝ) : ℂ) - ε * I) ^ (e : ℂ)
            - d * ((e : ℂ) * (((r ^ 2 + 0 : ℝ) : ℂ) - ε * I) ^ ((e : ℂ) - 1))‖
          ≤ C * (1 + r ^ 2) ^ (e - 2) := by
  obtain ⟨κ, hκ, h⟩ := exists_mul_one_add_sq_le_norm_shifted B hε
  set C₁ : ℝ := |e| * κ ^ (e - 1) * B with hC₁
  set C₂ : ℝ := |e| * |e - 1| * κ ^ (e - 2) * B * B with hC₂
  refine ⟨max C₁ C₂, fun r d hd => ?_⟩
  have h1r : (0 : ℝ) < 1 + r ^ 2 := by positivity
  set g : ℝ → ℂ := fun d => (((r ^ 2 + d : ℝ) : ℂ) - ε * I) ^ (e : ℂ) with hg
  set g' : ℝ → ℂ := fun d => (e : ℂ) * (((r ^ 2 + d : ℝ) : ℂ) - ε * I) ^ ((e : ℂ) - 1) with hg'
  have hmem : ∀ x ∈ Icc (-B) B, -B ≤ x := fun x hx => hx.1
  have h0 : (0 : ℝ) ∈ Icc (-B) B := ⟨neg_nonpos.2 hB, hB⟩
  have hdm : d ∈ Icc (-B) B := abs_le.1 hd
  have hsub : ((e : ℂ) - 1) = ((e - 1 : ℝ) : ℂ) := by push_cast; ring
  have hbound1 : ∀ x ∈ Icc (-B) B, ‖g' x‖ ≤ |e| * κ ^ (e - 1) * (1 + r ^ 2) ^ (e - 1) := by
    intro x hx
    simp only [hg']
    rw [norm_mul, norm_real, Real.norm_eq_abs, hsub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_shifted_cpow_le hκ h (by linarith) (hmem x hx))
      (abs_nonneg _)
  have hfirst := (convex_Icc (-B) B).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := g') (fun x _ => (hasDerivAt_shifted_cpow r hε _ x).hasDerivWithinAt)
    hbound1 h0 hdm
  rw [sub_zero, Real.norm_eq_abs] at hfirst
  -- the derivative differs from its value at zero
  have hbound2 : ∀ x ∈ Icc (-B) B,
      ‖g' x - g' 0‖ ≤ |e| * |e - 1| * κ ^ (e - 2) * B * (1 + r ^ 2) ^ (e - 2) := by
    intro x hx
    have hd2 : ∀ y ∈ Icc (-B) B, ‖(e : ℂ) * (((e : ℂ) - 1)
        * (((r ^ 2 + y : ℝ) : ℂ) - ε * I) ^ ((e : ℂ) - 1 - 1))‖
          ≤ |e| * |e - 1| * κ ^ (e - 2) * (1 + r ^ 2) ^ (e - 2) := by
      intro y hy
      have hsub2 : ((e : ℂ) - 1 - 1) = ((e - 2 : ℝ) : ℂ) := by push_cast; ring
      rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, hsub2, hsub, norm_real,
        Real.norm_eq_abs, mul_assoc |e| |e - 1|, mul_assoc |e|, mul_assoc |e - 1|]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (norm_shifted_cpow_le hκ h (by linarith) (hmem y hy)) (abs_nonneg _)) (abs_nonneg _)
    have := (convex_Icc (-B) B).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g')
      (fun y _ => ((hasDerivAt_shifted_cpow r hε ((e : ℂ) - 1) y).const_mul
        (e : ℂ)).hasDerivWithinAt) hd2 h0 hx
    rw [sub_zero, Real.norm_eq_abs] at this
    refine this.trans ?_
    have hx' : |x| ≤ B := abs_le.2 hx
    refine (mul_le_mul_of_nonneg_left hx' (by positivity)).trans_eq ?_
    ring
  have hsecond := (convex_Icc (-B) B).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => g x - x * g' 0) (f' := fun x => g' x - g' 0)
    (C := |e| * |e - 1| * κ ^ (e - 2) * B * (1 + r ^ 2) ^ (e - 2))
    (fun x _ => by
      have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) * g' 0) (g' 0) x := by
        simpa using ((hasDerivAt_id x).ofReal_comp).mul_const (g' 0)
      exact ((hasDerivAt_shifted_cpow r hε _ x).sub h2).hasDerivWithinAt) hbound2 h0 hdm
  simp only [ofReal_zero, zero_mul, sub_zero, Real.norm_eq_abs] at hsecond
  constructor
  · refine hfirst.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_)
    refine le_of_eq_of_le (b := C₁ * (1 + r ^ 2) ^ (e - 1)) (by rw [hC₁]; ring) ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h1r.le _)
  · have e1 : g d - d * g' 0 - g 0 = g d - g 0 - d * g' 0 := by ring
    rw [e1] at hsecond
    refine hsecond.trans ?_
    refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
    refine le_of_eq_of_le (b := C₂ * (1 + r ^ 2) ^ (e - 2)) (by rw [hC₂]; ring) ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1r.le _)

section sums

variable {ι : Type*} [Fintype ι] (c : ι → ℝ) {ε : ℝ}

/-- The sum of the powers `(r² + Δ_i - iε)^e` with the weights `c_i`. -/
noncomputable def shiftedCpowSum (c Δ : ι → ℝ) (ε e r : ℝ) : ℂ :=
  ∑ i, (c i : ℂ) * (((r ^ 2 + Δ i : ℝ) : ℂ) - ε * I) ^ (e : ℂ)

theorem continuous_shiftedCpowSum (Δ : ι → ℝ) (hε : 0 < ε) (e : ℝ) :
    Continuous (shiftedCpowSum c Δ ε e) := by
  unfold shiftedCpowSum
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  exact Continuous.cpow (by fun_prop) continuous_const fun r =>
    ofReal_sub_mul_I_mem_slitPlane _ hε

private theorem sum_ofReal_mul_const {c : ι → ℝ} (hc : ∑ i, c i = 0) (z : ℂ) :
    ∑ i, (c i : ℂ) * z = 0 := by
  rw [← Finset.sum_mul, ← ofReal_sum, hc, ofReal_zero, zero_mul]

/-- **One subtraction**: if `∑ c_i = 0`, the sum decays by one power of `1 + r²` more than its
terms. -/
theorem exists_norm_sum_shifted_cpow_le (hc : ∑ i, c i = 0) (hε : 0 < ε) {e : ℝ}
    (he : e ≤ 1) (B : ℝ) : ∃ C : ℝ, ∀ Δ : ι → ℝ, (∀ i, |Δ i| ≤ B) → ∀ r : ℝ,
      ‖shiftedCpowSum c Δ ε e r‖ ≤ C * (1 + r ^ 2) ^ (e - 1) := by
  obtain ⟨C, hC⟩ := exists_norm_taylor_le (max B 0) (le_max_right _ _) hε he
  refine ⟨∑ i, |c i| * C, fun Δ hB r => ?_⟩
  have e0 : shiftedCpowSum c Δ ε e r = ∑ i, (c i : ℂ)
      * ((((r ^ 2 + Δ i : ℝ) : ℂ) - ε * I) ^ (e : ℂ)
        - (((r ^ 2 + 0 : ℝ) : ℂ) - ε * I) ^ (e : ℂ)) := by
    simp only [shiftedCpowSum, mul_sub, Finset.sum_sub_distrib, sum_ofReal_mul_const hc, sub_zero]
  rw [e0, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC r _ ((hB i).trans (le_max_left _ _))).1 (abs_nonneg _)

/-- **Two subtractions**: if also `∑ c_i Δ_i = 0`, it decays by two powers more. -/
theorem exists_norm_sum_shifted_cpow_le_two (hc : ∑ i, c i = 0) (hε : 0 < ε) {e : ℝ}
    (he : e ≤ 1) (B : ℝ) : ∃ C : ℝ, ∀ Δ : ι → ℝ, (∀ i, |Δ i| ≤ B) → ∑ i, c i * Δ i = 0 →
      ∀ r : ℝ, ‖shiftedCpowSum c Δ ε e r‖ ≤ C * (1 + r ^ 2) ^ (e - 2) := by
  obtain ⟨C, hC⟩ := exists_norm_taylor_le (max B 0) (le_max_right _ _) hε he
  refine ⟨∑ i, |c i| * C, fun Δ hB hΔ r => ?_⟩
  set z : ℂ := (((r ^ 2 + 0 : ℝ) : ℂ) - ε * I) with hz
  have e0 : shiftedCpowSum c Δ ε e r = ∑ i, (c i : ℂ)
      * ((((r ^ 2 + Δ i : ℝ) : ℂ) - ε * I) ^ (e : ℂ) - z ^ (e : ℂ)
        - (Δ i : ℂ) * ((e : ℂ) * z ^ ((e : ℂ) - 1))) := by
    have h1 : ∑ i, (c i : ℂ) * ((Δ i : ℂ) * ((e : ℂ) * z ^ ((e : ℂ) - 1))) = 0 := by
      simp only [← mul_assoc (c _ : ℂ), ← ofReal_mul]
      simp only [← Finset.sum_mul, ← ofReal_sum, hΔ, ofReal_zero, zero_mul]
    simp only [shiftedCpowSum, mul_sub, Finset.sum_sub_distrib, sum_ofReal_mul_const hc, h1,
      sub_zero]
  rw [e0, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC r _ ((hB i).trans (le_max_left _ _))).2 (abs_nonneg _)

end sums

/-! ### The two integrals -/

section integrals

variable {ι : Type*} [Fintype ι] (c Δ : ι → ℝ) {ε : ℝ}

/-- The principal square root of a number in the lower half plane is in the lower half plane. -/
theorem im_cpow_half_neg {s : ℂ} (hs : s.im < 0) : (s ^ ((1 / 2 : ℝ) : ℂ)).im < 0 := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  have h1 := neg_pi_lt_arg s
  have h2 : arg s < 0 := arg_neg_iff.2 hs
  rw [cpow_def_of_ne_zero h0, exp_im, im_mul_ofReal, log_im]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _)
    (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Real.pi_pos]))

private theorem log_cpow_half {s : ℂ} (hs : s ≠ 0) :
    log (s ^ ((1 / 2 : ℝ) : ℂ)) = log s / 2 := by
  have h1 := neg_pi_lt_arg s
  have h2 := arg_le_pi s
  have him : (log s * ((1 / 2 : ℝ) : ℂ)).im = arg s / 2 := by
    rw [im_mul_ofReal, log_im]
    ring
  rw [cpow_def_of_ne_zero hs, log_exp (by rw [him]; linarith [Real.pi_pos])
    (by rw [him]; linarith [Real.pi_pos])]
  push_cast
  ring

private theorem ofReal_mul_cpow {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ≠ 0) (e : ℂ) :
    ((a : ℂ) * z) ^ e = (a : ℂ) ^ e * z ^ e := by
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero ha0 hz), log_ofReal_mul ha hz, add_mul, exp_add,
    ← cpow_def_of_ne_zero hz, ofReal_log ha.le, ← cpow_def_of_ne_zero ha0]

/-- The radial integral of `r² ∑ c_i (r² + Δ_i - iε)^(-3/2)`. -/
private theorem integral_Ioi_sq_mul_sum (hc : ∑ i, c i = 0) (hε : 0 < ε) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ 2 * shiftedCpowSum c Δ ε (-(3 / 2)) r
      = -(1 / 2) * ∑ i, (c i : ℂ) * log ((Δ i : ℂ) - ε * I) := by
  set w : ι → ℂ := fun i => (Δ i : ℂ) - ε * I with hw
  have hwim : ∀ i, (w i).im = -ε := fun i => by simp [hw]
  have hsim : ∀ (i : ι) (r : ℝ), ((r : ℂ) ^ 2 + w i).im < 0 := fun i r => by
    simp [hw, ← ofReal_pow, hε]
  have hs0 : ∀ (i : ι) (r : ℝ), (r : ℂ) ^ 2 + w i ≠ 0 := fun i r h => by
    simpa [h] using hsim i r
  have hslit : ∀ (i : ι) (r : ℝ), (r : ℂ) ^ 2 + w i ∈ slitPlane := fun i r =>
    Or.inr (hsim i r).ne
  set F : ι → ℝ → ℂ := fun i r =>
    -((r : ℂ) * ((r : ℂ) ^ 2 + w i) ^ (-(1 / 2) : ℂ))
      + log ((r : ℂ) + ((r : ℂ) ^ 2 + w i) ^ ((1 / 2 : ℝ) : ℂ)) with hF
  have hrim : ∀ (i : ι) (r : ℝ), ((r : ℂ) + ((r : ℂ) ^ 2 + w i) ^ ((1 / 2 : ℝ) : ℂ)).im < 0 :=
    fun i r => by
      rw [add_im, ofReal_im, zero_add]
      exact im_cpow_half_neg (hsim i r)
  have hderiv : ∀ (i : ι) (r : ℝ), HasDerivAt (F i)
      ((r : ℂ) ^ 2 * ((r : ℂ) ^ 2 + w i) ^ (-(3 / 2) : ℂ)) r := by
    intro i r
    have h1 := (hasDerivAt_pow 2 (r : ℂ)).add_const (w i)
    have hid := hasDerivAt_id (r : ℂ)
    have hm := HasDerivAt.cpow_const (f := fun z : ℂ => z ^ 2 + w i) (x := (r : ℂ))
      (c := (-(1 / 2) : ℂ)) h1 (hslit i r)
    have hp := HasDerivAt.cpow_const (f := fun z : ℂ => z ^ 2 + w i) (x := (r : ℂ))
      (c := ((1 / 2 : ℝ) : ℂ)) h1 (hslit i r)
    have hl := (hid.add hp).clog (Or.inr (hrim i r).ne)
    refine (((hid.mul hm).neg.add hl).comp_ofReal).congr_deriv ?_
    set s : ℂ := (r : ℂ) ^ 2 + w i with hs
    have hs' : s ≠ 0 := hs0 i r
    set q : ℂ := s ^ ((1 / 2 : ℝ) : ℂ) with hq
    have hq0 : q ≠ 0 := by
      rw [hq]
      exact fun h => by
        have := im_cpow_half_neg (hsim i r)
        rw [← hs, h] at this
        simp at this
    have hqq : q * q = s := by
      rw [hq, ← cpow_add _ _ hs']
      norm_num
    have e1 : s ^ (-(1 / 2) : ℂ) = q⁻¹ := by
      rw [hq, ← cpow_neg]
      norm_num
    have e2 : s ^ (-(1 / 2) - 1 : ℂ) = q⁻¹ * q⁻¹ * q⁻¹ := by
      rw [← e1, ← cpow_add _ _ hs', ← cpow_add _ _ hs']
      norm_num
    have e3 : s ^ (((1 / 2 : ℝ) : ℂ) - 1) = q⁻¹ := by
      rw [← e1]
      norm_num
    have e4 : s ^ (-(3 / 2) : ℂ) = q⁻¹ * q⁻¹ * q⁻¹ := by
      rw [← e2]
      norm_num
    have hsum : (r : ℂ) + q ≠ 0 := fun h => by
      have := hrim i r
      rw [← hs, ← hq, h] at this
      simp at this
    simp only [Pi.add_apply, id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, one_mul]
    have e5 : ((r : ℂ) ^ 2 + w i) ^ (1 / 2 : ℂ) = q := by
      rw [hq, hs]
      norm_num
    rw [e1, e2, e3, e4]
    push_cast
    rw [e5]
    field_simp
    ring
  have hF0 : ∀ i, F i 0 = log (w i) / 2 := fun i => by
    have h0 : w i ≠ 0 := fun h => by
      have := hwim i
      rw [h, zero_im] at this
      linarith
    simp only [hF, ofReal_zero, zero_mul, neg_zero, zero_add, zero_pow two_ne_zero]
    exact log_cpow_half h0
  have hlim : Tendsto (fun r : ℝ => ∑ i, (c i : ℂ) * F i r) atTop (𝓝 0) := by
    set u : ι → ℝ → ℂ := fun i r => 1 + w i * ((r : ℂ) ^ 2)⁻¹ with hu
    have hinv : Tendsto (fun r : ℝ => ((r : ℂ) ^ 2)⁻¹) atTop (𝓝 0) := by
      have := (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop (α := ℝ) two_ne_zero))
      simpa [Function.comp_def, ofReal_inv, ofReal_pow] using this
    have hu1 : ∀ i, Tendsto (u i) atTop (𝓝 1) := fun i => by
      simpa [hu] using (hinv.const_mul (w i)).const_add 1
    have hcp : ∀ (i : ι) (e : ℂ), Tendsto (fun r => u i r ^ e) atTop (𝓝 1) := fun i e => by
      have := (hu1 i).cpow (tendsto_const_nhds (x := e)) one_mem_slitPlane
      rwa [one_cpow] at this
    have hG : Tendsto (fun r : ℝ => ∑ i, (c i : ℂ)
        * (-(u i r ^ (-(1 / 2) : ℂ)) + log (1 + u i r ^ ((1 / 2 : ℝ) : ℂ)))) atTop
        (𝓝 (∑ i, (c i : ℂ) * (-1 + log (1 + 1)))) := by
      refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ((hcp i _).neg.add ?_)
      exact ((hcp i _).const_add 1).clog (Or.inl (by norm_num))
    rw [sum_ofReal_mul_const hc] at hG
    refine hG.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    have h2 : (0 : ℝ) < r ^ 2 := pow_pos hr 2
    have key : ∀ i, F i r = -(u i r ^ (-(1 / 2) : ℂ))
        + log (1 + u i r ^ ((1 / 2 : ℝ) : ℂ)) + Real.log r := by
      intro i
      have hfac : (r : ℂ) ^ 2 + w i = ((r ^ 2 : ℝ) : ℂ) * u i r := by
        simp only [hu]
        push_cast
        field_simp
      have hu0 : u i r ≠ 0 := fun h => hs0 i r (by rw [hfac, h, mul_zero])
      have hpow : ∀ e : ℝ, ((r ^ 2 : ℝ) : ℂ) ^ (e : ℂ) = ((r ^ (2 * e) : ℝ) : ℂ) := by
        intro e
        rw [← ofReal_cpow h2.le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
        norm_num
      have hm : ((r : ℂ) ^ 2 + w i) ^ (-(1 / 2) : ℂ)
          = (r : ℂ)⁻¹ * u i r ^ (-(1 / 2) : ℂ) := by
        rw [hfac, ofReal_mul_cpow h2 hu0]
        have := hpow (-(1 / 2))
        rw [show (((-(1 / 2) : ℝ)) : ℂ) = -(1 / 2) by push_cast; ring] at this
        rw [this, show (2 : ℝ) * -(1 / 2) = -1 by ring, Real.rpow_neg_one, ofReal_inv]
      have hp : ((r : ℂ) ^ 2 + w i) ^ ((1 / 2 : ℝ) : ℂ)
          = (r : ℂ) * u i r ^ ((1 / 2 : ℝ) : ℂ) := by
        rw [hfac, ofReal_mul_cpow h2 hu0, hpow, show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one]
      have h1u : 1 + u i r ^ ((1 / 2 : ℝ) : ℂ) ≠ 0 := fun h => by
        have h3 := hrim i r
        rw [hp, show (r : ℂ) + (r : ℂ) * u i r ^ ((1 / 2 : ℝ) : ℂ)
          = (r : ℂ) * (1 + u i r ^ ((1 / 2 : ℝ) : ℂ)) by ring, h, mul_zero, zero_im] at h3
        exact lt_irrefl _ h3
      simp only [hF]
      rw [hm, hp, show (r : ℂ) + (r : ℂ) * u i r ^ ((1 / 2 : ℝ) : ℂ)
        = (r : ℂ) * (1 + u i r ^ ((1 / 2 : ℝ) : ℂ)) by ring, log_ofReal_mul hr h1u,
        mul_inv_cancel_left₀ hr0]
      ring
    simp only [key, mul_add _ _ (Real.log r : ℂ), Finset.sum_add_distrib,
      sum_ofReal_mul_const hc, add_zero]
  have hint : IntegrableOn (fun r : ℝ => (r : ℂ) ^ 2 * shiftedCpowSum c Δ ε (-(3 / 2)) r)
      (Ioi 0) := by
    obtain ⟨C, h⟩ := exists_norm_sum_shifted_cpow_le c hc hε (e := -(3 / 2)) (by norm_num)
      (∑ j, |Δ j|)
    have hC := h Δ fun i => Finset.single_le_sum (f := fun j => |Δ j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    refine (integrable_inv_one_add_sq.const_mul C).integrableOn.mono'
      ((by fun_prop : Continuous fun r : ℝ => (r : ℂ) ^ 2).mul
        (continuous_shiftedCpowSum c Δ hε _)).aestronglyMeasurable (ae_of_all _ fun r => ?_)
    have h1 : (0 : ℝ) < 1 + r ^ 2 := by positivity
    have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC r))
      (Real.rpow_pos_of_pos h1 _)
    have h2 : r ^ 2 * (1 + r ^ 2) ^ (-(3 / 2) - 1 : ℝ) ≤ (1 + r ^ 2)⁻¹ := by
      refine (mul_le_mul_of_nonneg_right (show r ^ 2 ≤ 1 + r ^ 2 by linarith)
        (Real.rpow_nonneg h1.le _)).trans ?_
      rw [← Real.rpow_neg_one]
      nth_rewrite 1 [← Real.rpow_one (1 + r ^ 2)]
      rw [← Real.rpow_add h1]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num)
    rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
    refine (mul_le_mul_of_nonneg_left (hC r) (sq_nonneg r)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h2 hC0
  have hsumderiv : ∀ r : ℝ, HasDerivAt (fun r : ℝ => ∑ i, (c i : ℂ) * F i r)
      ((r : ℂ) ^ 2 * shiftedCpowSum c Δ ε (-(3 / 2)) r) r := by
    intro r
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hderiv i r).const_mul (c i : ℂ)).congr_deriv ?_
    simp only [shiftedCpowSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ((r ^ 2 + Δ i : ℝ) : ℂ) - ε * I = (r : ℂ) ^ 2 + w i := by
      simp only [hw]
      push_cast
      ring
    rw [this, show (((-(3 / 2) : ℝ)) : ℂ) = -(3 / 2) by push_cast; ring]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hsumderiv r) hint hlim, zero_sub,
    neg_mul, neg_inj, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hF0]; ring

/-- A function on `ℝ³` of `|x|` that is bounded by `C (1 + |x|²)^(-r/2)`, `r > 3`. -/
private theorem integrable_radial_of_le {f : ℝ → ℂ} (hf : Continuous f) {C e : ℝ}
    (he : e < -(3 / 2)) (h : ∀ r, ‖f r‖ ≤ C * (1 + r ^ 2) ^ e) :
    Integrable fun x : EuclideanSpace ℝ (Fin 3) => f ‖x‖ := by
  refine integrable_of_norm_le_one_add_sq_rpow (hf.comp continuous_norm) (C := C) (r := -2 * e)
    (by linarith) fun x => ?_
  rw [show -(-2 * e) / 2 = e by ring]
  exact h ‖x‖

theorem integrable_shiftedCpowSum (hc : ∑ i, c i = 0) (hε : 0 < ε) {e : ℝ} (he : e < -(1 / 2)) :
    Integrable fun x : EuclideanSpace ℝ (Fin 3) => shiftedCpowSum c Δ ε e ‖x‖ := by
  obtain ⟨C, h⟩ := exists_norm_sum_shifted_cpow_le c hc hε (e := e) (by linarith) (∑ j, |Δ j|)
  have hC := h Δ fun i => Finset.single_le_sum (f := fun j => |Δ j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)
  exact integrable_radial_of_le (continuous_shiftedCpowSum c Δ hε e) (by linarith) hC

/-- **The logarithm**: `∫ d³x ∑ c_i (|x|² + Δ_i - iε)^(-3/2) = -2π ∑ c_i log (Δ_i - iε)` for
`∑ c_i = 0` and real `Δ_i` of any sign, with the principal logarithm. -/
theorem integral_sum_shifted_cpow_neg_three_halves (hc : ∑ i, c i = 0) (hε : 0 < ε) :
    ∫ x : EuclideanSpace ℝ (Fin 3), shiftedCpowSum c Δ ε (-(3 / 2)) ‖x‖
      = -(2 * π) * ∑ i, (c i : ℂ) * log ((Δ i : ℂ) - ε * I) := by
  rw [integral_norm_eq_four_pi_mul (shiftedCpowSum c Δ ε (-(3 / 2))),
    integral_Ioi_sq_mul_sum c Δ hc hε]
  ring

/-- The radial integral of the surface term. -/
private theorem integral_Ioi_surface (hc : ∑ i, c i = 0) (hΔ : ∑ i, c i * Δ i = 0)
    (hε : 0 < ε) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ 2 * (shiftedCpowSum c Δ ε (-(1 / 2)) r
      - (r : ℂ) ^ 2 / 3 * shiftedCpowSum c Δ ε (-(3 / 2)) r) = 0 := by
  have hB : ∀ i, |Δ i| ≤ ∑ j, |Δ j| := fun i =>
    Finset.single_le_sum (f := fun j => |Δ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨C₁, h1'⟩ := exists_norm_sum_shifted_cpow_le_two c hc hε (e := -(1 / 2))
    (by norm_num) (∑ j, |Δ j|)
  obtain ⟨C₃, h3'⟩ := exists_norm_sum_shifted_cpow_le_two c hc hε (e := -(3 / 2))
    (by norm_num) (∑ j, |Δ j|)
  have h1 := h1' Δ hB hΔ
  have h3 := h3' Δ hB hΔ
  set F : ℝ → ℂ := fun r => (r : ℂ) ^ 3 / 3 * shiftedCpowSum c Δ ε (-(1 / 2)) r with hF
  have hderiv : ∀ r : ℝ, HasDerivAt F ((r : ℂ) ^ 2 * (shiftedCpowSum c Δ ε (-(1 / 2)) r
      - (r : ℂ) ^ 2 / 3 * shiftedCpowSum c Δ ε (-(3 / 2)) r)) r := by
    intro r
    have hS : HasDerivAt (shiftedCpowSum c Δ ε (-(1 / 2)))
        (-(r : ℂ) * shiftedCpowSum c Δ ε (-(3 / 2)) r) r := by
      unfold shiftedCpowSum
      rw [Finset.mul_sum]
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hbase : HasDerivAt (fun r : ℝ => ((r ^ 2 + Δ i : ℝ) : ℂ) - ε * I) (2 * r : ℂ) r := by
        have := (((hasDerivAt_pow 2 r).add_const (Δ i)).ofReal_comp).sub_const (ε * I)
        simpa using this
      have hout := HasDerivAt.cpow_const (c := (((-(1 / 2) : ℝ)) : ℂ))
        (hasDerivAt_id (((r ^ 2 + Δ i : ℝ) : ℂ) - ε * I)) (ofReal_sub_mul_I_mem_slitPlane _ hε)
      refine ((HasDerivAt.comp r hout hbase).const_mul (c i : ℂ)).congr_deriv ?_
      have e : (((-(1 / 2) : ℝ)) : ℂ) - 1 = (((-(3 / 2) : ℝ)) : ℂ) := by push_cast; ring
      simp only [id, mul_one, e]
      push_cast
      ring
    have hp := (((hasDerivAt_pow 3 (r : ℂ)).div_const 3).comp_ofReal)
    refine (hp.mul hS).congr_deriv ?_
    push_cast
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ => C₁ * r⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul C₁
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hr0 : 0 < r := one_pos.trans_le hr
    have h1r : (0 : ℝ) < 1 + r ^ 2 := by positivity
    have hC0 : 0 ≤ C₁ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h1 r))
      (Real.rpow_pos_of_pos h1r _)
    have h2 : r ^ 3 / 3 * (1 + r ^ 2) ^ (-(1 / 2) - 2 : ℝ) ≤ r⁻¹ := by
      have h4 : (1 + r ^ 2) ^ (-(1 / 2) - 2 : ℝ) ≤ (r ^ 2) ^ (-2 : ℝ) := by
        refine (Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num :
          (-(1 / 2) - 2 : ℝ) ≤ -2)).trans ?_
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      rw [Real.rpow_neg (sq_nonneg r), Real.rpow_two] at h4
      refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
      have e : r ^ 3 / 3 * ((r ^ 2) ^ 2)⁻¹ = r⁻¹ / 3 := by field_simp
      rw [e]
      have := inv_pos.2 hr0
      linarith
    have e : ‖(r : ℂ) ^ 3 / 3‖ = r ^ 3 / 3 := by
      rw [norm_div, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hr0, RCLike.norm_ofNat]
    simp only [hF]
    rw [norm_mul, e]
    refine (mul_le_mul_of_nonneg_left (h1 r) (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h2 hC0
  have hint : IntegrableOn (fun r : ℝ => (r : ℂ) ^ 2 * (shiftedCpowSum c Δ ε (-(1 / 2)) r
      - (r : ℂ) ^ 2 / 3 * shiftedCpowSum c Δ ε (-(3 / 2)) r)) (Ioi 0) := by
    refine (integrable_inv_one_add_sq.const_mul (C₁ + C₃)).integrableOn.mono'
      ((by fun_prop : Continuous fun r : ℝ => (r : ℂ) ^ 2).mul
        ((continuous_shiftedCpowSum c Δ hε _).sub ((by fun_prop : Continuous fun r : ℝ =>
          (r : ℂ) ^ 2 / 3).mul (continuous_shiftedCpowSum c Δ hε _)))).aestronglyMeasurable
      (ae_of_all _ fun r => ?_)
    have h1r : (0 : ℝ) < 1 + r ^ 2 := by positivity
    have hC1 : 0 ≤ C₁ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h1 r))
      (Real.rpow_pos_of_pos h1r _)
    have hC3 : 0 ≤ C₃ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h3 r))
      (Real.rpow_pos_of_pos h1r _)
    have hr2 : r ^ 2 ≤ 1 + r ^ 2 := by linarith
    have hA : r ^ 2 * (1 + r ^ 2) ^ (-(1 / 2) - 2 : ℝ) ≤ (1 + r ^ 2)⁻¹ := by
      refine (mul_le_mul_of_nonneg_right hr2 (Real.rpow_nonneg h1r.le _)).trans ?_
      rw [← Real.rpow_neg_one]
      nth_rewrite 1 [← Real.rpow_one (1 + r ^ 2)]
      rw [← Real.rpow_add h1r]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num)
    have hB : r ^ 2 * (r ^ 2 / 3 * (1 + r ^ 2) ^ (-(3 / 2) - 2 : ℝ)) ≤ (1 + r ^ 2)⁻¹ := by
      have h4 : r ^ 2 * (r ^ 2 / 3) ≤ (1 + r ^ 2) ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg h1r.le _)).trans ?_
      rw [← Real.rpow_add h1r, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num)
    have e : ‖(r : ℂ) ^ 2 / 3‖ = r ^ 2 / 3 := by
      rw [norm_div, norm_pow, norm_real, Real.norm_eq_abs, sq_abs, RCLike.norm_ofNat]
    rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (h1 r)
      (show ‖(r : ℂ) ^ 2 / 3 * shiftedCpowSum c Δ ε (-(3 / 2)) r‖
          ≤ r ^ 2 / 3 * (C₃ * (1 + r ^ 2) ^ (-(3 / 2) - 2 : ℝ)) by
        rw [norm_mul, e]
        exact mul_le_mul_of_nonneg_left (h3 r) (by positivity)))) (sq_nonneg r)).trans ?_
    rw [mul_add, add_mul]
    refine add_le_add ?_ ?_
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hA hC1
    · rw [mul_left_comm (r ^ 2 / 3), mul_left_comm (r ^ 2)]
      exact mul_le_mul_of_nonneg_left hB hC3
  have hF0 : F 0 = 0 := by simp [hF]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hderiv r) hint hlim, hF0, sub_zero]

/-- **The surface term vanishes** after two subtractions:
`∫ d³x ∑ c_i [(|x|² + Δ_i - iε)^(-1/2) - (|x|²/3) (|x|² + Δ_i - iε)^(-3/2)] = 0`. -/
theorem integral_sum_shifted_surface (hc : ∑ i, c i = 0) (hΔ : ∑ i, c i * Δ i = 0)
    (hε : 0 < ε) :
    ∫ x : EuclideanSpace ℝ (Fin 3), (shiftedCpowSum c Δ ε (-(1 / 2)) ‖x‖
      - (‖x‖ : ℂ) ^ 2 / 3 * shiftedCpowSum c Δ ε (-(3 / 2)) ‖x‖) = 0 := by
  rw [integral_norm_eq_four_pi_mul fun r => shiftedCpowSum c Δ ε (-(1 / 2)) r
    - (r : ℂ) ^ 2 / 3 * shiftedCpowSum c Δ ε (-(3 / 2)) r, integral_Ioi_surface c Δ hc hΔ hε,
    mul_zero]

end integrals

end PhysicsMath.Mathematics

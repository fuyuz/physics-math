module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.NumberTheory.ZetaValues
public import PhysicsMath.Mathematics.SineBasis

/-!
# Reptation: how a chain leaves its tube

A long chain in a melt moves along its own contour, in a tube of the length `L` formed by the
other chains, with the diffusion constant `D`. A piece of the tube at the position `s` is
forgotten when an end of the chain reaches it. The probability `ψ(s, t)` that it still exists
solves `∂_t ψ = D ∂²_s ψ` on `(0, L)` with `ψ = 0` at the ends and `ψ = 1` at the start. The only
solution is `ψ = ∑_{p odd} (4/(πp)) sin(pπs/L) e^{-p² t/τ_d}` with `τ_d = L²/(π² D)`, and the
surviving part of the tube is `ψ(t) = (8/π²) ∑_{p odd} p^{-2} e^{-p² t/τ_d}`.

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **The tube** (de Gennes, Doi and Edwards): the other chains confine the chain to a tube of
  fixed length in which it diffuses as a whole (an input; the fluctuations of the length of the
  tube and the release of constraints are neglected).
- A piece of the tube is forgotten exactly when an end of the chain has passed it.

## Main definitions
- `IsTubeSolution`: the boundary value problem
- `tubeSeries`, `tubeSurvival`, `disengagementTime`

## Main results
- `isTubeSolution_tubeSeries`: **the series solves the problem**
- `IsTubeSolution.eq_tubeSeries`: **uniqueness**
- `IsTubeSolution.average_eq`: the surviving part of the tube
- `tubeSurvival_zero`, `strictAntiOn_tubeSurvival`, `tendsto_tubeSurvival`

## References
- P. G. de Gennes, *Reptation of a Polymer Chain in the Presence of Fixed Obstacles*, J. Chem.
  Phys. **55**, 572 (1971)
- M. Doi, S. F. Edwards, *Dynamics of concentrated polymer systems. Part 1. Brownian motion in
  the equilibrium state*, J. Chem. Soc., Faraday Trans. 2 **74**, 1789 (1978)
-/

@[expose] public section

open MeasureTheory Set Real Filter PhysicsMath.Mathematics intervalIntegral
open scoped Topology

namespace PhysicsMath.SoftMatter.PolymerDynamics

variable {D L s t : ℝ} {u us ut : ℝ → ℝ → ℝ}

/-- **The probability that the tube survives at the position `s`**: the diffusion equation
`∂_t u = D ∂²_s u` on `[0, L]` with absorbing ends and the value `1` at the start (in the mean
square). `us` and `ut` are the derivatives of `u` in position and time. -/
structure IsTubeSolution (D L : ℝ) (u us ut : ℝ → ℝ → ℝ) : Prop where
  hasDerivAt_time : ∀ s ∈ Icc 0 L, ∀ t, 0 < t → HasDerivAt (u s) (ut s t) t
  hasDerivAt_space : ∀ t, 0 < t → ∀ s ∈ Icc 0 L, HasDerivAt (fun s => u s t) (us s t) s
  equation : ∀ t, 0 < t → ∀ s ∈ Icc 0 L, HasDerivAt (fun s => us s t) (ut s t / D) s
  continuousOn : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ioi 0)
  continuousOn_time : ContinuousOn (Function.uncurry ut) (Icc 0 L ×ˢ Ioi 0)
  left : ∀ t, 0 < t → u 0 t = 0
  right : ∀ t, 0 < t → u L t = 0
  initial : Tendsto (fun t => ∫ s in 0..L, (u s t - 1) ^ 2) (𝓝[>] 0) (𝓝 0)

/-- **The disengagement time** `τ_d = L²/(π² D)`. -/
noncomputable def disengagementTime (D L : ℝ) : ℝ :=
  L ^ 2 / (π ^ 2 * D)

/-- The odd numbers `p = 2k + 1` of the modes. -/
private noncomputable def oddMode (k : ℕ) : ℝ :=
  2 * k + 1

/-- **The solution** `∑_{p odd} (4/(πp)) sin(pπs/L) e^{-p² t/τ_d}`. -/
noncomputable def tubeSeries (D L s t : ℝ) : ℝ :=
  ∑' k : ℕ, 4 / (π * (2 * k + 1)) * sin ((2 * k + 1) * π * s / L)
    * exp (-((2 * k + 1) ^ 2 * t / disengagementTime D L))

/-- **The surviving part of the tube**, `ψ(t) = (8/π²) ∑_{p odd} p^{-2} e^{-p² t/τ}` for the
disengagement time `τ`. -/
noncomputable def tubeSurvival (τ t : ℝ) : ℝ :=
  ∑' k : ℕ, 8 / (π ^ 2 * (2 * k + 1) ^ 2) * exp (-((2 * k + 1) ^ 2 * t / τ))

/-! ### Sums over the odd numbers -/

private theorem oddMode_pos (k : ℕ) : 0 < oddMode k := by
  unfold oddMode
  positivity

private theorem one_le_oddMode (k : ℕ) : 1 ≤ oddMode k := by
  unfold oddMode
  have := k.cast_nonneg (α := ℝ)
  linarith

/-- `∑_{p odd} p^{-2} = π²/8`. -/
theorem hasSum_inv_sq_odd :
    HasSum (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) ^ 2) (π ^ 2 / 8) := by
  have h := hasSum_zeta_two
  have he : HasSum (fun k : ℕ => 1 / (((2 * k : ℕ)) : ℝ) ^ 2) (π ^ 2 / 24) := by
    have h1 := h.mul_left (1 / 4)
    rw [show 1 / 4 * (π ^ 2 / 6) = π ^ 2 / 24 by ring] at h1
    refine h1.congr_fun fun k => ?_
    push_cast
    ring
  have hs : Summable fun k : ℕ => 1 / (((2 * k + 1 : ℕ)) : ℝ) ^ 2 :=
    h.summable.comp_injective (i := fun k => 2 * k + 1) fun a b hab => by
      simp only at hab
      omega
  have h2 := (he.even_add_odd (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) hs.hasSum).unique h
  have h3 : ∑' k : ℕ, 1 / (((2 * k + 1 : ℕ)) : ℝ) ^ 2 = π ^ 2 / 8 := by linarith
  have h4 := hs.hasSum
  rw [h3] at h4
  refine h4.congr_fun fun k => ?_
  push_cast
  ring

/-- The weights `8/(π² p²)` of the odd modes add up to one. -/
private theorem hasSum_weight : HasSum (fun k => 8 / (π ^ 2 * oddMode k ^ 2)) 1 := by
  have h := hasSum_inv_sq_odd.mul_left (8 / π ^ 2)
  rw [show 8 / π ^ 2 * (π ^ 2 / 8) = 1 by
    have := pi_ne_zero
    field_simp] at h
  refine h.congr_fun fun k => ?_
  rw [oddMode]
  field_simp

/-- `∑ p^m e^{-p² c}` over the odd `p` converges for `c > 0`. -/
private theorem summable_pow_mul_exp (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun k => oddMode k ^ m * exp (-(oddMode k ^ 2 * c)) := by
  have h : Summable fun n : ℕ => (n : ℝ) ^ m * exp (-c * n) :=
    Real.summable_pow_mul_exp_neg_nat_mul m hc
  have h2 := h.comp_injective (i := fun k => 2 * k + 1) fun a b hab => by
    simp only at hab
    omega
  refine h2.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (oddMode_pos k).le _)
    (exp_pos _).le) fun k => ?_
  have h3 : (((2 * k + 1 : ℕ)) : ℝ) = oddMode k := by
    rw [oddMode]
    push_cast
    ring
  rw [Function.comp_apply, h3]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (pow_nonneg (oddMode_pos k).le _)
  have h4 : c * oddMode k ≤ oddMode k ^ 2 * c := by
    rw [mul_comm (oddMode k ^ 2)]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_oddMode k) two_ne_zero) hc.le
  linarith

/-! ### The survival probability -/

private theorem norm_survivalTerm_le {τ : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) (k : ℕ) :
    ‖8 / (π ^ 2 * oddMode k ^ 2) * exp (-(oddMode k ^ 2 * t / τ))‖
      ≤ 8 / (π ^ 2 * oddMode k ^ 2) := by
  have h : 0 ≤ 8 / (π ^ 2 * oddMode k ^ 2) := by positivity
  rw [norm_mul, Real.norm_of_nonneg h, Real.norm_of_nonneg (exp_pos _).le]
  refine mul_le_of_le_one_right h (exp_le_one_iff.2 (neg_nonpos.2 ?_))
  have := oddMode_pos k
  positivity

theorem tubeSurvival_zero (τ : ℝ) : tubeSurvival τ 0 = 1 := by
  rw [← hasSum_weight.tsum_eq]
  refine tsum_congr fun k => ?_
  rw [mul_zero, zero_div, neg_zero, exp_zero, mul_one, oddMode]

/-- The surviving part of the tube is continuous from the start on. -/
theorem continuousOn_tubeSurvival {τ : ℝ} (hτ : 0 < τ) : ContinuousOn (tubeSurvival τ) (Ici 0) :=
  continuousOn_tsum (fun k => (by fun_prop : Continuous fun t : ℝ =>
      8 / (π ^ 2 * oddMode k ^ 2) * exp (-(oddMode k ^ 2 * t / τ))).continuousOn)
    hasSum_weight.summable fun k _ ht => norm_survivalTerm_le hτ ht k

/-- The surviving part of the tube decreases. -/
theorem strictAntiOn_tubeSurvival {τ : ℝ} (hτ : 0 < τ) : StrictAntiOn (tubeSurvival τ) (Ici 0) := by
  intro a ha b hb hab
  have hs : ∀ t, 0 ≤ t → Summable fun k =>
      8 / (π ^ 2 * oddMode k ^ 2) * exp (-(oddMode k ^ 2 * t / τ)) := fun t ht =>
    hasSum_weight.summable.of_norm_bounded (norm_survivalTerm_le hτ ht)
  have hlt : ∀ k, 8 / (π ^ 2 * oddMode k ^ 2) * exp (-(oddMode k ^ 2 * b / τ))
      < 8 / (π ^ 2 * oddMode k ^ 2) * exp (-(oddMode k ^ 2 * a / τ)) := fun k => by
    have := oddMode_pos k
    refine mul_lt_mul_of_pos_left (exp_lt_exp.2 (neg_lt_neg ?_)) (by positivity)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab (by positivity)) hτ
  exact Summable.tsum_lt_tsum (i := 0) (fun k => (hlt k).le) (hlt 0) (hs b hb) (hs a ha)

/-- The tube is forgotten in the end. -/
theorem tendsto_tubeSurvival {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (tubeSurvival τ) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (g := fun _ : ℕ => (0 : ℝ))
    (f := fun t k => 8 / (π ^ 2 * oddMode k ^ 2) * exp (-(oddMode k ^ 2 * t / τ)))
    hasSum_weight.summable (fun k => ?_) ?_
  · rw [tsum_zero] at h
    exact h
  · have := oddMode_pos k
    have h1 : Tendsto (fun t => oddMode k ^ 2 * t / τ) atTop atTop :=
      (tendsto_id.const_mul_atTop (by positivity)).atTop_div_const hτ
    have h2 := (tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul
      (8 / (π ^ 2 * oddMode k ^ 2))
    rwa [mul_zero] at h2
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using
      fun k => norm_survivalTerm_le hτ ht k

/-! ### The series solves the problem -/

/-- The term of the series and of its derivatives: `c p^m f(pπs/L) e^{-p² t/τ}`. -/
private noncomputable def modeTerm (τ L : ℝ) (f : ℝ → ℝ) (c : ℝ) (m : ℤ) (k : ℕ) (s t : ℝ) : ℝ :=
  c * oddMode k ^ m * f (oddMode k * π * s / L) * exp (-(oddMode k ^ 2 * t / τ))

variable {τ c t0 : ℝ} {f f' : ℝ → ℝ} {m : ℤ} {k : ℕ}

private theorem norm_modeTerm_le (hτ : 0 < τ) (hf : ∀ x, |f x| ≤ 1) (hm : m ≤ 2)
    (ht : t0 ≤ t) :
    ‖modeTerm τ L f c m k s t‖
      ≤ |c| * (oddMode k ^ 2 * exp (-(oddMode k ^ 2 * (t0 / τ)))) := by
  have hp := oddMode_pos k
  rw [modeTerm, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (zpow_pos hp _).le,
    Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc |c|,
    mul_assoc |c|]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (exp_le_exp.2 (neg_le_neg ?_))
    (exp_pos _).le (sq_nonneg _)) (abs_nonneg c)
  · calc oddMode k ^ m * |f (oddMode k * π * s / L)| ≤ oddMode k ^ m * 1 :=
          mul_le_mul_of_nonneg_left (hf _) (zpow_pos hp _).le
      _ ≤ oddMode k ^ (2 : ℤ) := by
          rw [mul_one]
          exact zpow_le_zpow_right₀ (one_le_oddMode k) hm
      _ = oddMode k ^ 2 := zpow_ofNat _ _
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht hτ.le) (sq_nonneg _)

private theorem summable_bound (hτ : 0 < τ) (ht0 : 0 < t0) (c : ℝ) :
    Summable fun k => |c| * (oddMode k ^ 2 * exp (-(oddMode k ^ 2 * (t0 / τ)))) :=
  (summable_pow_mul_exp 2 (div_pos ht0 hτ)).mul_left _

private theorem summable_modeTerm (hτ : 0 < τ) (hf : ∀ x, |f x| ≤ 1) (hm : m ≤ 2) (ht : 0 < t)
    (s : ℝ) : Summable fun k => modeTerm τ L f c m k s t :=
  (summable_bound hτ ht c).of_norm_bounded fun _ => norm_modeTerm_le hτ hf hm le_rfl

private theorem continuousOn_modeSum (hτ : 0 < τ) (hfc : Continuous f) (hf : ∀ x, |f x| ≤ 1)
    (hm : m ≤ 2) :
    ContinuousOn (fun z : ℝ × ℝ => ∑' k, modeTerm τ L f c m k z.1 z.2) (univ ×ˢ Ioi 0) := by
  intro z hz
  have hz2 : 0 < z.2 := hz.2
  have h : ContinuousOn (fun z : ℝ × ℝ => ∑' k, modeTerm τ L f c m k z.1 z.2)
      (univ ×ˢ Ici (z.2 / 2)) :=
    continuousOn_tsum (fun k => Continuous.continuousOn (by
        unfold modeTerm
        fun_prop))
      (summable_bound hτ (half_pos hz2) c) fun k w hw => norm_modeTerm_le hτ hf hm hw.2
  exact (h.continuousAt (prod_mem_nhds univ_mem
    (Ici_mem_nhds (half_lt_self hz2)))).continuousWithinAt

private theorem hasDerivAt_modeSum_time (hτ : 0 < τ) (hf : ∀ x, |f x| ≤ 1) (hm : m ≤ 0)
    (ht : 0 < t) (s : ℝ) :
    HasDerivAt (fun t => ∑' k, modeTerm τ L f c m k s t)
      (∑' k, modeTerm τ L f (-(c / τ)) (m + 2) k s t) t := by
  have hmem : t ∈ Ioi (t / 2) := half_lt_self ht
  refine hasDerivAt_tsum_of_isPreconnected (t := Ioi (t / 2)) (y₀ := t)
    (summable_bound hτ (half_pos ht) (-(c / τ))) isOpen_Ioi isPreconnected_Ioi
    (fun k y _ => ?_) (fun k y hy => norm_modeTerm_le hτ hf (by omega) (le_of_lt hy)) hmem
    (summable_modeTerm hτ hf (by omega) ht s) hmem
  have hp := (oddMode_pos k).ne'
  refine (((((hasDerivAt_id' y).const_mul (oddMode k ^ 2)).div_const τ).fun_neg.exp).const_mul
    (c * oddMode k ^ m * f (oddMode k * π * s / L))).congr_deriv ?_
  rw [modeTerm, zpow_add₀ hp, zpow_ofNat]
  ring

private theorem hasDerivAt_modeSum_space (hτ : 0 < τ) (hf : ∀ x, |f x| ≤ 1)
    (hf' : ∀ x, |f' x| ≤ 1) (hff : ∀ x, HasDerivAt f (f' x) x) (hm : m ≤ 1) (ht : 0 < t)
    (s : ℝ) :
    HasDerivAt (fun s => ∑' k, modeTerm τ L f c m k s t)
      (∑' k, modeTerm τ L f' (c * (π / L)) (m + 1) k s t) s := by
  refine hasDerivAt_tsum (g := fun k s => modeTerm τ L f c m k s t)
    (g' := fun k s => modeTerm τ L f' (c * (π / L)) (m + 1) k s t)
    (summable_bound hτ ht (c * (π / L))) (fun k y => ?_)
    (fun k y => norm_modeTerm_le hτ hf' (by omega) le_rfl) (y₀ := s)
    (summable_modeTerm hτ hf (by omega) ht s) s
  have hp := (oddMode_pos k).ne'
  have h1 : HasDerivAt (fun y => oddMode k * π * y / L) (oddMode k * π / L) y := by
    simpa using ((hasDerivAt_id' y).const_mul (oddMode k * π)).div_const L
  refine ((((hff _).comp y h1).const_mul (c * oddMode k ^ m)).mul_const
    (exp (-(oddMode k ^ 2 * t / τ)))).congr_deriv ?_
  rw [modeTerm, zpow_add₀ hp, zpow_one]
  ring

private theorem tubeSeries_eq (D L s t : ℝ) :
    tubeSeries D L s t
      = ∑' k, modeTerm (disengagementTime D L) L sin (4 / π) (-1) k s t := by
  refine tsum_congr fun k => ?_
  rw [modeTerm, zpow_neg_one, oddMode, div_mul_eq_div_div]
  ring

private theorem disengagementTime_pos (hD : 0 < D) (hL : 0 < L) : 0 < disengagementTime D L :=
  div_pos (pow_pos hL 2) (mul_pos (pow_pos pi_pos 2) hD)

private theorem sin_oddMode_pi (k : ℕ) : sin (oddMode k * π) = 0 := by
  have h : oddMode k = ((2 * k + 1 : ℕ) : ℝ) := by
    rw [oddMode]
    push_cast
    ring
  rw [h, sin_nat_mul_pi]

private theorem integral_sin_oddMode (hL : 0 < L) (k : ℕ) :
    ∫ s in 0..L, sin (oddMode k * π * s / L) = 2 * L / (oddMode k * π) := by
  have hp := (oddMode_pos k).ne'
  have hc : oddMode k * π / L ≠ 0 := div_ne_zero (mul_ne_zero hp pi_ne_zero) hL.ne'
  have h1 : ∀ s : ℝ, oddMode k * π * s / L = oddMode k * π / L * s := fun s => by ring
  have h2 : cos (oddMode k * π) = -1 := by
    have h3 : oddMode k * π = π + k * (2 * π) := by
      rw [oddMode]
      ring
    rw [h3, cos_add_nat_mul_two_pi, cos_pi]
  simp only [h1]
  rw [intervalIntegral.integral_comp_mul_left _ hc, integral_sin, mul_zero, cos_zero,
    div_mul_cancel₀ _ hL.ne', h2, smul_eq_mul]
  have := pi_ne_zero
  have := hL.ne'
  field_simp
  ring

private theorem integral_sin_mul_oddMode (hL : 0 < L) (j k : ℕ) :
    ∫ s in 0..L, sin (oddMode j * π * s / L) * sin (oddMode k * π * s / L)
      = if j = k then L / 2 else 0 := by
  have h : ∀ i : ℕ, oddMode i = ((2 * i : ℕ) : ℝ) + 1 := fun i => by
    rw [oddMode]
    push_cast
    ring
  simp only [h]
  rw [integral_sin_mul_sin hL]
  exact ite_congr (propext ⟨fun h => by omega, fun h => by rw [h]⟩) (fun _ => rfl) fun _ => rfl

/-- Term by term integration of the series against a bounded continuous function. -/
private theorem hasSum_integral_series (hτ : 0 < τ) (ht : 0 < t) (c : ℝ) (m : ℤ)
    (hm : m ≤ 2) {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ s, |g s| ≤ M) :
    HasSum (fun k => ∫ s in 0..L, modeTerm τ L sin c m k s t * g s)
      (∫ s in 0..L, (∑' k, modeTerm τ L sin c m k s t) * g s) := by
  refine hasSum_integral_of_dominated_convergence
    (fun k _ => |c| * (oddMode k ^ 2 * exp (-(oddMode k ^ 2 * (t / τ)))) * M)
    (fun k => Continuous.aestronglyMeasurable (by
      unfold modeTerm
      fun_prop))
    (fun k => ae_of_all _ fun s _ => ?_)
    (ae_of_all _ fun _ _ => (summable_bound hτ ht c).mul_right M)
    intervalIntegrable_const
    (ae_of_all _ fun s _ => ((summable_modeTerm hτ abs_sin_le_one hm ht s).hasSum).mul_right _)
  rw [norm_mul, Real.norm_eq_abs (g s)]
  have h1 := norm_modeTerm_le (L := L) (s := s) (c := c) (k := k) hτ abs_sin_le_one hm
    (le_refl t)
  exact mul_le_mul h1 (hM s) (abs_nonneg _) ((norm_nonneg _).trans h1)

/-- The integral of the series is `L ψ(t)`. -/
private theorem integral_tubeSeries (hD : 0 < D) (hL : 0 < L) (ht : 0 < t) :
    ∫ s in 0..L, tubeSeries D L s t = L * tubeSurvival (disengagementTime D L) t := by
  have hτ := disengagementTime_pos hD hL
  have h := hasSum_integral_series (g := fun _ => (1 : ℝ)) (M := 1) hτ ht (4 / π) (-1) (L := L)
    (by norm_num) continuous_const (by simp)
  simp only [mul_one, ← tubeSeries_eq] at h
  rw [← h.tsum_eq, tubeSurvival, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have h1 : (2 * (k : ℝ) + 1) = oddMode k := rfl
  unfold modeTerm
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    integral_sin_oddMode hL, zpow_neg_one, h1]
  have := pi_ne_zero
  have := (oddMode_pos k).ne'
  field_simp
  ring

/-- The integral of the square of the series. -/
private theorem integral_sq_tubeSeries (hD : 0 < D) (hL : 0 < L) (ht : 0 < t) :
    ∫ s in 0..L, tubeSeries D L s t ^ 2
      = L * tubeSurvival (disengagementTime D L) (2 * t) := by
  set τ := disengagementTime D L with hτdef
  have hτ : 0 < τ := disengagementTime_pos hD hL
  have hfun : ∀ s, tubeSeries D L s t = ∑' k, modeTerm τ L sin (4 / π) (-1) k s t :=
    fun s => tubeSeries_eq D L s t
  set M := ∑' k, |4 / π| * (oddMode k ^ 2 * exp (-(oddMode k ^ 2 * (t / τ))))
  have hM : ∀ s, |∑' k, modeTerm τ L sin (4 / π) (-1) k s t| ≤ M := fun s =>
    tsum_of_norm_bounded (summable_bound hτ ht _).hasSum fun k =>
      norm_modeTerm_le hτ abs_sin_le_one (by norm_num) le_rfl
  have hcont : Continuous fun s => ∑' k, modeTerm τ L sin (4 / π) (-1) k s t :=
    continuous_tsum (fun k => by
        unfold modeTerm
        fun_prop)
      (summable_bound hτ ht (4 / π)) fun k s =>
      norm_modeTerm_le hτ abs_sin_le_one (by norm_num) le_rfl
  have h := hasSum_integral_series (L := L) hτ ht (4 / π) (-1) (by norm_num) hcont hM
  simp only [hfun, sq]
  rw [← h.tsum_eq, tubeSurvival, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  -- the integral of one mode against the series
  have hk : ∫ s in 0..L, sin (oddMode k * π * s / L)
        * (∑' j, modeTerm τ L sin (4 / π) (-1) j s t)
      = 4 / π * (oddMode k)⁻¹ * exp (-(oddMode k ^ 2 * t / τ)) * (L / 2) := by
    have h2 := hasSum_integral_series hτ ht (4 / π) (-1) (by norm_num)
      (L := L) (g := fun s => sin (oddMode k * π * s / L)) (M := 1) (by fun_prop)
      fun s => abs_sin_le_one _
    have h3 : ∀ j, ∫ s in 0..L, modeTerm τ L sin (4 / π) (-1) j s t
          * sin (oddMode k * π * s / L)
        = if j = k then 4 / π * (oddMode k)⁻¹ * exp (-(oddMode k ^ 2 * t / τ)) * (L / 2)
          else 0 := fun j => by
      have h4 : ∀ s, modeTerm τ L sin (4 / π) (-1) j s t * sin (oddMode k * π * s / L)
          = 4 / π * (oddMode j)⁻¹ * exp (-(oddMode j ^ 2 * t / τ))
            * (sin (oddMode j * π * s / L) * sin (oddMode k * π * s / L)) := fun s => by
        rw [modeTerm, zpow_neg_one]
        ring
      simp only [h4]
      rw [intervalIntegral.integral_const_mul, integral_sin_mul_oddMode hL]
      split_ifs with hjk
      · rw [hjk]
      · rw [mul_zero]
    simp only [h3] at h2
    have h5 := h2.unique (hasSum_ite_eq k _)
    simp only [mul_comm (sin _)]
    exact h5
  have h6 : ∀ s, modeTerm τ L sin (4 / π) (-1) k s t
        * (∑' j, modeTerm τ L sin (4 / π) (-1) j s t)
      = 4 / π * (oddMode k)⁻¹ * exp (-(oddMode k ^ 2 * t / τ))
        * (sin (oddMode k * π * s / L) * ∑' j, modeTerm τ L sin (4 / π) (-1) j s t) := fun s => by
    conv_lhs => arg 1; rw [modeTerm, zpow_neg_one]
    ring
  have h1 : (2 * (k : ℝ) + 1) = oddMode k := rfl
  have h7 : exp (-(oddMode k ^ 2 * (2 * t) / τ))
      = exp (-(oddMode k ^ 2 * t / τ)) * exp (-(oddMode k ^ 2 * t / τ)) := by
    rw [← exp_add]
    ring_nf
  simp only [h6]
  rw [intervalIntegral.integral_const_mul, hk, h1, h7]
  have := pi_ne_zero
  have := (oddMode_pos k).ne'
  field_simp
  ring

/-- **The series solves the diffusion equation** with absorbing ends and takes the value `1` at
the start. -/
theorem isTubeSolution_tubeSeries (hD : 0 < D) (hL : 0 < L) :
    ∃ us ut, IsTubeSolution D L (tubeSeries D L) us ut := by
  set τ := disengagementTime D L with hτdef
  have hτ : 0 < τ := disengagementTime_pos hD hL
  have hfun : tubeSeries D L = fun s t => ∑' k, modeTerm τ L sin (4 / π) (-1) k s t :=
    funext fun s => funext fun t => tubeSeries_eq D L s t
  refine ⟨fun s t => ∑' k, modeTerm τ L cos (4 / π * (π / L)) 0 k s t,
    fun s t => ∑' k, modeTerm τ L sin (-(4 / π / τ)) 1 k s t,
    fun s _ t ht => ?_, fun t ht s _ => ?_, fun t ht s _ => ?_, ?_, ?_,
    fun t _ => ?_, fun t _ => ?_, ?_⟩
  · rw [hfun]
    exact hasDerivAt_modeSum_time hτ abs_sin_le_one (by norm_num) ht s
  · rw [hfun]
    exact hasDerivAt_modeSum_space hτ abs_sin_le_one abs_cos_le_one hasDerivAt_sin (by norm_num)
      ht s
  · have h := hasDerivAt_modeSum_space (L := L) (c := 4 / π * (π / L)) (m := 0) hτ
      abs_cos_le_one (f' := fun x => -sin x) (fun x => by rw [abs_neg]; exact abs_sin_le_one x)
      hasDerivAt_cos (by norm_num) ht s
    refine h.congr_deriv ?_
    rw [← tsum_div_const]
    refine tsum_congr fun k => ?_
    have h1 : τ = L ^ 2 / (π ^ 2 * D) := rfl
    have := pi_ne_zero
    have := hL.ne'
    have := hD.ne'
    have : modeTerm τ L sin (-(4 / π / τ)) 1 k s t / D
        = modeTerm τ L (fun x => -sin x) (4 / π * (π / L) * (π / L)) (0 + 1) k s t := by
      unfold modeTerm
      rw [h1, zero_add]
      field_simp
    exact this.symm
  · rw [hfun]
    exact (continuousOn_modeSum hτ continuous_sin abs_sin_le_one (by norm_num)).mono
      (prod_mono (subset_univ _) Subset.rfl)
  · exact (continuousOn_modeSum hτ continuous_sin abs_sin_le_one (by norm_num)).mono
      (prod_mono (subset_univ _) Subset.rfl)
  · exact (tsum_congr fun k => by rw [mul_zero, zero_div, sin_zero, mul_zero, zero_mul]).trans
      tsum_zero
  · refine (tsum_congr fun k => ?_).trans tsum_zero
    have h1 : (2 * (k : ℝ) + 1) * π * L / L = oddMode k * π := by
      rw [oddMode]
      field_simp
    rw [h1, sin_oddMode_pi, mul_zero, zero_mul]
  · have hlim : Tendsto (fun t => L * tubeSurvival τ (2 * t) - 2 * (L * tubeSurvival τ t) + L)
        (𝓝[>] 0) (𝓝 (L * 1 - 2 * (L * 1) + L)) := by
      have h1 : Tendsto (tubeSurvival τ) (𝓝[>] 0) (𝓝 1) := by
        have h := (continuousOn_tubeSurvival hτ 0 self_mem_Ici).mono Ioi_subset_Ici_self
        rwa [ContinuousWithinAt, tubeSurvival_zero] at h
      have h2 : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi 0))
          rwa [mul_zero] at this
        · exact eventually_nhdsWithin_of_forall fun t ht => mul_pos two_pos ht
      exact (((h1.comp h2).const_mul L).sub ((h1.const_mul L).const_mul 2)).add_const L
    rw [show L * 1 - 2 * (L * 1) + L = 0 by ring] at hlim
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_)
    have hc : Continuous fun s => tubeSeries D L s t := by
      simp only [tubeSeries_eq]
      exact continuous_tsum (fun k => by
          unfold modeTerm
          fun_prop)
        (summable_bound hτ ht (4 / π)) fun k s =>
        norm_modeTerm_le hτ abs_sin_le_one (by norm_num) le_rfl
    have h1 : ∀ s, (tubeSeries D L s t - 1) ^ 2
        = tubeSeries D L s t ^ 2 - 2 * tubeSeries D L s t + 1 := fun s => by ring
    have i1 : IntervalIntegrable (fun s => tubeSeries D L s t ^ 2) volume 0 L :=
      (hc.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => 2 * tubeSeries D L s t) volume 0 L :=
      (continuous_const.mul hc).intervalIntegrable _ _
    simp only [h1]
    rw [intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
      intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      integral_sq_tubeSeries hD hL ht, integral_tubeSeries hD hL ht,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-! ### Uniqueness -/

private theorem IsTubeSolution.continuousOn_slice {v : ℝ → ℝ → ℝ}
    (h : ContinuousOn (Function.uncurry v) (Icc 0 L ×ˢ Ioi 0)) (ht : 0 < t) :
    ContinuousOn (fun s => v s t) (Icc 0 L) :=
  h.comp (continuousOn_id.prodMk continuousOn_const) fun _ hs => ⟨hs, ht⟩

/-- **The solution is unique**: `∫ (u - v)² ds` cannot increase, and it vanishes at the start. -/
theorem IsTubeSolution.eq_tubeSeries (h : IsTubeSolution D L u us ut) (hD : 0 < D) (hL : 0 < L)
    (ht : 0 < t) (hs : s ∈ Icc 0 L) : u s t = tubeSeries D L s t := by
  obtain ⟨vs, vt, h'⟩ := isTubeSolution_tubeSeries hD hL
  set v := tubeSeries D L
  set w : ℝ → ℝ → ℝ := fun s t => u s t - v s t with hw
  set wt : ℝ → ℝ → ℝ := fun s t => ut s t - vt s t with hwt
  have hwc : ContinuousOn (Function.uncurry w) (Icc 0 L ×ˢ Ioi 0) :=
    h.continuousOn.sub h'.continuousOn
  have hwtc : ContinuousOn (Function.uncurry wt) (Icc 0 L ×ˢ Ioi 0) :=
    h.continuousOn_time.sub h'.continuousOn_time
  set E : ℝ → ℝ := fun t => ∫ s in 0..L, w s t ^ 2 with hE
  have hsq : ∀ t, 0 < t → IntervalIntegrable (fun s => w s t ^ 2) volume 0 L := fun t ht =>
    ((IsTubeSolution.continuousOn_slice hwc ht).pow 2).intervalIntegrable_of_Icc hL.le
  have huIoc : uIoc 0 L ⊆ Icc 0 L := by
    rw [uIoc_of_le hL.le]
    exact Ioc_subset_Icc_self
  -- the derivative of the energy
  have hEd : ∀ t0, 0 < t0 → HasDerivAt E (∫ s in 0..L, 2 * w s t0 * wt s t0) t0 := by
    intro t0 ht0
    have hsub : Icc 0 L ×ˢ Icc (t0 / 2) (t0 + 1) ⊆ Icc 0 L ×ˢ Ioi (0 : ℝ) :=
      prod_mono Subset.rfl fun y hy => (half_pos ht0).trans_le hy.1
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (((continuousOn_const.mul (hwc.mono hsub)).mul (hwtc.mono hsub)) :
        ContinuousOn (fun z : ℝ × ℝ => 2 * w z.1 z.2 * wt z.1 z.2)
          (Icc 0 L ×ˢ Icc (t0 / 2) (t0 + 1)))
    have hnhds : Ioo (t0 / 2) (t0 + 1) ∈ 𝓝 t0 :=
      Ioo_mem_nhds (half_lt_self ht0) (lt_add_one t0)
    have hmeas : ∀ y, 0 < y → AEStronglyMeasurable (fun s => w s y ^ 2)
        (volume.restrict (uIoc 0 L)) := fun y hy =>
      (((IsTubeSolution.continuousOn_slice hwc hy).pow 2).mono huIoc).aestronglyMeasurable
        measurableSet_uIoc
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y s => w s y ^ 2) (F' := fun y s => 2 * w s y * wt s y) (bound := fun _ => B)
      hnhds ?_ (hsq t0 ht0) ?_ ?_ intervalIntegrable_const ?_).2
    · filter_upwards [isOpen_Ioi.mem_nhds ht0] with y hy using hmeas y hy
    · exact ((((continuousOn_const.mul (IsTubeSolution.continuousOn_slice hwc ht0)).mul
        (IsTubeSolution.continuousOn_slice hwtc ht0)).mono huIoc).aestronglyMeasurable
        measurableSet_uIoc)
    · exact ae_of_all _ fun s hs y hy => hB (s, y) ⟨huIoc hs, Ioo_subset_Icc_self hy⟩
    · refine ae_of_all _ fun s hs y hy => ?_
      have hy0 : 0 < y := (half_pos ht0).trans hy.1
      refine (((h.hasDerivAt_time s (huIoc hs) y hy0).sub
        (h'.hasDerivAt_time s (huIoc hs) y hy0)).fun_pow 2).congr_deriv ?_
      simp only [hw, hwt, Pi.sub_apply]
      push_cast
      ring
  -- the energy cannot increase
  have hneg : ∀ t0, 0 < t0 → ∫ s in 0..L, 2 * w s t0 * wt s t0 ≤ 0 := by
    intro t0 ht0
    set ws : ℝ → ℝ := fun s => us s t0 - vs s t0 with hws
    have hIcc : uIcc 0 L = Icc 0 L := uIcc_of_le hL.le
    have hd1 : ∀ s ∈ uIcc 0 L, HasDerivAt (fun s => w s t0) (ws s) s := fun s hs => by
      rw [hIcc] at hs
      exact (h.hasDerivAt_space t0 ht0 s hs).sub (h'.hasDerivAt_space t0 ht0 s hs)
    have hd2 : ∀ s ∈ uIcc 0 L, HasDerivAt ws (wt s t0 / D) s := fun s hs => by
      rw [hIcc] at hs
      refine ((h.equation t0 ht0 s hs).sub (h'.equation t0 ht0 s hs)).congr_deriv ?_
      simp only [hwt]
      ring
    have hwsc : ContinuousOn ws (uIcc 0 L) := fun s hs =>
      (hd2 s hs).continuousAt.continuousWithinAt
    have hwtD : IntervalIntegrable (fun s => wt s t0 / D) volume 0 L :=
      ((IsTubeSolution.continuousOn_slice hwtc ht0).div_const D).intervalIntegrable_of_Icc hL.le
    have hparts := integral_mul_deriv_eq_deriv_mul hd1 hd2 hwsc.intervalIntegrable hwtD
    have h0 : w 0 t0 = 0 := by rw [hw]; simp only [h.left t0 ht0, h'.left t0 ht0, sub_self]
    have hL0 : w L t0 = 0 := by rw [hw]; simp only [h.right t0 ht0, h'.right t0 ht0, sub_self]
    rw [h0, hL0, zero_mul, zero_mul, sub_zero, zero_sub] at hparts
    have h1 : ∫ s in 0..L, 2 * w s t0 * wt s t0
        = 2 * D * ∫ s in 0..L, w s t0 * (wt s t0 / D) := by
      rw [← intervalIntegral.integral_const_mul]
      refine integral_congr fun s _ => ?_
      have := hD.ne'
      field_simp
    have h2 : 0 ≤ ∫ s in 0..L, ws s * ws s :=
      intervalIntegral.integral_nonneg hL.le fun s _ => mul_self_nonneg _
    rw [h1, hparts]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (neg_nonpos.2 h2)
  have hanti : AntitoneOn E (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => ∫ s in 0..L, 2 * w s t * wt s t)
      (convex_Ioi 0) (fun y hy => (hEd y hy).continuousAt.continuousWithinAt) (fun y hy => ?_)
      fun y hy => ?_
    · rw [interior_Ioi] at hy
      exact (hEd y hy).hasDerivWithinAt
    · rw [interior_Ioi] at hy
      exact hneg y hy
  -- it vanishes at the start
  have hE0 : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have hlim := (h.initial.const_mul 2).add (h'.initial.const_mul 2)
    rw [mul_zero, add_zero] at hlim
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun y _ =>
      intervalIntegral.integral_nonneg hL.le fun s _ => sq_nonneg _)
      (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) => ?_) hlim
    have i1 : IntervalIntegrable (fun s => (u s y - 1) ^ 2) volume 0 L :=
      (((IsTubeSolution.continuousOn_slice h.continuousOn hy).sub
        continuousOn_const).pow 2).intervalIntegrable_of_Icc hL.le
    have i2 : IntervalIntegrable (fun s => (v s y - 1) ^ 2) volume 0 L :=
      (((IsTubeSolution.continuousOn_slice h'.continuousOn hy).sub
        continuousOn_const).pow 2).intervalIntegrable_of_Icc hL.le
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i1.const_mul 2) (i2.const_mul 2)]
    refine integral_mono_on hL.le (hsq y hy) ((i1.const_mul 2).add (i2.const_mul 2))
      fun s _ => ?_
    simp only [hw]
    nlinarith [sq_nonneg (u s y - 1 + (v s y - 1))]
  have hEt : E t = 0 := by
    refine le_antisymm (ge_of_tendsto hE0 ?_)
      (intervalIntegral.integral_nonneg hL.le fun s _ => sq_nonneg _)
    filter_upwards [Ioo_mem_nhdsGT ht] with y hy
    exact hanti hy.1 ht hy.2.le
  by_contra hne
  have hpos : 0 < E t :=
    integral_pos hL ((IsTubeSolution.continuousOn_slice hwc ht).pow 2)
      (fun _ _ => sq_nonneg _) ⟨s, hs, sq_pos_of_ne_zero (sub_ne_zero.2 hne)⟩
  exact hpos.ne' hEt

/-- **The surviving part of the tube** is `ψ(t) = (1/L) ∫₀^L ψ(s, t) ds
= (8/π²) ∑_{p odd} p^{-2} e^{-p² t/τ_d}`. -/
theorem IsTubeSolution.average_eq (h : IsTubeSolution D L u us ut) (hD : 0 < D) (hL : 0 < L)
    (ht : 0 < t) :
    (∫ s in 0..L, u s t) / L = tubeSurvival (disengagementTime D L) t := by
  have h1 : ∫ s in 0..L, u s t = ∫ s in 0..L, tubeSeries D L s t :=
    integral_congr fun s hs => h.eq_tubeSeries hD hL ht (by rwa [uIcc_of_le hL.le] at hs)
  rw [h1, integral_tubeSeries hD hL ht, mul_div_cancel_left₀ _ hL.ne']

end PhysicsMath.SoftMatter.PolymerDynamics

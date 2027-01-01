module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.CondensedMatter.PeierlsInstability.LongChain

/-!
# The equation of the distortion and its size for a stiff lattice

A minimizer `(x, δ)` of the energy per site of a long chain (`LongChain.lean`) satisfies

`κ = (1/π) ∫_0^π 2 sin² k / √(x² cos² k + δ² sin² k) dk`,

has `x ≥ b` and `|δ| ≤ x`, and the distortion is exponentially small in the stiffness:
`|δ| ≤ 2x e^{-κx/6}`. The band gap is `4 |δ|`.

## Physical assumptions
Those of `PeierlsInstability/Ring.lean`; `κ, b > 0`.

## Main results
- `gap_equation`
- `le_and_abs_le_of_isLongMinimizer`
- `abs_le_exp_of_isLongMinimizer`

## Not covered
The sharp asymptotics `δ ≈ (4x/e) e^{-πκx/4}`, the uniqueness of `|δ|`, the energies of
excitations (solitons).

## References
- T. Kennedy, E. H. Lieb, *Proof of the Peierls instability in one dimension*, Phys. Rev. Lett.
  **59**, 1309 (1987)
- W. P. Su, J. R. Schrieffer, A. J. Heeger, *Solitons in polyacetylene*, Phys. Rev. Lett. **42**,
  1698 (1979)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.PeierlsInstability

open Filter MeasureTheory intervalIntegral Set
open PhysicsMath.Mathematics
open scoped Real Topology

private theorem sq_bandEnergy (x δ k : ℝ) :
    bandEnergy x δ k ^ 2 = x ^ 2 * Real.cos k ^ 2 + δ ^ 2 * Real.sin k ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem abs_mul_sin_le (x δ k : ℝ) : |δ * Real.sin k| ≤ bandEnergy x δ k := by
  refine abs_le_of_sq_le_sq ?_ (bandEnergy_nonneg _ _ _)
  rw [sq_bandEnergy, mul_pow]
  exact le_add_of_nonneg_left (by positivity)

/-- The integrand `sin² k / √(x² cos² k + δ² sin² k)` of the gap equation is bounded. -/
private theorem sin_sq_div_bandEnergy_le (x k : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    Real.sin k ^ 2 / bandEnergy x δ k ≤ |Real.sin k| / |δ| := by
  rcases eq_or_ne (Real.sin k) 0 with h | h
  · simp [h]
  have h0 : 0 < |δ * Real.sin k| := abs_pos.2 (mul_ne_zero hδ h)
  have e : |Real.sin k| / |δ| = Real.sin k ^ 2 / |δ * Real.sin k| := by
    have hD : |δ| ≠ 0 := (abs_pos.2 hδ).ne'
    have hS : |Real.sin k| ≠ 0 := (abs_pos.2 h).ne'
    rw [abs_mul, ← sq_abs (Real.sin k)]
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_left (sq_nonneg _) h0 (abs_mul_sin_le x δ k)

theorem intervalIntegrable_sin_sq_div_bandEnergy (x : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (a b : ℝ) :
    IntervalIntegrable (fun k => Real.sin k ^ 2 / bandEnergy x δ k) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => 1 / |δ|) intervalIntegrable_const ?_ ?_
  · exact ((Real.continuous_sin.pow 2).measurable.div
      (continuous_bandEnergy_momentum x δ).measurable).aestronglyMeasurable
  · refine ae_of_all _ fun k => ?_
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (bandEnergy_nonneg _ _ _))]
    exact (sin_sq_div_bandEnergy_le x k hδ).trans
      (div_le_div_of_nonneg_right (Real.abs_sin_le_one k) (abs_nonneg _))

private theorem hasDerivAt_bandEnergy (x k : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    HasDerivAt (fun d => bandEnergy x d k) (δ * Real.sin k ^ 2 / bandEnergy x δ k) δ := by
  by_cases h : x ^ 2 * Real.cos k ^ 2 + δ ^ 2 * Real.sin k ^ 2 = 0
  · have hs : Real.sin k = 0 := by
      have h1 := ((add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h).2
      exact (pow_eq_zero_iff two_ne_zero).1
        ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 hδ))
    have hc : (fun d => bandEnergy x d k) = fun _ => bandEnergy x δ k := by
      funext d
      simp only [bandEnergy, hs, zero_pow two_ne_zero, mul_zero]
    rw [hc, hs, zero_pow two_ne_zero, mul_zero, zero_div]
    exact hasDerivAt_const _ _
  · have h1 : HasDerivAt (fun d => x ^ 2 * Real.cos k ^ 2 + d ^ 2 * Real.sin k ^ 2)
        (2 * δ * Real.sin k ^ 2) δ := by
      have := ((hasDerivAt_pow 2 δ).mul_const (Real.sin k ^ 2)).const_add
        (x ^ 2 * Real.cos k ^ 2)
      simpa using this
    have h2 := h1.sqrt h
    have e : 2 * δ * Real.sin k ^ 2 / (2 * √(x ^ 2 * Real.cos k ^ 2 + δ ^ 2 * Real.sin k ^ 2))
        = δ * Real.sin k ^ 2 / bandEnergy x δ k := by
      rw [bandEnergy, mul_assoc, mul_div_mul_left _ _ two_ne_zero]
    rwa [e] at h2

/-- The derivative of the mean of the levels with respect to the distortion. -/
theorem hasDerivAt_bandMean_distortion (x : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    HasDerivAt (fun d => bandMean x d)
      (2 * δ * (∫ k in (0 : ℝ)..π, Real.sin k ^ 2 / bandEnergy x δ k) / π) δ := by
  have hmeas : ∀ d, AEStronglyMeasurable (fun k => 2 * bandEnergy x d k)
      (volume.restrict (uIoc 0 π)) := fun d =>
    (continuous_const.mul (continuous_bandEnergy_momentum x d)).aestronglyMeasurable
  have h := (hasDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (μ := volume) (a := (0 : ℝ))
    (b := π) (F := fun d k => 2 * bandEnergy x d k)
    (F' := fun k => 2 * (δ * Real.sin k ^ 2 / bandEnergy x δ k)) (x₀ := δ) (s := univ)
    (bound := fun _ => 2) univ_mem (Eventually.of_forall hmeas)
    (intervalIntegrable_two_mul_bandEnergy _ _ _ _) ?_ ?_ intervalIntegrable_const ?_).2
  · have e : ∫ k in (0 : ℝ)..π, 2 * (δ * Real.sin k ^ 2 / bandEnergy x δ k)
        = 2 * δ * ∫ k in (0 : ℝ)..π, Real.sin k ^ 2 / bandEnergy x δ k := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_congr fun k _ => by ring
    rw [e] at h
    exact h.div_const π
  · refine ((measurable_const.mul ((measurable_const.mul (Real.continuous_sin.measurable.pow_const
      2)).div (continuous_bandEnergy_momentum x δ).measurable))).aestronglyMeasurable
  · refine ae_of_all _ fun k _ => (LipschitzWith.of_dist_le_mul fun a b => ?_).lipschitzOnWith
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_two, Real.coe_nnabs, abs_two]
    refine mul_le_mul_of_nonneg_left ((abs_bandEnergy_sub_le _ _ _ _ _).trans ?_) two_pos.le
    rw [sub_self, abs_zero, zero_mul, zero_add]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one k)
  · exact ae_of_all _ fun k _ => (hasDerivAt_bandEnergy x k hδ).const_mul 2

variable {κ b x δ : ℝ}

/-- **The equation of the distortion**: at a minimum of the energy per site
`κ = (1/π) ∫_0^π 2 sin² k / √(x² cos² k + δ² sin² k) dk`. -/
theorem gap_equation (h : IsLongMinimizer κ b x δ) :
    κ = (∫ k in (0 : ℝ)..π, 2 * Real.sin k ^ 2 / bandEnergy x δ k) / π := by
  have hδ := ne_zero_of_isLongMinimizer h
  have hd : HasDerivAt (fun d => longEnergy κ b x d)
      (κ * δ - 2 * δ * (∫ k in (0 : ℝ)..π, Real.sin k ^ 2 / bandEnergy x δ k) / π) δ := by
    have h1 := (((hasDerivAt_pow 2 δ).const_add ((x - b) ^ 2)).const_mul (κ / 2)).sub
      (hasDerivAt_bandMean_distortion x hδ)
    have e : κ / 2 * ((2 : ℕ) * δ ^ (2 - 1)) = κ * δ := by
      push_cast
      ring
    rwa [e] at h1
  have hmin : IsLocalMin (fun d => longEnergy κ b x d) δ := Eventually.of_forall fun d => h x d
  have h0 := hmin.hasDerivAt_eq_zero hd
  have e : ∫ k in (0 : ℝ)..π, 2 * Real.sin k ^ 2 / bandEnergy x δ k
      = 2 * ∫ k in (0 : ℝ)..π, Real.sin k ^ 2 / bandEnergy x δ k := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_congr fun k _ => by ring
  have h1 : δ * (κ - 2 * (∫ k in (0 : ℝ)..π, Real.sin k ^ 2 / bandEnergy x δ k) / π) = 0 := by
    refine Eq.trans ?_ h0
    ring
  rw [e]
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hδ)

/-! ### The size of the distortion -/

/-- The distorted and the mean hopping can be exchanged in the electronic energy: the momenta are
shifted by `π/2`. -/
theorem bandMean_comm (x δ : ℝ) : bandMean x δ = bandMean δ x := by
  have h : ∀ k, bandEnergy x δ (k + π / 2) = bandEnergy δ x k := fun k => by
    rw [bandEnergy, bandEnergy, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_sq,
      add_comm]
  have hper : Function.Periodic (fun k => 2 * bandEnergy x δ k) π := fun k => by
    simp only [bandEnergy_add_pi]
  have h1 := hper.intervalIntegral_add_eq (π / 2) 0
  rw [zero_add] at h1
  rw [bandMean, bandMean, ← h1]
  congr 1
  simp only [← h]
  rw [integral_comp_add_right (fun k => 2 * bandEnergy x δ k), zero_add, add_comm π]

/-- A minimizer has `x ≥ b` and `|δ| ≤ x`: the mean hopping grows, and it exceeds the
distortion. -/
theorem le_and_abs_le_of_isLongMinimizer (hκ : 0 < κ) (hb : 0 < b)
    (h : IsLongMinimizer κ b x δ) : b ≤ x ∧ |δ| ≤ x := by
  -- exchanging `x` and `|δ|` changes only the elastic energy
  have hδx : |δ| ≤ x := by
    have h1 := h |δ| x
    have h2 : bandMean |δ| x = bandMean x δ := by
      rw [bandMean_comm x δ, ← bandMean_abs δ x, ← bandMean_abs |δ| x, abs_abs]
    rw [longEnergy, longEnergy, h2] at h1
    have h3 : 0 ≤ κ * b * (x - |δ|) := by
      have e : κ / 2 * ((|δ| - b) ^ 2 + x ^ 2) - κ / 2 * ((x - b) ^ 2 + δ ^ 2)
          = κ * b * (x - |δ|) := by
        rw [← sq_abs δ]
        ring
      linarith
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h3 (mul_pos hκ hb))
  refine ⟨?_, hδx⟩
  by_contra hxb
  rw [not_le] at hxb
  have hx0 : 0 ≤ x := (abs_nonneg _).trans hδx
  have hmono : bandMean x δ ≤ bandMean b δ := by
    refine div_le_div_of_nonneg_right (integral_mono_on Real.pi_pos.le
      (intervalIntegrable_two_mul_bandEnergy _ _ _ _)
      (intervalIntegrable_two_mul_bandEnergy _ _ _ _) fun k _ =>
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) two_pos.le) Real.pi_pos.le
    exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hxb.le 2)
      (sq_nonneg _)) le_rfl
  have h1 := h b δ
  rw [longEnergy, longEnergy, sub_self, zero_pow two_ne_zero, zero_add] at h1
  have h2 : 0 < κ / 2 * (x - b) ^ 2 :=
    mul_pos (half_pos hκ) (pow_two_pos_of_ne_zero (sub_ne_zero.2 hxb.ne))
  linarith

/-- A bound of the integrand of the gap equation near `k = π/2`, at the distance `u` from it. -/
private theorem sin_sq_div_bandEnergy_le_near {X D u : ℝ} (hD : 0 < D) (hDX : D ≤ X / 2)
    (hu : u ∈ Icc (0 : ℝ) (π / 2)) :
    Real.sin (π / 2 - u) ^ 2 / bandEnergy X D (π / 2 - u) ≤ √2 * (X / π * u + D)⁻¹ := by
  have hX : 0 < X := by linarith
  have hc : Real.cos (π / 2 - u) = Real.sin u := Real.cos_pi_div_two_sub u
  have hs : Real.sin (π / 2 - u) = Real.cos u := Real.sin_pi_div_two_sub u
  have hsin : 2 / π * u ≤ Real.sin u := Real.mul_le_sin hu.1 hu.2
  have h2u : 0 ≤ 2 / π * u := mul_nonneg (by positivity) hu.1
  have hden : 0 < X / π * u + D := by
    have := mul_nonneg (div_nonneg hX.le Real.pi_pos.le) hu.1
    linarith
  set A := bandEnergy X D (π / 2 - u) with hA
  have hA0 : 0 ≤ A := bandEnergy_nonneg _ _ _
  have hA2 : A ^ 2 = D ^ 2 + (X ^ 2 - D ^ 2) * Real.sin u ^ 2 := by
    rw [hA, sq_bandEnergy, hc, hs]
    linear_combination (D ^ 2) * Real.sin_sq_add_cos_sq u
  have hlow : (X / π * u + D) ^ 2 ≤ 2 * A ^ 2 := by
    have h1 : X / π * u ≤ X / 2 * Real.sin u := by
      have h := mul_le_mul_of_nonneg_left hsin (half_pos hX).le
      have e : X / 2 * (2 / π * u) = X / π * u := by ring
      linarith
    have h2 : 0 ≤ X / π * u := mul_nonneg (div_nonneg hX.le Real.pi_pos.le) hu.1
    have h3 := pow_le_pow_left₀ h2 h1 2
    have hXD : D ^ 2 ≤ X ^ 2 / 4 := by
      have h := pow_le_pow_left₀ hD.le hDX 2
      have e : (X / 2) ^ 2 = X ^ 2 / 4 := by ring
      linarith
    have h4 : X ^ 2 / 2 * Real.sin u ^ 2 ≤ (X ^ 2 - D ^ 2) * Real.sin u ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg X]) (sq_nonneg _)
    rw [hA2]
    have h5 := sq_nonneg (X / π * u - D)
    have e1 : (X / 2 * Real.sin u) ^ 2 = X ^ 2 / 2 * Real.sin u ^ 2 / 2 := by ring
    have e2 : (X / π * u + D) ^ 2 + (X / π * u - D) ^ 2
        = 2 * ((X / π * u) ^ 2 + D ^ 2) := by ring
    have h6 := mul_nonneg (sq_nonneg X) (sq_nonneg (Real.sin u))
    linarith
  have hAlow : X / π * u + D ≤ √2 * A := by
    refine (sq_le_sq₀ hden.le (mul_nonneg (Real.sqrt_nonneg _) hA0)).1 ?_
    rw [mul_pow, Real.sq_sqrt two_pos.le]
    exact hlow
  have hApos : 0 < A := by
    by_contra h
    have h0 : A = 0 := le_antisymm (not_lt.1 h) hA0
    rw [h0, mul_zero] at hAlow
    linarith
  have h1 : Real.sin (π / 2 - u) ^ 2 / A ≤ 1 / A :=
    div_le_div_of_nonneg_right (Real.sin_sq_le_one _) hA0
  refine h1.trans ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ hApos hden, one_mul]
  exact hAlow
/-- The integral of the gap equation is at most logarithmic in the distortion. -/
private theorem integral_le_log {X D : ℝ} (hD : 0 < D) (hDX : D ≤ X / 2) :
    ∫ k in (0 : ℝ)..π, Real.sin k ^ 2 / bandEnergy X D k
      ≤ 2 * (√2 * π / X * Real.log (X / D)) := by
  have hX : 0 < X := by linarith
  set f := fun k => Real.sin k ^ 2 / bandEnergy X D k with hf
  have hfi : ∀ a c : ℝ, IntervalIntegrable f volume a c := fun a c =>
    intervalIntegrable_sin_sq_div_bandEnergy X hD.ne' a c
  -- the two halves are mirror images
  have hsym : ∫ k in (π / 2)..π, f k = ∫ k in (0 : ℝ)..π / 2, f k := by
    have e : ∀ k, f (π - k) = f k := fun k => by
      simp only [hf, bandEnergy, Real.sin_pi_sub, Real.cos_pi_sub, neg_sq]
    have h := integral_comp_sub_left (a := (0 : ℝ)) (b := π / 2) f π
    simp only [e, sub_zero, sub_half] at h
    exact h.symm
  have hsplit : ∫ k in (0 : ℝ)..π, f k = 2 * ∫ k in (0 : ℝ)..π / 2, f k := by
    rw [← integral_add_adjacent_intervals (hfi 0 (π / 2)) (hfi _ _), hsym, two_mul]
  -- near `π/2`, with `u = π/2 - k`
  set g := fun u => √2 * (X / π * u + D)⁻¹ with hg
  have hle : ∀ u ∈ Icc (0 : ℝ) (π / 2), f (π / 2 - u) ≤ g u := fun u hu =>
    sin_sq_div_bandEnergy_le_near hD hDX hu
  have hgi : IntervalIntegrable g volume 0 (π / 2) := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.mul
      (ContinuousOn.inv₀ (by fun_prop) fun u hu => ?_))
    rw [uIcc_of_le (by positivity)] at hu
    have := mul_nonneg (div_nonneg hX.le Real.pi_pos.le) hu.1
    exact (by linarith : 0 < X / π * u + D).ne'
  have hhalf : ∫ k in (0 : ℝ)..π / 2, f k ≤ ∫ u in (0 : ℝ)..π / 2, g u := by
    have h := integral_comp_sub_left (a := (0 : ℝ)) (b := π / 2) f (π / 2)
    rw [sub_self, sub_zero] at h
    rw [← h]
    refine integral_mono_on (by positivity) ?_ hgi hle
    have h' := (hfi (π / 2 - 0) (π / 2 - π / 2)).comp_sub_left (π / 2)
    simpa only [sub_sub_cancel] using h'
  have hlog : ∫ u in (0 : ℝ)..π / 2, g u = √2 * π / X * Real.log ((X / 2 + D) / D) := by
    have e : X / π * (π / 2) = X / 2 := by
      field_simp
    rw [hg, intervalIntegral.integral_const_mul,
      integral_comp_mul_add (fun t => t⁻¹) (div_ne_zero hX.ne' Real.pi_ne_zero) D, mul_zero,
      zero_add, e, integral_inv_of_pos hD (by positivity), smul_eq_mul, inv_div]
    ring
  have hmono : Real.log ((X / 2 + D) / D) ≤ Real.log (X / D) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hD.le)
  rw [hsplit]
  refine mul_le_mul_of_nonneg_left (hhalf.trans ?_) two_pos.le
  rw [hlog]
  exact mul_le_mul_of_nonneg_left hmono (by positivity)

/-- **The distortion of a stiff lattice is exponentially small**: `|δ| ≤ 2x e^{-κx/6}`. -/
theorem abs_le_exp_of_isLongMinimizer (hκ : 0 < κ) (hb : 0 < b) (h : IsLongMinimizer κ b x δ) :
    |δ| ≤ 2 * x * Real.exp (-(κ * x / 6)) := by
  have hδ := ne_zero_of_isLongMinimizer h
  obtain ⟨hbx, hδx⟩ := le_and_abs_le_of_isLongMinimizer hκ hb h
  have hx : 0 < x := hb.trans_le hbx
  have hD : 0 < |δ| := abs_pos.2 hδ
  -- the equation of the minimum, with `|δ|`
  have heq : κ * π = 2 * ∫ k in (0 : ℝ)..π, Real.sin k ^ 2 / bandEnergy x |δ| k := by
    have e : ∫ k in (0 : ℝ)..π, 2 * Real.sin k ^ 2 / bandEnergy x δ k
        = 2 * ∫ k in (0 : ℝ)..π, Real.sin k ^ 2 / bandEnergy x |δ| k := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_congr fun k _ => by
        simp only [bandEnergy, sq_abs, mul_div_assoc]
    rw [← e]
    exact (eq_div_iff Real.pi_ne_zero).1 (gap_equation h)
  have hexp : 0 < Real.exp (κ * x / 6) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hexp]
  rcases le_or_gt |δ| (x / 2) with hsmall | hlarge
  · have h1 := integral_le_log hD hsmall
    have hlog0 : 0 ≤ Real.log (x / |δ|) :=
      Real.log_nonneg ((one_le_div hD).2 (by linarith))
    have h2 : κ * x ≤ 4 * √2 * Real.log (x / |δ|) := by
      have h3 : κ * π ≤ 4 * √2 * Real.log (x / |δ|) * π / x := by
        have e : 2 * (2 * (√2 * π / x * Real.log (x / |δ|)))
            = 4 * √2 * Real.log (x / |δ|) * π / x := by ring
        linarith
      rw [le_div_iff₀ hx] at h3
      refine le_of_mul_le_mul_right ?_ Real.pi_pos
      linarith
    have h3 : κ * x / 6 ≤ Real.log (x / |δ|) := by
      have h4 : √2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
      have h5 := mul_le_mul_of_nonneg_right h4 hlog0
      linarith
    have h4 := Real.exp_le_exp.2 h3
    rw [Real.exp_log (div_pos hx hD), le_div_iff₀ hD] at h4
    linarith
  · -- the distortion is comparable to `x`, so that `κ x` is bounded
    have h1 : ∫ k in (0 : ℝ)..π, Real.sin k ^ 2 / bandEnergy x |δ| k ≤ 2 / |δ| := by
      have h2 : ∫ k in (0 : ℝ)..π, |Real.sin k| / |δ| = 2 / |δ| := by
        rw [intervalIntegral.integral_div, integral_abs_sin]
      rw [← h2]
      refine integral_mono_on Real.pi_pos.le
        (intervalIntegrable_sin_sq_div_bandEnergy x hD.ne' _ _)
        ((Real.continuous_sin.abs.div_const _).intervalIntegrable _ _) fun k _ => ?_
      simpa only [abs_abs] using sin_sq_div_bandEnergy_le x k hD.ne'
    have h2 : κ * |δ| ≤ 4 / 3 := by
      have h3 : κ * π ≤ 4 / |δ| := by
        have e : 2 * (2 / |δ|) = 4 / |δ| := by ring
        linarith
      rw [le_div_iff₀ hD] at h3
      have h4 := mul_le_mul_of_nonneg_left Real.pi_gt_three.le (mul_nonneg hκ.le hD.le)
      linarith
    have h3 : κ * x / 6 ≤ Real.log 2 := by
      have h4 := mul_le_mul_of_nonneg_left (by linarith : x ≤ 2 * |δ|) hκ.le
      have := Real.log_two_gt_d9
      linarith
    have h4 := Real.exp_le_exp.2 h3
    rw [Real.exp_log two_pos] at h4
    have := mul_le_mul hδx h4 hexp.le hx.le
    linarith

end PhysicsMath.CondensedMatter.PeierlsInstability

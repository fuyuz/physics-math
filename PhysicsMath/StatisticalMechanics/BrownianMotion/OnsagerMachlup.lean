module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Onsager–Machlup action of a gradient system

A particle with strong friction `γ` in a potential `V` at the temperature `T` follows
`γ x' = -∇V(x)` plus a random force. Onsager and Machlup assign to a path `x` the action

`S[x] = ∫₀^τ |γ x' + ∇V(x)|² / (4 γ T) dt`,

so that paths are weighted with `e^{-S[x]}`. For every path `C¹` in time

`S[x] = S[reversed x] + (V(x τ) - V(x 0)) / T`.

Hence a climb from `x 0` to `x τ` costs at least `(V(x τ) - V(x 0)) / T`, with equality exactly for
`γ x' = +∇V(x)`: **the most probable way up is the time-reversed relaxation**. The identity is
detailed balance on the level of paths:
`e^{-V(x 0)/T} e^{-S[x]} = e^{-V(x τ)/T} e^{-S[reversed x]}`.

The states are the points of a real Hilbert space, such as `EuclideanSpace ℝ (Fin d)`.

## Physical assumptions
None is made here: `omAction` is a definition, and the results are theorems of analysis. That it
governs the probability of paths is the content of `OnsagerMachlupDiscretization.lean`, for the
discretized equation of motion with Gaussian noise.

Not covered: a probability measure on paths, its most probable tubes (which carry a further term
`∫ Δ V`, absent in the weight of the discretized equation used here), forces that are not gradients,
noise that depends on the position, and paths that are not `C¹`.

## Main definitions
- `IsC1Path τ x v`: `x` is a path on `[0, τ]` with the continuous velocity `v`
- `omAction γ T V τ x v`: the action

## Main results
- `omAction_eq_reverse_add`: **`S[x] = S[reversed x] + ΔV / T`**
- `le_omAction`, `omAction_eq_iff`: `S[x] ≥ ΔV / T`, with equality exactly for `γ x' = ∇V(x)`
- `omAction_eq_zero_iff`: `S[x] = 0` exactly for the solutions of `γ x' = -∇V(x)`
- `exp_mul_exp_omAction`: detailed balance for paths
- `isLeast_omAction_harmonic`: in the potential `k |x|²/2` the smallest action from `0` to `a` in
  the time `τ` is `V(a) / (T (1 - e^{-2kτ/γ}))`
- `isGLB_omAction_harmonic`: over all times the infimum is `V(a) / T`, the exponent of the
  Boltzmann factor

## References
- L. Onsager, S. Machlup, *Fluctuations and irreversible processes*, Phys. Rev. **91**, 1505 (1953)
-/

@[expose] public section

open Real Set MeasureTheory Filter intervalIntegral
open scoped Topology InnerProductSpace

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `x` is a path on `[0, τ]` that is `C¹`, with the velocity `v`. -/
structure IsC1Path (τ : ℝ) (x v : ℝ → H) : Prop where
  /-- `v` is the derivative of `x`. -/
  deriv : ∀ t ∈ Icc 0 τ, HasDerivWithinAt x (v t) (Icc 0 τ) t
  /-- The velocity is continuous. -/
  continuous : ContinuousOn v (Icc 0 τ)

theorem IsC1Path.continuousOn {τ : ℝ} {x v : ℝ → H} (h : IsC1Path τ x v) :
    ContinuousOn x (Icc 0 τ) := fun t ht => (h.deriv t ht).continuousWithinAt

/-- The path run backwards, `t ↦ x (τ - t)`, has the velocity `t ↦ -v (τ - t)`. -/
theorem IsC1Path.reverse {τ : ℝ} {x v : ℝ → H} (h : IsC1Path τ x v) :
    IsC1Path τ (fun t => x (τ - t)) (fun t => -v (τ - t)) := by
  have hmaps : MapsTo (fun t => τ - t) (Icc 0 τ) (Icc 0 τ) := fun t ht =>
    ⟨sub_nonneg.mpr ht.2, sub_le_self τ ht.1⟩
  refine ⟨fun t ht => ?_, (h.continuous.comp (by fun_prop) hmaps).neg⟩
  have h1 := (h.deriv _ (hmaps ht)).scomp t ((hasDerivWithinAt_id t _).const_sub τ) hmaps
  simpa [Function.comp_def] using h1

variable [CompleteSpace H] {γ T τ : ℝ} {V : H → ℝ} {x v : ℝ → H}

/-- **The Onsager–Machlup action** `∫₀^τ |γ x' + ∇V(x)|² / (4 γ T) dt` of the path `x` with the
velocity `v`. -/
noncomputable def omAction (γ T : ℝ) (V : H → ℝ) (τ : ℝ) (x v : ℝ → H) : ℝ :=
  ∫ t in (0 : ℝ)..τ, ‖γ • v t + gradient V (x t)‖ ^ 2 / (4 * γ * T)

/-- The gradient of a `C¹` function is continuous. -/
theorem continuous_gradient_of_contDiff (hV : ContDiff ℝ 1 V) : Continuous (gradient V) :=
  (InnerProductSpace.toDual ℝ H).symm.continuous.comp (hV.continuous_fderiv one_ne_zero)

private theorem continuousOn_integrand (hV : ContDiff ℝ 1 V) (hx : IsC1Path τ x v) (c D : ℝ) :
    ContinuousOn (fun t => ‖c • v t + gradient V (x t)‖ ^ 2 / D) (Icc 0 τ) :=
  (((hx.continuous.const_smul c).add
    ((continuous_gradient_of_contDiff hV).comp_continuousOn hx.continuousOn)).norm.pow
      2).div_const _

/-- The action of the reversed path, as an integral along the path itself. -/
theorem omAction_reverse (γ T : ℝ) (V : H → ℝ) (τ : ℝ) (x v : ℝ → H) :
    omAction γ T V τ (fun t => x (τ - t)) (fun t => -v (τ - t))
      = ∫ t in (0 : ℝ)..τ, ‖(-γ) • v t + gradient V (x t)‖ ^ 2 / (4 * γ * T) := by
  have h := integral_comp_sub_left (a := 0) (b := τ)
    (fun t => ‖(-γ) • v t + gradient V (x t)‖ ^ 2 / (4 * γ * T)) τ
  rw [sub_self, sub_zero] at h
  rw [← h]
  simp only [omAction, smul_neg, neg_smul]

/-- **The action of a path and of its reverse** differ by the difference of the potential:
`S[x] = S[reversed x] + (V(x τ) - V(x 0)) / T`. -/
theorem omAction_eq_reverse_add (hγ : γ ≠ 0) (hT : T ≠ 0) (hτ : 0 ≤ τ) (hV : ContDiff ℝ 1 V)
    (hx : IsC1Path τ x v) :
    omAction γ T V τ x v
      = omAction γ T V τ (fun t => x (τ - t)) (fun t => -v (τ - t))
        + (V (x τ) - V (x 0)) / T := by
  have hint : ∀ c : ℝ, IntervalIntegrable
      (fun t => ‖c • v t + gradient V (x t)‖ ^ 2 / (4 * γ * T)) volume 0 τ := fun c =>
    (continuousOn_integrand hV hx c _).intervalIntegrable_of_Icc hτ
  have hc : ContinuousOn (fun t => ⟪gradient V (x t), v t⟫_ℝ) (Icc 0 τ) :=
    ((continuous_gradient_of_contDiff hV).comp_continuousOn hx.continuousOn).inner hx.continuous
  have hftc : ∫ t in (0 : ℝ)..τ, ⟪gradient V (x t), v t⟫_ℝ = V (x τ) - V (x 0) := by
    refine integral_eq_sub_of_hasDerivAt_of_le hτ (f := fun t => V (x t))
      (hV.continuous.comp_continuousOn hx.continuousOn) (fun t ht => ?_)
      (hc.intervalIntegrable_of_Icc hτ)
    have h1 := ((hV.differentiable one_ne_zero) (x t)).hasGradientAt.hasFDerivAt
    exact h1.comp_hasDerivAt t
      ((hx.deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  rw [omAction_reverse, ← hftc, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_add (hint _) ((hc.intervalIntegrable_of_Icc hτ).div_const _),
    omAction]
  refine integral_congr fun t _ => ?_
  have e : ‖γ • v t + gradient V (x t)‖ ^ 2
      = ‖(-γ) • v t + gradient V (x t)‖ ^ 2 + 4 * γ * ⟪gradient V (x t), v t⟫_ℝ := by
    rw [norm_add_sq_real, norm_add_sq_real, neg_smul, norm_neg, inner_neg_left,
      real_inner_smul_left, real_inner_comm]
    ring
  simp only [e]
  field_simp

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem integral_norm_sq_div_eq_zero_iff {D : ℝ} (hD : 0 < D) (hτ : 0 < τ) {u : ℝ → H}
    (hu : ContinuousOn u (Icc 0 τ)) :
    ∫ t in (0 : ℝ)..τ, ‖u t‖ ^ 2 / D = 0 ↔ ∀ t ∈ Icc 0 τ, u t = 0 := by
  refine ⟨fun h t ht => ?_, fun h => ?_⟩
  · by_contra hne
    refine (integral_pos hτ ((hu.norm.pow 2).div_const D)
      (fun s _ => div_nonneg (sq_nonneg _) hD.le) ⟨t, ht, ?_⟩).ne' h
    exact div_pos (pow_pos (norm_pos_iff.mpr hne) 2) hD
  · refine (integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_).trans integral_zero
    rw [uIcc_of_le hτ.le] at ht
    simp [h t ht]

/-- The action is nonnegative. -/
theorem omAction_nonneg (hγ : 0 ≤ γ) (hT : 0 ≤ T) (hτ : 0 ≤ τ) : 0 ≤ omAction γ T V τ x v :=
  integral_nonneg hτ fun _ _ =>
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_four hγ) hT)

/-- **A path that climbs costs at least `ΔV / T`.** -/
theorem le_omAction (hγ : 0 < γ) (hT : 0 < T) (hτ : 0 ≤ τ) (hV : ContDiff ℝ 1 V)
    (hx : IsC1Path τ x v) : (V (x τ) - V (x 0)) / T ≤ omAction γ T V τ x v := by
  rw [omAction_eq_reverse_add hγ.ne' hT.ne' hτ hV hx]
  exact le_add_of_nonneg_left (omAction_nonneg hγ.le hT.le hτ)

/-- **The most probable way up is the time-reversed relaxation**: the bound `ΔV / T` is reached
exactly by the paths with `γ x' = +∇V(x)`. -/
theorem omAction_eq_iff (hγ : 0 < γ) (hT : 0 < T) (hτ : 0 < τ) (hV : ContDiff ℝ 1 V)
    (hx : IsC1Path τ x v) :
    omAction γ T V τ x v = (V (x τ) - V (x 0)) / T
      ↔ ∀ t ∈ Icc 0 τ, γ • v t = gradient V (x t) := by
  have hD : 0 < 4 * γ * T := mul_pos (mul_pos four_pos hγ) hT
  rw [omAction_eq_reverse_add hγ.ne' hT.ne' hτ.le hV hx, add_eq_right, omAction_reverse,
    integral_norm_sq_div_eq_zero_iff hD hτ
      (u := fun t => (-γ) • v t + gradient V (x t))
      ((hx.continuous.const_smul (-γ)).add
        ((continuous_gradient_of_contDiff hV).comp_continuousOn hx.continuousOn))]
  refine forall₂_congr fun t _ => ?_
  rw [neg_smul, neg_add_eq_zero]

/-- **The action vanishes exactly on the paths of the motion without noise**, `γ x' = -∇V(x)`. -/
theorem omAction_eq_zero_iff (hγ : 0 < γ) (hT : 0 < T) (hτ : 0 < τ) (hV : ContDiff ℝ 1 V)
    (hx : IsC1Path τ x v) :
    omAction γ T V τ x v = 0 ↔ ∀ t ∈ Icc 0 τ, γ • v t = -gradient V (x t) := by
  have hD : 0 < 4 * γ * T := mul_pos (mul_pos four_pos hγ) hT
  rw [omAction, integral_norm_sq_div_eq_zero_iff hD hτ
    (u := fun t => γ • v t + gradient V (x t))
    ((hx.continuous.const_smul γ).add
      ((continuous_gradient_of_contDiff hV).comp_continuousOn hx.continuousOn))]
  exact forall₂_congr fun t _ => add_eq_zero_iff_eq_neg

/-- **Detailed balance for paths**: in equilibrium a path and its reverse have the same weight. -/
theorem exp_mul_exp_omAction (hγ : γ ≠ 0) (hT : T ≠ 0) (hτ : 0 ≤ τ) (hV : ContDiff ℝ 1 V)
    (hx : IsC1Path τ x v) :
    exp (-V (x 0) / T) * exp (-omAction γ T V τ x v)
      = exp (-V (x τ) / T)
        * exp (-omAction γ T V τ (fun t => x (τ - t)) (fun t => -v (τ - t))) := by
  rw [← exp_add, ← exp_add, omAction_eq_reverse_add hγ hT hτ hV hx]
  congr 1
  ring

/-! ### The harmonic potential -/

/-- The potential `k |x|² / 2` of a harmonic force. -/
noncomputable def harmonicPotential (k : ℝ) (y : H) : ℝ := k / 2 * ‖y‖ ^ 2

omit [CompleteSpace H] in
theorem contDiff_harmonicPotential (k : ℝ) : ContDiff ℝ 1 (harmonicPotential (H := H) k) :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

theorem gradient_harmonicPotential (k : ℝ) (y : H) : gradient (harmonicPotential k) y = k • y := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (k / 2)).congr_fderiv ?_
  ext z
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- **The smallest action in a harmonic potential**: from the minimum to `a` in the time `τ` it is
`V(a) / (T (1 - e^{-2kτ/γ}))`. It is reached by `t ↦ a sinh(kt/γ) / sinh(kτ/γ)`. -/
theorem isLeast_omAction_harmonic {k : ℝ} (hk : 0 < k) (hγ : 0 < γ) (hT : 0 < T) (hτ : 0 < τ)
    (a : H) :
    IsLeast {S | ∃ x v : ℝ → H, IsC1Path τ x v ∧ x 0 = 0 ∧ x τ = a ∧
        S = omAction γ T (harmonicPotential k) τ x v}
      (harmonicPotential k a / (T * (1 - exp (-(2 * (k / γ) * τ))))) := by
  set κ := k / γ with hκ
  have hκpos : 0 < κ := div_pos hk hγ
  have hkγ : γ * κ = k := mul_div_cancel₀ _ hγ.ne'
  set s := sinh (κ * τ) with hs
  have hspos : 0 < s := sinh_pos_iff.mpr (mul_pos hκpos hτ)
  set y : ℝ → H := fun t => (sinh (κ * t) / s) • a with hy
  set u : ℝ → H := fun t => (κ * cosh (κ * t) / s) • a with hu
  have hyder : ∀ t, HasDerivAt y (u t) t := fun t => by
    have h1 : HasDerivAt (fun t => sinh (κ * t) / s) (κ * cosh (κ * t) / s) t := by
      have h2 := ((hasDerivAt_id t).const_mul κ).sinh.div_const s
      exact h2.congr_deriv (by simp [mul_comm])
    exact h1.smul_const a
  have hyP : IsC1Path τ y u := ⟨fun t _ => (hyder t).hasDerivWithinAt,
    Continuous.continuousOn (by fun_prop)⟩
  have hy0 : y 0 = 0 := by simp [hy]
  have hyτ : y τ = a := by simp [hy, ← hs, div_self hspos.ne']
  -- the momentum along the minimizing path
  have hmom : ∀ t, γ • u t + k • y t = (k / s * exp (κ * t)) • a := fun t => by
    simp only [hu, hy, smul_smul, ← add_smul, ← cosh_add_sinh]
    congr 1
    rw [← hkγ]
    ring
  set C := harmonicPotential k a / (T * (1 - exp (-(2 * κ * τ)))) with hC
  -- the action of the minimizing path
  have hSy : omAction γ T (harmonicPotential k) τ y u = C := by
    have e : ∀ t, ‖γ • u t + gradient (harmonicPotential k) (y t)‖ ^ 2 / (4 * γ * T)
        = (k ^ 2 * ‖a‖ ^ 2 / (s ^ 2 * (4 * γ * T))) * exp (2 * κ * t) := fun t => by
      have h2 : exp (2 * κ * t) = exp (κ * t) ^ 2 := by
        rw [sq, ← exp_add]
        ring_nf
      rw [gradient_harmonicPotential, hmom, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h2]
      ring
    have hexp : ∫ t in (0 : ℝ)..τ, exp (2 * κ * t) = (exp (2 * κ * τ) - 1) / (2 * κ) := by
      rw [integral_comp_mul_left (fun t => exp t) (mul_pos two_pos hκpos).ne', integral_exp,
        mul_zero, exp_zero, smul_eq_mul, inv_mul_eq_div]
    have h1 : exp (2 * κ * τ) - 1 ≠ 0 :=
      (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))).ne'
    have hs2 : s ^ 2 = (exp (2 * κ * τ) - 1) ^ 2 / (4 * exp (2 * κ * τ)) := by
      have e2 : exp (2 * κ * τ) = exp (κ * τ) ^ 2 := by
        rw [sq, ← exp_add]
        ring_nf
      have he := (exp_pos (κ * τ)).ne'
      rw [hs, sinh_eq, exp_neg, e2]
      field_simp
      ring
    rw [omAction, integral_congr fun t _ => e t, intervalIntegral.integral_const_mul, hexp, hC,
      harmonicPotential, hs2, exp_neg]
    have hE := (exp_pos (2 * κ * τ)).ne'
    have hγ' := hγ.ne'
    have hk' := hk.ne'
    have hT' := hT.ne'
    rw [hκ] at h1 hE ⊢
    field_simp
  refine ⟨⟨y, u, hyP, hy0, hyτ, hSy.symm⟩, ?_⟩
  rintro S ⟨x, v, hx, hx0, hxτ, rfl⟩
  rw [← hSy]
  -- the other paths: `x = y + w` with `w` vanishing at both ends
  set w : ℝ → H := fun t => x t - y t with hw
  set z : ℝ → H := fun t => v t - u t with hz
  have hwP : IsC1Path τ w z := ⟨fun t ht => (hx.deriv t ht).sub (hyP.deriv t ht),
    hx.continuous.sub hyP.continuous⟩
  set cross : ℝ → ℝ := fun t =>
    k / s * γ * (exp (κ * t) * ⟪a, z t⟫_ℝ + exp (κ * t) * κ * ⟪a, w t⟫_ℝ) with hcross
  have hcrossc : ContinuousOn cross (Icc 0 τ) := by
    have he : ContinuousOn (fun t => exp (κ * t)) (Icc 0 τ) :=
      Continuous.continuousOn (by fun_prop)
    exact continuousOn_const.mul ((he.mul (continuousOn_const.inner hwP.continuous)).add
      ((he.mul continuousOn_const).mul (continuousOn_const.inner hwP.continuousOn)))
  have hcross0 : ∫ t in (0 : ℝ)..τ, cross t = 0 := by
    have h := integral_eq_sub_of_hasDerivAt_of_le hτ.le
      (f := fun t => k / s * γ * (exp (κ * t) * ⟪a, w t⟫_ℝ)) (f' := cross)
      (continuousOn_const.mul ((Continuous.continuousOn (by fun_prop)).mul
        (continuousOn_const.inner hwP.continuousOn)))
      (fun t ht => by
        have h1 := ((hasDerivAt_id t).const_mul κ).exp
        have h2 := (hasDerivAt_const t a).inner ℝ
          ((hwP.deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
        refine ((h1.mul h2).const_mul (k / s * γ)).congr_deriv ?_
        simp only [id, inner_zero_left, add_zero, mul_one, hcross]
        ring)
      (hcrossc.intervalIntegrable_of_Icc hτ.le)
    rw [h]
    simp [hw, hx0, hxτ, hy0, hyτ]
  have hint : ∀ {x v : ℝ → H}, IsC1Path τ x v → IntervalIntegrable
      (fun t => ‖γ • v t + gradient (harmonicPotential k) (x t)‖ ^ 2 / (4 * γ * T)) volume 0 τ :=
    fun h => (continuousOn_integrand (contDiff_harmonicPotential k) h γ _).intervalIntegrable_of_Icc
      hτ.le
  have hsplit : ∀ t, ‖γ • v t + gradient (harmonicPotential k) (x t)‖ ^ 2 / (4 * γ * T)
      = ‖γ • u t + gradient (harmonicPotential k) (y t)‖ ^ 2 / (4 * γ * T)
        + ‖γ • z t + gradient (harmonicPotential k) (w t)‖ ^ 2 / (4 * γ * T)
        + cross t * (2 / (4 * γ * T)) := fun t => by
    have e : γ • v t + k • x t = (γ • u t + k • y t) + (γ • z t + k • w t) := by
      simp only [hz, hw, smul_sub]
      abel
    have hin : ⟪γ • u t + k • y t, γ • z t + k • w t⟫_ℝ = cross t := by
      rw [hmom, real_inner_smul_left, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
      simp only [hcross]
      rw [← hkγ]
      ring
    simp only [gradient_harmonicPotential]
    rw [e, norm_add_sq_real, hin]
    ring
  have hS : omAction γ T (harmonicPotential k) τ x v
      = omAction γ T (harmonicPotential k) τ y u + omAction γ T (harmonicPotential k) τ w z := by
    have hc2 := (hcrossc.intervalIntegrable_of_Icc (μ := volume) hτ.le).mul_const (2 / (4 * γ * T))
    rw [omAction, integral_congr fun t _ => hsplit t,
      intervalIntegral.integral_add ((hint hyP).add (hint hwP)) hc2,
      intervalIntegral.integral_add (hint hyP) (hint hwP), intervalIntegral.integral_mul_const,
      hcross0, zero_mul, add_zero, omAction, omAction]
  rw [hS]
  exact le_add_of_nonneg_right (omAction_nonneg hγ.le hT.le hτ.le)

/-- **The Boltzmann factor from the action**: the infimum of the action over all paths from the
minimum of a harmonic potential to `a`, in any time, is `V(a) / T`. -/
theorem isGLB_omAction_harmonic {k : ℝ} (hk : 0 < k) (hγ : 0 < γ) (hT : 0 < T) (a : H) :
    IsGLB {S | ∃ τ > 0, ∃ x v : ℝ → H, IsC1Path τ x v ∧ x 0 = 0 ∧ x τ = a ∧
        S = omAction γ T (harmonicPotential k) τ x v}
      (harmonicPotential k a / T) := by
  constructor
  · rintro S ⟨τ, hτ, x, v, hx, hx0, hxτ, rfl⟩
    have h := le_omAction hγ hT hτ.le (contDiff_harmonicPotential k) hx
    rwa [hx0, hxτ, show harmonicPotential (H := H) k 0 = 0 by simp [harmonicPotential],
      sub_zero] at h
  · intro b hb
    have hle : ∀ τ > 0, b ≤ harmonicPotential k a / (T * (1 - exp (-(2 * (k / γ) * τ)))) :=
      fun τ hτ => by
        obtain ⟨x, v, h1, h2, h3, h4⟩ := (isLeast_omAction_harmonic hk hγ hT hτ a).1
        exact hb ⟨τ, hτ, x, v, h1, h2, h3, h4⟩
    have hlim : Tendsto (fun τ => harmonicPotential k a / (T * (1 - exp (-(2 * (k / γ) * τ)))))
        atTop (𝓝 (harmonicPotential k a / (T * (1 - 0)))) := by
      have h1 : Tendsto (fun τ => exp (-(2 * (k / γ) * τ))) atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (mul_pos two_pos (div_pos hk hγ)))
      refine tendsto_const_nhds.div ((h1.const_sub 1).const_mul T) ?_
      rw [sub_zero, mul_one]
      exact hT.ne'
    rw [sub_zero, mul_one] at hlim
    exact ge_of_tendsto hlim ((eventually_gt_atTop 0).mono hle)

end PhysicsMath.StatisticalMechanics.BrownianMotion

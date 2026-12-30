module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The initial value problem of a radial equation at its singular point

The equation `φ'' + (d - 1) φ'/r = G(φ)` with `φ(0) = a`, `φ'(0) = 0` is singular at `r = 0`. For a
bounded Lipschitz function `G` it is equivalent to the integral equation
`φ(r) = a + ∫_0^r s m(s) ds` with the mean `m(s) = ∫_0^1 τ^(d-1) G(φ(sτ)) dτ`. Its solution exists
on the whole real line, is even, is twice continuously differentiable and depends continuously on
`a`. Pure analysis; no physical assumption is used.

## Main definitions
- `radialMean d G f r`
- `IsRadialOrbit d G a f`: the integral equation
- `radialOrbit d G a`: its solution

## Main results
- `isRadialOrbit_radialOrbit`
- `IsRadialOrbit.abs_sub_le`: uniqueness and dependence on the initial value
- `IsRadialOrbit.hasDerivAt`, `IsRadialOrbit.hasDerivAt_velocity`: the differential equation
- `IsRadialOrbit.apply_neg`, `IsRadialOrbit.contDiff_two`: it is even and twice differentiable
-/

@[expose] public section

open Real MeasureTheory intervalIntegral Set Filter
open scoped Topology BoundedContinuousFunction NNReal

namespace PhysicsMath.Mathematics

variable {d : ℕ} {G f g : ℝ → ℝ} {K : ℝ≥0} {M a b r : ℝ}

/-- The mean `∫_0^1 τ^(d-1) G(f(rτ)) dτ`. -/
noncomputable def radialMean (d : ℕ) (G f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, τ ^ (d - 1) * G (f (r * τ))

/-- `f` solves the integral equation `f(r) = a + ∫_0^r s m(s) ds`. -/
structure IsRadialOrbit (d : ℕ) (G : ℝ → ℝ) (a : ℝ) (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  eq : ∀ r, f r = a + ∫ s in (0)..r, s * radialMean d G f s

theorem continuous_radialMean (hG : Continuous G) (hf : Continuous f) :
    Continuous (radialMean d G f) :=
  continuous_parametric_intervalIntegral_of_continuous' (by unfold Function.uncurry; fun_prop) _ _

private theorem integrable_mean (hG : Continuous G) (hf : Continuous f) (r : ℝ) :
    IntervalIntegrable (fun τ => τ ^ (d - 1) * G (f (r * τ))) volume 0 1 :=
  (by fun_prop : Continuous fun τ => τ ^ (d - 1) * G (f (r * τ))).intervalIntegrable _ _

private theorem abs_integral_pow_mul_le {h : ℝ → ℝ} {C : ℝ}
    (hC : ∀ τ ∈ Ioc (0 : ℝ) 1, |h τ| ≤ C) : |∫ τ in (0 : ℝ)..1, τ ^ (d - 1) * h τ| ≤ C := by
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC 1 (right_mem_Ioc.2 one_pos))
  have := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := C)
    (f := fun τ => τ ^ (d - 1) * h τ) fun τ hτ => by
      rw [uIoc_of_le zero_le_one] at hτ
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hτ.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hτ.1.le hτ.2)).trans (hC τ hτ)
  simpa using this

theorem abs_radialMean_le (hM : ∀ u, |G u| ≤ M) (f : ℝ → ℝ) (r : ℝ) :
    |radialMean d G f r| ≤ M :=
  abs_integral_pow_mul_le fun _ _ => hM _

/-- `∫_0^r s h(s) ds` for `|h(s)| ≤ C e^(λ s²)`. -/
private theorem abs_integral_mul_le_exp {h : ℝ → ℝ} {C l : ℝ} (hl : 0 < l)
    (hh : ∀ s, |h s| ≤ C * exp (l * s ^ 2)) (r : ℝ) :
    |∫ s in (0)..r, s * h s| ≤ C * (exp (l * r ^ 2) - 1) / (2 * l) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hh 0)) (exp_pos _)
  have e : ∫ s in (0)..r, s * h s = ∫ τ in (0 : ℝ)..1, r ^ 2 * τ * h (r * τ) := by
    have := smul_integral_comp_mul_left (a := 0) (b := 1) (fun s => s * h s) r
    rw [mul_zero, mul_one, smul_eq_mul, ← intervalIntegral.integral_const_mul] at this
    rw [← this]
    exact integral_congr fun τ _ => by ring
  have hd : ∀ τ : ℝ, HasDerivAt (fun τ => C * exp (l * (r * τ) ^ 2) / (2 * l))
      (r ^ 2 * τ * (C * exp (l * (r * τ) ^ 2))) τ := by
    intro τ
    have h1 := ((((hasDerivAt_id τ).const_mul r).pow 2).const_mul l).exp
    refine ((h1.const_mul C).div_const (2 * l)).congr_deriv ?_
    simp only [id_eq, Pi.pow_apply]
    push_cast
    field_simp
  have hi : ∫ τ in (0 : ℝ)..1, r ^ 2 * τ * (C * exp (l * (r * τ) ^ 2))
      = C * (exp (l * r ^ 2) - 1) / (2 * l) := by
    rw [integral_eq_sub_of_hasDerivAt (fun τ _ => hd τ)
      ((by fun_prop : Continuous fun τ =>
        r ^ 2 * τ * (C * exp (l * (r * τ) ^ 2))).intervalIntegrable _ _)]
    simp only [mul_one, mul_zero, zero_pow two_ne_zero, exp_zero]
    ring
  rw [e, ← hi, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall fun τ hτ => ?_)
    ((by fun_prop : Continuous fun τ => r ^ 2 * τ * (C * exp (l * (r * τ) ^ 2))).intervalIntegrable
      _ _)
  rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg r) hτ.1.le), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hh _) (mul_nonneg (sq_nonneg r) hτ.1.le)

/-! ### Existence by a contraction in a weighted space -/

private noncomputable def weight (K : ℝ≥0) (r : ℝ) : ℝ := exp ((K + 1) * r ^ 2)

private noncomputable def lift (K : ℝ≥0) (a : ℝ) (g : ℝ → ℝ) (r : ℝ) : ℝ := a + weight K r * g r

private theorem continuous_lift {g : ℝ → ℝ} (hg : Continuous g) : Continuous (lift K a g) := by
  unfold lift weight
  fun_prop

private noncomputable def picard (d : ℕ) (G : ℝ → ℝ) (K : ℝ≥0) (a : ℝ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  (∫ s in (0)..r, s * radialMean d G (lift K a g) s) / weight K r

private theorem continuous_picard (hG : Continuous G) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (picard d G K a g) := by
  have hm := continuous_radialMean (d := d) hG (continuous_lift (K := K) (a := a) hg)
  have hp : Continuous fun r => ∫ s in (0)..r, s * radialMean d G (lift K a g) s :=
    continuous_primitive
      (fun x y => (by fun_prop : Continuous fun s => s * radialMean d G (lift K a g) s)
        |>.intervalIntegrable x y) 0
  exact hp.div (by unfold weight; fun_prop) fun r => (exp_pos _).ne'

private theorem abs_picard_sub_le (hG : LipschitzWith K G) (b : ℝ) {g h : ℝ → ℝ}
    (hg : Continuous g) (hh : Continuous h) {D : ℝ} (hD : ∀ r, |g r - h r| ≤ D) (r : ℝ) :
    |picard d G K a g r - picard d G K b h r| ≤ |a - b| / 2 + D / 2 := by
  have hc := hG.continuous
  set l : ℝ := K + 1 with hl
  have hl0 : 0 < l := by positivity
  have hKl : (K : ℝ) ≤ l := by simp [hl]
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hmg := continuous_radialMean (d := d) hc (continuous_lift (K := K) (a := a) hg)
  have hmh := continuous_radialMean (d := d) hc (continuous_lift (K := K) (a := b) hh)
  have hΔ : ∀ s, |radialMean d G (lift K a g) s - radialMean d G (lift K b h) s|
      ≤ K * (|a - b| + D) * exp (l * s ^ 2) := by
    intro s
    rw [radialMean, radialMean, ← intervalIntegral.integral_sub
      (integrable_mean hc (continuous_lift hg) s) (integrable_mean hc (continuous_lift hh) s)]
    simp only [← mul_sub]
    refine abs_integral_pow_mul_le fun τ hτ => ?_
    have h1 := hG.dist_le_mul (lift K a g (s * τ)) (lift K b h (s * τ))
    rw [Real.dist_eq, Real.dist_eq] at h1
    refine h1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ K.coe_nonneg
    have hw : weight K (s * τ) ≤ exp (l * s ^ 2) := by
      refine exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hl0.le)
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg s) (pow_le_one₀ hτ.1.le hτ.2)
    have h2 : |lift K a g (s * τ) - lift K b h (s * τ)|
        ≤ |a - b| + weight K (s * τ) * D := by
      have e : lift K a g (s * τ) - lift K b h (s * τ)
          = (a - b) + weight K (s * τ) * (g (s * τ) - h (s * τ)) := by
        unfold lift
        ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_pos (show 0 < weight K (s * τ) from exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hD _) (exp_pos _).le
    have h3 : 1 ≤ exp (l * s ^ 2) := one_le_exp (mul_nonneg hl0.le (sq_nonneg s))
    refine h2.trans ?_
    rw [add_mul]
    refine add_le_add (le_mul_of_one_le_right (abs_nonneg _) h3) ?_
    rw [mul_comm D]
    exact mul_le_mul_of_nonneg_right hw hD0
  have hint : ∀ {m : ℝ → ℝ}, Continuous m → IntervalIntegrable (fun s => s * m s) volume 0 r :=
    fun hm => (continuous_id.mul hm).intervalIntegrable _ _
  have h1 := abs_integral_mul_le_exp hl0 hΔ r
  simp only [mul_sub] at h1
  rw [intervalIntegral.integral_sub (hint hmg) (hint hmh)] at h1
  have hw : 0 < weight K r := exp_pos _
  rw [picard, picard, ← sub_div, abs_div, abs_of_pos hw, div_le_iff₀ hw]
  refine h1.trans ?_
  have h2 : K * (|a - b| + D) * (exp (l * r ^ 2) - 1) ≤ l * (|a - b| + D) * weight K r :=
    mul_le_mul (mul_le_mul_of_nonneg_right hKl (by positivity))
      (by unfold weight; rw [← hl]; linarith)
      (sub_nonneg.2 (one_le_exp (mul_nonneg hl0.le (sq_nonneg r)))) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith

private theorem abs_picard_le (hM : ∀ u, |G u| ≤ M) (g : ℝ → ℝ) (r : ℝ) :
    |picard d G K a g r| ≤ M / 2 := by
  set l : ℝ := K + 1 with hl
  have hl1 : 1 ≤ l := by simp [hl]
  have hl0 : 0 < l := one_pos.trans_le hl1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h1 := abs_integral_mul_le_exp (h := radialMean d G (lift K a g)) (C := M) hl0
    (fun s => (abs_radialMean_le hM _ s).trans
      (le_mul_of_one_le_right hM0 (one_le_exp (mul_nonneg hl0.le (sq_nonneg s))))) r
  have hw : 0 < weight K r := exp_pos _
  rw [picard, abs_div, abs_of_pos hw, div_le_iff₀ hw]
  refine h1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have h2 : M * (exp (l * r ^ 2) - 1) ≤ M * weight K r :=
    mul_le_mul_of_nonneg_left (by unfold weight; rw [← hl]; linarith) hM0
  have h3 : M * weight K r * 1 ≤ M * weight K r * l :=
    mul_le_mul_of_nonneg_left hl1 (mul_nonneg hM0 hw.le)
  linarith

private noncomputable def picardBCF (d : ℕ) (hG : LipschitzWith K G) (hM : ∀ u, |G u| ≤ M)
    (a : ℝ) (g : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (picard d G K a g)
    (continuous_picard hG.continuous g.continuous) (M / 2)
    fun r => abs_picard_le hM g r

private theorem dist_picardBCF_le (hG : LipschitzWith K G) (hM : ∀ u, |G u| ≤ M) (a b : ℝ)
    (g h : ℝ →ᵇ ℝ) :
    dist (picardBCF d hG hM a g) (picardBCF d hG hM b h) ≤ |a - b| / 2 + dist g h / 2 := by
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun r => ?_
  rw [Real.dist_eq]
  refine abs_picard_sub_le hG b g.continuous h.continuous (fun s => ?_) r
  rw [← Real.dist_eq]
  exact g.dist_coe_le_dist s

private theorem contracting_picardBCF (hG : LipschitzWith K G) (hM : ∀ u, |G u| ≤ M) (a : ℝ) :
    ContractingWith (1 / 2) (picardBCF d hG hM a) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun g h => ?_⟩
  refine (dist_picardBCF_le hG hM a a g h).trans_eq ?_
  rw [sub_self, abs_zero, zero_div, zero_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    one_div_mul_eq_div]

/-- A solution of the integral equation is `a + e^((K+1) r²) g` with a fixed point `g`. -/
private theorem IsRadialOrbit.exists_fixedPoint (hf : IsRadialOrbit d G a f)
    (hG : LipschitzWith K G) (hM : ∀ u, |G u| ≤ M) :
    ∃ g : ℝ →ᵇ ℝ, picardBCF d hG hM a g = g ∧ lift K a g = f := by
  set g : ℝ → ℝ := fun r => (f r - a) / weight K r with hg
  have hlg : lift K a g = f := by
    funext r
    have hw : weight K r ≠ 0 := (exp_pos _).ne'
    rw [lift, hg]
    dsimp only
    rw [mul_div_cancel₀ _ hw, add_sub_cancel]
  have hpg : picard d G K a g = g := by
    funext r
    rw [picard, hlg, hg]
    dsimp only
    rw [hf.eq r, add_sub_cancel_left]
  have hgc : Continuous g :=
    (hf.continuous.sub continuous_const).div (by unfold weight; fun_prop) fun r => (exp_pos _).ne'
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup g hgc (M / 2)
    fun r => by rw [← hpg]; exact abs_picard_le hM g r,
    BoundedContinuousFunction.ext fun r => congrFun hpg r, hlg⟩

theorem exists_isRadialOrbit (d : ℕ) (hG : LipschitzWith K G) (hM : ∀ u, |G u| ≤ M) (a : ℝ) :
    ∃ f, IsRadialOrbit d G a f := by
  have hc := contracting_picardBCF (d := d) hG hM a
  set g := hc.fixedPoint (picardBCF d hG hM a) with hg
  have hfix : picardBCF d hG hM a g = g := hc.fixedPoint_isFixedPt
  refine ⟨lift K a g, continuous_lift g.continuous, fun r => ?_⟩
  have h : picard d G K a g r = g r := DFunLike.congr_fun hfix r
  have hw : weight K r ≠ 0 := (exp_pos _).ne'
  rw [picard, div_eq_iff hw] at h
  rw [lift, h, mul_comm]

/-- **Dependence on the initial value**, and in particular uniqueness. -/
theorem IsRadialOrbit.abs_sub_le (hf : IsRadialOrbit d G a f) (hg : IsRadialOrbit d G b g)
    (hG : LipschitzWith K G) (hM : ∀ u, |G u| ≤ M) (r : ℝ) :
    |f r - g r| ≤ |a - b| * (1 + exp ((K + 1) * r ^ 2)) := by
  obtain ⟨u, hu, rfl⟩ := hf.exists_fixedPoint hG hM
  obtain ⟨v, hv, rfl⟩ := hg.exists_fixedPoint hG hM
  have h := dist_picardBCF_le (d := d) hG hM a b u v
  rw [hu, hv] at h
  have h1 : dist u v ≤ |a - b| := by linarith
  have h2 : |u r - v r| ≤ |a - b| := by
    rw [← Real.dist_eq]
    exact (u.dist_coe_le_dist r).trans h1
  have e : lift K a u r - lift K b v r = (a - b) + weight K r * (u r - v r) := by
    unfold lift
    ring
  have hw : 0 < weight K r := exp_pos _
  rw [e, mul_add, mul_one, mul_comm |a - b|]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_pos hw]
  exact mul_le_mul_of_nonneg_left h2 hw.le

open Classical in
/-- **The solution** of the integral equation. It is the constant `a` if there is none. -/
noncomputable def radialOrbit (d : ℕ) (G : ℝ → ℝ) (a : ℝ) : ℝ → ℝ :=
  if h : ∃ f, IsRadialOrbit d G a f then h.choose else fun _ => a

theorem isRadialOrbit_radialOrbit (d : ℕ) (hG : LipschitzWith K G) (hM : ∀ u, |G u| ≤ M) (a : ℝ) :
    IsRadialOrbit d G a (radialOrbit d G a) := by
  have h := exists_isRadialOrbit d hG hM a
  rw [radialOrbit, dite_eq_left h]
  exact h.choose_spec

/-- The solution depends continuously on the initial value and the radius. -/
theorem continuous_radialOrbit (d : ℕ) (hG : LipschitzWith K G) (hM : ∀ u, |G u| ≤ M) :
    Continuous fun p : ℝ × ℝ => radialOrbit d G p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have h0 : Tendsto (fun q : ℝ × ℝ => |q.1 - p.1| * (1 + exp ((K + 1) * q.2 ^ 2))
      + |radialOrbit d G p.1 q.2 - radialOrbit d G p.1 p.2|) (𝓝 p) (𝓝 0) := by
    have hc := (isRadialOrbit_radialOrbit d hG hM p.1).continuous
    have h : Continuous fun q : ℝ × ℝ => |q.1 - p.1| * (1 + exp ((K + 1) * q.2 ^ 2))
        + |radialOrbit d G p.1 q.2 - radialOrbit d G p.1 p.2| := by
      fun_prop
    exact (h.tendsto p).trans_eq (by simp)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun q => ?_) h0)
  rw [Real.norm_eq_abs]
  refine (abs_sub_le _ (radialOrbit d G p.1 q.2) _).trans (add_le_add ?_ le_rfl)
  exact (isRadialOrbit_radialOrbit d hG hM q.1).abs_sub_le
    (isRadialOrbit_radialOrbit d hG hM p.1) hG hM q.2

/-- The mean of the solution depends continuously on the initial value and the radius. -/
theorem continuous_radialMean_radialOrbit (d : ℕ) (hG : LipschitzWith K G)
    (hM : ∀ u, |G u| ≤ M) :
    Continuous fun p : ℝ × ℝ => radialMean d G (radialOrbit d G p.1) p.2 := by
  refine continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  have h : Continuous fun q : (ℝ × ℝ) × ℝ => radialOrbit d G q.1.1 (q.1.2 * q.2) :=
    (continuous_radialOrbit d hG hM).comp
      (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2 * q.2))
  have hc := hG.continuous
  unfold Function.uncurry
  fun_prop

/-- The mean at `0` is `G(a)/d`. -/
theorem IsRadialOrbit.radialMean_zero (hf : IsRadialOrbit d G a f) (hd : 1 ≤ d) :
    radialMean d G f 0 = G a / d := by
  have h0 : f 0 = a := by rw [hf.eq, intervalIntegral.integral_same, add_zero]
  have e : ((d - 1 : ℕ) : ℝ) + 1 = d := by
    rw [Nat.cast_sub hd, Nat.cast_one, sub_add_cancel]
  simp only [radialMean, zero_mul, h0]
  rw [intervalIntegral.integral_mul_const, integral_pow, e, Nat.sub_add_cancel hd, one_pow,
    zero_pow (Nat.one_le_iff_ne_zero.1 hd), sub_zero, one_div_mul_eq_div]

theorem IsRadialOrbit.apply_zero (hf : IsRadialOrbit d G a f) : f 0 = a := by
  rw [hf.eq, intervalIntegral.integral_same, add_zero]

/-- The derivative of a solution is `r m(r)`. -/
theorem IsRadialOrbit.hasDerivAt (hf : IsRadialOrbit d G a f) (hG : Continuous G) (r : ℝ) :
    HasDerivAt f (r * radialMean d G f r) r := by
  have hc : Continuous fun s => s * radialMean d G f s :=
    continuous_id.mul (continuous_radialMean hG hf.continuous)
  have h := ((hc.integral_hasStrictDerivAt 0 r).hasDerivAt).const_add a
  exact h.congr_of_eventuallyEq (Eventually.of_forall hf.eq)

/-- `r^d m(r) = ∫_0^r t^(d-1) G(f(t)) dt`. -/
private theorem pow_mul_radialMean (hd : 1 ≤ d) (f : ℝ → ℝ) (r : ℝ) :
    r ^ d * radialMean d G f r = ∫ t in (0)..r, t ^ (d - 1) * G (f t) := by
  have h := smul_integral_comp_mul_left (a := 0) (b := 1) (fun t => t ^ (d - 1) * G (f t)) r
  rw [mul_zero, mul_one, smul_eq_mul] at h
  have e : ∫ τ in (0 : ℝ)..1, (r * τ) ^ (d - 1) * G (f (r * τ))
      = r ^ (d - 1) * radialMean d G f r := by
    rw [radialMean, ← intervalIntegral.integral_const_mul]
    exact integral_congr fun τ _ => by rw [mul_pow, mul_assoc]
  rw [← h, e, ← mul_assoc, mul_pow_sub_one (Nat.one_le_iff_ne_zero.1 hd)]

/-- **The differential equation**: the derivative `r m(r)` of a solution has the derivative
`G(f) - (d - 1) m`, also at `r = 0`. -/
theorem IsRadialOrbit.hasDerivAt_velocity (hf : IsRadialOrbit d G a f) (hG : Continuous G)
    (hd : 1 ≤ d) (r : ℝ) :
    HasDerivAt (fun r => r * radialMean d G f r)
      (G (f r) - (d - 1) * radialMean d G f r) r := by
  have hm := continuous_radialMean (d := d) hG hf.continuous
  have hfc := hf.continuous
  rcases eq_or_ne r 0 with rfl | hr
  · have e : G (f 0) - (d - 1) * radialMean d G f 0 = radialMean d G f 0 := by
      rw [hf.radialMean_zero hd, hf.apply_zero]
      have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hd)
      field_simp
      ring
    rw [e, hasDerivAt_iff_tendsto_slope]
    refine ((hm.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field, zero_mul, sub_zero, sub_zero, mul_div_cancel_left₀ _ hs]
  · have hint : Continuous fun t => t ^ (d - 1) * G (f t) := by fun_prop
    have h1 := (hint.integral_hasStrictDerivAt 0 r).hasDerivAt
    have h2 := h1.fun_div (hasDerivAt_pow (d - 1) r) (pow_ne_zero _ hr)
    have heq : (fun r => r * radialMean d G f r)
        =ᶠ[𝓝 r] fun r => (∫ t in (0)..r, t ^ (d - 1) * G (f t)) / r ^ (d - 1) := by
      filter_upwards [isOpen_ne.mem_nhds hr] with s hs
      rw [eq_div_iff (pow_ne_zero _ hs), ← pow_mul_radialMean hd, mul_right_comm,
        mul_pow_sub_one (Nat.one_le_iff_ne_zero.1 hd)]
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq heq
    rw [← pow_mul_radialMean hd]
    rcases d with _ | _ | n
    · omega
    · simp
    · have hr' := pow_ne_zero n hr
      simp only [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

/-- A solution is even: the equation is invariant under `r ↦ -r`, and the solution is unique. -/
theorem IsRadialOrbit.apply_neg (hf : IsRadialOrbit d G a f) (hG : LipschitzWith K G)
    (hM : ∀ u, |G u| ≤ M) (r : ℝ) : f (-r) = f r := by
  have h : IsRadialOrbit d G a fun r => f (-r) := by
    refine ⟨hf.continuous.comp continuous_neg, fun r => ?_⟩
    have hodd : ∀ s, radialMean d G (fun r => f (-r)) s = radialMean d G f (-s) := fun s => by
      simp only [radialMean, neg_mul]
    rw [hf.eq (-r)]
    simp only [hodd]
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := r) fun s => s * radialMean d G f s
    rw [neg_zero] at h
    rw [intervalIntegral.integral_symm (-r) 0, ← h, ← intervalIntegral.integral_neg]
    simp only [neg_mul, neg_neg]
  have h' := h.abs_sub_le hf hG hM r
  rw [sub_self, abs_zero, zero_mul] at h'
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h')

/-- The derivative of a solution. -/
theorem IsRadialOrbit.deriv_eq (hf : IsRadialOrbit d G a f) (hG : Continuous G) :
    deriv f = fun r => r * radialMean d G f r :=
  funext fun r => (hf.hasDerivAt hG r).deriv

/-- The second derivative of a solution: the differential equation. -/
theorem IsRadialOrbit.deriv_deriv_eq (hf : IsRadialOrbit d G a f) (hG : Continuous G)
    (hd : 1 ≤ d) : deriv (deriv f) = fun r => G (f r) - (d - 1) * radialMean d G f r := by
  rw [hf.deriv_eq hG]
  exact funext fun r => (hf.hasDerivAt_velocity hG hd r).deriv

/-- A solution is twice continuously differentiable, also at the singular point. -/
theorem IsRadialOrbit.contDiff_two (hf : IsRadialOrbit d G a f) (hG : Continuous G)
    (hd : 1 ≤ d) : ContDiff ℝ 2 f := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun r => (hf.hasDerivAt hG r).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r => ?_, ?_⟩
  · rw [hf.deriv_eq hG]
    exact (hf.hasDerivAt_velocity hG hd r).differentiableAt
  · rw [hf.deriv_deriv_eq hG hd]
    exact (hG.comp hf.continuous).sub
      (continuous_const.mul (continuous_radialMean hG hf.continuous))

/-- **An equilibrium is not reached in finite radius**: a solution that is at rest at a zero `c` of
`G` at some `r₀ > 0` started there. -/
theorem IsRadialOrbit.eq_of_equilibrium (hf : IsRadialOrbit d G a f) (hG : LipschitzWith K G)
    (hd : 1 ≤ d) {c r₀ : ℝ} (hc : G c = 0) (hr₀ : 0 < r₀) (h0 : f r₀ = c)
    (h1 : radialMean d G f r₀ = 0) : a = c := by
  set v := fun r => r * radialMean d G f r with hv
  have hdf := hf.hasDerivAt hG.continuous
  have hdv := hf.hasDerivAt_velocity hG.continuous hd
  have hd1 : (0 : ℝ) ≤ d - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have key : ∀ ε ∈ Ioc 0 r₀, f ε = c := by
    intro ε hε
    set C : ℝ := 1 + K + 2 * (d - 1) / ε with hC
    set H := fun r => ((f r - c) ^ 2 + v r ^ 2) * exp (C * r) with hH
    have hdH : ∀ r, HasDerivAt H
        ((2 * (f r - c) * v r + 2 * v r * (G (f r) - (d - 1) * radialMean d G f r)
          + C * ((f r - c) ^ 2 + v r ^ 2)) * exp (C * r)) r := by
      intro r
      have h := ((((hdf r).sub_const c).pow 2).add ((hdv r).pow 2)).mul
        ((hasDerivAt_id r).const_mul C).exp
      refine h.congr_deriv ?_
      simp only [Pi.add_apply, Pi.pow_apply, id_eq, hv]
      push_cast
      ring
    have hmono : MonotoneOn H (Icc ε r₀) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun r _ => (hdH r).continuousAt.continuousWithinAt)
        (fun r _ => (hdH r).hasDerivWithinAt) fun r hr => mul_nonneg ?_ (exp_pos _).le
      rw [interior_Icc] at hr
      have hr0 : 0 < r := hε.1.trans hr.1
      have hGf : |G (f r)| ≤ K * |f r - c| := by
        have h := hG.dist_le_mul (f r) c
        rwa [Real.dist_eq, Real.dist_eq, hc, sub_zero] at h
      have h2 : 2 * |f r - c| * |v r| ≤ (f r - c) ^ 2 + v r ^ 2 := by
        have := two_mul_le_add_sq |f r - c| |v r|
        rwa [sq_abs, sq_abs] at this
      have h3 : -(2 * |f r - c| * |v r|) ≤ 2 * (f r - c) * v r := by
        have := neg_abs_le (2 * (f r - c) * v r)
        rwa [abs_mul, abs_mul, abs_two] at this
      have h4 : -(K * (2 * |f r - c| * |v r|)) ≤ 2 * v r * G (f r) := by
        have h5 := neg_abs_le (2 * v r * G (f r))
        rw [abs_mul, abs_mul, abs_two] at h5
        have h6 := mul_le_mul_of_nonneg_left hGf (by positivity : 0 ≤ 2 * |v r|)
        linarith
      have h7 : 2 * v r * ((d - 1) * radialMean d G f r) ≤ 2 * (d - 1) / ε * v r ^ 2 := by
        have e : 2 * v r * ((d - 1) * radialMean d G f r) = 2 * (d - 1) / r * v r ^ 2 := by
          rw [hv]
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) hε.1 hr.1.le) (sq_nonneg _)
      have h8 : 0 ≤ 2 * (d - 1) / ε * (f r - c) ^ 2 := by
        have := hε.1
        positivity
      have h9 := mul_le_mul_of_nonneg_left h2 K.coe_nonneg
      rw [hC]
      nlinarith
    have h := hmono (left_mem_Icc.2 hε.2) (right_mem_Icc.2 hε.2) hε.2
    have e : H r₀ = 0 := by
      simp only [hH, hv, h0, h1, sub_self, mul_zero, zero_pow two_ne_zero, add_zero, zero_mul]
    rw [e] at h
    have h' : (f ε - c) ^ 2 + v ε ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left h (exp_pos _)
    have h'' : (f ε - c) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (v ε)]) (sq_nonneg _)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h'')
  have h : Tendsto f (𝓝[>] 0) (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hr₀] with ε hε
    exact (key ε hε).symm
  have h' : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.continuous.continuousAt.continuousWithinAt
  rw [← hf.apply_zero]
  exact tendsto_nhds_unique h' h

end PhysicsMath.Mathematics

module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weyl's equidistribution theorem for translations of a torus

If `n · ω ≠ 0` for every integer vector `n ≠ 0`, the average over `0 ≤ s ≤ t` of a continuous
function along `θ + sω` on the torus `(ℝ/ℤ)^d` tends to the mean value of the function, for
**every** starting point `θ`. Pure mathematics; no physical assumption is used.

## Main results
- `integral_mFourier`: the mean value of a character
- `tendsto_average_torus_translation`
-/

@[expose] public section

open MeasureTheory Filter UnitAddTorus Real
open scoped Topology

namespace PhysicsMath.Mathematics

variable {d : Type*} [Fintype d]

/-- A character of the torus is multiplicative under translations. -/
theorem mFourier_apply_add (n : d → ℤ) (x y : UnitAddTorus d) :
    mFourier n (x + y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, ← Finset.prod_mul_distrib, Pi.add_apply,
    AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- A character at the class of a real vector. -/
theorem mFourier_apply_coe (n : d → ℤ) (a : d → ℝ) :
    mFourier n (fun i => (a i : UnitAddCircle))
      = Complex.exp (2 * π * Complex.I * ∑ i, (n i : ℂ) * a i) := by
  simp only [mFourier, ContinuousMap.coe_mk, AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one,
    Finset.mul_sum, Complex.exp_sum, mul_assoc]

/-- The torus has the total volume one. -/
theorem volume_real_univ_unitAddTorus : volume.real (Set.univ : Set (UnitAddTorus d)) = 1 := by
  simp [measureReal_def, volume_pi, Measure.pi_univ, AddCircle.measure_univ]

/-- The mean value of a character is `1` for `n = 0` and `0` otherwise. -/
theorem integral_mFourier [DecidableEq d] (n : d → ℤ) :
    ∫ x, mFourier n x = if n = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h, mFourier_zero, volume_real_univ_unitAddTorus]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have hi' : (n i : ℂ) ≠ 0 := by exact_mod_cast (show n i ≠ 0 from hi)
  -- a translation that changes the sign of the character
  set v : d → ℝ := Pi.single i (1 / (2 * n i)) with hv
  have hchar : mFourier n (fun j => (v j : UnitAddCircle)) = -1 := by
    rw [mFourier_apply_coe, Finset.sum_eq_single i (fun j _ hj => by simp [hv, hj]) (by simp),
      ← Complex.exp_pi_mul_I]
    congr 1
    rw [hv, Pi.single_eq_same]
    push_cast
    field_simp
  have h1 := integral_add_right_eq_self (μ := volume) (fun x => mFourier n x)
    fun j => (v j : UnitAddCircle)
  simp only [mFourier_apply_add, hchar, mul_neg_one, integral_neg] at h1
  exact neg_eq_self.1 h1

private theorem tendsto_average_exp {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * ∫ s in (0 : ℝ)..t, Complex.exp (c * Complex.I * s))
      atTop (𝓝 0) := by
  have hcI : (c : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hc) Complex.I_ne_zero
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := 2 / |c|) |>.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h1 : ‖Complex.exp (c * Complex.I * t)‖ = 1 := by
    rw [mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖∫ s in (0 : ℝ)..t, Complex.exp (c * Complex.I * s)‖ ≤ 2 / |c| := by
    rw [integral_exp_mul_complex hcI, norm_div, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [h1, norm_one, one_add_one_eq_two]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le, id, inv_mul_eq_div]
  gcongr

/-- **Weyl's theorem**: for frequencies without integer relations the time average of every
continuous function along the translation tends to its mean value, for every starting point. -/
theorem tendsto_average_torus_translation {ω : d → ℝ}
    (hω : ∀ n : d → ℤ, n ≠ 0 → ∑ i, (n i : ℝ) * ω i ≠ 0) (f : C(UnitAddTorus d, ℂ))
    (θ : UnitAddTorus d) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹
        * ∫ s in (0 : ℝ)..t, f (θ + fun i => ((s * ω i : ℝ) : UnitAddCircle)))
      atTop (𝓝 (∫ x, f x)) := by
  classical
  set γ : ℝ → UnitAddTorus d := fun s => θ + fun i => ((s * ω i : ℝ) : UnitAddCircle) with hγ
  have hγc : Continuous γ :=
    continuous_const.add <| continuous_pi fun i =>
      (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_id.mul continuous_const)
  set A : C(UnitAddTorus d, ℂ) → ℝ → ℂ :=
    fun g t => (t : ℂ)⁻¹ * ∫ s in (0 : ℝ)..t, g (γ s) with hA
  have hint : ∀ (g : C(UnitAddTorus d, ℂ)) (t : ℝ),
      IntervalIntegrable (fun s => g (γ s)) volume 0 t :=
    fun g t => (g.continuous.comp hγc).intervalIntegrable _ _
  have hintμ : ∀ g : C(UnitAddTorus d, ℂ), Integrable g volume :=
    fun g => g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the characters
  have hchar : ∀ n, Tendsto (A (mFourier n)) atTop (𝓝 (∫ x, mFourier n x)) := by
    intro n
    rw [integral_mFourier]
    split_ifs with h
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      simp [hA, h, mFourier_zero, ht.ne']
    have hc : 2 * π * ∑ i, (n i : ℝ) * ω i ≠ 0 := mul_ne_zero two_pi_pos.ne' (hω n h)
    have he : ∀ s, mFourier n (γ s) = mFourier n θ
        * Complex.exp ((2 * π * ∑ i, (n i : ℝ) * ω i : ℝ) * Complex.I * s) := by
      intro s
      rw [hγ, mFourier_apply_add, mFourier_apply_coe]
      congr 2
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    have := (tendsto_average_exp hc).const_mul (mFourier n θ)
    rw [mul_zero] at this
    refine this.congr fun t => ?_
    simp only [hA, he, intervalIntegral.integral_const_mul]
    ring
  -- linear combinations of characters
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (mFourier (d := d))),
      Tendsto (A g) atTop (𝓝 (∫ x, g x)) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n, rfl⟩ := hg
      exact hchar n
    | zero => simp [hA]
    | add g h _ _ ihg ihh =>
      simp only [add_apply]
      rw [integral_add (hintμ g) (hintμ h)]
      refine (ihg.add ihh).congr fun t => ?_
      simp only [hA, add_apply]
      rw [intervalIntegral.integral_add (hint g t) (hint h t), mul_add]
    | smul c g _ ih =>
      simp only [smul_apply]
      rw [integral_smul, smul_eq_mul]
      refine (ih.const_mul c).congr fun t => ?_
      simp only [hA, smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
      ring
  -- uniform approximation
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hf : f ∈ closure (Submodule.span ℂ (Set.range (mFourier (d := d))) :
      Set C(UnitAddTorus d, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / 3) (by positivity)
  rw [dist_eq_norm] at hfg
  have hpt : ∀ x, ‖f x - g x‖ ≤ ε / 3 := fun x =>
    ((f - g).norm_coe_le_norm x).trans hfg.le
  have hmean : ‖(∫ x, f x) - ∫ x, g x‖ ≤ ε / 3 := by
    rw [← integral_sub (hintμ f) (hintμ g)]
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ hpt)).trans_eq
      (by rw [volume_real_univ_unitAddTorus, mul_one])
  filter_upwards [Metric.tendsto_nhds.1 (hspan g hg) (ε / 3) (by positivity),
    eventually_gt_atTop 0] with t h1 ht
  have h2 : ‖A f t - A g t‖ ≤ ε / 3 := by
    simp only [hA]
    rw [← mul_sub, ← intervalIntegral.integral_sub (hint f t) (hint g t), norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg ht.le, inv_mul_le_iff₀ ht]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => hpt (γ s)).trans_eq ?_
    rw [sub_zero, abs_of_pos ht, mul_comm]
  rw [dist_eq_norm] at h1 ⊢
  have key : A f t - ∫ x, f x
      = (A f t - A g t) + (A g t - ∫ x, g x) - ((∫ x, f x) - ∫ x, g x) := by ring
  change ‖A f t - ∫ x, f x‖ < ε
  rw [key]
  refine (norm_sub_le _ _).trans_lt ?_
  exact ((add_le_add (norm_add_le _ _) le_rfl).trans_lt (by linarith))

end PhysicsMath.Mathematics

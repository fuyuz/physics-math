module

public import PhysicsMath.Mathematics.AiryOscillation
public import PhysicsMath.Mathematics.LiouvilleGreen

/-!
# The error of the asymptotic formula for the function of Airy

The approximation of Liouville and Green with the momentum `√x` bounds the error of the
oscillating formula for **all** `x > 0`:
`|√π x^{1/4} Ai (-x) - cos (ζ - π/4)| ≤ e^{5/(36 ζ)} - 1`, `ζ = (2/3) x^{3/2}`,
and the same for the derivative with respect to `ζ`. No physical assumption is used.

## Main results
- `abs_airy_neg_sub_le`: **the bound of the error**

## References
- F. W. J. Olver, *Error bounds for the Liouville–Green (or WKB) approximation*, Proc. Camb. Phil.
  Soc. **57**, 790 (1961)
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace PhysicsMath.Mathematics

/-- The momentum `√x` of the equation `y'' = -x y` on `[a, b]`, `a > 0`. -/
noncomputable def airyMomentum {a b : ℝ} (ha : 0 < a) : SmoothPositive a b :=
  .sqrt (fun x => x) (fun _ => 1) (fun _ => 0) continuous_id (fun x _ => hasDerivAt_id x)
    (fun x _ => hasDerivAt_const x 1) continuousOn_const fun _ hx => ha.trans_le hx.1

private theorem airyMomentum_data {a b t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (airyMomentum (b := b) ha).p t = √t ∧
      (airyMomentum (b := b) ha).amp t = (t ^ (1 / 4 : ℝ))⁻¹ ∧
      (airyMomentum (b := b) ha).damp t = -((t ^ (1 / 4 : ℝ))⁻¹ / (4 * t)) ∧
      (airyMomentum (b := b) ha).amp t * (airyMomentum (b := b) ha).ddamp t
        = 5 / (16 * √t ^ 5) := by
  have hq : t ^ (1 / 4 : ℝ) = √(√t) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    norm_num
  have h1 : 0 < √t := Real.sqrt_pos.2 ht
  have h2 : 0 < √(√t) := Real.sqrt_pos.2 h1
  have e2 : √(√t) ^ 2 = √t := Real.sq_sqrt h1.le
  have e1 : √t ^ 2 = t := Real.sq_sqrt ht.le
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [SmoothPositive.amp, airyMomentum, SmoothPositive.sqrt, hq]
  · simp only [SmoothPositive.damp, airyMomentum, SmoothPositive.sqrt, hq]
    generalize hr : √(√t) = r at *
    generalize hs : √t = s at *
    subst e1
    field_simp
    ring
  · simp only [SmoothPositive.amp, SmoothPositive.ddamp, airyMomentum, SmoothPositive.sqrt]
    generalize hr : √(√t) = r at *
    generalize hs : √t = s at *
    subst e1
    rw [← e2]
    have hr0 : r ≠ 0 := h2.ne'
    field_simp
    ring

/-- The bound between `x` and a far point `b`, in terms of the error at `b`. -/
private theorem airy_neg_bound_from {x b : ℝ} (hx : 0 < x) (hb : x ≤ b) :
    let δ := |√π * b ^ (1 / 4 : ℝ) * airy (-b) - Real.cos (airyZeta b - π / 4)|
      + |√π * ((b ^ (1 / 4 : ℝ))⁻¹ * airy' (-b)
          - (b ^ (1 / 4 : ℝ))⁻¹ / (4 * b) * airy (-b)) - Real.sin (airyZeta b - π / 4)|
    let e := (1 + δ) * Real.exp (5 / 24 * ((√x ^ 3)⁻¹ - (√b ^ 3)⁻¹)) - 1
    |√π * x ^ (1 / 4 : ℝ) * airy (-x) - Real.cos (airyZeta x - π / 4)| ≤ e ∧
      |√π * ((x ^ (1 / 4 : ℝ))⁻¹ * airy' (-x) - (x ^ (1 / 4 : ℝ))⁻¹ / (4 * x) * airy (-x))
        - Real.sin (airyZeta x - π / 4)| ≤ e := by
  intro δ e
  have hb0 : 0 < b := hx.trans_le hb
  set P := airyMomentum (b := b) hx with hP
  -- the momentum and the solution in the mirrored variable `s = -t`
  set Q := P.reflect with hQ
  set χ : ℝ → ℝ := fun s => √π * airy s with hχ
  set ξ : ℝ → ℝ := fun s => √π * airy' s
  have dχ : ∀ s ∈ Icc (-b) (-x), HasDerivAt χ (ξ s) s := fun s _ =>
    (hasDerivAt_airy s).const_mul _
  have dξ : ∀ s ∈ Icc (-b) (-x), HasDerivAt ξ (-(Q.p s / 1) ^ 2 • χ s) s := fun s hs => by
    refine ((hasDerivAt_airy' s).const_mul √π).congr_deriv ?_
    have hs0 : 0 ≤ -s := neg_nonneg.2 (hs.2.trans (neg_nonpos.2 hx.le))
    have e : Q.p s = √(-s) := rfl
    rw [e, div_one, Real.sq_sqrt hs0, smul_eq_mul]
    simp only [hχ]
    ring
  have mem : -x ∈ Icc (-b) (-x) := ⟨neg_le_neg hb, le_rfl⟩
  have main := Q.norm_sub_wave_le (ψ := χ) (φ := ξ) (K := 1) one_pos dχ dξ
    (Real.cos (airyZeta b - π / 4)) (Real.sin (airyZeta b - π / 4)) (fun θ => by
      rw [smul_eq_mul, smul_eq_mul, ← Real.cos_sub, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _) (-x) mem
  -- the phase
  have act : ∀ t ∈ Icc x b, P.action t = airyZeta t - airyZeta x := fun t ht => by
    have i : ∫ u in x..t, P.p u = ∫ u in x..t, √u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rfl
    rw [SmoothPositive.action, i]
    simp only [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num)), airyZeta, airyZeta]
    norm_num
    ring
  have hxb : x ∈ Icc x b := ⟨le_rfl, hb⟩
  have hbb : b ∈ Icc x b := ⟨hb, le_rfl⟩
  have phase : Q.action (-x) = airyZeta b - airyZeta x := by
    rw [hQ, P.reflect_action, act b hbb, P.action_left, sub_zero]
  have ctl : ∀ t ∈ Icc x b, P.control t = 5 / 24 * ((√x ^ 3)⁻¹ - (√t ^ 3)⁻¹) := fun t ht => by
    have d : ∀ u ∈ uIcc x t, HasDerivAt (fun u => -(5 / 24) * (√u ^ 3)⁻¹)
        |P.amp u * P.ddamp u| u := by
      intro u hu
      rw [uIcc_of_le ht.1] at hu
      have hu0 : 0 < u := hx.trans_le hu.1
      have hs : 0 < √u := Real.sqrt_pos.2 hu0
      rw [(airyMomentum_data hx hu0).2.2.2, abs_of_pos (by positivity)]
      refine ((((Real.hasDerivAt_sqrt hu0.ne').pow 3).fun_inv
        (pow_ne_zero 3 hs.ne')).const_mul (-(5 / 24))).congr_deriv ?_
      simp only [Pi.pow_apply]
      field_simp
      ring
    have int : IntervalIntegrable (fun u => |P.amp u * P.ddamp u|) volume x t :=
      (P.continuousOn_amp_mul_ddamp.abs.mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    rw [SmoothPositive.control, intervalIntegral.integral_eq_sub_of_hasDerivAt d int]
    ring
  have ctl' : Q.control (-x) = 5 / 24 * ((√x ^ 3)⁻¹ - (√b ^ 3)⁻¹) := by
    rw [hQ, P.reflect_control hxb, ctl b hbb, ctl x hxb]
    ring
  -- the values of `u` and `du/dθ`
  have val : ∀ t ∈ Icc x b, Q.scaled χ (-t) = √π * t ^ (1 / 4 : ℝ) * airy (-t) ∧
      (1 : ℝ) • Q.scaledDeriv χ ξ (-t)
        = √π * ((t ^ (1 / 4 : ℝ))⁻¹ * airy' (-t)
          - (t ^ (1 / 4 : ℝ))⁻¹ / (4 * t) * airy (-t)) := fun t ht => by
    have t0 : 0 < t := hx.trans_le ht.1
    obtain ⟨-, ha, hd, -⟩ := airyMomentum_data (b := b) hx t0
    have qa : Q.amp (-t) = (t ^ (1 / 4 : ℝ))⁻¹ := by
      rw [hQ, P.reflect_amp, neg_neg, hP, ha]
    have qd : Q.damp (-t) = (t ^ (1 / 4 : ℝ))⁻¹ / (4 * t) := by
      rw [hQ, P.reflect_damp, neg_neg, hP, hd, neg_neg]
    constructor
    · rw [Q.scaled_eq_inv_amp, qa, inv_inv]
      simp only [hχ, smul_eq_mul]
      ring
    · rw [one_smul, SmoothPositive.scaledDeriv, qa, qd]
      simp only [hχ, ξ, smul_eq_mul]
      ring
  have e1 : -Real.sin ((airyZeta b - airyZeta x) / 1) • Real.cos (airyZeta b - π / 4)
      + Real.cos ((airyZeta b - airyZeta x) / 1) • Real.sin (airyZeta b - π / 4)
      = Real.sin (airyZeta x - π / 4) := by
    have h : airyZeta x - π / 4 = airyZeta b - π / 4 - (airyZeta b - airyZeta x) := by ring
    rw [h, Real.sin_sub (airyZeta b - π / 4), div_one, smul_eq_mul, smul_eq_mul]
    ring
  have e0 : Real.cos ((airyZeta b - airyZeta x) / 1) • Real.cos (airyZeta b - π / 4)
      + Real.sin ((airyZeta b - airyZeta x) / 1) • Real.sin (airyZeta b - π / 4)
      = Real.cos (airyZeta x - π / 4) := by
    have h : airyZeta x - π / 4 = airyZeta b - π / 4 - (airyZeta b - airyZeta x) := by ring
    rw [h, Real.cos_sub (airyZeta b - π / 4), div_one, smul_eq_mul, smul_eq_mul]
    ring
  rw [phase, e0, e1, ctl', one_mul, (val b hbb).1, (val b hbb).2, (val x hxb).1,
    (val x hxb).2] at main
  simpa only [Real.norm_eq_abs] using main

/-- **The error bound of Liouville and Green for the function of Airy** (Olver): for all `x > 0`,
with `ζ = (2/3) x^{3/2}`, both `|√π x^{1/4} Ai (-x) - cos (ζ - π/4)|` and the corresponding
difference for the derivative with respect to `ζ` are at most `e^{5/(36 ζ)} - 1`. -/
theorem abs_airy_neg_sub_le {x : ℝ} (hx : 0 < x) :
    |√π * x ^ (1 / 4 : ℝ) * airy (-x) - Real.cos (airyZeta x - π / 4)|
        ≤ Real.exp (5 / (36 * airyZeta x)) - 1 ∧
      |√π * ((x ^ (1 / 4 : ℝ))⁻¹ * airy' (-x) - (x ^ (1 / 4 : ℝ))⁻¹ / (4 * x) * airy (-x))
          - Real.sin (airyZeta x - π / 4)| ≤ Real.exp (5 / (36 * airyZeta x)) - 1 := by
  have hE : 5 / (36 * airyZeta x) = 5 / 24 * (√x ^ 3)⁻¹ := by
    have e : x ^ (3 / 2 : ℝ) = √x ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    have : 0 < √x := Real.sqrt_pos.2 hx
    rw [airyZeta, e]
    field_simp
    ring
  set δ := fun b => |√π * b ^ (1 / 4 : ℝ) * airy (-b) - Real.cos (airyZeta b - π / 4)|
      + |√π * ((b ^ (1 / 4 : ℝ))⁻¹ * airy' (-b)
          - (b ^ (1 / 4 : ℝ))⁻¹ / (4 * b) * airy (-b)) - Real.sin (airyZeta b - π / 4)| with hδ
  have dlim : Tendsto δ atTop (𝓝 0) := by
    have h1 := tendsto_airy_neg.abs
    have small : Tendsto (fun b : ℝ => √π * (b ^ (1 / 4 : ℝ))⁻¹ / (4 * b) * airy (-b))
        atTop (𝓝 0) := by
      -- it is the bounded function `√π b^{1/4} Ai (-b)` times `b^{-3/2}/4`
      have bdd : ∀ᶠ b in atTop, |√π * b ^ (1 / 4 : ℝ) * airy (-b)| ≤ 2 := by
        filter_upwards [h1.eventually_lt_const (show |(0 : ℝ)| < 1 by simp)] with b hb
        have := abs_sub_abs_le_abs_sub (√π * b ^ (1 / 4 : ℝ) * airy (-b))
          (Real.cos (airyZeta b - π / 4))
        linarith [Real.abs_cos_le_one (airyZeta b - π / 4)]
      refine squeeze_zero_norm' (a := fun b : ℝ => 2 * b⁻¹) ?_
        (by simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ))
      filter_upwards [bdd, eventually_ge_atTop 1] with b hb h1b
      have b0 : 0 < b := one_pos.trans_le h1b
      have q1 : 1 ≤ b ^ (1 / 4 : ℝ) := Real.one_le_rpow h1b (by norm_num)
      have q0 : 0 < b ^ (1 / 4 : ℝ) := one_pos.trans_le q1
      have e : √π * (b ^ (1 / 4 : ℝ))⁻¹ / (4 * b) * airy (-b)
          = (√π * b ^ (1 / 4 : ℝ) * airy (-b)) * (((b ^ (1 / 4 : ℝ)) ^ 2)⁻¹ * (4 * b)⁻¹) := by
        field_simp
      have le : ((b ^ (1 / 4 : ℝ)) ^ 2)⁻¹ * (4 * b)⁻¹ ≤ b⁻¹ := by
        refine (mul_le_of_le_one_left (inv_nonneg.2 (by positivity))
          (inv_le_one_of_one_le₀ (one_le_pow₀ q1))).trans ?_
        exact inv_anti₀ b0 (by linarith)
      rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (a := _ * (4 * b)⁻¹) (by positivity)]
      exact mul_le_mul hb le (by positivity) zero_le_two
    have h2 := (tendsto_airy'_neg.sub small).abs
    rw [sub_zero, abs_zero] at h2
    rw [abs_zero] at h1
    have := h1.add h2
    rw [add_zero] at this
    refine this.congr fun b => ?_
    simp only [hδ]
    congr 2
    ring
  have s3 : Tendsto (fun b : ℝ => (√b ^ 3)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop three_ne_zero).comp Real.tendsto_sqrt_atTop).inv_tendsto_atTop
  have elim : Tendsto (fun b => (1 + δ b) * Real.exp (5 / 24 * ((√x ^ 3)⁻¹ - (√b ^ 3)⁻¹)) - 1)
      atTop (𝓝 (Real.exp (5 / (36 * airyZeta x)) - 1)) := by
    have h := ((dlim.const_add 1).mul (((s3.const_sub ((√x ^ 3)⁻¹)).const_mul
      (5 / 24)).rexp)).sub_const 1
    rwa [add_zero, one_mul, sub_zero, ← hE] at h
  have ev := eventually_ge_atTop x
  exact ⟨ge_of_tendsto elim (ev.mono fun b hb => (airy_neg_bound_from hx hb).1),
    ge_of_tendsto elim (ev.mono fun b hb => (airy_neg_bound_from hx hb).2)⟩

end PhysicsMath.Mathematics

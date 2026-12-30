module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The equation `f'' = m f` on an interval and on a half line

Uniqueness on an interval from the data at either end, and the solutions on a half line that tend
to zero. Pure analysis; no physical assumption is used.

## Main results
- `eqOn_of_deriv_deriv_eq_mul_left`, `eqOn_of_deriv_deriv_eq_mul_right`
- `eqOn_zero_of_deriv_deriv_eq_mul`: for `m ≤ 0` a solution on `(-∞, 0]` that tends to zero
  vanishes
- `eqOn_exp_of_deriv_deriv_eq_sq_mul`: for `m = κ²` it is `f 0 · e^{κz}`
-/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace PhysicsMath.Mathematics

variable {f g : ℝ → ℝ} {m a b κ : ℝ}

/-- The equation holds up to the ends of the interval. -/
theorem deriv_deriv_eq_mul_Icc (hf : ContDiff ℝ 2 f) (hab : a < b)
    (h : ∀ t ∈ Ioo a b, deriv (deriv f) t = m * f t) :
    ∀ t ∈ Icc a b, deriv (deriv f) t = m * f t := by
  have h1 : Continuous (deriv (deriv f)) := (hf.deriv' (n := 1)).continuous_deriv le_rfl
  rw [← closure_Ioo hab.ne]
  exact EqOn.closure h h1 (continuous_const.mul hf.continuous)

private theorem hasDerivAt_pair (hf : ContDiff ℝ 2 f) {t : ℝ}
    (h : deriv (deriv f) t = m * f t) :
    HasDerivAt (fun s => (f s, deriv f s)) (deriv f t, m * f t) t := by
  rw [← h]
  exact ((hf.differentiable two_ne_zero t).hasDerivAt).prodMk
    ((hf.deriv' (n := 1)).differentiable one_ne_zero t).hasDerivAt

private theorem lipschitz_field (m : ℝ) :
    ∃ K, LipschitzWith K fun p : ℝ × ℝ => (p.2, m * p.1) :=
  ⟨_, ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (m • ContinuousLinearMap.fst ℝ ℝ ℝ)).lipschitzWith⟩

private theorem continuous_pair (hf : ContDiff ℝ 2 f) : Continuous fun s => (f s, deriv f s) :=
  hf.continuous.prodMk (hf.continuous_deriv (by norm_num))

/-- Two solutions with the same value and slope at the left end agree on the interval. -/
theorem eqOn_of_deriv_deriv_eq_mul_left (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hab : a < b)
    (ef : ∀ t ∈ Ioo a b, deriv (deriv f) t = m * f t)
    (eg : ∀ t ∈ Ioo a b, deriv (deriv g) t = m * g t) (h0 : f a = g a)
    (h1 : deriv f a = deriv g a) :
    EqOn f g (Icc a b) ∧ EqOn (deriv f) (deriv g) (Icc a b) := by
  obtain ⟨K, hK⟩ := lipschitz_field m
  have h := ODE_solution_unique_of_mem_Icc_right (v := fun _ (p : ℝ × ℝ) => (p.2, m * p.1))
    (s := fun _ => univ) (K := K) (a := a) (b := b) (fun _ _ => hK.lipschitzOnWith)
    (continuous_pair hf).continuousOn
    (fun t ht => (hasDerivAt_pair hf (deriv_deriv_eq_mul_Icc hf hab ef t
      (Ico_subset_Icc_self ht))).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (continuous_pair hg).continuousOn
    (fun t ht => (hasDerivAt_pair hg (deriv_deriv_eq_mul_Icc hg hab eg t
      (Ico_subset_Icc_self ht))).hasDerivWithinAt) (fun _ _ => mem_univ _) (by simp [h0, h1])
  exact ⟨fun t ht => congrArg Prod.fst (h ht), fun t ht => congrArg Prod.snd (h ht)⟩

/-- Two solutions with the same value and slope at the right end agree on the interval. -/
theorem eqOn_of_deriv_deriv_eq_mul_right (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hab : a < b)
    (ef : ∀ t ∈ Ioo a b, deriv (deriv f) t = m * f t)
    (eg : ∀ t ∈ Ioo a b, deriv (deriv g) t = m * g t) (h0 : f b = g b)
    (h1 : deriv f b = deriv g b) : EqOn f g (Icc a b) := by
  obtain ⟨K, hK⟩ := lipschitz_field m
  have h := ODE_solution_unique_of_mem_Icc_left (v := fun _ (p : ℝ × ℝ) => (p.2, m * p.1))
    (s := fun _ => univ) (K := K) (a := a) (b := b) (fun _ _ => hK.lipschitzOnWith)
    (continuous_pair hf).continuousOn
    (fun t ht => (hasDerivAt_pair hf (deriv_deriv_eq_mul_Icc hf hab ef t
      (Ioc_subset_Icc_self ht))).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (continuous_pair hg).continuousOn
    (fun t ht => (hasDerivAt_pair hg (deriv_deriv_eq_mul_Icc hg hab eg t
      (Ioc_subset_Icc_self ht))).hasDerivWithinAt) (fun _ _ => mem_univ _) (by simp [h0, h1])
  exact fun t ht => congrArg Prod.fst (h ht)

/-- A solution on the half line that agrees at `0` with a solution everywhere agrees with it on the
whole half line. -/
private theorem eqOn_Iic (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ef : ∀ t < 0, deriv (deriv f) t = m * f t) (eg : ∀ t, deriv (deriv g) t = m * g t)
    (h0 : f 0 = g 0) (h1 : deriv f 0 = deriv g 0) : EqOn f g (Iic 0) := by
  intro t ht
  have hlt : t - 1 < 0 := by linarith [mem_Iic.1 ht]
  exact eqOn_of_deriv_deriv_eq_mul_right hf hg hlt (fun s hs => ef s hs.2) (fun s _ => eg s) h0 h1
    ⟨by linarith, ht⟩

private theorem hasDerivAt_mul_id (κ t : ℝ) : HasDerivAt (fun t => κ * t) κ t := by
  simpa using (hasDerivAt_id t).const_mul κ

/-- For `m ≤ 0` a solution on the negative half line that tends to zero at `-∞` vanishes. -/
theorem eqOn_zero_of_deriv_deriv_eq_mul (hf : ContDiff ℝ 2 f) (hm : m ≤ 0)
    (ef : ∀ t < 0, deriv (deriv f) t = m * f t) (hlim : Tendsto f atBot (𝓝 0)) :
    EqOn f 0 (Iic 0) := by
  set A := f 0 with hA
  set B := deriv f 0 with hB
  -- evaluating along sequences that run to `-∞`
  have hseq : ∀ (g : ℝ → ℝ) (u : ℕ → ℝ), Tendsto u atTop atTop → (∀ n, 0 ≤ u n) → EqOn f g (Iic 0) →
      Tendsto (fun n => g (-u n)) atTop (𝓝 0) := by
    intro g u hu hu0 he
    refine (hlim.comp (tendsto_neg_atTop_atBot.comp hu)).congr fun n => ?_
    exact he (mem_Iic.2 (neg_nonpos.2 (hu0 n)))
  rcases hm.eq_or_lt with rfl | hm
  · set g : ℝ → ℝ := fun t => A + B * t with hg
    have hd : deriv g = fun _ => B :=
      funext fun t => ((hasDerivAt_mul_id B t).const_add A).deriv
    have he : EqOn f g (Iic 0) := eqOn_Iic (m := 0) hf (by rw [hg]; fun_prop) ef
      (fun t => by simp [hd]) (by simp [hg, hA]) (by rw [hd, hB])
    have h1 := hseq g (fun n => n) tendsto_natCast_atTop_atTop (fun n => n.cast_nonneg) he
    have h2 := h1.comp (tendsto_add_atTop_nat 1)
    have hB0 : B = 0 := by
      have h3 : Tendsto (fun _ : ℕ => -B) atTop (𝓝 (0 - 0)) := by
        refine (h2.sub h1).congr fun n => ?_
        simp only [Function.comp_apply, hg, Nat.cast_add, Nat.cast_one]
        ring
      rw [sub_zero] at h3
      exact neg_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h3)
    have hA0 : A = 0 := by
      refine tendsto_nhds_unique (tendsto_const_nhds (f := atTop) (x := A)) (h1.congr fun n => ?_)
      simp [hg, hB0]
    exact fun t ht => (he ht).trans (by simp [hg, hA0, hB0])
  · set ω := √(-m) with hω
    have hω0 : 0 < ω := sqrt_pos.2 (neg_pos.2 hm)
    have hω2 : ω ^ 2 = -m := sq_sqrt (neg_pos.2 hm).le
    set g : ℝ → ℝ := fun t => A * cos (ω * t) + B / ω * sin (ω * t) with hg
    have hd : ∀ t, HasDerivAt g (-(A * ω) * sin (ω * t) + B * cos (ω * t)) t := by
      intro t
      refine (((hasDerivAt_mul_id ω t).cos.const_mul A).add
        ((hasDerivAt_mul_id ω t).sin.const_mul (B / ω))).congr_deriv ?_
      field_simp
    have hd' : deriv g = fun t => -(A * ω) * sin (ω * t) + B * cos (ω * t) :=
      funext fun t => (hd t).deriv
    have hdd : ∀ t, deriv (deriv g) t = m * g t := by
      intro t
      rw [hd']
      refine ((((hasDerivAt_mul_id ω t).sin.const_mul (-(A * ω))).add
        ((hasDerivAt_mul_id ω t).cos.const_mul B)).congr_deriv ?_).deriv
      have hm' : m = -ω ^ 2 := by rw [hω2, neg_neg]
      simp only [hg, hm']
      field_simp
      ring
    have he : EqOn f g (Iic 0) := eqOn_Iic hf (by rw [hg]; fun_prop) ef hdd (by simp [hg, hA])
      (by rw [hd']; simp [hB])
    have hper : Tendsto (fun n : ℕ => (n : ℝ) * (2 * π / ω)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    have hA0 : A = 0 := by
      have h1 := hseq g _ hper (fun n => by positivity) he
      refine tendsto_nhds_unique (tendsto_const_nhds (f := atTop) (x := A)) (h1.congr fun n => ?_)
      have h2 : ω * -((n : ℝ) * (2 * π / ω)) = -((n : ℝ) * (2 * π)) := by field_simp
      simp only [hg, h2, cos_neg, sin_neg, cos_nat_mul_two_pi]
      rw [show (n : ℝ) * (2 * π) = ((2 * n : ℕ) : ℝ) * π by push_cast; ring, sin_nat_mul_pi]
      ring
    have hB0 : B / ω = 0 := by
      have h1 := hseq g (fun n => (n : ℝ) * (2 * π / ω) + π / 2 / ω)
        (tendsto_atTop_add_const_right _ _ hper) (fun n => by positivity) he
      have h2 : Tendsto (fun _ : ℕ => -(B / ω)) atTop (𝓝 0) := by
        refine h1.congr fun n => ?_
        have h3 : ω * -((n : ℝ) * (2 * π / ω) + π / 2 / ω) = -(π / 2 + (n : ℝ) * (2 * π)) := by
          field_simp
          ring
        simp only [hg, h3, cos_neg, sin_neg, sin_add_nat_mul_two_pi, sin_pi_div_two, hA0]
        ring
      exact neg_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h2)
    exact fun t ht => (he ht).trans (by simp [hg, hA0, hB0])

/-- A solution of `f'' = κ² f` on the negative half line that tends to zero at `-∞` is
`f 0 · e^{κz}`. -/
theorem eqOn_exp_of_deriv_deriv_eq_sq_mul (hf : ContDiff ℝ 2 f) (hκ : 0 < κ)
    (ef : ∀ t < 0, deriv (deriv f) t = κ ^ 2 * f t) (hlim : Tendsto f atBot (𝓝 0)) :
    EqOn f (fun t => f 0 * exp (κ * t)) (Iic 0) := by
  set α := (f 0 + deriv f 0 / κ) / 2 with hα
  set β := (f 0 - deriv f 0 / κ) / 2 with hβ
  set g : ℝ → ℝ := fun t => α * exp (κ * t) + β * exp (-κ * t) with hg
  have hd : deriv g = fun t => α * κ * exp (κ * t) - β * κ * exp (-κ * t) := by
    refine funext fun t => (((hasDerivAt_mul_id κ t).exp.const_mul α).add
      ((hasDerivAt_mul_id (-κ) t).exp.const_mul β)).deriv.trans ?_
    ring
  have hdd : ∀ t, deriv (deriv g) t = κ ^ 2 * g t := by
    intro t
    rw [hd]
    refine ((((hasDerivAt_mul_id κ t).exp.const_mul (α * κ)).sub
      ((hasDerivAt_mul_id (-κ) t).exp.const_mul (β * κ))).congr_deriv ?_).deriv
    simp only [hg]
    ring
  have he : EqOn f g (Iic 0) := by
    refine eqOn_Iic hf (by rw [hg]; fun_prop) ef hdd ?_ ?_
    · simp only [hg, mul_zero, exp_zero, hα, hβ]
      ring
    · simp only [hd, mul_zero, exp_zero, hα, hβ]
      field_simp
      ring
  have hβ0 : β = 0 := by
    have h1 : Tendsto (fun t => f t - α * exp (κ * t)) atBot (𝓝 (0 - α * 0)) :=
      hlim.sub ((tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκ)).const_mul α)
    rw [mul_zero, sub_zero] at h1
    have h2 : Tendsto (fun _ : ℝ => |β|) atBot (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg β) ?_
        (by simpa using h1.abs)
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      have h3 : f t - α * exp (κ * t) = β * exp (-κ * t) := by
        rw [he (mem_Iic.2 ht)]
        simp only [hg]
        ring
      rw [h3, abs_mul, abs_exp]
      refine le_mul_of_one_le_right (abs_nonneg _) (one_le_exp ?_)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) ht
    exact abs_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h2)
  have hα0 : α = f 0 := by
    rw [hα]
    rw [hβ] at hβ0
    linear_combination -hβ0
  intro t ht
  rw [he ht]
  simp [hg, hβ0, hα0]

end PhysicsMath.Mathematics

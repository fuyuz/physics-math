module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.CosCoshBounds
public import PhysicsMath.Mathematics.LinearOscillator

/-!
# The sound of a clamped beam

Small transverse motion of a beam of length `L` with the mass `m` per length and the bending
stiffness `B`: `m ∂_t² y + B ∂_s⁴ y = 0`, clamped at `s = 0` and free at `s = L`. Standing waves
`Y(s) cos ωt` with `ω = √(B/m) k²` exist iff `cos kL cosh kL = -1`. The lowest `kL` lies between
`1.875` and `1.876`: the pitch falls as `1/L²`, and not as `1/L` as for a string.

## Physical assumptions
- **The Euler–Bernoulli beam** (an input that describes the system): the linear equation of motion
  `m y_tt + B y_ssss = 0`, with clamped end `y = y_s = 0` and free end `y_ss = y_sss = 0`. It
  is the small-angle limit of the elastica of `Buckling.lean` with inertia.

## Main definitions
- `IsClampedFreeMode m B L ω Y`

## Main results
- `exists_clampedFreeMode_iff`: `cos kL cosh kL = -1`
- `cos_mul_cosh_ne_neg_one`, `exists_lowest_root`: the lowest root lies in `(1.875, 1.876)`

## Not covered
The higher roots, rotary inertia and shear, and damping.

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §25
-/

@[expose] public section

open Real Set PhysicsMath.Mathematics

namespace PhysicsMath.Elasticity.Rods

variable {m B L ω k x : ℝ} {Y : ℝ → ℝ}

/-- A **standing wave** `y(s, t) = Y(s) cos ωt` of a beam that is clamped at `s = 0` and free at
`s = L`. -/
structure IsClampedFreeMode (m B L ω : ℝ) (Y : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 4 Y
  /-- The equation of motion `m y_tt + B y_ssss = 0`. -/
  eq : ∀ s t, m * iteratedDeriv 2 (fun t => Y s * cos (ω * t)) t
    + B * iteratedDeriv 4 (fun s => Y s * cos (ω * t)) s = 0
  /-- The clamped end does not move. -/
  clamp : Y 0 = 0
  /-- The clamped end does not turn. -/
  clamp_slope : deriv Y 0 = 0
  /-- No bending moment acts on the free end. -/
  free_moment : iteratedDeriv 2 Y L = 0
  /-- No force acts on the free end. -/
  free_force : iteratedDeriv 3 Y L = 0

private theorem iteratedDeriv_two_mul_cos (a ω t : ℝ) :
    iteratedDeriv 2 (fun t => a * cos (ω * t)) t = -(ω ^ 2) * (a * cos (ω * t)) := by
  have h1 : ∀ t, HasDerivAt (fun t => a * cos (ω * t)) (a * (-sin (ω * t) * ω)) t := fun t => by
    simpa using (((hasDerivAt_id t).const_mul ω).cos).const_mul a
  have h2 : HasDerivAt (fun t => a * (-sin (ω * t) * ω)) (a * (-(cos (ω * t) * ω) * ω)) t := by
    simpa using ((((hasDerivAt_id t).const_mul ω).sin).neg.mul_const ω).const_mul a
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun t => (h1 t).deriv, h2.deriv]
  ring

/-- The equation of motion of a standing wave is `B Y'''' = m ω² Y`. -/
private theorem eq_iff_ode :
    (∀ s t, m * iteratedDeriv 2 (fun t => Y s * cos (ω * t)) t
        + B * iteratedDeriv 4 (fun s => Y s * cos (ω * t)) s = 0)
      ↔ ∀ s, B * iteratedDeriv 4 Y s = m * ω ^ 2 * Y s := by
  have h : ∀ s t, iteratedDeriv 4 (fun s => Y s * cos (ω * t)) s
      = iteratedDeriv 4 Y s * cos (ω * t) := fun s t => by
    simp only [mul_comm _ (cos (ω * t))]
    exact iteratedDeriv_const_mul_field (cos (ω * t)) Y
  simp only [iteratedDeriv_two_mul_cos, h]
  constructor
  · intro h1 s
    have h2 := h1 s 0
    rw [mul_zero, cos_zero, mul_one, mul_one] at h2
    linear_combination h2
  · intro h1 s t
    linear_combination cos (ω * t) * h1 s

/-- The general solution of the clamped end. -/
private noncomputable def clampedShape (k a β s : ℝ) : ℝ :=
  a * (cosh (k * s) - cos (k * s)) + β * (sinh (k * s) - sin (k * s))

private theorem hasDerivAt_trig (k a b c d s : ℝ) :
    HasDerivAt (fun s => a * cosh (k * s) + b * sinh (k * s) + c * cos (k * s) + d * sin (k * s))
      (k * (b * cosh (k * s) + a * sinh (k * s) + d * cos (k * s) + -c * sin (k * s))) s := by
  have h : HasDerivAt (fun s => k * s) k s := by simpa using (hasDerivAt_id s).const_mul k
  refine ((((h.cosh.const_mul a).add (h.sinh.const_mul b)).add (h.cos.const_mul c)).add
    (h.sin.const_mul d)).congr_deriv ?_
  ring

private theorem deriv_trig (k a b c d : ℝ) :
    deriv (fun s => a * cosh (k * s) + b * sinh (k * s) + c * cos (k * s) + d * sin (k * s))
      = fun s => k * b * cosh (k * s) + k * a * sinh (k * s) + k * d * cos (k * s)
        + k * -c * sin (k * s) := by
  funext s
  rw [(hasDerivAt_trig k a b c d s).deriv]
  ring

private theorem iteratedDeriv_clampedShape (k a β : ℝ) :
    deriv (clampedShape k a β) = (fun s => k * β * cosh (k * s) + k * a * sinh (k * s)
        + k * -β * cos (k * s) + k * a * sin (k * s))
      ∧ iteratedDeriv 2 (clampedShape k a β) = (fun s => k ^ 2 * a * cosh (k * s)
        + k ^ 2 * β * sinh (k * s) + k ^ 2 * a * cos (k * s) + k ^ 2 * β * sin (k * s))
      ∧ iteratedDeriv 3 (clampedShape k a β) = (fun s => k ^ 3 * β * cosh (k * s)
        + k ^ 3 * a * sinh (k * s) + k ^ 3 * β * cos (k * s) + k ^ 3 * -a * sin (k * s))
      ∧ iteratedDeriv 4 (clampedShape k a β) = fun s => k ^ 4 * clampedShape k a β s := by
  have h0 : clampedShape k a β = fun s => a * cosh (k * s) + β * sinh (k * s)
      + -a * cos (k * s) + -β * sin (k * s) := by
    funext s
    unfold clampedShape
    ring
  have h1 : deriv (clampedShape k a β) = fun s => k * β * cosh (k * s) + k * a * sinh (k * s)
      + k * -β * cos (k * s) + k * a * sin (k * s) := by
    rw [h0, deriv_trig]
    simp only [neg_neg]
  have h2 : iteratedDeriv 2 (clampedShape k a β) = fun s => k ^ 2 * a * cosh (k * s)
      + k ^ 2 * β * sinh (k * s) + k ^ 2 * a * cos (k * s) + k ^ 2 * β * sin (k * s) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv_trig]
    funext s
    ring
  have h3 : iteratedDeriv 3 (clampedShape k a β) = fun s => k ^ 3 * β * cosh (k * s)
      + k ^ 3 * a * sinh (k * s) + k ^ 3 * β * cos (k * s) + k ^ 3 * -a * sin (k * s) := by
    rw [iteratedDeriv_succ, h2, deriv_trig]
    funext s
    ring
  refine ⟨h1, h2, h3, ?_⟩
  rw [iteratedDeriv_succ, h3, deriv_trig]
  funext s
  unfold clampedShape
  ring

/-- Every clamped solution of `Y'''' = k⁴ Y` is a combination of `cosh - cos` and
`sinh - sin`. -/
private theorem eq_clampedShape (hk : 0 < k) (hY : ContDiff ℝ 4 Y)
    (h4 : ∀ s, iteratedDeriv 4 Y s = k ^ 4 * Y s) (h0 : Y 0 = 0) (h1 : deriv Y 0 = 0) :
    Y = clampedShape k (iteratedDeriv 2 Y 0 / (2 * k ^ 2))
      (iteratedDeriv 3 Y 0 / k / (2 * k ^ 2)) := by
  set Z := iteratedDeriv 2 Y with hZ
  have hZ2 : Z = deriv (deriv Y) := by rw [hZ, iteratedDeriv_succ, iteratedDeriv_one]
  have hY1 : ContDiff ℝ 3 (deriv Y) := hY.deriv' (n := 3)
  have hZc : ContDiff ℝ 2 Z := hZ2 ▸ hY1.deriv' (n := 2)
  have h3 : iteratedDeriv 3 Y = deriv Z := by rw [iteratedDeriv_succ]
  have h4' : ∀ s, deriv (deriv Z) s = k ^ 4 * Y s := fun s => by
    rw [← h4 s, iteratedDeriv_succ, iteratedDeriv_succ]
  have hYd : ∀ s, HasDerivAt Y (deriv Y s) s := fun s =>
    (hY.differentiable (by norm_num) s).hasDerivAt
  have hY'd : ∀ s, HasDerivAt (deriv Y) (Z s) s := fun s => by
    rw [hZ2]
    exact (hY1.differentiable (by norm_num) s).hasDerivAt
  have hZd : ∀ s, HasDerivAt Z (deriv Z s) s := fun s =>
    (hZc.differentiable two_ne_zero s).hasDerivAt
  have hZ'd : ∀ s, HasDerivAt (deriv Z) (k ^ 4 * Y s) s := fun s => by
    rw [← h4' s]
    exact ((hZc.deriv' (n := 1)).differentiable one_ne_zero s).hasDerivAt
  funext s
  have hsq : √(k ^ 2) = k := sqrt_sq hk.le
  have hk2 : 0 < k ^ 2 := pow_pos hk 2
  have hneg : -(k ^ 2) < 0 := neg_neg_of_pos hk2
  have hu := eq_cosMode_add_sinMode (μ := k ^ 2) (y := fun s => Z s - k ^ 2 * Y s)
    (v := fun s => deriv Z s - k ^ 2 * deriv Y s)
    (fun s => (hZd s).sub ((hYd s).const_mul _))
    (fun s => ((hZ'd s).sub ((hY'd s).const_mul _)).congr_deriv (by ring)) s
  have hv := eq_cosMode_add_sinMode (μ := -(k ^ 2)) (y := fun s => Z s + k ^ 2 * Y s)
    (v := fun s => deriv Z s + k ^ 2 * deriv Y s)
    (fun s => (hZd s).add ((hYd s).const_mul _))
    (fun s => ((hZ'd s).add ((hY'd s).const_mul _)).congr_deriv (by ring)) s
  rw [cosMode_of_pos hk2, sinMode_of_pos hk2] at hu
  rw [cosMode_of_neg hneg, sinMode_of_neg hneg] at hv
  simp only [neg_neg, hsq, h0, h1, mul_zero, sub_zero, add_zero] at hu hv
  rw [h3, clampedShape]
  have hk0 := hk.ne'
  field_simp at hu hv ⊢
  linear_combination hv - hu

/-- **The frequencies of a clamped beam**: a standing wave with `ω = √(B/m) k²` that is not zero
exists iff `cos kL cosh kL = -1`. -/
theorem exists_clampedFreeMode_iff (hm : 0 < m) (hB : 0 < B) (hL : 0 < L) (hk : 0 < k) :
    (∃ Y, IsClampedFreeMode m B L (√(B / m) * k ^ 2) Y ∧ Y ≠ 0)
      ↔ cos (k * L) * cosh (k * L) = -1 := by
  have hω : m * (√(B / m) * k ^ 2) ^ 2 = B * k ^ 4 := by
    rw [mul_pow, sq_sqrt (div_pos hB hm).le]
    field_simp
  have hkL : 0 < k * L := mul_pos hk hL
  have hdet : (cosh (k * L) + cos (k * L)) ^ 2
      - (sinh (k * L) + sin (k * L)) * (sinh (k * L) - sin (k * L))
      = 2 * (cos (k * L) * cosh (k * L) + 1) := by
    linear_combination cosh_sq_sub_sinh_sq (k * L) + sin_sq_add_cos_sq (k * L)
  constructor
  · rintro ⟨Y, hY, hne⟩
    have h4 : ∀ s, iteratedDeriv 4 Y s = k ^ 4 * Y s := fun s => by
      have h := eq_iff_ode.1 hY.eq s
      rw [hω, mul_assoc] at h
      exact mul_left_cancel₀ hB.ne' h
    have hform := eq_clampedShape hk hY.contDiff h4 hY.clamp hY.clamp_slope
    set a := iteratedDeriv 2 Y 0 / (2 * k ^ 2)
    set β := iteratedDeriv 3 Y 0 / k / (2 * k ^ 2)
    have h2 := hY.free_moment
    have h3 := hY.free_force
    rw [hform, (iteratedDeriv_clampedShape k a β).2.1] at h2
    rw [hform, (iteratedDeriv_clampedShape k a β).2.2.1] at h3
    have e1 : a * (cosh (k * L) + cos (k * L)) + β * (sinh (k * L) + sin (k * L)) = 0 := by
      refine (mul_eq_zero.1 (?_ : k ^ 2 * _ = 0)).resolve_left (pow_ne_zero 2 hk.ne')
      linear_combination h2
    have e2 : a * (sinh (k * L) - sin (k * L)) + β * (cosh (k * L) + cos (k * L)) = 0 := by
      refine (mul_eq_zero.1 (?_ : k ^ 3 * _ = 0)).resolve_left (pow_ne_zero 3 hk.ne')
      linear_combination h3
    by_contra hcc
    have hd : cos (k * L) * cosh (k * L) + 1 ≠ 0 := fun h => hcc (by linarith)
    have ha : a = 0 := by
      refine (mul_eq_zero.1 (?_ : a * (2 * (cos (k * L) * cosh (k * L) + 1)) = 0)).resolve_right
        (mul_ne_zero two_ne_zero hd)
      linear_combination (cosh (k * L) + cos (k * L)) * e1 - (sinh (k * L) + sin (k * L)) * e2
        - a * hdet
    have hβ : β = 0 := by
      refine (mul_eq_zero.1 (?_ : β * (2 * (cos (k * L) * cosh (k * L) + 1)) = 0)).resolve_right
        (mul_ne_zero two_ne_zero hd)
      linear_combination (cosh (k * L) + cos (k * L)) * e2 - (sinh (k * L) - sin (k * L)) * e1
        - β * hdet
    apply hne
    rw [hform, ha, hβ]
    funext s
    simp [clampedShape]
  · intro h
    set a := sinh (k * L) + sin (k * L) with ha
    set β := -(cosh (k * L) + cos (k * L)) with hβ
    have hd := iteratedDeriv_clampedShape k a β
    have hc : ContDiff ℝ 4 (clampedShape k a β) := by
      unfold clampedShape
      fun_prop
    refine ⟨clampedShape k a β, ⟨hc, ?_, by simp [clampedShape], ?_, ?_, ?_⟩, fun h0 => ?_⟩
    · refine eq_iff_ode.2 fun s => ?_
      rw [hd.2.2.2, hω, mul_assoc]
    · rw [hd.1]
      simp
    · rw [hd.2.1]
      simp only [hβ, ha]
      ring
    · rw [hd.2.2.1]
      have h5 : (cosh (k * L) + cos (k * L)) ^ 2
          - (sinh (k * L) + sin (k * L)) * (sinh (k * L) - sin (k * L)) = 0 := by
        rw [hdet, h]
        ring
      simp only [hβ, ha]
      linear_combination -(k ^ 3) * h5
    · have h1 : 0 < a := by
        have h2 := self_lt_sinh_iff.2 hkL
        have h3 := (abs_le.1 (abs_sin_le_abs (x := k * L))).1
        rw [abs_of_pos hkL] at h3
        rw [ha]
        linarith
      have h2 := congrArg (fun f => iteratedDeriv 2 f 0) h0
      have h3 : iteratedDeriv 2 (0 : ℝ → ℝ) 0 = 0 := by
        rw [show (0 : ℝ → ℝ) = fun _ => (0 : ℝ) from rfl]
        simp
      simp only [hd.2.1, h3, mul_zero, cosh_zero, sinh_zero, cos_zero, sin_zero, mul_one,
        add_zero] at h2
      have h4 : 0 < k ^ 2 * a := mul_pos (pow_pos hk 2) h1
      linarith

/-! ### The lowest root -/

private theorem strictAntiOn_cos_mul_cosh : StrictAntiOn (fun x => cos x * cosh x) (Icc 0 π) := by
  -- the derivative is `-(sin cosh - cos sinh)`, and this difference increases from `0`
  have hmono : StrictMonoOn (fun x => sin x * cosh x - cos x * sinh x) (Icc 0 π) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun x hx => ?_
    rw [interior_Icc] at hx
    have h := ((hasDerivAt_sin x).mul (hasDerivAt_cosh x)).sub
      ((hasDerivAt_cos x).mul (hasDerivAt_sinh x))
    have h' : HasDerivAt (fun x => sin x * cosh x - cos x * sinh x) (2 * sin x * sinh x) x :=
      h.congr_deriv (by ring)
    rw [h'.deriv]
    exact mul_pos (mul_pos two_pos (sin_pos_of_pos_of_lt_pi hx.1 hx.2)) (sinh_pos_iff.2 hx.1)
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) fun x hx => ?_
  rw [interior_Icc] at hx
  have h' : HasDerivAt (fun x => cos x * cosh x) (-sin x * cosh x + cos x * sinh x) x :=
    (hasDerivAt_cos x).mul (hasDerivAt_cosh x)
  rw [h'.deriv]
  have h := hmono (left_mem_Icc.2 pi_pos.le) (Ioo_subset_Icc_self hx) hx.1
  simp only [sin_zero, sinh_zero, zero_mul, mul_zero, sub_zero] at h
  linarith

private theorem neg_one_lt_at : -1 < cos 1.875 * cosh 1.875 := by
  have h1 := abs_le.1 (abs_cos_sub_taylor_le (x := 1.875) (by norm_num))
  have h2 := abs_le.1 (abs_cosh_sub_taylor_le (x := 1.875) (by norm_num))
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1.875)] at h1 h2
  norm_num at h1 h2 ⊢
  have hc : (-0.2996 : ℝ) < cos (15 / 8) := by linarith [h1.1]
  have hC : cosh (15 / 8) < 3.3372 := by linarith [h2.2]
  have hC0 := cosh_pos (15 / 8)
  nlinarith [mul_lt_mul_of_pos_right hc hC0]

private theorem lt_neg_one_at : cos 1.876 * cosh 1.876 < -1 := by
  have h1 := abs_le.1 (abs_cos_sub_taylor_le (x := 1.876) (by norm_num))
  have h2 := abs_le.1 (abs_cosh_sub_taylor_le (x := 1.876) (by norm_num))
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1.876)] at h1 h2
  norm_num at h1 h2 ⊢
  have hc : cos (469 / 250) < -0.3004 := by linarith [h1.2]
  have hC : (3.339 : ℝ) < cosh (469 / 250) := by linarith [h2.1]
  have hC0 := cosh_pos (469 / 250)
  nlinarith [mul_lt_mul_of_pos_right hc hC0]

/-- There is **no root up to `1.875`**. -/
theorem cos_mul_cosh_ne_neg_one (hx : 0 ≤ x) (h : x ≤ 1.875) : cos x * cosh x ≠ -1 := by
  have hπ := pi_gt_three
  have h1 := strictAntiOn_cos_mul_cosh.antitoneOn (a := x) (b := 1.875)
    ⟨hx, by linarith [show (1.875 : ℝ) < 3 by norm_num]⟩
    ⟨by norm_num, by linarith [show (1.875 : ℝ) < 3 by norm_num]⟩ h
  exact (neg_one_lt_at.trans_le h1).ne'

/-- **The lowest root** of `cos x cosh x = -1` lies in `(1.875, 1.876)`, so the lowest frequency of
a clamped beam is `√(B/m) (x₁/L)²` with `x₁ ≈ 1.8751`. -/
theorem exists_lowest_root : ∃ x ∈ Ioo (1.875 : ℝ) 1.876, cos x * cosh x = -1 := by
  have hc : Continuous fun x => cos x * cosh x := by fun_prop
  exact intermediate_value_Ioo' (by norm_num : (1.875 : ℝ) ≤ 1.876) hc.continuousOn
    ⟨lt_neg_one_at, neg_one_lt_at⟩

end PhysicsMath.Elasticity.Rods

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Order.IntermediateValue
public import PhysicsMath.ClassicalMechanics.RigidBodies.FreeRotation

/-!
# Stability of the free rotation: the tennis racket effect

A body with three different principal moments of inertia can rotate uniformly about each principal
axis. The rotation about the axis of the largest and of the smallest moment is stable: an angular
velocity that starts close to it stays close. This follows from the two conserved quantities.

The rotation about the axis of the middle moment, `J 0 < J 1 < J 2`, is unstable: there are exact
solutions with hyperbolic functions that start arbitrarily close to the rotation `w` about the
middle axis and later come arbitrarily close to the rotation `-w`.

## Physical assumptions
- The principle of stationary action for a rigid body, `IsStationaryRigidOn` (from
  `RigidBodies/Postulates.lean`), which gives Euler's equations (`IsFreeRotation`).

## Main results
- `stable_of_extremal_moment`: rotation about the axis of the extremal moment is stable
- `isFreeRotation_flip`: the hyperbolic solution
- `unstable_middle_axis`: rotation about the middle axis is unstable

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §37
- M. S. Ashbaugh, C. C. Chicone, R. H. Cushman, "The twisting tennis racket", *J. Dyn. Diff. Eq.*
  3 (1991)
-/

@[expose] public section

open Real Set Filter
open scoped InnerProductSpace Topology

namespace PhysicsMath.ClassicalMechanics.RigidBodies

open Mathematics

open Kepler

variable {I : Space →L[ℝ] Space} {J : Fin 3 → ℝ}

/-- The squared norm in coordinates, starting at any axis. -/
theorem norm_sq_eq (a : Space) (k : Fin 3) :
    ‖a‖ ^ 2 = a k ^ 2 + a (k + 1) ^ 2 + a (k + 2) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  fin_cases k
  · change _ = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2
    ring
  · change _ = a 1 ^ 2 + a 2 ^ 2 + a 0 ^ 2
    ring
  · change _ = a 2 ^ 2 + a 0 ^ 2 + a 1 ^ 2
    ring

/-- **Rotation about the axis of the largest or smallest moment of inertia is stable**: if `J k` is
larger than the other two moments, or smaller than both, then a free rotation that starts close
enough to the uniform rotation `w` about the axis `k` stays close to it. -/
theorem stable_of_extremal_moment (hI : HasPrincipalMoments I J) (hJ : ∀ k, 0 < J k) (k : Fin 3)
    (hext : 0 < (J (k + 1) - J k) * (J (k + 2) - J k)) {w : ℝ} (hw : w ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (s : Set ℝ) (Ω : ℝ → Space), IsOpen s → IsPreconnected s → IsFreeRotation I s Ω →
      ∀ t₀ ∈ s, ‖Ω t₀ - w • unitVec k‖ < δ → ∀ t ∈ s, ‖Ω t - w • unitVec k‖ < ε := by
  set i := k + 1 with hi
  set j := k + 2 with hj
  have hik : i ≠ k := by
    revert hi
    generalize i = i
    rintro rfl
    fin_cases k <;> decide
  have hjk : j ≠ k := by
    revert hj
    generalize j = j
    rintro rfl
    fin_cases k <;> decide
  have hsum : ∀ f : Fin 3 → ℝ, f 0 + f 1 + f 2 = f k + f i + f j := by
    intro f
    rw [hi, hj]
    fin_cases k
    · rfl
    · change f 0 + f 1 + f 2 = f 1 + f 2 + f 0
      ring
    · change f 0 + f 1 + f 2 = f 2 + f 0 + f 1
      ring
  have hdi : J i - J k ≠ 0 := left_ne_zero_of_mul hext.ne'
  have hr : 0 < (J j - J k) / (J i - J k) := by
    have : (J j - J k) / (J i - J k) = (J i - J k) * (J j - J k) / (J i - J k) ^ 2 := by
      field_simp
    rw [this]
    exact div_pos hext (pow_two_pos_of_ne_zero hdi)
  -- twice the energy, and a second conserved quantity that does not involve `Ω k`
  set T : Space → ℝ := fun a => J k * a k ^ 2 + J i * a i ^ 2 + J j * a j ^ 2 with hT
  set K : Space → ℝ := fun a => J i * a i ^ 2 + J j * ((J j - J k) / (J i - J k)) * a j ^ 2 with hK
  set μ : ℝ := min (J i) (J j * ((J j - J k) / (J i - J k))) with hμ
  have hμ0 : 0 < μ := lt_min (hJ i) (mul_pos (hJ j) hr)
  set g : Space → ℝ := fun a =>
    |T a - J k * w ^ 2| / J k + (J i + J j) / J k * (K a / μ) + K a / μ with hg
  have hcoord : ∀ l : Fin 3, Continuous fun a : Space => a l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
  have hgc : Continuous g := by
    have hTc : Continuous T := ((continuous_const.mul ((hcoord k).pow 2)).add
      (continuous_const.mul ((hcoord i).pow 2))).add (continuous_const.mul ((hcoord j).pow 2))
    have hKc : Continuous K := (continuous_const.mul ((hcoord i).pow 2)).add
      (continuous_const.mul ((hcoord j).pow 2))
    exact ((((hTc.sub continuous_const).abs).div_const _).add
      (continuous_const.mul (hKc.div_const _))).add (hKc.div_const _)
  have hg0 : g (w • unitVec k) = 0 := by
    have h1 : (w • unitVec k : Space) k = w := by simp
    have h2 : (w • unitVec k : Space) i = 0 := by simp [hik]
    have h3 : (w • unitVec k : Space) j = 0 := by simp [hjk]
    simp only [hg, hT, hK, h1, h2, h3]
    simp
  -- `g` bounds the distance from the uniform rotation
  set η : ℝ := min (w ^ 2 / 2) (ε ^ 2 / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hbound : ∀ a : Space, a i ^ 2 + a j ^ 2 ≤ g a ∧ |a k ^ 2 - w ^ 2| ≤ g a := by
    intro a
    have hKi : μ * (a i ^ 2 + a j ^ 2) ≤ K a := by
      rw [mul_add, hK]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    have h1 : a i ^ 2 + a j ^ 2 ≤ K a / μ := by
      rw [le_div_iff₀ hμ0, mul_comm]
      exact hKi
    have hK0 : 0 ≤ K a / μ := (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans h1
    have hJk := hJ k
    have hrest : 0 ≤ (J i + J j) / J k * (K a / μ) :=
      mul_nonneg (div_nonneg (add_nonneg (hJ i).le (hJ j).le) hJk.le) hK0
    have habs : 0 ≤ |T a - J k * w ^ 2| / J k := div_nonneg (abs_nonneg _) hJk.le
    refine ⟨h1.trans (le_add_of_nonneg_left (add_nonneg habs hrest)), ?_⟩
    have h2 : J i * a i ^ 2 + J j * a j ^ 2 ≤ (J i + J j) * (K a / μ) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right (sq_nonneg _)).trans h1) (hJ i).le)
        (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (sq_nonneg _)).trans h1) (hJ j).le)
    have h3 : a k ^ 2 - w ^ 2
        = (T a - J k * w ^ 2) / J k - (J i * a i ^ 2 + J j * a j ^ 2) / J k := by
      rw [hT]
      field_simp
      ring
    have h4 : |(J i * a i ^ 2 + J j * a j ^ 2) / J k| ≤ (J i + J j) / J k * (K a / μ) := by
      rw [abs_of_nonneg (div_nonneg (add_nonneg (mul_nonneg (hJ i).le (sq_nonneg _))
        (mul_nonneg (hJ j).le (sq_nonneg _))) hJk.le), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h2 hJk.le
    calc |a k ^ 2 - w ^ 2|
        ≤ |(T a - J k * w ^ 2) / J k| + |(J i * a i ^ 2 + J j * a j ^ 2) / J k| := by
          rw [h3]
          exact abs_sub _ _
      _ ≤ |T a - J k * w ^ 2| / J k + (J i + J j) / J k * (K a / μ) := by
          rw [abs_div, abs_of_pos hJk]
          exact add_le_add le_rfl h4
      _ ≤ g a := le_add_of_nonneg_right hK0
  have hnear : ∀ᶠ a in 𝓝 (w • unitVec k : Space), g a < η :=
    hgc.continuousAt.eventually_lt continuousAt_const (by rw [hg0]; exact hη0)
  obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.eventually_nhds_iff.1 hnear
  refine ⟨min δ₁ |w|, lt_min hδ₁ (abs_pos.2 hw), fun s Ω hs hs' h t₀ h₀ hclose t ht => ?_⟩
  -- conservation laws
  have hE : ∀ r ∈ s, T (Ω r) = T (Ω t₀) := by
    intro r hr
    have h1 := h.energy_eq hI.isSymmetric hs hs' hr h₀
    have h2 : ∀ a : Space, ⟪a, I a⟫_ℝ = T a := fun a => by
      rw [inner_eq, hI.apply, hI.apply, hI.apply, hT]
      have := hsum fun l => J l * a l ^ 2
      linear_combination this
    rw [h2, h2] at h1
    linarith
  have hL : ∀ r ∈ s, K (Ω r) = K (Ω t₀) := by
    intro r hr
    have h2 : ∀ a : Space, K a = (‖I a‖ ^ 2 - J k * T a) / (J i - J k) := fun a => by
      have hn : ‖I a‖ ^ 2 = J k ^ 2 * a k ^ 2 + J i ^ 2 * a i ^ 2 + J j ^ 2 * a j ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_eq, hI.apply, hI.apply, hI.apply]
        have := hsum fun l => J l ^ 2 * a l ^ 2
        linear_combination this
      rw [hn, hK, hT]
      field_simp
      ring
    rw [h2, h2, hE r hr, h.norm_sq_angularMomentum_eq hs hs' hr h₀]
  have hgconst : ∀ r ∈ s, g (Ω r) = g (Ω t₀) := fun r hr => by
    simp only [hg, hE r hr, hL r hr]
  have hg₀ : g (Ω t₀) < η := hsub (by
    rw [dist_eq_norm]
    exact hclose.trans_le (min_le_left _ _))
  have hsmall : ∀ r ∈ s, g (Ω r) < η := fun r hr => (hgconst r hr).symm ▸ hg₀
  -- the component along the axis does not change its sign
  have hne : ∀ r ∈ s, w * Ω r k ≠ 0 := by
    intro r hr h0
    have h1 : Ω r k = 0 := (mul_eq_zero.1 h0).resolve_left hw
    have h2 := (hbound (Ω r)).2.trans_lt ((hsmall r hr).trans_le (min_le_left _ _))
    rw [h1, zero_pow two_ne_zero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg w)] at h2
    linarith [sq_nonneg w]
  have hpos₀ : 0 < w * Ω t₀ k := by
    have h1 : |Ω t₀ k - w| < |w| := by
      refine lt_of_le_of_lt ?_ (hclose.trans_le (min_le_right _ _))
      have := PiLp.norm_apply_le (Ω t₀ - w • unitVec k) k
      simpa using this
    rcases lt_or_gt_of_ne hw with hneg | hposw
    · rw [abs_of_neg hneg, abs_lt] at h1
      exact mul_pos_of_neg_of_neg hneg (by linarith)
    · rw [abs_of_pos hposw, abs_lt] at h1
      exact mul_pos hposw (by linarith)
  have hpos : 0 < w * Ω t k := by
    refine lt_of_not_ge fun hle => ?_
    have hc : ContinuousOn (fun r => w * Ω r k) s := fun r hr => by
      obtain ⟨W, hW, -⟩ := h r hr
      exact ((hasDerivAt_component hW k).const_mul w).continuousAt.continuousWithinAt
    obtain ⟨r, hr, h0⟩ := hs'.intermediate_value ht h₀ hc ⟨hle, hpos₀.le⟩
    exact hne r hr h0
  have hk : |Ω t k - w| ≤ g (Ω t) / |w| := by
    rw [le_div_iff₀ (abs_pos.2 hw)]
    refine le_trans ?_ (hbound (Ω t)).2
    rw [sq_sub_sq, abs_mul, mul_comm |Ω t k + w|]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← sq_le_sq]
    nlinarith [sq_nonneg (Ω t k)]
  have hnorm : ‖Ω t - w • unitVec k‖ ^ 2
      = (Ω t k - w) ^ 2 + (Ω t i ^ 2 + Ω t j ^ 2) := by
    have h1 : (Ω t - w • unitVec k) k = Ω t k - w := by simp
    have h2 : (Ω t - w • unitVec k) i = Ω t i := by simp [hik]
    have h3 : (Ω t - w • unitVec k) j = Ω t j := by simp [hjk]
    rw [norm_sq_eq _ k, ← hi, ← hj, h1, h2, h3, add_assoc]
  have hgt := hsmall t ht
  have hg_nonneg : 0 ≤ g (Ω t) := (abs_nonneg _).trans (hbound (Ω t)).2
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  have h1 : (Ω t k - w) ^ 2 ≤ η / 2 := by
    have h2 : |Ω t k - w| ^ 2 ≤ (η / |w|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _)
        (hk.trans (div_le_div_of_nonneg_right hgt.le (abs_nonneg _))) 2
    rw [sq_abs, div_pow, sq_abs] at h2
    refine h2.trans ?_
    have hw2 : 0 < w ^ 2 := pow_two_pos_of_ne_zero hw
    have hηw : η ≤ w ^ 2 / 2 := min_le_left _ _
    rw [div_le_iff₀ hw2]
    nlinarith
  have h3 := (hbound (Ω t)).1.trans_lt hgt
  have h4 : η ≤ ε ^ 2 / 2 := min_le_right _ _
  have h5 : 0 < ε ^ 2 := pow_pos hε 2
  rw [hnorm]
  linarith

/-! ### The middle axis -/

/-- The hyperbolic solution with the angular velocity `u` about the middle axis at late times:
`Ω = (u α sech λt, u tanh λt, |u| γ sech λt)` with `λ = |u| κ`. -/
noncomputable def flip (J : Fin 3 → ℝ) (u t : ℝ) : Space :=
  WithLp.toLp 2
    ![u * √(J 1 * (J 2 - J 1) / (J 0 * (J 2 - J 0)))
        / cosh (|u| * √((J 2 - J 1) * (J 1 - J 0) / (J 0 * J 2)) * t),
      u * tanh (|u| * √((J 2 - J 1) * (J 1 - J 0) / (J 0 * J 2)) * t),
      |u| * √(J 1 * (J 1 - J 0) / (J 2 * (J 2 - J 0)))
        / cosh (|u| * √((J 2 - J 1) * (J 1 - J 0) / (J 0 * J 2)) * t)]

/-- **The hyperbolic solution** of Euler's equations, shifted by `T` in time. -/
theorem isFreeRotation_flip (hI : HasPrincipalMoments I J) (h0 : 0 < J 0) (h01 : J 0 < J 1)
    (h12 : J 1 < J 2) (u T : ℝ) : IsFreeRotation I univ fun t => flip J u (t - T) := by
  refine (isFreeRotation_iff_components hI).2 fun t _ => ?_
  have h1 : 0 < J 1 := h0.trans h01
  have h2 : 0 < J 2 := h1.trans h12
  have d10 : 0 < J 1 - J 0 := sub_pos.2 h01
  have d21 : 0 < J 2 - J 1 := sub_pos.2 h12
  have d20 : 0 < J 2 - J 0 := sub_pos.2 (h01.trans h12)
  set α := √(J 1 * (J 2 - J 1) / (J 0 * (J 2 - J 0))) with hα
  set γ := √(J 1 * (J 1 - J 0) / (J 2 * (J 2 - J 0))) with hγ
  set κ := √((J 2 - J 1) * (J 1 - J 0) / (J 0 * J 2)) with hκ
  have hα2 : α ^ 2 = J 1 * (J 2 - J 1) / (J 0 * (J 2 - J 0)) := sq_sqrt (by positivity)
  have hγ2 : γ ^ 2 = J 1 * (J 1 - J 0) / (J 2 * (J 2 - J 0)) := sq_sqrt (by positivity)
  have hκ2 : κ ^ 2 = (J 2 - J 1) * (J 1 - J 0) / (J 0 * J 2) := sq_sqrt (by positivity)
  have hα0 : 0 ≤ α := sqrt_nonneg _
  have hγ0 : 0 ≤ γ := sqrt_nonneg _
  have hκ0 : 0 ≤ κ := sqrt_nonneg _
  have hJ0 := h0.ne'
  have hJ1 := h1.ne'
  have hJ2 := h2.ne'
  have hd := d20.ne'
  -- the three relations between the amplitudes and the rate
  have r0 : J 0 * (α * κ) = (J 2 - J 1) * γ := by
    refine (sq_eq_sq₀ (by positivity) (mul_nonneg d21.le hγ0)).1 ?_
    rw [mul_pow, mul_pow, mul_pow, hα2, hκ2, hγ2]
    field_simp
  have r2 : J 2 * (γ * κ) = (J 1 - J 0) * α := by
    refine (sq_eq_sq₀ (by positivity) (mul_nonneg d10.le hα0)).1 ?_
    rw [mul_pow, mul_pow, mul_pow, hα2, hκ2, hγ2]
    field_simp
  have r1 : J 1 * κ = (J 2 - J 0) * (α * γ) := by
    refine (sq_eq_sq₀ (by positivity) (mul_nonneg d20.le (mul_nonneg hα0 hγ0))).1 ?_
    rw [mul_pow, mul_pow, mul_pow, hα2, hκ2, hγ2]
    field_simp
  set θ := |u| * κ * (t - T) with hθ
  have hθd : HasDerivAt (fun r => |u| * κ * (r - T)) (|u| * κ) t := by
    simpa using ((hasDerivAt_id t).sub_const T).const_mul (|u| * κ)
  have hc : cosh θ ≠ 0 := (cosh_pos θ).ne'
  have hsech : ∀ A : ℝ, HasDerivAt (fun r => A / cosh (|u| * κ * (r - T)))
      (-(A * (sinh θ * (|u| * κ))) / cosh θ ^ 2) t := fun A =>
    ((hasDerivAt_const t A).fun_div hθd.cosh hc).congr_deriv (by rw [← hθ]; ring)
  have htanh : HasDerivAt (fun r => u * tanh (|u| * κ * (r - T)))
      (u * (|u| * κ) / cosh θ ^ 2) t := by
    have h := (hθd.sinh.fun_div hθd.cosh hc).const_mul u
    have heq : (fun r => u * tanh (|u| * κ * (r - T)))
        = fun r => u * (sinh (|u| * κ * (r - T)) / cosh (|u| * κ * (r - T))) :=
      funext fun r => by rw [tanh_eq_sinh_div_cosh]
    rw [heq]
    refine h.congr_deriv ?_
    rw [← hθ]
    have h1 := cosh_sq_sub_sinh_sq θ
    field_simp
    linear_combination (u * (|u| * κ)) * h1
  set W : Space := WithLp.toLp 2 ![-(u * α * (sinh θ * (|u| * κ))) / cosh θ ^ 2,
    u * (|u| * κ) / cosh θ ^ 2, -(|u| * γ * (sinh θ * (|u| * κ))) / cosh θ ^ 2] with hW
  refine ⟨W, ?_, fun k => ?_⟩
  · have h : HasDerivAt (fun r i => ![u * α / cosh (|u| * κ * (r - T)),
        u * tanh (|u| * κ * (r - T)), |u| * γ / cosh (|u| * κ * (r - T))] i)
        (fun i => W i) t := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · exact hsech (u * α)
      · exact htanh
      · exact hsech (|u| * γ)
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt t h
  · have habs : |u| ^ 2 = u ^ 2 := sq_abs u
    fin_cases k
    · change J 0 * (-(u * α * (sinh θ * (|u| * κ))) / cosh θ ^ 2)
        = (J 1 - J 2) * (u * tanh θ) * (|u| * γ / cosh θ)
      rw [tanh_eq_sinh_div_cosh]
      field_simp
      linear_combination (-(u * sinh θ * |u|)) * r0
    · change J 1 * (u * (|u| * κ) / cosh θ ^ 2)
        = (J 2 - J 0) * (|u| * γ / cosh θ) * (u * α / cosh θ)
      field_simp
      linear_combination (u * |u|) * r1
    · change J 2 * (-(|u| * γ * (sinh θ * (|u| * κ))) / cosh θ ^ 2)
        = (J 0 - J 1) * (u * α / cosh θ) * (u * tanh θ)
      rw [tanh_eq_sinh_div_cosh]
      field_simp
      linear_combination (-(sinh θ * |u| ^ 2)) * r2 - (J 1 - J 0) * α * sinh θ * habs

/-- **Rotation about the axis of the middle moment of inertia is unstable**, the tennis racket
effect: for every `δ > 0` there is a free rotation that starts within `δ` of the uniform rotation
`w` about the middle axis and later comes within `δ` of the rotation `-w`. -/
theorem unstable_middle_axis (hI : HasPrincipalMoments I J) (h0 : 0 < J 0) (h01 : J 0 < J 1)
    (h12 : J 1 < J 2) {w : ℝ} (hw : w ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Ω : ℝ → Space, IsFreeRotation I univ Ω ∧ ‖Ω 0 - w • unitVec 1‖ < δ
      ∧ ∃ t, 0 < t ∧ ‖Ω t - (-w) • unitVec 1‖ < δ := by
  have h1 : 0 < J 1 := h0.trans h01
  have h2 : 0 < J 2 := h1.trans h12
  have d10 : 0 < J 1 - J 0 := sub_pos.2 h01
  have d21 : 0 < J 2 - J 1 := sub_pos.2 h12
  set α := √(J 1 * (J 2 - J 1) / (J 0 * (J 2 - J 0))) with hα
  set γ := √(J 1 * (J 1 - J 0) / (J 2 * (J 2 - J 0))) with hγ
  set κ := √((J 2 - J 1) * (J 1 - J 0) / (J 0 * J 2)) with hκ
  have hκ0 : 0 < κ := sqrt_pos.2 (by positivity)
  set l := |w| * κ with hl
  have hl0 : 0 < l := mul_pos (abs_pos.2 hw) hκ0
  set C := |w| * √(α ^ 2 + γ ^ 2 + 1) with hC
  have hC0 : 0 ≤ C := by positivity
  set x := C / δ + 1 with hx
  have hx0 : 0 < x := by positivity
  set T := x / l with hT
  have hT0 : 0 < T := div_pos hx0 hl0
  have hlT : l * T = x := by rw [hT, mul_div_cancel₀ _ hl0.ne']
  have hcosh : x < cosh x := (self_lt_sinh_iff.2 hx0).trans (sinh_lt_cosh x)
  have htanh : 0 ≤ 1 - tanh x ∧ 1 - tanh x ≤ 1 / cosh x := by
    have hc := cosh_pos x
    have heq : 1 - tanh x = exp (-x) / cosh x := by
      rw [tanh_eq_sinh_div_cosh, ← cosh_sub_sinh]
      field_simp
    rw [heq]
    exact ⟨div_nonneg (exp_pos _).le hc.le,
      div_le_div_of_nonneg_right (exp_le_one_iff.2 (by linarith)) hc.le⟩
  -- the distance from the uniform rotation, for either sign of the component along the middle axis
  have hdist : ∀ a : Space, a 0 ^ 2 = (w * α / cosh x) ^ 2 → a 2 ^ 2 = (w * γ / cosh x) ^ 2 →
      a 1 ^ 2 = (w * (1 - tanh x)) ^ 2 → ‖a‖ < δ := by
    intro a e0 e2 e1
    have hc := cosh_pos x
    have h3 : ‖a‖ ^ 2 ≤ (C / cosh x) ^ 2 := by
      have h4 : (1 - tanh x) ^ 2 ≤ (1 / cosh x) ^ 2 := pow_le_pow_left₀ htanh.1 htanh.2 2
      have h5 : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := norm_sq_eq a 0
      have h6 : (C / cosh x) ^ 2
          = (w * α / cosh x) ^ 2 + w ^ 2 * (1 / cosh x) ^ 2 + (w * γ / cosh x) ^ 2 := by
        rw [hC, div_pow, mul_pow, sq_abs, sq_sqrt (by positivity)]
        ring
      rw [h5, e0, e1, e2, h6, mul_pow]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (sq_nonneg w))) le_rfl
    have h7 : ‖a‖ ≤ C / cosh x :=
      le_of_pow_le_pow_left₀ two_ne_zero (div_nonneg hC0 hc.le) h3
    refine h7.trans_lt ?_
    rw [div_lt_iff₀ hc]
    have h8 : C < δ * x := by
      rw [hx, mul_add, mul_div_cancel₀ _ hδ.ne']
      linarith
    exact h8.trans (mul_lt_mul_of_pos_left hcosh hδ)
  have hflip : ∀ t, flip J (-w) t = WithLp.toLp 2
      ![-w * α / cosh (l * t), -w * tanh (l * t), |w| * γ / cosh (l * t)] := fun t => by
    rw [flip, abs_neg]
  refine ⟨fun t => flip J (-w) (t - T), isFreeRotation_flip hI h0 h01 h12 (-w) T, ?_,
    2 * T, by positivity, ?_⟩
  · have harg : l * (0 - T) = -x := by rw [← hlT]; ring
    dsimp only
    rw [hflip, harg, cosh_neg, tanh_neg]
    refine hdist _ ?_ ?_ ?_
    · simp
      ring
    · simp [mul_pow, div_pow]
    · simp
      ring
  · have harg : l * (2 * T - T) = x := by rw [← hlT]; ring
    dsimp only
    rw [hflip, harg]
    refine hdist _ ?_ ?_ ?_
    · simp [neg_div]
    · simp [mul_pow, div_pow]
    · simp
      ring

end PhysicsMath.ClassicalMechanics.RigidBodies

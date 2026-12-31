module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Coulomb's material: slip planes, earth pressure, slopes and the capstan

A granular material at rest can carry on a plane a shear stress `τ` of at most `σ tan φ`, with the
normal stress `σ` and the angle of friction `φ`. For the principal stresses `σ₁ ≥ σ₃ > 0` some
plane reaches this limit exactly if `σ₁ - σ₃ ≥ (σ₁ + σ₃) sin φ`; at equality only the planes
whose normal makes the angle `±(π/4 + φ/2)` with the axis of `σ₁`. Hence Rankine's bounds on the
horizontal stress, the angle of repose of an infinite slope, and the friction of a rope around a
post.

## Physical assumptions
Inputs that describe the system: Coulomb's condition of friction `|τ| ≤ σ tan φ` without
cohesion; plane states of stress; compressive stress is positive. For the slope the stresses on
planes parallel to the surface carry the weight above them. For the capstan the rope is without
bending stiffness and weight and its friction on the post is at most `μ` times the normal force.

## Main definitions
- `normalStress`, `shearStress`: on a plane in a state of principal stresses

## Main results
- `exists_slip_iff`, `slip_iff_of_eq`
- `forall_stable_iff`, `rankine_iff`: the limits of Rankine
- `slope_stable_iff`: the infinite slope
- `capstan_bounds`: `T₁ e^{-μθ} ≤ T₂ ≤ T₁ e^{μθ}`

## Not covered
The flow of granular matter, cohesion, the stresses in a sandpile.

## References
- W. J. M. Rankine, *On the stability of loose earth*, Phil. Trans. R. Soc. Lond. **147**, 9 (1857)
-/

@[expose] public section

open Set Real

namespace PhysicsMath.SoftMatter.Granular

/-- The normal stress on the plane whose normal makes the angle `θ` with the axis of the
principal stress `σ₁`: the component along the normal `(cos θ, sin θ)` of the traction
`(σ₁ cos θ, σ₃ sin θ)`. -/
noncomputable def normalStress (σ₁ σ₃ θ : ℝ) : ℝ := σ₁ * cos θ * cos θ + σ₃ * sin θ * sin θ

/-- The shear stress on that plane: the component of the traction along `(sin θ, -cos θ)`. -/
noncomputable def shearStress (σ₁ σ₃ θ : ℝ) : ℝ := σ₁ * cos θ * sin θ - σ₃ * sin θ * cos θ

variable {σ₁ σ₃ φ θ : ℝ}

/-- Mohr's circle. -/
theorem normalStress_eq (σ₁ σ₃ θ : ℝ) :
    normalStress σ₁ σ₃ θ = (σ₁ + σ₃) / 2 + (σ₁ - σ₃) / 2 * cos (2 * θ) := by
  rw [normalStress, cos_two_mul]
  linear_combination σ₃ * sin_sq_add_cos_sq θ

theorem shearStress_eq (σ₁ σ₃ θ : ℝ) :
    shearStress σ₁ σ₃ θ = (σ₁ - σ₃) / 2 * sin (2 * θ) := by
  rw [shearStress, sin_two_mul]
  ring

private theorem le_tan_iff (hφ : 0 < cos φ) (s t : ℝ) :
    s * tan φ ≤ t ↔ s * sin φ ≤ t * cos φ := by
  rw [tan_eq_sin_div_cos, mul_div_assoc', div_le_iff₀ hφ]

private theorem abs_sin_cos_le (x φ : ℝ) :
    |sin x| * cos φ + |cos x| * sin φ ≤ 1 := by
  have h1 := sin_sq_add_cos_sq x
  have h2 := sin_sq_add_cos_sq φ
  rw [← sq_abs (sin x), ← sq_abs (cos x)] at h1
  nlinarith [sq_nonneg (|sin x| - cos φ), sq_nonneg (|cos x| - sin φ)]

private theorem cos_pos_of_angle (hφ : 0 ≤ φ) (hφ' : φ < π / 2) : 0 < cos φ :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hφ'⟩

/-- The angle `π/4 + φ/2` gives the plane on which the condition is most severe. -/
private theorem at_critical (σ₁ σ₃ φ : ℝ) :
    normalStress σ₁ σ₃ (π / 4 + φ / 2) = (σ₁ + σ₃) / 2 - (σ₁ - σ₃) / 2 * sin φ ∧
      shearStress σ₁ σ₃ (π / 4 + φ / 2) = (σ₁ - σ₃) / 2 * cos φ := by
  have e : 2 * (π / 4 + φ / 2) = φ + π / 2 := by ring
  rw [normalStress_eq, shearStress_eq, e, cos_add_pi_div_two, sin_add_pi_div_two]
  exact ⟨by ring, rfl⟩

/-- **Some plane reaches the limit of friction** exactly if
`(σ₁ + σ₃) sin φ ≤ σ₁ - σ₃`. -/
theorem exists_slip_iff (h : σ₃ ≤ σ₁) (hφ : 0 ≤ φ) (hφ' : φ < π / 2) :
    (∃ θ, normalStress σ₁ σ₃ θ * tan φ ≤ |shearStress σ₁ σ₃ θ|) ↔
      (σ₁ + σ₃) * sin φ ≤ σ₁ - σ₃ := by
  have hc := cos_pos_of_angle hφ hφ'
  have hs : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ (by linarith [pi_pos])
  have hR : 0 ≤ (σ₁ - σ₃) / 2 := by linarith
  simp only [le_tan_iff hc]
  constructor
  · rintro ⟨θ, hθ⟩
    rw [normalStress_eq, shearStress_eq, abs_mul, abs_of_nonneg hR] at hθ
    have h1 := abs_sin_cos_le (2 * θ) φ
    have h2 := mul_le_mul_of_nonneg_left h1 hR
    have h3 : -((σ₁ - σ₃) / 2 * (|cos (2 * θ)| * sin φ))
        ≤ (σ₁ - σ₃) / 2 * (cos (2 * θ) * sin φ) := by
      rw [← mul_neg, ← neg_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (neg_abs_le _) hs) hR
    linear_combination 2 * hθ + 2 * h2 + 2 * h3
  · intro h1
    refine ⟨π / 4 + φ / 2, ?_⟩
    rw [(at_critical σ₁ σ₃ φ).1, (at_critical σ₁ σ₃ φ).2,
      abs_of_nonneg (mul_nonneg hR hc.le)]
    linear_combination (1 / 2 : ℝ) * h1 - (σ₁ - σ₃) / 2 * sin_sq_add_cos_sq φ

/-- **At the limit only the planes at `±(π/4 + φ/2)` can slip.** -/
theorem slip_iff_of_eq (h3 : 0 < σ₃) (h : (σ₁ + σ₃) * sin φ = σ₁ - σ₃) (hφ : 0 < φ)
    (hφ' : φ < π / 2) (hθ : θ ∈ Ioc (-(π / 2)) (π / 2)) :
    normalStress σ₁ σ₃ θ * tan φ ≤ |shearStress σ₁ σ₃ θ| ↔
      θ = π / 4 + φ / 2 ∨ θ = -(π / 4 + φ / 2) := by
  have hc := cos_pos_of_angle hφ.le hφ'
  have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith [pi_pos])
  have hs1 : sin φ < 1 := by
    nlinarith [sin_sq_add_cos_sq φ, sin_le_one φ, mul_pos hc hc]
  have hR : 0 < (σ₁ - σ₃) / 2 := by
    have h1 : 0 < σ₁ := by
      by_contra h1
      nlinarith
    have := mul_pos (add_pos h1 h3) hs
    linarith
  have key : normalStress σ₁ σ₃ θ * tan φ ≤ |shearStress σ₁ σ₃ θ| ↔
      1 ≤ |sin (2 * θ)| * cos φ - cos (2 * θ) * sin φ := by
    rw [le_tan_iff hc, normalStress_eq, shearStress_eq, abs_mul, abs_of_pos hR,
      ← sub_nonneg,
      show (σ₁ - σ₃) / 2 * |sin (2 * θ)| * cos φ
          - ((σ₁ + σ₃) / 2 + (σ₁ - σ₃) / 2 * cos (2 * θ)) * sin φ
        = (σ₁ - σ₃) / 2 * (|sin (2 * θ)| * cos φ - cos (2 * θ) * sin φ - 1) by
        linear_combination (-1 / 2 : ℝ) * h,
      mul_nonneg_iff_of_pos_left hR, sub_nonneg]
  have hcos : 1 ≤ |sin (2 * θ)| * cos φ - cos (2 * θ) * sin φ ↔ cos (2 * θ) = -sin φ := by
    have h1 := sin_sq_add_cos_sq (2 * θ)
    have h2 := sin_sq_add_cos_sq φ
    rw [← sq_abs (sin (2 * θ))] at h1
    constructor
    · intro h3
      nlinarith [sq_nonneg (|sin (2 * θ)| - cos φ), sq_nonneg (cos (2 * θ) + sin φ)]
    · intro h3
      have h4 : |sin (2 * θ)| = cos φ := by
        rw [h3] at h1
        exact (sq_eq_sq₀ (abs_nonneg _) hc.le).1 (by linear_combination h1 - h2)
      rw [h4, h3]
      exact le_of_eq (by linear_combination -h2)
  have habs : cos (2 * θ) = -sin φ ↔ |2 * θ| = φ + π / 2 := by
    rw [← cos_add_pi_div_two, ← cos_abs (2 * θ)]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have h1 : |2 * θ| ≤ π := by
      rw [abs_le]
      constructor <;> linarith [hθ.1, hθ.2]
    exact injOn_cos ⟨abs_nonneg _, h1⟩ ⟨by linarith [pi_pos], by linarith⟩ h
  rw [key, hcos, habs, abs_eq (by linarith [pi_pos])]
  constructor <;> rintro (h | h)
  exacts [.inl (by linarith), .inr (by linarith), .inl (by linarith), .inr (by linarith)]

/-- **No plane is over the limit** exactly if `|σ₁ - σ₃| ≤ (σ₁ + σ₃) sin φ`. -/
theorem forall_stable_iff (hφ : 0 ≤ φ) (hφ' : φ < π / 2) :
    (∀ θ, |shearStress σ₁ σ₃ θ| ≤ normalStress σ₁ σ₃ θ * tan φ) ↔
      |σ₁ - σ₃| ≤ (σ₁ + σ₃) * sin φ := by
  have hc := cos_pos_of_angle hφ hφ'
  have hs : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ (by linarith [pi_pos])
  have iff : ∀ s t : ℝ, t ≤ s * tan φ ↔ t * cos φ ≤ s * sin φ := fun s t => by
    rw [tan_eq_sin_div_cos, mul_div_assoc', le_div_iff₀ hc]
  simp only [iff]
  constructor
  · intro h
    have main : ∀ a b : ℝ, (∀ θ, |shearStress a b θ| * cos φ ≤ normalStress a b θ * sin φ) →
        b ≤ a → a - b ≤ (a + b) * sin φ := by
      intro a b h hab
      have h1 := h (π / 4 + φ / 2)
      rw [(at_critical a b φ).1, (at_critical a b φ).2,
        abs_of_nonneg (mul_nonneg (by linarith) hc.le)] at h1
      linear_combination 2 * h1 - (a - b) * sin_sq_add_cos_sq φ
    rcases le_total σ₃ σ₁ with h1 | h1
    · rw [abs_of_nonneg (sub_nonneg.2 h1)]
      exact main σ₁ σ₃ h h1
    · rw [abs_of_nonpos (sub_nonpos.2 h1), neg_sub, add_comm]
      refine main σ₃ σ₁ (fun θ => ?_) h1
      have e1 : normalStress σ₃ σ₁ θ = normalStress σ₁ σ₃ (θ + π / 2) := by
        simp only [normalStress, cos_add_pi_div_two, sin_add_pi_div_two]
        ring
      have e2 : shearStress σ₃ σ₁ θ = shearStress σ₁ σ₃ (θ + π / 2) := by
        simp only [shearStress, cos_add_pi_div_two, sin_add_pi_div_two]
        ring
      rw [e1, e2]
      exact h _
  · intro h θ
    rw [normalStress_eq, shearStress_eq, abs_mul]
    have h1 := abs_sin_cos_le (2 * θ) φ
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg ((σ₁ - σ₃) / 2))
    have h3 : -(|(σ₁ - σ₃) / 2| * |cos (2 * θ)|) * sin φ
        ≤ (σ₁ - σ₃) / 2 * cos (2 * θ) * sin φ := by
      rw [← abs_mul]
      exact mul_le_mul_of_nonneg_right (neg_abs_le _) hs
    have h4 : |(σ₁ - σ₃) / 2| = |σ₁ - σ₃| / 2 := by rw [abs_div, abs_two]
    linear_combination h2 + h3 + (1 / 2 : ℝ) * h + h4

/-- **Rankine's limits** of the horizontal stress `σ_h` under the vertical stress `σ_v`. -/
theorem rankine_iff {σv σh : ℝ} (hφ : 0 ≤ φ) (hφ' : φ < π / 2) :
    (∀ θ, |shearStress σv σh θ| ≤ normalStress σv σh θ * tan φ) ↔
      (1 - sin φ) / (1 + sin φ) * σv ≤ σh ∧ σh ≤ (1 + sin φ) / (1 - sin φ) * σv := by
  have hc := cos_pos_of_angle hφ hφ'
  have hs : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ (by linarith [pi_pos])
  have hs1 : sin φ < 1 := by
    nlinarith [sin_sq_add_cos_sq φ, sin_le_one φ, mul_pos hc hc]
  have h1 : 0 < 1 + sin φ := by linarith
  have h2 : 0 < 1 - sin φ := by linarith
  rw [forall_stable_iff hφ hφ', abs_le, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ h1,
    le_div_iff₀ h2]
  constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith

/-- **The infinite slope**: on a plane parallel to the surface at which the weight `W` per area
rests, the normal stress is `W cos α` and the shear stress `W sin α`. The slope of angle `α` is
stable exactly up to the angle of friction. -/
theorem slope_stable_iff {W α : ℝ} (hW : 0 < W) (hα : 0 ≤ α) (hα' : α < π / 2) (hφ : 0 ≤ φ)
    (hφ' : φ < π / 2) : |W * sin α| ≤ W * cos α * tan φ ↔ α ≤ φ := by
  have hc := cos_pos_of_angle hα hα'
  have hs : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi hα (by linarith [pi_pos])
  have mem : ∀ x, 0 ≤ x → x < π / 2 → x ∈ Ioo (-(π / 2)) (π / 2) := fun x h h' =>
    ⟨by linarith [pi_pos], h'⟩
  rw [abs_of_nonneg (mul_nonneg hW.le hs), mul_assoc, mul_le_mul_iff_right₀ hW, mul_comm,
    ← div_le_iff₀ hc, ← tan_eq_sin_div_cos,
    strictMonoOn_tan.le_iff_le (mem α hα hα') (mem φ hφ hφ')]

/-- The sign of the derivative of `T e^{kθ}` is that of `T' + k T`. -/
private theorem hasDerivAt_mul_exp {T : ℝ → ℝ} {T' θ : ℝ} (h : HasDerivAt T T' θ) (k : ℝ) :
    HasDerivAt (fun θ => T θ * exp (k * θ)) ((T' + k * T θ) * exp (k * θ)) θ := by
  refine (h.fun_mul ((hasDerivAt_id θ).const_mul k).exp).congr_deriv ?_
  simp only [id]
  ring

/-- **The capstan**: a rope wound around a post with the tension `T θ` obeys on each element
`|T'| ≤ μ T` (the normal force per angle is `T` and the friction `T'`); hence the tensions at the
ends differ by at most the factor `e^{μθ}`. -/
theorem capstan_bounds {μ Θ : ℝ} {T : ℝ → ℝ} (hΘ : 0 ≤ Θ)
    (h : ∀ θ ∈ Icc 0 Θ, ∃ T', HasDerivAt T T' θ ∧ |T'| ≤ μ * T θ) :
    T 0 * exp (-(μ * Θ)) ≤ T Θ ∧ T Θ ≤ T 0 * exp (μ * Θ) := by
  have d : ∀ k : ℝ, ∀ θ ∈ Icc 0 Θ, HasDerivAt (fun θ => T θ * exp (k * θ))
      ((deriv T θ + k * T θ) * exp (k * θ)) θ ∧ |deriv T θ| ≤ μ * T θ := by
    intro k θ hθ
    obtain ⟨T', hT, hb⟩ := h θ hθ
    rw [hT.deriv]
    exact ⟨hasDerivAt_mul_exp hT k, hb⟩
  have cont : ∀ k : ℝ, ContinuousOn (fun θ => T θ * exp (k * θ)) (Icc 0 Θ) := fun k θ hθ =>
    (d k θ hθ).1.continuousAt.continuousWithinAt
  have low : MonotoneOn (fun θ => T θ * exp (μ * θ)) (Icc 0 Θ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (cont μ)
      (fun θ hθ => (d μ θ (interior_subset hθ)).1.hasDerivWithinAt) fun θ hθ => ?_
    have hb := (abs_le.1 (d μ θ (interior_subset hθ)).2).1
    exact mul_nonneg (by linarith) (exp_pos _).le
  have up : AntitoneOn (fun θ => T θ * exp (-μ * θ)) (Icc 0 Θ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (cont (-μ))
      (fun θ hθ => (d (-μ) θ (interior_subset hθ)).1.hasDerivWithinAt) fun θ hθ => ?_
    have hb := (abs_le.1 (d (-μ) θ (interior_subset hθ)).2).2
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le
  have h1 := low (left_mem_Icc.2 hΘ) (right_mem_Icc.2 hΘ) hΘ
  have h2 := up (left_mem_Icc.2 hΘ) (right_mem_Icc.2 hΘ) hΘ
  simp only [mul_zero, exp_zero, mul_one, neg_mul] at h1 h2
  rw [exp_neg] at h2 ⊢
  exact ⟨(mul_inv_le_iff₀ (exp_pos _)).2 h1, (mul_inv_le_iff₀ (exp_pos _)).1 h2⟩

end PhysicsMath.SoftMatter.Granular

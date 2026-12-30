module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import PhysicsMath.Relativity.CosmicStrings.Spacetime
public import PhysicsMath.Relativity.General.Basic

/-!
# The conical space around a cosmic string

Outside a string the metric is `diag(1, -1, -(αρ)², -1)` with `α = 1 - κμ/(2π)`. It is flat: the
map `θ ↦ αθ` makes it the metric of Minkowski's spacetime, but it covers only the angles up to
`2πα`, so the circles have the circumference `2παρ`. A body at rest is not attracted by the string.
Free bodies and light rays move on straight lines of the plane with the angle `αθ`, and every ray
that passes the string turns by `π/α` in the angle `θ`, however far from the string it passes and
in whichever sense; in flat space this is `π`.

## Physical assumptions
Bodies and light move on geodesics (see `General/Basic.lean`); the metric is that of
`Spacetime.lean`.

## Main definitions
- `coneMetric α`, `unrolled α x`: the Cartesian coordinates of the plane with the angle `αθ`

## Main results
- `riemann_coneMetric`: the curvature vanishes
- `coneMetric_eq_pullback`: the map to Cartesian coordinates is an isometry
- `circumference_coneMetric`
- `isGeodesic_atRest`: a body at rest stays at rest, for every profile of the string
- `IsGeodesic.unrolled_eq`: geodesics are straight lines
- `IsGeodesic.abs_theta_sub_lt`, `IsGeodesic.tendsto_theta`: the angle swept by a ray

## References
- A. Vilenkin, *Gravitational field of vacuum domain walls and strings*, Phys. Rev. D **23**, 852
  (1981), doi 10.1103/PhysRevD.23.852
- J. R. Gott, *Gravitational lensing effects of vacuum strings: exact solutions*, Astrophys. J.
  **288**, 422 (1985), doi 10.1086/162808
-/

@[expose] public section

open Set Real Filter MeasureTheory PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
  PhysicsMath.Relativity.General
open scoped ContDiff Topology Matrix

namespace PhysicsMath.Relativity.CosmicStrings

variable {α : ℝ} {y : Fin 4 → ℝ} {x : ℝ → Fin 4 → ℝ}

theorem contDiff_coneProfile (α : ℝ) : ContDiff ℝ ∞ fun r : ℝ => α * r :=
  contDiff_const.mul contDiff_id

/-- The metric `diag(1, -1, -(αρ)², -1)` outside of a string. -/
noncomputable def coneMetric (α : ℝ) : ChartMetric 4 :=
  stringMetric _ (contDiff_coneProfile α)

private theorem deriv_coneProfile (α : ℝ) : deriv (fun r : ℝ => α * r) = fun _ => α :=
  funext fun r => ((hasDerivAt_id r).const_mul α).deriv.trans (mul_one α)

/-- **The space around a string is flat**: the Riemann tensor vanishes. -/
theorem riemann_coneMetric (hy : y ∈ (coneMetric α).domain) (c d : Fin 4) :
    (coneMetric α).riemann y c d = 0 := by
  rw [coneMetric, riemann_stringMetric (contDiff_coneProfile α) hy, deriv_coneProfile,
    deriv_const]
  have h : !![(0 : ℝ), 0, 0, 0; 0, 0, -(α * y 1 * 0), 0; 0, 0 / (α * y 1), 0, 0; 0, 0, 0, 0]
      = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h, smul_zero]

/-- The Cartesian coordinates `(x⁰, ρ cos αθ, ρ sin αθ, z)`. -/
noncomputable def coneEmbedding (α : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![y 0, y 1 * cos (α * y 2), y 1 * sin (α * y 2), y 3]

/-- The Jacobian matrix of `coneEmbedding`. -/
noncomputable def coneJacobian (α : ℝ) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
    0, cos (α * y 2), -(α * y 1 * sin (α * y 2)), 0;
    0, sin (α * y 2), α * y 1 * cos (α * y 2), 0;
    0, 0, 0, 1]

theorem hasFDerivAt_coneEmbedding (α : ℝ) (y : Fin 4 → ℝ) :
    HasFDerivAt (coneEmbedding α) (Matrix.toLin' (coneJacobian α y)).toContinuousLinearMap y := by
  have hp : ∀ i : Fin 4, HasFDerivAt (fun y : Fin 4 → ℝ => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) y :=
    fun i => hasFDerivAt_apply i y
  have hθ := (hp 2).const_mul α
  refine hasFDerivAt_pi'.2 fun i => ?_
  fin_cases i
  · refine (hp 0).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [coneJacobian, dotProduct, Fin.sum_univ_four]
  · refine ((hp 1).mul hθ.cos).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [coneJacobian, dotProduct, Fin.sum_univ_four]
    ring
  · refine ((hp 1).mul hθ.sin).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [coneJacobian, dotProduct, Fin.sum_univ_four]
    ring
  · refine (hp 3).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [coneJacobian, dotProduct, Fin.sum_univ_four]

/-- **The map to Cartesian coordinates is an isometry**: the metric is the pull-back
`Jᵀ diag(1, -1, -1, -1) J` of Minkowski's metric. -/
theorem coneMetric_eq_pullback (α : ℝ) (y : Fin 4 → ℝ) :
    (coneMetric α).toFun y
      = (coneJacobian α y)ᵀ * Matrix.diagonal ![1, -1, -1, -1] * coneJacobian α y := by
  have h := sin_sq_add_cos_sq (α * y 2)
  ext i j
  rw [coneMetric, stringMetric_toFun, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [coneJacobian, stringDiagonal]
  · linear_combination h
  · ring
  · ring
  · linear_combination (α * y 1) ^ 2 * h

/-- **The circles around the string are too short**: the circumference of the circle of radius `ρ`
is `2παρ`. -/
theorem circumference_coneMetric {ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ) :
    ∫ θ in (0)..(2 * π), √(-(coneMetric α).toFun ![0, ρ, θ, 0] 2 2) = 2 * π * α * ρ := by
  have h : ∀ θ, √(-(coneMetric α).toFun ![0, ρ, θ, 0] 2 2) = α * ρ := fun θ => by
    rw [coneMetric, stringMetric_toFun, Matrix.diagonal_apply_eq]
    simp [stringDiagonal, sqrt_sq (mul_nonneg hα hρ)]
  simp only [h, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-! ### Geodesics -/

/-- The term of the geodesic equation for the metric of a string:
`(0, -b b' θ'², 2 (b'/b) ρ' θ', 0)`. -/
theorem geodesicTerm_stringMetric {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hy : y ∈ stringDomain b)
    (v : Fin 4 → ℝ) :
    geodesicTerm (stringMetric b hb) y v
      = ![0, -(b (y 1) * deriv b (y 1)) * v 2 ^ 2, 2 * (deriv b (y 1) / b (y 1)) * v 1 * v 2,
        0] := by
  ext i
  simp only [geodesicTerm, christoffel_stringMetric hb hy, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Fin.sum_univ_four, Matrix.mulVec, dotProduct]
  fin_cases i <;> simp [stringSymbols] <;> ring

/-- **A body at rest is not attracted by a string**: `(λ, ρ, θ, z)` with constant `ρ`, `θ`, `z` is
a geodesic, whatever the profile of the string. -/
theorem isGeodesic_atRest {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) {ρ θ z : ℝ} (hρ : b ρ ≠ 0) :
    IsGeodesic (stringMetric b hb) fun l => ![l, ρ, θ, z] := by
  have hd : ∀ l : ℝ, HasDerivAt (fun l => ![l, ρ, θ, z]) ![1, 0, 0, 0] l := by
    intro l
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hasDerivAt_id l
    all_goals exact hasDerivAt_const _ _
  have hd' : deriv (fun l : ℝ => ![l, ρ, θ, z]) = fun _ => ![1, 0, 0, 0] :=
    funext fun l => (hd l).deriv
  refine ⟨contDiff_pi.2 fun i => ?_, fun _ => hρ, fun l => ?_⟩
  · fin_cases i
    · exact contDiff_id
    all_goals exact contDiff_const
  · rw [hd', geodesicTerm_stringMetric hb (show ![l, ρ, θ, z] ∈ stringDomain b from hρ)]
    refine (hasDerivAt_const l _).congr_deriv ?_
    ext i
    fin_cases i <;> simp

/-- The point `(ρ cos αθ, ρ sin αθ)` of the unrolled plane. -/
noncomputable def unrolled (α : ℝ) (x : ℝ → Fin 4 → ℝ) (l : ℝ) : ℝ × ℝ :=
  (x l 1 * cos (α * x l 2), x l 1 * sin (α * x l 2))

/-- The components of a geodesic of the conical space, their derivatives and the equations. -/
private theorem IsGeodesic.components (hx : IsGeodesic (coneMetric α) x) (hα : α ≠ 0) (l : ℝ) :
    x l 1 ≠ 0 ∧ (∀ i, HasDerivAt (fun l => x l i) (deriv x l i) l) ∧
      HasDerivAt (fun l => deriv x l 0) 0 l ∧
      HasDerivAt (fun l => deriv x l 1) (α ^ 2 * x l 1 * deriv x l 2 ^ 2) l ∧
      HasDerivAt (fun l => deriv x l 2) (-(2 * deriv x l 1 * deriv x l 2 / x l 1)) l ∧
      HasDerivAt (fun l => deriv x l 3) 0 l := by
  have hm : x l ∈ stringDomain fun r => α * r := hx.mem_domain l
  have hρ : x l 1 ≠ 0 := right_ne_zero_of_mul hm
  have hd : HasDerivAt x (deriv x l) l := (hx.contDiff.differentiable two_ne_zero l).hasDerivAt
  have he := hx.equation l
  rw [coneMetric, geodesicTerm_stringMetric (contDiff_coneProfile α) hm, deriv_coneProfile] at he
  have h := hasDerivAt_pi.1 he
  refine ⟨hρ, hasDerivAt_pi.1 hd, (h 0).congr_deriv (by simp), (h 1).congr_deriv ?_,
    (h 2).congr_deriv ?_, (h 3).congr_deriv (by simp)⟩
  · simp only [Pi.neg_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · simp only [Pi.neg_apply, Matrix.cons_val]
    field_simp

private theorem eq_add_mul_of_hasDerivAt {f f' : ℝ → ℝ} (h : ∀ l, HasDerivAt f (f' l) l)
    (h' : ∀ l, HasDerivAt f' 0 l) (l : ℝ) : f l = f 0 + l * f' 0 := by
  have h1 : ∀ s, f' s = f' 0 := fun s =>
    is_const_of_deriv_eq_zero (fun t => (h' t).differentiableAt) (fun t => (h' t).deriv) s 0
  have h2 : ∀ s, HasDerivAt (fun s => f s - s * f' 0) 0 s := fun s =>
    ((h s).sub ((hasDerivAt_id s).mul_const (f' 0))).congr_deriv (by rw [h1 s]; ring)
  have h3 := is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt) (fun s => (h2 s).deriv)
    l 0
  simp only [zero_mul, sub_zero] at h3
  linarith

/-- The velocity of the unrolled point. -/
noncomputable def unrolledVelocity (α : ℝ) (x : ℝ → Fin 4 → ℝ) (l : ℝ) : ℝ × ℝ :=
  (deriv x l 1 * cos (α * x l 2) - α * x l 1 * deriv x l 2 * sin (α * x l 2),
    deriv x l 1 * sin (α * x l 2) + α * x l 1 * deriv x l 2 * cos (α * x l 2))

/-- **Geodesics of the conical space are straight lines** of the unrolled plane, and `x⁰` and `z`
are affine in the parameter. -/
theorem IsGeodesic.unrolled_eq (hx : IsGeodesic (coneMetric α) x) (hα : α ≠ 0) (l : ℝ) :
    unrolled α x l = unrolled α x 0 + l • unrolledVelocity α x 0 ∧
      unrolledVelocity α x l = unrolledVelocity α x 0 ∧
      x l 0 = x 0 0 + l * deriv x 0 0 ∧ x l 3 = x 0 3 + l * deriv x 0 3 := by
  have h := IsGeodesic.components hx hα
  have hθ : ∀ s, HasDerivAt (fun s => α * x s 2) (α * deriv x s 2) s := fun s =>
    ((h s).2.1 2).const_mul α
  have hX : ∀ s, HasDerivAt (fun s => (unrolled α x s).1) (unrolledVelocity α x s).1 s := fun s =>
    (((h s).2.1 1).mul (hθ s).cos).congr_deriv (by simp only [unrolledVelocity]; ring)
  have hY : ∀ s, HasDerivAt (fun s => (unrolled α x s).2) (unrolledVelocity α x s).2 s := fun s =>
    (((h s).2.1 1).mul (hθ s).sin).congr_deriv (by simp only [unrolledVelocity]; ring)
  have hX' : ∀ s, HasDerivAt (fun s => (unrolledVelocity α x s).1) 0 s := fun s => by
    obtain ⟨hρ, hd, -, h1, h2, -⟩ := h s
    have := ((h1.mul (hθ s).cos).sub ((((hd 1).const_mul α).mul h2).mul (hθ s).sin))
    refine this.congr_deriv ?_
    simp only [Pi.mul_apply]
    field_simp
    ring
  have hY' : ∀ s, HasDerivAt (fun s => (unrolledVelocity α x s).2) 0 s := fun s => by
    obtain ⟨hρ, hd, -, h1, h2, -⟩ := h s
    have := ((h1.mul (hθ s).sin).add ((((hd 1).const_mul α).mul h2).mul (hθ s).cos))
    refine this.congr_deriv ?_
    simp only [Pi.mul_apply]
    field_simp
    ring
  have hc : ∀ {f : ℝ → ℝ}, (∀ s, HasDerivAt f 0 s) → f l = f 0 := fun hf =>
    is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) l 0
  refine ⟨?_, Prod.ext (hc hX') (hc hY'),
    eq_add_mul_of_hasDerivAt (fun s => (h s).2.1 0) (fun s => (h s).2.2.1) l,
    eq_add_mul_of_hasDerivAt (fun s => (h s).2.1 3) (fun s => (h s).2.2.2.2.2) l⟩
  exact Prod.ext (eq_add_mul_of_hasDerivAt hX hX' l) (eq_add_mul_of_hasDerivAt hY hY' l)

/-- The **angular momentum** `ρ cos · (ρ sin)' - ρ sin · (ρ cos)'` of the unrolled motion. -/
noncomputable def coneMomentum (α : ℝ) (x : ℝ → Fin 4 → ℝ) : ℝ :=
  (unrolled α x 0).1 * (unrolledVelocity α x 0).2
    - (unrolled α x 0).2 * (unrolledVelocity α x 0).1

/-- `α ρ² θ' = h` is constant along a geodesic. -/
theorem IsGeodesic.angular_momentum (hx : IsGeodesic (coneMetric α) x) (hα : α ≠ 0) (l : ℝ) :
    α * x l 1 ^ 2 * deriv x l 2 = coneMomentum α x := by
  obtain ⟨hP, hV, -⟩ := IsGeodesic.unrolled_eq hx hα l
  have h : (unrolled α x l).1 * (unrolledVelocity α x l).2
      - (unrolled α x l).2 * (unrolledVelocity α x l).1 = α * x l 1 ^ 2 * deriv x l 2 := by
    simp only [unrolled, unrolledVelocity]
    linear_combination α * x l 1 ^ 2 * deriv x l 2 * sin_sq_add_cos_sq (α * x l 2)
  rw [← h, hP, hV, coneMomentum]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- **The angle along a ray**: for a geodesic that does not move radially,
`θ(λ) = θ(0) + (arctan((V²λ + P·V)/h) - arctan(P·V/h))/α`, with the position `P` and the velocity
`V` of the unrolled point at `λ = 0` and the angular momentum `h`. -/
theorem IsGeodesic.theta_eq (hx : IsGeodesic (coneMetric α) x) (hα : α ≠ 0)
    (h0 : coneMomentum α x ≠ 0) (l : ℝ) :
    let P := unrolled α x 0
    let V := unrolledVelocity α x 0
    x l 2 = x 0 2 + (arctan (((V.1 ^ 2 + V.2 ^ 2) * l + (P.1 * V.1 + P.2 * V.2))
        / coneMomentum α x) - arctan ((P.1 * V.1 + P.2 * V.2) / coneMomentum α x)) / α := by
  intro P V
  set h := coneMomentum α x with hh
  have hhPV : h = P.1 * V.2 - P.2 * V.1 := rfl
  have hV : V.1 ^ 2 + V.2 ^ 2 ≠ 0 := fun hc => by
    have h1 : V.1 = 0 := by nlinarith [sq_nonneg V.1, sq_nonneg V.2]
    have h2 : V.2 = 0 := by nlinarith [sq_nonneg V.1, sq_nonneg V.2]
    exact h0 (by rw [hhPV, h1, h2]; ring)
  have hρ : ∀ s, x s 1 ^ 2 = (P.1 + s * V.1) ^ 2 + (P.2 + s * V.2) ^ 2 := fun s => by
    have hP := (IsGeodesic.unrolled_eq hx hα s).1
    have h1 : x s 1 * cos (α * x s 2) = P.1 + s * V.1 := congrArg Prod.fst hP
    have h2 : x s 1 * sin (α * x s 2) = P.2 + s * V.2 := congrArg Prod.snd hP
    rw [← h1, ← h2]
    linear_combination -(x s 1 ^ 2) * sin_sq_add_cos_sq (α * x s 2)
  have hd : ∀ s, HasDerivAt (fun s => x s 2
      - arctan (((V.1 ^ 2 + V.2 ^ 2) * s + (P.1 * V.1 + P.2 * V.2)) / h) / α) 0 s := by
    intro s
    obtain ⟨hρ0, hc, -⟩ := IsGeodesic.components hx hα s
    have ha := ((((hasDerivAt_id s).const_mul (V.1 ^ 2 + V.2 ^ 2)).add_const
      (P.1 * V.1 + P.2 * V.2)).div_const h).arctan.div_const α
    refine ((hc 2).sub ha).congr_deriv ?_
    have hθ : deriv x s 2 = h / (α * x s 1 ^ 2) := by
      rw [eq_div_iff (mul_ne_zero hα (pow_ne_zero 2 hρ0)), hh,
        ← IsGeodesic.angular_momentum hx hα s]
      ring
    have key : h ^ 2 + ((V.1 ^ 2 + V.2 ^ 2) * s + (P.1 * V.1 + P.2 * V.2)) ^ 2
        = (V.1 ^ 2 + V.2 ^ 2) * x s 1 ^ 2 := by
      rw [hρ, hhPV]
      ring
    have hq : 1 + (((V.1 ^ 2 + V.2 ^ 2) * s + (P.1 * V.1 + P.2 * V.2)) / h) ^ 2
        = (V.1 ^ 2 + V.2 ^ 2) * x s 1 ^ 2 / h ^ 2 := by
      rw [← key]
      field_simp
    rw [hθ]
    simp only [id_eq]
    rw [hq]
    field_simp
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
    l 0
  simp only [mul_zero, zero_add] at hc
  rw [sub_div]
  linarith

/-- **No ray sweeps more than `π/α`**: between any two points of a geodesic the angle `θ` changes
by less than `π/|α|`. -/
theorem IsGeodesic.abs_theta_sub_lt (hx : IsGeodesic (coneMetric α) x) (hα : α ≠ 0) (l₁ l₂ : ℝ) :
    |x l₁ 2 - x l₂ 2| < π / |α| := by
  by_cases h0 : coneMomentum α x = 0
  · have hc : x l₁ 2 = x l₂ 2 := by
      have hd : ∀ s, deriv x s 2 = 0 := fun s => by
        have h := IsGeodesic.angular_momentum hx hα s
        rw [h0] at h
        exact (mul_eq_zero.1 h).resolve_left
          (mul_ne_zero hα (pow_ne_zero 2 (IsGeodesic.components hx hα s).1))
      exact is_const_of_deriv_eq_zero
        (fun s => ((IsGeodesic.components hx hα s).2.1 2).differentiableAt)
        (fun s => ((IsGeodesic.components hx hα s).2.1 2).deriv.trans (hd s)) l₁ l₂
    rw [hc, sub_self, abs_zero]
    exact div_pos pi_pos (abs_pos.2 hα)
  · rw [IsGeodesic.theta_eq hx hα h0 l₁, IsGeodesic.theta_eq hx hα h0 l₂, add_sub_add_left_eq_sub,
      ← sub_div, sub_sub_sub_cancel_right, abs_div]
    refine div_lt_div_of_pos_right (abs_sub_lt_iff.2 ⟨?_, ?_⟩) (abs_pos.2 hα) <;>
      refine (sub_lt_sub (arctan_lt_pi_div_two _) (neg_pi_div_two_lt_arctan _)).trans_eq ?_ <;>
      ring

/-- **Every ray that passes a string turns by the same angle**: along a geodesic with the angular
momentum `h > 0` the angle `θ` has limits at both ends, and they differ by `π/α`; for `h < 0` they
differ by `-π/α`. -/
theorem IsGeodesic.tendsto_theta (hx : IsGeodesic (coneMetric α) x) (hα : α ≠ 0)
    (h0 : coneMomentum α x ≠ 0) :
    ∃ θ₁ θ₂, Tendsto (fun l => x l 2) atBot (𝓝 θ₁) ∧ Tendsto (fun l => x l 2) atTop (𝓝 θ₂) ∧
      θ₂ - θ₁ = (if 0 < coneMomentum α x then π else -π) / α := by
  set P := unrolled α x 0
  set V := unrolledVelocity α x 0
  set h := coneMomentum α x with hh
  have hV : 0 < V.1 ^ 2 + V.2 ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun hc => h0 ?_
    have h1 : V.1 = 0 := by nlinarith [sq_nonneg V.1, sq_nonneg V.2]
    have h2 : V.2 = 0 := by nlinarith [sq_nonneg V.1, sq_nonneg V.2]
    rw [hh, show coneMomentum α x = P.1 * V.2 - P.2 * V.1 from rfl, h1, h2]
    ring
  set c := P.1 * V.1 + P.2 * V.2
  have key : ∀ (L : Filter ℝ) (a : ℝ),
      Tendsto (fun l => arctan (((V.1 ^ 2 + V.2 ^ 2) * l + c) / h)) L (𝓝 a) →
      Tendsto (fun l => x l 2) L (𝓝 (x 0 2 + (a - arctan (c / h)) / α)) := by
    intro L a ha
    exact (((ha.sub_const _).div_const α).const_add (x 0 2)).congr fun l =>
      (IsGeodesic.theta_eq hx hα h0 l).symm
  have htop : Tendsto (fun l : ℝ => (V.1 ^ 2 + V.2 ^ 2) * l + c) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hV)
  have hbot : Tendsto (fun l : ℝ => (V.1 ^ 2 + V.2 ^ 2) * l + c) atBot atBot :=
    tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot hV)
  have hat : Tendsto arctan atTop (𝓝 (π / 2)) :=
    tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop
  have hab : Tendsto arctan atBot (𝓝 (-(π / 2))) :=
    tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot
  rcases lt_or_gt_of_ne h0 with hn | hp
  · have h1 : Tendsto (fun l : ℝ => ((V.1 ^ 2 + V.2 ^ 2) * l + c) / h) atTop atBot :=
      htop.atTop_div_const_of_neg hn
    have h2 : Tendsto (fun l : ℝ => ((V.1 ^ 2 + V.2 ^ 2) * l + c) / h) atBot atTop :=
      (hbot.atBot_mul_const_of_neg (inv_lt_zero.2 hn)).congr fun _ => (div_eq_mul_inv _ _).symm
    refine ⟨_, _, key _ _ (hat.comp h2), key _ _ (hab.comp h1), ?_⟩
    rw [ite_eq_right (not_lt.2 hn.le)]
    ring
  · have h1 : Tendsto (fun l : ℝ => ((V.1 ^ 2 + V.2 ^ 2) * l + c) / h) atTop atTop :=
      htop.atTop_div_const hp
    have h2 : Tendsto (fun l : ℝ => ((V.1 ^ 2 + V.2 ^ 2) * l + c) / h) atBot atBot :=
      hbot.atBot_div_const hp
    refine ⟨_, _, key _ _ (hab.comp h2), key _ _ (hat.comp h1), ?_⟩
    rw [ite_eq_left hp]
    ring

end PhysicsMath.Relativity.CosmicStrings

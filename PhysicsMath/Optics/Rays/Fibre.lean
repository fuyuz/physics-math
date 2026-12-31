module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.GradientComp
public import PhysicsMath.Optics.Rays.Basic

/-!
# Graded-index fibres

In the plane with the coordinate `x` across and `z` along a fibre, the index
`n = n₀ sech αx` has the rays `sinh αx = U sin(αz + c)`: **all have the same period** `2π/α`, so
that a pulse does not spread by the choice of different rays in this way. For the profile
`n² = n₀²(1 - α²x²)` the period depends on the angle of the ray.

## Physical assumptions
Geometrical optics in an isotropic medium with the index `n`, as in `Rays/Basic.lean`.

## Main results
- `isRayOn_sechRay`: the rays of the profile `n₀ sech αx`
- `sechRay_periodic`, `sechRay_focus`: common period and common focal points
- `isRayOn_parabolicRay`, `parabolicRay_periodic`: the rays of `n₀ √(1 - α²x²)`, with the period
  `2π cos θ/α`

## References
- A. Fletcher, T. Murphy, A. Young, *Solutions of two optical problems*, Proc. R. Soc. Lond. A
  **223**, 216 (1954)
-/

@[expose] public section

open Set Real PhysicsMath.Mathematics
open scoped RealInnerProductSpace

namespace PhysicsMath.Optics.Rays

/-- The plane of the fibre: coordinate `0` is `x` (across), coordinate `1` is `z` (along). -/
abbrev FibrePlane := EuclideanSpace ℝ (Fin 2)

/-- The point with the coordinates `(x, z)`. -/
noncomputable def fibrePoint (x z : ℝ) : FibrePlane :=
  x • EuclideanSpace.single 0 1 + z • EuclideanSpace.single 1 1

theorem inner_single_fibrePoint (x z : ℝ) :
    ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), fibrePoint x z⟫ = x := by
  simp [fibrePoint, EuclideanSpace.inner_single_left]

theorem norm_fibrePoint (x z : ℝ) : ‖fibrePoint x z‖ = √(x ^ 2 + z ^ 2) := by
  simp [EuclideanSpace.norm_eq, fibrePoint, Fin.sum_univ_two]

theorem hasDerivAt_fibrePoint {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun t => fibrePoint (f t) (g t)) (fibrePoint f' g') t :=
  (hf.smul_const _).add (hg.smul_const _)

/-- A graph `z ↦ (f(z), z)` is a ray of an index `N(x)` if `N(f)/√(1 + f'²)` is a constant `κ`
and `κ f'' = √(1 + f'²) N'(f)`. -/
theorem isRayOn_graph {N f f' f'' N' : ℝ → ℝ} {κ : ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ∀ z, HasDerivAt f (f' z) z) (hf' : ∀ z, HasDerivAt f' (f'' z) z)
    (hc : ContDiff ℝ 2 f) (hN : ∀ z ∈ s, HasDerivAt N (N' z) (f z))
    (hκ : ∀ z ∈ s, N (f z) / √(f' z ^ 2 + 1) = κ)
    (heq : ∀ z ∈ s, κ * f'' z = √(f' z ^ 2 + 1) * N' z) :
    IsRayOn (fun w => N ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), w⟫) s
      (fun z => fibrePoint (f z) z) := by
  set r : ℝ → FibrePlane := fun z => fibrePoint (f z) z with hr
  have hd : ∀ z, HasDerivAt r (fibrePoint (f' z) 1) z := fun z =>
    hasDerivAt_fibrePoint (hf z) (hasDerivAt_id z)
  have hd' : deriv r = fun z => fibrePoint (f' z) 1 := funext fun z => (hd z).deriv
  have hn : ∀ z, ‖deriv r z‖ = √(f' z ^ 2 + 1) := fun z => by
    rw [hd', norm_fibrePoint, one_pow]
  have grad : ∀ z ∈ s, HasGradientAt
      (fun w => N ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), w⟫)
      (N' z • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (r z) := by
    intro z hz
    refine hasGradientAt_comp_inner ?_
    rw [hr, inner_single_fibrePoint]
    exact hN z hz
  refine ⟨hs, ?_, fun z _ => ?_, fun z hz => (grad z hz).differentiableAt, fun z hz => ?_⟩
  · have : ContDiff ℝ 2 r := by
      rw [hr]
      unfold fibrePoint
      fun_prop
    exact this.contDiffOn
  · rw [← norm_ne_zero_iff, hn]
    exact (sqrt_pos.2 (by positivity)).ne'
  have ev : (fun u => (N ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), r u⟫ / ‖deriv r u‖)
      • deriv r u) =ᶠ[nhds z] fun u => κ • fibrePoint (f' u) 1 := by
    filter_upwards [hs.mem_nhds hz] with w hw
    rw [hn, hr, inner_single_fibrePoint, hκ w hw, ← hr, hd']
  refine (((hasDerivAt_fibrePoint (hf' z) (hasDerivAt_const z 1)).const_smul
    κ).congr_of_eventuallyEq ev).congr_deriv ?_
  rw [(grad z hz).gradient, hn, smul_smul, ← heq z hz, fibrePoint, zero_smul, add_zero, smul_smul]

/-! ### The profile `n₀ sech αx` -/

/-- The index `n₀ sech αx`. -/
noncomputable def sechIndex (n₀ α : ℝ) (w : FibrePlane) : ℝ :=
  n₀ / cosh (α * ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), w⟫)

/-- The ray `sinh αx = U sin(αz + c)`. -/
noncomputable def sechRay (α U c z : ℝ) : FibrePlane :=
  fibrePoint (arsinh (U * sin (α * z + c)) / α) z

/-- **The rays of the profile `n₀ sech αx`.** -/
theorem isRayOn_sechRay {n₀ α : ℝ} (hα : α ≠ 0) (U c : ℝ) :
    IsRayOn (sechIndex n₀ α) univ (sechRay α U c) := by
  set f : ℝ → ℝ := fun z => arsinh (U * sin (α * z + c)) / α with hf
  set C : ℝ → ℝ := fun z => cosh (α * f z) with hC
  have hsinh : ∀ z, sinh (α * f z) = U * sin (α * z + c) := by
    intro z
    rw [hf]
    simp only
    rw [mul_div_cancel₀ _ hα, sinh_arsinh]
  have hC0 : ∀ z, 0 < C z := fun z => cosh_pos _
  have hCsq : ∀ z, C z ^ 2 = 1 + (U * sin (α * z + c)) ^ 2 := by
    intro z
    rw [hC]
    simp only
    rw [cosh_sq, hsinh, add_comm]
  have u : ∀ z, HasDerivAt (fun z => α * z + c) α z := fun z => by
    simpa using ((hasDerivAt_id z).const_mul α).add_const c
  have hd : ∀ z, HasDerivAt f (U * cos (α * z + c) / C z) z := by
    intro z
    refine ((((u z).sin).const_mul U).arsinh.div_const α).congr_deriv ?_
    have e : √(1 + (U * sin (α * z + c)) ^ 2) = C z := by
      rw [← hCsq, sqrt_sq (hC0 z).le]
    rw [e, smul_eq_mul]
    field_simp [(hC0 z).ne']
  have hdC : ∀ z, HasDerivAt C (sinh (α * f z) * (α * (U * cos (α * z + c) / C z))) z :=
    fun z => ((hd z).const_mul α).cosh
  have hd' : ∀ z, HasDerivAt (fun z => U * cos (α * z + c) / C z)
      (-(α * sinh (α * f z) * (1 + U ^ 2) / C z ^ 3)) z := by
    intro z
    refine ((((u z).cos).const_mul U).div (hdC z) (hC0 z).ne').congr_deriv ?_
    have h1 := hCsq z
    have h2 := sin_sq_add_cos_sq (α * z + c)
    have := (hC0 z).ne'
    rw [hsinh]
    field_simp
    linear_combination (-(U * sin (α * z + c))) * h1 - U ^ 3 * sin (α * z + c) * h2
  have hc : ContDiff ℝ 2 f := by
    rw [hf]
    have : ContDiff ℝ 2 arsinh := contDiff_arsinh
    fun_prop
  have len : ∀ z, √((U * cos (α * z + c) / C z) ^ 2 + 1) = √(1 + U ^ 2) / C z := by
    intro z
    have e : (U * cos (α * z + c) / C z) ^ 2 + 1 = (1 + U ^ 2) / C z ^ 2 := by
      have := (hC0 z).ne'
      field_simp
      linear_combination hCsq z + U ^ 2 * sin_sq_add_cos_sq (α * z + c)
    rw [e, sqrt_div (by positivity), sqrt_sq (hC0 z).le]
  have hN : ∀ x, HasDerivAt (fun x => n₀ / cosh (α * x))
      (-(n₀ * α * sinh (α * x)) / cosh (α * x) ^ 2) x := by
    intro x
    refine ((hasDerivAt_const x n₀).div (((hasDerivAt_id x).const_mul α).cosh)
      (cosh_pos _).ne').congr_deriv ?_
    simp only [id_eq, mul_one, zero_mul, zero_sub]
    ring
  have hroot : 0 < √(1 + U ^ 2) := sqrt_pos.2 (by positivity)
  refine isRayOn_graph (N := fun x => n₀ / cosh (α * x)) (κ := n₀ / √(1 + U ^ 2)) isOpen_univ hd
    hd' hc (fun z _ => hN (f z)) (fun z _ => ?_) (fun z _ => ?_)
  · have := (hC0 z).ne'
    rw [len]
    change n₀ / C z / (√(1 + U ^ 2) / C z) = n₀ / √(1 + U ^ 2)
    field_simp
  · have := (hC0 z).ne'
    have hs : √(1 + U ^ 2) ^ 2 = 1 + U ^ 2 := sq_sqrt (by positivity)
    rw [len]
    change n₀ / √(1 + U ^ 2) * -(α * sinh (α * f z) * (1 + U ^ 2) / C z ^ 3)
      = √(1 + U ^ 2) / C z * (-(n₀ * α * sinh (α * f z)) / C z ^ 2)
    field_simp
    rw [hs]

/-- **All rays have the same period** `2π/α` along the fibre. -/
theorem sechRay_periodic {α : ℝ} (hα : α ≠ 0) (U c z : ℝ) :
    sechRay α U c (z + 2 * π / α)
      = sechRay α U c z + (2 * π / α) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  have h : α * (z + 2 * π / α) + c = α * z + c + 2 * π := by
    field_simp
    ring
  rw [sechRay, sechRay, h, sin_add_two_pi, fibrePoint, fibrePoint, add_smul, add_assoc]

/-- **Common focal points**: all rays through the origin cross the axis again at `z = kπ/α`. -/
theorem sechRay_focus {α : ℝ} (hα : α ≠ 0) (U : ℝ) (k : ℤ) :
    sechRay α U 0 (k * π / α) = fibrePoint 0 (k * π / α) := by
  have h : α * (k * π / α) + 0 = k * π := by
    rw [add_zero, mul_div_cancel₀ _ hα]
  rw [sechRay, h, sin_int_mul_pi, mul_zero, arsinh_zero, zero_div]

/-! ### The profile `n₀ √(1 - α²x²)` -/

/-- The index `n₀ √(1 - α²x²)`. -/
noncomputable def parabolicIndex (n₀ α : ℝ) (w : FibrePlane) : ℝ :=
  n₀ * √(1 - α ^ 2 * ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), w⟫ ^ 2)

/-- The ray through the origin at the angle `θ` to the axis. -/
noncomputable def parabolicRay (α θ z : ℝ) : FibrePlane :=
  fibrePoint (sin θ / α * sin (α / cos θ * z)) z

/-- **The rays of the profile `n₀ √(1 - α²x²)`** are sine curves. -/
theorem isRayOn_parabolicRay {n₀ α θ : ℝ} (hα : α ≠ 0) (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    IsRayOn (parabolicIndex n₀ α) univ (parabolicRay α θ) := by
  have hc0 : 0 < cos θ := cos_pos_of_mem_Ioo hθ
  set β := α / cos θ with hβ
  set f : ℝ → ℝ := fun z => sin θ / α * sin (β * z) with hf
  have u : ∀ z, HasDerivAt (fun z => β * z) β z := fun z => by
    simpa using (hasDerivAt_id z).const_mul β
  have hd : ∀ z, HasDerivAt f (sin θ / cos θ * cos (β * z)) z := by
    intro z
    refine (((u z).sin).const_mul (sin θ / α)).congr_deriv ?_
    rw [hβ]
    field_simp
  have hd' : ∀ z, HasDerivAt (fun z => sin θ / cos θ * cos (β * z))
      (-(sin θ / cos θ * sin (β * z) * β)) z := by
    intro z
    refine (((u z).cos).const_mul (sin θ / cos θ)).congr_deriv ?_
    ring
  have hcd : ContDiff ℝ 2 f := by
    rw [hf]
    fun_prop
  have e : ∀ z, α ^ 2 * f z ^ 2 = sin θ ^ 2 * sin (α * z / cos θ) ^ 2 := by
    intro z
    simp only [hf, hβ]
    field_simp
  have hpos : ∀ z, 0 < 1 - α ^ 2 * f z ^ 2 := by
    intro z
    have h1 : sin θ ^ 2 < 1 := by
      have := sin_sq_add_cos_sq θ
      nlinarith
    have h2 := sin_sq_le_one (α * z / cos θ)
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (sin θ))
    rw [e]
    linarith
  have len : ∀ z, √((sin θ / cos θ * cos (β * z)) ^ 2 + 1)
      = √(1 - α ^ 2 * f z ^ 2) / cos θ := by
    intro z
    have e : (sin θ / cos θ * cos (β * z)) ^ 2 + 1 = (1 - α ^ 2 * f z ^ 2) / cos θ ^ 2 := by
      rw [hf]
      field_simp
      linear_combination sin θ ^ 2 * sin_sq_add_cos_sq (β * z) + sin_sq_add_cos_sq θ
    rw [e, sqrt_div (hpos z).le, sqrt_sq hc0.le]
  have hN : ∀ x, 0 < 1 - α ^ 2 * x ^ 2 → HasDerivAt (fun x => n₀ * √(1 - α ^ 2 * x ^ 2))
      (-(n₀ * α ^ 2 * x) / √(1 - α ^ 2 * x ^ 2)) x := by
    intro x hx
    refine (((((hasDerivAt_id x).pow 2).const_mul (α ^ 2)).const_sub 1).sqrt hx.ne'
      |>.const_mul n₀).congr_deriv ?_
    have := (sqrt_pos.2 hx).ne'
    simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    field_simp
  refine isRayOn_graph (N := fun x => n₀ * √(1 - α ^ 2 * x ^ 2)) (κ := n₀ * cos θ) isOpen_univ hd
    hd' hcd (fun z _ => hN (f z) (hpos z)) (fun z _ => ?_) (fun z _ => ?_)
  · have := (sqrt_pos.2 (hpos z)).ne'
    rw [len]
    field_simp
    rw [e]
  · have := (sqrt_pos.2 (hpos z)).ne'
    rw [len]
    simp only [hf, hβ]
    field_simp
    rw [← e, mul_div_cancel_right₀ _ this]

/-- The period of the sine ray is `2π cos θ/α`: it **depends on the angle**. -/
theorem parabolicRay_periodic {α θ : ℝ} (hα : α ≠ 0) (hθ : cos θ ≠ 0) (z : ℝ) :
    parabolicRay α θ (z + 2 * π * cos θ / α)
      = parabolicRay α θ z + (2 * π * cos θ / α) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  have h : α / cos θ * (z + 2 * π * cos θ / α) = α / cos θ * z + 2 * π := by
    field_simp
  rw [parabolicRay, parabolicRay, h, sin_add_two_pi, fibrePoint, fibrePoint, add_smul, add_assoc]

end PhysicsMath.Optics.Rays

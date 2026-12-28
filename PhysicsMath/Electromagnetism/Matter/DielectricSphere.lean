module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.Electromagnetism.Electrostatics.Static
public import PhysicsMath.Mathematics.MaximumPrinciple
public import PhysicsMath.Mathematics.ProductRule
public import PhysicsMath.Mathematics.Radius

/-!
# A dielectric sphere in a uniform field

A ball of radius `a` and permittivity `ε` is placed in the field `E₀`. The potential is

`φ = -3/(ε+2) E₀·x` inside, `φ = -E₀·x + (ε-1)/(ε+2) a³ E₀·x/|x|³` outside,

and it is the only one.

## Physical assumptions
- The electrostatic field has a potential, and there is no free charge: `∇ · D = 0` with
  `E = -∇φ`.
- The material of the ball is a **linear dielectric**, `D = εE` with a constant `ε > 0`, that is,
  `P = χE` with `χ = ε - 1`. This is a property of the material, an input. Outside is vacuum.
- At the surface the potential is continuous and the normal component of `D` is continuous (no
  free surface charge). These are the conditions that the weak form of Maxwell's equations gives at
  a plane (`Optics/Interfaces/Jumps.lean`); for the sphere they are part of the definition of a
  solution and are not derived here.
- Far away the field is `E₀`.

## Main definitions
- `IsDielectricSphere`, `potentialInside`, `potentialOutside`

## Main results
- `isDielectricSphere_potential`: existence
- `negGrad_potentialOutside_sphere`: the tangential field is continuous
- `IsDielectricSphere.eq_potential`: uniqueness, for every `ε > 0`
- `integral_polarization_sphere`: the dipole moment `4πa³ (ε-1)/(ε+2) E₀`

## References
- J. D. Jackson, *Classical Electrodynamics*, §4.4
-/

@[expose] public section

open MeasureTheory Filter Set Metric Matrix PhysicsMath.Mathematics
open scoped Topology ContDiff Real

namespace PhysicsMath.Electromagnetism.Matter

open Electrostatics (Space negGrad)

/-- A solution of the problem of a dielectric ball of radius `a` and permittivity `ε` in the field
`E₀`, given by the potentials inside and outside. -/
structure IsDielectricSphere (ε a : ℝ) (E₀ : Space) (φin φout : Space → ℝ) : Prop where
  /-- No charge inside: `∇ · (ε E) = 0`. -/
  harmonic_in : IsHarmonicOn φin {x | radius x < a}
  /-- No charge outside. -/
  harmonic_out : IsHarmonicOn φout {x | a < radius x}
  differentiable_in : ∀ x, radius x = a → DifferentiableAt ℝ φin x
  differentiable_out : ∀ x, radius x = a → DifferentiableAt ℝ φout x
  /-- The potential is continuous at the surface. -/
  continuity : ∀ x, radius x = a → φin x = φout x
  /-- The normal component of `D` is continuous: `ε ∂_r φ_in = ∂_r φ_out`. The derivative in the
  direction `x` is `a` times the radial derivative. -/
  flux : ∀ x, radius x = a → ε * fderiv ℝ φin x x = fderiv ℝ φout x x
  /-- Far away the potential is that of the uniform field `E₀`. -/
  uniform : Tendsto (fun x => φout x + E₀ ⬝ᵥ x) (cocompact Space) (𝓝 0)

/-- The potential `-3/(ε+2) E₀·x` inside the ball. -/
noncomputable def potentialInside (ε : ℝ) (E₀ x : Space) : ℝ :=
  -(3 / (ε + 2)) * (E₀ ⬝ᵥ x)

/-- The potential `-E₀·x + (ε-1)/(ε+2) a³ E₀·x/|x|³` outside the ball. -/
noncomputable def potentialOutside (ε a : ℝ) (E₀ x : Space) : ℝ :=
  -(E₀ ⬝ᵥ x) + (ε - 1) / (ε + 2) * a ^ 3 * ((E₀ ⬝ᵥ x) * (radiusSq x + 0) ^ (-(3 / 2) : ℝ))

theorem sq_rpow_neg_three_halves {r : ℝ} (hr : 0 ≤ r) :
    (r ^ 2) ^ (-(3 / 2) : ℝ) = (r ^ 3)⁻¹ := by
  have h : ((2 : ℕ) : ℝ) * (-(3 / 2)) = -((3 : ℕ) : ℝ) := by norm_num
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr, h, Real.rpow_neg hr, Real.rpow_natCast]

theorem potentialOutside_eq_div (ε a : ℝ) (E₀ x : Space) :
    potentialOutside ε a E₀ x
      = -(E₀ ⬝ᵥ x) + (ε - 1) / (ε + 2) * a ^ 3 * (E₀ ⬝ᵥ x) / radius x ^ 3 := by
  rw [potentialOutside, add_zero, ← radius_sq, sq_rpow_neg_three_halves (radius_nonneg x)]
  ring

/-! ### Derivatives -/

theorem hasFDerivAt_dot (E x : Space) :
    HasFDerivAt (fun y : Space => E ⬝ᵥ y)
      (∑ i, E i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x := by
  have h : (fun y : Space => E ⬝ᵥ y)
      = ⇑(∑ i, E i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) := by
    funext y
    simp [dotProduct]
  rw [h]
  exact ContinuousLinearMap.hasFDerivAt _

theorem differentiable_dot (E : Space) : Differentiable ℝ fun y : Space => E ⬝ᵥ y := fun x =>
  (hasFDerivAt_dot E x).differentiableAt

theorem contDiff_dot (E : Space) {n : ℕ∞ω} : ContDiff ℝ n fun y : Space => E ⬝ᵥ y :=
  ContDiff.sum fun i _ => contDiff_const.mul (contDiff_pi.1 contDiff_id i)

theorem partialDeriv_dot (E x : Space) (i : Fin 3) :
    partialDeriv i (fun y => E ⬝ᵥ y) x = E i := by
  rw [partialDeriv, (hasFDerivAt_dot E x).fderiv]
  simp [Pi.single_apply]

variable {x : Space}

theorem radiusSq_add_zero_ne (hx : x ≠ 0) : radiusSq x + 0 ≠ 0 := by
  rw [add_zero]
  exact (radiusSq_pos hx).ne'

theorem contDiffAt_rpow_radiusSq (hx : x ≠ 0) (p : ℝ) {n : ℕ∞ω} :
    ContDiffAt ℝ n (fun y : Space => (radiusSq y + 0) ^ p) x :=
  contDiffAt_radiusSq_add_rpow (radiusSq_add_zero_ne hx)

theorem differentiableAt_rpow_radiusSq (hx : x ≠ 0) (p : ℝ) :
    DifferentiableAt ℝ (fun y : Space => (radiusSq y + 0) ^ p) x :=
  (contDiffAt_rpow_radiusSq hx p (n := 1)).differentiableAt one_ne_zero

/-- The radial part: `|x|² ⋅ (|x|²)^(p-1) = (|x|²)^p`. -/
theorem sum_sq_mul_rpow (hx : x ≠ 0) (p : ℝ) :
    ∑ i, x i ^ 2 * (radiusSq x + 0) ^ (p - 1) = (radiusSq x + 0) ^ p := by
  have h : radiusSq x + 0 ≠ 0 := radiusSq_add_zero_ne hx
  have h' : ∑ i, x i ^ 2 = radiusSq x + 0 := by rw [add_zero, radiusSq]
  rw [← Finset.sum_mul, h', mul_comm, ← Real.rpow_add_one h, sub_add_cancel]

/-- The dipole potential `E·x/|x|³` has the gradient `E/|x|³ - 3 (E·x) x/|x|⁵`. -/
theorem partialDeriv_dipole (E : Space) (hx : x ≠ 0) (i : Fin 3) :
    partialDeriv i (fun y => (E ⬝ᵥ y) * (radiusSq y + 0) ^ (-(3 / 2) : ℝ)) x
      = E i * (radiusSq x + 0) ^ (-(3 / 2) : ℝ)
        - 3 * (E ⬝ᵥ x) * (x i * (radiusSq x + 0) ^ (-(5 / 2) : ℝ)) := by
  have he : (-(3 / 2) : ℝ) - 1 = -(5 / 2) := by norm_num
  rw [partialDeriv_mul (differentiable_dot E x) (differentiableAt_rpow_radiusSq hx _),
    partialDeriv_dot, partialDeriv_radiusSq_add_rpow i (radiusSq_add_zero_ne hx), he]
  ring

theorem isHarmonicOn_dot (E : Space) (U : Set Space) : IsHarmonicOn (fun y => E ⬝ᵥ y) U := by
  refine ⟨(contDiff_dot E).contDiffOn, fun x _ => ?_⟩
  have h : ∀ i : Fin 3, partialDeriv i (fun y : Space => E ⬝ᵥ y) = fun _ => E i := fun i =>
    funext fun y => partialDeriv_dot E y i
  simp [laplacian, h]

theorem isHarmonicOn_dipole (E : Space) {U : Set Space} (hU : (0 : Space) ∉ U) :
    IsHarmonicOn (fun y => (E ⬝ᵥ y) * (radiusSq y + 0) ^ (-(3 / 2) : ℝ)) U := by
  have hne : ∀ x ∈ U, x ≠ 0 := fun x hx h => hU (h ▸ hx)
  refine ⟨fun x hx => ((contDiff_dot E).contDiffAt.mul
    (contDiffAt_rpow_radiusSq (hne x hx) _)).contDiffWithinAt, fun x hxU => ?_⟩
  have hx := hne x hxU
  have h5 : (-(5 / 2) : ℝ) - 1 = -(7 / 2) := by norm_num
  have h2 : ∀ i : Fin 3,
      partialDeriv i (partialDeriv i fun y => (E ⬝ᵥ y) * (radiusSq y + 0) ^ (-(3 / 2) : ℝ)) x
      = -6 * (E i * x i) * (radiusSq x + 0) ^ (-(5 / 2) : ℝ)
        - 3 * (E ⬝ᵥ x) * (radiusSq x + 0) ^ (-(5 / 2) : ℝ)
        + 15 * (E ⬝ᵥ x) * (x i ^ 2 * (radiusSq x + 0) ^ (-(5 / 2) - 1 : ℝ)) := by
    intro i
    have he : (partialDeriv i fun y => (E ⬝ᵥ y) * (radiusSq y + 0) ^ (-(3 / 2) : ℝ))
        =ᶠ[𝓝 x] fun y => E i * (radiusSq y + 0) ^ (-(3 / 2) : ℝ)
          - 3 * (E ⬝ᵥ y) * (y i * (radiusSq y + 0) ^ (-(5 / 2) : ℝ)) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact partialDeriv_dipole E hy i
    have hA : DifferentiableAt ℝ (fun y : Space => E i * (radiusSq y + 0) ^ (-(3 / 2) : ℝ)) x :=
      (differentiableAt_rpow_radiusSq hx _).const_mul _
    have hB : DifferentiableAt ℝ (fun y : Space => 3 * (E ⬝ᵥ y)) x :=
      (differentiable_dot E x).const_mul _
    have hyi : DifferentiableAt ℝ (fun y : Space => y i) x := differentiableAt_apply i x
    have hC : DifferentiableAt ℝ (fun y : Space => y i * (radiusSq y + 0) ^ (-(5 / 2) : ℝ)) x :=
      hyi.mul (differentiableAt_rpow_radiusSq hx _)
    have he3 : (-(3 / 2) : ℝ) - 1 = -(5 / 2) := by norm_num
    have hBC : DifferentiableAt ℝ
        (fun y : Space => 3 * (E ⬝ᵥ y) * (y i * (radiusSq y + 0) ^ (-(5 / 2) : ℝ))) x :=
      hB.mul hC
    rw [partialDeriv_congr_of_eventuallyEq he, partialDeriv_sub hA hBC,
      partialDeriv_const_mul _ (differentiableAt_rpow_radiusSq hx _),
      partialDeriv_mul hB hC, partialDeriv_const_mul _ (differentiable_dot E x),
      partialDeriv_mul hyi (differentiableAt_rpow_radiusSq hx _), partialDeriv_dot,
      partialDeriv_radiusSq_add_rpow i (radiusSq_add_zero_ne hx),
      partialDeriv_radiusSq_add_rpow i (radiusSq_add_zero_ne hx), partialDeriv_coord, he3,
      Pi.single_eq_same]
    ring
  simp only [laplacian, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  have hs := sum_sq_mul_rpow hx (-(5 / 2))
  rw [← Finset.sum_mul] at hs
  have hE : ∑ i, E i * x i = E ⬝ᵥ x := by simp only [dotProduct]
  rw [hs, hE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- `1/|x|` is harmonic away from the origin. -/
theorem isHarmonicOn_inv_radius {U : Set Space} (hU : (0 : Space) ∉ U) :
    IsHarmonicOn (fun y => (radiusSq y + 0) ^ (-(1 / 2) : ℝ)) U := by
  have hne : ∀ x ∈ U, x ≠ 0 := fun x hx h => hU (h ▸ hx)
  refine ⟨fun x hx => (contDiffAt_rpow_radiusSq (hne x hx) _).contDiffWithinAt, fun x hxU => ?_⟩
  have hx := hne x hxU
  have h1 : (-(1 / 2) : ℝ) - 1 = -(3 / 2) := by norm_num
  have h2 : ∀ i : Fin 3, partialDeriv i (partialDeriv i fun y : Space =>
        (radiusSq y + 0) ^ (-(1 / 2) : ℝ)) x
      = -(radiusSq x + 0) ^ (-(3 / 2) : ℝ)
        + 3 * (x i ^ 2 * (radiusSq x + 0) ^ (-(3 / 2) - 1 : ℝ)) := by
    intro i
    have he : (partialDeriv i fun y : Space => (radiusSq y + 0) ^ (-(1 / 2) : ℝ))
        =ᶠ[𝓝 x] fun y => -1 * (y i * (radiusSq y + 0) ^ (-(3 / 2) : ℝ)) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      rw [partialDeriv_radiusSq_add_rpow i (radiusSq_add_zero_ne hy), h1]
      ring
    have hyi : DifferentiableAt ℝ (fun y : Space => y i) x := differentiableAt_apply i x
    have hC : DifferentiableAt ℝ (fun y : Space => y i * (radiusSq y + 0) ^ (-(3 / 2) : ℝ)) x :=
      hyi.mul (differentiableAt_rpow_radiusSq hx _)
    rw [partialDeriv_congr_of_eventuallyEq he, partialDeriv_const_mul _ hC,
      partialDeriv_mul hyi (differentiableAt_rpow_radiusSq hx _), partialDeriv_coord,
      partialDeriv_radiusSq_add_rpow i (radiusSq_add_zero_ne hx), Pi.single_eq_same]
    ring
  simp only [laplacian, h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_sq_mul_rpow hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### Existence -/

theorem ne_zero_of_le_radius {a : ℝ} (ha : 0 < a) (h : a ≤ radius x) : x ≠ 0 := by
  rintro rfl
  rw [radius_zero] at h
  exact not_le.2 ha h

theorem partialDeriv_potentialInside (ε : ℝ) (E₀ x : Space) (i : Fin 3) :
    partialDeriv i (potentialInside ε E₀) x = -(3 / (ε + 2)) * E₀ i := by
  unfold potentialInside
  rw [partialDeriv_const_mul _ (differentiable_dot E₀ x), partialDeriv_dot]

theorem differentiableAt_potentialOutside (ε a : ℝ) (E₀ : Space) (hx : x ≠ 0) :
    DifferentiableAt ℝ (potentialOutside ε a E₀) x :=
  (differentiable_dot E₀ x).neg.add
    (((differentiable_dot E₀ x).mul (differentiableAt_rpow_radiusSq hx _)).const_mul _)

theorem partialDeriv_potentialOutside (ε a : ℝ) (E₀ : Space) (hx : x ≠ 0) (i : Fin 3) :
    partialDeriv i (potentialOutside ε a E₀) x
      = -E₀ i + (ε - 1) / (ε + 2) * a ^ 3 * (E₀ i * (radiusSq x + 0) ^ (-(3 / 2) : ℝ)
        - 3 * (E₀ ⬝ᵥ x) * (x i * (radiusSq x + 0) ^ (-(5 / 2) : ℝ))) := by
  have h1 : DifferentiableAt ℝ (fun y : Space => -(E₀ ⬝ᵥ y)) x := (differentiable_dot E₀ x).neg
  have h2 : DifferentiableAt ℝ
      (fun y : Space => (E₀ ⬝ᵥ y) * (radiusSq y + 0) ^ (-(3 / 2) : ℝ)) x :=
    (differentiable_dot E₀ x).mul (differentiableAt_rpow_radiusSq hx _)
  unfold potentialOutside
  rw [partialDeriv_add h1 (h2.const_mul _), partialDeriv_neg, partialDeriv_dot,
    partialDeriv_const_mul _ h2, partialDeriv_dipole E₀ hx]

theorem rpow_radiusSq_sphere {a : ℝ} (ha : 0 < a) (hx : radius x = a) :
    (radiusSq x + 0) ^ (-(3 / 2) : ℝ) = (a ^ 3)⁻¹
      ∧ (radiusSq x + 0) ^ (-(5 / 2) : ℝ) = (a ^ 5)⁻¹ := by
  have h : radiusSq x + 0 = a ^ 2 := by rw [add_zero, ← radius_sq, hx]
  refine ⟨by rw [h, sq_rpow_neg_three_halves ha.le], ?_⟩
  have h' : ((2 : ℕ) : ℝ) * (-(5 / 2)) = -((5 : ℕ) : ℝ) := by norm_num
  rw [h, ← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le, h', Real.rpow_neg ha.le,
    Real.rpow_natCast]

/-- On the surface the fields inside and outside differ by a radial vector: the tangential
component of `E` is continuous. -/
theorem negGrad_potentialOutside_sphere {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) (E₀ : Space)
    (hx : radius x = a) :
    negGrad (potentialOutside ε a E₀) x
      = negGrad (potentialInside ε E₀) x
        + (3 * ((ε - 1) / (ε + 2)) * (E₀ ⬝ᵥ x) / a ^ 2) • x := by
  have hx0 := ne_zero_of_le_radius ha hx.ge
  have h2 : ε + 2 ≠ 0 := by positivity
  have ha' : a ≠ 0 := ha.ne'
  funext i
  simp only [negGrad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, partialDeriv_potentialInside,
    partialDeriv_potentialOutside ε a E₀ hx0, (rpow_radiusSq_sphere ha hx).1,
    (rpow_radiusSq_sphere ha hx).2]
  field_simp
  ring

theorem tendsto_potentialOutside (ε a : ℝ) (E₀ : Space) :
    Tendsto (fun x => potentialOutside ε a E₀ x + E₀ ⬝ᵥ x) (cocompact Space) (𝓝 0) := by
  set K := (ε - 1) / (ε + 2) * a ^ 3 with hK
  set C := |K| * ∑ i, |E₀ i| with hC
  have hb : ∀ᶠ x : Space in cocompact Space,
      ‖potentialOutside ε a E₀ x + E₀ ⬝ᵥ x‖ ≤ C * (‖x‖⁻¹) ^ 2 := by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hx
      exact not_le.2 one_pos hx
    have hr := radius_pos hx0
    have hn : 0 < ‖x‖ := lt_of_lt_of_le one_pos hx
    have he : potentialOutside ε a E₀ x + E₀ ⬝ᵥ x = K * (E₀ ⬝ᵥ x) * (radius x ^ 3)⁻¹ := by
      rw [potentialOutside_eq_div, ← hK]
      ring
    have hd : |E₀ ⬝ᵥ x| ≤ (∑ i, |E₀ i|) * radius x := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_apply_le_radius x i) (abs_nonneg _)
    rw [he, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hr 3))]
    calc |K| * |E₀ ⬝ᵥ x| * (radius x ^ 3)⁻¹
        ≤ |K| * ((∑ i, |E₀ i|) * radius x) * (radius x ^ 3)⁻¹ := by gcongr
      _ = C * ((radius x)⁻¹) ^ 2 := by
        rw [hC]
        field_simp
      _ ≤ C * (‖x‖⁻¹) ^ 2 := by
        have h1 : (radius x)⁻¹ ≤ ‖x‖⁻¹ := inv_anti₀ hn (norm_le_radius x)
        have h2 : (0 : ℝ) ≤ C := by positivity
        gcongr
  refine squeeze_zero_norm' hb ?_
  have h := ((tendsto_norm_cocompact_atTop (E := Space)).inv_tendsto_atTop.pow 2).const_mul C
  simpa using h

/-- **The dielectric sphere**: the two potentials solve the problem. -/
theorem isDielectricSphere_potential {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (E₀ : Space) :
    IsDielectricSphere ε a E₀ (potentialInside ε E₀) (potentialOutside ε a E₀) := by
  have h2 : ε + 2 ≠ 0 := by positivity
  have ha' : a ≠ 0 := ha.ne'
  have h0 : (0 : Space) ∉ {x : Space | a < radius x} := by
    intro h
    exact not_lt.2 ha.le (by simpa using h)
  have hU : IsOpen {x : Space | a < radius x} := isOpen_lt continuous_const continuous_radius
  refine ⟨?_, ?_, fun x _ => (differentiable_dot E₀ x).const_mul _,
    fun x hx => differentiableAt_potentialOutside ε a E₀ (ne_zero_of_le_radius ha hx.ge),
    fun x hx => ?_, fun x hx => ?_, tendsto_potentialOutside ε a E₀⟩
  · have h := (isHarmonicOn_dot (0 : Space) {x | radius x < a}).add_const_mul
      (isHarmonicOn_dot E₀ _) (isOpen_lt continuous_radius continuous_const) (-(3 / (ε + 2)))
    simp only [zero_dotProduct, zero_add] at h
    exact h
  · have h := (isHarmonicOn_dot (-E₀) {x | a < radius x}).add_const_mul
      (isHarmonicOn_dipole E₀ h0) hU ((ε - 1) / (ε + 2) * a ^ 3)
    simp only [neg_dotProduct] at h
    exact h
  · rw [potentialInside, potentialOutside_eq_div, hx]
    field_simp
    ring
  · have hx0 := ne_zero_of_le_radius ha hx.ge
    have hsq : ∑ i, x i ^ 2 = a ^ 2 := by rw [← hx, radius_sq, radiusSq]
    have hdot : E₀ ⬝ᵥ x = ∑ i, E₀ i * x i := by simp only [dotProduct]
    simp only [fderiv_apply_eq_sum_partialDeriv, partialDeriv_potentialInside,
      partialDeriv_potentialOutside ε a E₀ hx0, (rpow_radiusSq_sphere ha hx).1,
      (rpow_radiusSq_sphere ha hx).2, hdot, Fin.sum_univ_three]
    rw [Fin.sum_univ_three] at hsq
    field_simp
    linear_combination (3 * (ε - 1) * (E₀ 0 * x 0 + E₀ 1 * x 1 + E₀ 2 * x 2)) * hsq
where
  fderiv_apply_eq_sum_partialDeriv (f : Space → ℝ) (x u : Space) :
      fderiv ℝ f x u = ∑ j, u j * partialDeriv j f x := by
    have hu : u = ∑ j, u j • (Pi.single j 1 : Space) := by
      conv_lhs => rw [← Finset.univ_sum_single u]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    conv_lhs => rw [hu]
    simp [partialDeriv, map_sum]

/-! ### Uniqueness -/

/-- A function with a maximum at `t = 1` among `t ≤ 1` does not decrease there. -/
theorem deriv_nonneg_of_le_left {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 1)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, f t ≤ f 1) : 0 ≤ f' := by
  have ht : Tendsto (slope f 1) (𝓝[<] 1) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsWithin_mono _ fun t ht => ne_of_lt ht)
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.2 (h t ht)) (sub_nonpos.2 ht.2.le)

theorem deriv_nonpos_of_le_right {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 1)
    (h : ∀ t, 1 < t → f t ≤ f 1) : f' ≤ 0 := by
  have ht : Tendsto (slope f 1) (𝓝[>] 1) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (h t ht)) (sub_nonneg.2 (le_of_lt ht))

/-- With no applied field the potential is nowhere positive. -/
theorem IsDielectricSphere.nonpos {ε a : ℝ} (ha : 0 < a) (hε : 0 < ε) {u v : Space → ℝ}
    (h : IsDielectricSphere ε a 0 u v) :
    (∀ x, radius x ≤ a → u x ≤ 0) ∧ ∀ x, a ≤ radius x → v x ≤ 0 := by
  classical
  set U : Space → ℝ := fun x => if radius x ≤ a then u x else v x with hU
  have hUin : ∀ x, radius x ≤ a → U x = u x := fun x hx => by simp only [hU, hx, ite_true]
  have hUout : ∀ x, a ≤ radius x → U x = v x := by
    intro x hx
    by_cases h' : radius x ≤ a
    · rw [hUin x h', h.continuity x (le_antisymm h' hx)]
    · simp only [hU, h', ite_false]
  suffices hU0 : ∀ x, U x ≤ 0 from
    ⟨fun x hx => hUin x hx ▸ hU0 x, fun x hx => hUout x hx ▸ hU0 x⟩
  by_contra hcon
  obtain ⟨x0, hx0⟩ := not_forall.1 hcon
  rw [not_le] at hx0
  set δ : ℝ := U x0 * a / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set V : Space → ℝ := fun x => U x - δ / max (radius x) a with hV
  have huc : ContinuousOn u {x | radius x ≤ a} := by
    intro x hx
    rcases lt_or_eq_of_le (show radius x ≤ a from hx) with h' | h'
    · exact (h.harmonic_in.contDiffOn.continuousOn.continuousAt
        ((isOpen_lt continuous_radius continuous_const).mem_nhds h')).continuousWithinAt
    · exact (h.differentiable_in x h').continuousAt.continuousWithinAt
  have hvc : ContinuousOn v {x | a ≤ radius x} := by
    intro x hx
    rcases lt_or_eq_of_le (show a ≤ radius x from hx) with h' | h'
    · exact (h.harmonic_out.contDiffOn.continuousOn.continuousAt
        ((isOpen_lt continuous_const continuous_radius).mem_nhds h')).continuousWithinAt
    · exact (h.differentiable_out x h'.symm).continuousAt.continuousWithinAt
  have hUc : Continuous U := continuous_if_le continuous_radius continuous_const huc hvc
    fun x hx => h.continuity x hx
  have hmax0 : ∀ x : Space, 0 < max (radius x) a := fun x => lt_max_of_lt_right ha
  have hVc : Continuous V := hUc.sub (continuous_const.div
    (continuous_radius.max continuous_const) fun x => (hmax0 x).ne')
  have hVx0 : 0 < V x0 := by
    have h1 : δ / max (radius x0) a ≤ δ / a :=
      div_le_div_of_nonneg_left hδ0.le ha (le_max_right _ _)
    have h2 : δ / a = U x0 / 2 := by
      rw [hδ]
      field_simp
    simp only [hV]
    linarith
  have hradius : Tendsto (radius : Space → ℝ) (cocompact Space) atTop :=
    tendsto_atTop_mono norm_le_radius tendsto_norm_cocompact_atTop
  have hVlim : Tendsto V (cocompact Space) (𝓝 0) := by
    have h1 : Tendsto v (cocompact Space) (𝓝 0) := by
      refine h.uniform.congr fun x => ?_
      rw [zero_dotProduct, add_zero]
    have h2 : Tendsto (fun x : Space => δ / max (radius x) a) (cocompact Space) (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_mono (fun x => le_max_left _ _) hradius)
    have h3 := h1.sub h2
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hradius.eventually_ge_atTop a] with x hx
    simp only [hV, hUout x hx]
  -- The maximum over the sphere.
  have hsphere : IsCompact {x : Space | radius x = a} := by
    have hb : Bornology.IsBounded {x : Space | radius x = a} :=
      (isBounded_closedBall (x := (0 : Space)) (r := a)).subset fun x (hx : radius x = a) =>
        mem_closedBall_zero_iff.2 (hx ▸ norm_le_radius x)
    exact Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq continuous_radius continuous_const) hb
  have hne : {x : Space | radius x = a}.Nonempty := by
    refine ⟨Pi.single 0 a, ?_⟩
    have h1 : radiusSq (Pi.single 0 a : Space) = a ^ 2 := by
      simp [radiusSq, Fin.sum_univ_three]
    change radius (Pi.single 0 a : Space) = a
    rw [radius, h1, Real.sqrt_sq ha.le]
  obtain ⟨z, hz, hzmax⟩ := hsphere.exists_isMaxOn hne hVc.continuousOn
  change radius z = a at hz
  set S := V z with hS
  have hSle : ∀ x : Space, radius x = a → V x ≤ S := fun x hx => hzmax hx
  -- Inside, `V` is harmonic.
  have hbdd : ∀ R : ℝ, Bornology.IsBounded {x : Space | radius x < R} := fun R =>
    (isBounded_closedBall (x := (0 : Space)) (r := R)).subset fun x hx =>
      mem_closedBall_zero_iff.2 ((norm_le_radius x).trans (le_of_lt hx))
  have hin : ∀ x, radius x < a → V x ≤ S := by
    intro x hx
    have hopen : IsOpen {x : Space | radius x < a} :=
      isOpen_lt continuous_radius continuous_const
    have hVeq : EqOn V (fun y => u y - δ / a) {x | radius x ≤ a} := fun y hy => by
      simp only [hV, hUin y hy, max_eq_right (show radius y ≤ a from hy)]
    have hharm : IsHarmonicOn (fun y => u y + 1 * (-(δ / a))) {x | radius x < a} :=
      h.harmonic_in.add_const_mul
        ⟨contDiffOn_const, fun y _ => laplacian_const (-(δ / a)) y⟩ hopen 1
    have hVeq' : EqOn V (fun y => u y + 1 * (-(δ / a))) {x | radius x < a} := fun y hy => by
      rw [hVeq (le_of_lt (show radius y < a from hy))]
      ring
    have hfr : frontier {x : Space | radius x < a} ⊆ {x | radius x = a} :=
      frontier_lt_subset_eq continuous_radius continuous_const
    refine le_of_forall_frontier_le (u := V) hopen (hbdd a) hVc.continuousOn
      (hharm.contDiffOn.congr hVeq') (fun y hy => ?_) (fun y hy => hSle y (hfr hy)) hx
    rw [laplacian_congr_of_eventuallyEq (hVeq'.eventuallyEq_of_mem (hopen.mem_nhds hy)),
      hharm.laplacian_eq_zero y hy]
  -- Outside, `V` is harmonic and tends to zero.
  have hout : ∀ x, a < radius x → V x ≤ max S 0 := by
    intro x hx
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hsmall : ∀ᶠ y in cocompact Space, V y < η := hVlim.eventually_lt_const hη
    obtain ⟨K, hK, hKsub⟩ := mem_cocompact.1 hsmall
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn continuous_radius.continuousOn
    set R := max M (radius x) + 1 with hR
    have hxR : radius x < R := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have hfar : ∀ y : Space, radius y = R → V y ≤ η := by
      intro y hy
      refine le_of_lt (hKsub fun hyK => ?_)
      have h1 := (le_abs_self _).trans (hM y hyK)
      rw [hy, hR] at h1
      linarith [le_max_left M (radius x)]
    set A : Set Space := {y | a < radius y} ∩ {y | radius y < R} with hA
    have hopen : IsOpen A := (isOpen_lt continuous_const continuous_radius).inter
      (isOpen_lt continuous_radius continuous_const)
    have h0 : (0 : Space) ∉ A := fun h0 => not_lt.2 ha.le (by simpa using h0.1)
    have hharm : IsHarmonicOn (fun y => v y + (-δ) * (radiusSq y + 0) ^ (-(1 / 2) : ℝ)) A :=
      (h.harmonic_out.mono inter_subset_left).add_const_mul (isHarmonicOn_inv_radius h0) hopen _
    have hVeq : EqOn V (fun y => v y + (-δ) * (radiusSq y + 0) ^ (-(1 / 2) : ℝ)) A := by
      intro y hy
      have hya : a ≤ radius y := le_of_lt hy.1
      have hr : 0 < radius y := lt_of_lt_of_le ha hya
      have hinv : (radiusSq y + 0) ^ (-(1 / 2) : ℝ) = (radius y)⁻¹ := by
        have h' : ((2 : ℕ) : ℝ) * (-(1 / 2)) = -1 := by norm_num
        rw [add_zero, ← radius_sq, ← Real.rpow_natCast (radius y) 2, ← Real.rpow_mul hr.le, h',
          Real.rpow_neg_one]
      simp only [hV, hUout y hya, max_eq_left hya, hinv]
      ring
    have hfr : frontier A ⊆ {y | radius y = a} ∪ {y | radius y = R} := by
      refine (frontier_inter_subset _ _).trans (union_subset_union ?_ ?_)
      · exact inter_subset_left.trans fun y hy =>
          (frontier_lt_subset_eq continuous_const continuous_radius hy).symm
      · exact inter_subset_right.trans (frontier_lt_subset_eq continuous_radius continuous_const)
    refine le_of_forall_frontier_le (u := V) (M := max S 0 + η) hopen
      ((hbdd R).subset inter_subset_right) hVc.continuousOn (hharm.contDiffOn.congr hVeq)
      (fun y hy => ?_) (fun y hy => ?_) ⟨hx, hxR⟩
    · rw [laplacian_congr_of_eventuallyEq (hVeq.eventuallyEq_of_mem (hopen.mem_nhds hy)),
        hharm.laplacian_eq_zero y hy]
    · rcases hfr hy with hy' | hy'
      · exact (hSle y hy').trans ((le_max_left _ _).trans (le_add_of_nonneg_right hη.le))
      · exact (hfar y hy').trans (le_add_of_nonneg_left (le_max_right _ _))
  have hall : ∀ x, V x ≤ max S 0 := by
    intro x
    rcases lt_trichotomy (radius x) a with h' | h' | h'
    · exact (hin x h').trans (le_max_left _ _)
    · exact (hSle x h').trans (le_max_left _ _)
    · exact hout x h'
  have hSpos : 0 < S := by
    by_contra hS0
    rw [not_lt] at hS0
    have := hall x0
    rw [max_eq_right hS0] at this
    exact not_le.2 hVx0 this
  have hglob : ∀ x, V x ≤ S := fun x => (hall x).trans_eq (max_eq_left hSpos.le)
  -- The radial derivatives at the maximum have the wrong signs.
  have hline : HasDerivAt (fun t : ℝ => t • z) z 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
  have hrad : ∀ t : ℝ, 0 ≤ t → radius (t • z) = t * a := fun t ht => by
    rw [radius_smul, abs_of_nonneg ht, hz]
  have hVz : V z = u z - δ / a := by
    simp only [hV, hUin z hz.le, hz, max_self]
  have hin' : 0 ≤ fderiv ℝ u z z := by
    have hd : HasDerivAt (fun t : ℝ => u (t • z)) (fderiv ℝ u z z) 1 := by
      have h1 := (h.differentiable_in z hz).hasFDerivAt
      rw [← one_smul ℝ z] at h1
      have h2 := h1.comp_hasDerivAt (1 : ℝ) hline
      rw [one_smul] at h2
      exact h2
    refine deriv_nonneg_of_le_left hd fun t ht => ?_
    have hr : radius (t • z) ≤ a := by
      rw [hrad t ht.1.le]
      exact mul_le_of_le_one_left ha.le ht.2.le
    have hVt : V (t • z) = u (t • z) - δ / a := by
      simp only [hV, hUin _ hr, max_eq_right hr]
    have := hglob (t • z)
    rw [hVt, hS, hVz] at this
    rw [one_smul]
    linarith
  have hout' : fderiv ℝ v z z + δ / a ≤ 0 := by
    have hd : HasDerivAt (fun t : ℝ => v (t • z) - δ / (t * a)) (fderiv ℝ v z z + δ / a) 1 := by
      have h1 := (h.differentiable_out z hz).hasFDerivAt
      rw [← one_smul ℝ z] at h1
      have h2 := h1.comp_hasDerivAt (1 : ℝ) hline
      rw [one_smul] at h2
      have h3 : HasDerivAt (fun t : ℝ => δ / (t * a)) (-(δ / a)) 1 := by
        have h4 := (hasDerivAt_const (1 : ℝ) δ).fun_div ((hasDerivAt_id (1 : ℝ)).mul_const a)
          (by simpa using ha.ne')
        refine h4.congr_deriv ?_
        simp only [id_eq]
        field_simp
        ring
      exact (h2.sub h3).congr_deriv (by ring)
    refine deriv_nonpos_of_le_right hd fun t ht => ?_
    have ht0 : (0 : ℝ) ≤ t := le_of_lt (lt_trans one_pos ht)
    have hr : a ≤ radius (t • z) := by
      rw [hrad t ht0]
      exact le_mul_of_one_le_left ha.le ht.le
    have hVt : V (t • z) = v (t • z) - δ / (t * a) := by
      simp only [hV, hUout _ hr, max_eq_left hr]
      rw [hrad t ht0]
    have hvz : V z = v z - δ / a := by rw [hVz, h.continuity z hz]
    have := hglob (t • z)
    rw [hVt, hS, hvz] at this
    rw [one_smul, one_mul]
    exact this
  have hflux := h.flux z hz
  have h1 : 0 ≤ ε * fderiv ℝ u z z := mul_nonneg hε.le hin'
  have h2 : 0 < δ / a := div_pos hδ0 ha
  linarith

/-- The difference of two solutions solves the problem without applied field. -/
theorem IsDielectricSphere.sub {ε a : ℝ} {E₀ : Space} {u v u' v' : Space → ℝ}
    (h : IsDielectricSphere ε a E₀ u v) (h' : IsDielectricSphere ε a E₀ u' v') :
    IsDielectricSphere ε a 0 (fun x => u x + (-1) * u' x) (fun x => v x + (-1) * v' x) := by
  have hin : IsOpen {x : Space | radius x < a} := isOpen_lt continuous_radius continuous_const
  have hout : IsOpen {x : Space | a < radius x} := isOpen_lt continuous_const continuous_radius
  have hfd : ∀ {f g : Space → ℝ} {x : Space}, DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      fderiv ℝ (fun y => f y + (-1) * g y) x x = fderiv ℝ f x x - fderiv ℝ g x x := by
    intro f g x hf hg
    rw [fderiv_fun_add hf (hg.const_mul _), fderiv_const_mul hg]
    simp [sub_eq_add_neg]
  refine ⟨h.harmonic_in.add_const_mul h'.harmonic_in hin _,
    h.harmonic_out.add_const_mul h'.harmonic_out hout _,
    fun x hx => (h.differentiable_in x hx).add ((h'.differentiable_in x hx).const_mul _),
    fun x hx => (h.differentiable_out x hx).add ((h'.differentiable_out x hx).const_mul _),
    fun x hx => by rw [h.continuity x hx, h'.continuity x hx], fun x hx => ?_, ?_⟩
  · rw [hfd (h.differentiable_in x hx) (h'.differentiable_in x hx),
      hfd (h.differentiable_out x hx) (h'.differentiable_out x hx), mul_sub, h.flux x hx,
      h'.flux x hx]
  · have := h.uniform.sub h'.uniform
    rw [sub_zero] at this
    refine this.congr fun x => ?_
    rw [zero_dotProduct]
    ring

/-- **Uniqueness**: every solution of the problem is the one above. -/
theorem IsDielectricSphere.eq_potential {ε a : ℝ} (ha : 0 < a) (hε : 0 < ε) {E₀ : Space}
    {u v : Space → ℝ} (h : IsDielectricSphere ε a E₀ u v) :
    (∀ x, radius x ≤ a → u x = potentialInside ε E₀ x)
      ∧ ∀ x, a ≤ radius x → v x = potentialOutside ε a E₀ x := by
  have h0 := isDielectricSphere_potential ha hε E₀
  obtain ⟨h1, h2⟩ := (h.sub h0).nonpos ha hε
  obtain ⟨h3, h4⟩ := (h0.sub h).nonpos ha hε
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · linarith [h1 x hx, h3 x hx]
  · linarith [h2 x hx, h4 x hx]

/-! ### The dipole moment -/

theorem volume_real_ball_radius {a : ℝ} (ha : 0 < a) :
    volume.real {x : Space | radius x < a} = 4 * π * a ^ 3 / 3 := by
  have h : {x : Space | radius x < a}
      = WithLp.toLp 2 ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 3)) a := by
    ext x
    simp [radius_eq_norm]
  rw [measureReal_def, h,
    (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage measurableSet_ball.nullMeasurableSet,
    EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **The dipole moment** of the sphere, the integral of its polarization `P = (ε-1) E`, is
`4πa³ (ε-1)/(ε+2) E₀`. It is also the coefficient of the dipole potential outside,
`potentialOutside = -E₀·x + p·x/(4π|x|³)`. -/
theorem integral_polarization_sphere {a : ℝ} (ha : 0 < a) (ε : ℝ) (E₀ : Space) (i : Fin 3) :
    ∫ x in {x : Space | radius x < a}, (ε - 1) * negGrad (potentialInside ε E₀) x i
      = 4 * π * a ^ 3 * ((ε - 1) / (ε + 2)) * E₀ i := by
  simp only [negGrad, partialDeriv_potentialInside]
  rw [setIntegral_const, volume_real_ball_radius ha, smul_eq_mul]
  ring

theorem potentialOutside_eq_dipole (ε a : ℝ) (E₀ x : Space) :
    potentialOutside ε a E₀ x = -(E₀ ⬝ᵥ x)
      + ((4 * π * a ^ 3 * ((ε - 1) / (ε + 2))) • E₀) ⬝ᵥ x / (4 * π * radius x ^ 3) := by
  have hπ : (4 : ℝ) * π ≠ 0 := by positivity
  rw [potentialOutside_eq_div, smul_dotProduct, smul_eq_mul]
  have h : 4 * π * a ^ 3 * ((ε - 1) / (ε + 2)) * (E₀ ⬝ᵥ x) / (4 * π * radius x ^ 3)
      = (ε - 1) / (ε + 2) * a ^ 3 * (E₀ ⬝ᵥ x) / radius x ^ 3 := by
    field_simp
  rw [h]

end PhysicsMath.Electromagnetism.Matter

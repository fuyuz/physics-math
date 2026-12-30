module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import PhysicsMath.Relativity.BlackHoles.CircularOrbits
public import PhysicsMath.Relativity.ClassicalTests.ParallelTransport

/-!
# The precession of a gyroscope on a circular orbit (de Sitter)

A gyroscope falls freely on a circular orbit of the radius `R` around a mass, its spin `S`
orthogonal to the velocity. In the orbital plane the spin turns, against the direction away from
the centre, by the angle `-√(1 - 3r_s/(2R)) Δφ` while the orbit advances by `Δφ`. Against the
distant stars this is `(1 - √(1 - 3r_s/(2R))) Δφ`: after one revolution the spin has turned by
`2π (1 - √(1 - 3r_s/(2R)))` in the sense of the motion. The component perpendicular to the orbital
plane is constant.

## Physical assumptions
- A freely falling body moves on a timelike geodesic (`General/Postulates.lean`).

## Inputs
The spin of a gyroscope without torque is parallel along its worldline and orthogonal to its
velocity.

## Main definitions
- `radialSpin`, `azimuthalSpin`: the components in the orbital plane in the rest frame of the body
- `starSpin`: the direction of the spin against the distant stars, as a complex number

## Main results
The normalization of the velocity and the orthogonality of the spin are asked at one parameter
value; both are then true along the orbit.

- `IsCircularOrbit.radialSpin_azimuthalSpin`
- `IsCircularOrbit.starSpin_eq`, `IsCircularOrbit.starSpin_revolution`
- `IsCircularOrbit.spin_polar_eq`
- `IsCircularOrbit.exists_gyroscope`

## Not covered
The frame dragging of a rotating body; the Thomas precession of an accelerated gyroscope; orbits
that are not circles.

## References
- W. de Sitter, *On Einstein's Theory of Gravitation and its Astronomical Consequences. Second
  Paper*, Mon. Not. R. Astron. Soc. 77, 155 (1916)
- C. W. F. Everitt et al., *Gravity Probe B: Final Results of a Space Experiment to Test General
  Relativity*, Phys. Rev. Lett. 106, 221101 (2011)
-/

@[expose] public section

open Real Set Filter
open Complex (I I_sq ofReal_ne_zero)
open scoped Matrix Topology
open PhysicsMath.Relativity.General PhysicsMath.Relativity.BlackHoles

namespace PhysicsMath.Relativity.ClassicalTests

variable {rs R l l₀ l₁ l₂ : ℝ} {hrs : 0 ≤ rs} {x S : ℝ → Fin 4 → ℝ} {s : Set ℝ}

/-- The component of the spin away from the centre, `S^r̂ = S^r/√(1 - r_s/R)`. -/
noncomputable def radialSpin (rs R : ℝ) (S : ℝ → Fin 4 → ℝ) (l : ℝ) : ℝ := S l 1 / √(1 - rs / R)

/-- The component of the spin along the motion in the rest frame of the body,
`S^φ̂ = S^φ R √(1 - 3r_s/(2R))/√(1 - r_s/R)`. -/
noncomputable def azimuthalSpin (rs R : ℝ) (S : ℝ → Fin 4 → ℝ) (l : ℝ) : ℝ :=
  S l 3 * (R * √(1 - 3 * rs / (2 * R))) / √(1 - rs / R)

/-- The direction of the spin in the orbital plane against the distant stars: the components in the
directions `e_r` and `e_φ`, turned by the angle `φ` of the body. -/
noncomputable def starSpin (rs R : ℝ) (x S : ℝ → Fin 4 → ℝ) (l : ℝ) : ℂ :=
  (radialSpin rs R S l + azimuthalSpin rs R S l * I) * Complex.exp (x l 3 * I)

/-- The transport term on the equator for a velocity along `t` and `φ`. -/
private theorem transportTerm_circle {y v : Fin 4 → ℝ} (hrs : 0 ≤ rs)
    (hy : y ∈ schwarzschildDomain rs) (hθ : y 2 = π / 2) (h1 : v 1 = 0) (h2 : v 2 = 0)
    (w : Fin 4 → ℝ) :
    transportTerm (schwarzschildMetric rs hrs) y v w
      = ![rs / (2 * y 1 * (y 1 - rs)) * v 0 * w 1,
          rs * (y 1 - rs) / (2 * y 1 ^ 3) * v 0 * w 0 - (y 1 - rs) * v 3 * w 3,
          0, v 3 * w 1 / y 1] := by
  obtain ⟨hr, hf, -, -⟩ := ne_zero_of_mem hrs hy
  have hf' : y 1 - rs ≠ 0 := (sub_pos.2 hy.1).ne'
  rw [transportTerm_eq_polarization (g := schwarzschildMetric rs hrs) hy,
    geodesicTerm_schwarzschildMetric hrs hy, geodesicTerm_schwarzschildMetric hrs hy,
    geodesicTerm_schwarzschildMetric hrs hy]
  funext a
  fin_cases a <;>
    simp [hθ, h1, h2] <;> field_simp <;> ring

end PhysicsMath.Relativity.ClassicalTests

namespace PhysicsMath.Relativity.BlackHoles.IsCircularOrbit

open PhysicsMath.Relativity.ClassicalTests

variable {rs R l l₀ l₁ l₂ : ℝ} {hrs : 0 ≤ rs} {x S : ℝ → Fin 4 → ℝ} {s : Set ℝ}

/-- `t'` and `φ'` are constant on a circular orbit. -/
private theorem velocity_const (h : IsCircularOrbit rs hrs R x s) (hs' : IsPreconnected s)
    {a : Fin 4} (ha : a = 0 ∨ a = 3) (h₁ : l₁ ∈ s) (h₂ : l₂ ∈ s) :
    deriv x l₁ a = deriv x l₂ a := by
  have hd : ∀ l ∈ s, HasDerivAt (fun t => deriv x t a) 0 l := fun l hl => by
    refine (hasDerivAt_velocity h.geodesic hl a).congr_deriv ?_
    rw [geodesicTerm_schwarzschildMetric hrs (h.geodesic.mem_domain l hl)]
    rcases ha with rfl | rfl <;> simp [h.deriv_radius hl, h.deriv_polar hl]
  exact h.isOpen.is_const_of_deriv_eq_zero hs'
    (fun l hl => (hd l hl).differentiableAt.differentiableWithinAt)
    (fun l hl => (hd l hl).deriv) h₁ h₂

private theorem transport (h : IsCircularOrbit rs hrs R x s) (hl : l ∈ s) (w : Fin 4 → ℝ) :
    transportTerm (schwarzschildMetric rs hrs) (x l) (deriv x l) w
      = ![rs / (2 * R * (R - rs)) * deriv x l 0 * w 1,
          rs * (R - rs) / (2 * R ^ 3) * deriv x l 0 * w 0 - (R - rs) * deriv x l 3 * w 3,
          0, deriv x l 3 * w 1 / R] := by
  rw [transportTerm_circle hrs (h.geodesic.mem_domain l hl) (h.equatorial l hl)
    (h.deriv_radius hl) (h.deriv_polar hl), h.radius l hl]

/-- `g(S, u) = (1 - r_s/R) S^t t' - R² S^φ φ'`. -/
private theorem metric_spin_velocity (h : IsCircularOrbit rs hrs R x s) (hl : l ∈ s)
    (w : Fin 4 → ℝ) :
    w ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x l) *ᵥ deriv x l)
      = (1 - rs / R) * w 0 * deriv x l 0 - R ^ 2 * w 3 * deriv x l 3 := by
  have hg : (schwarzschildMetric rs hrs).toFun (x l)
      = Matrix.diagonal fun a => schwarzschildDiagonal rs a (x l) := rfl
  rw [hg]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four, h.deriv_radius hl,
    h.deriv_polar hl]
  simp [schwarzschildDiagonal, h.radius l hl, h.equatorial l hl]
  ring

/-- **The spin turns in the frame that points to the centre**: with
`μ = √(1 - 3r_s/(2R))` the components obey `z' = -i μ φ' z` for `z = S^r̂ + i S^φ̂`, hence
`z(λ) = z(λ₀) e^{-iμ(φ(λ) - φ(λ₀))}`. -/
theorem radialSpin_azimuthalSpin (h : IsCircularOrbit rs hrs R x s) (hs' : IsPreconnected s)
    (hu : deriv x l₀ ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x l₀) *ᵥ deriv x l₀) = 1)
    (hS : IsParallelAlong (schwarzschildMetric rs hrs) x S s)
    (horth : S l₀ ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x l₀) *ᵥ deriv x l₀) = 0)
    (h₀ : l₀ ∈ s) (hl : l ∈ s) :
    (radialSpin rs R S l + azimuthalSpin rs R S l * I : ℂ)
      = (radialSpin rs R S l₀ + azimuthalSpin rs R S l₀ * I)
        * Complex.exp (-(√(1 - 3 * rs / (2 * R)) * (x l 3 - x l₀ 3) : ℝ) * I) := by
  have hR := h.radius_pos h₀
  have hRr : 0 < R - rs := sub_pos.2 (h.lt_radius h₀)
  have h32 := h.lt_radius_of_timelike h₀ hu
  set μ := √(1 - 3 * rs / (2 * R)) with hμ
  have hμ0 : 0 < 1 - 3 * rs / (2 * R) := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have hμ2 : μ ^ 2 = 1 - 3 * rs / (2 * R) := sq_sqrt hμ0.le
  have hsf : 0 < √(1 - rs / R) := sqrt_pos.2 (one_sub_div_pos_of_lt hR (h.lt_radius h₀))
  set ω := deriv x l₀ 3 with hω
  set Z : ℝ → ℂ := fun t => radialSpin rs R S t + azimuthalSpin rs R S t * I with hZ
  -- `z' = -i μ ω z`
  have hdZ : ∀ t ∈ s, HasDerivAt Z (-(μ * ω : ℝ) * I * Z t) t := fun t ht => by
    have hv0 : deriv x t 0 ≠ 0 := fun h0 => by
      have h1 := (h.geodesic.metric_velocity_eq h.isOpen hs' ht h₀).trans hu
      rw [h.metric_velocity ht, h0] at h1
      simp at h1
    have hv3 : deriv x t 3 = ω := h.velocity_const hs' (Or.inr rfl) ht h₀
    have hpar := hS t ht
    rw [h.transport ht] at hpar
    have h1 : HasDerivAt (fun t => S t 1) ((R - 3 * rs / 2) * ω * S t 3) t := by
      refine (hasDerivAt_pi.1 hpar 1).congr_deriv ?_
      have h0 := (hS.metric_eq h.geodesic.isParallelAlong_velocity h.isOpen hs'
        h.geodesic.differentiableAt h.geodesic.mem_domain ht h₀).trans horth
      rw [h.metric_spin_velocity ht] at h0
      have e : S t 0 = R ^ 2 * S t 3 * ω / ((1 - rs / R) * deriv x t 0) := by
        rw [eq_div_iff (mul_ne_zero (by
          rw [one_sub_div hR.ne']
          exact div_ne_zero hRr.ne' hR.ne') hv0), ← hv3]
        linear_combination h0
      simp only [Pi.neg_apply, Matrix.cons_val_one, Matrix.cons_val_zero, hv3, e]
      have := hR.ne'
      have := hRr.ne'
      rw [one_sub_div hR.ne']
      field_simp
      ring
    have h3 : HasDerivAt (fun t => S t 3) (-(ω * S t 1 / R)) t := by
      refine (hasDerivAt_pi.1 hpar 3).congr_deriv ?_
      simp [hv3]
    have hr := (h1.div_const (√(1 - rs / R))).ofReal_comp
    have hφ := ((h3.mul_const (R * μ)).div_const (√(1 - rs / R))).ofReal_comp
    refine (hr.add (hφ.mul_const I)).congr_deriv ?_
    have e : R - 3 * rs / 2 = R * μ ^ 2 := by
      rw [hμ2]
      have := hR.ne'
      field_simp
    simp only [hZ, radialSpin, azimuthalSpin, ← hμ, e]
    have hRc : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
    have hsc : (√(1 - rs / R) : ℂ) ≠ 0 := ofReal_ne_zero.2 hsf.ne'
    push_cast
    field_simp
    linear_combination (μ * ω * R * (μ * S t 3) : ℂ) * I_sq
  set W : ℝ → ℂ := fun t => Z t * Complex.exp ((μ * ω * t : ℝ) * I) with hW
  have hdW : ∀ t ∈ s, HasDerivAt W 0 t := fun t ht => by
    have he := ((((hasDerivAt_id t).const_mul (μ * ω)).ofReal_comp).mul_const I).cexp
    refine ((hdZ t ht).mul he).congr_deriv ?_
    simp only [id_eq]
    push_cast
    ring
  have hconst : W l = W l₀ := h.isOpen.is_const_of_deriv_eq_zero hs'
    (fun t ht => (hdW t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hdW t ht).deriv) hl h₀
  have hφ : x l 3 - x l₀ 3 = ω * (l - l₀) := by
    have hd : ∀ t ∈ s, HasDerivAt (fun t => x t 3 - ω * t) 0 t := fun t ht => by
      refine ((hasDerivAt_coordinate h.geodesic ht 3).sub
        ((hasDerivAt_id t).const_mul ω)).congr_deriv ?_
      rw [h.velocity_const hs' (Or.inr rfl) ht h₀, mul_one, sub_self]
    have := h.isOpen.is_const_of_deriv_eq_zero hs'
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t ht).deriv) hl h₀
    linear_combination this
  have e : Complex.exp (-(μ * (x l 3 - x l₀ 3) : ℝ) * I)
      = Complex.exp ((μ * ω * l₀ : ℝ) * I) / Complex.exp ((μ * ω * l : ℝ) * I) := by
    rw [← Complex.exp_sub, hφ]
    congr 1
    push_cast
    ring
  change Z l = Z l₀ * _
  rw [e, mul_div_assoc', eq_div_iff (Complex.exp_ne_zero _)]
  exact hconst

/-- **Precession against the distant stars**: the direction of the spin turns by
`(1 - √(1 - 3r_s/(2R))) Δφ`. -/
theorem starSpin_eq (h : IsCircularOrbit rs hrs R x s) (hs' : IsPreconnected s)
    (hu : deriv x l₀ ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x l₀) *ᵥ deriv x l₀) = 1)
    (hS : IsParallelAlong (schwarzschildMetric rs hrs) x S s)
    (horth : S l₀ ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x l₀) *ᵥ deriv x l₀) = 0)
    (h₀ : l₀ ∈ s) (hl : l ∈ s) :
    starSpin rs R x S l = starSpin rs R x S l₀
      * Complex.exp (((1 - √(1 - 3 * rs / (2 * R))) * (x l 3 - x l₀ 3) : ℝ) * I) := by
  rw [starSpin, starSpin, h.radialSpin_azimuthalSpin hs' hu hS horth h₀ hl, mul_assoc, mul_assoc,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **The de Sitter precession**: after one revolution the spin has turned by
`2π (1 - √(1 - 3r_s/(2R)))` against the distant stars, in the sense of the motion. -/
theorem starSpin_revolution (h : IsCircularOrbit rs hrs R x s) (hs' : IsPreconnected s)
    (hu : deriv x l₁ ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x l₁) *ᵥ deriv x l₁) = 1)
    (hS : IsParallelAlong (schwarzschildMetric rs hrs) x S s)
    (horth : S l₁ ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x l₁) *ᵥ deriv x l₁) = 0)
    (h₁ : l₁ ∈ s) (h₂ : l₂ ∈ s) (hrev : x l₂ 3 = x l₁ 3 + 2 * π) :
    starSpin rs R x S l₂ = starSpin rs R x S l₁
      * Complex.exp ((2 * π * (1 - √(1 - 3 * rs / (2 * R))) : ℝ) * I) := by
  rw [h.starSpin_eq hs' hu hS horth h₁ h₂, hrev, add_sub_cancel_left, mul_comm (2 * π)]

/-- The component of the spin perpendicular to the orbital plane is constant. -/
theorem spin_polar_eq (h : IsCircularOrbit rs hrs R x s) (hs' : IsPreconnected s)
    (hS : IsParallelAlong (schwarzschildMetric rs hrs) x S s) (h₁ : l₁ ∈ s) (h₂ : l₂ ∈ s) :
    S l₁ 2 = S l₂ 2 := by
  have hd : ∀ l ∈ s, HasDerivAt (fun t => S t 2) 0 l := fun l hl => by
    refine (hasDerivAt_pi.1 (hS l hl) 2).congr_deriv ?_
    rw [h.transport hl]
    simp
  exact h.isOpen.is_const_of_deriv_eq_zero hs'
    (fun l hl => (hd l hl).differentiableAt.differentiableWithinAt)
    (fun l hl => (hd l hl).deriv) h₁ h₂

/-- **Gyroscopes exist**: for every timelike circular orbit and all components `a`, `b` there is a
parallel spin, orthogonal to the velocity, that has at `λ₀` the components `a` away from the
centre and `b` along the motion. -/
theorem exists_gyroscope (h : IsCircularOrbit rs hrs R x s) (hs' : IsPreconnected s)
    (hu : deriv x l₀ ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x l₀) *ᵥ deriv x l₀) = 1)
    (h₀ : l₀ ∈ s) (a b : ℝ) :
    ∃ S : ℝ → Fin 4 → ℝ, IsParallelAlong (schwarzschildMetric rs hrs) x S s
      ∧ (∀ l ∈ s, S l ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x l) *ᵥ deriv x l) = 0)
      ∧ radialSpin rs R S l₀ = a ∧ azimuthalSpin rs R S l₀ = b := by
  have hR := h.radius_pos h₀
  have hRr : 0 < R - rs := sub_pos.2 (h.lt_radius h₀)
  have h32 := h.lt_radius_of_timelike h₀ hu
  set μ := √(1 - 3 * rs / (2 * R)) with hμ
  have hμ0 : 0 < 1 - 3 * rs / (2 * R) := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have hμpos : 0 < μ := sqrt_pos.2 hμ0
  have hμ2 : μ ^ 2 = 1 - 3 * rs / (2 * R) := sq_sqrt hμ0.le
  have hf : 0 < 1 - rs / R := one_sub_div_pos_of_lt hR (h.lt_radius h₀)
  have hsf : 0 < √(1 - rs / R) := sqrt_pos.2 hf
  set ω := deriv x l₀ 3 with hω
  set T := deriv x l₀ 0 with hT
  have hT0 : T ≠ 0 := fun h0 => by
    have h1 := hu
    rw [h.metric_velocity h₀, ← hT, h0] at h1
    simp at h1
  have hω2 : ω ^ 2 = rs / (2 * R ^ 3) * T ^ 2 := h.sq_deriv_angle h₀
  set θ : ℝ → ℝ := fun l => μ * ω * (l - l₀) with hθ
  set p : ℝ → ℝ := fun l => √(1 - rs / R) * (a * cos (θ l) + b * sin (θ l)) with hp
  set q : ℝ → ℝ := fun l =>
    √(1 - rs / R) / (R * μ) * (b * cos (θ l) - a * sin (θ l)) with hq
  have hdθ : ∀ l, HasDerivAt θ (μ * ω) l := fun l => by
    simpa using ((hasDerivAt_id l).sub_const l₀).const_mul (μ * ω)
  have hdp : ∀ l, HasDerivAt p ((R - 3 * rs / 2) * ω * q l) l := fun l => by
    refine ((((hdθ l).cos.const_mul a).fun_add ((hdθ l).sin.const_mul b)).const_mul
      (√(1 - rs / R))).congr_deriv ?_
    have e : R - 3 * rs / 2 = R * μ ^ 2 := by
      rw [hμ2]
      have := hR.ne'
      field_simp
    have := hR.ne'
    have := hμpos.ne'
    simp only [hq, e]
    field_simp
    ring
  have hdq : ∀ l, HasDerivAt q (-(ω * p l / R)) l := fun l => by
    refine ((((hdθ l).cos.const_mul b).fun_sub ((hdθ l).sin.const_mul a)).const_mul
      (√(1 - rs / R) / (R * μ))).congr_deriv ?_
    have := hR.ne'
    have := hμpos.ne'
    simp only [hp]
    field_simp
    ring
  set S : ℝ → Fin 4 → ℝ := fun l => ![R ^ 2 * ω / ((1 - rs / R) * T) * q l, p l, 0, q l] with hSdef
  have hv0 : ∀ l ∈ s, deriv x l 0 = T := fun l hl => h.velocity_const hs' (Or.inl rfl) hl h₀
  have hv3 : ∀ l ∈ s, deriv x l 3 = ω := fun l hl => h.velocity_const hs' (Or.inr rfl) hl h₀
  have hθ0 : θ l₀ = 0 := by simp [hθ]
  refine ⟨S, fun l hl => ?_, fun l hl => ?_, ?_, ?_⟩
  · rw [h.transport hl, hv0 l hl, hv3 l hl]
    refine hasDerivAt_pi.2 fun i => ?_
    have := hR.ne'
    have := hRr.ne'
    fin_cases i
    · refine ((hdq l).const_mul (R ^ 2 * ω / ((1 - rs / R) * T))).congr_deriv ?_
      simp only [hSdef, Pi.neg_apply, Matrix.cons_val, Fin.zero_eta, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [one_sub_div hR.ne']
      field_simp
      rw [hω2]
      field_simp
    · refine (hdp l).congr_deriv ?_
      simp only [hSdef, Pi.neg_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val]
      rw [one_sub_div hR.ne']
      field_simp
      ring
    · refine (hasDerivAt_const l (0 : ℝ)).congr_deriv ?_
      simp
    · refine (hdq l).congr_deriv ?_
      simp [hSdef]
  · rw [h.metric_spin_velocity hl, hv0 l hl, hv3 l hl]
    simp only [hSdef, Matrix.cons_val_zero, Matrix.cons_val]
    have := hf.ne'
    field_simp
    ring
  · simp only [radialSpin, hSdef, Matrix.cons_val_one, Matrix.cons_val_zero, hp, hθ0, cos_zero,
      sin_zero, mul_one, mul_zero, add_zero]
    rw [mul_div_cancel_left₀ _ hsf.ne']
  · simp only [azimuthalSpin, hSdef, Matrix.cons_val, hq, hθ0, cos_zero, sin_zero, mul_one,
      mul_zero, sub_zero, ← hμ]
    have := hR.ne'
    have := hμpos.ne'
    have := hsf.ne'
    field_simp

end PhysicsMath.Relativity.BlackHoles.IsCircularOrbit

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PhysicsMath.Mathematics.CoordinateLine
public import PhysicsMath.Relativity.BlackHoles.SphericalMetric
public import PhysicsMath.Relativity.General.Electromagnetism.Field

/-!
# A radial electric field in a spherically symmetric metric

The field `F_01 = -F_10 = E(t, r)` in the coordinates `(t, r, θ, φ)` of `SphericalMetric.lean`. Its
stress-energy tensor is `(E² e^(-(ν+λ)) / 2) diag(e^ν, -e^λ, r², r² sin² θ)`, and it solves
Maxwell's equations without charges exactly if `r² E e^(-(ν+λ)/2)` is constant: this constant is the
charge inside the sphere divided by `4π` (Gauss's law).

## Physical assumptions
- Maxwell's equations without charges, `SolvesVacuumMaxwell`. For a field with a potential they
  follow from stationary action (`General/Electromagnetism/StationaryAction.lean`).

## Main definitions
- `radialField`
- `SphericalProfile.radialFlux`: `r² E e^(-(ν+λ)/2)`

## Main results
- `electromagneticStressEnergy_radialField`
- `solvesVacuumMaxwell_radialField`, `solvesVacuumMaxwell_radialField_iff`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §90, §100
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.BlackHoles

/-- The **radial electric field** `F_01 = -F_10 = E(t, r)`; all other components vanish. -/
def radialField (E : ℝ → ℝ → ℝ) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, E (y 0) (y 1), 0, 0; -E (y 0) (y 1), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

theorem radialField_transpose (E : ℝ → ℝ → ℝ) (y : Fin 4 → ℝ) :
    (radialField E y)ᵀ = -radialField E y := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [radialField]

variable (P : SphericalProfile) {E : ℝ → ℝ → ℝ} {y : Fin 4 → ℝ}

/-- `r² E e^(-(ν+λ)/2)`, the flux of the radial field through a sphere divided by `4π`. -/
noncomputable def SphericalProfile.radialFlux (E : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  r ^ 2 * E t r * Real.exp (-(P.nu t r + P.lam t r) / 2)

private theorem inverse_spherical (hy : y ∈ P.domain) :
    (sphericalMetric P).inverse y = Matrix.diagonal fun a => (sphericalDiagonal P a y)⁻¹ :=
  ChartMetric.inverse_ofDiagonal hy

/-- **The stress-energy tensor of a radial field**,
`(E² e^(-(ν+λ)) / 2) diag(e^ν, -e^λ, r², r² sin² θ)`. -/
theorem electromagneticStressEnergy_radialField (hy : y ∈ P.domain) :
    electromagneticStressEnergy (sphericalMetric P) (radialField E) y
      = (E (y 0) (y 1) ^ 2 * Real.exp (-(P.nu (y 0) (y 1) + P.lam (y 0) (y 1))) / 2)
        • Matrix.diagonal ![Real.exp (P.nu (y 0) (y 1)), -Real.exp (P.lam (y 0) (y 1)),
          (y 1) ^ 2, (y 1) ^ 2 * Real.sin (y 2) ^ 2] := by
  have h1 : y 1 ≠ 0 := (P.radii_pos _ hy.2.1).ne'
  have h2 : Real.sin (y 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hy.2.2.1 hy.2.2.2).ne'
  have hN := (Real.exp_pos (P.nu (y 0) (y 1))).ne'
  have hL := (Real.exp_pos (P.lam (y 0) (y 1))).ne'
  have hmid : radialField E y * (sphericalMetric P).inverse y * radialField E y
      = Matrix.diagonal ![-(E (y 0) (y 1) ^ 2 * (sphericalDiagonal P 1 y)⁻¹),
        -(E (y 0) (y 1) ^ 2 * (sphericalDiagonal P 0 y)⁻¹), 0, 0] := by
    rw [inverse_spherical P hy]
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;> simp [radialField] <;> ring
  have htr : (sphericalMetric P).inverse y * radialField E y * (sphericalMetric P).inverse y
      * radialField E y = (sphericalMetric P).inverse y
        * (radialField E y * (sphericalMetric P).inverse y * radialField E y) := by
    simp only [Matrix.mul_assoc]
  rw [electromagneticStressEnergy, electromagneticLagrangian, htr, hmid, inverse_spherical P hy,
    sphericalMetric_toFun, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_four, sphericalDiagonal, SphericalProfile.timeExponent,
      SphericalProfile.radialExponent] <;> field_simp <;> ring_nf
  all_goals simp

theorem SphericalProfile.volumeDensity_eq (hy : y ∈ P.domain) :
    (sphericalMetric P).volumeDensity y
      = Real.exp ((P.nu (y 0) (y 1) + P.lam (y 0) (y 1)) / 2) * (y 1) ^ 2 * Real.sin (y 2) := by
  have hs : 0 ≤ Real.sin (y 2) := (Real.sin_pos_of_pos_of_lt_pi hy.2.2.1 hy.2.2.2).le
  have h : ((sphericalMetric P).toFun y).det
      = -(Real.exp ((P.nu (y 0) (y 1) + P.lam (y 0) (y 1)) / 2) * (y 1) ^ 2
        * Real.sin (y 2)) ^ 2 := by
    have he : Real.exp ((P.nu (y 0) (y 1) + P.lam (y 0) (y 1)) / 2) ^ 2
        = Real.exp (P.nu (y 0) (y 1)) * Real.exp (P.lam (y 0) (y 1)) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, add_halves]
    rw [sphericalMetric_toFun, Matrix.det_diagonal, mul_pow, mul_pow, he]
    simp [Fin.prod_univ_four, sphericalDiagonal, SphericalProfile.timeExponent,
      SphericalProfile.radialExponent]
    ring
  rw [ChartMetric.volumeDensity, h, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq]
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hs

/-- `√|det g| F^ab` for the radial field. -/
private theorem density_radialField (hy : y ∈ P.domain) (a b : Fin 4) :
    (sphericalMetric P).volumeDensity y * ((sphericalMetric P).inverse y * radialField E y
        * (sphericalMetric P).inverse y) a b
      = (!![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) a b
        * (P.radialFlux E (y 0) (y 1) * Real.sin (y 2)) := by
  have hr : y 1 ≠ 0 := (P.radii_pos _ hy.2.1).ne'
  have hN := (Real.exp_pos (P.nu (y 0) (y 1))).ne'
  have hL := (Real.exp_pos (P.lam (y 0) (y 1))).ne'
  have he : Real.exp ((P.nu (y 0) (y 1) + P.lam (y 0) (y 1)) / 2)
      = Real.exp (-(P.nu (y 0) (y 1) + P.lam (y 0) (y 1)) / 2)
        * (Real.exp (P.nu (y 0) (y 1)) * Real.exp (P.lam (y 0) (y 1))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [P.volumeDensity_eq hy, inverse_spherical P hy, Matrix.mul_diagonal, Matrix.diagonal_mul,
    SphericalProfile.radialFlux, he]
  fin_cases a <;> fin_cases b <;>
    simp [radialField, sphericalDiagonal, SphericalProfile.timeExponent,
      SphericalProfile.radialExponent] <;> field_simp

private theorem smooth_radialFlux
    (hE : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => E p.1 p.2) (P.times ×ˢ P.radii)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => P.radialFlux E p.1 p.2) (P.times ×ˢ P.radii) :=
  ((contDiffOn_snd.pow 2).mul hE).mul ((P.smooth_nu.add P.smooth_lam).neg.div_const 2).exp

private theorem smooth_function {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) (P.times ×ˢ P.radii)) (hy : y ∈ P.domain) :
    ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => f (z 0) (z 1)) y := by
  have h : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => (z 0, z 1)) y :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contDiffAt.prodMk
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).contDiffAt
  exact (hf.contDiffAt ((P.isOpen_times.prod P.isOpen_radii).mem_nhds
    (Set.mk_mem_prod hy.1 hy.2.1))).comp y h

/-- A function of `t` and `r` has no derivative in the angles. -/
private theorem partialDeriv_angle {f : ℝ → ℝ → ℝ} {c : Fin 4} (h0 : c ≠ 0) (h1 : c ≠ 1)
    (hf : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => f (z 0) (z 1)) y) :
    partialDeriv c (fun z => f (z 0) (z 1)) y = 0 := by
  refine partialDeriv_eq_zero_of_comp_update hf c fun s => ?_
  rw [Function.update_of_ne h0.symm, Function.update_of_ne h1.symm]

/-- The divergence equations of the radial field are `∂_t (r² E e^(-(ν+λ)/2)) = 0` and
`∂_r (r² E e^(-(ν+λ)/2)) = 0`. -/
private theorem divergence_radialField
    (hE : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => E p.1 p.2) (P.times ×ˢ P.radii)) (hy : y ∈ P.domain)
    (b : Fin 4) :
    ∑ a, partialDeriv a (fun z => (sphericalMetric P).volumeDensity z
        * ((sphericalMetric P).inverse z * radialField E z * (sphericalMetric P).inverse z) a b) y
      = ![partialDeriv 1 (fun z => P.radialFlux E (z 0) (z 1)) y * Real.sin (y 2),
          -(partialDeriv 0 (fun z => P.radialFlux E (z 0) (z 1)) y * Real.sin (y 2)), 0, 0] b := by
  set C : Matrix (Fin 4) (Fin 4) ℝ := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] with hC
  have hq : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => P.radialFlux E (z 0) (z 1)) y :=
    differentiableAt_of_smooth (smooth_function P (smooth_radialFlux P hE) hy)
  have hs : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => Real.sin (z 2)) y := by fun_prop
  have h : ∀ a, partialDeriv a (fun z => (sphericalMetric P).volumeDensity z
        * ((sphericalMetric P).inverse z * radialField E z * (sphericalMetric P).inverse z) a b) y
      = C a b * (partialDeriv a (fun z => P.radialFlux E (z 0) (z 1)) y * Real.sin (y 2)
        + P.radialFlux E (y 0) (y 1) * (if a = 2 then Real.cos (y 2) else 0)) := fun a => by
    have he : (fun z => (sphericalMetric P).volumeDensity z * ((sphericalMetric P).inverse z
          * radialField E z * (sphericalMetric P).inverse z) a b)
        =ᶠ[𝓝 y] fun z => C a b * (P.radialFlux E (z 0) (z 1) * Real.sin (z 2)) :=
      Filter.eventually_of_mem (P.isOpen_domain.mem_nhds hy)
        fun z hz => density_radialField P hz a b
    rw [partialDeriv_congr he, partialDeriv_const_mul _ (hq.fun_mul hs), partialDeriv_mul hq hs,
      partialDeriv_coord (F := Real.sin) (Real.hasDerivAt_sin (y 2))]
  have h2 : partialDeriv 2 (fun z => P.radialFlux E (z 0) (z 1)) y = 0 :=
    partialDeriv_angle (by decide) (by decide) hq
  simp only [h, Fin.sum_univ_four]
  fin_cases b <;> simp [hC]

/-- The homogeneous equations hold for every radial field. -/
private theorem closed_radialField
    (hE : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => E p.1 p.2) (P.times ×ˢ P.radii)) (hy : y ∈ P.domain)
    (a b c : Fin 4) :
    partialDeriv a (fun z => radialField E z b c) y
      + partialDeriv b (fun z => radialField E z c a) y
      + partialDeriv c (fun z => radialField E z a b) y = 0 := by
  set C : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] with hC
  have hd : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => E (z 0) (z 1)) y :=
    differentiableAt_of_smooth (smooth_function P hE hy)
  have h : ∀ i j : Fin 4, (fun z => radialField E z i j) = fun z => C i j * E (z 0) (z 1) :=
    fun i j => by
      funext z
      fin_cases i <;> fin_cases j <;> simp [radialField, hC]
  have h2 : partialDeriv 2 (fun z => E (z 0) (z 1)) y = 0 :=
    partialDeriv_angle (by decide) (by decide) hd
  have h3 : partialDeriv 3 (fun z => E (z 0) (z 1)) y = 0 :=
    partialDeriv_angle (by decide) (by decide) hd
  simp only [h, partialDeriv_const_mul _ hd]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [hC, h2, h3]

/-- A radial field with a constant flux `r² E e^(-(ν+λ)/2)` solves Maxwell's equations without
charges, also if the sets of times and radii are not intervals. -/
theorem solvesVacuumMaxwell_radialField
    (hE : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => E p.1 p.2) (P.times ×ˢ P.radii)) {c : ℝ}
    (hc : ∀ t ∈ P.times, ∀ r ∈ P.radii, P.radialFlux E t r = c) :
    SolvesVacuumMaxwell (sphericalMetric P) (radialField E) := by
  have hsm := smooth_radialFlux P hE
  refine ⟨fun y _ => radialField_transpose E y, fun a b y hy => ?_,
    fun y hy => closed_radialField P hE hy, fun y hy b => ?_⟩
  · have h := (smooth_function P hE hy).contDiffWithinAt (s := (sphericalMetric P).domain)
    fin_cases a <;> fin_cases b <;> simp [radialField] <;>
      first | exact contDiffWithinAt_const | exact h | exact h.neg
  · have h0 : (fun z : Fin 4 → ℝ => P.radialFlux E (z 0) (z 1)) =ᶠ[𝓝 y] fun _ => c :=
      Filter.eventually_of_mem (P.isOpen_domain.mem_nhds hy)
        fun z hz => hc _ hz.1 _ hz.2.1
    rw [divergence_radialField P hE hy]
    simp only [partialDeriv_congr h0, partialDeriv_const, zero_mul, neg_zero]
    fin_cases b <;> rfl

/-- **Gauss's law in curved spacetime**: a radial field solves Maxwell's equations without charges
exactly if `r² E e^(-(ν+λ)/2)` is constant. -/
theorem solvesVacuumMaxwell_radialField_iff (hI : IsPreconnected P.times)
    (hJ : IsPreconnected P.radii)
    (hE : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => E p.1 p.2) (P.times ×ˢ P.radii)) :
    SolvesVacuumMaxwell (sphericalMetric P) (radialField E)
      ↔ ∃ c, ∀ t ∈ P.times, ∀ r ∈ P.radii, P.radialFlux E t r = c := by
  have hsm := smooth_radialFlux P hE
  constructor
  · intro h
    rcases P.radii.eq_empty_or_nonempty with hJ0 | ⟨r₀, hr₀⟩
    · exact ⟨0, fun t _ r hr => by simp [hJ0] at hr⟩
    rcases P.times.eq_empty_or_nonempty with hI0 | ⟨t₀, ht₀⟩
    · exact ⟨0, fun t ht => by simp [hI0] at ht⟩
    have key : ∀ t ∈ P.times, ∀ r ∈ P.radii,
        HasDerivAt (fun s => P.radialFlux E s r) 0 t
          ∧ HasDerivAt (fun s => P.radialFlux E t s) 0 r := fun t ht r hr => by
      set y : Fin 4 → ℝ := ![t, r, Real.pi / 2, 0] with hy
      have hmem : y ∈ P.domain := ⟨ht, hr, half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
      have hs : Real.sin (y 2) = 1 := Real.sin_pi_div_two
      have hd : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => P.radialFlux E (z 0) (z 1)) y :=
        differentiableAt_of_smooth (smooth_function P hsm hmem)
      have h0 := h.divergence y hmem 0
      have h1 := h.divergence y hmem 1
      rw [divergence_radialField P hE hmem] at h0 h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hs, mul_one, neg_eq_zero] at h0 h1
      have ht' := hasDerivAt_comp_update hd 0
      have hr' := hasDerivAt_comp_update hd 1
      rw [h1] at ht'
      rw [h0] at hr'
      exact ⟨by simpa [hy] using ht', by simpa [hy] using hr'⟩
    refine ⟨P.radialFlux E t₀ r₀, fun t ht r hr => ?_⟩
    have h1 : P.radialFlux E t r = P.radialFlux E t r₀ := P.isOpen_radii.is_const_of_deriv_eq_zero
      (f := fun s => P.radialFlux E t s) hJ
      (fun s hs => (key t ht s hs).2.differentiableAt.differentiableWithinAt)
      (fun s hs => (key t ht s hs).2.deriv) hr hr₀
    have h2 : P.radialFlux E t r₀ = P.radialFlux E t₀ r₀ :=
      P.isOpen_times.is_const_of_deriv_eq_zero (f := fun s => P.radialFlux E s r₀) hI
        (fun s hs => (key s hs r₀ hr₀).1.differentiableAt.differentiableWithinAt)
        (fun s hs => (key s hs r₀ hr₀).1.deriv) ht ht₀
    rw [h1, h2]
  · rintro ⟨c, hc⟩
    exact solvesVacuumMaxwell_radialField P hE hc

end PhysicsMath.Relativity.BlackHoles

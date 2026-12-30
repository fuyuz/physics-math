module

public import PhysicsMath.ParticlePhysics.VacuumPolarization.Uehling

/-!
# The potential of Uehling against a density

The total weight of the correction of `Uehling.lean` and bounds on its integral against a density
that is largest at the origin, such as that of an s state of an atom: the correction acts like a
contact interaction of strength `-4Zα²/(15 m²)`.

## Physical assumptions
Those of `Uehling.lean`; no postulate is added.

## Main results
- `integral_uehlingPotential`: `∫ V_U d³x = -4Zα²/(15 m²)`
- `integral_mul_uehlingPotential_mem`: the potential against a density

## References
- E. A. Uehling, *Polarization Effects in the Positron Theory*, Phys. Rev. 48, 55 (1935)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.VacuumPolarization

open Complex MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Real Topology

variable {Z α m r u : ℝ}

/-! ### The total weight and densities -/

/-- **The total weight of the correction**: `∫ V_U d³x = -4Zα²/(15 m²)`. -/
theorem integral_uehlingPotential (hm : 0 < m) (Z α : ℝ) :
    ∫ x, uehlingPotential Z α m x = -(4 * Z * α ^ 2) / (15 * m ^ 2) := by
  have h := (integral_mul_uehlingPotential hm Z α (n := 0) zero_le_one (h := fun _ => 1)
    measurable_const (by simp)).2
  have hin : ∫ u in Ioi (1 : ℝ), (uehlingWeight u : ℂ)
        * ∫ x : EuclideanSpace ℝ (Fin 3),
          (1 : ℂ) * ((Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖ : ℝ) : ℂ)
      = ((π / m ^ 2 * ∫ u in Ioi (1 : ℝ), uehlingWeight u / u ^ 2 : ℝ) : ℂ) := by
    rw [← integral_const_mul, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) => ?_
    have hu0 : 0 < u := one_pos.trans hu
    have hμ : 0 < 2 * m * u := by positivity
    have h := integral_cexp_inner_mul_exp_neg_div_norm hμ 0
    simp only [inner_zero_left, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul,
      norm_zero] at h
    rw [integral_complex_ofReal, ofReal_inj] at h
    simp only [one_mul]
    rw [integral_complex_ofReal, h, ← ofReal_mul]
    congr 1
    field_simp
    ring
  rw [hin, integral_uehlingWeight_div_sq] at h
  simp only [one_mul] at h
  rw [integral_complex_ofReal, ← ofReal_mul, ofReal_inj] at h
  rw [h]
  have := Real.pi_pos.ne'
  field_simp
  ring

theorem uehlingPotential_nonpos (hZ : 0 ≤ Z) (α m : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    uehlingPotential Z α m x ≤ 0 := by
  rw [uehlingPotential_eq_integral]
  have h : 0 ≤ ∫ u in Ioi (1 : ℝ),
      uehlingWeight u * (Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖) :=
    integral_nonneg fun u => mul_nonneg (uehlingWeight_nonneg u)
      (div_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have e : -(Z * α) * (2 * α / (3 * π)) = -(Z * (2 * α ^ 2 / (3 * π))) := by ring
  rw [e]
  have := Real.pi_pos
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg hZ (by positivity))) h

theorem uehlingPotential_neg (hZ : 0 < Z) (hα : 0 < α) (hm : 0 < m)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) : uehlingPotential Z α m x < 0 := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (mul_pos hZ hα) hn))
    (uehlingFunction_pos hα hm hn)

/-- The first moment: `∫ |x| (-V_U) d³x ≤ (1/m) ∫ (-V_U) d³x`. -/
private theorem integral_norm_mul_uehlingPotential (hm : 0 < m) (hZ : 0 ≤ Z) (α : ℝ) :
    Integrable (fun x => ‖x‖ * uehlingPotential Z α m x) ∧
      (∫ x, uehlingPotential Z α m x) / m ≤ ∫ x, ‖x‖ * uehlingPotential Z α m x := by
  have h := integral_mul_uehlingPotential hm Z α (n := 1) le_rfl (h := fun x => (‖x‖ : ℂ))
    (measurable_ofReal.comp measurable_norm) (fun x => by simp)
  have hi : Integrable (fun x => ‖x‖ * uehlingPotential Z α m x) := by
    have := h.1.re
    simpa [← ofReal_mul] using this
  refine ⟨hi, ?_⟩
  have hin : ∫ u in Ioi (1 : ℝ), (uehlingWeight u : ℂ)
        * ∫ x : EuclideanSpace ℝ (Fin 3),
          (‖x‖ : ℂ) * ((Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖ : ℝ) : ℂ)
      = ((π / m ^ 3 * ∫ u in Ioi (1 : ℝ), uehlingWeight u / u ^ 3 : ℝ) : ℂ) := by
    rw [← integral_const_mul, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) => ?_
    have hu0 : 0 < u := one_pos.trans hu
    have hμ : 0 < 2 * m * u := by positivity
    have e : ∫ x : EuclideanSpace ℝ (Fin 3),
          (‖x‖ : ℂ) * ((Real.exp (-(2 * m * u * ‖x‖)) / ‖x‖ : ℝ) : ℂ)
        = ((∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ^ 0 * Real.exp (-(2 * m * u * ‖x‖)) : ℝ)
          : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume 0] with x hx
      have := norm_ne_zero_iff.2 hx
      rw [← ofReal_mul]
      congr 1
      field_simp
    rw [e, integral_norm_pow_mul_exp_neg_norm hμ, ← ofReal_mul, Nat.factorial_two]
    congr 1
    push_cast
    field_simp
    ring
  have h2 := h.2
  rw [hin] at h2
  have h3 : ∫ x, ‖x‖ * uehlingPotential Z α m x
      = -(Z * α) * (2 * α / (3 * π)) * (π / m ^ 3 * ∫ u in Ioi (1 : ℝ),
        uehlingWeight u / u ^ 3) := by
    simp only [← ofReal_mul] at h2
    rw [integral_complex_ofReal, ofReal_inj] at h2
    exact h2
  have h4 : ∫ u in Ioi (1 : ℝ), uehlingWeight u / u ^ 3
      ≤ ∫ u in Ioi (1 : ℝ), uehlingWeight u / u ^ 2 := by
    refine integral_mono_of_nonneg ?_ integrableOn_uehlingWeight_div_sq ?_
    all_goals
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun u (hu : 1 < u) => ?_
    · exact div_nonneg (uehlingWeight_nonneg _) (pow_nonneg (zero_le_one.trans hu.le) _)
    · exact div_le_div_of_nonneg_left (uehlingWeight_nonneg _)
        (pow_pos (one_pos.trans hu) _) (pow_le_pow_right₀ hu.le (Nat.le_succ 2))
  rw [integral_uehlingWeight_div_sq] at h4
  rw [h3, integral_uehlingPotential hm]
  have hπ := Real.pi_pos
  have hC : 0 ≤ Z * (2 * α ^ 2 / (3 * m ^ 3)) := mul_nonneg hZ (by positivity)
  have e1 : -(Z * α) * (2 * α / (3 * π)) * (π / m ^ 3 * ∫ u in Ioi (1 : ℝ),
        uehlingWeight u / u ^ 3)
      = -(Z * (2 * α ^ 2 / (3 * m ^ 3)) * ∫ u in Ioi (1 : ℝ), uehlingWeight u / u ^ 3) := by
    field_simp
  have e2 : -(4 * Z * α ^ 2) / (15 * m ^ 2) / m = -(Z * (2 * α ^ 2 / (3 * m ^ 3)) * (2 / 5)) := by
    field_simp
    ring
  rw [e1, e2]
  exact neg_le_neg (mul_le_mul_of_nonneg_left h4 hC)

/-- **The correction against a density** that is largest at the origin and falls off over the
length `ℓ` at most linearly, `ρ₀ (1 - |x|/ℓ) ≤ ρ(x) ≤ ρ₀`:
`ρ₀ ∫ V_U ≤ ∫ ρ V_U ≤ ρ₀ (∫ V_U) (1 - 1/(mℓ))`. -/
theorem integral_mul_uehlingPotential_mem (hm : 0 < m) (hZ : 0 ≤ Z) (α : ℝ)
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (hρ : AEStronglyMeasurable ρ) {ρ₀ ℓ : ℝ} (hℓ : 0 < ℓ)
    (hlo : ∀ x, ρ₀ * (1 - ‖x‖ / ℓ) ≤ ρ x) (hhi : ∀ x, ρ x ≤ ρ₀) :
    Integrable (fun x => ρ x * uehlingPotential Z α m x) ∧
      ∫ x, ρ x * uehlingPotential Z α m x
        ∈ Icc (ρ₀ * ∫ x, uehlingPotential Z α m x)
          (ρ₀ * (∫ x, uehlingPotential Z α m x) * (1 - 1 / (m * ℓ))) := by
  set V := uehlingPotential Z α m with hV
  have hVi : Integrable V := integrable_uehlingPotential hm Z α
  have hrV := integral_norm_mul_uehlingPotential hm hZ α
  have hρ0 : 0 ≤ ρ₀ := by
    set x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 ℓ with hx
    have hn : ‖x‖ = ℓ := by simp [hx, abs_of_pos hℓ]
    have := (hlo x).trans (hhi x)
    rwa [hn, div_self hℓ.ne', sub_self, mul_zero] at this
  have hρb : ∀ x, ‖ρ x‖ ≤ ρ₀ * (1 + ‖x‖ / ℓ) := by
    intro x
    have h0 : 0 ≤ ‖x‖ / ℓ := div_nonneg (norm_nonneg _) hℓ.le
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, (hhi x).trans (le_mul_of_one_le_right hρ0 (le_add_of_nonneg_right h0))⟩
    refine le_trans ?_ (hlo x)
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) hρ0
  have hint : Integrable (fun x => ρ x * V x) := by
    have hbig : Integrable fun x => ρ₀ * ‖V x‖ + ρ₀ / ℓ * ‖‖x‖ * V x‖ :=
      (hVi.norm.const_mul _).add (hrV.1.norm.const_mul _)
    refine hbig.mono' (hρ.mul hVi.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_mul, norm_mul, norm_norm]
    exact (mul_le_mul_of_nonneg_right (hρb x) (norm_nonneg _)).trans_eq (by ring)
  refine ⟨hint, ?_, ?_⟩
  · rw [← integral_const_mul]
    exact integral_mono (hVi.const_mul _) hint fun x =>
      mul_le_mul_of_nonpos_right (hhi x) (uehlingPotential_nonpos hZ α m x)
  · have h1 : ∫ x, ρ x * V x ≤ ∫ x, (ρ₀ * V x - ρ₀ / ℓ * (‖x‖ * V x)) := by
      refine integral_mono hint ((hVi.const_mul _).sub (hrV.1.const_mul _)) fun x => ?_
      have := mul_le_mul_of_nonpos_right (hlo x) (uehlingPotential_nonpos hZ α m x)
      refine this.trans_eq ?_
      ring
    rw [integral_sub (hVi.const_mul _) (hrV.1.const_mul _), integral_const_mul,
      integral_const_mul] at h1
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hrV.2 (div_nonneg hρ0 hℓ.le)
    have e : ρ₀ * (∫ x, V x) * (1 - 1 / (m * ℓ))
        = ρ₀ * (∫ x, V x) - ρ₀ / ℓ * ((∫ x, V x) / m) := by
      ring
    rw [e]
    linarith

end PhysicsMath.ParticlePhysics.VacuumPolarization

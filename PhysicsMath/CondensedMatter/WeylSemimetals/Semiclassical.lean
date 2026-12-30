module

public import PhysicsMath.CondensedMatter.WeylSemimetals.BerryCharge
public import PhysicsMath.Mathematics.SphereMeasure
public import PhysicsMath.Mathematics.SphereZonal

/-!
# Semiclassical electrons with a Berry curvature, and the anomaly

A wave packet in one band, with the position `x`, the wave number `k`, the velocity
`w = ∇ε/ħ` of the band and its Berry curvature `Ω`, in the fields `E` and `B` obeys

`ẋ = w - k̇ × Ω`, `ħ k̇ = q (E + ẋ × B)`.

With `D = 1 - (q/ħ) B·Ω ≠ 0` these equations have exactly one solution for the velocities,

`D k̇ = (q/ħ)(E + w × B) - (q²/ħ²)(E·B) Ω`, `D ẋ = w - (q/ħ) E × Ω - (q/ħ)(w·Ω) B`.

With the measure `D d³x d³k/(2π)³`, static uniform fields give the flow `(Dẋ, Dk̇)` in phase space
the divergence `-(q²/ħ²)(E·B) ∇_k·Ω`: phase space volume is conserved except where the curvature
has a source, at the Weyl points. Through every sphere around an isotropic node of chirality `χ`
the filled states of the upper band flow out at the rate `χ q² E·B/(4π²ħ²)` per volume — the
chiral anomaly of `ChiralAnomaly.lean`, now from the Berry curvature.

## Physical assumptions
Non-interacting electrons in one band. The semiclassical equations of motion of a wave packet and
the phase space density `D/(2π)³` are inputs; they hold for weak, slowly varying fields and away
from the band touchings. The node is isotropic, `d = χ k` with `ε = ħv|k|`.

## Main definitions
- `IsSemiclassical q ħ E B w Ω xdot kdot`
- `curvatureFactor q ħ B Ω`: `D`
- `phaseVelocityX`, `phaseVelocityK`: `D ẋ`, `D k̇`

## Main results
- `isSemiclassical_iff`
- `divergence_phaseVelocityK`
- `flux_phaseVelocityK_weyl`: **`χ q² E·B/(4π²ħ²)`**

## Not covered
The orbital magnetic moment of the wave packet, non-uniform fields, collisions; the derivation of
the equations of motion.

## References
- D. Xiao, M.-C. Chang, Q. Niu, *Berry phase effects on electronic properties*, Rev. Mod. Phys.
  **82**, 1959 (2010)
- D. T. Son, N. Yamamoto, *Berry Curvature, Triangle Anomalies, and the Chiral Magnetic Effect in
  Fermi Liquids*, Phys. Rev. Lett. **109**, 181602 (2012)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.WeylSemimetals

open Matrix MeasureTheory PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped Real

variable {q ħ : ℝ} {E B w Ω xdot kdot : Fin 3 → ℝ}

/-- **The semiclassical equations of motion**, `ẋ = w - k̇ × Ω` and `ħk̇ = q(E + ẋ × B)`. -/
structure IsSemiclassical (q ħ : ℝ) (E B w Ω xdot kdot : Fin 3 → ℝ) : Prop where
  /-- The velocity has the anomalous part `-k̇ × Ω`. -/
  velocity : xdot = w - crossProduct kdot Ω
  /-- The Lorentz force. -/
  force : ħ • kdot = q • (E + crossProduct xdot B)

/-- `D = 1 - (q/ħ) B·Ω`. -/
noncomputable def curvatureFactor (q ħ : ℝ) (B Ω : Fin 3 → ℝ) : ℝ := 1 - q / ħ * (B ⬝ᵥ Ω)

/-- `D ẋ`. -/
noncomputable def phaseVelocityX (q ħ : ℝ) (E B w Ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  w - (q / ħ) • crossProduct E Ω - (q / ħ * (w ⬝ᵥ Ω)) • B

/-- `D k̇`. -/
noncomputable def phaseVelocityK (q ħ : ℝ) (E B w Ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (q / ħ) • (E + crossProduct w B) - (q ^ 2 / ħ ^ 2 * (E ⬝ᵥ B)) • Ω

/-- **The equations of motion solved for the velocities.** -/
theorem isSemiclassical_iff (hħ : ħ ≠ 0) (hD : curvatureFactor q ħ B Ω ≠ 0) :
    IsSemiclassical q ħ E B w Ω xdot kdot ↔
      curvatureFactor q ħ B Ω • xdot = phaseVelocityX q ħ E B w Ω
        ∧ curvatureFactor q ħ B Ω • kdot = phaseVelocityK q ħ E B w Ω := by
  -- the explicit solution solves the equations
  have key : ∀ x k : Fin 3 → ℝ,
      curvatureFactor q ħ B Ω • x = phaseVelocityX q ħ E B w Ω →
      curvatureFactor q ħ B Ω • k = phaseVelocityK q ħ E B w Ω →
      IsSemiclassical q ħ E B w Ω x k := by
    intro x k hx hk
    refine ⟨smul_right_injective _ hD ?_, smul_right_injective _ hD ?_⟩
    · have e : curvatureFactor q ħ B Ω • (w - crossProduct k Ω)
          = curvatureFactor q ħ B Ω • w - crossProduct (curvatureFactor q ħ B Ω • k) Ω := by
        rw [smul_sub, map_smul, LinearMap.smul_apply]
      change curvatureFactor q ħ B Ω • x = curvatureFactor q ħ B Ω • (w - crossProduct k Ω)
      rw [e, hx, hk]
      ext i
      fin_cases i <;>
        simp only [phaseVelocityX, phaseVelocityK, curvatureFactor, cross_apply, vec3_dotProduct,
          Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, cons_val_zero, cons_val_one, cons_val] <;>
          field_simp <;> ring
    · have e : curvatureFactor q ħ B Ω • q • (E + crossProduct x B)
          = q • (curvatureFactor q ħ B Ω • E
            + crossProduct (curvatureFactor q ħ B Ω • x) B) := by
        rw [smul_comm, smul_add, map_smul, LinearMap.smul_apply]
      change curvatureFactor q ħ B Ω • ħ • k
        = curvatureFactor q ħ B Ω • q • (E + crossProduct x B)
      rw [e, smul_comm, hx, hk]
      ext i
      fin_cases i <;>
        simp only [phaseVelocityX, phaseVelocityK, curvatureFactor, cross_apply, vec3_dotProduct,
          Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, cons_val_zero, cons_val_one, cons_val] <;>
          field_simp <;> ring
  constructor
  · intro h
    have h1 := h.velocity
    have h2 := h.force
    -- `ħ k̇·B = q E·B`
    have hkB : ħ * (kdot ⬝ᵥ B) = q * (E ⬝ᵥ B) := by
      have := congrArg (· ⬝ᵥ B) h2
      simp only [smul_dotProduct, add_dotProduct, smul_eq_mul] at this
      rw [this, dotProduct_comm (crossProduct xdot B), dot_cross_self, add_zero]
    have hk : curvatureFactor q ħ B Ω • kdot = phaseVelocityK q ħ E B w Ω := by
      rw [h1] at h2
      refine smul_right_injective _ hħ ?_
      funext i
      have h2i := congrFun h2 i
      have e : ħ * phaseVelocityK q ħ E B w Ω i
          = q * (E i + crossProduct w B i) - q * (q * (E ⬝ᵥ B) / ħ) * Ω i := by
        simp only [phaseVelocityK, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        field_simp
      have hkB' : q * (E ⬝ᵥ B) / ħ = kdot ⬝ᵥ B := by
        rw [← hkB, mul_div_cancel_left₀ _ hħ]
      change ħ * (curvatureFactor q ħ B Ω * kdot i) = ħ * phaseVelocityK q ħ E B w Ω i
      rw [e, hkB']
      have bac : crossProduct (w - crossProduct kdot Ω) B i
          = crossProduct w B i - ((kdot ⬝ᵥ B) * Ω i - (B ⬝ᵥ Ω) * kdot i) := by
        fin_cases i <;>
          simp [cross_apply, vec3_dotProduct, vecHead, vecTail] <;> ring
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, bac] at h2i
      have e2 : ħ * (curvatureFactor q ħ B Ω * kdot i)
          = ħ * kdot i - q * ((B ⬝ᵥ Ω) * kdot i) := by
        rw [curvatureFactor]
        field_simp
      rw [e2, h2i]
      ring
    refine ⟨?_, hk⟩
    have e : curvatureFactor q ħ B Ω • (w - crossProduct kdot Ω)
        = curvatureFactor q ħ B Ω • w - crossProduct (curvatureFactor q ħ B Ω • kdot) Ω := by
      rw [smul_sub, map_smul, LinearMap.smul_apply]
    rw [h1, e, hk]
    ext i
    fin_cases i <;>
      simp only [phaseVelocityX, phaseVelocityK, curvatureFactor, cross_apply, vec3_dotProduct,
          Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, cons_val_zero, cons_val_one, cons_val] <;>
          field_simp <;> ring
  · exact fun h => key _ _ h.1 h.2

/-! ### Conservation of phase space volume -/

/-- **`∇_k·(D k̇) = -(q²/ħ²)(E·B) ∇·Ω`** for uniform fields and the velocity `w = ∇ε/ħ` of a band.
The velocity `D ẋ` does not depend on the position, so this is the whole divergence in phase
space. -/
theorem divergence_phaseVelocityK {ε : (Fin 3 → ℝ) → ℝ} (hε : ContDiff ℝ 2 ε)
    {Ωf : (Fin 3 → ℝ) → Fin 3 → ℝ} {k : Fin 3 → ℝ} (hΩ : DifferentiableAt ℝ Ωf k) :
    divergence (fun y => phaseVelocityK q ħ E B (fun i => partialDeriv i ε y / ħ) (Ωf y)) k
      = -(q ^ 2 / ħ ^ 2 * (E ⬝ᵥ B)) * divergence Ωf k := by
  set c := q ^ 2 / ħ ^ 2 * (E ⬝ᵥ B) with hc
  have hp : ∀ j, DifferentiableAt ℝ (partialDeriv j ε) k := fun j =>
    ((contDiff_partialDeriv (n := 1) hε).differentiable one_ne_zero) k
  set W : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun j => ħ⁻¹ • fderiv ℝ (partialDeriv j ε) k with hW
  have hw : ∀ j, HasFDerivAt (fun y => partialDeriv j ε y / ħ) (W j) k := fun j => by
    simp only [div_eq_inv_mul]
    exact (hp j).hasFDerivAt.const_mul ħ⁻¹
  have hΩi : ∀ i, HasFDerivAt (fun y => Ωf y i) (fderiv ℝ (fun y => Ωf y i) k) k := fun i =>
    (differentiableAt_pi.1 hΩ i).hasFDerivAt
  have hcomp : ∀ i j l : Fin 3, ∀ b₁ b₂ : ℝ, HasFDerivAt
      (fun y => q / ħ * (E i + (partialDeriv j ε y / ħ * b₁ - partialDeriv l ε y / ħ * b₂))
        - c * Ωf y i)
      ((q / ħ) • (b₁ • W j - b₂ • W l) - c • fderiv ℝ (fun y => Ωf y i) k) k := by
    intro i j l b₁ b₂
    exact ((((hw j).mul_const b₁).sub ((hw l).mul_const b₂)).const_add (E i)).const_mul (q / ħ)
      |>.sub ((hΩi i).const_mul c)
  have hcross : ∀ (v : Fin 3 → ℝ),
      crossProduct v B = ![v 1 * B 2 - v 2 * B 1, v 2 * B 0 - v 0 * B 2,
        v 0 * B 1 - v 1 * B 0] := fun v => cross_apply v B
  have h0 : (fun y => phaseVelocityK q ħ E B (fun i => partialDeriv i ε y / ħ) (Ωf y) 0)
      = fun y => q / ħ * (E 0 + (partialDeriv 1 ε y / ħ * B 2 - partialDeriv 2 ε y / ħ * B 1))
        - c * Ωf y 0 := by
    funext y
    simp [phaseVelocityK, hcross, hc, vecHead]
  have h1 : (fun y => phaseVelocityK q ħ E B (fun i => partialDeriv i ε y / ħ) (Ωf y) 1)
      = fun y => q / ħ * (E 1 + (partialDeriv 2 ε y / ħ * B 0 - partialDeriv 0 ε y / ħ * B 2))
        - c * Ωf y 1 := by
    funext y
    simp [phaseVelocityK, hcross, hc, vecHead, vecTail]
  have h2 : (fun y => phaseVelocityK q ħ E B (fun i => partialDeriv i ε y / ħ) (Ωf y) 2)
      = fun y => q / ħ * (E 2 + (partialDeriv 0 ε y / ħ * B 1 - partialDeriv 1 ε y / ħ * B 0))
        - c * Ωf y 2 := by
    funext y
    simp [phaseVelocityK, hcross, hc, vecHead, vecTail]
  have hsym : ∀ i j : Fin 3, W j (Pi.single i 1) = W i (Pi.single j 1) := by
    intro i j
    exact congrArg (ħ⁻¹ * ·) (partialDeriv_comm hε i j k)
  have key : ∀ (i j l α : Fin 3) (b₁ b₂ : ℝ), partialDeriv α
      (fun y => q / ħ * (E i + (partialDeriv j ε y / ħ * b₁ - partialDeriv l ε y / ħ * b₂))
        - c * Ωf y i) k
      = q / ħ * (b₁ * W j (Pi.single α 1) - b₂ * W l (Pi.single α 1))
        - c * partialDeriv α (fun y => Ωf y i) k := by
    intro i j l α b₁ b₂
    rw [partialDeriv, (hcomp i j l b₁ b₂).fderiv]
    rfl
  simp only [divergence, Fin.sum_univ_three]
  rw [h0, h1, h2, key, key, key, hsym 0 1, hsym 2 0, hsym 1 2]
  ring

/-! ### The flow out of a node -/

private theorem integral_sphere_apply (i : Fin 3) : ∫ n, n i ∂sphereMeasure 3 = 0 := by
  have h := (measurePreserving_neg_sphereMeasure (d := 3)).integral_comp
    (MeasurableEquiv.neg _).measurableEmbedding fun n : Fin 3 → ℝ => n i
  simp only [Pi.neg_apply, integral_neg] at h
  exact CharZero.neg_eq_self_iff.1 h

/-- **The anomaly from the Berry curvature.** For an isotropic node of chirality `χ`, with the band
energy `ħv|k|` and the curvature of the upper band, the flow `D k̇/(2π)³` of filled states out of
a sphere of any radius is `χ q² E·B/(4π²ħ²)`. -/
theorem flux_phaseVelocityK_weyl {χ v R : ℝ} (hχ : χ = 1 ∨ χ = -1) (hR : 0 < R) :
    sphereFlux (fun k => phaseVelocityK q ħ E B ((v / radius k) • k)
        (-bandCurvature (fun p => (χ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ p) k)) 0 R
        / (2 * π) ^ 3
      = χ * q ^ 2 * (E ⬝ᵥ B) / (4 * π ^ 2 * ħ ^ 2) := by
  set A := χ • (1 : Matrix (Fin 3) (Fin 3) ℝ) with hA
  have hdet : A.det = χ := by
    rw [hA, det_smul, det_one, mul_one, Fintype.card_fin]
    rcases hχ with rfl | rfl <;> norm_num
  have hdet0 : A.det ≠ 0 := by
    rw [hdet]
    rcases hχ with rfl | rfl <;> norm_num
  have hflux := sphereFlux_bandCurvature_mulVec hdet0 hR
  have hsign : ((SignType.sign A.det : SignType) : ℝ) = χ := by
    rw [hdet]
    rcases hχ with rfl | rfl <;> simp
  rw [hsign, sphereFlux_eq_integral] at hflux
  rw [sphereFlux_eq_integral]
  set f : (Fin 3 → ℝ) → ℝ := fun n =>
    R ^ 2 * (bandCurvature (fun p => A *ᵥ p) (0 + R • n) ⬝ᵥ n) with hf
  have hfi : Integrable f (sphereMeasure 3) := by
    by_contra h
    rw [integral_undef h] at hflux
    have : χ ≠ 0 := by rcases hχ with rfl | rfl <;> norm_num
    exact mul_ne_zero Real.two_pi_pos.ne' this hflux.symm
  have hni : ∀ i, Integrable (fun n : Fin 3 → ℝ => n i) (sphereMeasure 3) := fun i =>
    integrable_sphereMeasure_of_continuous (continuous_apply i)
  set g : (Fin 3 → ℝ) → ℝ := fun n => ∑ i, R ^ 2 * (q / ħ) * E i * n i with hg
  have hgi : Integrable g (sphereMeasure 3) :=
    integrable_finsetSum _ fun i _ => (hni i).const_mul _
  have hg0 : ∫ n, g n ∂sphereMeasure 3 = 0 := by
    rw [hg, integral_finsetSum _ fun i _ => (hni i).const_mul _]
    exact Finset.sum_eq_zero fun i _ => by
      rw [integral_const_mul, integral_sphere_apply, mul_zero]
  have e : ∀ n : Fin 3 → ℝ,
      R ^ 2 * (phaseVelocityK q ħ E B ((v / radius (0 + R • n)) • (0 + R • n))
          (-bandCurvature (fun p => A *ᵥ p) (0 + R • n)) ⬝ᵥ n)
        = g n + q ^ 2 / ħ ^ 2 * (E ⬝ᵥ B) * f n := by
    intro n
    simp only [hf, hg, zero_add]
    set W := bandCurvature (fun p => A *ᵥ p) (R • n)
    -- the Lorentz force of a radial velocity is tangent to the sphere
    have hr : crossProduct ((v / radius (R • n)) • R • n) B ⬝ᵥ n = 0 := by
      rw [smul_smul, map_smul, LinearMap.smul_apply, smul_dotProduct, dotProduct_comm,
        dot_self_cross, smul_zero]
    have hs : ∑ i, R ^ 2 * (q / ħ) * E i * n i = R ^ 2 * (q / ħ) * (E ⬝ᵥ n) := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [hs, phaseVelocityK, sub_dotProduct, smul_dotProduct, smul_dotProduct, add_dotProduct, hr,
      neg_dotProduct, add_zero, smul_eq_mul, smul_eq_mul]
    ring
  rw [integral_congr_ae (ae_of_all _ e), integral_add hgi (hfi.const_mul _), hg0,
    integral_const_mul, hflux, zero_add]
  have := Real.pi_pos.ne'
  field_simp
  ring

end PhysicsMath.CondensedMatter.WeylSemimetals

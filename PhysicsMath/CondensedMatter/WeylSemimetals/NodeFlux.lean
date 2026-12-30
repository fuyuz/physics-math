module

public import PhysicsMath.CondensedMatter.WeylSemimetals.BerryCharge
public import PhysicsMath.Mathematics.SegmentAverage

/-!
# The Berry flux of a general Weyl point

Near an arbitrary node the Berry curvature is, to leading order, that of the linear node with the
matrix `d'(q)` of `BerryCharge.lean`. Hence the flux through a small sphere tends to `2πχ`: **the
chirality is the magnetic charge** of the node.

## Physical assumptions
Non-interacting electrons in a given two-band Bloch Hamiltonian `d₀(k) + d(k)·σ`. The function `d`
is an input.

## Main results
- `tendsto_sphereFlux_bandCurvature`

## Not covered
Nodes of higher charge, where `d'(q)` is singular.

## References
- M. V. Berry, *Quantal phase factors accompanying adiabatic changes*, Proc. R. Soc. Lond. A
  **392**, 45 (1984)
- N. P. Armitage, E. J. Mele, A. Vishwanath, *Weyl and Dirac semimetals in three-dimensional
  solids*, Rev. Mod. Phys. **90**, 015001 (2018)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.WeylSemimetals

open Matrix MeasureTheory Set Filter
open PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped Real Topology

variable {d : (Fin 3 → ℝ) → Fin 3 → ℝ}

/-! ### Small spheres around an arbitrary node -/

/-- **The flux through a small sphere around a Weyl point tends to `2πχ`.** -/
theorem tendsto_sphereFlux_bandCurvature (hd : ContDiff ℝ 1 d) {q : Fin 3 → ℝ}
    (hq : IsWeylPoint d q) :
    Tendsto (sphereFlux (bandCurvature d) q) (𝓝[>] 0) (𝓝 (2 * π * chirality d q)) := by
  set A : Matrix (Fin 3) (Fin 3) ℝ :=
    LinearMap.toMatrix' (fderiv ℝ d q : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) with hA
  have hAL : ∀ n, fderiv ℝ d q n = A *ᵥ n := fun n => by
    rw [hA, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe]
  have hdet : A.det = (fderiv ℝ d q).det := by
    rw [hA, LinearMap.det_toMatrix', ContinuousLinearMap.det]
  have hA0 : A.det ≠ 0 := hdet ▸ hq.det_ne_zero
  have hcol : ∀ j, partialDeriv j d q = fun a => A a j := fun j => by
    funext a
    rw [hA, LinearMap.toMatrix'_apply, partialDeriv, ContinuousLinearMap.coe_coe]
  -- the rescaled map `d(q + R n)/R` as a continuous function of `p = (R, n)`
  set m : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ :=
    fun p => ∫ t in (0 : ℝ)..1, fderiv ℝ d (q + (t * p.1) • p.2) p.2 with hm
  have hmc : Continuous m := continuous_integral_fderiv_segment hd q
  have hm0 : ∀ n, m (0, n) = A *ᵥ n := fun n => by simp [hm, hAL]
  have hmd : ∀ R n, d (q + R • n) = R • m (R, n) := fun R n => by
    rw [hm, smul_integral_fderiv_segment hd, hq.zero, sub_zero]
  -- the integrand of the flux, continuous also at `R = 0`
  set H : ℝ × (Fin 3 → ℝ) → ℝ := fun p => (∑ i, m p ⬝ᵥ crossProduct
      (partialDeriv (i + 1) d (q + p.1 • p.2)) (partialDeriv (i + 2) d (q + p.1 • p.2)) * p.2 i)
    / (2 * radius (m p) ^ 3) with hH
  set U : Set (ℝ × (Fin 3 → ℝ)) := {p | radius (m p) ≠ 0} with hU
  have hUo : IsOpen U := isOpen_ne.preimage (continuous_radius.comp hmc)
  have hHc : ContinuousOn H U := by
    have harg : Continuous fun p : ℝ × (Fin 3 → ℝ) => q + p.1 • p.2 := by fun_prop
    have hpc : ∀ j, Continuous fun p : ℝ × (Fin 3 → ℝ) => partialDeriv j d (q + p.1 • p.2) :=
      fun j => (continuous_partialDeriv hd).comp harg
    refine ContinuousOn.div (Continuous.continuousOn ?_)
      (((continuous_radius.comp hmc).pow 3).const_mul 2).continuousOn
      fun p hp => mul_ne_zero two_ne_zero (pow_ne_zero 3 hp)
    exact continuous_finsetSum _ fun i _ =>
      (hmc.dotProduct ((hpc _).crossProduct (hpc _))).mul
        ((continuous_apply i).comp continuous_snd)
  have hmem : ∀ n : Fin 3 → ℝ, n ⬝ᵥ n = 1 → ((0 : ℝ), n) ∈ U := fun n hn h0 => by
    rw [hm0, radius_eq_zero] at h0
    refine hA0 (exists_mulVec_eq_zero_iff.1 ⟨n, fun hn0 => ?_, h0⟩)
    rw [hn0, zero_dotProduct] at hn
    exact zero_ne_one hn
  -- its value at `R = 0`
  have hlim : ∫ n, H (0, n) ∂sphereMeasure 3 = 2 * π * chirality d q := by
    have h : ∀ᵐ n ∂sphereMeasure 3, H (0, n) = A.det / 2 * (radius (A *ᵥ n) ^ 3)⁻¹ := by
      filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
      simp only [hH, hm0, zero_smul, add_zero, hcol, mulVec_dotProduct_cross_col, mul_assoc,
        ← Finset.mul_sum]
      rw [show ∑ i, n i * n i = 1 from hn, mul_one]
      ring
    rw [integral_congr_ae h, integral_sphereMeasure_det_div_radius_mulVec_pow_three hA0,
      chirality, ← hdet]
  rw [← hlim]
  refine ((continuousAt_integral_sphereMeasure hUo hHc hmem).tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R (hR : 0 < R)
  rw [sphereFlux_eq_integral_sphereMeasure_center, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun n => ?_)
  simp only [hH, bandCurvature, dotProduct, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hmd, radius_smul, abs_of_pos hR]
  simp only [Pi.smul_apply, smul_eq_mul]
  simp only [← Finset.sum_div, mul_assoc, ← Finset.mul_sum]
  field_simp

end PhysicsMath.CondensedMatter.WeylSemimetals

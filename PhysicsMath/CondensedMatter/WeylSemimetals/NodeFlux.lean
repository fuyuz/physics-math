module

public import PhysicsMath.CondensedMatter.WeylSemimetals.BerryCharge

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

private theorem continuous_cross {X : Type*} [TopologicalSpace X] {f g : X → Fin 3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => crossProduct (f x) (g x) := by
  refine continuous_pi fun l => ?_
  fin_cases l <;> simp [cross_apply] <;> fun_prop

/-! ### Small spheres around an arbitrary node -/

/-- **The flux through a small sphere around a Weyl point tends to `2πχ`.** -/
theorem tendsto_sphereFlux_bandCurvature (hd : ContDiff ℝ 1 d) {q : Fin 3 → ℝ}
    (hq : IsWeylPoint d q) :
    Tendsto (sphereFlux (bandCurvature d) q) (𝓝[>] 0) (𝓝 (2 * π * chirality d q)) := by
  set L := fderiv ℝ d q with hL
  set A : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix' (L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    with hA
  have hAL : ∀ n, A *ᵥ n = L n := fun n => by
    rw [hA, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe]
  have hdet : A.det = L.det := by rw [hA, LinearMap.det_toMatrix', ContinuousLinearMap.det]
  have hA0 : A.det ≠ 0 := hdet ▸ hq.det_ne_zero
  set S : Set (Fin 3 → ℝ) := {n | n ⬝ᵥ n = 1} with hS
  have hSc : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const)
      ((Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 1)).subset fun n hn => ?_)
    rw [mem_closedBall_zero_iff]
    refine (norm_le_radius n).trans ?_
    rw [radius, radiusSq_eq_dotProduct, show n ⬝ᵥ n = 1 from hn, Real.sqrt_one]
  have hnorm : ∀ n ∈ S, ‖n‖ ≤ 1 := fun n hn => by
    refine (norm_le_radius n).trans ?_
    rw [radius, radiusSq_eq_dotProduct, show n ⬝ᵥ n = 1 from hn, Real.sqrt_one]
  -- `|A n|` is bounded below on the sphere
  obtain ⟨c, hc, hcS⟩ : ∃ c > 0, ∀ n ∈ S, c ≤ ‖L n‖ := by
    refine hSc.exists_forall_le' L.continuous.norm.continuousOn fun n hn => ?_
    refine norm_pos_iff.2 fun h0 => ?_
    have hn0 : n ≠ 0 := fun h => by
      rw [h] at hn
      simp [hS] at hn
    exact hA0 (exists_mulVec_eq_zero_iff.1 ⟨n, hn0, by rw [hAL]; exact h0⟩)
  -- the rescaled map `d(q + R n)/R`
  set m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ := fun R n => R⁻¹ • d (q + R • n) with hm
  have hlim : ∀ n, Tendsto (fun R => m R n) (𝓝[>] 0) (𝓝 (L n)) := by
    intro n
    have h1 : HasDerivAt (fun t : ℝ => d (q + t • n)) (L n) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => q + t • n) n 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const n).const_add q).congr_deriv (one_smul _ _)
      exact (hd.differentiable one_ne_zero q).hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)
    have h3 := h1.tendsto_slope_zero_right
    simpa only [zero_add, zero_smul, add_zero, hq.zero, sub_zero] using h3
  have hbelow : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ n ∈ S, c / 2 ≤ ‖m R n‖ := by
    have h := (hd.differentiable one_ne_zero q).hasFDerivAt.isLittleO
    rw [Asymptotics.isLittleO_iff] at h
    have h' := h (half_pos hc)
    rw [Metric.eventually_nhds_iff] at h'
    obtain ⟨δ, hδ, h'⟩ := h'
    filter_upwards [Ioo_mem_nhdsGT hδ] with R hR n hn
    have hRn : dist (q + R • n) q < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.1.le]
      exact (mul_le_of_le_one_right hR.1.le (hnorm n hn)).trans_lt hR.2
    have h1 := h' hRn
    rw [hq.zero, sub_zero, add_sub_cancel_left, ← hL, map_smul, norm_smul,
      Real.norm_of_nonneg hR.1.le] at h1
    have h2 : ‖m R n - L n‖ ≤ c / 2 := by
      have e : m R n - L n = R⁻¹ • (d (q + R • n) - R • L n) := by
        rw [hm, smul_sub, inv_smul_smul₀ hR.1.ne']
      rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hR.1.le, inv_mul_le_iff₀ hR.1]
      refine h1.trans ?_
      have := mul_le_mul_of_nonneg_left (hnorm n hn) (mul_nonneg (half_pos hc).le hR.1.le)
      linear_combination this
    have h3 := norm_sub_norm_le (L n) (m R n)
    rw [norm_sub_rev] at h3
    linarith [hcS n hn]
  -- the integrand in terms of `m`
  set N : ℝ → (Fin 3 → ℝ) → ℝ := fun R n => ∑ i, m R n ⬝ᵥ crossProduct
    (partialDeriv (i + 1) d (q + R • n)) (partialDeriv (i + 2) d (q + R • n)) * n i with hN
  have hint : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ n ∈ S,
      R ^ 2 * (bandCurvature d (q + R • n) ⬝ᵥ n) = N R n / (2 * radius (m R n) ^ 3) := by
    filter_upwards [self_mem_nhdsWithin] with R (hR : 0 < R) n _
    have e : d (q + R • n) = R • m R n := by rw [hm, smul_inv_smul₀ hR.ne']
    rw [hN]
    simp only [bandCurvature, dotProduct, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e, radius_smul, abs_of_pos hR]
    simp only [Pi.smul_apply, smul_eq_mul]
    simp only [← Finset.sum_div, mul_assoc, ← Finset.mul_sum]
    field_simp
  have hpc : ∀ j, Continuous fun x => partialDeriv j d x := fun j => continuous_partialDeriv hd
  have hcross : ∀ i : Fin 3, ∀ n : Fin 3 → ℝ, Tendsto (fun R : ℝ => crossProduct
      (partialDeriv (i + 1) d (q + R • n)) (partialDeriv (i + 2) d (q + R • n))) (𝓝[>] 0)
      (𝓝 (crossProduct (partialDeriv (i + 1) d q) (partialDeriv (i + 2) d q))) := by
    intro i n
    have harg : Continuous fun R : ℝ => q + R • n := by fun_prop
    have h := ((continuous_cross ((hpc (i + 1)).comp harg)
      ((hpc (i + 2)).comp harg)).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [Function.comp_apply, zero_smul, add_zero] at h
    exact h
  have hmrad : ∀ n ∈ S, radius (L n) ≠ 0 := fun n hn h0 => by
    have h1 := hcS n hn
    rw [radius_eq_zero.1 h0, norm_zero] at h1
    exact absurd h1 (not_le.2 hc)
  have hlimint : ∀ n ∈ S, Tendsto (fun R => N R n / (2 * radius (m R n) ^ 3)) (𝓝[>] 0)
      (𝓝 (A.det / 2 * (radius (A *ᵥ n) ^ 3)⁻¹)) := by
    intro n hn
    have hcol : ∀ j, partialDeriv j d q = fun a => A a j := fun j => by
      funext a
      rw [hA, LinearMap.toMatrix'_apply, partialDeriv, ← hL, ContinuousLinearMap.coe_coe]
    have hval : ∑ i, L n ⬝ᵥ crossProduct (partialDeriv (i + 1) d q) (partialDeriv (i + 2) d q)
        * n i = A.det := by
      have key : ∀ i, (A *ᵥ n) ⬝ᵥ crossProduct (fun a => A a (i + 1)) (fun a => A a (i + 2))
          = A.det * n i := by
        intro i
        rw [det_fin_three]
        simp only [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, cons_val_zero,
          cons_val_one, cons_val]
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, zero_add] <;> ring
      simp only [hcol, ← hAL, key, mul_assoc, ← Finset.mul_sum]
      rw [show ∑ i, n i * n i = 1 from hn, mul_one]
    have h1 : Tendsto (fun R => N R n) (𝓝[>] 0) (𝓝 A.det) := by
      rw [← hval]
      refine tendsto_finsetSum _ fun i _ => Tendsto.mul_const _ ?_
      exact tendsto_finsetSum _ fun a _ =>
        (tendsto_pi_nhds.1 (hlim n) a).mul (tendsto_pi_nhds.1 (hcross i n) a)
    have h2 : Tendsto (fun R => 2 * radius (m R n) ^ 3) (𝓝[>] 0)
        (𝓝 (2 * radius (L n) ^ 3)) :=
      (((continuous_radius.tendsto _).comp (hlim n)).pow 3).const_mul 2
    have h3 := h1.div h2 (mul_ne_zero two_ne_zero (pow_ne_zero 3 (hmrad n hn)))
    rw [hAL]
    convert h3 using 2
    ring
  -- a uniform bound
  obtain ⟨C, hC⟩ : ∃ C, ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ n ∈ S,
      ‖N R n / (2 * radius (m R n) ^ 3)‖ ≤ C := by
    set F : ℝ × (Fin 3 → ℝ) → ℝ := fun p => ∑ i, ∑ a,
      ‖crossProduct (partialDeriv (i + 1) d (q + p.1 • p.2))
        (partialDeriv (i + 2) d (q + p.1 • p.2)) a‖ with hF
    have hFc : Continuous F := by
      have harg : Continuous fun p : ℝ × (Fin 3 → ℝ) => q + p.1 • p.2 := by fun_prop
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => ?_
      exact ((continuous_apply a).comp
        (continuous_cross ((hpc (i + 1)).comp harg) ((hpc (i + 2)).comp harg))).norm
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod hSc).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1 ×ˢ S) hFc.continuousOn
    obtain ⟨M, hM⟩ : ∃ M, ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ n ∈ S, ‖m R n‖ ≤ M := by
      have h := (hd.differentiable one_ne_zero q).hasFDerivAt.isLittleO
      rw [Asymptotics.isLittleO_iff] at h
      have h' := h one_pos
      rw [Metric.eventually_nhds_iff] at h'
      obtain ⟨δ, hδ, h'⟩ := h'
      refine ⟨‖L‖ + 1, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hδ] with R hR n hn
      have hRn : dist (q + R • n) q < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.1.le]
        exact (mul_le_of_le_one_right hR.1.le (hnorm n hn)).trans_lt hR.2
      have h1 := h' hRn
      rw [hq.zero, sub_zero, add_sub_cancel_left, ← hL, one_mul] at h1
      have h2 := norm_le_norm_add_norm_sub' (d (q + R • n)) (L (R • n))
      have h3 : ‖L (R • n)‖ ≤ ‖L‖ * ‖R • n‖ := L.le_opNorm _
      have h4 : ‖R • n‖ ≤ R := by
        rw [norm_smul, Real.norm_of_nonneg hR.1.le]
        exact mul_le_of_le_one_right hR.1.le (hnorm n hn)
      have h5 : ‖d (q + R • n)‖ ≤ (‖L‖ + 1) * R := by
        have h6 := mul_le_mul_of_nonneg_left h4 (norm_nonneg L)
        linear_combination h2 + h3 + h6 + h1 + h4
      rw [hm, norm_smul, norm_inv, Real.norm_of_nonneg hR.1.le, inv_mul_le_iff₀ hR.1, mul_comm]
      exact h5
    refine ⟨M * B / (2 * (c / 2) ^ 3), ?_⟩
    filter_upwards [hbelow, hM, Ioo_mem_nhdsGT one_pos] with R hRb hRM hR1 n hn
    have hr : c / 2 ≤ radius (m R n) := (hRb n hn).trans (norm_le_radius _)
    have hr0 : 0 < radius (m R n) := (half_pos hc).trans_le hr
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hRM n hn)
    have hNb : ‖N R n‖ ≤ M * B := by
      have h1 : ‖N R n‖ ≤ M * F (R, n) := by
        rw [hN, hF, Finset.mul_sum]
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [norm_mul, dotProduct, Finset.mul_sum]
        refine (mul_le_of_le_one_right (norm_nonneg _)
          ((norm_le_pi_norm n i).trans (hnorm n hn))).trans
          (norm_sum_le_of_le _ fun a _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ a).trans (hRM n hn)) (norm_nonneg _)
      have h2 := hB (R, n) ⟨⟨hR1.1.le, hR1.2.le⟩, hn⟩
      exact h1.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) hM0)
    rw [norm_div, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * radius (m R n) ^ 3)]
    refine div_le_div₀ (mul_nonneg hM0 ((norm_nonneg _).trans (hB (1, n)
      ⟨⟨zero_le_one, le_rfl⟩, hn⟩))) hNb (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hc).le hr 3) zero_le_two
  -- dominated convergence
  have hmeas : ∀ᶠ R in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun n => N R n / (2 * radius (m R n) ^ 3)) (sphereMeasure 3) := by
    refine .of_forall fun R => ?_
    have harg : Continuous fun n : Fin 3 → ℝ => q + R • n := by fun_prop
    have hmc : Continuous (m R) := (hd.continuous.comp harg).const_smul R⁻¹
    have hNc : Continuous (N R) := by
      refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ (continuous_apply i)
      refine continuous_finsetSum _ fun a _ => ((continuous_apply a).comp hmc).mul ?_
      exact (continuous_apply a).comp
        (continuous_cross ((hpc (i + 1)).comp harg) ((hpc (i + 2)).comp harg))
    exact (hNc.measurable.div
      (((continuous_radius.comp hmc).pow 3).const_mul 2).measurable).aestronglyMeasurable
  have hae := ae_dotProduct_self_eq_one (d := 3)
  have hDC : Tendsto (fun R => ∫ n, N R n / (2 * radius (m R n) ^ 3) ∂sphereMeasure 3) (𝓝[>] 0)
      (𝓝 (∫ n, A.det / 2 * (radius (A *ᵥ n) ^ 3)⁻¹ ∂sphereMeasure 3)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) hmeas ?_
      (integrable_const C) (hae.mono fun n hn => hlimint n hn)
    filter_upwards [hC] with R hR
    exact hae.mono fun n hn => hR n hn
  have hval : ∫ n, A.det / 2 * (radius (A *ᵥ n) ^ 3)⁻¹ ∂sphereMeasure 3
      = 2 * π * chirality d q := by
    rw [integral_const_mul, integral_sphereMeasure_inv_radius_mulVec_pow_three hA0, chirality,
      ← hL, ← hdet]
    have h1 : A.det = ((SignType.sign A.det : SignType) : ℝ) * |A.det| := (sign_mul_abs _).symm
    have h2 : |A.det| ≠ 0 := abs_ne_zero.2 hA0
    conv_lhs => enter [1, 1]; rw [h1]
    field_simp
    ring
  rw [← hval]
  refine hDC.congr' ?_
  filter_upwards [hint] with R hR
  rw [sphereFlux_eq_integral]
  exact integral_congr_ae (hae.mono fun n hn => (hR n hn).symm)

end PhysicsMath.CondensedMatter.WeylSemimetals

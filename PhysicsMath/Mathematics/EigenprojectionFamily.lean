module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import PhysicsMath.Mathematics.ReducedResolvent
public import PhysicsMath.Mathematics.SpectralProjection

/-!
# Eigenvalues separated by a gap, and their eigenprojections

Let `K s` be a twice continuously differentiable family of self-adjoint operators on a
finite-dimensional space and `E s` a continuous function such that all eigenvalues of `K s` other
than `E s` have at least the distance `g > 0` from `E s`. Then the orthogonal projection onto the
eigenvectors with the eigenvalue `E s` is twice continuously differentiable: near `s₀` it is the
integral `(2πi)⁻¹ ∮ (z - K s)⁻¹ dz` over the circle of radius `g / 2` around `E s₀` (F. Riesz).
If `E s` is an eigenvalue for every `s`, then `E` is twice continuously differentiable as well.
Pure mathematics; no physical assumption is used.

## Main results
- `contDiff_starProjection_eigenspace`: the eigenprojection is `C²`
- `contDiff_eigenvalue_of_gap`: the eigenvalue is `C²`
- `isGappedProjection_eigenspace`: the eigenprojection satisfies `IsGappedProjection`

## References
- T. Kato, *On the adiabatic theorem of quantum mechanics*, J. Phys. Soc. Jpn. **5**, 435 (1950)
-/

@[expose] public section

open scoped InnerProductSpace ContDiff Topology Real
open Module.End Metric Set Filter

namespace PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]

/-- The eigenprojection of a self-adjoint operator satisfies the gap condition if all other
eigenvalues have the distance `g` from `e`. -/
theorem isGappedProjection_eigenspace {K : H →L[ℂ] H} (hK : IsSelfAdjoint K)
    {e g : ℝ} (hg : 0 < g)
    (hgap : ∀ μ : ℝ, HasEigenvalue (K : H →ₗ[ℂ] H) μ → μ ≠ e → g ≤ |μ - e|) :
    IsGappedProjection K (eigenspace (K : H →ₗ[ℂ] H) e).starProjection e g where
  selfAdjoint := hK
  proj := isStarProjection_starProjection
  eigen := ContinuousLinearMap.ext fun x => by
    have := mem_eigenspace_iff.mp
      ((eigenspace (K : H →ₗ[ℂ] H) e).starProjection_apply_mem x)
    simpa using this
  gap_pos := hg
  gap x hx := by
    have hT : (K : H →ₗ[ℂ] H).IsSymmetric := hK.isSymmetric
    set b := hT.eigenvectorBasis rfl with hb
    set l := hT.eigenvalues rfl with hl
    have hKb : ∀ i, K (b i) = (l i : ℂ) • b i := fun i => hT.apply_eigenvectorBasis rfl i
    have hcoeff : ∀ i, ⟪b i, K x - (e : ℂ) • x⟫_ℂ = ((l i - e : ℝ) : ℂ) * ⟪b i, x⟫_ℂ := by
      intro i
      have h1 : ⟪b i, K x⟫_ℂ = ⟪K (b i), x⟫_ℂ := (hT (b i) x).symm
      rw [inner_sub_right, inner_smul_right, h1, hKb, inner_smul_left, Complex.conj_ofReal,
        Complex.ofReal_sub, sub_mul]
    have hterm : ∀ i, g ^ 2 * ‖⟪b i, x⟫_ℂ‖ ^ 2 ≤ ‖⟪b i, K x - (e : ℂ) • x⟫_ℂ‖ ^ 2 := by
      intro i
      rw [hcoeff, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      by_cases hi : l i = e
      · have hmem : b i ∈ eigenspace (K : H →ₗ[ℂ] H) e :=
          mem_eigenspace_iff.mpr (by rw [← hi]; exact hKb i)
        have h0 : ⟪b i, x⟫_ℂ = 0 :=
          Submodule.inner_right_of_mem_orthogonal hmem
            (Submodule.starProjection_apply_eq_zero_iff _ |>.mp hx) |>.symm ▸ rfl
        simp [h0]
      · have := hgap (l i) (hT.hasEigenvalue_eigenvalues rfl i) hi
        gcongr
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [mul_pow, ← b.sum_sq_norm_inner_right x, ← b.sum_sq_norm_inner_right (K x - (e : ℂ) • x),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hterm i

/-- The integral `(2πi)⁻¹ ∮ (z - A)⁻¹ dz` over a circle that encloses the eigenvalue `e` of the
self-adjoint operator `A` and no other one is the eigenprojection. -/
private theorem circleIntegral_resolvent_eq {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) {c e R : ℝ} (hR : 0 < R) (he : |e - c| < R)
    (hout : ∀ μ : ℝ, HasEigenvalue (A : H →ₗ[ℂ] H) μ → μ ≠ e → R < |μ - c|) :
    (2 * π * Complex.I)⁻¹ •
        (∫ θ in (0 : ℝ)..2 * π, deriv (circleMap c R) θ
          • Ring.inverse (circleMap c R θ • (1 : H →L[ℂ] H) - A))
      = (eigenspace (A : H →ₗ[ℂ] H) e).starProjection := by
  have hT : (A : H →ₗ[ℂ] H).IsSymmetric := hA.isSymmetric
  have hdist : ∀ μ : ℝ, dist (μ : ℂ) c = |μ - c| := fun μ => by
    rw [Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq]
  have hsphere : ∀ μ : ℝ, HasEigenvalue (A : H →ₗ[ℂ] H) μ → ∀ z ∈ sphere (c : ℂ) R,
      z ≠ μ := by
    rintro μ hμ z hz rfl
    rw [mem_sphere, hdist] at hz
    by_cases h : μ = e
    · exact he.ne (h ▸ hz)
    · exact (hout μ hμ h).ne' hz
  set b := hT.eigenvectorBasis rfl with hb
  set l := hT.eigenvalues rfl with hl
  have hAb : ∀ i, A (b i) = (l i : ℂ) • b i := fun i => hT.apply_eigenvectorBasis rfl i
  have hev : ∀ i, HasEigenvalue (A : H →ₗ[ℂ] H) (l i) := fun i =>
    hT.hasEigenvalue_eigenvalues rfl i
  have hunit : ∀ z ∈ sphere (c : ℂ) R, IsUnit (z • (1 : H →L[ℂ] H) - A) := by
    intro z hz
    have hinj : Function.Injective (z • (1 : H →L[ℂ] H) - A : H →L[ℂ] H) := by
      refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
      by_contra h0
      rw [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at hx
      have hz' : HasEigenvalue (A : H →ₗ[ℂ] H) z :=
        hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hx.symm, h0⟩
      have hre : (z.re : ℂ) = z := Complex.conj_eq_iff_re.mp (hT.conj_eigenvalue_eq_self hz')
      exact hsphere z.re (hre.symm ▸ hz') z hz hre.symm
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    exact ⟨hinj, LinearMap.surjective_of_injective (f := ((z • (1 : H →L[ℂ] H) - A : H →L[ℂ] H) :
      H →ₗ[ℂ] H)) hinj⟩
  have hres : ∀ i, ∀ z ∈ sphere (c : ℂ) R,
      Ring.inverse (z • (1 : H →L[ℂ] H) - A) (b i) = (z - l i)⁻¹ • b i := by
    intro i z hz
    have h1 : (z • (1 : H →L[ℂ] H) - A) (b i) = (z - l i) • b i := by
      rw [sub_apply, smul_apply, one_apply_eq_self, hAb, sub_smul]
    have h2 : (z - l i) ≠ 0 := sub_ne_zero.mpr (hsphere _ (hev i) z hz)
    have h3 := DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hunit z hz)) (b i)
    rw [mul_apply_eq_comp, h1, map_smul, one_apply_eq_self] at h3
    conv_rhs => rw [← h3]
    rw [inv_smul_smul₀ h2]
  have hd : Continuous fun θ => deriv (circleMap c R) θ := by
    simp only [deriv_circleMap]
    exact (continuous_circleMap _ _).mul continuous_const
  have hi : Continuous fun θ => Ring.inverse (circleMap c R θ • (1 : H →L[ℂ] H) - A) := by
    refine continuous_iff_continuousAt.mpr fun θ => ?_
    obtain ⟨u, hu⟩ := hunit _ (circleMap_mem_sphere (c : ℂ) hR.le θ)
    have h1 : ContinuousAt Ring.inverse (circleMap c R θ • (1 : H →L[ℂ] H) - A) := by
      rw [← hu]
      exact NormedRing.inverse_continuousAt u
    exact h1.comp (f := fun θ => circleMap c R θ • (1 : H →L[ℂ] H) - A)
      (((continuous_circleMap _ _).smul continuous_const).sub continuous_const).continuousAt
  have hcont : Continuous fun θ => deriv (circleMap c R) θ
      • Ring.inverse (circleMap c R θ • (1 : H →L[ℂ] H) - A) := hd.smul hi
  refine ContinuousLinearMap.coe_inj.mp (b.toBasis.ext fun i => ?_)
  rw [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    smul_apply, ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable _ _)]
  have hint : (∫ θ in (0 : ℝ)..2 * π, (deriv (circleMap c R) θ
        • Ring.inverse (circleMap c R θ • (1 : H →L[ℂ] H) - A)) (b i))
      = (∮ z in C(c, R), (z - l i)⁻¹) • b i := by
    rw [← circleIntegral.integral_smul_const, circleIntegral]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [smul_apply]
    rw [hres i _ (circleMap_mem_sphere (c : ℂ) hR.le θ)]
  rw [hint]
  by_cases hi : l i = e
  · have hmem : b i ∈ eigenspace (A : H →ₗ[ℂ] H) e :=
      mem_eigenspace_iff.mpr (by rw [← hi]; exact hAb i)
    have hball : ((l i : ℝ) : ℂ) ∈ ball (c : ℂ) R := by rwa [mem_ball, hdist, hi]
    rw [circleIntegral.integral_sub_inv_of_mem_ball hball, smul_smul,
      inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul,
      Submodule.starProjection_eq_self_iff.mpr hmem]
  · have h0 : (∮ z in C(c, R), (z - l i)⁻¹) = 0 := by
      have hfar : R < dist (l i : ℂ) c := by
        rw [hdist]
        exact hout _ (hev i) hi
      have hne : ∀ z ∈ closedBall (c : ℂ) R, z - l i ≠ 0 := by
        intro z hz h
        rw [sub_eq_zero] at h
        exact (not_le.mpr hfar) (h ▸ hz)
      refine DiffContOnCl.circleIntegral_eq_zero hR.le ?_
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ hR.ne']
      exact (differentiableOn_id.sub_const _).inv hne
    have horth : b i ∈ (eigenspace (A : H →ₗ[ℂ] H) e)ᗮ := by
      refine (Submodule.mem_orthogonal _ _).mpr fun x hx => ?_
      exact hT.orthogonalFamily_eigenspaces (i := (e : ℂ)) (j := (l i : ℂ))
        (fun h => hi (by exact_mod_cast h.symm)) ⟨x, hx⟩
        ⟨b i, mem_eigenspace_iff.mpr (hAb i)⟩
    rw [h0, zero_smul, smul_zero, (Submodule.starProjection_apply_eq_zero_iff _).mpr horth]

variable {K : ℝ → H →L[ℂ] H} {E : ℝ → ℝ} {g : ℝ}

/-- **The eigenprojection of an eigenvalue separated by a gap is twice continuously
differentiable.** -/
theorem contDiff_starProjection_eigenspace (hsa : ∀ s, IsSelfAdjoint (K s))
    (hK : ContDiff ℝ 2 K) (hE : Continuous E) (hg : 0 < g)
    (hgap : ∀ s, ∀ μ : ℝ, HasEigenvalue (K s : H →ₗ[ℂ] H) μ → μ ≠ E s → g ≤ |μ - E s|) :
    ContDiff ℝ 2 fun s => (eigenspace (K s : H →ₗ[ℂ] H) (E s)).starProjection := by
  refine contDiff_iff_contDiffAt.mpr fun s₀ => ?_
  set c := E s₀ with hc
  set R := g / 2 with hRdef
  have hR : 0 < R := half_pos hg
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hE.continuousAt (x := s₀)) (g / 4)
    (by positivity)
  have hout : ∀ s ∈ ball s₀ δ, |E s - c| < R ∧
      ∀ μ : ℝ, HasEigenvalue (K s : H →ₗ[ℂ] H) μ → μ ≠ E s → R < |μ - c| := by
    intro s hs
    have h1 : |E s - c| < g / 4 := by
      simpa [Real.dist_eq] using hclose (mem_ball.mp hs)
    refine ⟨h1.trans (by rw [hRdef]; linarith), fun μ hμ hne => ?_⟩
    have h2 := hgap s μ hμ hne
    have h3 := abs_sub_le μ c (E s)
    rw [abs_sub_comm c] at h3
    rw [hRdef]
    linarith
  set f : (ℝ × ℝ) × ℝ → H →L[ℂ] H := fun z => deriv (circleMap c R) z.2
    • Ring.inverse (circleMap c R z.2 • (1 : H →L[ℂ] H) - K z.1.1) with hf
  set U : Set (ℝ × ℝ) := ball s₀ δ ×ˢ univ with hU
  have hUo : IsOpen U := isOpen_ball.prod isOpen_univ
  have hfC : ContDiffOn ℝ (2 : ℕ) f (U ×ˢ univ) := by
    intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    have hz1 : z.1.1 ∈ ball s₀ δ := hz.1.1
    have hmap : ContDiff ℝ 2 fun z : (ℝ × ℝ) × ℝ => circleMap c R z.2 :=
      (contDiff_circleMap _ _).comp contDiff_snd
    have hderiv : ContDiff ℝ 2 fun z : (ℝ × ℝ) × ℝ => deriv (circleMap c R) z.2 := by
      simp only [deriv_circleMap]
      exact ((contDiff_circleMap _ _).comp contDiff_snd).mul contDiff_const
    have hM : ContDiff ℝ 2 fun z : (ℝ × ℝ) × ℝ =>
        circleMap c R z.2 • (1 : H →L[ℂ] H) - K z.1.1 :=
      (hmap.smul contDiff_const).sub (hK.comp (contDiff_fst.comp contDiff_fst))
    have hunit : IsUnit (circleMap c R z.2 • (1 : H →L[ℂ] H) - K z.1.1) := by
      have hne : ∀ μ : ℝ, HasEigenvalue (K z.1.1 : H →ₗ[ℂ] H) μ → circleMap c R z.2 ≠ μ := by
        intro μ hμ h
        have h1 := circleMap_mem_sphere (c : ℂ) hR.le z.2
        rw [h, mem_sphere, Complex.dist_of_im_eq (by simp), Complex.ofReal_re,
          Complex.ofReal_re, Real.dist_eq] at h1
        by_cases hμe : μ = E z.1.1
        · exact (hout _ hz1).1.ne (hμe ▸ h1)
        · exact ((hout _ hz1).2 μ hμ hμe).ne' h1
      have hT : (K z.1.1 : H →ₗ[ℂ] H).IsSymmetric := (hsa _).isSymmetric
      have hinj : Function.Injective
          (circleMap c R z.2 • (1 : H →L[ℂ] H) - K z.1.1 : H →L[ℂ] H) := by
        refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
        by_contra h0
        rw [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at hx
        have hz' : HasEigenvalue (K z.1.1 : H →ₗ[ℂ] H) (circleMap c R z.2) :=
          hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hx.symm, h0⟩
        have hre : ((circleMap c R z.2).re : ℂ) = circleMap c R z.2 :=
          Complex.conj_eq_iff_re.mp (hT.conj_eigenvalue_eq_self hz')
        exact hne _ (hre.symm ▸ hz') hre.symm
      rw [ContinuousLinearMap.isUnit_iff_bijective]
      exact ⟨hinj, LinearMap.surjective_of_injective
        (f := ((circleMap c R z.2 • (1 : H →L[ℂ] H) - K z.1.1 : H →L[ℂ] H) : H →ₗ[ℂ] H)) hinj⟩
    obtain ⟨u, hu⟩ := hunit
    have hinv : ContDiffAt ℝ 2 Ring.inverse
        (circleMap c R z.2 • (1 : H →L[ℂ] H) - K z.1.1) := by
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    exact hderiv.contDiffAt.smul
      (hinv.comp (f := fun z : (ℝ × ℝ) × ℝ => circleMap c R z.2 • (1 : H →L[ℂ] H) - K z.1.1)
        z hM.contDiffAt)
  have hF := contDiffOn_intervalIntegral hUo 0 (2 * π) 2 hfC
  have hF' : ContDiffAt ℝ 2 (fun s : ℝ => (2 * π * Complex.I)⁻¹ •
      ∫ θ in (0 : ℝ)..2 * π, f ((s, 0), θ)) s₀ := by
    have h1 : ContDiffAt ℝ 2 (fun k : ℝ × ℝ => ∫ θ in (0 : ℝ)..2 * π, f (k, θ)) (s₀, 0) :=
      hF.contDiffAt (hUo.mem_nhds ⟨mem_ball_self hδ, mem_univ _⟩)
    exact (h1.comp (f := fun s : ℝ => (s, (0 : ℝ))) s₀
      (contDiffAt_id.prodMk contDiffAt_const)).const_smul ((2 * π * Complex.I)⁻¹)
  refine hF'.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds s₀ hδ] with s hs
  exact (circleIntegral_resolvent_eq (hsa s) hR (hout s hs).1 (hout s hs).2).symm

/-- **An eigenvalue separated by a gap is twice continuously differentiable.** -/
theorem contDiff_eigenvalue_of_gap (hsa : ∀ s, IsSelfAdjoint (K s))
    (hK : ContDiff ℝ 2 K) (hE : Continuous E) (hg : 0 < g)
    (hev : ∀ s, HasEigenvalue (K s : H →ₗ[ℂ] H) (E s))
    (hgap : ∀ s, ∀ μ : ℝ, HasEigenvalue (K s : H →ₗ[ℂ] H) μ → μ ≠ E s → g ≤ |μ - E s|) :
    ContDiff ℝ 2 E := by
  refine contDiff_iff_contDiffAt.mpr fun s₀ => ?_
  have hP := contDiff_starProjection_eigenspace hsa hK hE hg hgap
  obtain ⟨x, hx⟩ := (hev s₀).exists_hasEigenvector
  set v : ℝ → H := fun s => (eigenspace (K s : H →ₗ[ℂ] H) (E s)).starProjection x with hv
  have hv2 : ContDiff ℝ 2 v :=
    (ContinuousLinearMap.apply ℂ H x |>.restrictScalars ℝ).contDiff.comp hP
  have hv0 : v s₀ ≠ 0 := by
    rw [hv]
    simp only
    rw [Submodule.starProjection_eq_self_iff.mpr hx.1]
    exact hx.2
  have hKv : ContDiff ℝ 2 fun s => K s (v s) :=
    ((ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ).contDiff.comp hK).clm_apply hv2
  have hq : ContDiffAt ℝ 2 (fun s => (⟪v s, K s (v s)⟫_ℂ).re / ‖v s‖ ^ 2) s₀ :=
    (Complex.reCLM.contDiff.comp (hv2.inner ℂ hKv)).contDiffAt.div (hv2.norm_sq ℂ).contDiffAt
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hv0))
  refine hq.congr_of_eventuallyEq ?_
  filter_upwards [hv2.continuous.continuousAt.eventually_ne hv0] with s hs
  have hmem : K s (v s) = (E s : ℂ) • v s :=
    mem_eigenspace_iff.mp ((eigenspace (K s : H →ₗ[ℂ] H) (E s)).starProjection_apply_mem x)
  have hre : (⟪v s, K s (v s)⟫_ℂ).re = E s * ‖v s‖ ^ 2 := by
    rw [hmem, inner_smul_right, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
      inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [hre, mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hs))]

end PhysicsMath.Mathematics

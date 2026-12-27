module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Mathematics.IntegrationByParts
public import PhysicsMath.Mathematics.PseudoRiemannian.Ricci
public import PhysicsMath.Mathematics.PseudoRiemannian.Variation.Family

/-!
# The volume density and the divergence of a vector field

The density `√|det g|` of the volume element and the identity
`√|det g| ∇_a V^a = ∂_a (√|det g| V^a)`. Pure geometry; no physical assumption is used.

## Main definitions
- `ChartMetric.volumeDensity`: `√|det g|`
- `ChartMetric.divergenceVec`: `∇_a V^a`

## Main results
- `partialDeriv_volumeDensity`: `∂_c √|det g| = √|det g| Γ^a_{ac}`
- `volumeDensity_mul_divergenceVec`: `√|det g| ∇_a V^a = ∂_a (√|det g| V^a)`
- `integral_volumeDensity_mul_divergenceVec`: the integral of the divergence of a vector field with
  compact support inside the chart vanishes

## Not covered
Boundary terms: the vector field has to vanish near the boundary of the chart.

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §86
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter MeasureTheory

namespace PhysicsMath.Mathematics.PseudoRiemannian

/-- `d√|det M| = ½ √|det M| tr(M⁻¹ dM)` for an invertible matrix. -/
theorem hasDerivAt_sqrt_abs_det {p : ℕ} {t : ℝ} {M : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {M' : Matrix (Fin p) (Fin p) ℝ} (hM : HasEntryDerivAt M M' t) (h : (M t).det ≠ 0) :
    HasDerivAt (fun s => √|(M s).det|) (√|(M t).det| / 2 * ((M t)⁻¹ * M').trace) t := by
  have habs : |(M t).det| ≠ 0 := abs_ne_zero.2 h
  have hd : HasDerivAt (fun s => |(M s).det|)
      (((SignType.sign (M t).det : SignType) : ℝ) * ((M t).det * ((M t)⁻¹ * M').trace)) t :=
    HasDerivAt.comp (h₂ := fun y : ℝ => |y|) t (hasDerivAt_abs h) (hasDerivAt_det hM h)
  refine (hd.sqrt habs).congr_deriv ?_
  have hs : √|(M t).det| ≠ 0 := Real.sqrt_ne_zero'.2 (abs_pos.2 h)
  have hsq : √|(M t).det| ^ 2 = |(M t).det| := Real.sq_sqrt (abs_nonneg _)
  have hsign : ((SignType.sign (M t).det : SignType) : ℝ) * (M t).det = |(M t).det| :=
    sign_mul_self _
  rw [← mul_assoc, hsign]
  field_simp
  rw [hsq]
  ring

namespace ChartMetric

variable {n : ℕ} (g : ChartMetric n) {x : Fin n → ℝ}

/-- The density `√|det g|` of the volume element `√|det g| d^n x`. -/
noncomputable def volumeDensity (x : Fin n → ℝ) : ℝ := √|(g.toFun x).det|

theorem volumeDensity_pos (hx : x ∈ g.domain) : 0 < g.volumeDensity x :=
  Real.sqrt_pos.2 (abs_pos.2 (g.det_ne_zero x hx))

theorem smooth_volumeDensity (hx : x ∈ g.domain) : ContDiffAt ℝ ∞ g.volumeDensity x := by
  have h := g.det_ne_zero x hx
  exact ((contDiffAt_det (g.smooth x hx)).abs h).sqrt (abs_ne_zero.2 h)

/-- `∂_c √|det g| = √|det g| Γ^a_{ca}`. -/
theorem partialDeriv_volumeDensity (hx : x ∈ g.domain) (c : Fin n) :
    partialDeriv c g.volumeDensity x = g.volumeDensity x * (g.christoffel x c).trace := by
  set l : ℝ → Fin n → ℝ := fun t => x + t • Pi.single c 1
  have hl : HasDerivAt l (Pi.single c 1) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single c (1 : ℝ))).const_add x
    rw [one_smul] at h
    exact h
  have hl0 : l 0 = x := by simp [l]
  have hline : ∀ f : (Fin n → ℝ) → ℝ, DifferentiableAt ℝ f x →
      HasDerivAt (fun t => f (l t)) (partialDeriv c f x) 0 := fun f hf =>
    HasFDerivAt.comp_hasDerivAt 0 (hl0.symm ▸ hf.hasFDerivAt) hl
  have hM : HasEntryDerivAt (fun t => g.toFun (l t)) (matrixDeriv c g.toFun x) 0 := fun a b =>
    hline _ (differentiableAt_of_smooth (g.smooth x hx a b))
  have h := hasDerivAt_sqrt_abs_det hM (by rw [hl0]; exact g.det_ne_zero x hx)
  have h' := hline g.volumeDensity
    ((g.smooth_volumeDensity hx).differentiableAt (by simp))
  have htr : ((g.toFun x)⁻¹ * matrixDeriv c g.toFun x).trace
      = 2 * (g.christoffel x c).trace := by
    rw [g.matrixDeriv_metric hx, Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc
      (g.toFun x)⁻¹ (g.toFun x), Matrix.nonsing_inv_mul _ (g.det_ne_zero x hx).isUnit,
      Matrix.one_mul, Matrix.trace_mul_comm, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (g.det_ne_zero x hx).isUnit, Matrix.mul_one,
      Matrix.trace_transpose, two_mul]
  rw [h'.unique h, hl0, htr, volumeDensity]
  ring

/-- The **divergence** `∇_a V^a` of a vector field. -/
noncomputable def divergenceVec (V : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ a, g.covDerivVec V x a a

/-- `√|det g| ∇_a V^a = ∂_a (√|det g| V^a)`. -/
theorem volumeDensity_mul_divergenceVec {V : (Fin n → ℝ) → Fin n → ℝ} (hx : x ∈ g.domain)
    (hV : SmoothVecAt V x) :
    g.volumeDensity x * g.divergenceVec V x
      = ∑ a, partialDeriv a (fun y => g.volumeDensity y * V y a) x := by
  have hρ : DifferentiableAt ℝ g.volumeDensity x :=
    (g.smooth_volumeDensity hx).differentiableAt (by simp)
  have h : ∀ a, partialDeriv a (fun y => g.volumeDensity y * V y a) x
      = g.volumeDensity x * (g.christoffel x a).trace * V x a
        + g.volumeDensity x * partialDeriv a (fun y => V y a) x := fun a => by
    rw [partialDeriv_mul hρ (differentiableAt_of_smooth (hV a)),
      g.partialDeriv_volumeDensity hx]
  have htr : ∑ a, (g.christoffel x a).trace * V x a
      = ∑ a, ∑ b, g.christoffel x a a b * V x b := by
    simp only [Matrix.trace, Matrix.diag, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [g.christoffel_symm hx b a a]
  simp only [h, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, htr]
  simp only [divergenceVec, covDerivVec, Pi.add_apply, vecDeriv_apply, Matrix.mulVec,
    dotProduct, Finset.sum_add_distrib]
  ring

/-- **The integral of a divergence vanishes**: `∫ √|det g| ∇_a V^a d^n x = 0` for a vector field
that is smooth on the chart and has compact support inside it. -/
theorem integral_volumeDensity_mul_divergenceVec {V : (Fin n → ℝ) → Fin n → ℝ}
    (hV : ∀ x ∈ g.domain, SmoothVecAt V x) {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ g.domain) (h0 : ∀ x ∉ K, V x = 0) :
    ∫ x, g.volumeDensity x * g.divergenceVec V x = 0 := by
  have hsupp : ∀ a, tsupport (fun y => g.volumeDensity y * V y a) ⊆ K := fun a =>
    closure_minimal (Function.support_subset_iff'.2 fun x hx => by simp [h0 x hx]) hK.isClosed
  have hC : ∀ a, ContDiff ℝ 1 fun y => g.volumeDensity y * V y a := fun a =>
    contDiff_iff_contDiffAt.2 fun x => by
      by_cases hx : x ∈ K
      · have hxU := hKU hx
        exact ((g.smooth_volumeDensity hxU).mul (hV x hxU a)).of_le
          (WithTop.coe_le_coe.2 le_top)
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hsupp a h))
  have hcs : ∀ a, HasCompactSupport fun y => g.volumeDensity y * V y a := fun a =>
    hK.of_isClosed_subset (isClosed_tsupport _) (hsupp a)
  have heq : (fun x => g.volumeDensity x * g.divergenceVec V x)
      = fun x => ∑ a, partialDeriv a (fun y => g.volumeDensity y * V y a) x := by
    funext x
    by_cases hx : x ∈ g.domain
    · exact g.volumeDensity_mul_divergenceVec hx (hV x hx)
    · have hxK : x ∉ K := fun h => hx (hKU h)
      have hev : ∀ᶠ y in 𝓝 x, V y = 0 :=
        eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hxK) fun y hy => h0 y hy
      have hd : ∀ a, partialDeriv a (fun y => g.volumeDensity y * V y a) x = 0 := fun a => by
        rw [partialDeriv_congr (g := fun _ => 0) (hev.mono fun y hy => by simp [hy]),
          partialDeriv_const]
      have hdV : ∀ a, partialDeriv a (fun y => V y a) x = 0 := fun a => by
        rw [partialDeriv_congr (g := fun _ => 0) (hev.mono fun y hy => by simp [hy]),
          partialDeriv_const]
      simp [hd, hdV, divergenceVec, covDerivVec, h0 x hxK]
  rw [heq, integral_finsetSum _ fun a _ =>
    (continuous_partialDeriv (hC a)).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv (hcs a))]
  exact Finset.sum_eq_zero fun a _ => integral_partialDeriv_eq_zero (hC a) (hcs a) a

end ChartMetric

end PhysicsMath.Mathematics.PseudoRiemannian

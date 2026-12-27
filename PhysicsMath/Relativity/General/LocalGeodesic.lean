module

public import Mathlib.Analysis.ODE.ExistUnique
public import PhysicsMath.Relativity.General.FreeFall

/-!
# Pieces of geodesics

`IsGeodesic` asks for a worldline that is defined for every value of its parameter. Many worldlines
of cosmology and of black holes are not: a light ray that starts at the big bang, or one that starts
just outside a horizon. This file defines geodesics on a set of parameter values.

## Relation to the free fall postulate
The postulate `IsFreeFall` is stated for worldlines defined for every parameter value, and
`isFreeFall_iff_isGeodesic` turns it into `IsGeodesic`. That a piece of the worldline of a freely
falling body satisfies `IsGeodesicOn` is therefore derived only if the whole worldline exists. For
other pieces it is the same law applied to a part of the motion, and it is not derived here. The
theorems about `IsGeodesicOn` do not depend on this: they are statements about solutions of the
geodesic equation.

## Main definitions
- `IsGeodesicOn g x s`: `x(λ)` solves `x'' + Γ x' x' = 0` for all `λ ∈ s`
- `measuredFrequency`: the frequency of light that an observer measures, `g_μν U^μ k^ν`

## Main results
- `isGeodesic_iff_isGeodesicOn_univ`: on all of `ℝ` this is `IsGeodesic`
- `IsGeodesicOn.metric_velocity_eq`: `g_μν u^μ u^ν` is constant on an interval
- `exists_isGeodesicOn`: for every point of the chart and every velocity there is a geodesic

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §87
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.General

variable {n : ℕ} {g : ChartMetric n} {x : ℝ → Fin n → ℝ} {s : Set ℝ}

/-- The frequency of light with the wave vector `k` that an observer with the velocity `U` measures
at the point `y`, up to the constant factor `c / 2π`: `g_μν U^μ k^ν`. The velocity is normalized by
`g_μν U^μ U^ν = 1`. Light moves on null geodesics, with `k` the derivative of the worldline. -/
noncomputable def measuredFrequency (g : ChartMetric n) (y U k : Fin n → ℝ) : ℝ :=
  U ⬝ᵥ (g.toFun y *ᵥ k)

/-- A **geodesic on the parameter values `s`**: for every `λ ∈ s` the worldline is in the chart,
differentiable, and `x''^μ + Γ^μ_{αβ} x'^α x'^β = 0`. -/
structure IsGeodesicOn (g : ChartMetric n) (x : ℝ → Fin n → ℝ) (s : Set ℝ) : Prop where
  /-- The worldline is in the chart. -/
  mem_domain : ∀ l ∈ s, x l ∈ g.domain
  /-- The velocity exists. -/
  differentiableAt : ∀ l ∈ s, DifferentiableAt ℝ x l
  /-- The geodesic equation. -/
  equation : ∀ l ∈ s, HasDerivAt (deriv x) (-geodesicTerm g (x l) (deriv x l)) l

theorem IsGeodesicOn.mono {t : Set ℝ} (hx : IsGeodesicOn g x s) (h : t ⊆ s) : IsGeodesicOn g x t :=
  ⟨fun l hl => hx.mem_domain l (h hl), fun l hl => hx.differentiableAt l (h hl),
    fun l hl => hx.equation l (h hl)⟩

theorem IsGeodesic.isGeodesicOn (hx : IsGeodesic g x)
    (s : Set ℝ) : IsGeodesicOn g x s :=
  ⟨fun l _ => hx.mem_domain l, fun l _ => hx.contDiff.differentiable two_ne_zero l,
    fun l _ => hx.equation l⟩

/-- A geodesic on all of `ℝ` is a geodesic in the sense of `IsGeodesic`. -/
theorem isGeodesic_iff_isGeodesicOn_univ : IsGeodesic g x ↔ IsGeodesicOn g x univ := by
  refine ⟨fun h => h.isGeodesicOn _, fun h => ⟨?_, fun l => h.mem_domain l trivial,
    fun l => h.equation l trivial⟩⟩
  have hd : Differentiable ℝ x := fun l => h.differentiableAt l trivial
  have hv : Differentiable ℝ (deriv x) := fun l => (h.equation l trivial).differentiableAt
  have ha : Continuous fun l => -geodesicTerm g (x l) (deriv x l) := by
    have hu : ∀ c, Continuous fun l => deriv x l c :=
      fun c => (continuous_apply c).comp hv.continuous
    have hΓ : ∀ b a c, Continuous fun l => g.christoffel (x l) b a c := fun b a c =>
      continuous_iff_continuousAt.2 fun l =>
        ((g.smooth_christoffel (h.mem_domain l trivial) b a c).continuousAt).comp
          (hd l).continuousAt
    refine continuous_pi fun a => ?_
    simp only [geodesicTerm, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    exact (continuous_finsetSum _ fun b _ =>
      (hu b).mul (continuous_finsetSum _ fun c _ => (hΓ b a c).mul (hu c))).neg
  have h1 : ContDiff ℝ 1 (deriv x) := by
    refine contDiff_one_iff_deriv.2 ⟨hv, ?_⟩
    rw [funext fun l => (h.equation l trivial).deriv]
    exact ha
  exact (contDiff_succ_iff_deriv (n := 1)).2 ⟨hd, by simp, h1⟩

/-- The derivative of `g_μν(x(λ)) u^μ u^ν` vanishes along a geodesic. -/
theorem IsGeodesicOn.hasDerivAt_metric_velocity (hx : IsGeodesicOn g x s) {l : ℝ} (hl : l ∈ s) :
    HasDerivAt (fun t => deriv x t ⬝ᵥ (g.toFun (x t) *ᵥ deriv x t)) 0 l := by
  have hmem := hx.mem_domain l hl
  set v := deriv x l with hv
  set G := geodesicTerm g (x l) v with hG
  set D := ∑ c, v c • matrixDeriv c g.toFun (x l) with hD
  have hvel : ∀ a, HasDerivAt (fun t => deriv x t a) (-G a) l := fun a =>
    hasDerivAt_pi.1 (hx.equation l hl) a
  have hmet : ∀ a b, HasDerivAt (fun t => g.toFun (x t) a b) (D a b) l := fun a b => by
    have h := (differentiableAt_of_smooth (g.smooth _ hmem a b)).hasFDerivAt.comp_hasDerivAt l
      (hx.differentiableAt l hl).hasDerivAt
    rw [fderiv_apply_eq_sum] at h
    simpa only [hD, hv, Function.comp_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      matrixDeriv_apply] using h
  have h : HasDerivAt (fun t => deriv x t ⬝ᵥ (g.toFun (x t) *ᵥ deriv x t))
      ((-G) ⬝ᵥ (g.toFun (x l) *ᵥ v) + v ⬝ᵥ (D *ᵥ v + g.toFun (x l) *ᵥ (-G))) l := by
    have h1 : ∀ a, HasDerivAt (fun t => (g.toFun (x t) *ᵥ deriv x t) a)
        ((D *ᵥ v + g.toFun (x l) *ᵥ (-G)) a) l := fun a => by
      have h := HasDerivAt.fun_sum (u := Finset.univ) fun b _ => (hmet a b).mul (hvel b)
      refine h.congr_deriv ?_
      simp only [Finset.sum_add_distrib, Pi.add_apply, Matrix.mulVec, dotProduct, Pi.neg_apply,
        ← hv]
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => (hvel a).mul (h1 a)
    refine h.congr_deriv ?_
    simp only [Finset.sum_add_distrib, dotProduct, Pi.neg_apply, ← hv, Pi.add_apply]
  refine h.congr_deriv ?_
  have hsum : G = ∑ c, v c • (g.christoffel (x l) c *ᵥ v) := rfl
  have hsymm : ∀ a b : Fin n → ℝ, a ⬝ᵥ (g.toFun (x l) *ᵥ b) = b ⬝ᵥ (g.toFun (x l) *ᵥ a) :=
    fun a b => by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, g.transpose_eq hmem,
        dotProduct_comm]
  have hDv : v ⬝ᵥ (D *ᵥ v) = 2 * (G ⬝ᵥ (g.toFun (x l) *ᵥ v)) := by
    have hterm : ∀ c, v ⬝ᵥ (matrixDeriv c g.toFun (x l) *ᵥ v)
        = 2 * ((g.christoffel (x l) c *ᵥ v) ⬝ᵥ (g.toFun (x l) *ᵥ v)) := fun c => by
      have h1 : v ⬝ᵥ (((g.christoffel (x l) c)ᵀ * g.toFun (x l)) *ᵥ v)
          = (g.christoffel (x l) c *ᵥ v) ⬝ᵥ (g.toFun (x l) *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have h2 : v ⬝ᵥ ((g.toFun (x l) * g.christoffel (x l) c) *ᵥ v)
          = (g.christoffel (x l) c *ᵥ v) ⬝ᵥ (g.toFun (x l) *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, hsymm]
      rw [g.matrixDeriv_metric hmem, Matrix.add_mulVec, dotProduct_add, h1, h2, two_mul]
    rw [hD, hsum, Matrix.sum_mulVec, dotProduct_sum, sum_dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, hterm, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  rw [dotProduct_add, hDv, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, hsymm v G]
  ring

/-- **`g_μν u^μ u^ν` is constant along a geodesic** defined on an interval. -/
theorem IsGeodesicOn.metric_velocity_eq (hx : IsGeodesicOn g x s) (hs : IsOpen s)
    (hs' : IsPreconnected s) {l₁ l₂ : ℝ} (h₁ : l₁ ∈ s) (h₂ : l₂ ∈ s) :
    deriv x l₁ ⬝ᵥ (g.toFun (x l₁) *ᵥ deriv x l₁)
      = deriv x l₂ ⬝ᵥ (g.toFun (x l₂) *ᵥ deriv x l₂) :=
  hs.is_const_of_deriv_eq_zero hs'
    (fun _ hl => (hx.hasDerivAt_metric_velocity hl).differentiableAt.differentiableWithinAt)
    (fun _ hl => (hx.hasDerivAt_metric_velocity hl).deriv) h₁ h₂

/-- **Geodesics exist**: through every point of the chart and with every velocity there is a
geodesic, defined at least for a short time. -/
theorem exists_isGeodesicOn (g : ChartMetric n) {y₀ : Fin n → ℝ} (hy : y₀ ∈ g.domain)
    (v₀ : Fin n → ℝ) (l₀ : ℝ) :
    ∃ x : ℝ → Fin n → ℝ, ∃ ε > (0 : ℝ),
      IsGeodesicOn g x (Ioo (l₀ - ε) (l₀ + ε)) ∧ x l₀ = y₀ ∧ deriv x l₀ = v₀ := by
  let F : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun z => (z.2, -geodesicTerm g z.1 z.2)
  have hF : ContDiffAt ℝ 1 F (y₀, v₀) := by
    have hv : ∀ a, ContDiffAt ℝ 1 (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2 a) (y₀, v₀) :=
      fun a => (contDiffAt_pi.1 contDiffAt_snd) a
    have hΓ : ∀ b a c, ContDiffAt ℝ 1
        (fun z : (Fin n → ℝ) × (Fin n → ℝ) => g.christoffel z.1 b a c) (y₀, v₀) :=
      fun b a c => by
        have h : ContDiffAt ℝ 1 (fun y => g.christoffel y b a c) (y₀, v₀).1 :=
          (g.smooth_christoffel hy b a c).of_le (WithTop.coe_le_coe.2 le_top)
        exact h.comp (y₀, v₀) contDiffAt_fst
    refine contDiffAt_snd.prodMk (contDiffAt_pi.2 fun a => ?_)
    simp only [geodesicTerm, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    exact (ContDiffAt.sum fun b _ => (hv b).mul (ContDiffAt.sum fun c _ =>
      (hΓ b a c).mul (hv c))).neg
  obtain ⟨α, hα0, ε₁, hε₁, hα⟩ :=
    hF.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ l₀
  -- shrink the interval so that the worldline stays in the chart
  have hmid : l₀ ∈ Ioo (l₀ - ε₁) (l₀ + ε₁) := ⟨by linarith, by linarith⟩
  have hcont : ContinuousAt (fun l => (α l).1) l₀ :=
    continuousAt_fst.comp (hα l₀ hmid).continuousAt
  have hchart : ∀ᶠ l in 𝓝 l₀, (α l).1 ∈ g.domain :=
    hcont.preimage_mem_nhds (g.isOpen_domain.mem_nhds (by rw [hα0]; exact hy))
  have hev : ∀ᶠ l in 𝓝 l₀, (α l).1 ∈ g.domain ∧ l ∈ Ioo (l₀ - ε₁) (l₀ + ε₁) :=
    hchart.and (isOpen_Ioo.mem_nhds hmid)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  rw [Real.ball_eq_Ioo] at hball
  set x : ℝ → Fin n → ℝ := fun l => (α l).1 with hxdef
  have hx' : ∀ l ∈ Ioo (l₀ - ε) (l₀ + ε), HasDerivAt x (α l).2 l := fun l hl =>
    (hα l (hball l hl).2).fst
  have hderiv : ∀ l ∈ Ioo (l₀ - ε) (l₀ + ε), deriv x l = (α l).2 := fun l hl => (hx' l hl).deriv
  have hl₀ : l₀ ∈ Ioo (l₀ - ε) (l₀ + ε) := ⟨by linarith, by linarith⟩
  refine ⟨x, ε, hε, ⟨fun l hl => (hball l hl).1, fun l hl => (hx' l hl).differentiableAt,
    fun l hl => ?_⟩, by rw [hxdef]; simp [hα0], by rw [hderiv l₀ hl₀, hα0]⟩
  have h := (hα l (hball l hl).2).snd
  rw [hderiv l hl]
  have he : deriv x =ᶠ[𝓝 l] fun t => (α t).2 :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hl) hderiv
  exact HasDerivAt.congr_of_eventuallyEq h he

end PhysicsMath.Relativity.General

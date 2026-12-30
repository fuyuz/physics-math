module

public import Mathlib.Analysis.ODE.ExistUnique
public import PhysicsMath.Mathematics.AutonomousUniqueness
public import PhysicsMath.Relativity.General.FreeFall

/-!
# Pieces of geodesics

`IsGeodesic` asks for a worldline that is defined for every value of its parameter. Many worldlines
of cosmology and of black holes are not: a light ray that starts at the big bang, or one that starts
just outside a horizon. This file defines geodesics on a set of parameter values.

## Relation to the free fall postulate
The postulate `IsFreeFallOn` states the principle of stationary action on an open set `s` of
parameter values, and `isFreeFallOn_iff_isGeodesicOn` shows that it is equivalent to
`IsGeodesicOn g x s`. So the geodesic equation for a part of a worldline is derived, whether or not
the rest of the worldline can be described. The theorems about `IsGeodesicOn` are statements about
solutions of the geodesic equation.

## Physical assumptions
- Free fall is motion of stationary action, `IsFreeFallOn` (from `General/Postulates.lean`).

## Main definitions
- `IsGeodesicOn g x s`: `x(λ)` solves `x'' + Γ x' x' = 0` for all `λ ∈ s`
- `measuredFrequency`: the frequency of light that an observer measures, `g_μν U^μ k^ν`

## Main results
- `isFreeFallOn_iff_isGeodesicOn`: on an open set, free fall ↔ the geodesic equation
- `isGeodesic_iff_isGeodesicOn_univ`: on all of `ℝ` this is `IsGeodesic`
- `IsGeodesicOn.contDiffOn`: on an open set, a geodesic is `C²`
- `IsGeodesicOn.metric_velocity_eq`: `g_μν u^μ u^ν` is constant on an interval
- `hasDerivAt_covariant_velocity`: `d(g_kμ u^μ)/dλ = ½ (∂_k g_μν) u^μ u^ν`
- `IsGeodesicOn.eqOn_of_initial`: a geodesic is fixed by position and velocity at one value
- `exists_isGeodesicOn`: for every point of the chart and every velocity there is a geodesic

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §87
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.ClassicalMechanics.Lagrangian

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

/-- On an open set of parameter values, a geodesic is twice continuously differentiable. -/
theorem IsGeodesicOn.contDiffOn (hx : IsGeodesicOn g x s) (hs : IsOpen s) : ContDiffOn ℝ 2 x s := by
  have hd : DifferentiableOn ℝ x s := fun l hl =>
    (hx.differentiableAt l hl).differentiableWithinAt
  have hv : DifferentiableOn ℝ (deriv x) s := fun l hl =>
    (hx.equation l hl).differentiableAt.differentiableWithinAt
  have ha : ContinuousOn (fun l => -geodesicTerm g (x l) (deriv x l)) s := by
    have hu : ∀ c, ContinuousOn (fun l => deriv x l c) s :=
      fun c => (continuous_apply c).comp_continuousOn hv.continuousOn
    have hΓ : ∀ b a c, ContinuousOn (fun l => g.christoffel (x l) b a c) s := fun b a c l hl =>
      (((g.smooth_christoffel (hx.mem_domain l hl) b a c).continuousAt).comp
        (hx.differentiableAt l hl).continuousAt).continuousWithinAt
    refine continuousOn_pi.2 fun a => ?_
    simp only [geodesicTerm, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    exact (continuousOn_finsetSum _ fun b _ =>
      (hu b).mul (continuousOn_finsetSum _ fun c _ => (hΓ b a c).mul (hu c))).neg
  have h1 : ContDiffOn ℝ 1 (deriv x) s := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hs).2 ⟨hv, by simp, ?_⟩
    exact contDiffOn_zero.2 (ha.congr fun l hl => (hx.equation l hl).deriv)
  exact (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hs).2 ⟨hd, by simp, h1⟩

/-- A geodesic on all of `ℝ` is a geodesic in the sense of `IsGeodesic`. -/
theorem isGeodesic_iff_isGeodesicOn_univ : IsGeodesic g x ↔ IsGeodesicOn g x univ :=
  ⟨fun h => h.isGeodesicOn _, fun h => ⟨contDiffOn_univ.1 (h.contDiffOn isOpen_univ),
    fun l => h.mem_domain l trivial, fun l => h.equation l trivial⟩⟩

/-- The Euler–Lagrange equation of `½ g_μν u^μ u^ν` on an open set of parameter values is the
geodesic equation there. -/
theorem solvesEulerLagrangeOn_freeFall_iff (hs : IsOpen s) :
    SolvesEulerLagrangeOn (freeFallLagrangian g) s x ↔ IsGeodesicOn g x s := by
  -- for a `C²` path in the chart, both sides reduce to one equation at each parameter value
  have key : ContDiffOn ℝ 2 x s → (∀ l ∈ s, x l ∈ g.domain) → ∀ l ∈ s,
      (HasDerivAt (fun r => (freeFallLagrangian g).momentum r (x r) (deriv x r))
          ((freeFallLagrangian g).force l (x l) (deriv x l)) l
        ↔ HasDerivAt (deriv x) (-geodesicTerm g (x l) (deriv x l)) l) := by
    intro hx hmem l hl
    have hv : ContDiffOn ℝ 1 (deriv x) s := hx.deriv_of_isOpen hs (by norm_num)
    exact hasDerivAt_momentum_freeFall_iff
      ((hx.contDiffAt (hs.mem_nhds hl)).differentiableAt two_ne_zero)
      ((hv.contDiffAt (hs.mem_nhds hl)).differentiableAt one_ne_zero) (hmem l hl)
  constructor
  · intro h
    have hx := h.contDiffOn
    exact ⟨h.mem_domain,
      fun l hl => (hx.contDiffAt (hs.mem_nhds hl)).differentiableAt two_ne_zero,
      fun l hl => (key hx h.mem_domain l hl).1 (h.equation l hl)⟩
  · intro h
    have hx := h.contDiffOn hs
    exact ⟨hs, hx, h.mem_domain, fun l hl => (key hx h.mem_domain l hl).2 (h.equation l hl)⟩

/-- **Free fall is motion along geodesics**, on every open set of parameter values. -/
theorem isFreeFallOn_iff_isGeodesicOn (hs : IsOpen s) :
    IsFreeFallOn g s x ↔ IsGeodesicOn g x s :=
  isStationaryOn_iff_solvesEulerLagrangeOn.trans (solvesEulerLagrangeOn_freeFall_iff hs)

/-- The derivative of `g_μν(x(λ)) u^μ u^ν` vanishes along a geodesic. -/
theorem IsGeodesicOn.hasDerivAt_metric_velocity (hx : IsGeodesicOn g x s) {l : ℝ} (hl : l ∈ s) :
    HasDerivAt (fun t => deriv x t ⬝ᵥ (g.toFun (x t) *ᵥ deriv x t)) 0 l := by
  have hmem := hx.mem_domain l hl
  set v := deriv x l with hv
  set G := geodesicTerm g (x l) v with hG
  set D := ∑ c, v c • matrixDeriv c g.toFun (x l) with hD
  have hvel : ∀ a, HasDerivAt (fun t => deriv x t a) (-G a) l := fun a =>
    hasDerivAt_pi.1 (hx.equation l hl) a
  have hmet : ∀ a b, HasDerivAt (fun t => g.toFun (x t) a b) (D a b) l := fun a b =>
    hasDerivAt_metric_comp (hx.differentiableAt l hl) hmem a b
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

/-- **The covariant velocity** changes along a geodesic by
`d(g_kμ u^μ)/dλ = ½ (∂_k g_μν) u^μ u^ν`. -/
theorem hasDerivAt_covariant_velocity (hx : IsGeodesicOn g x s) {l : ℝ} (hl : l ∈ s)
    (k : Fin n) :
    HasDerivAt (fun t => (g.toFun (x t) *ᵥ deriv x t) k)
      (deriv x l ⬝ᵥ (matrixDeriv k g.toFun (x l) *ᵥ deriv x l) / 2) l := by
  have hmem := hx.mem_domain l hl
  set v := deriv x l with hv
  set G := geodesicTerm g (x l) v with hG
  set D := ∑ c, v c • matrixDeriv c g.toFun (x l) with hD
  have hvel : ∀ i, HasDerivAt (fun t => deriv x t i) (-G i) l := fun i =>
    hasDerivAt_pi.1 (hx.equation l hl) i
  have h : HasDerivAt (fun t => (g.toFun (x t) *ᵥ deriv x t) k)
      (∑ b, (D k b * v b + g.toFun (x l) k b * (-G b))) l := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      (hasDerivAt_metric_comp (hx.differentiableAt l hl) hmem k b).fun_mul (hvel b)
    exact h
  refine h.congr_deriv ?_
  have hDg : ∀ c, matrixDeriv c g.toFun (x l) = (g.christoffel (x l) c)ᵀ * g.toFun (x l)
      + g.toFun (x l) * g.christoffel (x l) c := fun c => g.matrixDeriv_metric hmem c
  have hDv : D *ᵥ v - g.toFun (x l) *ᵥ G
      = ∑ c, v c • ((g.christoffel (x l) c)ᵀ *ᵥ (g.toFun (x l) *ᵥ v)) := by
    rw [hD, hG, geodesicTerm, Matrix.sum_mulVec, Matrix.mulVec_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hDg, Matrix.smul_mulVec, Matrix.mulVec_smul, ← smul_sub, Matrix.add_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, add_sub_cancel_right]
  have hsum : ∑ b, (D k b * v b + g.toFun (x l) k b * (-G b))
      = (D *ᵥ v - g.toFun (x l) *ᵥ G) k := by
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  have hsw : (∑ c, v c • ((g.christoffel (x l) c)ᵀ *ᵥ (g.toFun (x l) *ᵥ v))) k
      = v ⬝ᵥ (((g.christoffel (x l) k)ᵀ * g.toFun (x l)) *ᵥ v) := by
    rw [Finset.sum_apply, dotProduct]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
    have e : (fun e => (g.christoffel (x l) c)ᵀ k e) = fun e => (g.christoffel (x l) k)ᵀ c e :=
      funext fun e => by
        rw [Matrix.transpose_apply, Matrix.transpose_apply, g.christoffel_symm hmem]
    exact congrArg (v c * ·) (congrArg (· ⬝ᵥ (g.toFun (x l) *ᵥ v)) e)
  rw [hsum, hDv, hsw]
  -- the quadratic form of `Γ_kᵀ g` is half of that of `∂_k g`
  set N := (g.christoffel (x l) k)ᵀ * g.toFun (x l) with hN
  have hNt : Nᵀ = g.toFun (x l) * g.christoffel (x l) k := by
    rw [hN, Matrix.transpose_mul, Matrix.transpose_transpose, g.transpose_eq hmem]
  have hNN : N + Nᵀ = matrixDeriv k g.toFun (x l) := by
    rw [hNt, hN, ← hDg]
  have hq : v ⬝ᵥ (Nᵀ *ᵥ v) = v ⬝ᵥ (N *ᵥ v) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
  rw [← hNN, Matrix.add_mulVec, dotProduct_add, hq]
  ring

/-- The vector field `(x, v) ↦ (v, -Γ(x) v v)` of the geodesic equation is `C¹` over the
chart. -/
theorem contDiffAt_geodesicField (g : ChartMetric n) {z : (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : z.1 ∈ g.domain) :
    ContDiffAt ℝ 1 (fun z : (Fin n → ℝ) × (Fin n → ℝ) => (z.2, -geodesicTerm g z.1 z.2)) z := by
  have hv : ∀ a, ContDiffAt ℝ 1 (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2 a) z :=
    fun a => (contDiffAt_pi.1 contDiffAt_snd) a
  have hΓ : ∀ b a c, ContDiffAt ℝ 1
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => g.christoffel z.1 b a c) z := fun b a c => by
    have h : ContDiffAt ℝ 1 (fun y => g.christoffel y b a c) z.1 :=
      (g.smooth_christoffel hz b a c).of_le (WithTop.coe_le_coe.2 le_top)
    exact h.comp z contDiffAt_fst
  refine contDiffAt_snd.prodMk (contDiffAt_pi.2 fun a => ?_)
  simp only [geodesicTerm, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  exact (ContDiffAt.sum fun b _ => (hv b).mul (ContDiffAt.sum fun c _ =>
    (hΓ b a c).mul (hv c))).neg

/-- **Uniqueness of geodesics**: two geodesics on an open interval of parameter values with the
same position and velocity at one value agree on the whole interval. -/
theorem IsGeodesicOn.eqOn_of_initial {y : ℝ → Fin n → ℝ} {l₀ : ℝ} (hx : IsGeodesicOn g x s)
    (hy : IsGeodesicOn g y s) (hs : IsOpen s) (hs' : IsPreconnected s) (h₀ : l₀ ∈ s)
    (h : x l₀ = y l₀) (h' : deriv x l₀ = deriv y l₀) : EqOn x y s := by
  have hsol : ∀ w : ℝ → Fin n → ℝ, IsGeodesicOn g w s → ∀ t ∈ s,
      (w t, deriv w t) ∈ g.domain ×ˢ univ ∧ HasDerivAt (fun t => (w t, deriv w t))
        (deriv w t, -geodesicTerm g (w t) (deriv w t)) t :=
    fun w hw t ht => ⟨⟨hw.mem_domain t ht, mem_univ _⟩,
      (hw.differentiableAt t ht).hasDerivAt.prodMk (hw.equation t ht)⟩
  have key := eqOn_of_hasDerivAt_contDiffOn (g.isOpen_domain.prod isOpen_univ)
    (fun z (hz : z ∈ g.domain ×ˢ univ) => (contDiffAt_geodesicField g hz.1).contDiffWithinAt)
    hs hs'
    (hsol x hx) (hsol y hy) h₀ (Prod.ext h h')
  exact fun t ht => congrArg Prod.fst (key ht)

/-- **Geodesics exist**: through every point of the chart and with every velocity there is a
geodesic, defined at least for a short time. -/
theorem exists_isGeodesicOn (g : ChartMetric n) {y₀ : Fin n → ℝ} (hy : y₀ ∈ g.domain)
    (v₀ : Fin n → ℝ) (l₀ : ℝ) :
    ∃ x : ℝ → Fin n → ℝ, ∃ ε > (0 : ℝ),
      IsGeodesicOn g x (Ioo (l₀ - ε) (l₀ + ε)) ∧ x l₀ = y₀ ∧ deriv x l₀ = v₀ := by
  let F : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun z => (z.2, -geodesicTerm g z.1 z.2)
  have hF : ContDiffAt ℝ 1 F (y₀, v₀) := contDiffAt_geodesicField g hy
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

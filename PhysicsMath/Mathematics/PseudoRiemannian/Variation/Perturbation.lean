module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Matrix
public import PhysicsMath.Mathematics.PseudoRiemannian.Variation.Divergence

/-!
# Variations of a metric

A variation of a metric `g` is a smooth field `h` of symmetric matrices with compact support inside
the chart. For small `ε` the field `g + ε h` is again a metric on the same open set. Pure geometry;
no physical assumption is used.

## Main definitions
- `ChartMetric.Variation g`: the variations `h_ab` of `g`
- `ChartMetric.perturb g h ε`: the metric `g + ε h`

## Main results
- `eventually_det_add_smul_ne_zero`: `g + ε h` is invertible on the chart for small `ε`
- `eventually_perturb_toFun`: hence `perturb g h ε` is `g + ε h` for small `ε`
- the Christoffel symbols and the curvature only depend on the metric near the point

## Not covered
`perturb g h ε` is defined to be `g` for those `ε` at which `g + ε h` is not invertible everywhere
on the chart; only small `ε` have a meaning.
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter

namespace PhysicsMath.Mathematics.PseudoRiemannian

namespace ChartMetric

variable {n : ℕ} (g : ChartMetric n) {x : Fin n → ℝ}

/-- A **variation** `h_ab` of the metric `g`: smooth, symmetric and with compact support inside the
chart. -/
structure Variation where
  /-- The components `h_ab(x)`. -/
  toFun : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  smooth : ∀ a b, ContDiff ℝ ∞ fun x => toFun x a b
  isSymm : ∀ x, (toFun x).IsSymm
  hasCompactSupport : HasCompactSupport toFun
  /-- The variation vanishes near the boundary of the chart. -/
  tsupport_subset : tsupport toFun ⊆ g.domain

namespace Variation

variable {g} (h : g.Variation)

theorem smoothMatrixAt (x : Fin n → ℝ) : SmoothMatrixAt h.toFun x := fun a b =>
  (h.smooth a b).contDiffAt

theorem apply_comm (x : Fin n → ℝ) (a b : Fin n) : h.toFun x a b = h.toFun x b a :=
  (h.isSymm x).apply b a

theorem eventuallyEq_zero (hx : x ∉ tsupport h.toFun) : h.toFun =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.1 hx

end Variation

/-- **`g + ε h` is non-degenerate on the whole chart for small `ε`**, because the support of `h`
is compact. -/
theorem eventually_det_add_smul_ne_zero (h : g.Variation) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ x ∈ g.domain, (g.toFun x + ε • h.toFun x).det ≠ 0 := by
  have hK : ∀ᶠ ε : ℝ in 𝓝 0, ∀ x ∈ tsupport h.toFun, (g.toFun x + ε • h.toFun x).det ≠ 0 := by
    refine h.hasCompactSupport.isCompact.eventually_forall_of_forall_eventually fun x hx => ?_
    have hxU := h.tsupport_subset hx
    have hc : ContinuousAt (fun z : ℝ × (Fin n → ℝ) => (g.toFun z.2 + z.1 • h.toFun z.2).det)
        (0, x) := by
      refine (contDiffAt_det_of_entries (n := 0) (M := fun z : ℝ × (Fin n → ℝ) =>
        g.toFun z.2 + z.1 • h.toFun z.2) fun a b => ?_).continuousAt
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact (((g.smooth x hxU a b).of_le bot_le).comp (0, x) contDiffAt_snd).add
        (contDiffAt_fst.mul (((h.smooth a b).of_le bot_le).contDiffAt.comp (0, x)
          contDiffAt_snd))
    exact hc.eventually_ne (by simpa using g.det_ne_zero x hxU)
  refine hK.mono fun ε hε x hx => ?_
  by_cases hxK : x ∈ tsupport h.toFun
  · exact hε x hxK
  · rw [image_eq_zero_of_notMem_tsupport hxK, smul_zero, add_zero]
    exact g.det_ne_zero x hx

open scoped Classical in
/-- The metric `g + ε h`, on the same chart. It is `g` if `g + ε h` is not non-degenerate on the
whole chart, which does not happen for small `ε`. -/
noncomputable def perturb (h : g.Variation) (ε : ℝ) : ChartMetric n :=
  if H : ∀ x ∈ g.domain, (g.toFun x + ε • h.toFun x).det ≠ 0 then
    { domain := g.domain
      isOpen_domain := g.isOpen_domain
      toFun := fun x => g.toFun x + ε • h.toFun x
      isSymm := fun x hx => (g.isSymm x hx).add ((h.isSymm x).smul ε)
      det_ne_zero := H
      smooth := fun x hx a b =>
        (g.smooth x hx a b).add (contDiffAt_const.mul (h.smooth a b).contDiffAt) }
  else g

@[simp]
theorem perturb_domain (h : g.Variation) (ε : ℝ) : (g.perturb h ε).domain = g.domain := by
  rw [perturb]
  split <;> rfl

theorem perturb_toFun {h : g.Variation} {ε : ℝ}
    (H : ∀ x ∈ g.domain, (g.toFun x + ε • h.toFun x).det ≠ 0) :
    (g.perturb h ε).toFun = fun x => g.toFun x + ε • h.toFun x := by
  rw [perturb, dite_eq_left H]

theorem eventually_perturb_toFun (h : g.Variation) :
    ∀ᶠ ε : ℝ in 𝓝 0, (g.perturb h ε).toFun = fun x => g.toFun x + ε • h.toFun x :=
  (g.eventually_det_add_smul_ne_zero h).mono fun _ => g.perturb_toFun

@[simp]
theorem perturb_zero_toFun (h : g.Variation) : (g.perturb h 0).toFun = g.toFun := by
  rw [(g.eventually_perturb_toFun h).self_of_nhds]
  simp

/-- Away from the support of the variation the metric is not changed. -/
theorem perturb_toFun_eventuallyEq (h : g.Variation) (ε : ℝ) (hx : x ∉ tsupport h.toFun) :
    (g.perturb h ε).toFun =ᶠ[𝓝 x] g.toFun := by
  by_cases H : ∀ x ∈ g.domain, (g.toFun x + ε • h.toFun x).det ≠ 0
  · rw [g.perturb_toFun H]
    exact (h.eventuallyEq_zero hx).mono fun y hy => by simp [hy]
  · rw [perturb, dite_eq_right H]

/-! ### The curvature only depends on the metric near the point -/

variable {g' g'' : ChartMetric n}

theorem riemann_congr (h : g'.toFun =ᶠ[𝓝 x] g''.toFun) : g'.riemann x = g''.riemann x := by
  have hΓ : ∀ d, (fun y => g'.christoffel y d) =ᶠ[𝓝 x] fun y => g''.christoffel y d := fun d =>
    h.eventuallyEq_nhds.mono fun y hy => congrFun (christoffel_congr hy) d
  funext c d
  simp only [riemann, matrixDeriv_congr (hΓ _), christoffel_congr h]

theorem ricci_congr (h : g'.toFun =ᶠ[𝓝 x] g''.toFun) : g'.ricci x = g''.ricci x := by
  simp only [ricci, riemann_congr h]

theorem scalarCurvature_congr (h : g'.toFun =ᶠ[𝓝 x] g''.toFun) :
    g'.scalarCurvature x = g''.scalarCurvature x := by
  simp only [scalarCurvature, inverse, ricci_congr h, h.eq_of_nhds]

theorem volumeDensity_congr (h : g'.toFun =ᶠ[𝓝 x] g''.toFun) :
    g'.volumeDensity x = g''.volumeDensity x := by
  simp only [volumeDensity, h.eq_of_nhds]

end ChartMetric

end PhysicsMath.Mathematics.PseudoRiemannian

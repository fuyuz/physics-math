module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import PhysicsMath.Mathematics.MaximumPrinciple

/-!
# The Laplacian of two vector variables under rotations that mix them

For `f(x, y)` with `x, y ∈ ℝᵈ` the sum `Δ_x f + Δ_y f` commutes with the linear maps
`(x, y) ↦ (a x + b y, -b x + a y)` with `a² + b² = 1`. Pure analysis; no physical assumption is
used.

## Main definitions
- `mixVariables`, `laplacianPair`

## Main results
- `laplacianPair_eq`: the sum of the two Laplacians
- `laplacianPair_add`, `laplacianPair_mix`: **invariance under the mixing rotations**
- `contDiffOn_two_of_hasDerivAt`
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace PhysicsMath.Mathematics

variable {d : ℕ} {a b : ℝ} {f g : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
  {p : (Fin d → ℝ) × (Fin d → ℝ)}

/-- A function with a derivative and a continuous second derivative on an open set is twice
continuously differentiable there. -/
theorem contDiffOn_two_of_hasDerivAt {u u' u'' : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (h : ∀ x ∈ s, HasDerivAt u (u' x) x) (h' : ∀ x ∈ s, HasDerivAt u' (u'' x) x)
    (h'' : ContinuousOn u'' s) : ContDiffOn ℝ 2 u s := by
  have d1 : ContDiffOn ℝ 1 u' s := by
    rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun x hx => (h' x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.2 (h''.congr fun x hx => (h' x hx).deriv)
  rw [← one_add_one_eq_two, contDiffOn_succ_iff_deriv_of_isOpen hs]
  exact ⟨fun x hx => (h x hx).differentiableAt.differentiableWithinAt, by simp,
    d1.congr fun x hx => (h x hx).deriv⟩

/-- The linear map `(x, y) ↦ (a x + b y, -b x + a y)`. -/
def mixVariables (a b : ℝ) :
    (Fin d → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) × (Fin d → ℝ) :=
  (a • ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)
      + b • ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)).prod
    ((-b) • ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)
      + a • ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))

@[simp]
theorem mixVariables_apply (a b : ℝ) (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    mixVariables a b p = (a • p.1 + b • p.2, (-b) • p.1 + a • p.2) := rfl

/-- The second derivative of `f` at `p` on a pair of directions. -/
private noncomputable def second (f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (p u v : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  fderiv ℝ (fderiv ℝ f) p u v

/-- `Δ_x f + Δ_y f`, written with the second derivative of `f`. It is that sum for twice
continuously differentiable `f` (`laplacianPair_eq`). -/
noncomputable def laplacianPair (f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (p : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  ∑ i, (fderiv ℝ (fderiv ℝ f) p (Pi.single i 1, 0) (Pi.single i 1, 0)
    + fderiv ℝ (fderiv ℝ f) p (0, Pi.single i 1) (0, Pi.single i 1))

private theorem differentiableAt_fderiv (hf : ContDiffAt ℝ 2 f p) :
    DifferentiableAt ℝ (fderiv ℝ f) p :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

private theorem eventually_differentiableAt (hf : ContDiffAt ℝ 2 f p) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q :=
  (hf.eventually (by simp)).mono fun _ h => h.differentiableAt two_ne_zero

/-- The second derivative along a linear map `e` into the two variables. -/
private theorem partialDeriv_partialDeriv_comp (hf : ContDiffAt ℝ 2 f p)
    (e : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) × (Fin d → ℝ)) (c : (Fin d → ℝ) × (Fin d → ℝ))
    {x : Fin d → ℝ} (hp : c + e x = p) (i : Fin d) :
    partialDeriv i (partialDeriv i fun x => f (c + e x)) x
      = fderiv ℝ (fderiv ℝ f) p (e (Pi.single i 1)) (e (Pi.single i 1)) := by
  have he : ∀ y : Fin d → ℝ, HasFDerivAt (fun y => c + e y) e y := fun y =>
    e.hasFDerivAt.const_add c
  have cont : Tendsto (fun y => c + e y) (𝓝 x) (𝓝 p) := hp ▸ (he x).continuousAt
  have h1 : (partialDeriv i fun x => f (c + e x))
      =ᶠ[𝓝 x] fun y => fderiv ℝ f (c + e y) (e (Pi.single i 1)) := by
    filter_upwards [cont.eventually (eventually_differentiableAt hf)] with y hy
    have h : HasFDerivAt (fun x => f (c + e x)) ((fderiv ℝ f (c + e y)).comp e) y :=
      hy.hasFDerivAt.comp y (he y)
    rw [partialDeriv, h.fderiv, ContinuousLinearMap.comp_apply]
  have h2 : HasFDerivAt (fun y => fderiv ℝ f (c + e y))
      ((fderiv ℝ (fderiv ℝ f) p).comp e) x := by
    have h3 := (differentiableAt_fderiv hf).hasFDerivAt
    rw [← hp] at h3 ⊢
    exact h3.comp x (he x)
  have h4 := h2.clm_apply (hasFDerivAt_const (e (Pi.single i 1)) x)
  rw [partialDeriv_congr_of_eventuallyEq h1, partialDeriv, h4.fderiv]
  simp

/-- `laplacianPair f` is the sum of the Laplacians in the two variables. -/
theorem laplacianPair_eq (hf : ContDiffAt ℝ 2 f p) :
    laplacianPair f p
      = laplacian (fun x => f (x, p.2)) p.1 + laplacian (fun y => f (p.1, y)) p.2 := by
  have h1 : ∀ i, partialDeriv i (partialDeriv i fun x => f (x, p.2)) p.1
      = fderiv ℝ (fderiv ℝ f) p (Pi.single i 1, 0) (Pi.single i 1, 0) := by
    intro i
    have h := partialDeriv_partialDeriv_comp hf (ContinuousLinearMap.inl ℝ _ _) (0, p.2)
      (x := p.1) (by simp) i
    simpa using h
  have h2 : ∀ i, partialDeriv i (partialDeriv i fun y => f (p.1, y)) p.2
      = fderiv ℝ (fderiv ℝ f) p (0, Pi.single i 1) (0, Pi.single i 1) := by
    intro i
    have h := partialDeriv_partialDeriv_comp hf (ContinuousLinearMap.inr ℝ _ _) (p.1, 0)
      (x := p.2) (by simp) i
    simpa using h
  simp only [laplacianPair, laplacian, h1, h2, Finset.sum_add_distrib]

theorem laplacianPair_add (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    laplacianPair (fun q => f q + g q) p = laplacianPair f p + laplacianPair g p := by
  have h1 : fderiv ℝ (fun q => f q + g q) =ᶠ[𝓝 p] fun q => fderiv ℝ f q + fderiv ℝ g q := by
    filter_upwards [eventually_differentiableAt hf, eventually_differentiableAt hg] with q h h'
    exact fderiv_fun_add h h'
  have h2 : fderiv ℝ (fderiv ℝ fun q => f q + g q) p
      = fderiv ℝ (fderiv ℝ f) p + fderiv ℝ (fderiv ℝ g) p := by
    rw [h1.fderiv_eq]
    exact fderiv_fun_add (differentiableAt_fderiv hf) (differentiableAt_fderiv hg)
  unfold laplacianPair
  rw [← Finset.sum_add_distrib, h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [_root_.add_apply]
  ring

/-- **The sum of the two Laplacians is invariant** under `(x, y) ↦ (ax + by, -bx + ay)` with
`a² + b² = 1`. -/
theorem laplacianPair_mix (hab : a ^ 2 + b ^ 2 = 1)
    (hf : ContDiffAt ℝ 2 f (mixVariables a b p)) :
    laplacianPair (fun q => f (mixVariables a b q)) p = laplacianPair f (mixVariables a b p) := by
  set L := mixVariables (d := d) a b with hL
  have h1 : fderiv ℝ (fun q => f (L q)) =ᶠ[𝓝 p] fun q => (fderiv ℝ f (L q)).comp L := by
    filter_upwards [L.continuous.continuousAt.eventually (eventually_differentiableAt hf)]
      with q h
    exact (h.hasFDerivAt.comp q L.hasFDerivAt).fderiv
  have h2 : ∀ u v, fderiv ℝ (fderiv ℝ fun q => f (L q)) p u v
      = fderiv ℝ (fderiv ℝ f) (L p) (L u) (L v) := by
    intro u v
    have h3 : HasFDerivAt (fun q => fderiv ℝ f (L q))
        ((fderiv ℝ (fderiv ℝ f) (L p)).comp L) p :=
      (differentiableAt_fderiv hf).hasFDerivAt.comp p L.hasFDerivAt
    have h4 := h3.clm_comp (hasFDerivAt_const L p)
    rw [h1.fderiv_eq, h4.fderiv]
    simp
  unfold laplacianPair
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2, h2]
  set B := fderiv ℝ (fderiv ℝ f) (L p) with hB
  set x : (Fin d → ℝ) × (Fin d → ℝ) := (Pi.single i 1, 0) with hx
  set y : (Fin d → ℝ) × (Fin d → ℝ) := (0, Pi.single i 1) with hy
  have e1 : L x = a • x + (-b) • y := by
    simp [hL, hx, hy]
  have e2 : L y = b • x + a • y := by
    simp [hL, hx, hy]
  rw [e1, e2]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  linear_combination (B x x + B y y) * hab

end PhysicsMath.Mathematics

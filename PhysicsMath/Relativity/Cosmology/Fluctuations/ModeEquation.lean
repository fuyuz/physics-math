module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Relativity.Cosmology.Fluctuations.FieldEquation

/-!
# The equation of a mode of a scalar field

With `χ = a φ` the field equation of `FieldEquation.lean` becomes

`χ'' - Δχ + (a² μ - a''/a) χ = 0`,

and a standing wave `χ = u(η) cos(k·x + θ)` solves it exactly if `u'' + (k² + a² μ - a''/a) u = 0`:
every mode is an oscillator whose frequency depends on the time. For a free field of mass `m` the
function `μ` is `m²`.

## Inputs
The action of a free field in a given spacetime (`FieldEquation.lean`). The reaction of the field
on the expansion is neglected, which is an approximation; the results are exact for this action.

## Main definitions
- `modeCoefficient a μ k η = k² + a² μ - a''/a`
- `standingWave k θ`

## Main results
- `fieldOperator_div_scaleFactor`: `E (χ/a) = a (χ'' - Δχ + (a² μ - a''/a) χ)`
- `fieldOperator_standingWave_eq_zero_iff`: **`u'' + (k² + a² μ - a''/a) u = 0`**
- `modeCoefficient_linearScaleFactor`: without mass in the radiation era the waves are those of
  flat space

## References
- L. Parker, *Quantized Fields and Particle Creation in Expanding Universes. I*, Phys. Rev. 183,
  1057 (1969)
-/

@[expose] public section

open scoped ContDiff Topology
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.Cosmology

/-- The coefficient `k² + a² μ - a''/a` of the equation `u'' + (...) u = 0` of a mode with the
wave number `k` of a field whose squared mass is `μ(η)`: the square of the frequency, which may be
negative. -/
noncomputable def modeCoefficient (a : ScaleFactor) (μ : ℝ → ℝ) (k η : ℝ) : ℝ :=
  k ^ 2 + a.toFun η ^ 2 * μ η - deriv (deriv a.toFun) η / a.toFun η

/-- The standing wave `cos(k·x + θ)`. -/
noncomputable def standingWave (k : Fin 3 → ℝ) (θ : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  Real.cos (∑ i : Fin 3, k i * y i.succ + θ)

variable {a : ScaleFactor} {μ : ℝ → ℝ} {χ : (Fin 4 → ℝ) → ℝ} {y : Fin 4 → ℝ}

/-- **The equation for `χ = a φ`**:
`E (χ/a) = a (χ'' - Δχ + (a² μ - a''/a) χ)`. -/
theorem fieldOperator_div_scaleFactor (hχ : ContDiffOn ℝ ∞ χ (conformalDomain a))
    (hy : y ∈ conformalDomain a) :
    fieldOperator a μ (fun z => χ z / a.toFun (z 0)) y
      = a.toFun (y 0) * (partialDeriv 0 (partialDeriv 0 χ) y - spatialLaplacian (n := 3) χ y
        + (a.toFun (y 0) ^ 2 * μ (y 0) - deriv (deriv a.toFun) (y 0) / a.toFun (y 0)) * χ y) := by
  set φ : (Fin 4 → ℝ) → ℝ := fun z => χ z / a.toFun (z 0) with hφdef
  have hopen := isOpen_conformalDomain a
  have hφ : ContDiffOn ℝ ∞ φ (conformalDomain a) :=
    hχ.div (contDiffOn_scaleFactor_time a) fun _ hz => a.ne_zero hz
  have hdiff : ∀ {f : (Fin 4 → ℝ) → ℝ}, ContDiffOn ℝ ∞ f (conformalDomain a) →
      ∀ z ∈ conformalDomain a, DifferentiableAt ℝ f z := fun hf z hz =>
    (hf.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
  have hpartial : ∀ {f : (Fin 4 → ℝ) → ℝ}, ContDiffOn ℝ ∞ f (conformalDomain a) →
      ∀ i, ContDiffOn ℝ ∞ (partialDeriv i f) (conformalDomain a) := fun hf i z hz =>
    (((hf.contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := ∞) le_rfl).clm_apply
      contDiffAt_const).contDiffWithinAt
  -- `χ = a φ` and its derivatives
  have hχφ : ∀ z ∈ conformalDomain a, χ z = a.toFun (z 0) * φ z := fun z hz => by
    rw [hφdef, mul_div_cancel₀ _ (a.ne_zero hz)]
  have hχa : ∀ (f : ℝ → ℝ) (z : Fin 4 → ℝ), DifferentiableAt ℝ f (z 0) → ∀ i,
      partialDeriv i (fun w : Fin 4 → ℝ => f (w 0)) z = if i = 0 then deriv f (z 0) else 0 :=
    fun f z hf i => partialDeriv_coord hf.hasDerivAt i
  have haz : ∀ z ∈ conformalDomain a, DifferentiableAt ℝ (fun w : Fin 4 → ℝ => a.toFun (w 0)) z :=
    fun z hz => hdiff (contDiffOn_scaleFactor_time a) z hz
  have h1 : ∀ z ∈ conformalDomain a, ∀ i, partialDeriv i χ z
      = (if i = 0 then deriv a.toFun (z 0) else 0) * φ z
        + a.toFun (z 0) * partialDeriv i φ z := fun z hz i => by
    have he : χ =ᶠ[𝓝 z] fun w => a.toFun (w 0) * φ w :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) hχφ
    rw [partialDeriv_congr he, partialDeriv_mul (haz z hz) (hdiff hφ z hz),
      hχa a.toFun z (a.hasDerivAt hz).differentiableAt]
  have ha' : DifferentiableAt ℝ (fun w : Fin 4 → ℝ => deriv a.toFun (w 0)) y :=
    (a.hasDerivAt_deriv hy).differentiableAt.comp y (differentiableAt_apply 0 y)
  have h2 : partialDeriv 0 (partialDeriv 0 χ) y
      = deriv (deriv a.toFun) (y 0) * φ y + 2 * deriv a.toFun (y 0) * partialDeriv 0 φ y
        + a.toFun (y 0) * partialDeriv 0 (partialDeriv 0 φ) y := by
    have he : partialDeriv 0 χ =ᶠ[𝓝 y] fun w => deriv a.toFun (w 0) * φ w
        + a.toFun (w 0) * partialDeriv 0 φ w :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) fun z hz => by
        rw [h1 z hz, ite_eq_left rfl]
    have d1 := hdiff hφ y hy
    have d2 := hdiff (hpartial hφ 0) y hy
    have d3 : DifferentiableAt ℝ (fun w => deriv a.toFun (w 0) * φ w) y := ha'.mul d1
    have d4 : DifferentiableAt ℝ (fun w => a.toFun (w 0) * partialDeriv 0 φ w) y :=
      (haz y hy).mul d2
    rw [partialDeriv_congr he, partialDeriv_add d3 d4, partialDeriv_mul ha' d1,
      partialDeriv_mul (haz y hy) d2,
      hχa (deriv a.toFun) y (a.hasDerivAt_deriv hy).differentiableAt,
      hχa a.toFun y (a.hasDerivAt hy).differentiableAt, ite_eq_left rfl, ite_eq_left rfl]
    ring
  have h3 : spatialLaplacian (n := 3) χ y = a.toFun (y 0) * spatialLaplacian (n := 3) φ y := by
    rw [spatialLaplacian, spatialLaplacian, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : partialDeriv i.succ χ =ᶠ[𝓝 y] fun w => a.toFun (w 0) * partialDeriv i.succ φ w :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) fun z hz => by
        rw [h1 z hz, ite_eq_right (Fin.succ_ne_zero i), zero_mul, zero_add]
    rw [partialDeriv_congr he, partialDeriv_mul (haz y hy) (hdiff (hpartial hφ i.succ) y hy),
      hχa a.toFun y (a.hasDerivAt hy).differentiableAt, ite_eq_right (Fin.succ_ne_zero i),
      zero_mul, zero_add]
  have h0 := a.ne_zero hy
  rw [fieldOperator_eq hφ hy, h2, h3, hχφ y hy, hubbleRate]
  field_simp
  ring

private theorem hasFDerivAt_phase (k : Fin 3 → ℝ) (θ : ℝ) (y : Fin 4 → ℝ) :
    HasFDerivAt (fun z : Fin 4 → ℝ => ∑ i : Fin 3, k i * z i.succ + θ)
      (∑ i : Fin 3, k i • (ContinuousLinearMap.proj i.succ : (Fin 4 → ℝ) →L[ℝ] ℝ)) y :=
  (HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i.succ y).const_mul (k i)).add_const θ

private theorem phase_direction (k : Fin 3 → ℝ) (μ' : Fin 4) :
    (∑ i : Fin 3, k i • (ContinuousLinearMap.proj i.succ : (Fin 4 → ℝ) →L[ℝ] ℝ))
      (Pi.single μ' 1) = Fin.cons (α := fun _ => ℝ) 0 k μ' := by
  cases μ' using Fin.cases with
  | zero => simp [Fin.succ_ne_zero]
  | succ j =>
    simp [Pi.single_apply, Fin.succ_inj]

private theorem partialDeriv_time_mul_phase {f : ℝ → ℝ} {g : ℝ → ℝ} {g' : ℝ}
    (k : Fin 3 → ℝ) (θ : ℝ) (hf : DifferentiableAt ℝ f (y 0))
    (hg : HasDerivAt g g' (∑ i : Fin 3, k i * y i.succ + θ)) (μ' : Fin 4) :
    partialDeriv μ' (fun z : Fin 4 → ℝ => f (z 0) * g (∑ i : Fin 3, k i * z i.succ + θ)) y
      = (if μ' = 0 then deriv f (y 0) else 0) * g (∑ i : Fin 3, k i * y i.succ + θ)
        + f (y 0) * (g' * Fin.cons (α := fun _ => ℝ) 0 k μ') := by
  have h1 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => f (z 0)) y :=
    hf.comp y (differentiableAt_apply 0 y)
  have h2 := hg.comp_hasFDerivAt y (hasFDerivAt_phase k θ y)
  have h3 : partialDeriv μ' (fun z : Fin 4 → ℝ => g (∑ i : Fin 3, k i * z i.succ + θ)) y
      = g' * Fin.cons (α := fun _ => ℝ) 0 k μ' := by
    rw [partialDeriv, show (fun z : Fin 4 → ℝ => g (∑ i : Fin 3, k i * z i.succ + θ))
      = g ∘ fun z => ∑ i : Fin 3, k i * z i.succ + θ from rfl, h2.fderiv,
      _root_.smul_apply, phase_direction, smul_eq_mul]
  have h4 : DifferentiableAt ℝ
      (fun z : Fin 4 → ℝ => g (∑ i : Fin 3, k i * z i.succ + θ)) y := h2.differentiableAt
  rw [partialDeriv_mul h1 h4, h3, partialDeriv_coord hf.hasDerivAt]

/-- **The equation of a mode**: the field `φ = u(η) cos(k·x + θ) / a(η)` with `k ≠ 0` solves the
field equation exactly if `u'' + (k² + a² μ - a''/a) u = 0`. -/
theorem fieldOperator_standingWave_eq_zero_iff {u : ℝ → ℝ} {k : Fin 3 → ℝ} (hk : k ≠ 0) (θ : ℝ)
    (hu : ContDiffOn ℝ ∞ u a.times) :
    (∀ y ∈ conformalDomain a,
        fieldOperator a μ (fun z => u (z 0) * standingWave k θ z / a.toFun (z 0)) y = 0)
      ↔ ∀ η ∈ a.times,
        deriv (deriv u) η + modeCoefficient a μ (√(∑ i, k i ^ 2)) η * u η = 0 := by
  set χ : (Fin 4 → ℝ) → ℝ := fun z => u (z 0) * standingWave k θ z with hχ
  have hχs : ContDiffOn ℝ ∞ χ (conformalDomain a) := by
    refine (hu.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contDiffOn fun _ hz => hz).mul ?_
    exact (Real.contDiff_cos.comp ((ContDiff.sum fun i _ => contDiff_const.mul
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (Fin.succ i))).add contDiff_const)).contDiffOn
  have hud : ∀ η ∈ a.times, DifferentiableAt ℝ u η := fun η hη =>
    (hu.contDiffAt (a.isOpen_times.mem_nhds hη)).differentiableAt (by simp)
  have hud' : ∀ η ∈ a.times, DifferentiableAt ℝ (deriv u) η := fun η hη =>
    ((hu.deriv_of_isOpen (m := ∞) a.isOpen_times (by simp)).contDiffAt
      (a.isOpen_times.mem_nhds hη)).differentiableAt (by simp)
  -- the derivatives of `χ`
  have key : ∀ y ∈ conformalDomain a,
      partialDeriv 0 (partialDeriv 0 χ) y - spatialLaplacian (n := 3) χ y
        = (deriv (deriv u) (y 0) + (∑ i, k i ^ 2) * u (y 0)) * standingWave k θ y := by
    intro y hy
    have d0 : partialDeriv 0 χ =ᶠ[𝓝 y] fun z => deriv u (z 0) * standingWave k θ z :=
      Filter.eventuallyEq_of_mem ((isOpen_conformalDomain a).mem_nhds hy) fun z hz => by
        refine (partialDeriv_time_mul_phase (y := z) k θ (hud _ hz) (Real.hasDerivAt_cos _)
          0).trans ?_
        simp [standingWave]
    have d00 : partialDeriv 0 (partialDeriv 0 χ) y
        = deriv (deriv u) (y 0) * standingWave k θ y := by
      rw [partialDeriv_congr d0]
      refine (partialDeriv_time_mul_phase k θ (hud' _ hy) (Real.hasDerivAt_cos _) 0).trans ?_
      simp [standingWave]
    have dd : ∀ i : Fin 3, partialDeriv i.succ (partialDeriv i.succ χ) y
        = -(k i ^ 2 * u (y 0) * standingWave k θ y) := by
      intro i
      have d1 : partialDeriv i.succ χ
          =ᶠ[𝓝 y] fun z => (-k i * u (z 0)) * Real.sin (∑ j : Fin 3, k j * z j.succ + θ) :=
        Filter.eventuallyEq_of_mem ((isOpen_conformalDomain a).mem_nhds hy) fun z hz => by
          refine (partialDeriv_time_mul_phase (y := z) k θ (hud _ hz) (Real.hasDerivAt_cos _)
            i.succ).trans ?_
          rw [ite_eq_right (Fin.succ_ne_zero i), Fin.cons_succ]
          ring
      rw [partialDeriv_congr d1]
      refine (partialDeriv_time_mul_phase (f := fun t => -k i * u t) k θ
        ((hud _ hy).const_mul _) (Real.hasDerivAt_sin _) i.succ).trans ?_
      rw [ite_eq_right (Fin.succ_ne_zero i), Fin.cons_succ, standingWave]
      ring
    rw [d00, spatialLaplacian, Finset.sum_congr rfl fun i _ => dd i, Finset.sum_neg_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have hE : ∀ y ∈ conformalDomain a,
      fieldOperator a μ (fun z => u (z 0) * standingWave k θ z / a.toFun (z 0)) y
        = a.toFun (y 0) * ((deriv (deriv u) (y 0)
          + modeCoefficient a μ (√(∑ i, k i ^ 2)) (y 0) * u (y 0)) * standingWave k θ y) := by
    intro y hy
    rw [show (fun z => u (z 0) * standingWave k θ z / a.toFun (z 0))
      = fun z => χ z / a.toFun (z 0) from rfl, fieldOperator_div_scaleFactor hχs hy, key y hy,
      modeCoefficient, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), hχ]
    ring
  constructor
  · intro h η hη
    -- a point where the wave does not vanish
    have hk2 : ∑ i, k i ^ 2 ≠ 0 := fun h0 => hk (funext fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (k i)).1 h0 i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff two_ne_zero |>.1 this)
    set y : Fin 4 → ℝ := Fin.cons η fun i => -θ * k i / ∑ j, k j ^ 2 with hy
    have hy0 : y 0 = η := rfl
    have hmem : y ∈ conformalDomain a := hη
    have hw : standingWave k θ y = 1 := by
      have : ∑ i : Fin 3, k i * y i.succ = -θ := by
        have e : ∀ i : Fin 3, k i * y i.succ = k i ^ 2 * (-θ / ∑ j, k j ^ 2) := fun i => by
          simp only [hy, Fin.cons_succ]
          ring
        rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_mul, mul_div_cancel₀ _ hk2]
      rw [standingWave, this, neg_add_cancel, Real.cos_zero]
    have := h y hmem
    rw [hE y hmem, hw, mul_one, hy0, mul_eq_zero] at this
    exact this.resolve_left (a.ne_zero hη)
  · intro h y hy
    rw [hE y hy, h (y 0) hy, zero_mul, mul_zero]

/-- **In the radiation era the massless waves are those of flat space**: for `a = C η` the term
`a''/a` vanishes and `u'' + k² u = 0`. -/
theorem modeCoefficient_linearScaleFactor {C : ℝ} (hC : 0 < C) (k η : ℝ) :
    modeCoefficient (linearScaleFactor C hC) 0 k η = k ^ 2 := by
  have h : deriv (deriv (linearScaleFactor C hC).toFun) η = 0 := by
    change deriv (deriv fun η => C * η) η = 0
    have : (deriv fun η : ℝ => C * η) = fun _ => C := funext fun s => by
      simp
    rw [this, deriv_const]
  rw [modeCoefficient, h]
  simp

end PhysicsMath.Relativity.Cosmology

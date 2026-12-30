module

public import PhysicsMath.Relativity.GravitationalWaves.Emission.Source

/-!
# The field of a stationary source: Newton's potential and the dragging of frames

For a source that does not depend on the time the retarded integral is Newton's potential
`N[f](x) = ∫ f(y)/(4π|x - y|) dy`. For matter at rest without stresses the metric is
`h_00 = h_ii = 2Φ/c²` with Newton's potential `Φ` of the density `ρ = T^00/c²`,
`ΔΦ = 4πGρ`. A stationary flow of momentum `T^0i` gives the field `h_0i = 2κ N[T^0i]`, which drags
inertial frames.

## Physical assumptions
- Those of `Emission/Source.lean`: Einstein's equation to first order with a given conserved
  source. The source is stationary.
- The signature is `(+,-,-,-)`.

## Main definitions
- `ConservedSource.IsStationary`, `ConservedSource.restingDust` (an example)

## Main results
- `ConservedSource.perturbation_zero_succ`: the field of a stationary flow
- `ConservedSource.perturbation_of_dust`: `h = (2Φ/c²) · 1`
- `ConservedSource.laplacian_newtonianPotential`: `ΔΦ = 4πGρ`

## Not covered
The geodesics in these fields (the Lense–Thirring precession).

## References
- A. Einstein, *Über Gravitationswellen*, Sitzungsber. K. Preuss. Akad. Wiss. (1918), 154
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff Real

namespace PhysicsMath.Relativity.GravitationalWaves

/-- The retarded potential of a function that does not depend on the time is Newton's
potential. -/
theorem retardedPotential_comp_tail (f : (Fin 3 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    retardedPotential (fun y => f (Fin.tail y)) x = newtonPotential f (Fin.tail x) := by
  rw [newtonPotential_eq_integral]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h : (Fin.tail (x - lightShift z) : Fin 3 → ℝ) = Fin.tail x - z := by
    funext i
    simp [Fin.tail, lightShift]
  simp only [h, smul_eq_mul]

namespace ConservedSource

variable {R : ℝ} (T : ConservedSource R)

/-- The source does not depend on the time `x⁰`. -/
def IsStationary : Prop :=
  ∀ x, T.stress x = T.stress (Fin.cons 0 (Fin.tail x))

/-- The component `T^μν` of a stationary source as a function on space. -/
noncomputable def spaceStress (μ ν : Fin 4) (y : Fin 3 → ℝ) : ℝ :=
  T.stress (Fin.cons 0 y) μ ν

variable {T}

theorem retardedPotential_stationary (h : T.IsStationary) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    retardedPotential (fun y => T.stress y μ ν) x
      = newtonPotential (T.spaceStress μ ν) (Fin.tail x) := by
  rw [← retardedPotential_comp_tail]
  exact congrArg (fun f => retardedPotential f x)
    (funext fun y => congrFun (congrFun (h y) μ) ν)

private theorem barField_stationary (h : T.IsStationary) (κ : ℝ) (x : Fin 4 → ℝ)
    (μ ν : Fin 4) :
    T.barField κ x μ ν = -2 * κ * (metricSign μ * metricSign ν)
      * newtonPotential (T.spaceStress μ ν) (Fin.tail x) := by
  rw [congrFun (T.barField_apply κ μ ν) x, retardedPotential_stationary h]

/-- **The field of a stationary flow**: `h_0i = 2κ N[T^0i]`, which drags inertial frames. -/
theorem perturbation_zero_succ (h : T.IsStationary) (κ : ℝ) (x : Fin 4 → ℝ) (i : Fin 3) :
    (T.perturbation κ).toFun x 0 i.succ
      = 2 * κ * newtonPotential (T.spaceStress 0 i.succ) (Fin.tail x) := by
  have hη : minkowskiMatrix 0 i.succ = 0 :=
    Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i).symm
  have s1 : metricSign i.succ = -1 := by fin_cases i <;> rfl
  have s0 : metricSign 0 = 1 := by simp [metricSign]
  change traceReverse minkowskiMatrix (T.barField κ x) 0 i.succ = _
  rw [traceReverse, Matrix.sub_apply, Matrix.smul_apply, hη, smul_zero, sub_zero,
    barField_stationary h, s0, s1]
  ring

/-- **The field of matter at rest without stresses**: with `κ = 8πG/c⁴` and Newton's potential
`Φ = -4πG N[ρ]` of the density `ρ = T^00/c²`, the perturbation is `h = (2Φ/c²) · 1`, that is
`h_00 = 2Φ/c²`, `h_ij = (2Φ/c²) δ_ij`, `h_0i = 0`. -/
theorem perturbation_of_dust (h : T.IsStationary)
    (hdust : ∀ x μ ν, (μ, ν) ≠ (0, 0) → T.stress x μ ν = 0) {G c : ℝ} (hc : c ≠ 0)
    (x : Fin 4 → ℝ) :
    (T.perturbation (8 * π * G / c ^ 4)).toFun x
      = (2 * (-(4 * π * G) * newtonPotential (fun y => T.spaceStress 0 0 y / c ^ 2)
          (Fin.tail x)) / c ^ 2) • 1 := by
  have hN : newtonPotential (fun y => T.spaceStress 0 0 y / c ^ 2) (Fin.tail x)
      = newtonPotential (T.spaceStress 0 0) (Fin.tail x) / c ^ 2 := by
    simp only [newtonPotential, ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  set N := newtonPotential (T.spaceStress 0 0) (Fin.tail x) with hNdef
  have hb : T.barField (8 * π * G / c ^ 4) x
      = Matrix.diagonal (Pi.single 0 (-2 * (8 * π * G / c ^ 4) * N)) := by
    ext μ ν
    rw [barField_stationary h]
    by_cases h0 : (μ, ν) = (0, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
      simp [metricSign, hNdef]
    · have hz : T.spaceStress μ ν = 0 := funext fun y => hdust _ μ ν h0
      have hn : newtonPotential (0 : (Fin 3 → ℝ) → ℝ) (Fin.tail x) = 0 := by
        simp [newtonPotential]
      rw [hz, hn, mul_zero, Matrix.diagonal_apply]
      split_ifs with hμ
      · subst hμ
        rw [Pi.single_eq_of_ne]
        rintro rfl
        exact h0 rfl
      · rfl
  have htr : (minkowskiMatrix⁻¹ * T.barField (8 * π * G / c ^ 4) x).trace
      = -2 * (8 * π * G / c ^ 4) * N := by
    rw [hb, minkowskiMatrix_inv, minkowskiMatrix, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_succ]
    simp [metricSign, Fin.succ_ne_zero]
  change traceReverse minkowskiMatrix (T.barField (8 * π * G / c ^ 4) x) = _
  rw [traceReverse, htr, hb, hN]
  have s1 : ∀ i : Fin 3, metricSign i.succ = -1 := fun i => by fin_cases i <;> rfl
  have s0 : metricSign 0 = 1 := by simp [metricSign]
  ext μ ν
  by_cases hμν : μ = ν
  · subst hμν
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, minkowskiMatrix,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    refine Fin.cases ?_ (fun i => ?_) μ
    · rw [Pi.single_eq_same, s0, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i), s1, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
  · rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, minkowskiMatrix,
      Matrix.diagonal_apply_ne _ hμν, Matrix.diagonal_apply_ne _ hμν, Matrix.one_apply_ne hμν,
      smul_zero, smul_zero, sub_zero]

/-- **Poisson's equation**: `Φ = -4πG N[ρ]` with `ρ = T^00/c²` solves `ΔΦ = 4πGρ`. -/
theorem laplacian_newtonianPotential (T : ConservedSource R) (G c : ℝ) (y : Fin 3 → ℝ) :
    laplacian (fun z => -(4 * π * G) * newtonPotential (fun w => T.spaceStress 0 0 w / c ^ 2) z) y
      = 4 * π * G * (T.spaceStress 0 0 y / c ^ 2) := by
  set ρ : (Fin 3 → ℝ) → ℝ := fun w => T.spaceStress 0 0 w / c ^ 2 with hρdef
  have hρ : ContDiff ℝ 2 ρ := by
    have h : ContDiff ℝ 2 fun w : Fin 3 → ℝ => (Fin.cons 0 w : Fin 4 → ℝ) :=
      contDiff_pi.2 fun μ => by
        refine Fin.cases ?_ (fun i => ?_) μ
        · simpa only [Fin.cons_zero] using contDiff_const
        · simp only [Fin.cons_succ]
          exact contDiff_pi.1 contDiff_id i
    exact ((T.smooth_of_two 0 0).comp h).div_const _
  have hρs : HasCompactSupport ρ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin 3 → ℝ) R) fun w hw => ?_
    rw [mem_closedBall_zero_iff, not_le] at hw
    have h0 := T.supported (Fin.cons 0 w) (by
      rw [Fin.tail_cons (α := fun _ => ℝ)]
      exact hw.trans_le (norm_le_radius w))
    simp only [hρdef, spaceStress, h0, Matrix.zero_apply, zero_div]
  have h := laplacian_newtonPotential hρ hρs y
  have h2 : ContDiff ℝ 2 (newtonPotential ρ) := contDiff_newtonPotential hρ hρs
  have e : laplacian (fun z => -(4 * π * G) * newtonPotential ρ z) y
      = -(4 * π * G) * laplacian (newtonPotential ρ) y := by
    have d1 : ∀ i, (partialDeriv i fun z => -(4 * π * G) * newtonPotential ρ z)
        = fun z => -(4 * π * G) * partialDeriv i (newtonPotential ρ) z := fun i =>
      funext fun z => partialDeriv_const_mul _ (h2.differentiable two_ne_zero z)
    simp only [laplacian, d1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => partialDeriv_const_mul _
      ((contDiff_partialDeriv (n := 1) h2).differentiable one_ne_zero y)
  rw [e, h]
  ring

/-! ### An example -/

/-- **An example of a stationary source**: dust at rest with the density `T^00` of a smooth bump
inside the ball of radius `4`. -/
noncomputable def restingDust : ConservedSource 4 where
  stress x := Matrix.single 0 0 (spaceBump (Fin.tail x))
  smooth μ ν := by
    have ht : ContDiff ℝ ∞ fun x : Fin 4 → ℝ => (Fin.tail x : Fin 3 → ℝ) :=
      contDiff_pi.2 fun k => contDiff_pi.1 contDiff_id k.succ
    by_cases h : (0 : Fin 4) = μ ∧ (0 : Fin 4) = ν
    · obtain ⟨rfl, rfl⟩ := h
      simpa only [Matrix.single_apply_same] using
        (show ContDiff ℝ ∞ fun x : Fin 4 → ℝ => spaceBump (Fin.tail x) from
          spaceBump.contDiff.comp ht)
    · simpa only [Matrix.single_apply_of_ne (h := h)] using contDiff_const
  symm x := Matrix.transpose_single 0 0 _
  supported x hx := by
    have h : spaceBump (Fin.tail x : Fin 3 → ℝ) = 0 := by
      refine spaceBump.zero_of_le_dist ?_
      rw [dist_zero_right]
      change (2 : ℝ) ≤ ‖(Fin.tail x : Fin 3 → ℝ)‖
      by_contra hc
      have h3 := radius_le_mul_norm (Fin.tail x : Fin 3 → ℝ)
      have h4 : √((3 : ℕ) : ℝ) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      have h5 := mul_le_mul h4 (not_le.1 hc).le (norm_nonneg _) (by norm_num)
      linarith
    rw [h, Matrix.single_zero]
  conserved x ν := by
    refine Finset.sum_eq_zero fun μ _ => ?_
    by_cases h : (0 : Fin 4) = μ ∧ (0 : Fin 4) = ν
    · obtain ⟨rfl, rfl⟩ := h
      simp only [Matrix.single_apply_same]
      -- the density does not depend on the time
      have hd : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => spaceBump (Fin.tail y)) x := by
        have ht : ContDiff ℝ 1 fun x : Fin 4 → ℝ => (Fin.tail x : Fin 3 → ℝ) :=
          contDiff_pi.2 fun k => contDiff_pi.1 contDiff_id k.succ
        exact (spaceBump.contDiff.comp ht).differentiable one_ne_zero x
      have hline : (fun s : ℝ => spaceBump (Fin.tail (x + s • Pi.single 0 1)))
          = fun _ => spaceBump (Fin.tail x) := by
        funext s
        congr 1
        funext i
        simp [Fin.tail, Fin.succ_ne_zero]
      rw [partialDeriv, ← hd.lineDeriv_eq_fderiv, lineDeriv, hline, deriv_const]
    · simp only [Matrix.single_apply_of_ne (h := h), partialDeriv_const]

theorem restingDust_isStationary : restingDust.IsStationary := fun x => by
  simp only [restingDust, Fin.tail_cons (α := fun _ => ℝ)]

/-- The example is dust, and it is not zero. -/
theorem restingDust_stress :
    (∀ x μ ν, (μ, ν) ≠ (0, 0) → restingDust.stress x μ ν = 0)
      ∧ restingDust.stress 0 0 0 = 1 := by
  refine ⟨fun x μ ν h => ?_, ?_⟩
  · exact Matrix.single_apply_of_ne (h := fun ⟨h1, h2⟩ => h (by rw [← h1, ← h2])) _ _ _ _ _
  · have h : spaceBump (Fin.tail (0 : Fin 4 → ℝ) : Fin 3 → ℝ) = 1 :=
      spaceBump.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right]
        have e : (Fin.tail (0 : Fin 4 → ℝ) : Fin 3 → ℝ) = 0 := rfl
        rw [e, norm_zero]
        exact spaceBump.rIn_pos.le)
    simp only [restingDust, Matrix.single_apply_same, h]

end ConservedSource

end PhysicsMath.Relativity.GravitationalWaves

module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.Electromagnetism.Maxwell.Wave
public import PhysicsMath.Electromagnetism.MovingCharge.Fields
public import PhysicsMath.Mathematics.RetardedPotential

/-!
# The potentials of a moving charge solve Maxwell's equations with the charge as the source

A point charge `q` on the path `r` has the current `J^μ = q (1, r'(t)) δ³(x - r(t))`, which is not
a function. The equations `∂_μ F^μν = J^ν` are therefore stated in the weak form: they are
multiplied with a test function `ψ` and integrated over spacetime, and the derivatives are moved to
`ψ`,
`∫ (A^ν □ψ - ∂_μ∂^ν ψ A^μ) d⁴x = q ∫ (1, r'(t))^ν ψ(t, r(t)) dt`.
The potential of Liénard and Wiechert is locally integrable and solves these equations; it also is
in the Lorenz gauge, `∂_μ A^μ = 0`, in the same sense.

The proof substitutes `x = (t + |z|, r(t) + z)`, which covers the events away from the path once:
`t` is the retarded time and `z` the retarded separation. The Jacobian determinant is
`κ = 1 - n·v`, which cancels the `κ` in the potential, so that the potential of the moving charge
is reduced to the Newton kernel `1/(4π|z|)` on each light cone.

## Physical assumptions
- None beyond the Maxwell theory. The path `r` and the charge `q` describe the system; the path is
  slower than light by a fixed margin.

## Main definitions
- `SolvesPointChargeMaxwell q r A`: the field equations with the point charge as the source
- `coneMap r`: the substitution `(t, z) ↦ (t + |z|, r(t) + z)`

## Main results
- `locallyIntegrable_movingPotential`
- `integral_movingPotential_mul_dalembertian`: `□ A^μ = J^μ`
- `integral_movingPotential_lorenz`: `∂_μ A^μ = 0`
- `solvesPointChargeMaxwell_movingPotential`

## Not covered
- Uniqueness: other solutions differ by solutions without sources.

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §63
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., ch. 14
-/

@[expose] public section

open MeasureTheory Set Filter Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell PhysicsMath.Electromagnetism.Electrostatics
open scoped Topology ContDiff Real

namespace PhysicsMath.Electromagnetism.MovingCharge

variable {r : ℝ → Space} {β q : ℝ}

/-- The potential `A` solves Maxwell's equations `∂_μ F^μν = J^ν` in the weak form, with the
current of a point charge `q` on the path `r`. -/
structure SolvesPointChargeMaxwell (q : ℝ) (r : ℝ → Space) (A : Potential) : Prop where
  locallyIntegrable : ∀ μ, LocallyIntegrable fun x => A x μ
  equation : ∀ ψ : FourVector → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → ∀ ν,
    ∫ x, (metricSign ν * A x ν * dalembertian ψ x
        - metricSign ν * ∑ μ, metricSign μ * A x μ * partialDeriv μ (partialDeriv ν ψ) x)
      = q * ∫ t, (Fin.cons 1 (deriv r t) : FourVector) ν * ψ (Fin.cons t (r t))

/-! ### The substitution -/

/-- The event at which the signal arrives that leaves the charge at the time `y⁰` and travels by
the spatial vector `z` of `y`: `(t, z) ↦ (t + |z|, r(t) + z)`. -/
noncomputable def coneMap (r : ℝ → Space) (y : FourVector) : FourVector :=
  Fin.cons (y 0 + radius (spatial y)) (r (y 0) + spatial y)

theorem spatial_coneMap (r : ℝ → Space) (y : FourVector) :
    spatial (coneMap r y) = r (y 0) + spatial y :=
  spatial_cons _ _

theorem SlowerThanLight.retardedTime_coneMap (h : SlowerThanLight r β) (y : FourVector) :
    retardedTime r (coneMap r y) = y 0 := by
  refine h.retardedTime_eq ?_
  have h0 : coneMap r y 0 = y 0 + radius (spatial y) := by simp only [coneMap, Fin.cons_zero]
  rw [spatial_coneMap, h0, add_sub_cancel_left, add_sub_cancel_left]

theorem SlowerThanLight.retardedSeparation_coneMap (h : SlowerThanLight r β) (y : FourVector) :
    retardedSeparation r (coneMap r y) = spatial y := by
  rw [retardedSeparation, h.retardedTime_coneMap, spatial_coneMap, add_sub_cancel_left]

theorem SlowerThanLight.injective_coneMap (h : SlowerThanLight r β) :
    Function.Injective (coneMap r) := by
  intro a b hab
  have h1 : a 0 = b 0 := by
    rw [← h.retardedTime_coneMap a, hab, h.retardedTime_coneMap]
  have h2 : spatial a = spatial b := by
    rw [← h.retardedSeparation_coneMap a, hab, h.retardedSeparation_coneMap]
  rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b]
  exact congrArg₂ Fin.cons h1 h2

/-- The substitution covers exactly the events away from the path. -/
theorem SlowerThanLight.image_coneMap (h : SlowerThanLight r β) :
    coneMap r '' {y | spatial y ≠ 0} = {x | spatial x ≠ r (x 0)} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ heq
    have h1 : retardedTime r (coneMap r y) = coneMap r y 0 := by
      refine h.retardedTime_eq ?_
      rw [heq, sub_self, sub_self, radius_zero]
    refine hy ?_
    rw [← h.retardedSeparation_coneMap y, retardedSeparation, h1, heq, sub_self]
  · intro hx
    refine ⟨Fin.cons (retardedTime r x) (retardedSeparation r x), ?_, ?_⟩
    · simpa using h.retardedSeparation_ne_zero hx
    · have h1 := h.radius_retardedSeparation x
      simp only [coneMap, Fin.cons_zero, spatial_cons, h1, add_sub_cancel]
      rw [retardedSeparation, add_sub_cancel]
      exact Fin.cons_self_tail x

/-- The matrix of the derivative of `coneMap`. -/
private def coneMatrix (n v : Space) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, n 0, n 1, n 2; v 0, 1, 0, 0; v 1, 0, 1, 0; v 2, 0, 0, 1]

private theorem det_coneMatrix (n v : Space) : (coneMatrix n v).det = 1 - n ⬝ᵥ v := by
  simp [coneMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, dotProduct, Fin.succAbove]
  ring

private noncomputable def coneDeriv (n v : Space) : FourVector →L[ℝ] FourVector :=
  LinearMap.toContinuousLinearMap (coneMatrix n v).mulVecLin

private theorem det_coneDeriv (n v : Space) : (coneDeriv n v).det = 1 - n ⬝ᵥ v := by
  rw [coneDeriv, ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap,
    Matrix.det_mulVecLin, det_coneMatrix]

private theorem coneDeriv_apply (n v : Space) (w : FourVector) :
    coneDeriv n v w = Fin.cons (w 0 + n ⬝ᵥ spatial w) (w 0 • v + spatial w) := by
  have s1 : (1 : Fin 3).succ = 2 := rfl
  have s2 : (2 : Fin 3).succ = 3 := rfl
  funext μ
  rw [coneDeriv, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp [coneMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, s1, s2]
  · rw [Fin.cons_succ]
    fin_cases i <;>
      simp [coneMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, s1, s2, mul_comm]

private theorem SlowerThanLight.hasFDerivAt_coneMap (h : SlowerThanLight r β) {y : FourVector}
    (hy : spatial y ≠ 0) :
    HasFDerivAt (coneMap r)
      (coneDeriv ((radius (spatial y))⁻¹ • spatial y) (deriv r (y 0))) y := by
  refine hasFDerivAt_pi'' fun μ => ?_
  have h0 : HasFDerivAt (fun y : FourVector => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
  have hR : HasFDerivAt (fun y : FourVector => radius (spatial y))
      (((radius (spatial y))⁻¹ • ∑ i, spatial y i
        • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp spatial) y :=
    (hasFDerivAt_radius hy).comp y spatial.hasFDerivAt
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp only [coneMap, Fin.cons_zero]
    refine (h0.add hR).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      coneDeriv_apply, Fin.cons_zero, _root_.smul_apply, _root_.sum_apply, dotProduct,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  · have h1 : HasFDerivAt (fun y : FourVector => r (y 0) i)
        (deriv r (y 0) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) y := by
      have h2 := (hasDerivAt_pi.1 (h.differentiable (y 0)).hasDerivAt i).comp_hasFDerivAt y h0
      exact h2
    simp only [coneMap, Fin.cons_succ, Pi.add_apply, spatial_apply]
    refine (h1.add
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ).hasFDerivAt
        ).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.comp_apply, coneDeriv_apply, Fin.cons_succ, Pi.add_apply,
      Pi.smul_apply, spatial_apply, smul_eq_mul, mul_comm]

/-! ### The path and the light cones have measure zero -/

private theorem volume_path (h : SlowerThanLight r β) :
    volume {x : FourVector | spatial x = r (x 0)} = 0 := by
  have hm := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have hg : MeasurableSet {p : ℝ × Space | p.2 = r p.1} :=
    (isClosed_eq continuous_snd (h.differentiable.continuous.comp continuous_fst)).measurableSet
  have h0 : volume {p : ℝ × Space | p.2 = r p.1} = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hg]
    have e : ∀ t : ℝ, Prod.mk t ⁻¹' {p : ℝ × Space | p.2 = r p.1} = {r t} := fun t => rfl
    simp [e]
  exact (hm.measure_preimage hg.nullMeasurableSet).trans h0

private theorem volume_spatial_eq_zero : volume {y : FourVector | spatial y = 0} = 0 :=
  volume_path (r := fun _ => 0) (β := 0)
    ⟨contDiff_const, one_pos, fun t => by simp⟩

/-! ### The integral of the potential against a function -/

theorem integral_fourVector (f : FourVector → ℝ) :
    ∫ y, f y = ∫ p : ℝ × Space, f (Fin.cons p.1 p.2) := by
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  rw [← hm.integral_comp' f]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

theorem integrable_fourVector_iff (f : FourVector → ℝ) :
    Integrable f ↔ Integrable fun p : ℝ × Space => f (Fin.cons p.1 p.2) := by
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  rw [← hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  simp [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

/-- Only times of emission and separations from a bounded set reach a bounded set of events. -/
theorem SlowerThanLight.exists_bound_coneMap (h : SlowerThanLight r β) {g : FourVector → ℝ}
    (hg : HasCompactSupport g) :
    ∃ T : ℝ, ∀ (t : ℝ) (z : Space), g (coneMap r (Fin.cons t z)) ≠ 0 →
      |t| ≤ T ∧ radius z ≤ T := by
  obtain ⟨M, hM⟩ := hg.isCompact.exists_bound_of_continuousOn
    (f := fun x : FourVector => |x 0| + radius (spatial x))
    (((continuous_apply 0).abs.add (continuous_radius.comp spatial.continuous)).continuousOn)
  set T := (2 * |M| + radius (r 0)) / (1 - β) with hT
  have hpos := sub_pos.2 h.lt_one
  refine ⟨max T (|M| + radius (r 0) + β * T), fun t z hne => ?_⟩
  have h1 := hM _ (subset_tsupport _ hne)
  have h2 : coneMap r (Fin.cons t z) 0 = t + radius z := by
    simp [coneMap]
  have h3 : spatial (coneMap r (Fin.cons t z)) = r t + z := by
    rw [spatial_coneMap, spatial_cons, Fin.cons_zero]
  rw [h2, h3, Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (radius_nonneg _))] at h1
  have h4 : |t + radius z| ≤ |M| :=
    (le_add_of_nonneg_right (radius_nonneg _)).trans (h1.trans (le_abs_self _))
  have h5 : radius (r t + z) ≤ |M| :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (h1.trans (le_abs_self _))
  have h6 := radius_sub_le_radius_sub (r t + z) (r t)
  have h6' := radius_add_le (r t + z) (-r t)
  rw [add_neg_cancel_comm, radius_neg] at h6'
  have h7 := radius_add_le (r t - r 0) (r 0)
  rw [sub_add_cancel] at h7
  have h8 := h.radius_sub_le 0 t
  rw [sub_zero] at h8
  have h9 : radius z ≤ |M| + radius (r 0) + β * |t| := by linarith
  have h10 := abs_le.1 h4
  have hz := radius_nonneg z
  have h11 : |t| ≤ T := by
    rw [hT, le_div_iff₀ hpos]
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0]
      have h12 : t ≤ |M| := by linarith
      nlinarith [mul_nonneg h0 h.nonneg, radius_nonneg (r 0), abs_nonneg M]
    · rw [abs_of_nonpos h0] at h9 ⊢
      nlinarith
  refine ⟨h11.trans (le_max_left _ _), h9.trans (le_trans ?_ (le_max_right _ _))⟩
  have := mul_le_mul_of_nonneg_left h11 h.nonneg
  linarith

/-- The Newton kernel times a function of `(t, z)` of bounded support is integrable. -/
private theorem integrable_newtonKernel_cone {F : ℝ × Space → ℝ} (hF : Continuous F) {T : ℝ}
    (hT : ∀ p, F p ≠ 0 → |p.1| ≤ T ∧ radius p.2 ≤ T) :
    Integrable fun p : ℝ × Space => newtonKernel p.2 * F p := by
  set I := Icc (-T) T with hI
  set K := Metric.closedBall (0 : Space) T with hK
  have hsub : ∀ p, F p ≠ 0 → p ∈ I ×ˢ K := fun p hp => by
    obtain ⟨h1, h2⟩ := hT p hp
    refine ⟨abs_le.1 h1, ?_⟩
    rw [hK, mem_closedBall_zero_iff]
    exact (norm_le_radius _).trans h2
  have hKc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hKc).exists_bound_of_continuousOn
    (s := I ×ˢ K) hF.continuousOn
  have hprod : Integrable (fun p : ℝ × Space =>
      I.indicator (fun _ => (1 : ℝ)) p.1 * K.indicator (fun z => newtonKernel z * C) p.2) := by
    refine Integrable.mul_prod ?_ (integrable_indicator_newtonKernel hKc C)
    exact (integrableOn_const (by rw [hI]; exact measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  refine hprod.mono' ((measurable_newtonKernel.comp measurable_snd).mul
    hF.measurable).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  by_cases hp : p ∈ I ×ˢ K
  · rw [indicator_of_mem hp.1, indicator_of_mem hp.2, one_mul, norm_mul,
      Real.norm_of_nonneg (newtonKernel_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hC p hp) (newtonKernel_nonneg _)
  · have h0 : F p = 0 := not_not.1 fun h0 => hp (hsub p h0)
    have h1 : 0 ≤ I.indicator (fun _ => (1 : ℝ)) p.1
        * K.indicator (fun z => newtonKernel z * C) p.2 := by
      by_cases h2 : p.1 ∈ I
      · have h3 : p.2 ∉ K := fun h3 => hp ⟨h2, h3⟩
        rw [indicator_of_notMem h3, mul_zero]
      · rw [indicator_of_notMem h2, zero_mul]
    rwa [h0, mul_zero, norm_zero]

/-- The contravariant component `A^μ = η^μμ A_μ` of the potential on a light cone. -/
private theorem contravariant_coneMap (h : SlowerThanLight r β) (q : ℝ) {y : FourVector}
    (hy : spatial y ≠ 0) (μ : Fin 4) :
    (1 - ((radius (spatial y))⁻¹ • spatial y) ⬝ᵥ deriv r (y 0))
        * (metricSign μ * movingPotential q r (coneMap r y) μ)
      = q * (newtonKernel (spatial y) * (Fin.cons 1 (deriv r (y 0)) : FourVector) μ) := by
  have hx : spatial (coneMap r y) ≠ r (coneMap r y 0) := by
    have : coneMap r y ∈ coneMap r '' {y | spatial y ≠ 0} := mem_image_of_mem _ hy
    rwa [h.image_coneMap] at this
  have hD := h.retardedDistance_eq hx
  have hκ := h.dopplerFactor_pos hx
  have hR := (radius_pos hy).ne'
  have hn : retardedDirection r (coneMap r y) = (radius (spatial y))⁻¹ • spatial y := by
    rw [retardedDirection, h.retardedSeparation_coneMap]
  have hk : dopplerFactor r (coneMap r y)
      = 1 - ((radius (spatial y))⁻¹ • spatial y) ⬝ᵥ deriv r (y 0) := by
    rw [dopplerFactor, hn, h.retardedTime_coneMap]
  rw [hk, h.retardedSeparation_coneMap] at hD
  rw [hk] at hκ
  have key : metricSign μ * movingPotential q r (coneMap r y) μ
      = q / (4 * π * retardedDistance r (coneMap r y))
        * (Fin.cons 1 (deriv r (y 0)) : FourVector) μ := by
    refine Fin.cases ?_ (fun i => ?_) μ
    · simp [movingPotential, metricSign]
    · have hs : metricSign i.succ = -1 := by fin_cases i <;> rfl
      simp only [movingPotential, Fin.cons_succ, hs, h.retardedTime_coneMap]
      ring
  rw [key, hD, newtonKernel]
  have h1 := hκ.ne'
  have := Real.pi_pos.ne'
  generalize 1 - ((radius (spatial y))⁻¹ • spatial y) ⬝ᵥ deriv r (y 0) = k at h1 ⊢
  field_simp

/-- The integral of `A^μ g` is the integral over the times of emission and the light cones. -/
theorem SlowerThanLight.integral_movingPotential_mul (h : SlowerThanLight r β) (q : ℝ)
    {g : FourVector → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g) (μ : Fin 4) :
    Integrable (fun x => metricSign μ * movingPotential q r x μ * g x) ∧
      Integrable (fun p : ℝ × Space => newtonKernel p.2
        * ((Fin.cons 1 (deriv r p.1) : FourVector) μ * g (coneMap r (Fin.cons p.1 p.2)))) ∧
      ∫ x, metricSign μ * movingPotential q r x μ * g x
        = q * ∫ p : ℝ × Space, newtonKernel p.2
          * ((Fin.cons 1 (deriv r p.1) : FourVector) μ * g (coneMap r (Fin.cons p.1 p.2))) := by
  set w : ℝ → FourVector := fun t => Fin.cons 1 (deriv r t) with hw
  have hwc : Continuous fun t => w t μ := by
    refine Fin.cases ?_ (fun i => ?_) μ
    · exact continuous_const
    · exact (continuous_apply i).comp (h.contDiff.continuous_deriv one_le_two)
  have hcone : Continuous fun p : ℝ × Space => coneMap r (Fin.cons p.1 p.2) := by
    simp only [coneMap, Fin.cons_zero, spatial_cons]
    exact (continuous_fst.add (continuous_radius.comp continuous_snd)).finCons
      ((h.differentiable.continuous.comp continuous_fst).add continuous_snd)
  obtain ⟨T, hT⟩ := h.exists_bound_coneMap hgs
  have hint : Integrable fun p : ℝ × Space => newtonKernel p.2
      * (w p.1 μ * g (coneMap r (Fin.cons p.1 p.2))) :=
    integrable_newtonKernel_cone ((hwc.comp continuous_fst).mul (hg.comp hcone))
      fun p hp => hT p.1 p.2 (right_ne_zero_of_mul hp)
  set G : FourVector → ℝ := fun y =>
    newtonKernel (spatial y) * (w (y 0) μ * g (coneMap r y)) with hG
  have hGint : Integrable G := by
    rw [integrable_fourVector_iff]
    simpa only [hG, spatial_cons, Fin.cons_zero] using hint
  have hGeq : ∫ y, G y = ∫ p : ℝ × Space, newtonKernel p.2
      * (w p.1 μ * g (coneMap r (Fin.cons p.1 p.2))) := by
    rw [integral_fourVector]
    simp only [hG, spatial_cons, Fin.cons_zero]
  set s : Set FourVector := {y | spatial y ≠ 0} with hs
  have hsm : MeasurableSet s :=
    (isOpen_ne_fun spatial.continuous continuous_const).measurableSet
  have hsae : ∀ᵐ y : FourVector, y ∈ s :=
    measure_eq_zero_iff_ae_notMem.1 volume_spatial_eq_zero |>.mono fun y hy => hy
  have htae : ∀ᵐ x : FourVector, x ∈ coneMap r '' s := by
    rw [hs, h.image_coneMap]
    exact measure_eq_zero_iff_ae_notMem.1 (volume_path h) |>.mono fun y hy => hy
  have hrs := Measure.restrict_eq_self_of_ae_mem hsae
  have hrt := Measure.restrict_eq_self_of_ae_mem htae
  set f' : FourVector → FourVector →L[ℝ] FourVector := fun y =>
    coneDeriv ((radius (spatial y))⁻¹ • spatial y) (deriv r (y 0))
  have hf' : ∀ y ∈ s, HasFDerivWithinAt (coneMap r) (f' y) s y := fun y hy =>
    (h.hasFDerivAt_coneMap hy).hasFDerivWithinAt
  set F : FourVector → ℝ := fun x => metricSign μ * movingPotential q r x μ * g x with hF
  have hpt : ∀ y ∈ s, |(f' y).det| • F (coneMap r y) = q * G y := by
    intro y hy
    have hx : spatial (coneMap r y) ≠ r (coneMap r y 0) := by
      have : coneMap r y ∈ coneMap r '' {y | spatial y ≠ 0} := mem_image_of_mem _ hy
      rwa [h.image_coneMap] at this
    have hpos : 0 < 1 - ((radius (spatial y))⁻¹ • spatial y) ⬝ᵥ deriv r (y 0) := by
      have := h.dopplerFactor_pos hx
      rwa [dopplerFactor, retardedDirection, h.retardedSeparation_coneMap,
        h.retardedTime_coneMap] at this
    have h1 := contravariant_coneMap h q hy μ
    have hdet : (f' y).det = 1 - ((radius (spatial y))⁻¹ • spatial y) ⬝ᵥ deriv r (y 0) :=
      det_coneDeriv _ _
    rw [hdet, abs_of_pos hpos, smul_eq_mul]
    simp only [hF, hG, hw]
    linear_combination g (coneMap r y) * h1
  have hae : (fun y => |(f' y).det| • F (coneMap r y)) =ᵐ[volume.restrict s] fun y => q * G y :=
    (ae_restrict_iff' hsm).2 (ae_of_all _ hpt)
  have hFint : Integrable F := by
    have := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hsm hf'
      h.injective_coneMap.injOn F).2 ((hGint.const_mul q).integrableOn.congr_fun_ae hae.symm)
    rwa [IntegrableOn, hrt] at this
  refine ⟨hFint, hint, ?_⟩
  have hch := integral_image_eq_integral_abs_det_fderiv_smul volume hsm hf'
    h.injective_coneMap.injOn F
  rw [hrt, integral_congr_ae hae, hrs, integral_const_mul, hGeq] at hch
  exact hch

/-- The potential of a moving charge is locally integrable, also on the path. -/
theorem SlowerThanLight.locallyIntegrable_movingPotential (h : SlowerThanLight r β) (q : ℝ)
    (μ : Fin 4) : LocallyIntegrable fun x => movingPotential q r x μ := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  obtain ⟨g, hg1, -, hgs, hg01⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty K)
  have h1 := ((h.integral_movingPotential_mul q g.continuous hgs μ).1.const_mul
    (metricSign μ)).integrableOn (s := K)
  refine h1.congr_fun (fun x hx => ?_) hK.measurableSet
  have h2 : g x = 1 := hg1 hx
  dsimp only
  rw [h2, mul_one, ← mul_assoc, metricSign_mul_self, one_mul]

/-! ### The equations -/

/-- **The wave equation with the charge as the source**, `□ A^μ = J^μ`, in the weak form. -/
theorem SlowerThanLight.integral_movingPotential_mul_dalembertian (h : SlowerThanLight r β)
    (q : ℝ) {ψ : FourVector → ℝ} (hψ : ContDiff ℝ 2 ψ) (hs : HasCompactSupport ψ) (μ : Fin 4) :
    ∫ x, metricSign μ * movingPotential q r x μ * dalembertian ψ x
      = q * ∫ t, (Fin.cons 1 (deriv r t) : FourVector) μ * ψ (Fin.cons t (r t)) := by
  have hc : Continuous (dalembertian ψ) := continuous_finsetSum _ fun κ _ =>
    continuous_const.mul (continuous_partialDeriv (contDiff_partialDeriv (n := 1) hψ))
  have hcs : HasCompactSupport (dalembertian ψ) := by
    refine HasCompactSupport.intro hs.isCompact fun x hx => ?_
    refine Finset.sum_eq_zero fun κ _ => ?_
    have h1 : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    have h2 : partialDeriv κ ψ =ᶠ[𝓝 x] fun _ => 0 := h1.eventuallyEq_nhds.mono fun y hy => by
      rw [partialDeriv, hy.fderiv_eq]
      simp
    rw [partialDeriv, h2.fderiv_eq]
    simp
  obtain ⟨-, hint, he⟩ := h.integral_movingPotential_mul q hc hcs μ
  rw [he, Measure.volume_eq_prod, integral_prod _ (by rwa [Measure.volume_eq_prod] at hint)]
  refine congrArg (q * ·) (integral_congr_ae (ae_of_all _ fun t => ?_))
  set c : FourVector := Fin.cons t (r t) with hcdef
  set g : FourVector → ℝ := fun y => ψ (y + c) with hg
  have hg2 : ContDiff ℝ 2 g := hψ.comp (contDiff_id.add contDiff_const)
  obtain ⟨M, hM⟩ := hs.isCompact.exists_bound_of_continuousOn
    (f := fun x : FourVector => radius (spatial x))
    (continuous_radius.comp spatial.continuous).continuousOn
  have hgs : SpatiallySupported g (M + radius (r t)) := by
    intro y hy
    by_contra hne
    have h1 := hM _ (subset_tsupport _ hne)
    have h2 : spatial (y + c) = spatial y + r t := by
      rw [map_add, hcdef, spatial_cons]
    rw [h2, Real.norm_of_nonneg (radius_nonneg _)] at h1
    have h3 := radius_add_le (spatial y + r t) (-r t)
    rw [add_neg_cancel_right, radius_neg] at h3
    have h4 : (Fin.tail y : Space) = spatial y := rfl
    rw [h4] at hy
    linarith
  have hshift : ∀ (f : FourVector → ℝ) (κ : Fin 4),
      partialDeriv κ (fun y => f (y + c)) = fun y => partialDeriv κ f (y + c) := by
    intro f κ
    funext y
    rw [partialDeriv, fderiv_comp_add_right, partialDeriv]
  have hw : ∀ z : Space, waveDefect g (lightShift z)
      = -dalembertian ψ (coneMap r (Fin.cons t z)) := by
    intro z
    have e : lightShift z + c = coneMap r (Fin.cons t z) := by
      funext ν
      refine Fin.cases ?_ (fun i => ?_) ν
      · simp [lightShift, coneMap, hcdef, add_comm]
      · simp [lightShift, coneMap, hcdef, add_comm]
    have s1 : (1 : Fin 3).succ = 2 := rfl
    have s2 : (2 : Fin 3).succ = 3 := rfl
    simp only [waveDefect, dalembertian, hg, hshift, e, Fin.sum_univ_four, Fin.sum_univ_three,
      Fin.succ_zero_eq_one, s1, s2]
    simp [metricSign]
    ring
  have key := integral_newtonKernel_mul_wave hg2 hgs
  simp only [hw, mul_neg, integral_neg, neg_inj] at key
  have h0 : g 0 = ψ c := by rw [hg]; simp only [zero_add]
  rw [h0] at key
  have e : ∀ z : Space, newtonKernel z * ((Fin.cons 1 (deriv r t) : FourVector) μ
        * dalembertian ψ (coneMap r (Fin.cons t z)))
      = (Fin.cons 1 (deriv r t) : FourVector) μ
        * (newtonKernel z * dalembertian ψ (coneMap r (Fin.cons t z))) := fun z => by ring
  dsimp only
  rw [integral_congr_ae (ae_of_all _ e), integral_const_mul, key, hcdef]

/-- **The Lorenz gauge condition** `∂_μ A^μ = 0`, in the weak form. -/
theorem SlowerThanLight.integral_movingPotential_lorenz (h : SlowerThanLight r β) (q : ℝ)
    {ψ : FourVector → ℝ} (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    ∫ x, ∑ μ, metricSign μ * movingPotential q r x μ * partialDeriv μ ψ x = 0 := by
  have hA := fun μ => h.integral_movingPotential_mul q (continuous_partialDeriv (i := μ) hψ)
    (hasCompactSupport_partialDeriv hs) μ
  rw [integral_finsetSum _ fun μ _ => (hA μ).1]
  simp only [fun μ => (hA μ).2.2]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun μ _ => (hA μ).2.1]
  set F : ℝ × Space → ℝ := fun p => ∑ μ, newtonKernel p.2
    * ((Fin.cons 1 (deriv r p.1) : FourVector) μ
      * partialDeriv μ ψ (coneMap r (Fin.cons p.1 p.2))) with hF
  have hFint : Integrable F := integrable_finsetSum _ fun μ _ => (hA μ).2.1
  suffices ∫ p, F p = 0 by rw [this, mul_zero]
  rw [Measure.volume_eq_prod, integral_prod_symm _ (by rwa [Measure.volume_eq_prod] at hFint)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
  have hr : ∀ t, HasDerivAt (fun t => coneMap r (Fin.cons t z))
      (Fin.cons 1 (deriv r t)) t := by
    intro t
    refine hasDerivAt_pi.2 fun ν => ?_
    refine Fin.cases ?_ (fun i => ?_) ν
    · simp only [coneMap, Fin.cons_zero, spatial_cons]
      exact (hasDerivAt_id' t).add_const _
    · simp only [coneMap, Fin.cons_zero, Fin.cons_succ, spatial_cons, Pi.add_apply]
      exact (hasDerivAt_pi.1 (h.differentiable t).hasDerivAt i).add_const _
  have hd : ∀ t, HasDerivAt (fun t => ψ (coneMap r (Fin.cons t z)))
      (∑ μ, (Fin.cons 1 (deriv r t) : FourVector) μ
        * partialDeriv μ ψ (coneMap r (Fin.cons t z))) t := by
    intro t
    have h1 := (hψ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hr t)
    refine h1.congr_deriv ?_
    rw [fderiv_apply_eq_sum]
    rfl
  have hcurve : Continuous fun t => coneMap r (Fin.cons t z) :=
    continuous_iff_continuousAt.2 fun t => (hr t).continuousAt
  obtain ⟨T, hT⟩ := h.exists_bound_coneMap hs
  have hsupp : HasCompactSupport fun t => ψ (coneMap r (Fin.cons t z)) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T)) fun t ht => ?_
    by_contra hne
    exact ht (abs_le.1 (hT t z hne).1)
  have hd'c : Continuous fun t => ∑ μ, (Fin.cons 1 (deriv r t) : FourVector) μ
      * partialDeriv μ ψ (coneMap r (Fin.cons t z)) := by
    refine continuous_finsetSum _ fun μ _ => ?_
    refine Continuous.mul ?_ ((continuous_partialDeriv hψ).comp hcurve)
    refine Fin.cases ?_ (fun i => ?_) μ
    · exact continuous_const
    · exact (continuous_apply i).comp (h.contDiff.continuous_deriv one_le_two)
  have hd's : HasCompactSupport fun t => ∑ μ, (Fin.cons 1 (deriv r t) : FourVector) μ
      * partialDeriv μ ψ (coneMap r (Fin.cons t z)) := by
    have : deriv (fun t => ψ (coneMap r (Fin.cons t z))) = fun t =>
        ∑ μ, (Fin.cons 1 (deriv r t) : FourVector) μ
          * partialDeriv μ ψ (coneMap r (Fin.cons t z)) := funext fun t => (hd t).deriv
    rw [← this]
    exact hsupp.deriv
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd
    (hd'c.integrable_of_hasCompactSupport hd's)
    ((continuous_iff_continuousAt.2 fun t =>
      (hd t).continuousAt).integrable_of_hasCompactSupport hsupp)
  simp only [hF, ← Finset.mul_sum, integral_const_mul, h0, mul_zero, Pi.zero_apply]

/-- **The Liénard–Wiechert potential solves Maxwell's equations** with the moving point charge as
the source. -/
theorem SlowerThanLight.solvesPointChargeMaxwell_movingPotential (h : SlowerThanLight r β)
    (q : ℝ) : SolvesPointChargeMaxwell q r (movingPotential q r) := by
  refine ⟨h.locallyIntegrable_movingPotential q, fun ψ hψ hs ν => ?_⟩
  have hd : ContDiff ℝ 1 (partialDeriv ν ψ) := contDiff_partialDeriv (n := 1) hψ
  have hds : HasCompactSupport (partialDeriv ν ψ) := hasCompactSupport_partialDeriv hs
  have hL := h.integral_movingPotential_lorenz q hd hds
  have hc : Continuous (dalembertian ψ) := continuous_finsetSum _ fun κ _ =>
    continuous_const.mul (continuous_partialDeriv (contDiff_partialDeriv (n := 1) hψ))
  have hcs : HasCompactSupport (dalembertian ψ) := by
    refine HasCompactSupport.intro hs.isCompact fun x hx => ?_
    refine Finset.sum_eq_zero fun κ _ => ?_
    have h1 : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    have h2 : partialDeriv κ ψ =ᶠ[𝓝 x] fun _ => 0 := h1.eventuallyEq_nhds.mono fun y hy => by
      rw [partialDeriv, hy.fderiv_eq]
      simp
    rw [partialDeriv, h2.fderiv_eq]
    simp
  have i1 := (h.integral_movingPotential_mul q hc hcs ν).1
  have i2 : Integrable fun x => ∑ μ, metricSign μ * movingPotential q r x μ
      * partialDeriv μ (partialDeriv ν ψ) x :=
    integrable_finsetSum _ fun μ _ => (h.integral_movingPotential_mul q
      (continuous_partialDeriv hd) (hasCompactSupport_partialDeriv hds) μ).1
  rw [integral_sub i1 (i2.const_mul _), integral_const_mul, hL, mul_zero, sub_zero]
  exact h.integral_movingPotential_mul_dalembertian q hψ hs ν

end PhysicsMath.Electromagnetism.MovingCharge

module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.GaugeTheory.Monopoles.Ansatz
public import PhysicsMath.Mathematics.RadialIntegralThree
public import PhysicsMath.Mathematics.SinhProfiles

/-!
# The monopole of Prasad and Sommerfield

With `H = λr coth λr - 1` and `K = λr/sinh λr` the ansatz of `Ansatz.lean` solves the equation
`B = -DΦ` of Bogomolny. The potential is smooth, also at the centre; it is self-dual, so it solves
the Euclidean Yang-Mills equations. The energy density times `r²` is `d/dr [(1 - K²) H/r]`, and the
energy is `4πλ/g²`. With the vacuum value `v = λ/g` of the Higgs field this is `4πv/g`. Far away
`|Φ| → λ` and the magnetic field along `Φ` tends to `-v̂/r²`: the field of a magnetic charge, of
strength `1` and pointing inwards for this orientation of `Φ`.

## Physical assumptions
The equation `B = -DΦ` and the energy of `Bogomolny.lean` are inputs that describe the system.

## Main definitions
- `psH λ`, `psK λ`, `psPotential λ`

## Main results
- `magneticField_psPotential`, `contDiff_psPotential`
- `dualStrength_psPotential`, `solvesEuclideanYangMills_psPotential`
- `monopoleDensity_psPotential`, `monopoleEnergy_psPotential`
- `tendsto_psH_div`, `tendsto_psK`, `tendsto_magnetic_charge`

## Not covered
The charge as a flux integral, the quantum mass, and the other solutions of the equation.

## References
- M. K. Prasad, C. M. Sommerfield, *Exact Classical Solution for the 't Hooft Monopole and the
  Julia-Zee Dyon*, Phys. Rev. Lett. **35**, 760 (1975)
- E. B. Bogomolny, *The stability of classical solutions*, Sov. J. Nucl. Phys. **24**, 449 (1976)
-/

@[expose] public section

open Real Set Filter Matrix MeasureTheory PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.GaugeTheory.YangMills PhysicsMath.GaugeTheory.Instantons
open scoped Topology ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.Monopoles

variable {l : ℝ} {x : FourVector}

/-- The profile `H = λr coth λr - 1` of the Higgs field. -/
noncomputable def psH (l r : ℝ) : ℝ := l * r * cosh (l * r) / sinh (l * r) - 1

/-- The profile `K = λr / sinh λr` of the gauge field. -/
noncomputable def psK (l r : ℝ) : ℝ := l * r / sinh (l * r)

/-- The **monopole of Prasad and Sommerfield**. -/
noncomputable def psPotential (l : ℝ) : Potential 2 := monopoleAnsatz (psH l) (psK l)

private theorem sinh_mul_ne {l r : ℝ} (hl : l ≠ 0) (hr : r ≠ 0) : sinh (l * r) ≠ 0 := by
  rw [Ne, sinh_eq_zero]
  exact mul_ne_zero hl hr

private theorem hasDerivAt_psH {r : ℝ} (hl : l ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (psH l)
      (l * (cosh (l * r) / sinh (l * r) - l * r / sinh (l * r) ^ 2)) r := by
  have hs := sinh_mul_ne hl hr
  have ht : HasDerivAt (fun r => l * r) l r := by
    simpa using (hasDerivAt_id r).const_mul l
  refine (((ht.mul ht.cosh).div ht.sinh hs).sub_const 1).congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  linear_combination (-(l * r)) * cosh_sq_sub_sinh_sq (l * r)

private theorem hasDerivAt_psK {r : ℝ} (hl : l ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (psK l)
      (l * (sinh (l * r) - l * r * cosh (l * r)) / sinh (l * r) ^ 2) r := by
  have hs := sinh_mul_ne hl hr
  have ht : HasDerivAt (fun r => l * r) l r := by
    simpa using (hasDerivAt_id r).const_mul l
  refine (ht.div ht.sinh hs).congr_deriv ?_
  field_simp

/-- The radial equation `r K' = -K H`. -/
private theorem radial_K {r : ℝ} (hl : l ≠ 0) (hr : r ≠ 0) :
    r * (l * (sinh (l * r) - l * r * cosh (l * r)) / sinh (l * r) ^ 2)
      = -(psK l r * psH l r) := by
  have hs := sinh_mul_ne hl hr
  rw [psK, psH]
  field_simp
  ring

/-- The radial equation `r H' = H + 1 - K²`. -/
private theorem radial_H {r : ℝ} (hl : l ≠ 0) (hr : r ≠ 0) :
    r * (l * (cosh (l * r) / sinh (l * r) - l * r / sinh (l * r) ^ 2))
      = psH l r + 1 - psK l r ^ 2 := by
  have hs := sinh_mul_ne hl hr
  rw [psK, psH]
  field_simp
  ring

/-- **The monopole solves the equation of Bogomolny** `B = -DΦ` away from the line `v = 0`. -/
private theorem magneticField_psPotential_of_ne (hl : l ≠ 0) (hv : Fin.tail x ≠ 0) (i : Fin 3) :
    magneticField (psPotential l) x i = -higgsDeriv (psPotential l) x i := by
  have hr := (radius_pos hv).ne'
  exact magneticField_eq_neg_higgsDeriv_of_radial hv (hasDerivAt_psH hl hr) (hasDerivAt_psK hl hr)
    (radial_K hl hr) (radial_H hl hr) i

/-! ### Smoothness -/

/-- The potential in the form that is smooth also at `v = 0`. -/
private theorem psPotential_eq (hl : l ≠ 0) :
    psPotential l = su2Potential (monopoleComponents
      (fun v => l ^ 2 * cothRemainder (l ^ 2 * radiusSq v))
      (fun v => l ^ 2 * cschRemainder (l ^ 2 * radiusSq v))) := by
  unfold psPotential monopoleAnsatz
  congr 1
  funext x a μ
  rcases eq_or_ne (Fin.tail x) 0 with hv | hv
  · refine Fin.cases ?_ (fun i => ?_) μ <;> simp [monopoleComponents, hv]
  have hr := (radius_pos hv).ne'
  set r := radius (Fin.tail x) with hr'
  have ht : l * r ≠ 0 := mul_ne_zero hl hr
  have hR : l ^ 2 * radiusSq (Fin.tail x) = (l * r) ^ 2 := by
    rw [← radius_sq, mul_pow]
  have h1 : psH l r / r ^ 2 = l ^ 2 * cothRemainder ((l * r) ^ 2) := by
    have h := sq_mul_cothRemainder_sq ht
    rw [psH, ← h]
    field_simp
  have h2 : (1 - psK l r) / r ^ 2 = l ^ 2 * cschRemainder ((l * r) ^ 2) := by
    have h := sq_mul_cschRemainder_sq ht
    rw [psK, ← h]
    field_simp
  refine Fin.cases ?_ (fun i => ?_) μ <;>
    simp only [monopoleComponents, Fin.cons_zero, Fin.cons_succ, ← hr', hR, h1, h2]

private theorem contDiff_profile {f : ℝ → ℝ} (hf : ∀ s, 0 ≤ s → AnalyticAt ℝ f s) (l : ℝ)
    {m : ℕ∞ω} : ContDiff ℝ m fun v : Fin 3 → ℝ => l ^ 2 * f (l ^ 2 * radiusSq v) := by
  refine contDiff_const.mul (contDiff_iff_contDiffAt.2 fun v => ?_)
  exact (hf _ (mul_nonneg (sq_nonneg l) (radiusSq_nonneg v))).contDiffAt.comp v
    (contDiff_const.mul contDiff_radiusSq).contDiffAt

/-- **The monopole is smooth**, also at its centre. -/
theorem contDiff_psPotential (hl : l ≠ 0) {m : ℕ∞ω} : ContDiff ℝ m (psPotential l) := by
  rw [psPotential_eq hl]
  refine contDiff_su2Potential fun a μ => ?_
  have htail : ContDiff ℝ m fun y : FourVector => Fin.tail y :=
    contDiff_pi.2 fun i => contDiff_pi.1 contDiff_id i.succ
  have h1 := (contDiff_profile (m := m) (fun s hs => analyticAt_cothRemainder hs) l).comp htail
  have h2 := (contDiff_profile (m := m) (fun s hs => analyticAt_cschRemainder hs) l).comp htail
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact (contDiff_pi.1 htail a).mul h1
  · have hc : ContDiff ℝ m fun y : FourVector => crossProduct (Pi.single i 1) (Fin.tail y) a :=
      (LinearMap.toContinuousLinearMap
        ((LinearMap.proj a).comp (crossProduct (Pi.single i (1 : ℝ))))).contDiff.comp htail
    exact hc.mul h2

private theorem dense_tail_ne : Dense {x : FourVector | Fin.tail x ≠ 0} := by
  intro x
  rcases eq_or_ne (Fin.tail x) 0 with hv | hv
  swap
  · exact subset_closure hv
  have h : Tendsto (fun t : ℝ => x + t • (Pi.single 1 1 : FourVector)) (𝓝[≠] 0) (𝓝 x) := by
    have hc : Continuous fun t : ℝ => x + t • (Pi.single 1 1 : FourVector) := by fun_prop
    have := hc.tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h
    (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) => fun h0 => ht ?_)
  have h1 := congrFun h0 0
  have h2 : x 1 = 0 := congrFun hv 0
  simpa [Fin.tail, h2] using h1

/-- **The equation of Bogomolny** `B = -DΦ` holds everywhere. -/
theorem magneticField_psPotential (hl : l ≠ 0) (x : FourVector) (i : Fin 3) :
    magneticField (psPotential l) x i = -higgsDeriv (psPotential l) x i := by
  have hA : ContDiff ℝ 2 (psPotential l) := contDiff_psPotential hl
  have hA0 := contDiff_component hA
  have hB : Continuous fun y => magneticField (psPotential l) y i := by
    have h := fun μ ν => (contDiff_fieldStrength (m := 1) hA μ ν).continuous
    fin_cases i
    · exact h 2 3
    · exact h 3 1
    · exact h 1 2
  have hD : Continuous fun y => higgsDeriv (psPotential l) y i := by
    have h1 : Continuous (partialDeriv i.succ (higgsField (psPotential l))) :=
      continuous_partialDeriv ((hA0 0).of_le (by norm_num))
    have h2 := (hA0 i.succ).continuous
    have h3 : Continuous (higgsField (psPotential l)) := (hA0 0).continuous
    unfold higgsDeriv covAdj
    simp only [Ring.lie_def]
    exact h1.add ((h2.mul h3).sub (h3.mul h2))
  exact congrFun (Continuous.ext_on dense_tail_ne hB hD.neg
    fun y hy => magneticField_psPotential_of_ne hl hy i) x

/-- **The monopole is self-dual** as a Euclidean gauge field. -/
theorem dualStrength_psPotential (hl : l ≠ 0) (x : FourVector) :
    dualStrength (psPotential l) x
      = fun μ ν => (1 : ℝ) • fieldStrength (psPotential l) x μ ν := by
  refine (dualStrength_eq_iff_magneticField (A := psPotential l)
    (isStatic_monopoleAnsatz _ _) x (one_pow 2)).2 fun i => ?_
  rw [one_smul]
  exact magneticField_psPotential hl x i

/-- The monopole solves the Euclidean Yang-Mills equations. -/
theorem solvesEuclideanYangMills_psPotential (hl : l ≠ 0) :
    SolvesEuclideanYangMills (psPotential l) :=
  solvesEuclideanYangMills_of_dual_eq (contDiff_psPotential hl) one_ne_zero
    (dualStrength_psPotential hl)

/-! ### The energy -/

/-- The energy density `(2 H²K² + (1 - K²)²)/r⁴`. -/
theorem monopoleDensity_psPotential (hl : l ≠ 0) (hv : Fin.tail x ≠ 0) :
    let r := radius (Fin.tail x)
    monopoleDensity (psPotential l) x
      = (2 * (psH l r * psK l r) ^ 2 + (1 - psK l r ^ 2) ^ 2) / r ^ 4 := by
  intro r
  have hr : r ≠ 0 := (radius_pos hv).ne'
  have h : monopoleDensity (psPotential l) x
      = ∑ i, adjointNormSq (higgsDeriv (psPotential l) x i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [magneticField_psPotential hl]
    simp only [adjointNormSq, map_neg, LinearMap.neg_apply, neg_neg]
    ring
  have h' := adjointNormSq_higgsDeriv_monopoleAnsatz (H := psH l) (K := psK l) hv
    (hasDerivAt_psH hl hr) (hasDerivAt_psK hl hr)
  rw [h]
  refine h'.trans ?_
  have e : r * (l * (cosh (l * r) / sinh (l * r) - l * r / sinh (l * r) ^ 2)) - psH l r
      = 1 - psK l r ^ 2 := by
    rw [radial_H hl hr]
    ring
  change 2 * (psH l r * psK l r) ^ 2 / r ^ 4
    + (r * (l * (cosh (l * r) / sinh (l * r) - l * r / sinh (l * r) ^ 2)) - psH l r) ^ 2 / r ^ 4
    = _
  rw [e, add_div]

/-- `K → 0` far away. -/
theorem tendsto_psK (hl : 0 < l) : Tendsto (psK l) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t / sinh t) atTop (𝓝 0) := by
    have h4 : Tendsto (fun t : ℝ => 4 / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero' ?_ ?_ h4
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact div_nonneg ht.le (sinh_pos_iff.2 ht).le
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have h1 := quadratic_le_exp_of_nonneg ht.le
      have h2 : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
      have h3 : t ^ 2 / 4 ≤ sinh t := by
        rw [sinh_eq]
        linarith
      rw [div_le_div_iff₀ (sinh_pos_iff.2 ht) ht]
      nlinarith
  exact h.comp (tendsto_id.const_mul_atTop hl)

/-- **The vacuum value**: `|Φ| = H/r → λ` far away. -/
theorem tendsto_psH_div (hl : 0 < l) : Tendsto (fun r => psH l r / r) atTop (𝓝 l) := by
  have h := ((tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hl)).inv₀ one_ne_zero).const_mul l
  have h' := h.sub tendsto_inv_atTop_zero
  rw [inv_one, mul_one, sub_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have := sinh_mul_ne hl.ne' hr.ne'
  have := (cosh_pos (l * r)).ne'
  simp only [Function.comp_apply, id_eq, psH, tanh_eq_sinh_div_cosh, inv_div]
  field_simp

private theorem integral_radial_density (hl : 0 < l) :
    ∫ r in Ioi (0 : ℝ),
      r ^ 2 • ((2 * (psH l r * psK l r) ^ 2 + (1 - psK l r ^ 2) ^ 2) / r ^ 4) = l := by
  set c : ℝ → ℝ := fun r => l ^ 2 * cschRemainder (l ^ 2 * r ^ 2) with hc
  set h : ℝ → ℝ := fun r => l ^ 2 * cothRemainder (l ^ 2 * r ^ 2) with hh
  set E : ℝ → ℝ := fun r => (1 - (1 - r ^ 2 * c r) ^ 2) * (r * h r) with hE
  have hE' : ∀ r, 0 < r → E r = (1 - psK l r ^ 2) * psH l r / r := fun r hr => by
    have ht : l * r ≠ 0 := mul_ne_zero hl.ne' hr.ne'
    have h1 : psH l r = r ^ 2 * h r := by
      have e := sq_mul_cothRemainder_sq ht
      rw [psH, ← e]
      simp only [hh, mul_pow]
      ring
    have h2 : psK l r = 1 - r ^ 2 * c r := by
      have e := sq_mul_cschRemainder_sq ht
      rw [psK, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']
      simp only [hc]
      rw [← e, mul_pow]
      ring
    rw [h1, h2, hE]
    field_simp
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt E
      (r ^ 2 • ((2 * (psH l r * psK l r) ^ 2 + (1 - psK l r ^ 2) ^ 2) / r ^ 4)) r := by
    intro r (hr : 0 < r)
    have hH := hasDerivAt_psH hl.ne' hr.ne'
    have hK := hasDerivAt_psK hl.ne' hr.ne'
    have eK := radial_K hl.ne' hr.ne'
    have eH := radial_H hl.ne' hr.ne'
    set H' := l * (cosh (l * r) / sinh (l * r) - l * r / sinh (l * r) ^ 2)
    set K' := l * (sinh (l * r) - l * r * cosh (l * r)) / sinh (l * r) ^ 2
    have hF := (((hK.fun_pow 2).const_sub 1).mul hH).div (hasDerivAt_id r) hr.ne'
    have hev : E =ᶠ[𝓝 r] fun r => (1 - psK l r ^ 2) * psH l r / r :=
      (isOpen_Ioi.eventually_mem hr).mono fun s hs => hE' s hs
    refine (hF.congr_of_eventuallyEq hev).congr_deriv ?_
    have eK' : K' = -(psK l r * psH l r) / r := by
      rw [eq_div_iff hr.ne', mul_comm, eK]
    have eH' : H' = (psH l r + 1 - psK l r ^ 2) / r := by
      rw [eq_div_iff hr.ne', mul_comm, eH]
    simp only [Pi.mul_apply, id_eq, smul_eq_mul]
    push_cast
    rw [eK', eH']
    field_simp
    ring
  have hcont : Continuous E := by
    have hcomp : ∀ f : ℝ → ℝ, (∀ s, 0 ≤ s → AnalyticAt ℝ f s) →
        Continuous fun r : ℝ => f (l ^ 2 * r ^ 2) := fun f hf =>
      continuous_iff_continuousAt.2 fun r =>
        (hf _ (by positivity)).continuousAt.comp (f := fun r : ℝ => l ^ 2 * r ^ 2)
          (by fun_prop)
    have h1 := hcomp _ fun s hs => analyticAt_cschRemainder hs
    have h2 := hcomp _ fun s hs => analyticAt_cothRemainder hs
    fun_prop
  have hlim : Tendsto E atTop (𝓝 l) := by
    have h := (((tendsto_psK hl).pow 2).const_sub 1).mul (tendsto_psH_div hl)
    rw [zero_pow two_ne_zero, sub_zero, one_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [hE' r hr, mul_div_assoc]
  have h0 : E 0 = 0 := by simp [hE]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont.continuousWithinAt hd
    (fun r _ => by
      rw [smul_eq_mul]
      exact mul_nonneg (sq_nonneg r) (div_nonneg (by positivity)
        ((show Even 4 by decide).pow_nonneg r))) hlim, h0, sub_zero]

/-- **The mass of the monopole**: the energy is `4πλ/g²`. With the vacuum value `v = λ/g` of the
Higgs field this is `4πv/g`. -/
theorem monopoleEnergy_psPotential (hl : 0 < l) (g : ℝ) :
    Integrable (fun y : Fin 3 → ℝ => monopoleDensity (psPotential l) (Fin.cons 0 y)) ∧
      monopoleEnergy g (psPotential l) = 4 * π * l / g ^ 2 := by
  set f : ℝ → ℝ := fun r => (2 * (psH l r * psK l r) ^ 2 + (1 - psK l r ^ 2) ^ 2) / r ^ 4 with hf
  have hae : (fun y : Fin 3 → ℝ => monopoleDensity (psPotential l) (Fin.cons 0 y))
      =ᵐ[volume] fun y => f (radius y) := by
    filter_upwards [Measure.ae_ne volume (0 : Fin 3 → ℝ)] with y hy
    have h := monopoleDensity_psPotential (x := Fin.cons 0 y) hl.ne'
      (by rwa [Fin.tail_cons])
    simpa only [Fin.tail_cons] using h
  have hval : ∫ y : Fin 3 → ℝ, monopoleDensity (psPotential l) (Fin.cons 0 y) = 4 * π * l := by
    rw [integral_congr_ae hae, integral_comp_radius_fin_three, smul_eq_mul]
    congr 1
    exact integral_radial_density hl
  refine ⟨Integrable.of_integral_ne_zero ?_, ?_⟩
  · rw [hval]
    have := pi_pos
    positivity
  · rw [monopoleEnergy, hval]

/-! ### The magnetic charge -/

private theorem psH_pos {r : ℝ} (hl : 0 < l) (hr : 0 < r) : 0 < psH l r := by
  have ht : 0 < l * r := mul_pos hl hr
  have h : StrictMonoOn (fun t => t * cosh t - sinh t) (Ici 0) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun t => t * cosh t - sinh t) (t * sinh t) t := fun t => by
      refine (((hasDerivAt_id t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)).congr_deriv ?_
      simp only [id_eq]
      ring
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (by fun_prop : Continuous fun t : ℝ => t * cosh t - sinh t).continuousOn fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    exact mul_pos ht (sinh_pos_iff.2 ht)
  have h1 := h self_mem_Ici ht.le ht
  simp only [sinh_zero, zero_mul, sub_zero] at h1
  rw [psH, sub_pos, one_lt_div (sinh_pos_iff.2 ht)]
  linarith

/-- The magnetic field along the Higgs field: `B_i·Φ/|Φ| = -(1 - K²) v_i/r³`. -/
theorem magneticField_along_higgs (hl : 0 < l) (hv : Fin.tail x ≠ 0) (i : Fin 3) :
    -(2 * traceForm 2 (magneticField (psPotential l) x i) (higgsField (psPotential l) x))
        / √(adjointNormSq (higgsField (psPotential l) x))
      = -((1 - psK l (radius (Fin.tail x)) ^ 2) * Fin.tail x i / radius (Fin.tail x) ^ 3) := by
  have hr := radius_pos hv
  have hH := psH_pos hl hr
  unfold psPotential
  rw [neg_traceForm_magneticField_higgsField hv (hasDerivAt_psH hl.ne' hr.ne')
      (hasDerivAt_psK hl.ne' hr.ne'), adjointNormSq_higgsField_monopoleAnsatz hv,
    sqrt_sq (div_nonneg hH.le hr.le)]
  have := hr.ne'
  have := hH.ne'
  field_simp

/-- **The magnetic charge**: along the ray in the direction of a unit vector `n`, `r²` times the
magnetic field along `Φ` tends to `-n`. -/
theorem tendsto_magnetic_charge (hl : 0 < l) {n : Fin 3 → ℝ} (hn : radius n = 1) (i : Fin 3) :
    Tendsto (fun r : ℝ => r ^ 2 *
      (-(2 * traceForm 2 (magneticField (psPotential l) (Fin.cons 0 (r • n)) i)
          (higgsField (psPotential l) (Fin.cons 0 (r • n))))
        / √(adjointNormSq (higgsField (psPotential l) (Fin.cons 0 (r • n))))))
      atTop (𝓝 (-n i)) := by
  have h := ((((tendsto_psK hl).pow 2).const_sub 1).mul_const (n i)).neg
  rw [zero_pow two_ne_zero, sub_zero, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hrn : radius (r • n) = r := by rw [radius_smul, hn, mul_one, abs_of_pos hr]
  have hv : Fin.tail (Fin.cons (α := fun _ => ℝ) 0 (r • n)) ≠ 0 := by
    rw [Fin.tail_cons]
    intro h0
    rw [h0, radius_zero] at hrn
    exact hr.ne hrn
  rw [magneticField_along_higgs hl hv, Fin.tail_cons, hrn, Pi.smul_apply, smul_eq_mul]
  field_simp

end PhysicsMath.GaugeTheory.Monopoles

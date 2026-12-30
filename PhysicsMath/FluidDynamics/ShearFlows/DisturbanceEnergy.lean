module

public import PhysicsMath.Mathematics.ProductRule
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.FluidDynamics.Layers.Flow

/-!
# The energy of a disturbance of a parallel flow

`V(x₃) e₁` is a steady parallel flow between two plates, driven by the motion of the plates and by
a uniform force `G` per mass in the direction `x₁`: `ν V'' + G = 0`. For any other solution with
the same force and the same velocities of the plates, the energy of the difference `w = v − V e₁`
changes by the dissipation and by the production `−∫ V' w₁ w₃` alone. No existence of solutions is
claimed, see `Layers/Flow.lean`.

## Physical assumptions
Those of `IsLayerFlow`, with no slip at both plates.

## Main definitions
- `parallelFlow V`, `disturbanceEnergy`: `½ ∫ |v − V e₁|²`

## Main results
- `hasDerivAt_disturbanceEnergy`: the equation of Reynolds and Orr
- `spatialDiv_sub_parallelFlow`, `isCellPeriodic_sub_parallelFlow`: the disturbance of a parallel
  flow keeps the divergence and the periods

## References
- O. Reynolds, *On the dynamical theory of incompressible viscous fluids and the determination of
  the criterion*, Philos. Trans. R. Soc. A **186**, 123 (1895)
- J. Serrin, *On the stability of viscous fluid motions*, Arch. Ration. Mech. Anal. **3**, 1
  (1959)
-/

@[expose] public section

open MeasureTheory Set Real PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.FluidDynamics.Viscous PhysicsMath.FluidDynamics.Layers

namespace PhysicsMath.FluidDynamics.ShearFlows

/-- The parallel flow `V(x₃) e₁`. -/
def parallelFlow (V : ℝ → ℝ) : VectorField := fun x => ![V (x 3), 0, 0]

/-- The kinetic energy per unit density `½ ∫ |v − V e₁|²` of the disturbance of the parallel flow
`V`. -/
noncomputable def disturbanceEnergy (L₁ L₂ h : ℝ) (V : ℝ → ℝ) (v : VectorField) (t : ℝ) : ℝ :=
  1 / 2 * layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, (v x i - parallelFlow V x i) ^ 2) t

theorem contDiff_parallelFlow {V : ℝ → ℝ} {n : ℕ∞} (hV : ContDiff ℝ n V) :
    ContDiff ℝ n (parallelFlow V) := by
  have h : ContDiff ℝ n fun x : Event => V (x 3) := hV.comp (contDiff_pi.1 contDiff_id (3 : Fin 4))
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact h
  · exact contDiff_const
  · exact contDiff_const

/-- The derivatives of a function of the height alone. -/
theorem partialDeriv_comp_height {V : ℝ → ℝ} (hV : Differentiable ℝ V) (κ : Fin 4)
    (x : Event) :
    partialDeriv κ (fun y : Event => V (y 3)) x = deriv V (x 3) * (Pi.single κ 1 : Event) 3 := by
  have h := (hV (x 3)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x)
  unfold partialDeriv
  change fderiv ℝ (V ∘ fun y : Event => y 3) x _ = _
  rw [h.fderiv]
  simp

variable {lam mu ρ₀ h L₁ L₂ G S T : ℝ} {V : ℝ → ℝ} {v : VectorField} {p : ScalarField}

theorem isCellPeriodic_sub_parallelFlow (hv : IsCellPeriodic L₁ L₂ v) :
    IsCellPeriodic L₁ L₂ fun x i => v x i - parallelFlow V x i := by
  intro x
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · simp [(hv x).1, parallelFlow]
  · simp [(hv x).2, parallelFlow]

/-- A parallel flow has no divergence: the disturbance has that of the whole flow. -/
theorem spatialDiv_sub_parallelFlow (hV : Differentiable ℝ V) (hv : Differentiable ℝ v)
    (x : Event) :
    spatialDiv (fun x i => v x i - parallelFlow V x i) x = spatialDiv v x := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have hP : DifferentiableAt ℝ (fun y => parallelFlow V y j) x := by
    fin_cases j
    · exact (hV _).comp x (differentiableAt_apply (3 : Fin 4) x)
    · exact differentiableAt_const _
    · exact differentiableAt_const _
  have zero : partialDeriv j.succ (fun y => parallelFlow V y j) x = 0 := by
    fin_cases j
    · have e : (0 : Fin 3).succ = 1 := rfl
      have s1 : (Pi.single 1 1 : Event) 3 = 0 := Pi.single_eq_of_ne (by decide) _
      simp only [Fin.zero_eta, e]
      change partialDeriv 1 (fun y : Event => V (y 3)) _ = 0
      rw [partialDeriv_comp_height hV, s1, mul_zero]
    · exact partialDeriv_const _ (0 : ℝ) _
    · exact partialDeriv_const _ (0 : ℝ) _
  rw [partialDeriv_sub (differentiableAt_pi.1 (hv x) j) hP, zero, sub_zero]

/-- At a wall that moves with the basic flow the disturbance vanishes. -/
theorem sub_parallelFlow_layerPoint {S : Set ℝ} {t z : ℝ}
    (hv : NoSlip S v z ![V z, 0, 0]) (ht : t ∈ S) (x y : ℝ) :
    (fun i => v (layerPoint t x y z) i - parallelFlow V (layerPoint t x y z) i) = 0 := by
  funext i
  simp only [hv.layerPoint ht, parallelFlow, layerPoint_apply_three, sub_self, Pi.zero_apply]

/-- The derivatives of a parallel flow: only `∂₃v₁ = V'` does not vanish. -/
private theorem partialDeriv_parallelFlow (hV : Differentiable ℝ V) (i : Fin 3) (κ : Fin 4)
    (x : Event) :
    partialDeriv κ (fun y => parallelFlow V y i) x
      = if i = 0 then deriv V (x 3) * (Pi.single κ 1 : Event) 3 else 0 := by
  fin_cases i
  · exact partialDeriv_comp_height hV κ x
  · exact partialDeriv_const κ (0 : ℝ) x
  · exact partialDeriv_const κ (0 : ℝ) x

/-- The second derivatives of a parallel flow: only `∂₃²v₁ = V''` does not vanish. -/
private theorem partialDeriv_partialDeriv_parallelFlow (hV : ContDiff ℝ 2 V) (i j : Fin 3)
    (x : Event) :
    partialDeriv j.succ (partialDeriv j.succ fun y => parallelFlow V y i) x
      = if i = 0 ∧ j = 2 then deriv (deriv V) (x 3) else 0 := by
  have hV1 : ContDiff ℝ 1 (deriv V) := by
    have : ContDiff ℝ (1 + 1) V := by rwa [one_add_one_eq_two]
    exact this.deriv'
  have e : partialDeriv j.succ (fun y => parallelFlow V y i)
      = fun y => if i = 0 then deriv V (y 3) * (Pi.single j.succ 1 : Event) 3 else 0 :=
    funext (partialDeriv_parallelFlow (hV.differentiable two_ne_zero) i j.succ)
  rw [e]
  by_cases hi : i = 0
  swap
  · simp [hi]
  simp only [hi, ite_true, true_and]
  fin_cases j
  · simp
  · simp
  · have h3 : (Pi.single (Fin.succ 2) 1 : Event) 3 = 1 := by
      have : (2 : Fin 3).succ = 3 := rfl
      rw [this, Pi.single_eq_same]
    simp only [Fin.reduceFinMk, h3, mul_one, ite_true]
    rw [partialDeriv_comp_height (hV1.differentiable one_ne_zero), h3, mul_one]

/-- **The equation of a disturbance** `w = v − V e₁` at a point of the layer:
`∂ₜw + w·∇w = −∇p/ρ + ν Δw − V ∂₁w − V' w₃ e₁`. -/
private theorem materialDeriv_disturbance
    (H : IsLayerFlow lam mu ρ₀ h L₁ L₂ (Icc 0 T) v p (fun _ => ![G, 0, 0])) (hV : ContDiff ℝ 2 V)
    (hbase : ∀ z ∈ Icc 0 h, mu / ρ₀ * deriv (deriv V) z + G = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x y : ℝ) {z : ℝ} (hz : z ∈ Icc 0 h) (i : Fin 3) :
    partialDeriv 0 (fun y => v y i - parallelFlow V y i) (layerPoint t x y z)
      = -(∑ j : Fin 3, (v (layerPoint t x y z) j - parallelFlow V (layerPoint t x y z) j)
            * partialDeriv j.succ (fun y => v y i - parallelFlow V y i) (layerPoint t x y z))
        + -ρ₀⁻¹ * partialDeriv i.succ p (layerPoint t x y z)
        + mu / ρ₀ * spatialLaplacian (fun y => v y i - parallelFlow V y i) (layerPoint t x y z)
        + (-(V z * partialDeriv 1 (fun y => v y i - parallelFlow V y i) (layerPoint t x y z))
          + -(if i = 0 then
              deriv V z * (v (layerPoint t x y z) 2 - parallelFlow V (layerPoint t x y z) 2)
            else 0)) := by
  have hVd : Differentiable ℝ V := hV.differentiable two_ne_zero
  set w : VectorField := fun x i => v x i - parallelFlow V x i with hw
  have hv := H.contDiff_velocity
  have hwc : ContDiff ℝ 2 w := hv.sub (contDiff_parallelFlow hV)
  have hwj : ∀ j, ContDiff ℝ 2 fun y => w y j := contDiff_pi.1 hwc
  have hPj : ∀ j, ContDiff ℝ 2 fun y => parallelFlow V y j :=
    contDiff_pi.1 (contDiff_parallelFlow hV)
  have dP := partialDeriv_parallelFlow hVd
  have dv : ∀ (i : Fin 3) (κ : Fin 4) (x : Event), partialDeriv κ (fun y => v y i) x
      = partialDeriv κ (fun y => w y i) x + partialDeriv κ (fun y => parallelFlow V y i) x := by
    intro i κ x
    have e : (fun y => v y i) = fun y => w y i + parallelFlow V y i := by
      funext y
      simp [hw]
    rw [e, partialDeriv_add ((hwj i).differentiable two_ne_zero x)
      ((hPj i).differentiable two_ne_zero x)]
  have d2v : ∀ (i : Fin 3) (κ : Fin 4) (x : Event),
      partialDeriv κ (partialDeriv κ fun y => v y i) x
        = partialDeriv κ (partialDeriv κ fun y => w y i) x
          + partialDeriv κ (partialDeriv κ fun y => parallelFlow V y i) x := by
    intro i κ x
    have e : partialDeriv κ (fun y => v y i) = fun y => partialDeriv κ (fun y => w y i) y
        + partialDeriv κ (fun y => parallelFlow V y i) y := funext (dv i κ)
    rw [e, partialDeriv_add
      ((contDiff_partialDeriv (n := 1) (hwj i)).differentiable one_ne_zero x)
      ((contDiff_partialDeriv (n := 1) (hPj i)).differentiable one_ne_zero x)]
  set q := layerPoint t x y z with hq
  have qz : q 3 = z := rfl
  have h1 := H.navierStokes ht x y hz i
  rw [materialDeriv, ← hq, dv i 0, dP i 0] at h1
  have h30 : (Pi.single 0 1 : Event) 3 = 0 := Pi.single_eq_of_ne (by decide) _
  simp only [h30, mul_zero, ite_self, add_zero] at h1
  have adv : ∑ j : Fin 3, v q j * partialDeriv j.succ (fun y => v y i) q
      = (∑ j : Fin 3, w q j * partialDeriv j.succ (fun y => w y i) q)
        + V z * partialDeriv 1 (fun y => w y i) q
        + (if i = 0 then deriv V z * w q 2 else 0) := by
    have vw : ∀ j : Fin 3, v q j = w q j + (![V z, 0, 0] : Fin 3 → ℝ) j := fun j => by
      simp [hw, parallelFlow, qz]
    have e0 : (0 : Fin 3).succ = 1 := rfl
    have e1 : (1 : Fin 3).succ = 2 := rfl
    have e2 : (2 : Fin 3).succ = 3 := rfl
    have s1 : (Pi.single 1 1 : Event) 3 = 0 := Pi.single_eq_of_ne (by decide) _
    have s2 : (Pi.single 2 1 : Event) 3 = 0 := Pi.single_eq_of_ne (by decide) _
    have s3 : (Pi.single 3 1 : Event) 3 = 1 := Pi.single_eq_same _ _
    simp only [dv i, dP i, vw, Fin.sum_univ_three, e0, e1, e2, s1, s2, s3, qz,
      Matrix.cons_val, mul_zero, ite_self, add_zero, mul_one]
    split <;> ring
  have lap : spatialLaplacian (fun y => v y i) q
      = spatialLaplacian (fun y => w y i) q + (if i = 0 then deriv (deriv V) z else 0) := by
    simp only [spatialLaplacian, d2v, Finset.sum_add_distrib,
      partialDeriv_partialDeriv_parallelFlow hV, qz]
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi]
  have force : (![G, 0, 0] : Fin 3 → ℝ) i = if i = 0 then G else 0 := by
    fin_cases i <;> simp
  rw [adv, lap, force] at h1
  have base := hbase z hz
  split at h1
  · rename_i hi
    rw [ite_eq_left hi]
    linear_combination h1 + base
  · rename_i hi
    rw [ite_eq_right hi]
    linear_combination h1

/-- The basic flow only transports the energy of a disturbance: `∫ V w·∂₁w = 0` for a periodic
field `w`. -/
private theorem layerIntegral_parallel_transport {w : VectorField} (hV : ContDiff ℝ 1 V)
    (hw : ContDiff ℝ 1 w) (pw : IsCellPeriodic L₁ L₂ w) (t : ℝ) :
    layerIntegral L₁ L₂ h
      (fun x => V (x 3) * ∑ i : Fin 3, w x i * partialDeriv 1 (fun y => w y i) x) t = 0 := by
  have hwj1 : ∀ j, ContDiff ℝ 1 fun y => w y j := contDiff_pi.1 hw
  have hVx : ContDiff ℝ 1 fun x : Event => V (x 3) :=
    hV.comp (contDiff_pi.1 contDiff_id (3 : Fin 4))
  set K : ScalarField := fun x =>
    V (x 3) * ∑ i : Fin 3, w x i * partialDeriv 1 (fun y => w y i) x with hK
  set F : ScalarField := fun x => V (x 3) * ∑ i : Fin 3, w x i ^ 2 with hF
  have hsq : ContDiff ℝ 1 fun x => ∑ i : Fin 3, w x i ^ 2 :=
    ContDiff.sum fun i _ => (hwj1 i).pow 2
  have hFc : ContDiff ℝ 1 F := hVx.mul hsq
  have pF : IsCellPeriodic L₁ L₂ F := by
    refine IsCellPeriodic.mul (fun x => ?_) (pw.comp fun a => ∑ i : Fin 3, a i ^ 2)
    simp
  have dF : partialDeriv 1 F = fun x => 2 * K x := by
    funext x
    have d1 := (hVx.differentiable one_ne_zero) x
    have dsq : ∀ i : Fin 3, partialDeriv 1 (fun y => w y i ^ 2) x
        = 2 * (w x i * partialDeriv 1 (fun y => w y i) x) := fun i => by
      have d := (hwj1 i).differentiable one_ne_zero x
      simp only [pow_two]
      rw [partialDeriv_mul d d]
      ring
    have s1 : (Pi.single 1 1 : Event) 3 = 0 := Pi.single_eq_of_ne (by decide) _
    rw [hF, partialDeriv_mul d1 (hsq.differentiable one_ne_zero x),
      partialDeriv_comp_height (hV.differentiable one_ne_zero), s1, mul_zero, zero_mul, zero_add,
      partialDeriv_sum (f := fun i y => w y i ^ 2) fun i _ =>
        (((hwj1 i).pow 2).differentiable one_ne_zero) x]
    simp only [dsq, hK, ← Finset.mul_sum]
    ring
  have h1 := layerIntegral_partialDeriv_one (h := h) hFc pF t
  rw [dF, layerIntegral_const_mul] at h1
  linarith

/-- **The balance of the energy of a disturbance** (Reynolds, Orr):
`d/dt E = −ν ∫|∇w|² − ∫ V' w₁ w₃` for `w = v − V e₁`. -/
theorem hasDerivAt_disturbanceEnergy
    (H : IsLayerFlow lam mu ρ₀ h L₁ L₂ (Icc 0 T) v p (fun _ => ![G, 0, 0])) (hV : ContDiff ℝ 2 V)
    (hbase : ∀ z ∈ Icc 0 h, mu / ρ₀ * deriv (deriv V) z + G = 0)
    (lower : NoSlip (Icc 0 T) v 0 ![V 0, 0, 0]) (upper : NoSlip (Icc 0 T) v h ![V h, 0, 0])
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (disturbanceEnergy L₁ L₂ h V v)
      (-(mu / ρ₀) * layerIntegral L₁ L₂ h (gradSq fun x i => v x i - parallelFlow V x i) t
        - layerIntegral L₁ L₂ h (fun x => deriv V (x 3)
            * ((v x 0 - parallelFlow V x 0) * (v x 2 - parallelFlow V x 2))) t) t := by
  have hh := H.height_pos
  have hV1 : ContDiff ℝ 1 (deriv V) := by
    have : ContDiff ℝ (1 + 1) V := by rwa [one_add_one_eq_two]
    exact this.deriv'
  have hVd : Differentiable ℝ V := hV.differentiable two_ne_zero
  set w : VectorField := fun x i => v x i - parallelFlow V x i with hw
  have hv := H.contDiff_velocity
  have hwc : ContDiff ℝ 2 w := hv.sub (contDiff_parallelFlow hV)
  have pw : IsCellPeriodic L₁ L₂ w := isCellPeriodic_sub_parallelFlow H.periodic_velocity
  have hw1 : ContDiff ℝ 1 w := hwc.of_le one_le_two
  have hwj1 : ∀ j, ContDiff ℝ 1 fun y => w y j := contDiff_pi.1 hw1
  have hwn : ∀ j, Continuous fun y => w y j := fun j => (hwj1 j).continuous
  have hd : ∀ (κ : Fin 4) (j : Fin 3), Continuous (partialDeriv κ fun y => w y j) :=
    fun _ j => continuous_partialDeriv (hwj1 j)
  have hVx : Continuous fun x : Event => V (x 3) := hV.continuous.comp (continuous_apply 3)
  have cV' : Continuous fun x : Event => deriv V (x 3) :=
    hV1.continuous.comp (continuous_apply 3)
  have hdivw : ∀ x y, ∀ z ∈ Icc 0 h, spatialDiv w (layerPoint t x y z) = 0 := fun x y z hz =>
    (spatialDiv_sub_parallelFlow hVd (hv.differentiable two_ne_zero) _).trans
      (H.div_eq_zero ht x y z hz)
  have wall0 : ∀ x y, w (layerPoint t x y 0) = 0 := sub_parallelFlow_layerPoint lower ht
  have wallh : ∀ x y, w (layerPoint t x y h) = 0 := sub_parallelFlow_layerPoint upper ht
  -- the force that the basic flow exerts on the disturbance
  set f : VectorField := fun x i => -(V (x 3) * partialDeriv 1 (fun y => w y i) x)
    + -(if i = 0 then deriv V (x 3) * w x 2 else 0) with hf
  set E : ScalarField := fun x => ∑ i : Fin 3, w x i * partialDeriv 1 (fun y => w y i) x with hE
  set K : ScalarField := fun x => V (x 3) * E x with hK
  set R : ScalarField := fun x => deriv V (x 3) * (w x 0 * w x 2) with hR
  have cf : Continuous f := by
    refine continuous_pi fun i => Continuous.add (hVx.mul (hd _ _)).neg (Continuous.neg ?_)
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      exact cV'.mul (hwn 2)
    · simp only [hi, ite_false]
      exact continuous_const
  have key := hasDerivAt_layerIntegral_energy (L₁ := L₁) (L₂ := L₂) (a := ρ₀⁻¹) (ν := mu / ρ₀)
    (f := f) (h := h) hh.le hwc H.contDiff_pressure cf pw H.periodic_pressure hdivw
    (fun x y => by rw [wall0]; rfl) (fun x y => by rw [wallh]; rfl) fun x y z hz i =>
      materialDeriv_disturbance H hV hbase ht x y hz i
  have wall : ∀ a, (∀ x y, w (layerPoint t x y a) = 0) → planeIntegral L₁ L₂
      (fun x => ∑ i : Fin 3, w x i * partialDeriv 3 (fun y => w y i) x) t a = 0 := by
    intro a ha
    rw [planeIntegral_congr (g := fun _ => 0) fun x y => by simp [ha], planeIntegral_const,
      mul_zero]
  have cE : Continuous E := continuous_finsetSum _ fun i _ => (hwn i).mul (hd _ _)
  have cK : Continuous K := hVx.mul cE
  have cR : Continuous R := cV'.mul ((hwn 0).mul (hwn 2))
  have work : (fun x => ∑ i : Fin 3, f x i * w x i) = fun x => -K x - R x := by
    funext x
    simp only [hf, hK, hE, hR, Fin.sum_univ_three, ite_true, Fin.reduceEq, ite_false]
    ring
  have cK' : Continuous fun x => -K x := cK.neg
  rw [wall h wallh, wall 0 wall0, work, layerIntegral_sub cK' cR, layerIntegral_neg] at key
  have eK : layerIntegral L₁ L₂ h K t = 0 :=
    layerIntegral_parallel_transport (hV.of_le one_le_two) hw1 pw t
  refine key.congr_deriv ?_
  rw [eK]
  ring

end PhysicsMath.FluidDynamics.ShearFlows

module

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
  have hP : ContDiff ℝ 2 (parallelFlow V) := contDiff_parallelFlow hV
  have hwc : ContDiff ℝ 2 w := hv.sub hP
  have pw : IsCellPeriodic L₁ L₂ w := by
    have pP : IsCellPeriodic L₁ L₂ (parallelFlow V) := by
      intro x
      simp [parallelFlow]
    exact fun x => ⟨funext fun i => by simp only [hw, (H.periodic_velocity x).1, (pP x).1],
      funext fun i => by simp only [hw, (H.periodic_velocity x).2, (pP x).2]⟩
  have hw1 : ContDiff ℝ 1 w := hwc.of_le one_le_two
  have hwj : ∀ j, ContDiff ℝ 2 fun y => w y j := contDiff_pi.1 hwc
  have hwj1 : ∀ j, ContDiff ℝ 1 fun y => w y j := contDiff_pi.1 hw1
  have hwn : ∀ j, Continuous fun y => w y j := fun j => (hwj1 j).continuous
  have hd : ∀ (κ : Fin 4) (j : Fin 3), Continuous (partialDeriv κ fun y => w y j) :=
    fun _ j => continuous_partialDeriv (hwj1 j)
  have hVx : ContDiff ℝ 1 fun x : Event => V (x 3) :=
    (hV.of_le one_le_two).comp (contDiff_pi.1 contDiff_id (3 : Fin 4))
  have cV' : Continuous fun x : Event => deriv V (x 3) :=
    hV1.continuous.comp (continuous_apply 3)
  -- the components of the disturbance and their derivatives
  have hcomp : ∀ i : Fin 3, (fun y => w y i)
      = fun y => v y i - (![V (y 3), 0, 0] : Fin 3 → ℝ) i := fun _ => rfl
  have hvj : ∀ j, ContDiff ℝ 2 fun y => v y j := contDiff_pi.1 hv
  have hPj : ∀ j, ContDiff ℝ 2 fun y => parallelFlow V y j := contDiff_pi.1 hP
  have dP : ∀ (i : Fin 3) (κ : Fin 4) (x : Event), partialDeriv κ (fun y => parallelFlow V y i) x
      = if i = 0 then deriv V (x 3) * (Pi.single κ 1 : Event) 3 else 0 := by
    intro i κ x
    fin_cases i
    · exact partialDeriv_comp_height hVd κ x
    · exact partialDeriv_const κ (0 : ℝ) x
    · exact partialDeriv_const κ (0 : ℝ) x
  have dv : ∀ (i : Fin 3) (κ : Fin 4) (x : Event), partialDeriv κ (fun y => v y i) x
      = partialDeriv κ (fun y => w y i) x + partialDeriv κ (fun y => parallelFlow V y i) x := by
    intro i κ x
    have e : (fun y => v y i) = fun y => w y i + parallelFlow V y i := by
      funext y
      simp [hw]
    rw [e, partialDeriv_add ((hwj1 i).differentiable one_ne_zero x)
      (((hPj i).differentiable two_ne_zero) x)]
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
  have d2P : ∀ (i : Fin 3) (j : Fin 3) (x : Event),
      partialDeriv j.succ (partialDeriv j.succ fun y => parallelFlow V y i) x
        = if i = 0 ∧ j = 2 then deriv (deriv V) (x 3) else 0 := by
    intro i j x
    have e : partialDeriv j.succ (fun y => parallelFlow V y i)
        = fun y => if i = 0 then deriv V (y 3) * (Pi.single j.succ 1 : Event) 3 else 0 :=
      funext (dP i j.succ)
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
      rw [partialDeriv_comp_height (hV1.differentiable one_ne_zero)]
      rw [h3, mul_one]
  have hdivw : ∀ x y, ∀ z ∈ Icc 0 h, spatialDiv w (layerPoint t x y z) = 0 := by
    intro x y z hz
    have h0 := H.div_eq_zero ht x y z hz
    rw [spatialDiv] at h0 ⊢
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dv j, dP]
    fin_cases j
    · simp
    · simp
    · simp
  have wall0 : ∀ x y, w (layerPoint t x y 0) = 0 := fun x y => by
    funext i
    simp only [hw, lower.layerPoint ht, parallelFlow, layerPoint_apply_three, sub_self,
      Pi.zero_apply]
  have wallh : ∀ x y, w (layerPoint t x y h) = 0 := fun x y => by
    funext i
    simp only [hw, upper.layerPoint ht, parallelFlow, layerPoint_apply_three, sub_self,
      Pi.zero_apply]
  -- the terms of `∫ w · ∂ₜw`
  set A : ScalarField := fun x => ∑ i : Fin 3, w x i
    * ∑ j : Fin 3, w x j * partialDeriv j.succ (fun y => w y i) x with hA
  set B : ScalarField := fun x => ∑ i : Fin 3, w x i * partialDeriv i.succ p x with hB
  set C : ScalarField := fun x => ∑ i : Fin 3, w x i * spatialLaplacian (fun y => w y i) x
    with hC
  set E : ScalarField := fun x => ∑ i : Fin 3, w x i * partialDeriv 1 (fun y => w y i) x with hE
  set K : ScalarField := fun x => V (x 3) * E x with hK
  set R : ScalarField := fun x => deriv V (x 3) * (w x 0 * w x 2) with hR
  have cA : Continuous A := continuous_finsetSum _ fun i _ => (hwn i).mul
    (continuous_finsetSum _ fun j _ => (hwn j).mul (hd _ _))
  have cB : Continuous B := continuous_finsetSum _ fun i _ =>
    (hwn i).mul (continuous_partialDeriv H.contDiff_pressure)
  have cC : Continuous C := continuous_finsetSum _ fun i _ => (hwn i).mul
    (continuous_finsetSum _ fun j _ => continuous_partialDeriv
      (contDiff_partialDeriv (n := 1) (hwj i)))
  have cE : Continuous E := continuous_finsetSum _ fun i _ => (hwn i).mul (hd _ _)
  have cK : Continuous K := hVx.continuous.mul cE
  have cR : Continuous R := cV'.mul ((hwn 0).mul (hwn 2))
  have key : layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, w x i * partialDeriv 0 (fun y => w y i) x)
      t = layerIntegral L₁ L₂ h
        (fun x => -A x + -(ρ₀⁻¹) * B x + mu / ρ₀ * C x + -K x + -R x) t := by
    refine layerIntegral_congr hh.le fun x y z hz => ?_
    set q := layerPoint t x y z with hq
    have qz : q 3 = z := rfl
    have hns : ∀ i : Fin 3, partialDeriv 0 (fun y => w y i) q
        = -(∑ j : Fin 3, w q j * partialDeriv j.succ (fun y => w y i) q)
          + -(ρ₀⁻¹) * partialDeriv i.succ p q
          + mu / ρ₀ * spatialLaplacian (fun y => w y i) q
          + -(V z * partialDeriv 1 (fun y => w y i) q)
          + -(if i = 0 then deriv V z * w q 2 else 0) := by
      intro i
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
        simp only [spatialLaplacian, d2v, Finset.sum_add_distrib, d2P, qz]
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
    simp only [hA, hB, hC, hE, hK, hR, hns, Fin.sum_univ_three, qz]
    simp only [ite_true, Fin.reduceEq, ite_false]
    ring
  have c1 : Continuous fun x => -A x := cA.neg
  have c2 : Continuous fun x => -(ρ₀⁻¹) * B x := continuous_const.mul cB
  have c3 : Continuous fun x => mu / ρ₀ * C x := continuous_const.mul cC
  have c4 : Continuous fun x => -K x := cK.neg
  have c5 : Continuous fun x => -R x := cR.neg
  have c12 := c1.fun_add c2
  have c123 := c12.fun_add c3
  have c1234 := c123.fun_add c4
  rw [layerIntegral_add c1234 c5, layerIntegral_add c123 c4, layerIntegral_add c12 c3,
    layerIntegral_add c1 c2, layerIntegral_neg, layerIntegral_const_mul,
    layerIntegral_const_mul, layerIntegral_neg, layerIntegral_neg] at key
  have eA : layerIntegral L₁ L₂ h A t = 0 := layerIntegral_inner_convective hh.le hwc pw hdivw
    (fun x y => by rw [wall0]; rfl) (fun x y => by rw [wallh]; rfl)
  have eB : layerIntegral L₁ L₂ h B t = 0 := layerIntegral_inner_gradient hh.le
    H.contDiff_pressure hw1 H.periodic_pressure pw hdivw
    (fun x y => by rw [wall0]; rfl) (fun x y => by rw [wallh]; rfl)
  have eC : layerIntegral L₁ L₂ h C t = -layerIntegral L₁ L₂ h (gradSq w) t := by
    have h1 := layerIntegral_inner_laplacian (h := h) hwc pw t
    have z : ∀ a, (∀ x y, w (layerPoint t x y a) = 0) → planeIntegral L₁ L₂
        (fun x => ∑ i : Fin 3, w x i * partialDeriv 3 (fun y => w y i) x) t a = 0 := by
      intro a ha
      rw [planeIntegral_congr (g := fun _ => 0) fun x y => by simp [ha], planeIntegral_const,
        mul_zero]
    rw [z h wallh, z 0 wall0, sub_zero, zero_sub] at h1
    exact h1
  -- the transport by the basic flow integrates to zero
  have eK : layerIntegral L₁ L₂ h K t = 0 := by
    set F : ScalarField := fun x => V (x 3) * ∑ i : Fin 3, w x i ^ 2 with hF
    have hsq : ContDiff ℝ 1 fun x => ∑ i : Fin 3, w x i ^ 2 :=
      ContDiff.sum fun i _ => (hwj1 i).pow 2
    have hFc : ContDiff ℝ 1 F := hVx.mul hsq
    have pF : IsCellPeriodic L₁ L₂ F := by
      refine IsCellPeriodic.mul (fun x => ?_) (pw.comp fun a => ∑ i : Fin 3, a i ^ 2)
      simp
    have dF : partialDeriv 1 F = fun x => 2 * K x := by
      funext x
      have h1 : HasFDerivAt (fun x : Event => V (x 3))
          (deriv V (x 3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) x :=
        (hVd (x 3)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x)
      have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
        ((hwj1 i).differentiable one_ne_zero x).hasFDerivAt.pow 2
      have h3 := (h1.mul h2).fderiv
      unfold partialDeriv
      change fderiv ℝ ((fun x : Event => V (x 3)) * fun x => ∑ i : Fin 3, w x i ^ 2) x _ = _
      rw [h3]
      have s1 : (Pi.single 1 1 : Event) 3 = 0 := Pi.single_eq_of_ne (by decide) _
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.proj_apply, s1, smul_eq_mul, mul_zero, add_zero, hK, hE,
        Fin.sum_univ_three, partialDeriv, Nat.add_one_sub_one, pow_one, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring
    have h1 := layerIntegral_partialDeriv_one (h := h) hFc pF t
    rw [dF, layerIntegral_const_mul] at h1
    linarith
  simp only [eA, eB, eC, eK, neg_zero, mul_zero, add_zero, zero_add] at key
  have hsq : ∀ s, layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, w x i ^ 2) s
      = ∑ i : Fin 3, layerIntegral L₁ L₂ h (fun x => w x i ^ 2) s := fun s =>
    layerIntegral_sum _ fun i _ => (hwn i).pow 2
  have hder := (HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    hasDerivAt_layerIntegral_sq (L₁ := L₁) (L₂ := L₂) (h := h) (hwj1 i) t).const_mul (1 / 2 : ℝ)
  simp only [← hsq] at hder
  refine hder.congr_deriv ?_
  have cT : ∀ i : Fin 3, Continuous fun x => w x i * partialDeriv 0 (fun y => w y i) x :=
    fun i => (hwn i).mul (hd _ _)
  rw [← Finset.mul_sum, ← layerIntegral_sum _ fun i _ => cT i, key]
  ring

end PhysicsMath.FluidDynamics.ShearFlows

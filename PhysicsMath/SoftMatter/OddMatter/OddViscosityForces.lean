module

public import PhysicsMath.SoftMatter.OddMatter.OddViscosity

/-!
# The forces of an odd viscous fluid on walls

Although the odd viscosity `η` cannot be seen in the velocity of an incompressible flow
(`OddViscosity.lean`), it acts on walls. On a closed curve the total force is that of the fluid
without `η` with the pressure `p + η ω`, and the total torque differs from it by `-2η` times the
flux through the curve. For a rigid body the flux vanishes; for a growing cylinder it does not.

## Physical assumptions
The constitutive law `planeFluidStress` of `OddViscosity.lean`.

## Main results
- `boundaryForce_eq`, `boundaryTorque_eq`
- `boundaryFlux_eq_zero_of_rigid`: no flux through the surface of a rigid motion
- `boundaryFlux_sourceFlow_circle`: the flux of a source through a circle
- `torque_growing_cylinder`: **a cylinder whose radius grows feels the torque `-2η dA/dt`**

## Not covered
Boundary conditions for the fluid and existence of flows around bodies.

## References
- D. Banerjee, A. Souslov, A. G. Abanov, V. Vitelli, *Odd viscosity in chiral active fluids*,
  Nat. Commun. **8**, 1573 (2017)
- S. Ganeshan, A. G. Abanov, *Odd viscosity in two-dimensional incompressible fluids*, Phys. Rev.
  Fluids **2**, 094101 (2017)
-/

@[expose] public section

open Real Matrix PhysicsMath.Mathematics
open scoped Matrix

namespace PhysicsMath.SoftMatter.OddMatter

variable {w : (Fin 2 → ℝ) → Fin 2 → ℝ}

/-- The total force on the closed curve `γ` (counterclockwise, derivative `γ'`, period `T`) from the
stress `σ`: `∮ σ n ds` with `n ds = (dy, -dx)`, the outward normal. -/
noncomputable def boundaryForce (σ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (γ γ' : ℝ → Fin 2 → ℝ) (T : ℝ) (i : Fin 2) : ℝ :=
  ∫ s in (0)..T, (σ (γ s) *ᵥ ![γ' s 1, -γ' s 0]) i

/-- The total torque `∮ (x - c) × σ n ds` about the point `c`. -/
noncomputable def boundaryTorque (σ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ)
    (γ γ' : ℝ → Fin 2 → ℝ) (T : ℝ) : ℝ :=
  ∫ s in (0)..T, ((γ s 0 - c 0) * (σ (γ s) *ᵥ ![γ' s 1, -γ' s 0]) 1
    - (γ s 1 - c 1) * (σ (γ s) *ᵥ ![γ' s 1, -γ' s 0]) 0)

/-- The flux `∮ v · n ds` out of the closed curve. -/
noncomputable def boundaryFlux (w : (Fin 2 → ℝ) → Fin 2 → ℝ) (γ γ' : ℝ → Fin 2 → ℝ) (T : ℝ) :
    ℝ :=
  ∫ s in (0)..T, (w (γ s) 0 * γ' s 1 - w (γ s) 1 * γ' s 0)

/-- A closed `C¹` curve and a flow that is differentiable and incompressible at its points, with a
velocity gradient and a pressure that are continuous along it. -/
structure IsAdmissibleBoundary (w : (Fin 2 → ℝ) → Fin 2 → ℝ) (p : (Fin 2 → ℝ) → ℝ)
    (γ γ' : ℝ → Fin 2 → ℝ) (T : ℝ) : Prop where
  hasDerivAt : ∀ s, HasDerivAt γ (γ' s) s
  continuous_deriv : Continuous γ'
  closed : γ T = γ 0
  differentiableAt : ∀ s, DifferentiableAt ℝ w (γ s)
  incompressible : ∀ s, planeDivergence w (γ s) = 0
  continuous_gradient : Continuous fun s => planeGradient w (γ s)
  continuous_pressure : Continuous fun s => p (γ s)

variable {p : (Fin 2 → ℝ) → ℝ} {γ γ' : ℝ → Fin 2 → ℝ} {T : ℝ}

/-- The chain rule along the curve: `d v(γ(s)) = G γ' ds`. -/
theorem hasDerivAt_velocity_along (h : IsAdmissibleBoundary w p γ γ' T) (s : ℝ) (i : Fin 2) :
    HasDerivAt (fun r => w (γ r) i) ((planeGradient w (γ s) *ᵥ γ' s) i) s := by
  have hw : DifferentiableAt ℝ (fun y => w y i) (γ s) :=
    differentiableAt_pi.1 (h.differentiableAt s) i
  refine (hw.hasFDerivAt.comp_hasDerivAt s (h.hasDerivAt s)).congr_deriv ?_
  rw [fderiv_apply_eq_sum]
  simp [mulVec, dotProduct, planeGradient, mul_comm]

/-- The traction of the fluid with `η` is that of the fluid without it with the pressure `p + η ω`,
minus `2η` times the derivative of the velocity along the curve. -/
private theorem traction_eq (μ η : ℝ) {x : Fin 2 → ℝ} (hd : planeDivergence w x = 0)
    (τ : Fin 2 → ℝ) (i : Fin 2) :
    (planeFluidStress μ η p w x *ᵥ ![τ 1, -τ 0]) i
      = (planeFluidStress μ 0 (fun z => p z + η * planeVorticity w z) w x *ᵥ ![τ 1, -τ 0]) i
        - 2 * η * (planeGradient w x *ᵥ τ) i := by
  have h11 : planeGradient w x 1 1 = -planeGradient w x 0 0 := by
    simp only [planeDivergence, planeDilation] at hd
    linarith
  fin_cases i <;>
    simp [planeFluidStress, oddViscousStress, oddStress, planeDilation, shearStraight,
      shearDiagonal,
      planeVorticity, localRotation, mulVec, dotProduct, Fin.sum_univ_two, h11] <;> ring

/-- The odd stress depends continuously on the velocity gradient. -/
theorem continuous_oddViscousStress (η : ℝ) : Continuous (oddViscousStress η) := by
  have h : ∀ k l : Fin 2, Continuous fun G : Matrix (Fin 2) (Fin 2) ℝ => G k l :=
    fun k l => continuous_id.matrix_elem k l
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [oddViscousStress_entries, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      cons_val_one, Fin.zero_eta, Fin.mk_one] <;>
    fun_prop

private theorem continuous_traction (h : IsAdmissibleBoundary w p γ γ' T) (μ η : ℝ) (i : Fin 2) :
    Continuous fun s => (planeFluidStress μ η p w (γ s) *ᵥ ![γ' s 1, -γ' s 0]) i := by
  have hG := h.continuous_gradient
  have hσ : Continuous fun s => planeFluidStress μ η p w (γ s) :=
    ((h.continuous_pressure.neg.smul continuous_const).add
      ((hG.add hG.matrix_transpose).const_smul μ)).add ((continuous_oddViscousStress η).comp hG)
  have h0 : Continuous fun s => γ' s 0 := (continuous_apply 0).comp h.continuous_deriv
  have h1 : Continuous fun s => γ' s 1 := (continuous_apply 1).comp h.continuous_deriv
  have hn : Continuous fun s => ![γ' s 1, -γ' s 0] := by
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact h1
    · exact h0.neg
  exact (continuous_apply i).comp (hσ.matrix_mulVec hn)

private theorem shifted (h : IsAdmissibleBoundary w p γ γ' T) (η : ℝ) :
    IsAdmissibleBoundary w (fun z => p z + η * planeVorticity w z) γ γ' T := by
  refine { h with continuous_pressure := ?_ }
  have h10 := h.continuous_gradient.matrix_elem 1 0
  have h01 := h.continuous_gradient.matrix_elem 0 1
  exact h.continuous_pressure.add (continuous_const.mul (h10.sub h01))

/-- **Total force on a wall**: `η` enters only through the shift `η ω` of the pressure. -/
theorem boundaryForce_eq (h : IsAdmissibleBoundary w p γ γ' T) (μ η : ℝ) (i : Fin 2) :
    boundaryForce (planeFluidStress μ η p w) γ γ' T i
      = boundaryForce (planeFluidStress μ 0 (fun z => p z + η * planeVorticity w z) w)
        γ γ' T i := by
  have hc := continuous_traction (shifted h η) μ 0 i
  have hv : Continuous fun s => (planeGradient w (γ s) *ᵥ γ' s) i :=
    (continuous_apply i).comp (h.continuous_gradient.matrix_mulVec h.continuous_deriv)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
    (fun s _ => hasDerivAt_velocity_along h s i) (hv.intervalIntegrable _ _)
  rw [h.closed, sub_self] at hi
  unfold boundaryForce
  rw [intervalIntegral.integral_congr fun s _ => traction_eq μ η (h.incompressible s) (γ' s) i,
    intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      ((hv.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul, hi,
    mul_zero, sub_zero]

/-- **Total torque on a wall**: beyond the shift of the pressure, `η` gives `-2η` times the flux
through the curve. -/
theorem boundaryTorque_eq (h : IsAdmissibleBoundary w p γ γ' T) (μ η : ℝ) (c : Fin 2 → ℝ) :
    boundaryTorque (planeFluidStress μ η p w) c γ γ' T
      = boundaryTorque (planeFluidStress μ 0 (fun z => p z + η * planeVorticity w z) w) c γ γ' T
        - 2 * η * boundaryFlux w γ γ' T := by
  have hc := continuous_traction (shifted h η) μ 0
  have hγ : Continuous γ := continuous_iff_continuousAt.2 fun s => (h.hasDerivAt s).continuousAt
  have hγi : ∀ i, Continuous fun s => γ s i - c i := fun i =>
    ((continuous_apply i).comp hγ).sub continuous_const
  have hw : ∀ i, Continuous fun s => w (γ s) i := fun i =>
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_velocity_along h s i).continuousAt
  have h0 : Continuous fun s => γ' s 0 := (continuous_apply 0).comp h.continuous_deriv
  have h1 : Continuous fun s => γ' s 1 := (continuous_apply 1).comp h.continuous_deriv
  have hv : ∀ i, Continuous fun s => (planeGradient w (γ s) *ᵥ γ' s) i := fun i =>
    (continuous_apply i).comp (h.continuous_gradient.matrix_mulVec h.continuous_deriv)
  -- the derivative of `(x - c) × v` along the curve
  set L : ℝ → ℝ := fun s => (γ' s 0 * w (γ s) 1 + (γ s 0 - c 0) * (planeGradient w (γ s) *ᵥ γ' s) 1)
    - (γ' s 1 * w (γ s) 0 + (γ s 1 - c 1) * (planeGradient w (γ s) *ᵥ γ' s) 0) with hL
  have hLc : Continuous L :=
    ((h0.mul (hw 1)).add ((hγi 0).mul (hv 1))).sub ((h1.mul (hw 0)).add ((hγi 1).mul (hv 0)))
  have hLd : ∀ s, HasDerivAt (fun r => (γ r 0 - c 0) * w (γ r) 1 - (γ r 1 - c 1) * w (γ r) 0)
      (L s) s := fun s =>
    (((hasDerivAt_pi.1 (h.hasDerivAt s) 0).sub_const (c 0)).mul
        (hasDerivAt_velocity_along h s 1)).sub
      (((hasDerivAt_pi.1 (h.hasDerivAt s) 1).sub_const (c 1)).mul
        (hasDerivAt_velocity_along h s 0))
  have hLi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (fun s _ => hLd s)
    (hLc.intervalIntegrable _ _)
  rw [h.closed, sub_self] at hLi
  set F : ℝ → ℝ := fun s => w (γ s) 0 * γ' s 1 - w (γ s) 1 * γ' s 0 with hF
  have hFc : Continuous F := ((hw 0).mul h1).sub ((hw 1).mul h0)
  set M : ℝ → ℝ := fun s => (γ s 0 - c 0)
      * (planeFluidStress μ 0 (fun z => p z + η * planeVorticity w z) w (γ s)
          *ᵥ ![γ' s 1, -γ' s 0]) 1
    - (γ s 1 - c 1)
      * (planeFluidStress μ 0 (fun z => p z + η * planeVorticity w z) w (γ s)
          *ᵥ ![γ' s 1, -γ' s 0]) 0 with hM
  have hMc : Continuous M := ((hγi 0).mul (hc 1)).sub ((hγi 1).mul (hc 0))
  have hpt : ∀ s, (γ s 0 - c 0) * (planeFluidStress μ η p w (γ s) *ᵥ ![γ' s 1, -γ' s 0]) 1
      - (γ s 1 - c 1) * (planeFluidStress μ η p w (γ s) *ᵥ ![γ' s 1, -γ' s 0]) 0
      = M s - 2 * η * L s - 2 * η * F s := by
    intro s
    rw [traction_eq μ η (h.incompressible s) (γ' s) 0,
      traction_eq μ η (h.incompressible s) (γ' s) 1]
    simp only [hM, hL, hF]
    ring
  have i1 : IntervalIntegrable (fun s => M s - 2 * η * L s) MeasureTheory.volume 0 T :=
    (hMc.sub (hLc.const_mul _)).intervalIntegrable _ _
  unfold boundaryTorque boundaryFlux
  rw [intervalIntegral.integral_congr fun s _ => hpt s,
    intervalIntegral.integral_sub i1 ((hFc.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_sub (hMc.intervalIntegrable _ _)
      ((hLc.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hLi, mul_zero,
    sub_zero]

/-- **A rigid body**: if on the curve the velocity is that of a rigid motion `U + Ω (-y, x)`, no
fluid crosses the curve; then `η` enters the total torque, as the force, only through the pressure
shift. -/
theorem boundaryFlux_eq_zero_of_rigid (hγ : ∀ s, HasDerivAt γ (γ' s) s) (hc : Continuous γ')
    (hT : γ T = γ 0) {U : Fin 2 → ℝ} {Ω : ℝ}
    (hr : ∀ s, w (γ s) = ![U 0 - Ω * γ s 1, U 1 + Ω * γ s 0]) : boundaryFlux w γ γ' T = 0 := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun s => (hγ s).continuousAt
  have hd : ∀ s, HasDerivAt
      (fun r => U 0 * γ r 1 - U 1 * γ r 0 - Ω / 2 * (γ r 0 ^ 2 + γ r 1 ^ 2))
      (w (γ s) 0 * γ' s 1 - w (γ s) 1 * γ' s 0) s := by
    intro s
    have a := hasDerivAt_pi.1 (hγ s) 0
    have b := hasDerivAt_pi.1 (hγ s) 1
    refine (((b.const_mul (U 0)).sub (a.const_mul (U 1))).sub
      (((a.fun_pow 2).add (b.fun_pow 2)).const_mul (Ω / 2))).congr_deriv ?_
    rw [hr]
    simp only [cons_val_zero, cons_val_one, cons_val_fin_one]
    push_cast
    ring
  have hi : IntervalIntegrable (fun s => w (γ s) 0 * γ' s 1 - w (γ s) 1 * γ' s 0)
      MeasureTheory.volume 0 T := by
    refine Continuous.intervalIntegrable ?_ _ _
    simp only [hr, cons_val_zero, cons_val_one, cons_val_fin_one]
    fun_prop
  rw [boundaryFlux, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi, hT,
    sub_self]

/-! ### A growing cylinder -/

/-- The potential flow `v = a x / |x|²` outside a cylinder whose radius grows. -/
noncomputable def sourceFlow (a : ℝ) : (Fin 2 → ℝ) → Fin 2 → ℝ :=
  fun x i => a * x i / (x 0 ^ 2 + x 1 ^ 2)

/-- The velocity gradient of the source flow. -/
theorem planeGradient_sourceFlow (a : ℝ) {x : Fin 2 → ℝ} (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) :
    DifferentiableAt ℝ (sourceFlow a) x ∧ planeGradient (sourceFlow a) x
      = (a / (x 0 ^ 2 + x 1 ^ 2) ^ 2) •
        !![x 1 ^ 2 - x 0 ^ 2, -(2 * x 0 * x 1); -(2 * x 0 * x 1), x 0 ^ 2 - x 1 ^ 2] := by
  have hr : HasFDerivAt (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2)
      ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
        + (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) x := by
    refine (((hasFDerivAt_apply 0 x).pow 2).add ((hasFDerivAt_apply 1 x).pow 2)).congr_fderiv ?_
    ext v
    simp
  have hnum : ∀ i : Fin 2, HasFDerivAt (fun y : Fin 2 → ℝ => a * y i)
      (a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i) x := fun i =>
    (hasFDerivAt_apply i x).const_mul a
  have hcomp : ∀ i : Fin 2, HasFDerivAt (fun y => sourceFlow a y i)
      ((a * x i) • ((-((x 0 ^ 2 + x 1 ^ 2) ^ 2)⁻¹) •
          ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
            + (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1))
        + (x 0 ^ 2 + x 1 ^ 2)⁻¹ •
          (a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i)) x := by
    intro i
    have hinv := (hasDerivAt_inv hx).comp_hasFDerivAt x hr
    have h := (hnum i).mul hinv
    have hfun : (fun y => sourceFlow a y i)
        = fun y => a * y i * (y 0 ^ 2 + y 1 ^ 2)⁻¹ := by
      funext y
      rw [sourceFlow, div_eq_mul_inv]
    rw [hfun]
    exact h
  refine ⟨differentiableAt_pi.2 fun i => (hcomp i).differentiableAt, ?_⟩
  ext i j
  rw [planeGradient, of_apply, partialDeriv, (hcomp i).fderiv]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same, ne_eq, one_ne_zero, zero_ne_one,
      not_false_eq_true, Pi.single_eq_of_ne, smul_eq_mul, Matrix.smul_apply, of_apply, cons_val',
      cons_val_zero, cons_val_fin_one, cons_val_one] <;> field_simp <;> ring

/-- The source flow is radial, and so is its velocity gradient along the radius:
`G x = -(a/|x|²) x`. -/
theorem planeGradient_sourceFlow_mulVec (a : ℝ) {x : Fin 2 → ℝ} (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) :
    planeGradient (sourceFlow a) x *ᵥ x = (-(a / (x 0 ^ 2 + x 1 ^ 2))) • x := by
  rw [(planeGradient_sourceFlow a hx).2]
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
      Pi.smul_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
      smul_eq_mul] <;> field_simp <;> ring

/-- Without odd viscosity the fluid with the source flow pushes a circle around the origin only
radially, whatever the pressure. -/
private theorem planeFluidStress_sourceFlow_mulVec (μ a : ℝ) (p : (Fin 2 → ℝ) → ℝ)
    {x : Fin 2 → ℝ} (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) :
    planeFluidStress μ 0 p (sourceFlow a) x *ᵥ x
      = (-(p x) - 2 * μ * (a / (x 0 ^ 2 + x 1 ^ 2))) • x := by
  have hT : (planeGradient (sourceFlow a) x)ᵀ = planeGradient (sourceFlow a) x := by
    rw [(planeGradient_sourceFlow a hx).2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h0 : oddViscousStress 0 (planeGradient (sourceFlow a) x) = 0 := by
    rw [oddViscousStress_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [planeFluidStress, hT, h0, add_zero, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
    add_mulVec, planeGradient_sourceFlow_mulVec a hx]
  module

/-- The circle of radius `R ≠ 0` is an admissible boundary of the source flow. -/
private theorem isAdmissibleBoundary_sourceFlow_circle (a q : ℝ) {R : ℝ} (hR : R ≠ 0) :
    IsAdmissibleBoundary (sourceFlow a) (fun _ => q) (fun s => ![R * cos s, R * sin s])
      (fun s => ![-(R * sin s), R * cos s]) (2 * π) := by
  set γ : ℝ → Fin 2 → ℝ := fun s => ![R * cos s, R * sin s] with hγ
  have hr : ∀ s, γ s 0 ^ 2 + γ s 1 ^ 2 = R ^ 2 := by
    intro s
    simp only [hγ, cons_val_zero, cons_val_one, cons_val_fin_one]
    linear_combination R ^ 2 * sin_sq_add_cos_sq s
  have hr0 : ∀ s, γ s 0 ^ 2 + γ s 1 ^ 2 ≠ 0 := fun s => by
    rw [hr]
    exact pow_ne_zero 2 hR
  have hG : ∀ s, planeGradient (sourceFlow a) (γ s) = (a / R ^ 4) •
      !![γ s 1 ^ 2 - γ s 0 ^ 2, -(2 * γ s 0 * γ s 1);
        -(2 * γ s 0 * γ s 1), γ s 0 ^ 2 - γ s 1 ^ 2] := by
    intro s
    rw [(planeGradient_sourceFlow a (hr0 s)).2, hr]
    congr 1
    ring
  have hγ0 : ∀ i, Continuous fun s => γ s i := by
    intro i
    fin_cases i <;> simp [hγ] <;> fun_prop
  refine ⟨fun s => ?_, ?_, ?_, fun s => (planeGradient_sourceFlow a (hr0 s)).1, fun s => ?_,
    ?_, continuous_const⟩
  · refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [hγ] using (hasDerivAt_cos s).const_mul R
    · simpa [hγ] using (hasDerivAt_sin s).const_mul R
  · refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  · simp [hγ]
  · simp only [planeDivergence, planeDilation, hG, Matrix.smul_apply, of_apply, cons_val',
      cons_val_zero, cons_val_fin_one, cons_val_one, smul_eq_mul]
    ring
  · simp only [hG]
    have h0 := hγ0 0
    have h1 := hγ0 1
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The flux of the source flow `a x/|x|²` through a circle around the origin is `2π a`. -/
theorem boundaryFlux_sourceFlow_circle (a : ℝ) {R : ℝ} (hR : R ≠ 0) :
    boundaryFlux (sourceFlow a) (fun s => ![R * cos s, R * sin s])
        (fun s => ![-(R * sin s), R * cos s]) (2 * π)
      = 2 * π * a := by
  have h : ∀ s, sourceFlow a ![R * cos s, R * sin s] 0 * ![-(R * sin s), R * cos s] 1
      - sourceFlow a ![R * cos s, R * sin s] 1 * ![-(R * sin s), R * cos s] 0 = a := by
    intro s
    have hr : (R * cos s) ^ 2 + (R * sin s) ^ 2 = R ^ 2 := by
      linear_combination R ^ 2 * sin_sq_add_cos_sq s
    simp only [sourceFlow, cons_val_zero, cons_val_one, cons_val_fin_one, hr]
    field_simp
    linear_combination a * cos_sq_add_sin_sq s
  simp only [boundaryFlux, h, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- **A growing cylinder feels a torque**: on the circle of radius `R`, the fluid with the source
flow `a x/|x|²` and a constant pressure exerts the torque `-4π η a = -2η dA/dt`, where
`dA/dt = 2π a` is the rate at which the area of the cylinder grows. -/
theorem torque_growing_cylinder (μ η a q : ℝ) {R : ℝ} (hR : R ≠ 0) :
    boundaryTorque (planeFluidStress μ η (fun _ => q) (sourceFlow a)) 0
        (fun s => ![R * cos s, R * sin s]) (fun s => ![-(R * sin s), R * cos s]) (2 * π)
      = -(2 * η) * (2 * π * a) := by
  have hns : boundaryTorque (planeFluidStress μ 0
      (fun z => q + η * planeVorticity (sourceFlow a) z) (sourceFlow a)) 0
      (fun s => ![R * cos s, R * sin s]) (fun s => ![-(R * sin s), R * cos s]) (2 * π) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s _ => ?_).trans
      intervalIntegral.integral_zero
    have hn : ![![-(R * sin s), R * cos s] 1, -![-(R * sin s), R * cos s] 0]
        = ![R * cos s, R * sin s] := by
      ext i
      fin_cases i <;> simp
    have hr : (![R * cos s, R * sin s] : Fin 2 → ℝ) 0 ^ 2 + ![R * cos s, R * sin s] 1 ^ 2 ≠ 0 := by
      have h : (R * cos s) ^ 2 + (R * sin s) ^ 2 = R ^ 2 := by
        linear_combination R ^ 2 * sin_sq_add_cos_sq s
      simp only [cons_val_zero, cons_val_one, cons_val_fin_one, h]
      exact pow_ne_zero 2 hR
    simp only [hn, planeFluidStress_sourceFlow_mulVec _ _ _ hr, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, sub_zero]
    ring
  rw [boundaryTorque_eq (isAdmissibleBoundary_sourceFlow_circle a q hR), hns,
    boundaryFlux_sourceFlow_circle a hR]
  ring

end PhysicsMath.SoftMatter.OddMatter

module

public import PhysicsMath.FluidDynamics.Convection.Boussinesq
public import PhysicsMath.Mathematics.DiagonalScaling
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Where the Rayleigh and Prandtl numbers come from

A layer of thickness `h` between walls at the temperatures `T₀ + ΔT` (below) and `T₀` (above),
in the approximation of Boussinesq with gravity `g`, thermal expansion `α`, kinematic viscosity
`ν`, heat diffusivity `κ` and reference density `ρ₀`:
`∂ₜv + v·∇v = −∇P/ρ₀ + g α (T − T₀) e₃ + ν Δv`, `∂ₜT + v·∇T = κ ΔT`, `div v = 0`.

In units of `h`, `h²/κ` and `ΔT` every solution becomes a solution of `IsBoussinesqFlow` with
`Ra = g α ΔT h³/(ν κ)` and `Pr = ν/κ`. So everything proved for these equations holds for the
dimensional ones. `StatisticalMechanics/SelfOrganization/Patterns/Convection.lean` takes the
linearization of these equations in two dimensions as its input.

## Physical assumptions
The equations of Boussinesq above and the boundary conditions `v₃ = 0`, `v₁∂₃v₁ + v₂∂₃v₂ = 0`
(rigid or free walls), with the given temperatures.

## Main definitions
- `IsDimensionalBoussinesq`

## Main results
- `IsDimensionalBoussinesq.isBoussinesqFlow`
-/

@[expose] public section

open Set PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Convection

/-- A flow of Boussinesq in physical units in the layer `0 ≤ x₃ ≤ h`, periodic in the horizontal
directions, at the times of the set `S`. `P` is the pressure without the hydrostatic pressure of
the reference density. -/
structure IsDimensionalBoussinesq (g α ν κ ρ₀ T₀ ΔT h L₁ L₂ : ℝ) (S : Set ℝ) (v : VectorField)
    (T P : ScalarField) : Prop where
  viscosity_pos : 0 < ν
  diffusivity_pos : 0 < κ
  density_pos : 0 < ρ₀
  height_pos : 0 < h
  temperature_difference_ne_zero : ΔT ≠ 0
  period_one_pos : 0 < L₁
  period_two_pos : 0 < L₂
  contDiff_velocity : ContDiff ℝ 2 v
  contDiff_temperature : ContDiff ℝ 2 T
  contDiff_pressure : ContDiff ℝ 1 P
  periodic_velocity : IsCellPeriodic L₁ L₂ v
  periodic_temperature : IsCellPeriodic L₁ L₂ T
  periodic_pressure : IsCellPeriodic L₁ L₂ P
  /-- The equation of motion with the buoyancy `g α (T − T₀)`. -/
  momentum : ∀ x : Event, x 0 ∈ S → x 3 ∈ Icc (0 : ℝ) h → ∀ i,
    materialDeriv v (fun y => v y i) x
      = -partialDeriv i.succ P x / ρ₀ + (![0, 0, g * α * (T x - T₀)] : Fin 3 → ℝ) i
        + ν * spatialLaplacian (fun y => v y i) x
  /-- Heat is transported and conducted. -/
  heat : ∀ x : Event, x 0 ∈ S → x 3 ∈ Icc (0 : ℝ) h →
    materialDeriv v T x = κ * spatialLaplacian T x
  /-- The fluid is incompressible. -/
  incompressible : ∀ x : Event, x 0 ∈ S → x 3 ∈ Icc (0 : ℝ) h → spatialDiv v x = 0
  /-- The lower wall is warmer by `ΔT`. -/
  lower_temperature : ∀ x : Event, x 0 ∈ S → x 3 = 0 → T x = T₀ + ΔT
  upper_temperature : ∀ x : Event, x 0 ∈ S → x 3 = h → T x = T₀
  /-- The fluid does not cross the walls and they do no work on it. -/
  walls : ∀ x : Event, x 0 ∈ S → x 3 = 0 ∨ x 3 = h → v x 2 = 0
    ∧ v x 0 * partialDeriv 3 (fun y => v y 0) x + v x 1 * partialDeriv 3 (fun y => v y 1) x = 0

/-- **The equations in units of the layer**: with lengths in units of `h`, times in units of
`h²/κ` and temperatures in units of `ΔT`, a dimensional flow is a flow of Boussinesq with
`Pr = ν/κ` and `Ra = g α ΔT h³/(ν κ)`. -/
theorem IsDimensionalBoussinesq.isBoussinesqFlow {g α ν κ ρ₀ T₀ ΔT h L₁ L₂ : ℝ} {S : Set ℝ}
    {v : VectorField} {T P : ScalarField}
    (H : IsDimensionalBoussinesq g α ν κ ρ₀ T₀ ΔT h L₁ L₂ S v T P) :
    IsBoussinesqFlow (ν / κ) (g * α * ΔT * h ^ 3 / (ν * κ)) (L₁ / h) (L₂ / h)
      {s | h ^ 2 / κ * s ∈ S}
      (fun x i => h / κ * v (scaleCoordinates ![h ^ 2 / κ, h, h, h] x) i)
      (fun x => (T (scaleCoordinates ![h ^ 2 / κ, h, h, h] x) - T₀) / ΔT - (1 - x 3))
      (fun x => h ^ 2 / (ρ₀ * κ * ν) * P (scaleCoordinates ![h ^ 2 / κ, h, h, h] x)
        - g * α * ΔT * h ^ 3 / (ν * κ) * (x 3 - x 3 ^ 2 / 2)) := by
  have hν := H.viscosity_pos
  have hκ := H.diffusivity_pos
  have hρ := H.density_pos
  have hh := H.height_pos
  have hΔ := H.temperature_difference_ne_zero
  set a : Fin 4 → ℝ := ![h ^ 2 / κ, h, h, h] with ha
  set A := scaleCoordinates a with hA
  set Ra := g * α * ΔT * h ^ 3 / (ν * κ) with hRa
  have a0 : a 0 = h ^ 2 / κ := rfl
  have a3 : a 3 = h := rfl
  have asucc : ∀ i : Fin 3, a i.succ = h := fun i => by fin_cases i <;> rfl
  have A0 : ∀ x : Event, A x 0 = h ^ 2 / κ * x 0 := fun x => rfl
  have A3 : ∀ x : Event, A x 3 = h * x 3 := fun x => rfl
  have hv := H.contDiff_velocity
  have hvj : ∀ j, ContDiff ℝ 2 fun y => v y j := contDiff_pi.1 hv
  have hT := H.contDiff_temperature
  have dx3 : ∀ (κ' : Fin 4) (x : Event),
      partialDeriv κ' (fun y : Event => y 3) x = if κ' = 3 then 1 else 0 := by
    intro κ' x
    unfold partialDeriv
    rw [(hasFDerivAt_apply (3 : Fin 4) x).fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  have cx3 : ContDiff ℝ 2 fun y : Event => y 3 := contDiff_pi.1 contDiff_id 3
  -- derivatives of composed functions
  have comp : ∀ (f : ScalarField), ContDiff ℝ 2 f → ∀ c : ℝ,
      (∀ (κ' : Fin 4) x, partialDeriv κ' (fun y => c * f (A y)) x
          = c * a κ' * partialDeriv κ' f (A x))
        ∧ ∀ (κ' : Fin 4) x, partialDeriv κ' (partialDeriv κ' fun y => c * f (A y)) x
          = c * a κ' * a κ' * partialDeriv κ' (partialDeriv κ' f) (A x) := by
    intro f hf c
    have first : ∀ (f : ScalarField), Differentiable ℝ f → ∀ (c : ℝ) (κ' : Fin 4) (x : Event),
        partialDeriv κ' (fun y => c * f (A y)) x = c * a κ' * partialDeriv κ' f (A x) := by
      intro f hf c κ' x
      have h := partialDeriv_comp_scaleCoordinates (f := fun y => c * f y) a κ' (x := x)
        ((hf _).const_mul c)
      rw [← hA, smul_eq_mul] at h
      rw [h]
      unfold partialDeriv
      rw [fderiv_const_mul (hf _), _root_.smul_apply, smul_eq_mul]
      ring
    have df := hf.differentiable two_ne_zero
    refine ⟨first f df c, fun κ' x => ?_⟩
    have e : (partialDeriv κ' fun y => c * f (A y))
        = fun y => c * a κ' * partialDeriv κ' f (A y) := funext (first f df c κ')
    rw [e]
    exact first _ ((contDiff_partialDeriv (n := 1) hf).differentiable one_ne_zero) _ κ' x
  have U := fun j => comp _ (hvj j) (h / κ)
  -- the temperature
  set θ : ScalarField := fun x => (T (A x) - T₀) / ΔT - (1 - x 3) with hθ
  have θdiff : ContDiff ℝ 2 θ :=
    (((hT.comp A.contDiff).sub contDiff_const).div_const _).sub (contDiff_const.sub cx3)
  have TA : ContDiff ℝ 2 fun y => T (A y) := hT.comp A.contDiff
  have dθ : ∀ (κ' : Fin 4) (x : Event), partialDeriv κ' θ x
      = a κ' / ΔT * partialDeriv κ' T (A x) + if κ' = 3 then 1 else 0 := by
    intro κ' x
    have e : θ = fun y => ΔT⁻¹ * T (A y) + (y 3 + (-(T₀ / ΔT) - 1)) := by
      funext y
      rw [hθ]
      ring
    have d1 : DifferentiableAt ℝ (fun y => ΔT⁻¹ * T (A y)) x :=
      (TA.differentiable two_ne_zero x).const_mul _
    have d2 : DifferentiableAt ℝ (fun y : Event => y 3 + (-(T₀ / ΔT) - 1)) x :=
      (cx3.differentiable two_ne_zero x).add_const _
    have split : partialDeriv κ' θ x = partialDeriv κ' (fun y => ΔT⁻¹ * T (A y)) x
        + partialDeriv κ' (fun y : Event => y 3) x := by
      unfold partialDeriv
      rw [e, fderiv_fun_add d1 d2, fderiv_add_const, _root_.add_apply]
    rw [split, (comp T hT _).1, dx3]
    ring
  have ddθ : ∀ (i : Fin 3) (x : Event), partialDeriv i.succ (partialDeriv i.succ θ) x
      = h * h / ΔT * partialDeriv i.succ (partialDeriv i.succ T) (A x) := by
    intro i x
    have e : partialDeriv i.succ θ = fun y => h / ΔT * partialDeriv i.succ T (A y)
        + if i.succ = 3 then (1 : ℝ) else 0 := funext fun y => by rw [dθ, asucc]
    have dT := (contDiff_partialDeriv (i := i.succ) (n := 1) hT).differentiable one_ne_zero
    have step : partialDeriv i.succ (partialDeriv i.succ θ) x
        = partialDeriv i.succ (fun y => h / ΔT * partialDeriv i.succ T (A y)) x := by
      unfold partialDeriv at e ⊢
      rw [e, fderiv_add_const]
    have h1 := partialDeriv_comp_scaleCoordinates
      (f := fun y => h / ΔT * partialDeriv i.succ T y) a i.succ (x := x) ((dT _).const_mul _)
    rw [← hA, asucc, smul_eq_mul] at h1
    rw [step, h1]
    unfold partialDeriv
    rw [fderiv_const_mul (by exact dT _), _root_.smul_apply, smul_eq_mul]
    ring
  -- the pressure
  have PA : ContDiff ℝ 1 fun y => P (A y) := H.contDiff_pressure.comp A.contDiff
  have cq : ContDiff ℝ 1 fun y : Event => y 3 - y 3 ^ 2 / 2 :=
    (cx3.of_le one_le_two).sub (((cx3.of_le one_le_two).pow 2).div_const _)
  have dp : ∀ (i : Fin 3) (x : Event), partialDeriv i.succ
      (fun y => h ^ 2 / (ρ₀ * κ * ν) * P (A y) - Ra * (y 3 - y 3 ^ 2 / 2)) x
      = h ^ 2 / (ρ₀ * κ * ν) * h * partialDeriv i.succ P (A x)
        - Ra * (1 - x 3) * (if i.succ = 3 then 1 else 0) := by
    intro i x
    have d1 : DifferentiableAt ℝ (fun y => h ^ 2 / (ρ₀ * κ * ν) * P (A y)) x :=
      (PA.differentiable one_ne_zero x).const_mul _
    have dq : DifferentiableAt ℝ (fun y : Event => y 3 - y 3 ^ 2 / 2) x :=
      cq.differentiable one_ne_zero x
    have split : partialDeriv i.succ
          (fun y => h ^ 2 / (ρ₀ * κ * ν) * P (A y) - Ra * (y 3 - y 3 ^ 2 / 2)) x
        = partialDeriv i.succ (fun y => h ^ 2 / (ρ₀ * κ * ν) * P (A y)) x
          - Ra * partialDeriv i.succ (fun y : Event => y 3 - y 3 ^ 2 / 2) x := by
      unfold partialDeriv
      rw [fderiv_fun_sub d1 (dq.const_mul _), fderiv_const_mul dq, _root_.sub_apply,
        _root_.smul_apply, smul_eq_mul]
    have quad : partialDeriv i.succ (fun y : Event => y 3 - y 3 ^ 2 / 2) x
        = (1 - x 3) * (if i.succ = 3 then 1 else 0) := by
      have hz := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x
      have h1 : HasFDerivAt (fun y : Event => y 3 - y 3 ^ 2 / 2)
          ((1 - x 3) • ContinuousLinearMap.proj (R := ℝ) 3) x := by
        have h2 := ((hasDerivAt_id' (x 3)).sub ((hasDerivAt_pow 2 (x 3)).div_const 2)
          ).comp_hasFDerivAt x hz
        refine h2.congr_fderiv ?_
        congr 1
        push_cast
        ring
      have h3 := dx3 i.succ x
      unfold partialDeriv at h3 ⊢
      rw [(hasFDerivAt_apply (3 : Fin 4) x).fderiv] at h3
      rw [h1.fderiv, _root_.smul_apply, h3, smul_eq_mul]
    have h1 := partialDeriv_comp_scaleCoordinates
      (f := fun y => h ^ 2 / (ρ₀ * κ * ν) * P y) a i.succ (x := x)
      ((H.contDiff_pressure.differentiable one_ne_zero _).const_mul _)
    rw [← hA, asucc, smul_eq_mul] at h1
    rw [split, quad, h1]
    unfold partialDeriv
    rw [fderiv_const_mul (H.contDiff_pressure.differentiable one_ne_zero _), _root_.smul_apply,
      smul_eq_mul]
    ring
  -- periods
  have shift : ∀ (i : Fin 4), a i = h → ∀ (L : ℝ) (x : Event),
      A (x + Pi.single i (L / h)) = A x + Pi.single i L := by
    intro i hi L x
    funext j
    rw [Pi.add_apply, hA, scaleCoordinates_apply, scaleCoordinates_apply, Pi.add_apply, mul_add]
    congr 1
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, Pi.single_eq_same, hi, mul_div_cancel₀ _ hh.ne']
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, mul_zero]
  have per : ∀ {F : Type} (f : Event → F), IsCellPeriodic L₁ L₂ f → ∀ x : Event,
      f (A (x + Pi.single 1 (L₁ / h))) = f (A x)
        ∧ f (A (x + Pi.single 2 (L₂ / h))) = f (A x) := fun f hf x => by
    rw [shift 1 rfl, shift 2 rfl]
    exact hf (A x)
  have x3per : ∀ (x : Event) (L : ℝ) (i : Fin 4), i ≠ 3 → (x + Pi.single i L : Event) 3 = x 3 :=
    fun x L i hi => by rw [Pi.add_apply, Pi.single_eq_of_ne hi.symm, add_zero]
  have n1 : (1 : Fin 4) ≠ 3 := by decide
  have n2 : (2 : Fin 4) ≠ 3 := by decide
  have mem : ∀ x : Event, x 3 ∈ Icc (0 : ℝ) 1 → A x 3 ∈ Icc (0 : ℝ) h := fun x hx => by
    rw [A3]
    exact ⟨mul_nonneg hh.le hx.1, mul_le_of_le_one_right hh.le hx.2⟩
  have time : ∀ x : Event, x 0 ∈ {s | h ^ 2 / κ * s ∈ S} → A x 0 ∈ S := fun x hx => by
    rw [A0]
    exact hx
  have material : ∀ (f : ScalarField) (x : Event),
      materialDeriv (fun y i => h / κ * v (A y) i) f x
        = partialDeriv 0 f x + ∑ i : Fin 3, h / κ * v (A x) i * partialDeriv i.succ f x :=
    fun _ _ => rfl
  refine
    { prandtl_pos := div_pos hν hκ
      period_one_pos := div_pos H.period_one_pos hh
      period_two_pos := div_pos H.period_two_pos hh
      contDiff_velocity := contDiff_pi.2 fun i => contDiff_const.mul ((hvj i).comp A.contDiff)
      contDiff_temperature := θdiff
      contDiff_pressure := (contDiff_const.mul PA).sub (contDiff_const.mul cq)
      periodic_velocity := fun x => ⟨?_, ?_⟩
      periodic_temperature := fun x => ⟨?_, ?_⟩
      periodic_pressure := fun x => ⟨?_, ?_⟩
      momentum := fun x ht hz i => ?_
      heat := fun x ht hz => ?_
      incompressible := fun x ht hz => ?_
      walls := fun x ht hz => ?_ }
  · funext i
    beta_reduce
    rw [(per v H.periodic_velocity x).1]
  · funext i
    beta_reduce
    rw [(per v H.periodic_velocity x).2]
  · simp only [hθ]
    rw [(per T H.periodic_temperature x).1, x3per _ _ _ n1]
  · simp only [hθ]
    rw [(per T H.periodic_temperature x).2, x3per _ _ _ n2]
  · beta_reduce
    rw [(per P H.periodic_pressure x).1, x3per _ _ _ n1]
  · beta_reduce
    rw [(per P H.periodic_pressure x).2, x3per _ _ _ n2]
  · have eq := H.momentum (A x) (time x ht) (mem x hz) i
    rw [materialDeriv] at eq
    have buoy : (![0, 0, Ra * θ x] : Fin 3 → ℝ) i
        = Ra * θ x * (if i.succ = 3 then 1 else 0) := by
      fin_cases i <;> simp [Fin.ext_iff]
    have grav : (![0, 0, g * α * (T (A x) - T₀)] : Fin 3 → ℝ) i
        = g * α * (T (A x) - T₀) * (if i.succ = 3 then 1 else 0) := by
      fin_cases i <;> simp [Fin.ext_iff]
    rw [grav] at eq
    have lap : spatialLaplacian (fun y => h / κ * v (A y) i) x
        = h / κ * h * h * spatialLaplacian (fun y => v y i) (A x) := by
      simp only [spatialLaplacian, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [(U i).2, asucc]
    have dt : partialDeriv 0 (fun y => h / κ * v (A y) i) x
        = h / κ * (h ^ 2 / κ) * partialDeriv 0 (fun y => v y i) (A x) := by rw [(U i).1, a0]
    have adv : (∑ j : Fin 3, h / κ * v (A x) j * partialDeriv j.succ
          (fun y => h / κ * v (A y) i) x)
        = h / κ * (h / κ) * h
          * ∑ j : Fin 3, v (A x) j * partialDeriv j.succ (fun y => v y i) (A x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(U i).1, asucc]
      ring
    rw [material, dt, adv, lap, dp, buoy]
    have key : partialDeriv 0 (fun y => v y i) (A x)
        = -(∑ j : Fin 3, v (A x) j * partialDeriv j.succ (fun y => v y i) (A x))
          - partialDeriv i.succ P (A x) / ρ₀
          + g * α * (T (A x) - T₀) * (if i.succ = 3 then 1 else 0)
          + ν * spatialLaplacian (fun y => v y i) (A x) := by linear_combination eq
    have eθ : T (A x) - T₀ = ΔT * (θ x + (1 - x 3)) := by
      rw [hθ]
      field_simp
      ring
    rw [key, eθ, hRa]
    field_simp
    ring
  · have eq := H.heat (A x) (time x ht) (mem x hz)
    rw [materialDeriv] at eq
    have lap : spatialLaplacian θ x = h * h / ΔT * spatialLaplacian T (A x) := by
      simp only [spatialLaplacian, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => ddθ j x
    have adv : (∑ j : Fin 3, h / κ * v (A x) j * partialDeriv j.succ θ x)
        = h / κ * h / ΔT * (∑ j : Fin 3, v (A x) j * partialDeriv j.succ T (A x))
          + h / κ * v (A x) 2 := by
      have e3 : ∀ j : Fin 3, (if j.succ = 3 then (1 : ℝ) else 0) = if j = 2 then 1 else 0 :=
        fun j => by fin_cases j <;> simp [Fin.ext_iff]
      have e : ∀ j : Fin 3, h / κ * v (A x) j * partialDeriv j.succ θ x
          = h / κ * h / ΔT * (v (A x) j * partialDeriv j.succ T (A x))
            + if j = 2 then h / κ * v (A x) j else 0 := fun j => by
        rw [dθ, asucc, e3]
        split_ifs <;> ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    have key : partialDeriv 0 T (A x)
        = κ * spatialLaplacian T (A x)
          - ∑ j : Fin 3, v (A x) j * partialDeriv j.succ T (A x) := by linear_combination eq
    have n0 : (0 : Fin 4) ≠ 3 := by decide
    rw [material, dθ, a0, ite_eq_right n0, adv, lap, key]
    field_simp
    ring
  · have eq := H.incompressible (A x) (time x ht) (mem x hz)
    have : spatialDiv (fun y i => h / κ * v (A y) i) x = h / κ * h * spatialDiv v (A x) := by
      simp only [spatialDiv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [(U j).1, asucc]
    rw [this, eq, mul_zero]
  · have wall : A x 3 = 0 ∨ A x 3 = h := by
      rcases hz with hz | hz
      · exact Or.inl (by rw [A3, hz, mul_zero])
      · exact Or.inr (by rw [A3, hz, mul_one])
    have w := H.walls (A x) (time x ht) wall
    refine ⟨by rw [w.1, mul_zero], ?_, ?_⟩
    · rcases hz with hz | hz
      · have l := H.lower_temperature (A x) (time x ht) (by rw [A3, hz, mul_zero])
        simp only [hθ, l, hz, add_sub_cancel_left, div_self hΔ, sub_zero, sub_self]
      · have u := H.upper_temperature (A x) (time x ht) (by rw [A3, hz, mul_one])
        simp only [hθ, u, hz, sub_self, zero_div]
    · rw [(U 0).1, (U 1).1, a3]
      linear_combination (h / κ * (h / κ * h)) * w.2

end PhysicsMath.FluidDynamics.Convection

module

public import PhysicsMath.Electromagnetism.Electrostatics.Static
public import PhysicsMath.FluidDynamics.Ideal.Calculus
public import PhysicsMath.Mathematics.LinearOscillator

/-!
# A cold plasma and Langmuir's oscillation

Electrons of density `n₀`, charge `-e` and mass `m` in a fixed background that makes the whole
neutral. Small disturbances: the velocity `v` of the electrons and the fields `E`, `B` obey
`m ∂_t v = -e E` and Maxwell's equations with the current `j = -e n₀ v`.

A longitudinal disturbance, without magnetic field, oscillates at every point with the **plasma
frequency** `ω_p² = n₀e²/m`: it does not propagate.

## Physical assumptions
The equations describe a system (`SolvesColdPlasma`); they are not postulates of this file.
- Maxwell's equations in Heaviside–Lorentz units with `c = 1`.
- Newton's law for the electrons as a fluid without pressure (cold plasma) and without collisions.
- The ions do not move.
- **Linearization**: the disturbance is small, so that `(v·∇) v`, the magnetic force `v × B` and the
  change of the density in the current are dropped. This is not derived here.

Gauss's law gives the disturbance of the charge density, `∇·E`, and imposes no further condition.

## Main definitions
- `SolvesColdPlasma m e n₀ v E B`
- `plasmaFrequency n₀ e m`

## Main results
- `SolvesColdPlasma.langmuir`: **every longitudinal disturbance is an oscillation with `ω_p`**,
  `E(t, x) = E(0, x) cos ω_p t + (e n₀ v(0, x)/ω_p) sin ω_p t`
- `solvesColdPlasma_langmuir`: every pair of irrotational initial fields gives such a solution

## Not covered
- The pressure of the electrons, which makes the oscillation a propagating wave (Bohm and Gross);
  see also `LandauDamping/` for the velocity distribution.
- The motion of the ions, collisions, a background magnetic field.

## References
- L. Tonks, I. Langmuir, *Oscillations in ionized gases*, Phys. Rev. **33**, 195 (1929)
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open PhysicsMath.Electromagnetism.Electrostatics PhysicsMath.FluidDynamics.Ideal

namespace PhysicsMath.PlasmaPhysics

/-- The **linearized equations of a cold electron plasma** for the velocity `v` of the electrons and
the fields `E` and `B`. -/
structure SolvesColdPlasma (m e n₀ : ℝ) (v E B : VectorField) : Prop where
  contDiff_velocity : ContDiff ℝ 1 v
  contDiff_electric : ContDiff ℝ 1 E
  contDiff_magnetic : ContDiff ℝ 1 B
  /-- Newton's law `m ∂_t v = -e E`. -/
  momentum : ∀ x i, m * partialDeriv 0 (fun y => v y i) x = -(e * E x i)
  /-- `∇ × B - ∂_t E = -e n₀ v`. -/
  ampere : ∀ x i, spatialCurl B x i - partialDeriv 0 (fun y => E y i) x = -(e * n₀ * v x i)
  /-- `∇ × E + ∂_t B = 0`. -/
  faraday : ∀ x i, spatialCurl E x i + partialDeriv 0 (fun y => B y i) x = 0
  /-- `∇·B = 0`. -/
  div_free : ∀ x, spatialDiv B x = 0

/-- The **plasma frequency** `ω_p = √(n₀e²/m)`. -/
noncomputable def plasmaFrequency (n₀ e m : ℝ) : ℝ :=
  √(n₀ * e ^ 2 / m)

variable {m e n₀ : ℝ} {v E B : VectorField}

theorem plasmaFrequency_sq (h : 0 ≤ n₀ * e ^ 2 / m) :
    plasmaFrequency n₀ e m ^ 2 = n₀ * e ^ 2 / m :=
  Real.sq_sqrt h

/-- The derivative in time of a field at a fixed place. -/
theorem hasDerivAt_time {f : ScalarField} (hf : Differentiable ℝ f) (t : ℝ) (y : Fin 3 → ℝ) :
    HasDerivAt (fun s => f (event s y)) (partialDeriv 0 f (event t y)) t := by
  have h := hasDerivAt_along (f := f) (τ := fun s => s) (γ := fun _ => y) (hf _)
    (hasDerivAt_id' t) (hasDerivAt_const t y)
  simpa using h

/-- **Langmuir's oscillation**: without a magnetic field the electric field and the velocity at
every point oscillate with the plasma frequency. -/
theorem SolvesColdPlasma.langmuir (h : SolvesColdPlasma m e n₀ v E 0) (hm : 0 < m) (hn : 0 < n₀)
    (he : e ≠ 0) (t : ℝ) (y : Fin 3 → ℝ) (i : Fin 3) :
    let ω := plasmaFrequency n₀ e m
    E (event t y) i = E (event 0 y) i * Real.cos (ω * t)
        + e * n₀ * v (event 0 y) i / ω * Real.sin (ω * t) ∧
      v (event t y) i = v (event 0 y) i * Real.cos (ω * t)
        - e * E (event 0 y) i / (m * ω) * Real.sin (ω * t) := by
  intro ω
  have hμ : 0 < n₀ * e ^ 2 / m := div_pos (mul_pos hn (by positivity)) hm
  have hω : 0 < ω := Real.sqrt_pos.2 hμ
  have hω2 : ω ^ 2 = n₀ * e ^ 2 / m := plasmaFrequency_sq hμ.le
  have hEd : Differentiable ℝ fun x => E x i :=
    (contDiff_pi.1 h.contDiff_electric i).differentiable one_ne_zero
  have hvd : Differentiable ℝ fun x => v x i :=
    (contDiff_pi.1 h.contDiff_velocity i).differentiable one_ne_zero
  have hE : ∀ s, HasDerivAt (fun s => E (event s y) i) (e * n₀ * v (event s y) i) s := by
    intro s
    refine (hasDerivAt_time hEd s y).congr_deriv ?_
    have h1 := h.ampere (event s y) i
    have h2 : spatialCurl (0 : VectorField) (event s y) i = 0 := by
      fin_cases i <;> simp [spatialCurl]
    rw [h2] at h1
    linear_combination -h1
  have hv : ∀ s, HasDerivAt (fun s => v (event s y) i) (-(e / m) * E (event s y) i) s := by
    intro s
    refine (hasDerivAt_time hvd s y).congr_deriv ?_
    have h1 := h.momentum (event s y) i
    field_simp
    linear_combination h1
  have hsqrt : √(ω ^ 2) = ω := Real.sqrt_sq hω.le
  have hμω : 0 < ω ^ 2 := pow_pos hω 2
  constructor
  · have h1 := eq_cosMode_add_sinMode (μ := ω ^ 2) (y := fun s => E (event s y) i)
      (v := fun s => e * n₀ * v (event s y) i) hE (fun s => by
        refine ((hv s).const_mul (e * n₀)).congr_deriv ?_
        rw [hω2]
        ring) t
    rw [h1, cosMode_of_pos hμω, sinMode_of_pos hμω, hsqrt]
    ring
  · have h1 := eq_cosMode_add_sinMode (μ := ω ^ 2) (y := fun s => v (event s y) i)
      (v := fun s => -(e / m) * E (event s y) i) hv (fun s => by
        refine ((hE s).const_mul (-(e / m))).congr_deriv ?_
        rw [hω2]
        ring) t
    rw [h1, cosMode_of_pos hμω, sinMode_of_pos hμω, hsqrt]
    ring

/-- Spatial derivatives of a product of a function of the time and a function of the position. -/
private theorem partialDeriv_succ_separated {a : ℝ → ℝ} {f : (Fin 3 → ℝ) → ℝ} {x : Event}
    (ha : DifferentiableAt ℝ a (x 0)) (hf : DifferentiableAt ℝ f (spatial x)) (j : Fin 3) :
    partialDeriv j.succ (fun y => a (y 0) * f (spatial y)) x
      = a (x 0) * partialDeriv j f (spatial x) := by
  have h0 : HasFDerivAt (fun y : Event => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x := hasFDerivAt_apply 0 x
  have h1 : HasFDerivAt (fun y : Event => a (y 0))
      (deriv a (x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x :=
    ha.hasDerivAt.comp_hasFDerivAt x h0
  have h2 : DifferentiableAt ℝ (fun y : Event => f (spatial y)) x :=
    hf.comp x spatial.differentiableAt
  rw [partialDeriv_mul h1.differentiableAt h2, partialDeriv_succ_comp_spatial hf]
  have h3 : partialDeriv j.succ (fun y : Event => a (y 0)) x = 0 := by
    have h : (0 : Fin 4) ≠ j.succ := (Fin.succ_ne_zero j).symm
    rw [partialDeriv, h1.fderiv]
    simp [h]
  rw [h3, zero_mul, zero_add]

/-- **Every irrotational initial state gives a longitudinal oscillation**: for curl-free fields
`E₀` and `v₀` the oscillation with the plasma frequency solves the equations with `B = 0`. -/
theorem solvesColdPlasma_langmuir (hm : 0 < m) (hn : 0 < n₀) (he : e ≠ 0)
    {E₀ v₀ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hE : ContDiff ℝ 1 E₀) (hv : ContDiff ℝ 1 v₀)
    (hcE : ∀ y, curl E₀ y = 0) (hcv : ∀ y, curl v₀ y = 0) :
    let ω := plasmaFrequency n₀ e m
    SolvesColdPlasma m e n₀
      (fun x => Real.cos (ω * x 0) • v₀ (spatial x)
        - (e / (m * ω) * Real.sin (ω * x 0)) • E₀ (spatial x))
      (fun x => Real.cos (ω * x 0) • E₀ (spatial x)
        + (e * n₀ / ω * Real.sin (ω * x 0)) • v₀ (spatial x)) 0 := by
  intro ω
  have hμ : 0 < n₀ * e ^ 2 / m := div_pos (mul_pos hn (by positivity)) hm
  have hω : 0 < ω := Real.sqrt_pos.2 hμ
  have hω2 : ω ^ 2 = n₀ * e ^ 2 / m := plasmaFrequency_sq hμ.le
  have hmω : m * ω ^ 2 = n₀ * e ^ 2 := by
    rw [hω2]
    field_simp
  have htime : ContDiff ℝ 1 fun x : Event => ω * x 0 := by fun_prop
  have hEs : ContDiff ℝ 1 fun x : Event => E₀ (spatial x) := hE.comp spatial.contDiff
  have hvs : ContDiff ℝ 1 fun x : Event => v₀ (spatial x) := hv.comp spatial.contDiff
  -- derivative of `a cos(ωt) + b sin(ωt)`
  have hder : ∀ (a b : ℝ) (f g : (Fin 3 → ℝ) → ℝ), Differentiable ℝ f → Differentiable ℝ g →
      ∀ x : Event, partialDeriv 0
        (fun y => a * Real.cos (ω * y 0) * f (spatial y)
          + b * Real.sin (ω * y 0) * g (spatial y)) x
        = -(a * ω * Real.sin (ω * x 0)) * f (spatial x)
          + b * ω * Real.cos (ω * x 0) * g (spatial x) := by
    intro a b f g hf hg x
    have h0 : HasFDerivAt (fun y : Event => ω * y 0)
        (ω • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x :=
      (hasFDerivAt_apply 0 x).const_mul ω
    have hc := h0.cos.const_mul a
    have hs := h0.sin.const_mul b
    have hf' : HasFDerivAt (fun y : Event => f (spatial y))
        ((fderiv ℝ f (spatial x)).comp spatial) x :=
      (hf (spatial x)).hasFDerivAt.comp x spatial.hasFDerivAt
    have hg' : HasFDerivAt (fun y : Event => g (spatial y))
        ((fderiv ℝ g (spatial x)).comp spatial) x :=
      (hg (spatial x)).hasFDerivAt.comp x spatial.hasFDerivAt
    have hz : spatial (Pi.single 0 1) = 0 := by
      funext k
      simp [Fin.succ_ne_zero]
    rw [partialDeriv, ((hc.fun_mul hf').fun_add (hs.fun_mul hg')).fderiv]
    simp [hz]
    ring
  have hE1 := fun i => (contDiff_pi.1 hE i).differentiable one_ne_zero
  have hv1 := fun i => (contDiff_pi.1 hv i).differentiable one_ne_zero
  set V : VectorField := fun x => Real.cos (ω * x 0) • v₀ (spatial x)
    - (e / (m * ω) * Real.sin (ω * x 0)) • E₀ (spatial x) with hV
  set F : VectorField := fun x => Real.cos (ω * x 0) • E₀ (spatial x)
    + (e * n₀ / ω * Real.sin (ω * x 0)) • v₀ (spatial x) with hF
  have hVi : ∀ i, (fun x => V x i) = fun x => 1 * Real.cos (ω * x 0) * v₀ (spatial x) i
      + -(e / (m * ω)) * Real.sin (ω * x 0) * E₀ (spatial x) i := fun i => by
    funext x
    simp only [hV, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hFi : ∀ i, (fun x => F x i) = fun x => 1 * Real.cos (ω * x 0) * E₀ (spatial x) i
      + e * n₀ / ω * Real.sin (ω * x 0) * v₀ (spatial x) i := fun i => by
    funext x
    simp only [hF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  have hcurl : ∀ x i, spatialCurl F x i = 0 := by
    intro x i
    have hsp : ∀ (j k : Fin 3), partialDeriv j.succ (fun x => F x k) x
        = Real.cos (ω * x 0) * partialDeriv j (fun y => E₀ y k) (spatial x)
          + e * n₀ / ω * Real.sin (ω * x 0) * partialDeriv j (fun y => v₀ y k) (spatial x) := by
      intro j k
      have ha : Differentiable ℝ fun t => 1 * Real.cos (ω * t) := by fun_prop
      have hb : Differentiable ℝ fun t => e * n₀ / ω * Real.sin (ω * t) := by fun_prop
      have hd : ∀ (a : ℝ → ℝ) (f : (Fin 3 → ℝ) → ℝ), Differentiable ℝ a → Differentiable ℝ f →
          DifferentiableAt ℝ (fun y : Event => a (y 0) * f (spatial y)) x := fun a f ha hf =>
        ((ha _).comp x (differentiableAt_apply 0 x)).mul
          ((hf _).comp x spatial.differentiableAt)
      rw [hFi, partialDeriv_add (hd _ _ ha (hE1 k)) (hd _ _ hb (hv1 k)),
        partialDeriv_succ_separated (a := fun t => 1 * Real.cos (ω * t)) (ha _) (hE1 k _),
        partialDeriv_succ_separated (a := fun t => e * n₀ / ω * Real.sin (ω * t)) (hb _)
          (hv1 k _), one_mul]
    have hcE' := congrFun (hcE (spatial x))
    have hcv' := congrFun (hcv (spatial x))
    have s0 := hsp 0
    have s1 := hsp 1
    have s2 := hsp 2
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc] at s0 s1 s2
    have a0 := hcE' 0
    have a1 := hcE' 1
    have a2 := hcE' 2
    have b0 := hcv' 0
    have b1 := hcv' 1
    have b2 := hcv' 2
    simp only [curl, Matrix.cons_val, Pi.zero_apply] at a0 a1 a2 b0 b1 b2
    fin_cases i <;> simp only [spatialCurl, Fin.reduceFinMk, Matrix.cons_val, s0, s1, s2]
    · linear_combination Real.cos (ω * x 0) * a0 + e * n₀ / ω * Real.sin (ω * x 0) * b0
    · linear_combination Real.cos (ω * x 0) * a1 + e * n₀ / ω * Real.sin (ω * x 0) * b1
    · linear_combination Real.cos (ω * x 0) * a2 + e * n₀ / ω * Real.sin (ω * x 0) * b2
  refine ⟨(htime.cos.smul hvs).sub ((contDiff_const.mul htime.sin).smul hEs),
    (htime.cos.smul hEs).add ((contDiff_const.mul htime.sin).smul hvs), contDiff_const,
    fun x i => ?_, fun x i => ?_, fun x i => ?_, fun x => ?_⟩
  · have hF' : F x i = Real.cos (ω * x 0) * E₀ (spatial x) i
        + e * n₀ / ω * Real.sin (ω * x 0) * v₀ (spatial x) i := by
      rw [congrFun (hFi i) x, one_mul]
    rw [hVi, hder _ _ _ _ (hv1 i) (hE1 i), hF']
    field_simp
    linear_combination (-(Real.sin (ω * x 0) * v₀ (spatial x) i)) * hmω
  · have h0 : spatialCurl (0 : VectorField) x i = 0 := by
      fin_cases i <;> simp [spatialCurl]
    have hV' : V x i = Real.cos (ω * x 0) * v₀ (spatial x) i
        - e / (m * ω) * Real.sin (ω * x 0) * E₀ (spatial x) i := by
      simp only [hV, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [h0, hFi, hder _ _ _ _ (hE1 i) (hv1 i), hV']
    have hm0 := hm.ne'
    have hω0 := hω.ne'
    field_simp
    linear_combination (Real.sin (ω * x 0) * E₀ (spatial x) i) * hmω
  · rw [hcurl]
    simp
  · simp [spatialDiv]

end PhysicsMath.PlasmaPhysics

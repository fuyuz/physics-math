module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.FluidDynamics.Ideal.Euler
public import PhysicsMath.Mathematics.ParameterDeriv

/-!
# Small disturbances of a parallel flow without viscosity

Euler's equations linearized about the flow `V(x₃) e₁` of an incompressible fluid of constant
density `ρ`:
`∂ₜwᵢ + V ∂₁wᵢ + δᵢ₁ V' w₃ = −∂ᵢq/ρ`, `div w = 0`.
They are what the derivative of a family of solutions of Euler's equations through `V e₁` solves.
The velocity `(φ', 0, −ikφ) e^{ik(x₁ − ct)}` with a suitable pressure solves them if and only if
`φ` obeys Rayleigh's equation `(V − c)(φ'' − k²φ) = V'' φ`.

Complex solutions stand for their real and imaginary parts, which solve the same linear equations.

## Physical assumptions
`SolvesEuler` (`Ideal/Euler.lean`) with constant density, without a body force, and `div v = 0`.

## Main definitions
- `IsLinearizedEuler`, `modeVelocity`, `modePressure`

## Main results
- `isLinearizedEuler_deriv`: the derivative of a family of flows solves the linearized equations
- `isLinearizedEuler_modePressure`, `rayleigh_equation_of_isLinearizedEuler_mode`,
  `isLinearizedEuler_mode_iff`: a mode solves them iff Rayleigh's equation holds

## References
- Lord Rayleigh, *On the Stability, or Instability, of certain Fluid Motions*, Proc. Lond. Math.
  Soc. **s1-11**, 57 (1879)
-/

@[expose] public section

open Set Complex PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.FluidDynamics.Ideal

namespace PhysicsMath.FluidDynamics.ShearFlows

/-- Euler's equations linearized about `V(x₃) e₁` with the density `ρ`, at the point `x`, for a
real or complex disturbance `w` with the pressure `q`. -/
structure IsLinearizedEuler {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ρ : ℝ)
    (V : ℝ → ℝ) (w : Event → Fin 3 → E) (q : Event → E) (x : Event) : Prop where
  /-- The equation of motion. -/
  momentum : ∀ i : Fin 3, partialDeriv 0 (fun y => w y i) x
      + V (x 3) • partialDeriv 1 (fun y => w y i) x
      + (if i = 0 then deriv V (x 3) • w x 2 else 0) = -(ρ⁻¹ • partialDeriv i.succ q x)
  /-- The disturbance is incompressible. -/
  incompressible : ∑ i : Fin 3, partialDeriv i.succ (fun y => w y i) x = 0

/-- **Linearization**: let `v s`, `p s` be a family of incompressible solutions of Euler's equations
with the constant density `ρ`, twice continuously differentiable jointly in `s` and spacetime, that
is the parallel flow `V(x₃) e₁` at `s = 0`. Then the derivative in `s` at `s = 0` solves the
linearized equations. -/
theorem isLinearizedEuler_deriv {ρ : ℝ} (hρ : ρ ≠ 0) {V : ℝ → ℝ} (hV : Differentiable ℝ V)
    {v : ℝ → VectorField} {p : ℝ → ScalarField}
    (hv : ContDiff ℝ 2 fun z : ℝ × Event => v z.1 z.2)
    (hp : ContDiff ℝ 2 fun z : ℝ × Event => p z.1 z.2)
    (euler : ∀ s, SolvesEuler (fun _ => ρ) (v s) (p s) 0)
    (div : ∀ s x, spatialDiv (v s) x = 0) (base : ∀ x, v 0 x = ![V (x 3), 0, 0]) (x : Event) :
    IsLinearizedEuler ρ V (fun y i => deriv (fun s => v s y i) 0)
      (fun y => deriv (fun s => p s y) 0) x := by
  have hvi : ∀ i, ContDiff ℝ 2 fun z : ℝ × Event => v z.1 z.2 i := contDiff_pi.1 hv
  have dv : ∀ (κ : Fin 4) i, HasDerivAt (fun s => partialDeriv κ (fun y => v s y i) x)
      (partialDeriv κ (fun y => deriv (fun s => v s y i) 0) x) 0 :=
    fun κ i => hasDerivAt_partialDeriv_param (hvi i) κ x 0
  have dp : ∀ κ : Fin 4, HasDerivAt (fun s => partialDeriv κ (p s) x)
      (partialDeriv κ (fun y => deriv (fun s => p s y) 0) x) 0 :=
    fun κ => hasDerivAt_partialDeriv_param hp κ x 0
  have d0 : ∀ i, HasDerivAt (fun s => v s x i) (deriv (fun s => v s x i) 0) 0 := fun i => by
    have h : Differentiable ℝ fun s => v s x i :=
      ((hvi i).differentiable two_ne_zero).comp (differentiable_id.prodMk
        (differentiable_const x))
    exact (h 0).hasDerivAt
  -- the derivatives of the parallel flow
  have x3 : ∀ κ : Fin 4, partialDeriv κ (fun y : Event => V (y 3)) x
      = if κ = 3 then deriv V (x 3) else 0 := by
    intro κ
    have h := (hV (x 3)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x)
    unfold partialDeriv
    change fderiv ℝ (V ∘ fun y : Event => y 3) x _ = _
    rw [h.fderiv, _root_.smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply]
    by_cases hκ : κ = 3
    · subst hκ
      simp
    · simp [hκ, Ne.symm hκ]
  have base0 : (fun y => v 0 y 0) = fun y : Event => V (y 3) :=
    funext fun y => by rw [base]; rfl
  have base1 : (fun y => v 0 y 1) = fun _ => (0 : ℝ) := funext fun y => by rw [base]; rfl
  have base2 : (fun y => v 0 y 2) = fun _ => (0 : ℝ) := funext fun y => by rw [base]; rfl
  have e0 : (0 : Fin 3).succ = 1 := rfl
  have e1 : (1 : Fin 3).succ = 2 := rfl
  have e2 : (2 : Fin 3).succ = 3 := rfl
  have w0 : v 0 x 0 = V (x 3) := congrFun base0 x
  have w1 : v 0 x 1 = 0 := congrFun base1 x
  have w2 : v 0 x 2 = 0 := congrFun base2 x
  -- the pressure of the parallel flow has no gradient
  have p0 : ∀ i : Fin 3, partialDeriv i.succ (p 0) x = 0 := by
    intro i
    have h := (euler 0).eq x i
    have n1 : (1 : Fin 4) ≠ 3 := by decide
    have n0 : (0 : Fin 4) ≠ 3 := by decide
    have zero : materialDeriv (v 0) (fun y => v 0 y i) x = 0 := by
      rw [materialDeriv, Fin.sum_univ_three, e0, e1, e2, w0, w1, w2, zero_mul, zero_mul,
        add_zero, add_zero]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, base0, base1, base2,
        x3, partialDeriv_const, ite_eq_right n0, ite_eq_right n1, mul_zero, add_zero]
    rw [zero, mul_zero, Pi.zero_apply, Pi.zero_apply, mul_zero, add_zero] at h
    exact neg_eq_zero.1 h.symm
  refine ⟨fun i => ?_, ?_⟩
  · have lhs := (dv 0 i).add (HasDerivAt.fun_sum (u := Finset.univ)
      fun j (_ : j ∈ Finset.univ) => (d0 j).fun_mul (dv j.succ i))
    have total := lhs.const_mul ρ
    have eq : (fun s => ρ * (partialDeriv 0 (fun y => v s y i) x
        + ∑ j : Fin 3, v s x j * partialDeriv j.succ (fun y => v s y i) x))
        = fun s => -partialDeriv i.succ (p s) x := funext fun s => by
      have h := (euler s).eq x i
      rw [materialDeriv, Pi.zero_apply, Pi.zero_apply, mul_zero, add_zero] at h
      exact h
    have key := total.unique (show HasDerivAt _ _ 0 by
      change HasDerivAt (fun s => ρ * (partialDeriv 0 (fun y => v s y i) x
        + ∑ j : Fin 3, v s x j * partialDeriv j.succ (fun y => v s y i) x)) _ 0
      rw [eq]
      exact (dp i.succ).neg)
    have base_i : ∀ j : Fin 3, partialDeriv j.succ (fun y => v 0 y i) x
        = if j = 2 ∧ i = 0 then deriv V (x 3) else 0 := by
      intro j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, base0, base1, base2, x3,
          partialDeriv_const, e0, e1, e2] <;> simp
    simp only [Fin.sum_univ_three, base_i, w0, w1, w2, e0] at key
    have z : (0 : Fin 3) = 2 ↔ False := by decide
    have z' : (1 : Fin 3) = 2 ↔ False := by decide
    simp only [z, z', false_and, ite_false, true_and, mul_zero, zero_mul, zero_add,
      add_zero] at key
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have key' : partialDeriv 0 (fun y => deriv (fun s => v s y i) 0) x
        + V (x 3) * partialDeriv 1 (fun y => deriv (fun s => v s y i) 0) x
        + (if i = 0 then deriv V (x 3) * deriv (fun s => v s x 2) 0 else 0)
        = -(ρ⁻¹ * partialDeriv i.succ (fun y => deriv (fun s => p s y) 0) x) := by
      rw [eq_neg_iff_add_eq_zero, ← mul_right_inj' hρ, mul_zero, mul_add,
        mul_inv_cancel_left₀ hρ]
      split_ifs at key ⊢ <;> linear_combination key
    exact key'
  · have sum := HasDerivAt.fun_sum (u := Finset.univ)
      fun j (_ : j ∈ Finset.univ) => dv j.succ j
    have zero : (fun s => ∑ j : Fin 3, partialDeriv j.succ (fun y => v s y j) x)
        = fun _ => 0 := funext fun s => div s x
    rw [zero] at sum
    exact sum.unique (hasDerivAt_const 0 0)

/-- The wave `e^{ik(x₁ − ct)}`. -/
noncomputable def travellingWave (k : ℝ) (c : ℂ) (x : Event) : ℂ :=
  Complex.exp (I * k * (x 1 - c * x 0))

/-- The velocity `(φ'(x₃), 0, −ik φ(x₃)) e^{ik(x₁ − ct)}` of a mode with the stream function
`φ(x₃) e^{ik(x₁ − ct)}`. -/
noncomputable def modeVelocity (k : ℝ) (c : ℂ) (φ : ℝ → ℂ) : Event → Fin 3 → ℂ := fun x =>
  ![deriv φ (x 3) * travellingWave k c x, 0, -(I * k) * φ (x 3) * travellingWave k c x]

/-- The pressure `−ρ ((V − c) φ' − V' φ) e^{ik(x₁ − ct)}` of a mode. -/
noncomputable def modePressure (ρ k : ℝ) (c : ℂ) (V : ℝ → ℝ) (φ : ℝ → ℂ) : Event → ℂ :=
  fun x => -ρ * (((V (x 3) : ℂ) - c) * deriv φ (x 3) - ((deriv V (x 3) : ℝ) : ℂ) * φ (x 3))
    * travellingWave k c x

/-- The derivatives of a profile times the wave. -/
private theorem partialDeriv_profile_mul_wave {f : ℝ → ℂ} {f' : ℂ} (k : ℝ) (c : ℂ) (x : Event)
    (hf : HasDerivAt f f' (x 3)) (κ : Fin 4) :
    partialDeriv κ (fun y => f (y 3) * travellingWave k c y) x
      = (if κ = 3 then f' * travellingWave k c x else 0)
        + (if κ = 1 then I * k else if κ = 0 then -(I * k * c) else 0)
          * (f (x 3) * travellingWave k c x) := by
  have h0 := Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x)
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) x)
  have hw := ((h1.sub (h0.const_mul c)).const_mul (I * k)).cexp
  have hp := hf.hasFDerivAt.comp x (hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x)
  have h := hp.mul hw
  have h' : HasFDerivAt (fun y => f (y 3) * travellingWave k c y) _ x := h
  unfold partialDeriv
  rw [h'.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Function.comp_apply,
    ofRealCLM_apply, travellingWave, smul_eq_mul, Complex.real_smul,
    ContinuousLinearMap.toSpanSingleton_apply]
  fin_cases κ <;> simp <;> ring

/-- A twice differentiable profile and its derivative have the expected derivatives. -/
private theorem hasDerivAt_of_contDiff_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) (z : ℝ) :
    HasDerivAt f (deriv f z) z ∧ HasDerivAt (deriv f) (deriv (deriv f) z) z :=
  ⟨(hf.differentiable two_ne_zero z).hasDerivAt,
    (((contDiff_succ_iff_deriv (n := 1)).1 hf).2.2.differentiable one_ne_zero z).hasDerivAt⟩

/-- The derivative of the profile `(V − c) φ' − V' φ` of the pressure of a mode. -/
private theorem hasDerivAt_modePressureProfile (c : ℂ) {V : ℝ → ℝ} {φ : ℝ → ℂ}
    (hV : ContDiff ℝ 2 V) (hφ : ContDiff ℝ 2 φ) (z : ℝ) :
    HasDerivAt (fun z => ((V z : ℂ) - c) * deriv φ z - ((deriv V z : ℝ) : ℂ) * φ z)
      (((V z : ℂ) - c) * deriv (deriv φ) z - ((deriv (deriv V) z : ℝ) : ℂ) * φ z) z := by
  obtain ⟨dV, ddV⟩ := hasDerivAt_of_contDiff_two hV z
  obtain ⟨dφ, ddφ⟩ := hasDerivAt_of_contDiff_two hφ z
  refine (((dV.ofReal_comp.sub_const c).mul ddφ).sub (ddV.ofReal_comp.mul dφ)).congr_deriv ?_
  ring

/-- The velocity of a mode is incompressible. -/
private theorem sum_partialDeriv_modeVelocity (k : ℝ) (c : ℂ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (x : Event) : ∑ i : Fin 3, partialDeriv i.succ (fun y => modeVelocity k c φ y i) x = 0 := by
  have e0 : (0 : Fin 3).succ = 1 := rfl
  have e1 : (1 : Fin 3).succ = 2 := rfl
  have e2 : (2 : Fin 3).succ = 3 := rfl
  have n13 : (1 : Fin 4) ≠ 3 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  have n31 : (3 : Fin 4) ≠ 1 := by decide
  have c0 : (fun y => modeVelocity k c φ y 0)
      = fun y => deriv φ (y 3) * travellingWave k c y := rfl
  have c1 : (fun y => modeVelocity k c φ y 1) = fun _ => (0 : ℂ) := rfl
  have c2 : (fun y => modeVelocity k c φ y 2)
      = fun y => (-(I * k) * φ (y 3)) * travellingWave k c y := rfl
  obtain ⟨dφ, ddφ⟩ := hasDerivAt_of_contDiff_two hφ (x 3)
  rw [Fin.sum_univ_three, e0, e1, e2, c0, c1, c2,
    partialDeriv_profile_mul_wave k c x ddφ,
    partialDeriv_profile_mul_wave k c x (dφ.const_mul (-(I * k))), partialDeriv_const,
    ite_eq_right n13, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right n31, ite_eq_right n30]
  ring

/-- **The solution of a mode**: where Rayleigh's equation `(V − c)(φ'' − k²φ) = V'' φ` holds, the
mode with the pressure `modePressure` solves the linearized equations. -/
theorem isLinearizedEuler_modePressure {ρ k : ℝ} (hρ : ρ ≠ 0) {c : ℂ} {V : ℝ → ℝ} {φ : ℝ → ℂ}
    (hV : ContDiff ℝ 2 V) (hφ : ContDiff ℝ 2 φ) {x : Event}
    (ray : ((V (x 3) : ℂ) - c) * (deriv (deriv φ) (x 3) - k ^ 2 * φ (x 3))
      = ((deriv (deriv V) (x 3) : ℝ) : ℂ) * φ (x 3)) :
    IsLinearizedEuler ρ V (modeVelocity k c φ) (modePressure ρ k c V φ) x := by
  refine ⟨fun i => ?_, sum_partialDeriv_modeVelocity k c hφ x⟩
  set P : ℝ → ℂ := fun z => ((V z : ℂ) - c) * deriv φ z - ((deriv V z : ℝ) : ℂ) * φ z with hP
  set P' : ℝ → ℂ := fun z => ((V z : ℂ) - c) * deriv (deriv φ) z
    - ((deriv (deriv V) z : ℝ) : ℂ) * φ z with hP'
  have e0 : (0 : Fin 3).succ = 1 := rfl
  have e1 : (1 : Fin 3).succ = 2 := rfl
  have e2 : (2 : Fin 3).succ = 3 := rfl
  have n01 : (0 : Fin 4) ≠ 1 := by decide
  have n03 : (0 : Fin 4) ≠ 3 := by decide
  have n13 : (1 : Fin 4) ≠ 3 := by decide
  have n20 : (2 : Fin 4) ≠ 0 := by decide
  have n21 : (2 : Fin 4) ≠ 1 := by decide
  have n23 : (2 : Fin 4) ≠ 3 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  have n31 : (3 : Fin 4) ≠ 1 := by decide
  have c0 : (fun y => modeVelocity k c φ y 0)
      = fun y => deriv φ (y 3) * travellingWave k c y := rfl
  have c1 : (fun y => modeVelocity k c φ y 1) = fun _ => (0 : ℂ) := rfl
  have c2 : (fun y => modeVelocity k c φ y 2)
      = fun y => (-(I * k) * φ (y 3)) * travellingWave k c y := rfl
  have w2 : ∀ x, modeVelocity k c φ x 2 = -(I * k) * φ (x 3) * travellingWave k c x :=
    fun _ => rfl
  obtain ⟨dφ, ddφ⟩ := hasDerivAt_of_contDiff_two hφ (x 3)
  have d0 := partialDeriv_profile_mul_wave k c x ddφ
  have d2 := partialDeriv_profile_mul_wave k c x (dφ.const_mul (-(I * k)))
  have dq : ∀ κ : Fin 4, partialDeriv κ (modePressure ρ k c V φ) x
      = (if κ = 3 then -ρ * P' (x 3) * travellingWave k c x else 0)
        + (if κ = 1 then I * k else if κ = 0 then -(I * k * c) else 0)
          * (-ρ * P (x 3) * travellingWave k c x) := fun κ =>
    partialDeriv_profile_mul_wave (f := fun z => -ρ * P z) k c x
      ((hasDerivAt_modePressureProfile c hV hφ (x 3)).const_mul _) κ
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ
  fin_cases i
  · simp only [Fin.zero_eta, ite_true]
    rw [c0, d0, d0, dq, e0, w2, hP]
    simp only [n01, n03, n13, ite_true, ite_false, Complex.real_smul, ofReal_inv]
    field_simp
    ring
  · have z1 : (1 : Fin 3) = 0 ↔ False := by decide
    simp only [Fin.mk_one, z1, ite_false]
    rw [c1, partialDeriv_const, partialDeriv_const, dq, e1, ite_eq_right n23, ite_eq_right n21,
      ite_eq_right n20]
    simp
  · have z2 : (2 : Fin 3) = 0 ↔ False := by decide
    simp only [Fin.reduceFinMk, z2, ite_false]
    rw [c2, d2, d2, dq, e2, hP']
    simp only [n01, n03, n13, n30, n31, ite_true, ite_false, Complex.real_smul, ofReal_inv]
    field_simp
    linear_combination
      (-(k : ℂ) ^ 2 * ((V (x 3) : ℂ) - c) * φ (x 3) * travellingWave k c x) * I_sq
      - travellingWave k c x * ray

/-- **The pressure can be eliminated**: if a mode with `k ≠ 0` solves the linearized equations in
the layer `0 ≤ x₃ ≤ h` with a twice continuously differentiable pressure, then Rayleigh's equation
holds there, since the mixed derivatives of the pressure agree. -/
theorem rayleigh_equation_of_isLinearizedEuler_mode {ρ k h : ℝ} (hρ : ρ ≠ 0) (hk : k ≠ 0)
    (hh : 0 < h) {c : ℂ} {V : ℝ → ℝ} {φ : ℝ → ℂ} (hV : ContDiff ℝ 2 V) (hφ : ContDiff ℝ 2 φ)
    {q : Event → ℂ} (hq : ContDiff ℝ 2 q)
    (H : ∀ x : Event, x 3 ∈ Icc 0 h → IsLinearizedEuler ρ V (modeVelocity k c φ) q x) :
    ∀ z ∈ Icc 0 h, ((V z : ℂ) - c) * (deriv (deriv φ) z - k ^ 2 * φ z)
      = ((deriv (deriv V) z : ℝ) : ℂ) * φ z := by
  have cd : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {n : ℕ},
      ContDiff ℝ (n + 1) f → ContDiff ℝ n (deriv f) := fun hf => (contDiff_succ_iff_deriv.1 hf).2.2
  have V1 : ContDiff ℝ 1 (deriv V) := cd (n := 1) hV
  have φ1 : ContDiff ℝ 1 (deriv φ) := cd (n := 1) hφ
  have dV := fun z => (hasDerivAt_of_contDiff_two hV z).1
  have dφ := fun z => (hasDerivAt_of_contDiff_two hφ z).1
  have ddφ := fun z => (hasDerivAt_of_contDiff_two hφ z).2
  set P : ℝ → ℂ := fun z => ((V z : ℂ) - c) * deriv φ z - ((deriv V z : ℝ) : ℂ) * φ z with hP
  set P' : ℝ → ℂ := fun z => ((V z : ℂ) - c) * deriv (deriv φ) z
    - ((deriv (deriv V) z : ℝ) : ℂ) * φ z with hP'
  have dP : ∀ z, HasDerivAt P (P' z) z := fun z => hasDerivAt_modePressureProfile c hV hφ z
  have e0 : (0 : Fin 3).succ = 1 := rfl
  have e2 : (2 : Fin 3).succ = 3 := rfl
  have n01 : (0 : Fin 4) ≠ 1 := by decide
  have n03 : (0 : Fin 4) ≠ 3 := by decide
  have n13 : (1 : Fin 4) ≠ 3 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  have n31 : (3 : Fin 4) ≠ 1 := by decide
  have c0 : (fun y => modeVelocity k c φ y 0)
      = fun y => deriv φ (y 3) * travellingWave k c y := rfl
  have c2 : (fun y => modeVelocity k c φ y 2)
      = fun y => (-(I * k) * φ (y 3)) * travellingWave k c y := rfl
  have w2 : ∀ x, modeVelocity k c φ x 2 = -(I * k) * φ (x 3) * travellingWave k c x :=
    fun _ => rfl
  have d0 := fun (x : Event) => partialDeriv_profile_mul_wave k c x (ddφ (x 3))
  have d2 := fun (x : Event) => partialDeriv_profile_mul_wave k c x
    ((dφ (x 3)).const_mul (-(I * k)))
  have W : ∀ x, travellingWave k c x ≠ 0 := fun x => Complex.exp_ne_zero _
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ
  have hik : I * (k : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hk)
  have inner : ∀ z ∈ Ioo 0 h, P' z = k ^ 2 * (((V z : ℂ) - c) * φ z) := by
    intro z hz
    set x : Event := Pi.single 3 z with hx
    have x3 : x 3 = z := Pi.single_eq_same _ _
    have m1 : ∀ y : Event, y 3 ∈ Icc 0 h →
        partialDeriv 1 q y = (-ρ * (I * k)) * P (y 3) * travellingWave k c y := by
      intro y hy
      have m := (H y hy).momentum 0
      rw [c0, d0, d0, e0, ite_eq_right n03, ite_eq_right n01, ite_eq_left rfl,
        ite_eq_right n13, ite_eq_left rfl, ite_eq_left rfl, w2] at m
      simp only [Complex.real_smul, ofReal_inv] at m
      have := congrArg (fun a => -(ρ : ℂ) * a) m
      simp only [neg_mul_neg, mul_inv_cancel_left₀ hρ'] at this
      rw [← this, hP]
      ring
    have m3 : ∀ y : Event, y 3 ∈ Icc 0 h → partialDeriv 3 q y
        = (-ρ * (k ^ 2 * (((V (y 3) : ℂ) - c) * φ (y 3)))) * travellingWave k c y := by
      intro y hy
      have m := (H y hy).momentum 2
      have z2 : (2 : Fin 3) = 0 ↔ False := by decide
      rw [c2, d2, d2, e2, ite_eq_right n03, ite_eq_right n01, ite_eq_left rfl,
        ite_eq_right n13, ite_eq_left rfl] at m
      simp only [z2, ite_false, Complex.real_smul, ofReal_inv] at m
      have := congrArg (fun a => -(ρ : ℂ) * a) m
      simp only [neg_mul_neg, mul_inv_cancel_left₀ hρ'] at this
      rw [← this]
      linear_combination ((ρ : ℂ) * ((V (y 3) : ℂ) - c) * (k : ℂ) ^ 2 * φ (y 3)
        * travellingWave k c y) * I_sq
    -- the mixed derivatives of the pressure agree
    have symm : partialDeriv 3 (partialDeriv 1 q) x = partialDeriv 1 (partialDeriv 3 q) x :=
      partialDeriv_comm hq 3 1 x
    have near : ∀ᶠ y in nhds x, y 3 ∈ Icc 0 h := by
      have : x 3 ∈ Ioo 0 h := x3 ▸ hz
      filter_upwards [(continuous_apply (3 : Fin 4)).continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds this.1 this.2)] with y hy
      exact Ioo_subset_Icc_self hy
    have l : partialDeriv 3 (partialDeriv 1 q) x
        = (-ρ * (I * k)) * P' z * travellingWave k c x := by
      have e : partialDeriv 1 q =ᶠ[nhds x]
          fun y => ((-ρ * (I * k)) * P (y 3)) * travellingWave k c y :=
        near.mono fun y hy => m1 y hy
      have d := partialDeriv_profile_mul_wave k c x ((dP (x 3)).const_mul (-ρ * (I * k))) 3
      rw [ite_eq_left rfl, ite_eq_right n31, ite_eq_right n30, zero_mul, add_zero] at d
      unfold partialDeriv at d e ⊢
      rw [e.fderiv_eq, d, x3]
    have r : partialDeriv 1 (partialDeriv 3 q) x
        = I * k * ((-ρ * (k ^ 2 * (((V z : ℂ) - c) * φ z))) * travellingWave k c x) := by
      have e : partialDeriv 3 q =ᶠ[nhds x]
          fun y => (-ρ * (k ^ 2 * (((V (y 3) : ℂ) - c) * φ (y 3)))) * travellingWave k c y :=
        near.mono fun y hy => m3 y hy
      have dg := ((((dV (x 3)).ofReal_comp.sub_const c).mul (dφ (x 3))).const_mul
        ((k : ℂ) ^ 2)).const_mul (-(ρ : ℂ))
      have d := partialDeriv_profile_mul_wave k c x dg 1
      rw [ite_eq_right n13, ite_eq_left rfl, zero_add] at d
      simp only [Pi.mul_apply] at d
      unfold partialDeriv at d e ⊢
      rw [e.fderiv_eq, d, x3]
    rw [l, r] at symm
    have cancel : (-ρ * (I * k) * travellingWave k c x) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hρ') hik) (W x)
    refine mul_left_cancel₀ cancel ?_
    linear_combination symm
  have cl : EqOn P' (fun z => (k : ℂ) ^ 2 * (((V z : ℂ) - c) * φ z)) (Icc 0 h) := by
    have cP' : Continuous P' :=
      (((continuous_ofReal.comp hV.continuous).sub continuous_const).mul
        (cd (n := 0) φ1).continuous).sub
          ((continuous_ofReal.comp (cd (n := 0) V1).continuous).mul hφ.continuous)
    have h' := EqOn.closure (s := Ioo 0 h) inner cP'
      (continuous_const.mul (((continuous_ofReal.comp hV.continuous).sub continuous_const).mul
        hφ.continuous))
    rwa [closure_Ioo hh.ne] at h'
  intro z hz
  have e := cl hz
  rw [hP'] at e
  linear_combination e

/-- **Rayleigh's equation**: for `k ≠ 0` the mode `(φ', 0, −ikφ) e^{ik(x₁ − ct)}` solves the
linearized equations with some twice continuously differentiable pressure in the layer
`0 ≤ x₃ ≤ h` if and only if `(V − c)(φ'' − k²φ) = V'' φ` on `[0, h]`. -/
theorem isLinearizedEuler_mode_iff {ρ k h : ℝ} (hρ : ρ ≠ 0) (hk : k ≠ 0) (hh : 0 < h) {c : ℂ}
    {V : ℝ → ℝ} {φ : ℝ → ℂ} (hV : ContDiff ℝ 3 V) (hφ : ContDiff ℝ 3 φ) :
    (∃ q : Event → ℂ, ContDiff ℝ 2 q ∧ ∀ x : Event, x 3 ∈ Icc 0 h →
        IsLinearizedEuler ρ V (modeVelocity k c φ) q x)
      ↔ ∀ z ∈ Icc 0 h,
        ((V z : ℂ) - c) * (deriv (deriv φ) z - k ^ 2 * φ z)
          = ((deriv (deriv V) z : ℝ) : ℂ) * φ z := by
  refine ⟨fun ⟨q, hq, H⟩ => ?_, fun rayleigh => ?_⟩
  · exact rayleigh_equation_of_isLinearizedEuler_mode hρ hk hh (hV.of_le (by norm_num))
      (hφ.of_le (by norm_num)) hq H
  refine ⟨modePressure ρ k c V φ, ?_, fun x hx => isLinearizedEuler_modePressure hρ
    (hV.of_le (by norm_num)) (hφ.of_le (by norm_num)) (rayleigh (x 3) hx)⟩
  have cd : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {n : ℕ},
      ContDiff ℝ (n + 1) f → ContDiff ℝ n (deriv f) := fun hf => (contDiff_succ_iff_deriv.1 hf).2.2
  have V1 : ContDiff ℝ 2 (deriv V) := cd (n := 2) hV
  have φ1 : ContDiff ℝ 2 (deriv φ) := cd (n := 2) hφ
  have cP : ContDiff ℝ 2 fun z => ((V z : ℂ) - c) * deriv φ z - ((deriv V z : ℝ) : ℂ) * φ z :=
    (((ofRealCLM.contDiff.comp (hV.of_le (by norm_num))).sub contDiff_const).mul φ1).sub
      ((ofRealCLM.contDiff.comp V1).mul (hφ.of_le (by norm_num)))
  have x3 : ContDiff ℝ 2 fun x : Event => x 3 := contDiff_pi.1 contDiff_id 3
  have xc : ∀ i : Fin 4, ContDiff ℝ 2 fun x : Event => ((x i : ℝ) : ℂ) := fun i =>
    ofRealCLM.contDiff.comp (contDiff_pi.1 contDiff_id i)
  exact (contDiff_const.mul (cP.comp x3)).mul
    (contDiff_const.mul ((xc 1).sub (contDiff_const.mul (xc 0)))).cexp

end PhysicsMath.FluidDynamics.ShearFlows

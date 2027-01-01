module

public import PhysicsMath.Mathematics.SpaceCurl
public import PhysicsMath.PlasmaPhysics.Magnetohydrodynamics.Basic

/-!
# Static equilibria of a magnetized plasma

A plasma at rest in a magnetic field: the force of the pressure is balanced by the force of the field
on the currents, `∇p = (∇ × B) × B`, with `∇·B = 0`. The pressure is then constant along the lines of
the field and of the current. A force-free field, `∇ × B = α B`, is in equilibrium with a constant
pressure, and `α` is constant along the lines of the field.

## Physical assumptions
Those of `SolvesIdealMHD` (ideal magnetohydrodynamics, Heaviside–Lorentz units, `c = 1`), for fields
that do not depend on the time and a fluid at rest. No gravity.

## Main definitions
- `IsStaticEquilibrium p B`: `∇p = (∇ × B) × B`, `∇·B = 0`

## Main results
- `solvesIdealMHD_static_iff`: these are the static solutions of ideal magnetohydrodynamics
- `SolvesIdealMHD.isStaticEquilibrium`: every solution with `v = 0` is an equilibrium at each time
- `IsStaticEquilibrium.field_dotProduct_grad`, `current_dotProduct_grad`: `B·∇p = 0`, `j·∇p = 0`
- `IsStaticEquilibrium.pressure_eq_of_isFieldLine`: the pressure is constant along a field line
- `isStaticEquilibrium_iff_of_forceFree`: a force-free field is in equilibrium iff `∇p = 0`
- `forceFree_factor_eq_of_isFieldLine`: `α` is constant along a field line

## Not covered
- The existence of equilibria with nested surfaces of constant pressure in three dimensions, the
  Grad–Shafranov equation of axisymmetric equilibria, equilibria with flow.

## References
- M. Kruskal, M. Schwarzschild, *Some instabilities of a completely ionized plasma*, Proc. R. Soc.
  Lond. A **223**, 348 (1954)
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped ContDiff

namespace PhysicsMath.PlasmaPhysics

/-- A **static equilibrium** of a plasma with the pressure `p` in the magnetic field `B`, both
functions of the position only: the field has no sources, and the force of the pressure is balanced
by the force of the field on the currents `∇ × B`. -/
structure IsStaticEquilibrium (p : (Fin 3 → ℝ) → ℝ) (B : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop where
  contDiff_pressure : ContDiff ℝ 1 p
  contDiff_field : ContDiff ℝ 1 B
  /-- There are no magnetic charges. -/
  div_free : ∀ x, vecDiv B x = 0
  /-- `∇p = (∇ × B) × B`. -/
  force_balance : ∀ x, vecGrad p x = vecCurl B x ⨯₃ B x

variable {p : (Fin 3 → ℝ) → ℝ} {B : (Fin 3 → ℝ) → Fin 3 → ℝ}

private theorem contDiff_tail {n : ℕ∞ω} : ContDiff ℝ n fun e : Event => Fin.tail e :=
  contDiff_pi.2 fun i => contDiff_pi.1 contDiff_id (Fin.succ i)

private theorem contDiff_event {n : ℕ∞ω} (t : ℝ) : ContDiff ℝ n (event t) :=
  contDiff_pi.2 fun μ => Fin.cases contDiff_const (fun i => contDiff_pi.1 contDiff_id i) μ

/-- **The static solutions of ideal magnetohydrodynamics**: a fluid at rest with the density `ρ`,
the pressure `p` and the field `B`, none depending on the time, solves the equations iff `(p, B)` is
a static equilibrium. -/
theorem solvesIdealMHD_static_iff {ρ : (Fin 3 → ℝ) → ℝ} (hρ : ContDiff ℝ 1 ρ) :
    SolvesIdealMHD (fun e => ρ (Fin.tail e)) (fun _ => 0) (fun e => p (Fin.tail e))
      (fun e => B (Fin.tail e)) ↔ IsStaticEquilibrium p B := by
  have hv : ∀ e : Event, (fun _ : Event => (0 : Fin 3 → ℝ)) e = 0 := fun _ => rfl
  have hmat : ∀ (x : Event) (i : Fin 3),
      materialDeriv (fun _ => 0) (fun _ : Event => (0 : Fin 3 → ℝ) i) x = 0 := by
    intro x i
    simp [materialDeriv, partialDeriv_const]
  have hind : ∀ (x : Event) (i : Fin 3),
      spatialCurl (fun y : Event => (0 : Fin 3 → ℝ) ⨯₃ B (Fin.tail y)) x i = 0 := by
    intro x i
    have : (fun y : Event => (0 : Fin 3 → ℝ) ⨯₃ B (Fin.tail y)) = 0 := by
      funext y
      rw [map_zero, LinearMap.zero_apply, Pi.zero_apply]
    rw [this, spatialCurl_zero, Pi.zero_apply]
  have hforce : ∀ x : Event, magneticForce (fun e => B (Fin.tail e)) x
      = vecCurl B (Fin.tail x) ⨯₃ B (Fin.tail x) := fun x => by
    rw [magneticForce, spatialCurl_comp_tail]
  constructor
  · intro h
    have hp : ContDiff ℝ 1 p := h.contDiff_pressure.comp (contDiff_event 0)
    have hB : ContDiff ℝ 1 B := h.induction.contDiff_field.comp (contDiff_event 0)
    refine ⟨hp, hB, fun x => ?_, fun x => funext fun i => ?_⟩
    · have := h.div_free (event 0 x)
      rwa [spatialDiv_comp_tail] at this
    · have := h.momentum (event 0 x) i
      rw [hmat, mul_zero, hforce,
        partialDeriv_succ_comp_tail p i (event 0 x)] at this
      exact (neg_add_eq_zero.1 this.symm)
  · intro h
    have hp : ContDiff ℝ 1 fun e : Event => p (Fin.tail e) := h.contDiff_pressure.comp contDiff_tail
    have hB : ContDiff ℝ 1 fun e : Event => B (Fin.tail e) := h.contDiff_field.comp contDiff_tail
    have hρ' : ContDiff ℝ 1 fun e : Event => ρ (Fin.tail e) := hρ.comp contDiff_tail
    have hv0 : ContDiff ℝ 1 fun _ : Event => (0 : Fin 3 → ℝ) := contDiff_const
    refine ⟨⟨hρ', hv0, fun x => ?_⟩, ⟨hv0, hB, fun x i => ?_⟩, hp, fun x => ?_, fun x i => ?_⟩
    · have : (fun (y : Event) (j : Fin 3) => ρ (Fin.tail y) * (0 : Fin 3 → ℝ) j) = 0 := by
        funext y j
        simp
      rw [partialDeriv_zero_comp_tail ρ x, this, zero_add]
      simp [spatialDiv, partialDeriv]
    · rw [partialDeriv_zero_comp_tail (fun z => B z i) x, hind]
    · rw [spatialDiv_comp_tail, h.div_free]
    · rw [hmat, mul_zero, hforce, ← h.force_balance, partialDeriv_succ_comp_tail p i x]
      exact (neg_add_cancel _).symm

/-- **A solution of ideal magnetohydrodynamics in which nothing moves** is a static equilibrium at
every time, with a field that does not change. -/
theorem _root_.PhysicsMath.PlasmaPhysics.SolvesIdealMHD.isStaticEquilibrium {ρ P : ScalarField}
    {C : VectorField} (h : SolvesIdealMHD ρ (fun _ => 0) P C) (t t' : ℝ) :
    IsStaticEquilibrium (fun x => P (event t x)) (fun x => C (event t x))
      ∧ ∀ x, C (event t x) = C (event t' x) := by
  have hC := h.induction.contDiff_field
  have hP := h.contDiff_pressure
  have hCi : ∀ i : Fin 3, ContDiff ℝ 1 fun y => C y i := contDiff_pi.1 hC
  have slice : ∀ (F : ScalarField), ContDiff ℝ 1 F → ∀ (j : Fin 3) (x : Fin 3 → ℝ),
      partialDeriv j (fun w => F (event t w)) x = partialDeriv j.succ F (event t x) :=
    fun F hF j x => partialDeriv_comp_cons (hF.differentiable one_ne_zero _) j
  have hcurl : ∀ x, vecCurl (fun w => C (event t w)) x = spatialCurl C (event t x) := by
    intro x
    have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
    have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
    have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
    simp only [vecCurl, spatialCurl, h1, h2, h3, ← slice _ (hCi _)]
  refine ⟨⟨hP.comp (contDiff_event t), hC.comp (contDiff_event t), fun x => ?_,
    fun x => funext fun i => ?_⟩, fun x => funext fun i => ?_⟩
  · refine (Finset.sum_congr rfl fun i _ => ?_).trans (h.div_free (event t x))
    exact slice _ (hCi i) i x
  · have hm := h.momentum (event t x) i
    have h0 : materialDeriv (fun _ => 0) (fun _ : Event => (0 : Fin 3 → ℝ) i) (event t x) = 0 := by
      simp [materialDeriv, partialDeriv_const]
    rw [h0, mul_zero, magneticForce, ← hcurl, ← slice P hP] at hm
    exact neg_add_eq_zero.1 hm.symm
  · have hder : ∀ s : ℝ, HasDerivAt (fun r => C (event r x) i) 0 s := by
      intro s
      have hd := hasDerivAt_comp_cons_zero (F := fun y => C y i) (t := s) (z := x)
        ((hCi i).differentiable one_ne_zero _)
      have h0 : spatialCurl (fun y => (0 : Fin 3 → ℝ) ⨯₃ C y) (event s x) i = 0 := by
        have : (fun y : Event => (0 : Fin 3 → ℝ) ⨯₃ C y) = 0 := by
          funext y
          rw [map_zero, LinearMap.zero_apply, Pi.zero_apply]
        rw [this, spatialCurl_zero, Pi.zero_apply]
      exact hd.congr_deriv ((h.induction.eq (event s x) i).trans h0)
    exact is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt) (fun s => (hder s).deriv)
      t t'

/-! ### The pressure on the lines of the field and of the current -/

/-- **The pressure does not change along the field**: `B·∇p = 0`. -/
theorem IsStaticEquilibrium.field_dotProduct_grad (h : IsStaticEquilibrium p B)
    (x : Fin 3 → ℝ) : B x ⬝ᵥ vecGrad p x = 0 := by
  rw [h.force_balance, dot_cross_self]

/-- **The pressure does not change along the current**: `j·∇p = 0` with `j = ∇ × B`. -/
theorem IsStaticEquilibrium.current_dotProduct_grad (h : IsStaticEquilibrium p B)
    (x : Fin 3 → ℝ) : vecCurl B x ⬝ᵥ vecGrad p x = 0 := by
  rw [h.force_balance, dot_self_cross]

/-- A **field line** of `F`: a curve whose velocity is the field at its position. -/
def IsFieldLine (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (γ : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ s, HasDerivAt γ (F (γ s)) s

/-- A differentiable function whose gradient is orthogonal to a field is constant along its
lines. -/
theorem IsFieldLine.eq_of_dotProduct_grad_eq_zero {F : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {f : (Fin 3 → ℝ) → ℝ} {γ : ℝ → Fin 3 → ℝ} (hγ : IsFieldLine F γ) (hf : Differentiable ℝ f)
    (h : ∀ x, F x ⬝ᵥ vecGrad f x = 0) (s s' : ℝ) : f (γ s) = f (γ s') := by
  have hder : ∀ r, HasDerivAt (fun r => f (γ r)) 0 r := by
    intro r
    refine ((hf (γ r)).hasFDerivAt.comp_hasDerivAt r (hγ r)).congr_deriv ?_
    rw [fderiv_apply_eq_sum, ← h (γ r)]
    rfl
  exact is_const_of_deriv_eq_zero (fun r => (hder r).differentiableAt) (fun r => (hder r).deriv)
    s s'

/-- **The pressure is constant along a field line.** -/
theorem IsStaticEquilibrium.pressure_eq_of_isFieldLine (h : IsStaticEquilibrium p B)
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsFieldLine B γ) (s s' : ℝ) : p (γ s) = p (γ s') :=
  hγ.eq_of_dotProduct_grad_eq_zero (h.contDiff_pressure.differentiable one_ne_zero)
    h.field_dotProduct_grad s s'

/-- **The pressure is constant along a line of the current.** -/
theorem IsStaticEquilibrium.pressure_eq_of_isCurrentLine (h : IsStaticEquilibrium p B)
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsFieldLine (vecCurl B) γ) (s s' : ℝ) : p (γ s) = p (γ s') :=
  hγ.eq_of_dotProduct_grad_eq_zero (h.contDiff_pressure.differentiable one_ne_zero)
    h.current_dotProduct_grad s s'

/-! ### Force-free fields -/

/-- **A force-free field**, `∇ × B = α B`, is in equilibrium with a pressure iff the pressure is
uniform. -/
theorem isStaticEquilibrium_iff_of_forceFree {α : (Fin 3 → ℝ) → ℝ} (hp : ContDiff ℝ 1 p)
    (hB : ContDiff ℝ 1 B) (hdiv : ∀ x, vecDiv B x = 0) (hff : ∀ x, vecCurl B x = α x • B x) :
    IsStaticEquilibrium p B ↔ ∀ x y, p x = p y := by
  have h0 : ∀ x, vecCurl B x ⨯₃ B x = 0 := fun x => by
    rw [hff, map_smul, LinearMap.smul_apply, cross_self, smul_zero]
  constructor
  · intro h x y
    have hg : ∀ z, vecGrad p z = 0 := fun z => (h.force_balance z).trans (h0 z)
    refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) (hp.differentiable one_ne_zero) (fun z => ?_) x y
    refine ContinuousLinearMap.ext fun w => ?_
    rw [fderiv_apply_eq_sum, zero_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [show partialDeriv i p z = 0 from congrFun (hg z) i, smul_zero]
  · refine fun h => ⟨hp, hB, hdiv, fun x => ?_⟩
    have hc : p = fun _ => p x := funext fun y => h y x
    rw [h0]
    funext i
    rw [vecGrad, hc, partialDeriv_const, Pi.zero_apply]

/-- For a force-free field `∇α` is orthogonal to the field: `B·∇α = 0`. -/
theorem forceFree_factor_dotProduct_grad {α : (Fin 3 → ℝ) → ℝ} (hα : Differentiable ℝ α)
    (hB : ContDiff ℝ 2 B) (hdiv : ∀ x, vecDiv B x = 0) (hff : ∀ x, vecCurl B x = α x • B x)
    (x : Fin 3 → ℝ) : B x ⬝ᵥ vecGrad α x = 0 := by
  have h := vecDiv_vecCurl hB x
  rw [show vecCurl B = fun y => α y • B y from funext hff,
    vecDiv_smul (hα x) (hB.differentiable two_ne_zero x), hdiv, mul_zero, add_zero] at h
  rwa [dotProduct_comm]

/-- **The factor `α` of a force-free field is constant along a field line.** -/
theorem forceFree_factor_eq_of_isFieldLine {α : (Fin 3 → ℝ) → ℝ} (hα : Differentiable ℝ α)
    (hB : ContDiff ℝ 2 B) (hdiv : ∀ x, vecDiv B x = 0) (hff : ∀ x, vecCurl B x = α x • B x)
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsFieldLine B γ) (s s' : ℝ) : α (γ s) = α (γ s') :=
  hγ.eq_of_dotProduct_grad_eq_zero hα (forceFree_factor_dotProduct_grad hα hB hdiv hff) s s'

end PhysicsMath.PlasmaPhysics

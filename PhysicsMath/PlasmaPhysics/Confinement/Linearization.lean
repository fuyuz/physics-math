module

public import PhysicsMath.Mathematics.MixedDerivative
public import PhysicsMath.PlasmaPhysics.Confinement.Stability

/-!
# Linearization about a static equilibrium

For a one-parameter family of solutions of ideal magnetohydrodynamics with an adiabatic pressure
that passes through a static equilibrium at `ε = 0`, the derivatives `v₁`, `p₁`, `B₁` in `ε` obey
`ρ ∂v₁/∂t = (∇ × B₁) × B + (∇ × B) × B₁ - ∇p₁`, `∂B₁/∂t = ∇ × (v₁ × B)`,
`∂p₁/∂t = -v₁·∇p - γp ∇·v₁`. With a displacement `ξ`, `∂ξ/∂t = v₁`, that starts with
`B₁ = ∇ × (ξ × B)` and `p₁ = -ξ·∇p - γp ∇·ξ`, these relations hold at all times and
`ρ ∂²ξ/∂t² = F(ξ)`.

## Physical assumptions
The equations `SolvesIdealMHD` and the **adiabatic law** `(∂/∂t + v·∇) p = -γp ∇·v`
(`IsAdiabaticFamily`). The family is twice continuously differentiable in the parameter, the time
and the position jointly.

## Main definitions
- `IsAdiabaticFamily γ ρ₀ p₀ B₀ ρ v p B`
- `firstOrder f`: `∂f/∂ε` at `ε = 0`

## Main results
- `IsAdiabaticFamily.linearized_momentum`, `linearized_induction`, `linearized_adiabatic`
- `IsAdiabaticFamily.isLinearMotion`: **the displacement obeys `ρ ∂²ξ/∂t² = F(ξ)`**

## References
- I. B. Bernstein, E. A. Frieman, M. D. Kruskal, R. M. Kulsrud, *An energy principle for
  hydromagnetic stability problems*, Proc. R. Soc. Lond. A **244**, 17 (1958)
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped ContDiff

namespace PhysicsMath.PlasmaPhysics

/-- A **family of adiabatic motions of a plasma through a static equilibrium**: for every `ε` the
fields solve ideal magnetohydrodynamics with the adiabatic law, and at `ε = 0` the plasma with the
density `ρ₀` rests in the equilibrium `(p₀, B₀)`. -/
structure IsAdiabaticFamily (γ : ℝ) (ρ₀ p₀ : (Fin 3 → ℝ) → ℝ) (B₀ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (ρ : ℝ → ScalarField) (v : ℝ → VectorField) (p : ℝ → ScalarField) (B : ℝ → VectorField) :
    Prop where
  contDiff_density : ContDiff ℝ 2 fun z : ℝ × Event => ρ z.1 z.2
  contDiff_velocity : ContDiff ℝ 2 fun z : ℝ × Event => v z.1 z.2
  contDiff_pressure : ContDiff ℝ 2 fun z : ℝ × Event => p z.1 z.2
  contDiff_field : ContDiff ℝ 2 fun z : ℝ × Event => B z.1 z.2
  solves : ∀ ε, SolvesIdealMHD (ρ ε) (v ε) (p ε) (B ε)
  /-- The adiabatic law `∂p/∂t + v·∇p + γp ∇·v = 0`. -/
  adiabatic : ∀ ε x, materialDeriv (v ε) (p ε) x + γ * p ε x * spatialDiv (v ε) x = 0
  density_zero : ρ 0 = fun x => ρ₀ (Fin.tail x)
  velocity_zero : v 0 = fun _ => 0
  pressure_zero : p 0 = fun x => p₀ (Fin.tail x)
  field_zero : B 0 = fun x => B₀ (Fin.tail x)

/-- The part of first order, `∂f/∂ε` at `ε = 0`. -/
noncomputable def firstOrder {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → X → E) (x : X) : E :=
  deriv (fun ε => f ε x) 0

variable {γ : ℝ} {ρ₀ p₀ : (Fin 3 → ℝ) → ℝ} {B₀ : (Fin 3 → ℝ) → Fin 3 → ℝ}
  {ρ p : ℝ → ScalarField} {v B : ℝ → VectorField}

private theorem contDiff_firstOrder {f : ℝ → Event → ℝ}
    (hf : ContDiff ℝ 2 fun z : ℝ × Event => f z.1 z.2) : ContDiff ℝ 1 (firstOrder f) :=
  contDiff_deriv_param (n := 1) isOpen_univ (by rw [Set.univ_prod_univ]; exact hf.contDiffOn)
    (Set.mem_univ 0)

private theorem hasDerivAt_firstOrder {f : ℝ → Event → ℝ}
    (hf : ContDiff ℝ 2 fun z : ℝ × Event => f z.1 z.2) (x : Event) :
    HasDerivAt (fun ε => f ε x) (firstOrder f x) 0 :=
  ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable two_ne_zero 0).hasDerivAt

private theorem hasDerivAt_firstOrder_partial {f : ℝ → Event → ℝ}
    (hf : ContDiff ℝ 2 fun z : ℝ × Event => f z.1 z.2) (μ : Fin 4) (x : Event) :
    HasDerivAt (fun ε => partialDeriv μ (f ε) x) (partialDeriv μ (firstOrder f) x) 0 :=
  hasDerivAt_partialDeriv_param hf μ x 0

private theorem hasDerivAt_firstOrder_curl {F : ℝ → VectorField}
    (hF : ContDiff ℝ 2 fun z : ℝ × Event => F z.1 z.2) (x : Event) (i : Fin 3) :
    HasDerivAt (fun ε => spatialCurl (F ε) x i)
      (spatialCurl (fun y j => firstOrder (fun ε y => F ε y j) y) x i) 0 := by
  have h : ∀ (μ : Fin 4) (j : Fin 3), HasDerivAt (fun ε => partialDeriv μ (fun y => F ε y j) x)
      (partialDeriv μ (firstOrder fun ε y => F ε y j) x) 0 := fun μ j =>
    hasDerivAt_firstOrder_partial (contDiff_pi.1 hF j) μ x
  fin_cases i <;> exact (h _ _).sub (h _ _)

/-- The derivative of the equations of a family at `ε = 0`: the two sides of an identity that holds
for all `ε` have the same derivative. -/
private theorem eq_of_hasDerivAt {f g : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f a 0)
    (hg : HasDerivAt g b 0) (h : ∀ ε, f ε = g ε) : a = b :=
  by
  have e : f = g := funext h
  rw [e] at hf
  exact hf.unique hg

namespace IsAdiabaticFamily

variable (h : IsAdiabaticFamily γ ρ₀ p₀ B₀ ρ v p B)

include h

/-- **The linearized equation of motion**:
`ρ₀ ∂v₁/∂t = -∇p₁ + (∇ × B₁) × B₀ + (∇ × B₀) × B₁`. -/
theorem linearized_momentum (x : Event) (i : Fin 3) :
    ρ₀ (Fin.tail x) * partialDeriv 0 (firstOrder fun ε y => v ε y i) x
      = -partialDeriv i.succ (firstOrder p) x
        + (spatialCurl (fun y j => firstOrder (fun ε y => B ε y j) y) x ⨯₃ B₀ (Fin.tail x)
          + vecCurl B₀ (Fin.tail x) ⨯₃ fun j => firstOrder (fun ε y => B ε y j) x) i := by
  have hv : ∀ j : Fin 3, ContDiff ℝ 2 fun z : ℝ × Event => (fun ε y => v ε y j) z.1 z.2 :=
    contDiff_pi.1 h.contDiff_velocity
  have hB : ∀ j : Fin 3, ContDiff ℝ 2 fun z : ℝ × Event => (fun ε y => B ε y j) z.1 z.2 :=
    contDiff_pi.1 h.contDiff_field
  have hv0 : ∀ (j : Fin 3), (fun y => v 0 y j) = fun _ => 0 := fun j => by
    rw [h.velocity_zero]
    rfl
  -- the left side
  have hmat : HasDerivAt (fun ε => materialDeriv (v ε) (fun y => v ε y i) x)
      (partialDeriv 0 (firstOrder fun ε y => v ε y i) x) 0 := by
    have hs : HasDerivAt
        (fun ε => ∑ j, v ε x j * partialDeriv j.succ (fun y => v ε y i) x) 0 0 := by
      have : ∀ j ∈ Finset.univ, HasDerivAt
          (fun ε => v ε x j * partialDeriv j.succ (fun y => v ε y i) x) 0 0 := by
        intro j _
        refine ((hasDerivAt_firstOrder (f := fun ε y => v ε y j) (hv j) x).mul
          (hasDerivAt_firstOrder_partial (f := fun ε y => v ε y i) (hv i) j.succ x)).congr_deriv ?_
        rw [hv0 i, partialDeriv_const, mul_zero, zero_add,
          show v 0 x j = 0 from congrFun (hv0 j) x, zero_mul]
      exact (HasDerivAt.fun_sum this).congr_deriv Finset.sum_const_zero
    refine ((hasDerivAt_firstOrder_partial (f := fun ε y => v ε y i) (hv i) 0 x).add
      hs).congr_deriv (add_zero _)
  have hlhs : HasDerivAt (fun ε => ρ ε x * materialDeriv (v ε) (fun y => v ε y i) x)
      (ρ₀ (Fin.tail x) * partialDeriv 0 (firstOrder fun ε y => v ε y i) x) 0 := by
    have h0 : materialDeriv (v 0) (fun y => v 0 y i) x = 0 := by
      have hj : ∀ j, v 0 x j = 0 := fun j => congrFun (hv0 j) x
      simp [materialDeriv, hv0 i, partialDeriv_const, hj]
    refine ((hasDerivAt_firstOrder h.contDiff_density x).mul hmat).congr_deriv ?_
    rw [h0, mul_zero, zero_add, h.density_zero]
  -- the right side
  have hcurl := fun k => hasDerivAt_firstOrder_curl h.contDiff_field x k
  have hBx := fun k => hasDerivAt_firstOrder (f := fun ε y => B ε y k) (hB k) x
  have hc0 : spatialCurl (B 0) x = vecCurl B₀ (Fin.tail x) := by
    rw [h.field_zero, spatialCurl_comp_tail]
  have hB0 : B 0 x = B₀ (Fin.tail x) := by rw [h.field_zero]
  have hrhs : HasDerivAt
      (fun ε => -partialDeriv i.succ (p ε) x + magneticForce (B ε) x i)
      (-partialDeriv i.succ (firstOrder p) x
        + (spatialCurl (fun y j => firstOrder (fun ε y => B ε y j) y) x ⨯₃ B₀ (Fin.tail x)
          + vecCurl B₀ (Fin.tail x) ⨯₃ fun j => firstOrder (fun ε y => B ε y j) x) i) 0 := by
    refine (hasDerivAt_firstOrder_partial h.contDiff_pressure i.succ x).neg.add ?_
    rw [← hB0, ← hc0]
    simp only [magneticForce]
    fin_cases i <;> simp only [cross_apply, Fin.reduceFinMk, Matrix.cons_val, Pi.add_apply] <;>
      refine (((hcurl _).mul (hBx _)).sub ((hcurl _).mul (hBx _))).congr_deriv ?_ <;> ring
  exact eq_of_hasDerivAt hlhs hrhs fun ε => (h.solves ε).momentum x i

/-- **The linearized induction equation** `∂B₁/∂t = ∇ × (v₁ × B₀)`. -/
theorem linearized_induction (x : Event) (i : Fin 3) :
    partialDeriv 0 (firstOrder fun ε y => B ε y i) x
      = spatialCurl (fun y => (fun j => firstOrder (fun ε y => v ε y j) y) ⨯₃ B₀ (Fin.tail y))
          x i := by
  have hv : ∀ j : Fin 3, ContDiff ℝ 2 fun z : ℝ × Event => (fun ε y => v ε y j) z.1 z.2 :=
    contDiff_pi.1 h.contDiff_velocity
  have hB : ∀ j : Fin 3, ContDiff ℝ 2 fun z : ℝ × Event => (fun ε y => B ε y j) z.1 z.2 :=
    contDiff_pi.1 h.contDiff_field
  have hvB : ContDiff ℝ 2 fun z : ℝ × Event => v z.1 z.2 ⨯₃ B z.1 z.2 := by
    refine contDiff_pi.2 fun k => ?_
    fin_cases k <;> simp only [cross_apply, Fin.reduceFinMk, Matrix.cons_val] <;>
      exact ((hv _).mul (hB _)).sub ((hv _).mul (hB _))
  have e : (fun y j => firstOrder (fun ε y => (v ε y ⨯₃ B ε y) j) y)
      = fun y => (fun j => firstOrder (fun ε y => v ε y j) y) ⨯₃ B₀ (Fin.tail y) := by
    funext y j
    have hv0 : ∀ k, v 0 y k = 0 := fun k => by rw [h.velocity_zero]; rfl
    have hB0 : B 0 y = B₀ (Fin.tail y) := by rw [h.field_zero]
    have hd : ∀ k, HasDerivAt (fun ε => v ε y k) (firstOrder (fun ε y => v ε y k) y) 0 :=
      fun k => hasDerivAt_firstOrder (f := fun ε y => v ε y k) (hv k) y
    have hd' : ∀ k, HasDerivAt (fun ε => B ε y k) (firstOrder (fun ε y => B ε y k) y) 0 :=
      fun k => hasDerivAt_firstOrder (f := fun ε y => B ε y k) (hB k) y
    refine HasDerivAt.deriv ?_
    rw [← hB0]
    fin_cases j <;> simp only [cross_apply, Fin.reduceFinMk, Matrix.cons_val] <;>
      refine (((hd _).mul (hd' _)).sub ((hd _).mul (hd' _))).congr_deriv ?_ <;>
      rw [hv0, hv0] <;> ring
  rw [← e]
  exact eq_of_hasDerivAt (hasDerivAt_firstOrder_partial (f := fun ε y => B ε y i) (hB i) 0 x)
    (hasDerivAt_firstOrder_curl hvB x i) fun ε => (h.solves ε).induction.eq x i

/-- **The linearized adiabatic law** `∂p₁/∂t = -v₁·∇p₀ - γp₀ ∇·v₁`. -/
theorem linearized_adiabatic (x : Event) :
    partialDeriv 0 (firstOrder p) x
      = -((fun j => firstOrder (fun ε y => v ε y j) x) ⬝ᵥ vecGrad p₀ (Fin.tail x))
        - γ * p₀ (Fin.tail x) * spatialDiv (fun y j => firstOrder (fun ε y => v ε y j) y) x := by
  have hv : ∀ j : Fin 3, ContDiff ℝ 2 fun z : ℝ × Event => (fun ε y => v ε y j) z.1 z.2 :=
    contDiff_pi.1 h.contDiff_velocity
  have hv0 : ∀ (j : Fin 3), (fun y => v 0 y j) = fun _ => 0 := fun j => by
    rw [h.velocity_zero]
    rfl
  have hp0 : ∀ j : Fin 3, partialDeriv j.succ (p 0) x = vecGrad p₀ (Fin.tail x) j := fun j => by
    rw [h.pressure_zero]
    exact partialDeriv_succ_comp_tail p₀ j x
  have hdiv0 : spatialDiv (v 0) x = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hv0 j, partialDeriv_const]
  have hadv : HasDerivAt (fun ε => ∑ j, v ε x j * partialDeriv j.succ (p ε) x)
      ((fun j => firstOrder (fun ε y => v ε y j) x) ⬝ᵥ vecGrad p₀ (Fin.tail x)) 0 := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    refine ((hasDerivAt_firstOrder (f := fun ε y => v ε y j) (hv j) x).mul
      (hasDerivAt_firstOrder_partial h.contDiff_pressure j.succ x)).congr_deriv ?_
    rw [hp0, show v 0 x j = 0 from congrFun (hv0 j) x, zero_mul, add_zero]
  have hdiv : HasDerivAt (fun ε => spatialDiv (v ε) x)
      (spatialDiv (fun y j => firstOrder (fun ε y => v ε y j) y) x) 0 :=
    HasDerivAt.fun_sum fun j _ =>
      hasDerivAt_firstOrder_partial (f := fun ε y => v ε y j) (hv j) j.succ x
  have hall : HasDerivAt
      (fun ε => materialDeriv (v ε) (p ε) x + γ * p ε x * spatialDiv (v ε) x)
      (partialDeriv 0 (firstOrder p) x
        + (fun j => firstOrder (fun ε y => v ε y j) x) ⬝ᵥ vecGrad p₀ (Fin.tail x)
        + γ * p₀ (Fin.tail x) * spatialDiv (fun y j => firstOrder (fun ε y => v ε y j) y) x)
      0 := by
    refine (((hasDerivAt_firstOrder_partial h.contDiff_pressure 0 x).add hadv).add
      (((hasDerivAt_firstOrder h.contDiff_pressure x).const_mul γ).mul hdiv)).congr_deriv ?_
    rw [hdiv0, mul_zero, zero_add, h.pressure_zero]
  have := eq_of_hasDerivAt hall (hasDerivAt_const 0 (0 : ℝ)) (h.adiabatic · x)
  linear_combination this

/-- **The linearized motion of the displacement**: let `ξ` be a displacement with `∂ξ/∂t = v₁` that
vanishes outside a compact set and has at `t = 0` the perturbations `B₁ = ∇ × (ξ × B₀)` and
`p₁ = -ξ·∇p₀ - γp₀ ∇·ξ`. Then `ρ₀ ∂²ξ/∂t² = F(ξ)`. -/
theorem isLinearMotion {ξ : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hξ : ContDiff ℝ 2 fun z : ℝ × (Fin 3 → ℝ) => ξ z.1 z.2)
    (hsupp : ∃ K : Set (Fin 3 → ℝ), IsCompact K ∧ ∀ t, ∀ x ∉ K, ξ t x = 0)
    (hvel : ∀ t x, HasDerivAt (fun s => ξ s x)
      (fun j => firstOrder (fun ε y => v ε y j) (event t x)) t)
    (hfield : ∀ x j, firstOrder (fun ε y => B ε y j) (event 0 x) = perturbedField B₀ (ξ 0) x j)
    (hpress : ∀ x, firstOrder p (event 0 x) = perturbedPressure γ p₀ (ξ 0) x) :
    IsLinearMotion ρ₀ γ p₀ B₀ ξ
      (fun t x j => firstOrder (fun ε y => v ε y j) (event t x)) := by
  set v₁ : VectorField := fun y j => firstOrder (fun ε y => v ε y j) y with hv₁
  set B₁ : VectorField := fun y j => firstOrder (fun ε y => B ε y j) y with hB₁
  have hv1 : ContDiff ℝ 1 v₁ :=
    contDiff_pi.2 fun j => contDiff_firstOrder (contDiff_pi.1 h.contDiff_velocity j)
  have hB1 : ContDiff ℝ 1 B₁ :=
    contDiff_pi.2 fun j => contDiff_firstOrder (contDiff_pi.1 h.contDiff_field j)
  have hp1 : ContDiff ℝ 1 (firstOrder p) := contDiff_firstOrder h.contDiff_pressure
  have hevent : ∀ x : Fin 3 → ℝ, ContDiff ℝ 2 fun t : ℝ => event t x := fun x =>
    contDiff_pi.2 fun μ => Fin.cases contDiff_id (fun _ => contDiff_const) μ
  have hspace : ∀ t : ℝ, ContDiff ℝ 2 fun x : Fin 3 → ℝ => event t x := fun t =>
    contDiff_pi.2 fun μ => Fin.cases contDiff_const (fun i => contDiff_pi.1 contDiff_id i) μ
  have hB0 : ContDiff ℝ 2 B₀ := by
    have : (fun x => B 0 (event 0 x)) = B₀ := by
      rw [h.field_zero]
      rfl
    rw [← this]
    exact h.contDiff_field.comp (contDiff_const.prodMk (hspace 0))
  have hp0 : ContDiff ℝ 2 p₀ := by
    have : (fun x => p 0 (event 0 x)) = p₀ := by
      rw [h.pressure_zero]
      rfl
    rw [← this]
    exact h.contDiff_pressure.comp (contDiff_const.prodMk (hspace 0))
  have hvx : ∀ t, ContDiff ℝ 1 fun x => v₁ (event t x) := fun t =>
    hv1.comp ((hspace t).of_le one_le_two)
  have htime : ∀ (f : ScalarField), ContDiff ℝ 1 f → ∀ t x,
      HasDerivAt (fun s => f (event s x)) (partialDeriv 0 f (event t x)) t := fun f hf t x =>
    hasDerivAt_comp_cons_zero (F := f) (t := t) (z := x) (hf.differentiable one_ne_zero _)
  have hslice : ∀ (f : ScalarField), ContDiff ℝ 1 f → ∀ t (j : Fin 3) x,
      partialDeriv j (fun w => f (event t w)) x = partialDeriv j.succ f (event t x) :=
    fun f hf t j x => partialDeriv_comp_cons (F := f) (t := t) (z := x)
      (hf.differentiable one_ne_zero _) j
  have hvB : ContDiff ℝ 1 fun y : Event => v₁ y ⨯₃ B₀ (Fin.tail y) := by
    have h1 := contDiff_pi.1 hv1
    have htl : ContDiff ℝ 1 fun y : Event => Fin.tail y :=
      contDiff_pi.2 fun i => contDiff_pi.1 contDiff_id (Fin.succ i)
    have h2 := contDiff_pi.1 ((hB0.of_le one_le_two).comp htl)
    refine contDiff_pi.2 fun k => ?_
    fin_cases k <;> simp only [cross_apply, Fin.reduceFinMk, Matrix.cons_val] <;>
      exact ((h1 _).mul (h2 _)).sub ((h1 _).mul (h2 _))
  have hcurlv : ∀ t x, spatialCurl (fun y => v₁ y ⨯₃ B₀ (Fin.tail y)) (event t x)
      = vecCurl (fun w => v₁ (event t w) ⨯₃ B₀ w) x := by
    intro t x
    have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
    have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
    have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
    simp only [vecCurl, spatialCurl, h1, h2, h3, ← hslice _ (contDiff_pi.1 hvB _)]
    rfl
  -- the field and the pressure follow the displacement
  have hcross : ContDiff ℝ 2 fun z : ℝ × (Fin 3 → ℝ) => ξ z.1 z.2 ⨯₃ B₀ z.2 := by
    have h1 := contDiff_pi.1 hξ
    have h2 := contDiff_pi.1 (hB0.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ)))
    refine contDiff_pi.2 fun k => ?_
    fin_cases k <;> simp only [cross_apply, Fin.reduceFinMk, Matrix.cons_val] <;>
      exact ((h1 _).mul (h2 _)).sub ((h1 _).mul (h2 _))
  have hQ : ∀ t x, (fun j => B₁ (event t x) j) = perturbedField B₀ (ξ t) x := by
    intro t x
    funext i
    have hd : ∀ s : ℝ,
        HasDerivAt (fun s => B₁ (event s x) i - perturbedField B₀ (ξ s) x i) 0 s := by
      intro s
      have h1 := htime _ (contDiff_pi.1 hB1 i) s x
      have h2 := hasDerivAt_pi.1 (hasDerivAt_slice_curl (G := fun s x => ξ s x ⨯₃ B₀ x) hcross
        (t := s) (g := fun y => v₁ (event s y) ⨯₃ B₀ y) (fun y => by
          have hy := hasDerivAt_pi.1 (hvel s y)
          refine hasDerivAt_pi.2 fun k => ?_
          fin_cases k <;> simp only [cross_apply, Fin.reduceFinMk, Matrix.cons_val] <;>
            exact ((hy _).mul_const _).sub ((hy _).mul_const _)) x) i
      refine (h1.sub h2).congr_deriv (sub_eq_zero.2 ?_)
      rw [hB₁, h.linearized_induction (event s x) i, ← hcurlv]
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
      t 0
    rw [show B₁ (event 0 x) i = perturbedField B₀ (ξ 0) x i from hfield x i, sub_self] at this
    exact sub_eq_zero.1 this
  have hP : ∀ t x, firstOrder p (event t x) = perturbedPressure γ p₀ (ξ t) x := by
    intro t x
    have hd : ∀ s : ℝ,
        HasDerivAt (fun s => firstOrder p (event s x) - perturbedPressure γ p₀ (ξ s) x) 0 s := by
      intro s
      have h1 := htime _ hp1 s x
      have hdiv : HasDerivAt (fun s => vecDiv (ξ s) x) (vecDiv (fun y => v₁ (event s y)) x) s :=
        HasDerivAt.fun_sum fun i _ => hasDerivAt_slice_partialDeriv
          (G := fun z => ξ z.1 z.2 i) (contDiff_pi.1 hξ i)
          (fun y => hasDerivAt_pi.1 (hvel s y) i) i x
      have hdot : HasDerivAt (fun s => ξ s x ⬝ᵥ vecGrad p₀ x)
          (v₁ (event s x) ⬝ᵥ vecGrad p₀ x) s :=
        HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 (hvel s x) i).mul_const _
      refine (h1.sub (hdot.neg.sub (hdiv.const_mul (γ * p₀ x)))).congr_deriv (sub_eq_zero.2 ?_)
      have e : spatialDiv v₁ (event s x) = vecDiv (fun y => v₁ (event s y)) x :=
        Finset.sum_congr rfl fun i _ => (hslice _ (contDiff_pi.1 hv1 i) s i x).symm
      rw [h.linearized_adiabatic (event s x), ← hv₁, e]
      rfl
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
      t 0
    rw [hpress x, sub_self] at this
    exact sub_eq_zero.1 this
  -- the equation of motion
  refine ⟨hξ, hsupp, hvel, fun t x => ?_⟩
  refine hasDerivAt_pi.2 fun i => ?_
  refine ((htime _ (contDiff_pi.1 hv1 i) t x).const_mul (ρ₀ x)).congr_deriv ?_
  have hm := h.linearized_momentum (event t x) i
  have htail : Fin.tail (event t x) = x := rfl
  have hc : spatialCurl B₁ (event t x) = vecCurl (perturbedField B₀ (ξ t)) x := by
    have e : perturbedField B₀ (ξ t) = fun w => B₁ (event t w) := funext fun w => (hQ t w).symm
    have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
    have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
    have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
    simp only [e, vecCurl, spatialCurl, h1, h2, h3, ← hslice _ (contDiff_pi.1 hB1 _)]
  have hg : partialDeriv i.succ (firstOrder p) (event t x)
      = vecGrad (perturbedPressure γ p₀ (ξ t)) x i := by
    have e : perturbedPressure γ p₀ (ξ t) = fun w => firstOrder p (event t w) :=
      funext fun w => (hP t w).symm
    rw [vecGrad, e, hslice _ hp1]
  rw [htail, ← hB₁, hc, hg, show (fun j => firstOrder (fun ε y => B ε y j) (event t x))
    = perturbedField B₀ (ξ t) x from hQ t x] at hm
  rw [hm, mhdForce, Pi.sub_apply]
  ring

end IsAdiabaticFamily

end PhysicsMath.PlasmaPhysics

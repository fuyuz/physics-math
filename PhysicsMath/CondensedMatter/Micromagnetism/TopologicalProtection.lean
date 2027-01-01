module

public import PhysicsMath.Mathematics.UniformFarField
public import PhysicsMath.CondensedMatter.Micromagnetism.Skyrmion
public import PhysicsMath.Mathematics.ConservationLaw
public import PhysicsMath.Mathematics.IntegrationByParts
public import PhysicsMath.Mathematics.UnitFieldJacobian

/-!
# Topological protection of the charge

The charge of a field of unit vectors that is uniform far away does not change under smooth
deformations: a skyrmion with `Q ≠ 0` cannot be deformed smoothly into the uniform state.

## Physical assumptions
None: this is a property of fields of unit vectors. That a magnet can only move through smooth
fields is the assumption behind "topological protection"; on a lattice it does not hold.

The deformations are assumed to be twice continuously differentiable in the parameter and the
position together, for all values of the parameter, and equal to `e_z` outside a fixed square. A
deformation that is given for parameters in `[0, 1]` only has to be extended first.

Not covered: the height of the energy barrier on a lattice.

## Main results
- `charge_eq_of_homotopy`: **topological protection**
- `not_exists_homotopy_uniform`
-/

@[expose] public section

open Real Matrix MeasureTheory Filter Set Metric PhysicsMath.Mathematics
open scoped Topology ContDiff

namespace PhysicsMath.CondensedMatter.Micromagnetism

variable {m : ℝ → (Fin 2 → ℝ) → Fin 3 → ℝ} {R : ℝ}

/-- The linear map `(s, x) ↦ (s, x₁, x₂)`. -/
private noncomputable def joinCLM : ℝ × (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi <| Fin.cons (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)) fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))

private theorem joinCLM_apply (s : ℝ) (x : Fin 2 → ℝ) : joinCLM (s, x) = Fin.cons s x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [joinCLM]

/-- Spatial derivatives of a function of `(s, x₁, x₂)` at a fixed parameter `s`. -/
private theorem partialDeriv_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin 3 → ℝ) → E} {s : ℝ} {x : Fin 2 → ℝ} (hF : DifferentiableAt ℝ F (Fin.cons s x))
    (i : Fin 2) :
    partialDeriv i (fun y => F (Fin.cons s y)) x = partialDeriv i.succ F (Fin.cons s x) := by
  have e : ∀ y : Fin 2 → ℝ, (Fin.cons s y : Fin 3 → ℝ) = joinCLM (s, y) := fun y =>
    (joinCLM_apply s y).symm
  have hd : HasFDerivAt (fun y : Fin 2 → ℝ => (Fin.cons s y : Fin 3 → ℝ))
      (joinCLM ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ)) x := by
    simp only [e]
    exact joinCLM.hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)
  have h1 := hF.hasFDerivAt.comp x hd
  have h2 : joinCLM (0, Pi.single i 1) = Pi.single i.succ 1 := by
    rw [joinCLM_apply]
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [(Fin.succ_ne_zero i).symm]
    · simp [Pi.single_apply]
  rw [partialDeriv, partialDeriv, show (fun y => F (Fin.cons s y))
      = F ∘ fun y => (Fin.cons s y : Fin 3 → ℝ) from rfl, h1.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, h2]

/-- **Topological protection**: the charge does not change under a deformation through fields of
unit vectors that are twice continuously differentiable and equal to `e_z` outside a square. -/
theorem charge_eq_of_homotopy (hm : ContDiff ℝ 2 fun p : ℝ × (Fin 2 → ℝ) => m p.1 p.2)
    (h1 : ∀ s x, m s x ⬝ᵥ m s x = 1) (hR : ∀ s x, R ≤ ‖x‖ → m s x = ![0, 0, 1]) (s s' : ℝ) :
    charge (m s) = charge (m s') := by
  set M : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => m (y 0) (Fin.tail y) with hM
  have htail : ContDiff ℝ 2 fun y : Fin 3 → ℝ => (y 0, Fin.tail y) :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).prodMk
      (contDiff_pi.2 fun i : Fin 2 => contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i.succ)
  have hMc : ContDiff ℝ 2 M := hm.comp htail
  have hM1 : ∀ y, M y ⬝ᵥ M y = 1 := fun y => h1 _ _
  have hcons : ∀ s x, M (Fin.cons s x) = m s x := fun s x => by simp [hM]
  have hρ : ∀ s x, chargeDensity (m s) x = areaDensity M 1 2 (Fin.cons s x) := fun s x => by
    have e : m s = fun y => M (Fin.cons s y) := funext fun y => (hcons s y).symm
    rw [chargeDensity, areaDensity, areaDensity, e]
    simp only [partialDeriv_cons (hMc.differentiable two_ne_zero _)]
    rfl
  -- far away the derivatives along the plane vanish
  have hfar : ∀ (s : ℝ) (x : Fin 2 → ℝ), R < ‖x‖ → ∀ i : Fin 2,
      partialDeriv i.succ M (Fin.cons s x) = 0 := fun s x hx i => by
    rw [← partialDeriv_cons (hMc.differentiable two_ne_zero _)]
    exact partialDeriv_eq_zero_of_forall_le_norm (c := ![0, 0, 1])
      (fun y hy => (hcons s y).trans (hR s y hy)) hx i
  -- the densities form a conserved current in the space of the parameter and the plane
  set J : Fin 3 → (Fin 3 → ℝ) → ℝ :=
    ![areaDensity M 1 2, fun y => -areaDensity M 0 2 y, fun y => -areaDensity M 1 0 y] with hJ
  have hA : ∀ j k, ContDiff ℝ 1 (areaDensity M j k) := fun j k =>
    contDiff_areaDensity (n := 1) hMc j k
  have hJc : ∀ μ, ContDiff ℝ 1 (J μ) := fun μ => by
    fin_cases μ
    exacts [hA 1 2, (hA 0 2).neg, (hA 1 0).neg]
  have hdiv : ∀ y, ∑ μ, partialDeriv μ (J μ) y = 0 := fun y => by
    simp only [hJ, Fin.sum_univ_three, cons_val, partialDeriv_neg]
    linear_combination partialDeriv_areaDensity (x := y) hMc hM1 0 1 2
  have hvan : ∀ t, ∀ x ∉ closedBall (0 : Fin 2 → ℝ) (|R| + 1), ∀ μ, J μ (Fin.cons t x) = 0 := by
    intro t x hx μ
    rw [mem_closedBall_zero_iff, not_le] at hx
    have hxR : R < ‖x‖ := by linarith [le_abs_self R]
    have h1' := hfar t x hxR 0
    have h2' := hfar t x hxR 1
    rw [Fin.succ_zero_eq_one] at h1'
    rw [Fin.succ_one_eq_two] at h2'
    fin_cases μ <;> simp [hJ, areaDensity, h1', h2']
  have h := integral_eq_of_sum_partialDeriv_eq_zero hJc hdiv (isCompact_closedBall _ _) hvan s s'
  simp only [hJ, cons_val, ← hρ] at h
  rw [charge, charge, h]

/-- A field with `Q ≠ 0` **cannot be deformed smoothly into the uniform state** `e_z`. -/
theorem not_exists_homotopy_uniform {m₀ : (Fin 2 → ℝ) → Fin 3 → ℝ} (hQ : charge m₀ ≠ 0) :
    ¬∃ m : ℝ → (Fin 2 → ℝ) → Fin 3 → ℝ, ∃ R : ℝ,
      ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => m p.1 p.2) ∧ (∀ s x, m s x ⬝ᵥ m s x = 1) ∧
        (∀ s x, R ≤ ‖x‖ → m s x = ![0, 0, 1]) ∧ m 0 = m₀ ∧ m 1 = fun _ => ![0, 0, 1] := by
  rintro ⟨m, R, hm, h1, hR, h0, hu⟩
  refine hQ ?_
  rw [← h0, charge_eq_of_homotopy hm h1 hR 0 1, hu, charge]
  have e : chargeDensity (fun _ : Fin 2 → ℝ => ![(0 : ℝ), 0, 1]) = fun _ => 0 := by
    funext x
    simp [chargeDensity, areaDensity, partialDeriv]
  rw [e, integral_zero, zero_div]

end PhysicsMath.CondensedMatter.Micromagnetism

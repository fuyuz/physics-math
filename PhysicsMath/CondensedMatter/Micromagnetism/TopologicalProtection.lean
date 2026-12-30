module

public import PhysicsMath.CondensedMatter.Micromagnetism.Skyrmion
public import PhysicsMath.Mathematics.CompactParametricDeriv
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

private theorem joinCLM_one : joinCLM (1, 0) = Pi.single 0 1 := by
  rw [joinCLM_apply]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.succ_ne_zero]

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
    rw [chargeDensity, areaDensity, e]
    simp only [partialDeriv_cons (hMc.differentiable two_ne_zero _)]
    rfl
  set F : ℝ × (Fin 2 → ℝ) → ℝ := fun p => areaDensity M 1 2 (joinCLM p) with hF
  have hFc : ContDiff ℝ 1 F := (contDiff_areaDensity (n := 1) hMc 1 2).comp joinCLM.contDiff
  have hFρ : ∀ s x, F (s, x) = chargeDensity (m s) x := fun s x => by
    rw [hρ, hF, ← joinCLM_apply]
  -- far away the densities vanish
  have hfar : ∀ (s : ℝ) (x : Fin 2 → ℝ), R < ‖x‖ → ∀ i : Fin 2,
      partialDeriv i.succ M (Fin.cons s x) = 0 := fun s x hx i => by
    rw [← partialDeriv_cons (hMc.differentiable two_ne_zero _)]
    have e : (fun y => M (Fin.cons s y)) =ᶠ[𝓝 x] fun _ => ![0, 0, 1] := by
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt hx] with y hy
      rw [hcons]
      exact hR s y hy.le
    rw [partialDeriv, e.fderiv_eq]
    simp
  have hfarρ : ∀ (s : ℝ) (x : Fin 2 → ℝ), R < ‖x‖ → chargeDensity (m s) x = 0 := by
    intro s x hx
    have h := hfar s x hx 0
    rw [Fin.succ_zero_eq_one] at h
    rw [hρ, areaDensity, h]
    simp
  set K : Set (Fin 2 → ℝ) := closedBall 0 (|R| + 1) with hK
  have hKfar : ∀ x ∉ K, R < ‖x‖ := fun x hx => by
    rw [hK, mem_closedBall_zero_iff, not_le] at hx
    linarith [le_abs_self R]
  -- the derivative with respect to the parameter vanishes
  have hd : ∀ t, HasDerivAt (fun s => ∫ x, chargeDensity (m s) x) 0 t := fun t => by
    have h2 := hasDerivAt_integral_prod (μ := volume) hFc (isCompact_closedBall 0 (|R| + 1))
      (t := t) one_pos fun s _ x hx => by
        rw [hFρ]
        exact hfarρ s x (hKfar x hx)
    simp only [hFρ] at h2
    refine h2.congr_deriv ?_
    -- the derivative is a divergence
    set G : Fin 3 → Fin 3 → (Fin 2 → ℝ) → ℝ := fun j k x => areaDensity M j k (Fin.cons t x)
      with hG
    have hGc : ∀ j k, ContDiff ℝ 1 (G j k) := fun j k => by
      have e : G j k = fun x => areaDensity M j k (joinCLM (t, x)) := by
        funext x
        rw [hG, joinCLM_apply]
      rw [e]
      exact (contDiff_areaDensity (n := 1) hMc j k).comp
        (joinCLM.contDiff.comp (contDiff_const.prodMk contDiff_id))
    have hGs : HasCompactSupport (G 0 2) ∧ HasCompactSupport (G 1 0) := by
      refine ⟨HasCompactSupport.intro (isCompact_closedBall 0 (|R| + 1)) fun x hx => ?_,
        HasCompactSupport.intro (isCompact_closedBall 0 (|R| + 1)) fun x hx => ?_⟩
      · have h := hfar t x (hKfar x hx) 1
        rw [Fin.succ_one_eq_two] at h
        simp only [hG, areaDensity, h, map_zero, dotProduct_zero]
      · have h := hfar t x (hKfar x hx) 0
        rw [Fin.succ_zero_eq_one] at h
        simp only [hG, areaDensity, h, map_zero, LinearMap.zero_apply, dotProduct_zero]
    have hdiv : ∀ x, fderiv ℝ F (t, x) (1, 0)
        = partialDeriv 0 (G 0 2) x + partialDeriv 1 (G 1 0) x := fun x => by
      have hA := (contDiff_areaDensity (n := 1) hMc 1 2).differentiable one_ne_zero
      have e1 : fderiv ℝ F (t, x) (1, 0) = partialDeriv 0 (areaDensity M 1 2) (Fin.cons t x) := by
        rw [hF, show (fun p => areaDensity M 1 2 (joinCLM p))
            = areaDensity M 1 2 ∘ joinCLM from rfl,
          ((hA _).hasFDerivAt.comp (t, x) joinCLM.hasFDerivAt).fderiv,
          ContinuousLinearMap.comp_apply, joinCLM_one, joinCLM_apply, partialDeriv]
      have e2 : ∀ (i : Fin 2) (j k : Fin 3), partialDeriv i (G j k) x
          = partialDeriv i.succ (areaDensity M j k) (Fin.cons t x) := fun i j k =>
        partialDeriv_cons ((contDiff_areaDensity (n := 1) hMc j k).differentiable
          one_ne_zero _) i
      rw [e1, e2, e2, partialDeriv_areaDensity hMc hM1]
      rfl
    have hi : ∀ (i : Fin 2) (j k : Fin 3), HasCompactSupport (G j k) →
        Integrable (partialDeriv i (G j k)) := fun i j k hs =>
      (continuous_partialDeriv (hGc j k)).integrable_of_hasCompactSupport
        (hasCompactSupport_partialDeriv hs)
    simp only [hdiv]
    rw [integral_add (hi 0 0 2 hGs.1) (hi 1 1 0 hGs.2),
      integral_partialDeriv_eq_zero (hGc 0 2) hGs.1,
      integral_partialDeriv_eq_zero (hGc 1 0) hGs.2, add_zero]
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
    s s'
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
    simp [chargeDensity, partialDeriv]
  rw [e, integral_zero, zero_div]

end PhysicsMath.CondensedMatter.Micromagnetism

module

public import PhysicsMath.Elasticity.Linear.Classification
public import PhysicsMath.Elasticity.Linear.FirstVariation

/-!
# The equations of motion of an elastic body

Stationary action gives Cauchy's equation of motion with the stress of Hooke's law, which is the
Navier–Cauchy equation.

## Physical assumptions
- The principle of stationary action, `IsStationary`, with the energy `hookeEnergy lam mu`, or with
  an energy satisfying `IsQuadraticEnergy`, `IsRotationFree` and `IsIsotropicEnergy` (from
  `Postulates.lean`).

## Main results
- `isStationary_iff`: `u` is stationary if and only if it is `C²` and
  `ρ ∂_t² u_i = ∂_j σ_ij + ρ b_i`
- `isStationary_iff_navierCauchy`:
  `ρ ∂_t² u_i = (lam + mu) ∂_i (div u) + mu Δu_i + ρ b_i`
- `isStationary_iff_solvesNavierCauchy`: the same as an equivalence with `SolvesNavierCauchy`
- `exists_isStationary_iff`: the same from the assumptions on the energy

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §2, §7, §22
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped ContDiff

namespace PhysicsMath.Elasticity.Linear

variable {u η b : VectorField} {ρ lam mu : ℝ}

/-- The first variation after integration by parts:
`∫ (-ρ ∂_t² u_i + ∂_j σ_ij + ρ b_i) η_i d⁴x`. -/
theorem integral_linearVariation (hu : ContDiff ℝ 2 u) (hb : Continuous b) (hη : ContDiff ℝ 1 η)
    (hηs : HasCompactSupport η) :
    ∫ x, linearVariation ρ lam mu b u η x
      = ∑ i, ∫ x, (tensorDivergence (stress lam mu u) x i + ρ * b x i
          - ρ * partialDeriv 0 (partialDeriv 0 fun y => u y i) x) * η x i := by
  have hηi : ∀ i, ContDiff ℝ 1 fun x => η x i := fun i => contDiff_pi.1 hη i
  have hηis := fun i => hasCompactSupport_component hηs i
  have hv : ∀ i, ContDiff ℝ 1 fun x => velocity u x i :=
    contDiff_velocity_component (n := 1) hu
  have hσ : ∀ i j, ContDiff ℝ 1 fun x => stress lam mu u x i j := contDiff_stress (n := 1) hu
  -- the terms before and after integration by parts
  have I1 : ∀ i, Integrable fun x => velocity u x i * partialDeriv 0 (fun y => η y i) x := fun i =>
    integrable_mul_of_hasCompactSupport (hv i).continuous (continuous_partialDeriv (hηi i))
      (hasCompactSupport_partialDeriv (hηis i))
  have I2 : ∀ i j, Integrable fun x =>
      stress lam mu u x i j * partialDeriv j.succ (fun y => η y i) x := fun i j =>
    integrable_mul_of_hasCompactSupport (hσ i j).continuous (continuous_partialDeriv (hηi i))
      (hasCompactSupport_partialDeriv (hηis i))
  have I3 : ∀ i, Integrable fun x => b x i * η x i := fun i =>
    integrable_mul_of_hasCompactSupport ((continuous_apply i).comp hb) (hηi i).continuous (hηis i)
  have J1 : ∀ i, Integrable fun x => partialDeriv 0 (fun y => velocity u y i) x * η x i :=
    fun i => integrable_mul_of_hasCompactSupport (continuous_partialDeriv (hv i))
      (hηi i).continuous (hηis i)
  have J2 : ∀ i j, Integrable fun x =>
      partialDeriv j.succ (fun y => stress lam mu u y i j) x * η x i := fun i j =>
    integrable_mul_of_hasCompactSupport (continuous_partialDeriv (hσ i j)) (hηi i).continuous
      (hηis i)
  have I2s : ∀ i, Integrable fun x =>
      ∑ j : Fin 3, stress lam mu u x i j * partialDeriv j.succ (fun y => η y i) x := fun i =>
    integrable_finsetSum _ fun j _ => I2 i j
  have J2s : ∀ i, Integrable fun x =>
      ∑ j : Fin 3, partialDeriv j.succ (fun y => stress lam mu u y i j) x * η x i := fun i =>
    integrable_finsetSum _ fun j _ => J2 i j
  have hterm : ∀ i, Integrable fun x => ρ * (velocity u x i * partialDeriv 0 (fun y => η y i) x)
      - ∑ j : Fin 3, stress lam mu u x i j * partialDeriv j.succ (fun y => η y i) x
      + ρ * (b x i * η x i) := fun i =>
    (((I1 i).const_mul ρ).sub (I2s i)).add ((I3 i).const_mul ρ)
  have hL : ∀ x, linearVariation ρ lam mu b u η x
      = ∑ i, (ρ * (velocity u x i * partialDeriv 0 (fun y => η y i) x)
        - ∑ j : Fin 3, stress lam mu u x i j * partialDeriv j.succ (fun y => η y i) x
        + ρ * (b x i * η x i)) := fun x => rfl
  simp only [hL]
  rw [integral_finsetSum _ fun i _ => hterm i]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hR : ∀ x, (tensorDivergence (stress lam mu u) x i + ρ * b x i
        - ρ * partialDeriv 0 (partialDeriv 0 fun y => u y i) x) * η x i
      = (∑ j : Fin 3, partialDeriv j.succ (fun y => stress lam mu u y i j) x * η x i)
        + ρ * (b x i * η x i) - ρ * (partialDeriv 0 (fun y => velocity u y i) x * η x i) := by
    intro x
    rw [tensorDivergence, sub_mul, add_mul, Finset.sum_mul, mul_assoc, mul_assoc]
    rfl
  simp only [hR]
  have K1 : Integrable fun x => ρ * (velocity u x i * partialDeriv 0 (fun y => η y i) x)
      - ∑ j : Fin 3, stress lam mu u x i j * partialDeriv j.succ (fun y => η y i) x :=
    ((I1 i).const_mul ρ).sub (I2s i)
  have K2 : Integrable fun x =>
      (∑ j : Fin 3, partialDeriv j.succ (fun y => stress lam mu u y i j) x * η x i)
        + ρ * (b x i * η x i) := (J2s i).add ((I3 i).const_mul ρ)
  rw [integral_add K1 ((I3 i).const_mul ρ),
    integral_sub ((I1 i).const_mul ρ) (I2s i),
    integral_sub K2 ((J1 i).const_mul ρ),
    integral_add (J2s i) ((I3 i).const_mul ρ),
    integral_finsetSum _ fun j _ => I2 i j, integral_finsetSum _ fun j _ => J2 i j,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_mul_partialDeriv (hv i) (hηi i) (hηis i)]
  simp only [integral_mul_partialDeriv (hσ i _) (hηi i) (hηis i), Finset.sum_neg_distrib]
  ring

/-- **Equations of motion from stationary action**: `u` makes the action of an isotropic elastic
body stationary if and only if it is `C²` and satisfies Cauchy's equation
`ρ ∂_t² u_i = ∂_j σ_ij + ρ b_i` with the stress `σ` of Hooke's law. -/
theorem isStationary_iff (hb : Continuous b) :
    IsStationary ρ (hookeEnergy lam mu) b u ↔
      ContDiff ℝ 2 u ∧ ∀ x i, ρ * partialDeriv 0 (partialDeriv 0 fun y => u y i) x
        = tensorDivergence (fun y => isotropicStress lam mu (gradient u y)) x i + ρ * b x i := by
  change _ ↔ ContDiff ℝ 2 u ∧ ∀ x i, ρ * partialDeriv 0 (partialDeriv 0 fun y => u y i) x
    = tensorDivergence (stress lam mu u) x i + ρ * b x i
  constructor
  · intro h
    refine ⟨h.contDiff, fun x i => (sub_eq_zero.1 ?_).symm⟩
    have hcont : Continuous fun y => tensorDivergence (stress lam mu u) y i + ρ * b y i
        - ρ * partialDeriv 0 (partialDeriv 0 fun z => u z i) y :=
      ((continuous_finsetSum _ fun j _ =>
          continuous_partialDeriv (contDiff_stress (n := 1) h.contDiff i j)).add
        (continuous_const.mul ((continuous_apply i).comp hb))).sub
        (continuous_const.mul
          (continuous_partialDeriv (contDiff_velocity_component (n := 1) h.contDiff i)))
    refine eq_zero_of_integral_mul_eq_zero hcont (fun φ hφ hφs => ?_) x
    -- vary only the component `η_i`
    set η : VectorField := fun y => Pi.single i (φ y) with hη_def
    have hη : ContDiff ℝ ∞ η := by
      refine contDiff_pi.2 fun k => ?_
      rcases eq_or_ne k i with rfl | hk
      · simpa [hη_def] using hφ
      · simpa [hη_def, hk] using contDiff_const
    have hηs : HasCompactSupport η :=
      hφs.comp_left (g := fun t : ℝ => (Pi.single i t : Fin 3 → ℝ)) (Pi.single_zero i)
    have hη1 : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
    have h0 := (h.stationary η hη hηs).unique
      (hasDerivAt_actionChange h.contDiff hb hη1 hηs)
    rw [integral_linearVariation h.contDiff hb hη1 hηs, Finset.sum_eq_single i] at h0
    · rw [h0]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [hη_def, Pi.single_eq_same, mul_comm]
    · intro k _ hk
      simp [hη_def, hk]
    · simp
  · rintro ⟨hu, heq⟩
    refine ⟨hu, hb, fun η hη hηs => ?_⟩
    have hη1 : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
    have hd := hasDerivAt_actionChange (ρ := ρ) (lam := lam) (mu := mu) hu hb hη1 hηs
    rw [integral_linearVariation hu hb hη1 hηs] at hd
    simpa only [heq, sub_self, zero_mul, integral_zero, Finset.sum_const_zero] using hd

/-- The force per volume of the stress of Hooke's law:
`∂_j σ_ij = (lam + mu) ∂_i (div u) + mu Δu_i`. -/
theorem tensorDivergence_stress (hu : ContDiff ℝ 2 u) (x : Event) (i : Fin 3) :
    tensorDivergence (stress lam mu u) x i
      = (lam + mu) * partialDeriv i.succ (spatialDiv u) x
          + mu * spatialLaplacian (fun y => u y i) x := by
  have hg : ∀ k l : Fin 3, DifferentiableAt ℝ (fun y => gradient u y k l) x := fun k l =>
    (contDiff_gradient_apply (n := 1) hu k l).differentiable one_ne_zero x
  have htr : DifferentiableAt ℝ (spatialDiv u) x :=
    DifferentiableAt.fun_sum fun k _ => hg k k
  have hterm : ∀ j : Fin 3, partialDeriv j.succ (fun y => stress lam mu u y i j) x
      = lam * (if i = j then partialDeriv j.succ (spatialDiv u) x else 0)
        + mu * (partialDeriv j.succ (partialDeriv j.succ fun y => u y i) x
          + partialDeriv i.succ (partialDeriv j.succ fun y => u y j) x) := by
    intro j
    have hfun : (fun y => stress lam mu u y i j)
        = fun y => lam * (if i = j then spatialDiv u y else 0)
          + mu * (gradient u y i j + gradient u y j i) := by
      funext y
      simp only [stress, isotropicStress, Matrix.add_apply, Matrix.smul_apply,
        Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul, trace_gradient]
      split <;> ring
    have hif : DifferentiableAt ℝ (fun y => if i = j then spatialDiv u y else 0) x := by
      split
      · exact htr
      · exact differentiableAt_const _
    have hd : partialDeriv j.succ (fun y => if i = j then spatialDiv u y else 0) x
        = if i = j then partialDeriv j.succ (spatialDiv u) x else 0 := by
      split
      · rfl
      · exact partialDeriv_const _ _ _
    have hs : DifferentiableAt ℝ (fun y => gradient u y i j + gradient u y j i) x :=
      (hg i j).add (hg j i)
    rw [hfun, partialDeriv_add (hif.const_mul lam) (hs.const_mul mu),
      partialDeriv_const_mul lam hif, partialDeriv_const_mul mu hs,
      partialDeriv_add (hg i j) (hg j i), hd]
    congr 3
    exact partialDeriv_comm (contDiff_component hu j) _ _ x
  have hdiv : partialDeriv i.succ (spatialDiv u) x
      = ∑ j : Fin 3, partialDeriv i.succ (partialDeriv j.succ fun y => u y j) x :=
    partialDeriv_sum fun k _ => hg k k
  simp only [tensorDivergence, hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← hdiv, spatialLaplacian]
  ring

/-- The **Navier–Cauchy equation**: `u` makes the action of an isotropic elastic body stationary if
and only if it is `C²` and `ρ ∂_t² u_i = (lam + mu) ∂_i (div u) + mu Δu_i + ρ b_i`. -/
theorem isStationary_iff_navierCauchy (hb : Continuous b) :
    IsStationary ρ (hookeEnergy lam mu) b u ↔
      ContDiff ℝ 2 u ∧ ∀ x i, ρ * partialDeriv 0 (partialDeriv 0 fun y => u y i) x
        = (lam + mu) * partialDeriv i.succ (spatialDiv u) x
          + mu * spatialLaplacian (fun y => u y i) x
          + ρ * b x i := by
  rw [isStationary_iff hb]
  refine and_congr_right fun hu => forall_congr' fun x => forall_congr' fun i => ?_
  rw [← tensorDivergence_stress hu]
  rfl

/-- The **Navier–Cauchy equation** `ρ ∂_t² u_i = (lam + mu) ∂_i (div u) + mu Δu_i + ρ b_i` for a
twice continuously differentiable displacement. -/
structure SolvesNavierCauchy (ρ lam mu : ℝ) (b u : VectorField) : Prop where
  contDiff : ContDiff ℝ 2 u
  /-- Mass times acceleration is the force, per volume, at every event. -/
  eq : ∀ x i, ρ * partialDeriv 0 (partialDeriv 0 fun y => u y i) x
    = (lam + mu) * partialDeriv i.succ (spatialDiv u) x
          + mu * spatialLaplacian (fun y => u y i) x
      + ρ * b x i

/-- The action is stationary at `u` if and only if `u` solves the Navier–Cauchy equation. -/
theorem isStationary_iff_solvesNavierCauchy (hb : Continuous b) :
    IsStationary ρ (hookeEnergy lam mu) b u ↔ SolvesNavierCauchy ρ lam mu b u := by
  rw [isStationary_iff_navierCauchy hb]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.contDiff, h.eq⟩⟩

/-- The equations of motion from the assumptions on the strain energy: there are Lamé
coefficients such that the energy is that of Hooke's law and the stationary displacements are the
solutions of the Navier–Cauchy equation. -/
theorem exists_isStationary_iff {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ} (hq : IsQuadraticEnergy W)
    (hr : IsRotationFree W) (hi : IsIsotropicEnergy W) (hb : Continuous b) :
    ∃ lam mu : ℝ, (∀ G, W G = hookeEnergy lam mu G) ∧ ∀ u : VectorField,
      IsStationary ρ W b u ↔
        ContDiff ℝ 2 u ∧ ∀ x i, ρ * partialDeriv 0 (partialDeriv 0 fun y => u y i) x
          = (lam + mu) * partialDeriv i.succ (spatialDiv u) x
          + mu * spatialLaplacian (fun y => u y i) x
            + ρ * b x i := by
  obtain ⟨lam, mu, h⟩ := exists_hookeEnergy hq hr hi
  refine ⟨lam, mu, h, fun u => ?_⟩
  rw [show W = hookeEnergy lam mu from funext h]
  exact isStationary_iff_navierCauchy hb

end PhysicsMath.Elasticity.Linear

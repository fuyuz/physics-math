module

public import PhysicsMath.ClassicalMechanics.RigidBodies.HeavyTop.Conservation
public import PhysicsMath.Mathematics.GlobalExistence

/-!
# The motions of the heavy top exist for all times

For a symmetric positive definite tensor of inertia the equations of Euler and Poisson have, for
every `Ω(0)` and `Γ(0)`, a solution for all times: the energy and `‖Γ‖` are conserved, so `Ω` stays
bounded. In particular the equations can be satisfied.

## Physical assumptions
- The equations `IsHeavyTop`, derived from Newton's laws in `HeavyTop/Equations.lean`.

## Main results
- `exists_isHeavyTop`

## References
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Springer, 2nd ed. 1989, §30
-/

@[expose] public section

open ContinuousLinearMap Set Filter Metric
open scoped InnerProductSpace Topology NNReal

namespace PhysicsMath.ClassicalMechanics.RigidBodies

open Mathematics

open Kepler

/-- A positive definite operator of `ℝ³` is bounded from below. -/
private theorem exists_coercive {I : Space →L[ℝ] Space} (hpos : ∀ a ≠ 0, 0 < ⟪a, I a⟫_ℝ) :
    ∃ c > 0, ∀ a : Space, c * ‖a‖ ^ 2 ≤ ⟪a, I a⟫_ℝ := by
  have hcont : Continuous fun a : Space => ⟪a, I a⟫_ℝ := continuous_id.inner I.continuous
  have hne : (sphere (0 : Space) 1).Nonempty := ⟨unitVec 0, by simp⟩
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Space) 1).exists_isMinOn hne hcont.continuousOn
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  refine ⟨_, hpos u hu0, fun a => ?_⟩
  by_cases ha : a = 0
  · simp [ha]
  have h := hmin (a := ‖a‖⁻¹ • a) (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm ha))
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  change ⟪u, I u⟫_ℝ ≤ ⟪‖a‖⁻¹ • a, I (‖a‖⁻¹ • a)⟫_ℝ at h
  rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h
  have h' := mul_le_mul_of_nonneg_right h (sq_nonneg ‖a‖)
  have e : ‖a‖⁻¹ * (‖a‖⁻¹ * ⟪a, I a⟫_ℝ) * ‖a‖ ^ 2 = ⟪a, I a⟫_ℝ := by field_simp
  rwa [e] at h'

/-- **The motions of the heavy top exist for all times** and for every initial state. -/
theorem exists_isHeavyTop {I : Space →L[ℝ] Space} (hI : (I : Space →ₗ[ℝ] Space).IsSymmetric)
    (hpos : ∀ a ≠ 0, 0 < ⟪a, I a⟫_ℝ) (d Ω₀ Γ₀ : Space) :
    ∃ Ω Γ : ℝ → Space, IsHeavyTop I d univ Ω Γ ∧ Ω 0 = Ω₀ ∧ Γ 0 = Γ₀ := by
  have hinj : Function.Injective (I : Space →ₗ[ℝ] Space) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra h
    have := hpos a h
    change I a = 0 at ha
    rw [ha, inner_zero_right] at this
    exact lt_irrefl 0 this
  set e := (LinearEquiv.ofInjectiveEndo (I : Space →ₗ[ℝ] Space) hinj).toContinuousLinearEquiv with
    he
  have hIe : ∀ a, I (e.symm a) = a := fun a => by
    have h : e (e.symm a) = a := e.apply_symm_apply a
    exact h
  obtain ⟨c, hc, hco⟩ := exists_coercive hpos
  set E₀ := topEnergy I d Ω₀ Γ₀ with hE₀
  set bound := max (max ‖Γ₀‖ ‖Ω₀‖) (√(2 * (E₀ + ‖d‖ * ‖Γ₀‖) / c)) with hbound
  set F : Space × Space → Space × Space := fun p =>
    (e.symm (crossL p.2 d - crossL p.1 (I p.1)), crossL p.2 p.1) with hF
  have hFsm : ContDiff ℝ 1 F := by
    have h1 : ContDiff ℝ 1 fun p : Space × Space => crossL p.2 d :=
      (crossL.contDiff.comp contDiff_snd).clm_apply contDiff_const
    have h2 : ContDiff ℝ 1 fun p : Space × Space => crossL p.1 (I p.1) :=
      (crossL.contDiff.comp contDiff_fst).clm_apply (I.contDiff.comp contDiff_fst)
    have h3 : ContDiff ℝ 1 fun p : Space × Space => crossL p.2 p.1 :=
      (crossL.contDiff.comp contDiff_snd).clm_apply contDiff_fst
    exact (e.symm.contDiff.comp (h1.sub h2)).prodMk h3
  have h₀ : ‖(Ω₀, Γ₀)‖ ≤ bound := by
    rw [Prod.norm_def]
    exact max_le ((le_max_right _ _).trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_left _ _))
  -- a solution of the first order system solves the equations of the top
  have hsol : ∀ (z : ℝ → Space × Space) (u : Set ℝ), (∀ t ∈ u, HasDerivAt z (F (z t)) t) →
      IsHeavyTop I d u (fun t => (z t).1) fun t => (z t).2 := by
    intro z u hz t ht
    have h := hz t ht
    refine ⟨_, h.fst, ?_, h.snd⟩
    change I (e.symm (cross (z t).2 d - cross (z t).1 (I (z t).1))) + _ = _
    rw [hIe, sub_add_cancel]
  -- the conserved quantities give the a priori bound
  obtain ⟨z, hz0, hz⟩ := exists_forall_hasDerivAt_of_apriori hFsm h₀
    fun z u huo hup h0 hz0 hz _ t ht => by
    have h := hsol z u hz
    have hΓ : ‖(z t).2‖ = ‖Γ₀‖ := by
      have := h.norm_vertical_eq huo hup ht h0
      rw [hz0] at this
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
    have hE := h.energy_eq hI huo hup ht h0
    rw [hz0, ← hE₀, topEnergy] at hE
    rw [Prod.norm_def]
    refine max_le ?_ (hΓ ▸ (le_max_left _ _).trans (le_max_left _ _))
    refine le_trans ?_ (le_max_right _ _)
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hc, mul_comm]
    have h1 := hco (z t).1
    have h2 := (neg_le_abs _).trans (abs_real_inner_le_norm d (z t).2)
    rw [hΓ] at h2
    linarith
  refine ⟨_, _, hsol z univ fun t _ => (hz t).1, ?_, ?_⟩
  · simp [hz0]
  · simp [hz0]

end PhysicsMath.ClassicalMechanics.RigidBodies

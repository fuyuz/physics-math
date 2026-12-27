module

public import PhysicsMath.Electromagnetism.Electrostatics.Poisson

/-!
# Uniqueness, Earnshaw's theorem and the empty cavity

Consequences of the maximum principle for the electrostatic potential.

## Physical assumptions
- Poisson's equation `-Δφ = ρ`, `Electrostatics/Static.lean`.
- For the cavity: the wall of a conductor is at a constant potential. This describes the
  conductor; the motion of the charges in it is not modelled.

## Main results
- `eqOn_of_poisson`: the potential is determined by the charge and its boundary values
- `eq_coulombSolution`: in all of space, it is determined by the charge and by vanishing at infinity
- `earnshaw`: in a charge-free region a point charge has no stable equilibrium, in the sense that
  its potential energy `qφ` has no strict local minimum
- `cavity`: an empty cavity in a conductor contains no field

## References
- J. D. Jackson, *Classical Electrodynamics*, §1.9
- E. M. Purcell, *Electricity and Magnetism*, §2.12, §3.2
-/

@[expose] public section

open Filter Set Metric PhysicsMath.Mathematics
open scoped Topology ContDiff

namespace PhysicsMath.Electromagnetism.Electrostatics

variable {ρ φ φ₁ φ₂ : Space → ℝ} {U : Set Space}

theorem isHarmonicOn_sub_of_poisson (hU : IsOpen U) (h₁ : ContDiffOn ℝ 2 φ₁ U)
    (h₂ : ContDiffOn ℝ 2 φ₂ U) (hP₁ : ∀ x ∈ U, -laplacian φ₁ x = ρ x)
    (hP₂ : ∀ x ∈ U, -laplacian φ₂ x = ρ x) : IsHarmonicOn (fun x => φ₁ x + (-1) * φ₂ x) U := by
  refine ⟨h₁.add (contDiffOn_const.mul h₂), fun x hx => ?_⟩
  rw [laplacian_add_const_mul (h₁.contDiffAt (hU.mem_nhds hx)) (h₂.contDiffAt (hU.mem_nhds hx))]
  linarith [hP₁ x hx, hP₂ x hx]

/-- **Uniqueness**: two solutions of Poisson's equation on a bounded region with the same values on
its boundary are equal. -/
theorem eqOn_of_poisson (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (h₁ : ContDiffOn ℝ 2 φ₁ U) (h₂ : ContDiffOn ℝ 2 φ₂ U)
    (hc₁ : ContinuousOn φ₁ (closure U)) (hc₂ : ContinuousOn φ₂ (closure U))
    (hP₁ : ∀ x ∈ U, -laplacian φ₁ x = ρ x) (hP₂ : ∀ x ∈ U, -laplacian φ₂ x = ρ x)
    (h : EqOn φ₁ φ₂ (frontier U)) : EqOn φ₁ φ₂ U := by
  intro x hx
  have := (isHarmonicOn_sub_of_poisson hU h₁ h₂ hP₁ hP₂).abs_le (M := 0) hU hb (by fun_prop)
    (fun y hy => by simp [h hy]) hx
  have := abs_nonpos_iff.1 this
  linarith

/-- **Uniqueness in all of space**: two solutions of Poisson's equation that both tend to zero at
infinity are equal. -/
theorem eq_of_poisson_of_tendsto (h₁ : ContDiff ℝ 2 φ₁) (h₂ : ContDiff ℝ 2 φ₂)
    (hP₁ : ∀ x, -laplacian φ₁ x = ρ x) (hP₂ : ∀ x, -laplacian φ₂ x = ρ x)
    (hl₁ : Tendsto φ₁ (cocompact Space) (𝓝 0)) (hl₂ : Tendsto φ₂ (cocompact Space) (𝓝 0)) :
    φ₁ = φ₂ := by
  have hh := isHarmonicOn_sub_of_poisson isOpen_univ h₁.contDiffOn h₂.contDiffOn
    (fun x _ => hP₁ x) (fun x _ => hP₂ x)
  have hc : Continuous fun x => φ₁ x + (-1) * φ₂ x :=
    h₁.continuous.add (continuous_const.mul h₂.continuous)
  have hlim : Tendsto (fun x => φ₁ x + (-1) * φ₂ x) (cocompact Space ⊓ 𝓟 univ) (𝓝 0) := by
    have h := hl₁.add (hl₂.const_mul (-1))
    rw [mul_zero, add_zero] at h
    exact h.mono_left inf_le_left
  funext x
  have := hh.eqOn_zero_of_tendsto isOpen_univ hc.continuousOn (by simp) hlim (mem_univ x)
  simp only [Pi.zero_apply] at this
  linarith

/-- The only solution of `-Δφ = ρ` in all of space that vanishes at infinity is the superposition
of Coulomb potentials. -/
theorem eq_coulombSolution (hρ : ContDiff ℝ 2 ρ) (hρs : HasCompactSupport ρ)
    (hφ : ContDiff ℝ 2 φ) (hP : ∀ x, -laplacian φ x = ρ x)
    (hl : Tendsto φ (cocompact Space) (𝓝 0)) : φ = newtonPotential ρ :=
  eq_of_poisson_of_tendsto hφ (contDiff_coulombSolution hρ hρs) hP
    (neg_laplacian_coulombSolution hρ hρs) hl (tendsto_coulombSolution hρ.continuous hρs)

/-- **Earnshaw's theorem**: in a charge-free region the potential energy `qφ` of a point charge has
no strict local minimum, so the charge has no stable equilibrium. -/
theorem earnshaw (hU : IsOpen U) (hφ : IsHarmonicOn φ U) (q : ℝ) {x : Space} (hx : x ∈ U) :
    ¬∀ᶠ y in 𝓝[≠] x, q * φ x < q * φ y := by
  intro h
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (hU.mem_nhds hx) h)
  have hsub : closedBall x ε ⊆ U := fun y hy => (hball hy).1
  have hw : IsHarmonicOn (fun y => 0 + (-q) * φ y) U :=
    IsHarmonicOn.add_const_mul ⟨contDiffOn_const, fun y _ => laplacian_const 0 y⟩ hφ hU (-q)
  have hc : ContinuousOn (fun y => 0 + (-q) * φ y) (closedBall x ε) :=
    hw.contDiffOn.continuousOn.mono hsub
  have hne : (sphere x ε).Nonempty := NormedSpace.sphere_nonempty.2 hε.le
  obtain ⟨z, hz, hmax⟩ := (isCompact_sphere x ε).exists_isMaxOn hne
    (hc.mono sphere_subset_closedBall)
  have hzx : z ≠ x := ne_of_mem_sphere hz hε.ne'
  have hlt : q * φ x < q * φ z := (hball (sphere_subset_closedBall hz)).2 hzx
  have hle := le_of_forall_frontier_le (u := fun y => 0 + (-q) * φ y) (U := ball x ε)
    (M := 0 + (-q) * φ z) isOpen_ball isBounded_ball
    (hc.mono closure_ball_subset_closedBall)
    (hw.contDiffOn.mono (ball_subset_closedBall.trans hsub))
    (fun y hy => (hw.laplacian_eq_zero y (hsub (ball_subset_closedBall hy))).ge)
    (fun y hy => hmax (frontier_ball_subset_sphere hy)) (mem_ball_self hε)
  linarith

/-- **An empty cavity in a conductor**: if there is no charge in a bounded region whose boundary is
at a constant potential `V`, the potential is `V` inside and the electric field vanishes. -/
theorem cavity (hU : IsOpen U) (hb : Bornology.IsBounded U) (hφ : IsHarmonicOn φ U)
    (hc : ContinuousOn φ (closure U)) {V : ℝ} (hV : ∀ x ∈ frontier U, φ x = V) :
    ∀ x ∈ U, φ x = V ∧ negGrad φ x = 0 := by
  have h : EqOn φ (fun _ => V) U :=
    hφ.eqOn_of_eqOn_frontier ⟨contDiffOn_const, fun y _ => laplacian_const V y⟩ hU hb hc
      continuousOn_const hV
  refine fun x hx => ⟨h hx, ?_⟩
  funext i
  have he : φ =ᶠ[𝓝 x] fun _ => V := h.eventuallyEq_of_mem (hU.mem_nhds hx)
  simp [negGrad, partialDeriv_congr_of_eventuallyEq he]

end PhysicsMath.Electromagnetism.Electrostatics

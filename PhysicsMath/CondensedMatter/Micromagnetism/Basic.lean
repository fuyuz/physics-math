module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PhysicsMath.Mathematics.CrossProductCalculus

/-!
# The equation of Landau, Lifshitz and Gilbert for one magnetic moment

A magnet with the magnetization `M m`, `|m| = 1`, that is so small that `m` is the same everywhere.
In an effective field `B` it moves by

  `ṁ = -γ m × B + α m × ṁ`

(Gilbert's form of the equation of Landau, Lifshitz and Gilbert). A further torque `τ` may be added
on the right, for instance the torque of a current of spins.

## Physical assumptions
The equation of motion (`GilbertAt`) is an input that describes the model; it is not derived from a
microscopic theory. `γ` is the gyromagnetic ratio and `α` the damping.

Not covered: that solutions exist for a general field (they are constructed where explicit formulas
exist), a change of the length of the magnetization, and noise (see `ThermalReversal.lean`).

## Main definitions
- `GilbertAt γ α m B τ v`: the equation at one instant, with the velocity `v`
- `IsMomentSolution γ α B τ m`: a solution at all times
- `momentField M V m`: the effective field `-(1/M) ∂V/∂m` of an energy `V`

## Main results
- `gilbertAt_iff_landauLifshitz`: Gilbert's form is equivalent to the form of Landau and Lifshitz
- `IsMomentSolution.dotProduct_self_eq`: the length of `m` is conserved
- `IsMomentSolution.hasDerivAt_energy`: `dV/dt = -(αM/γ) |ṁ|² ≤ 0`

## References
- L. Landau, E. Lifshitz, *On the theory of the dispersion of magnetic permeability in
  ferromagnetic bodies*, Phys. Z. Sowjetunion **8**, 153 (1935)
- T. L. Gilbert, *A Phenomenological Theory of Damping in Ferromagnetic Materials*,
  IEEE Trans. Magn. **40**, 3443 (2004)
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics

namespace PhysicsMath.CondensedMatter.Micromagnetism

/-- The **equation of Landau, Lifshitz and Gilbert** in Gilbert's form, at one instant:
`v = -γ m × B + α m × v + τ`, where `v` is the velocity of the magnetization direction `m`, `B` the
effective field and `τ` a further torque. -/
def GilbertAt (γ α : ℝ) (m B τ v : Fin 3 → ℝ) : Prop :=
  v = -γ • (m ⨯₃ B) + α • (m ⨯₃ v) + τ

variable {γ α : ℝ} {m B τ v : Fin 3 → ℝ}

theorem GilbertAt.dotProduct_eq_zero (h : GilbertAt γ α m B τ v) (hτ : m ⬝ᵥ τ = 0) :
    m ⬝ᵥ v = 0 := by
  rw [h]
  simp only [dotProduct_add, dotProduct_smul, dot_self_cross, smul_zero, hτ, add_zero]

/-- **Gilbert's form is equivalent to the form of Landau and Lifshitz** for a unit vector `m`:
`(1 + α²) v = F + α m × F` with `F = -γ m × B + τ`. -/
theorem gilbertAt_iff_resolved (hm : m ⬝ᵥ m = 1) (hτ : m ⬝ᵥ τ = 0) :
    GilbertAt γ α m B τ v ↔ (1 + α ^ 2) • v
      = (-γ • (m ⨯₃ B) + τ) + α • (m ⨯₃ (-γ • (m ⨯₃ B) + τ)) := by
  have hF : m ⬝ᵥ (-γ • (m ⨯₃ B) + τ) = 0 := by
    rw [dotProduct_add, dotProduct_smul, dot_self_cross, smul_zero, hτ, add_zero]
  rw [← eq_add_smul_cross_iff hm hF, GilbertAt, add_right_comm]

/-- **Landau's and Lifshitz's form**, without a further torque:
`(1 + α²) v = -γ m × B - αγ m × (m × B)`. -/
theorem gilbertAt_iff_landauLifshitz (hm : m ⬝ᵥ m = 1) :
    GilbertAt γ α m B 0 v ↔
      (1 + α ^ 2) • v = -γ • (m ⨯₃ B) - (α * γ) • (m ⨯₃ (m ⨯₃ B)) := by
  rw [gilbertAt_iff_resolved hm (dotProduct_zero _), add_zero, map_smul, smul_smul]
  simp only [mul_neg, neg_smul, ← sub_eq_add_neg]

/-- A **solution** of the equation of motion of one moment at all times, in a field `B` and with a
torque `τ` that depend on the direction of the magnetization. -/
def IsMomentSolution (γ α : ℝ) (B τ : (Fin 3 → ℝ) → Fin 3 → ℝ) (m : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t, ∃ v, HasDerivAt m v t ∧ GilbertAt γ α (m t) (B (m t)) (τ (m t)) v

variable {Bf τf : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ}

theorem IsMomentSolution.continuous (h : IsMomentSolution γ α Bf τf x) : Continuous x :=
  continuous_iff_continuousAt.2 fun t => (h t).choose_spec.1.continuousAt

/-- **The length of the magnetization is conserved**, if the torque does not change it. -/
theorem IsMomentSolution.dotProduct_self_eq (h : IsMomentSolution γ α Bf τf x)
    (hτ : ∀ m, m ⬝ᵥ τf m = 0) (t s : ℝ) : x t ⬝ᵥ x t = x s ⬝ᵥ x s := by
  have hd : ∀ t, HasDerivAt (fun t => x t ⬝ᵥ x t) 0 t := fun t => by
    obtain ⟨v, hv, hg⟩ := h t
    refine (hv.dotProduct_fin hv).congr_deriv ?_
    rw [dotProduct_comm v, hg.dotProduct_eq_zero (hτ _), add_zero]
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t s

/-- The **effective field** `B = -(1/M) ∂V/∂m` of a moment of magnitude `M` with the energy `V`. -/
noncomputable def momentField (M : ℝ) (V : (Fin 3 → ℝ) → ℝ) (m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => -partialDeriv i V m / M

/-- The derivative of the energy in the direction `v` is `-M B · v`. -/
theorem fderiv_eq_neg_momentField {M : ℝ} (hM : M ≠ 0) (V : (Fin 3 → ℝ) → ℝ)
    (m v : Fin 3 → ℝ) : fderiv ℝ V m v = -(M * (momentField M V m ⬝ᵥ v)) := by
  rw [fderiv_apply_eq_sum, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, momentField]
  field_simp

/-- In Gilbert's equation without further torque the field does the work `B · v = α |v|² / γ`. -/
theorem GilbertAt.field_dotProduct (h : GilbertAt γ α m B 0 v) (hm : m ⬝ᵥ m = 1) :
    γ * (B ⬝ᵥ v) = α * (v ⬝ᵥ v) := by
  have hmv := h.dotProduct_eq_zero (dotProduct_zero _)
  have h1 : (m ⨯₃ v) ⬝ᵥ v = 0 := by rw [dotProduct_comm, dot_cross_self]
  have h2 : (m ⨯₃ B) ⬝ᵥ (m ⨯₃ v) = B ⬝ᵥ v := by
    rw [cross_dot_cross, hm, hmv, zero_mul, sub_zero, one_mul]
  have h3 : (m ⨯₃ v) ⬝ᵥ (m ⨯₃ v) = v ⬝ᵥ v := cross_dot_cross_of_orthogonal hm hmv v
  have h4 := congrArg (· ⬝ᵥ (m ⨯₃ v)) h
  simp only [add_zero, add_dotProduct, smul_dotProduct, smul_eq_mul, h2, h3] at h4
  rw [dotProduct_comm v, h1] at h4
  linear_combination h4

/-- **The energy decreases**: `dV/dt = -(αM/γ) |ṁ|²` for a moment in its own effective field. -/
theorem IsMomentSolution.hasDerivAt_energy {M : ℝ} {V : (Fin 3 → ℝ) → ℝ}
    (hM : M ≠ 0) (hγ : γ ≠ 0) (hV : Differentiable ℝ V)
    (h : IsMomentSolution γ α (momentField M V) 0 x) (h1 : x 0 ⬝ᵥ x 0 = 1) (t : ℝ) :
    HasDerivAt (fun t => V (x t)) (-(α * M / γ) * (deriv x t ⬝ᵥ deriv x t)) t := by
  obtain ⟨v, hv, hg⟩ := h t
  have hm : x t ⬝ᵥ x t = 1 :=
    (h.dotProduct_self_eq (fun _ => dotProduct_zero _) t 0).trans h1
  refine ((hV (x t)).hasFDerivAt.comp_hasDerivAt t hv).congr_deriv ?_
  rw [hv.deriv, fderiv_eq_neg_momentField hM]
  have h2 := hg.field_dotProduct hm
  field_simp
  linear_combination -h2

/-- The energy of a damped moment never increases. -/
theorem IsMomentSolution.antitone_energy {M : ℝ} {V : (Fin 3 → ℝ) → ℝ} (hM : 0 < M) (hγ : 0 < γ)
    (hα : 0 ≤ α) (hV : Differentiable ℝ V)
    (h : IsMomentSolution γ α (momentField M V) 0 x) (h1 : x 0 ⬝ᵥ x 0 = 1) :
    Antitone fun t => V (x t) := by
  have hd := h.hasDerivAt_energy hM.ne' hγ.ne' hV h1
  refine antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt) fun t => ?_
  rw [(hd t).deriv, neg_mul]
  have : 0 ≤ deriv x t ⬝ᵥ deriv x t := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact neg_nonpos.2 (by positivity)

/-- With damping the energy is stationary **only at rest**. -/
theorem IsMomentSolution.deriv_energy_eq_zero_iff {M : ℝ} {V : (Fin 3 → ℝ) → ℝ} (hM : M ≠ 0)
    (hγ : γ ≠ 0) (hα : α ≠ 0) (hV : Differentiable ℝ V)
    (h : IsMomentSolution γ α (momentField M V) 0 x) (h1 : x 0 ⬝ᵥ x 0 = 1) (t : ℝ) :
    deriv (fun t => V (x t)) t = 0 ↔ deriv x t = 0 := by
  rw [(h.hasDerivAt_energy hM hγ hV h1 t).deriv, mul_eq_zero, dotProduct_self_eq_zero]
  simp [hα, hM, hγ]

end PhysicsMath.CondensedMatter.Micromagnetism

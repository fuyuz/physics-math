module

public import PhysicsMath.ContinuumMechanics.Foundations.MassMomentum

/-!
# Angular momentum and the symmetry of the stress

## Physical assumptions
- Balance of momentum (`IsMomentumBalanced`) and of angular momentum (`IsAngularMomentumBalanced`).

## Main results
- `isAngularMomentumBalanced_iff_isSymm`: given the balance of momentum, the balance of
  angular momentum holds if and only if the stress is symmetric

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §2
- M. E. Gurtin, *An Introduction to Continuum Mechanics*, Ch. V
-/

@[expose] public section

open PhysicsMath.Mathematics

namespace PhysicsMath.ContinuumMechanics

variable {ρ : ScalarField} {v b : VectorField} {σ : TensorField}

/-- The coordinate `x_i` of the position is smooth. -/
theorem contDiff_position (i : Fin 3) : ContDiff ℝ 1 fun x : Event => x i.succ :=
  contDiff_pi.1 (contDiff_id (E := Event)) i.succ

/-- The balance equation of the moment `x_i P_j - x_j P_i` of a density `P` with flux `F`: the
moments of the balance equations of `P`, plus the antisymmetric part `F_ji - F_ij` of the flux. -/
theorem moment_identity {P : VectorField} {F : Event → Fin 3 → Fin 3 → ℝ} (hP : ContDiff ℝ 1 P)
    (hF : ∀ i j, ContDiff ℝ 1 fun x => F x i j) (i j : Fin 3) (x : Event) :
    partialDeriv 0 (fun y => y i.succ * P y j - y j.succ * P y i) x
        + spatialDiv (fun y k => y i.succ * F y j k - y j.succ * F y i k) x
      = x i.succ * (partialDeriv 0 (fun y => P y j) x + spatialDiv (fun y k => F y j k) x)
        - x j.succ * (partialDeriv 0 (fun y => P y i) x + spatialDiv (fun y k => F y i k) x)
        + (F x j i - F x i j) := by
  have dX : ∀ k : Fin 3, DifferentiableAt ℝ (fun y : Event => y k.succ) x := fun k =>
    (contDiff_position k).differentiable one_ne_zero x
  have dP : ∀ k, DifferentiableAt ℝ (fun y => P y k) x := fun k =>
    (contDiff_pi.1 hP k).differentiable one_ne_zero x
  have dF : ∀ k l, DifferentiableAt ℝ (fun y => F y k l) x := fun k l =>
    (hF k l).differentiable one_ne_zero x
  -- the product rule for one of the two terms of a moment
  have rule : ∀ (μ : Fin 4) (k : Fin 3) (f : ScalarField), DifferentiableAt ℝ f x →
      partialDeriv μ (fun y => y k.succ * f y) x
        = (Pi.single μ 1 : Event) k.succ * f x + x k.succ * partialDeriv μ f x := by
    intro μ k f hf
    rw [partialDeriv_mul (dX k) hf, partialDeriv_coord]
  have time : ∀ k : Fin 3, (Pi.single 0 1 : Event) k.succ = 0 := fun k =>
    Pi.single_eq_of_ne k.succ_ne_zero 1
  have space : ∀ (k : Fin 3) (f : Fin 3 → ℝ),
      ∑ l : Fin 3, (Pi.single l.succ 1 : Event) k.succ * f l = f k := by
    intro k f
    simp [Pi.single_apply]
  have hdiv : spatialDiv (fun y k => y i.succ * F y j k - y j.succ * F y i k) x
      = (F x j i - F x i j) + (x i.succ * spatialDiv (fun y k => F y j k) x
        - x j.succ * spatialDiv (fun y k => F y i k) x) := by
    simp only [spatialDiv]
    rw [Finset.mul_sum, Finset.mul_sum, ← space i fun l => F x j l, ← space j fun l => F x i l,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [partialDeriv_sub ((dX i).fun_mul (dF j l)) ((dX j).fun_mul (dF i l)),
      rule _ _ _ (dF j l), rule _ _ _ (dF i l)]
    ring
  rw [hdiv, partialDeriv_sub ((dX i).fun_mul (dP j)) ((dX j).fun_mul (dP i)),
    rule _ _ _ (dP j), rule _ _ _ (dP i), time, time]
  ring

/-- **The balance of angular momentum is the symmetry of the stress**: for continuously
differentiable fields with a continuous body force that satisfy the balance of momentum, angular
momentum is balanced if and only if `σ_ij = σ_ji` at every event. Conservation of mass is not
needed: the flux of momentum by the flow of matter is symmetric by itself. -/
theorem isAngularMomentumBalanced_iff_isSymm (hρ : ContDiff ℝ 1 ρ) (hv : ContDiff ℝ 1 v)
    (hσ : ∀ i j, ContDiff ℝ 1 fun x => σ x i j) (hb : Continuous b)
    (hmom : IsMomentumBalanced ρ v σ b) :
    IsAngularMomentumBalanced ρ v σ b ↔ ∀ x, (σ x).IsSymm := by
  have hP : ContDiff ℝ 1 fun x j => ρ x * v x j := contDiff_massFlux hρ hv
  have hF : ∀ i j : Fin 3, ContDiff ℝ 1 fun x => ρ x * v x i * v x j - σ x i j := fun i =>
    contDiff_pi.1 (contDiff_momentumFlux hρ hv hσ i)
  have hsource : ∀ k, Continuous fun x => ρ x * b x k := fun k =>
    hρ.continuous.mul ((continuous_apply k).comp hb)
  have heq : ∀ (k : Fin 3) (x : Event), partialDeriv 0 (fun y => ρ y * v y k) x
      + spatialDiv (fun y l => ρ y * v y k * v y l - σ y k l) x = ρ x * b x k := fun k =>
    (isBalanced_iff (contDiff_pi.1 hP k) (contDiff_momentumFlux hρ hv hσ k) (hsource k)).1 (hmom k)
  have hbal : ∀ i j : Fin 3, IsBalanced
      (fun x => x i.succ * (ρ x * v x j) - x j.succ * (ρ x * v x i))
      (fun x k => x i.succ * (ρ x * v x j * v x k - σ x j k)
        - x j.succ * (ρ x * v x i * v x k - σ x i k))
      (fun x => x i.succ * (ρ x * b x j) - x j.succ * (ρ x * b x i))
      ↔ ∀ x, σ x i j = σ x j i := by
    intro i j
    rw [isBalanced_iff
      (s := fun x => x i.succ * (ρ x * b x j) - x j.succ * (ρ x * b x i))
      (((contDiff_position i).mul (contDiff_pi.1 hP j)).sub
        ((contDiff_position j).mul (contDiff_pi.1 hP i)))
      (contDiff_pi.2 fun k =>
        ((contDiff_position i).mul (hF j k)).sub ((contDiff_position j).mul (hF i k)))
      (((contDiff_position i).continuous.mul (hsource j)).sub
        ((contDiff_position j).continuous.mul (hsource i)))]
    refine forall_congr' fun x => ?_
    rw [moment_identity (P := fun y k => ρ y * v y k)
      (F := fun y k l => ρ y * v y k * v y l - σ y k l) hP hF]
    simp only [heq]
    have hflux : ρ x * v x j * v x i - σ x j i - (ρ x * v x i * v x j - σ x i j)
        = σ x i j - σ x j i := by ring
    rw [hflux, add_eq_left, sub_eq_zero]
  exact ⟨fun h x => Matrix.IsSymm.ext fun i j => (hbal j i).1 (h j i) x,
    fun h i j => (hbal i j).2 fun x => (h x).apply j i⟩

end PhysicsMath.ContinuumMechanics

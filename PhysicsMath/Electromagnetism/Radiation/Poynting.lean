module

public import PhysicsMath.Electromagnetism.Maxwell.ThreeVector

/-!
# Poynting's theorem

For every solution of Maxwell's equations the energy density `u = (|E|² + |B|²)/2` and the
energy flux `S = E × B` satisfy the local balance `∂_t u + ∇ · S = -j · E`: energy leaves a
region through its boundary or as work done on the charges.

## Physical assumptions
- The field equations `SolvesMaxwell`, which follow from stationary action.

## Main definitions
- `energyDensity`, `poyntingVector`

## Main results
- `poynting`: Poynting's theorem

## References
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., §6.7
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Radiation

/-- The energy density `u = (|E|² + |B|²)/2` of the field. -/
noncomputable def energyDensity (A : Potential) (x : FourVector) : ℝ :=
  (∑ i, electricField A x i ^ 2 + ∑ i, magneticField A x i ^ 2) / 2

/-- The Poynting vector `S = E × B`, the energy flux of the field. -/
noncomputable def poyntingVector (A : Potential) (x : FourVector) : Fin 3 → ℝ :=
  ![electricField A x 1 * magneticField A x 2 - electricField A x 2 * magneticField A x 1,
    electricField A x 2 * magneticField A x 0 - electricField A x 0 * magneticField A x 2,
    electricField A x 0 * magneticField A x 1 - electricField A x 1 * magneticField A x 0]

variable {A : Potential} {J : Current}

theorem contDiff_electricField {n : ℕ∞ω} (hA : ContDiff ℝ (n + 1) A) (i : Fin 3) :
    ContDiff ℝ n fun x => electricField A x i :=
  contDiff_fieldStrength hA _ _

theorem contDiff_magneticField {n : ℕ∞ω} (hA : ContDiff ℝ (n + 1) A) (i : Fin 3) :
    ContDiff ℝ n fun x => magneticField A x i := by
  fin_cases i <;> exact contDiff_fieldStrength hA _ _

theorem contDiff_energyDensity (hA : ContDiff ℝ 2 A) : ContDiff ℝ 1 (energyDensity A) :=
  ((ContDiff.sum fun i _ => (contDiff_electricField (n := 1) hA i).pow 2).add
    (ContDiff.sum fun i _ => (contDiff_magneticField (n := 1) hA i).pow 2)).div_const _

theorem contDiff_poyntingVector (hA : ContDiff ℝ 2 A) (i : Fin 3) :
    ContDiff ℝ 1 fun x => poyntingVector A x i := by
  have hE := fun i => contDiff_electricField (n := 1) hA i
  have hB := fun i => contDiff_magneticField (n := 1) hA i
  fin_cases i <;> exact ((hE _).mul (hB _)).sub ((hE _).mul (hB _))

/-- **Poynting's theorem** `∂_t u + ∇ · (E × B) = -j · E`. -/
theorem poynting (h : SolvesMaxwell J A) (x : FourVector) :
    partialDeriv 0 (energyDensity A) x + spatialDiv (poyntingVector A) x
      = -∑ i, currentDensity J x i * electricField A x i := by
  have hE : ∀ i, DifferentiableAt ℝ (fun y => electricField A y i) x := fun i =>
    (contDiff_electricField (n := 1) h.contDiff i).differentiable one_ne_zero x
  have hB : ∀ i, DifferentiableAt ℝ (fun y => magneticField A y i) x := fun i =>
    (contDiff_magneticField (n := 1) h.contDiff i).differentiable one_ne_zero x
  have hmul : ∀ (μ : Fin 4) (f g : FourVector → ℝ), DifferentiableAt ℝ f x →
      DifferentiableAt ℝ g x → partialDeriv μ (fun y => f y * g y) x
        = f x * partialDeriv μ g x + g x * partialDeriv μ f x := by
    intro μ f g hf hg
    simp only [partialDeriv, fderiv_fun_mul hf hg, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have hsq : ∀ f : FourVector → ℝ, DifferentiableAt ℝ f x →
      DifferentiableAt ℝ (fun y => f y ^ 2) x ∧
      partialDeriv 0 (fun y => f y ^ 2) x = 2 * f x * partialDeriv 0 f x := by
    intro f hf
    refine ⟨hf.pow 2, ?_⟩
    have h1 : (fun y => f y ^ 2) = fun y => f y * f y := funext fun y => sq (f y)
    rw [h1, hmul 0 f f hf hf]
    ring
  have hu : partialDeriv 0 (energyDensity A) x
      = ∑ i, electricField A x i * partialDeriv 0 (fun y => electricField A y i) x
        + ∑ i, magneticField A x i * partialDeriv 0 (fun y => magneticField A y i) x := by
    have h1 : energyDensity A = fun y => (1 / 2 : ℝ)
        * (∑ i, electricField A y i ^ 2 + ∑ i, magneticField A y i ^ 2) := by
      funext y
      rw [energyDensity]
      ring
    have hsE := fun i => (hsq _ (hE i)).1
    have hsB := fun i => (hsq _ (hB i)).1
    have dE : DifferentiableAt ℝ (fun y => ∑ i, electricField A y i ^ 2) x :=
      DifferentiableAt.fun_sum fun i _ => hsE i
    have dB : DifferentiableAt ℝ (fun y => ∑ i, magneticField A y i ^ 2) x :=
      DifferentiableAt.fun_sum fun i _ => hsB i
    rw [h1, partialDeriv_const_mul _ (dE.fun_add dB), partialDeriv_add dE dB,
      partialDeriv_sum fun i _ => hsE i, partialDeriv_sum fun i _ => hsB i]
    simp only [(hsq _ (hE _)).2, (hsq _ (hB _)).2, Fin.sum_univ_three]
    ring
  have hS : ∀ (μ : Fin 4) (a b c d : Fin 3),
      partialDeriv μ (fun y => electricField A y a * magneticField A y b
          - electricField A y c * magneticField A y d) x
        = electricField A x a * partialDeriv μ (fun y => magneticField A y b) x
          + magneticField A x b * partialDeriv μ (fun y => electricField A y a) x
          - (electricField A x c * partialDeriv μ (fun y => magneticField A y d) x
            + magneticField A x d * partialDeriv μ (fun y => electricField A y c) x) := by
    intro μ a b c d
    rw [partialDeriv_sub ((hE a).fun_mul (hB b)) ((hE c).fun_mul (hB d)),
      hmul μ _ _ (hE a) (hB b), hmul μ _ _ (hE c) (hB d)]
  have amp := h.ampere x
  have far := faraday h.contDiff x
  have a0 := amp 0
  have a1 := amp 1
  have a2 := amp 2
  have f0 := far 0
  have f1 := far 1
  have f2 := far 2
  simp only [spatialCurl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at a0 a1 a2 f0 f1 f2
  have s1 : (1 : Fin 3).succ = 2 := rfl
  have s2 : (2 : Fin 3).succ = 3 := rfl
  have hdiv : spatialDiv (poyntingVector A) x
      = partialDeriv 1 (fun y => poyntingVector A y 0) x
        + partialDeriv 2 (fun y => poyntingVector A y 1) x
        + partialDeriv 3 (fun y => poyntingVector A y 2) x := by
    rw [spatialDiv, Fin.sum_univ_three, Fin.succ_zero_eq_one, s1, s2]
  have p0 : (fun y => poyntingVector A y 0) = fun y => electricField A y 1 * magneticField A y 2
      - electricField A y 2 * magneticField A y 1 := rfl
  have p1 : (fun y => poyntingVector A y 1) = fun y => electricField A y 2 * magneticField A y 0
      - electricField A y 0 * magneticField A y 2 := rfl
  have p2 : (fun y => poyntingVector A y 2) = fun y => electricField A y 0 * magneticField A y 1
      - electricField A y 1 * magneticField A y 0 := rfl
  rw [hu, hdiv, p0, p1, p2, hS, hS, hS]
  simp only [Fin.sum_univ_three]
  linear_combination (-electricField A x 0) * a0 - electricField A x 1 * a1
    - electricField A x 2 * a2 + magneticField A x 0 * f0 + magneticField A x 1 * f1
    + magneticField A x 2 * f2

end PhysicsMath.Electromagnetism.Radiation

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Many particles in a linear interferometer

A linear interferometer acts on each of `N` particles by the same matrix `U` on the `m` modes. The
amplitude from one particle in each of the input modes `s` to one in each of the output modes `t`
is the permanent of the matrix `U (t i) (s j)` for bosons and its determinant for fermions.

## Physical input
The matrix `U` is an input that describes the interferometer. The states of `N` identical
particles are symmetric (bosons) or antisymmetric (fermions) amplitudes `A x` over the
configurations `x : Fin N → Fin m`. No new postulate.

## Main definitions
- `occupationAmplitude χ s`: one particle in each mode `s i`, with the symmetry given by `χ`
- `throughNetwork U A`: the amplitude after the interferometer
- `transitionAmplitude χ U s t`

## Main results
- `transitionAmplitude_bosons`: the permanent
- `transitionAmplitude_fermions`: the determinant

The states are normalized if the modes `s i` are different from each other, as are the `t i`; the
formulas are stated for all `s` and `t`.

## Not covered
Several particles in one mode, where the states need another normalization. The computational
hardness of permanents.
-/

@[expose] public section

open Matrix Equiv
open scoped ComplexConjugate

namespace PhysicsMath.Optics.QuantumOptics

variable {N m : ℕ} (χ : Perm (Fin N) →* ℂ)

/-- One particle in each of the modes `s i`: the sum of the permutations of the configuration `s`,
weighted with the symmetry character `χ` (`1` for bosons, the sign for fermions). -/
noncomputable def occupationAmplitude (s : Fin N → Fin m) (x : Fin N → Fin m) : ℂ :=
  ((Real.sqrt N.factorial : ℂ))⁻¹ * ∑ σ : Perm (Fin N), χ σ * if x = s ∘ σ then 1 else 0

/-- The amplitude after the interferometer `U`, which acts on each particle. -/
def throughNetwork (U : Matrix (Fin m) (Fin m) ℂ) (A : (Fin N → Fin m) → ℂ)
    (y : Fin N → Fin m) : ℂ :=
  ∑ x : Fin N → Fin m, (∏ i, U (y i) (x i)) * A x

/-- The transition amplitude from one particle in each mode `s i` to one in each mode `t i`. -/
noncomputable def transitionAmplitude (U : Matrix (Fin m) (Fin m) ℂ) (s t : Fin N → Fin m) : ℂ :=
  ∑ y : Fin N → Fin m,
    conj (occupationAmplitude χ t y) * throughNetwork U (occupationAmplitude χ s) y

private theorem throughNetwork_occupation (U : Matrix (Fin m) (Fin m) ℂ) (s y : Fin N → Fin m) :
    throughNetwork U (occupationAmplitude χ s) y
      = ((Real.sqrt N.factorial : ℂ))⁻¹ * ∑ σ, χ σ * ∏ i, U (y i) (s (σ i)) := by
  simp only [throughNetwork, occupationAmplitude, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (s ∘ σ)]
  · rw [ite_eq_left rfl]
    simp only [Function.comp_apply]
    ring
  · intro x _ hx
    rw [ite_eq_right hx, mul_zero, mul_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The transition amplitude for a symmetry character with `χ² = 1` and real values. -/
theorem transitionAmplitude_eq (hreal : ∀ σ, conj (χ σ) = χ σ) (hsq : ∀ σ, χ σ * χ σ = 1)
    (U : Matrix (Fin m) (Fin m) ℂ) (s t : Fin N → Fin m) :
    transitionAmplitude χ U s t = ∑ ρ : Perm (Fin N), χ ρ * ∏ j, U (t j) (s (ρ j)) := by
  set c : ℂ := ((Real.sqrt N.factorial : ℂ))⁻¹ with hc
  have hc2 : c * c * (N.factorial : ℂ) = 1 := by
    have h : (Real.sqrt N.factorial : ℂ) * Real.sqrt N.factorial = N.factorial := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    rw [hc, ← mul_inv, h, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr N.factorial_ne_zero)]
  have hperm : ∀ τ : Perm (Fin N), ∑ σ, χ σ * ∏ i, U (t (τ i)) (s (σ i))
      = χ τ * ∑ ρ, χ ρ * ∏ j, U (t j) (s (ρ j)) := by
    intro τ
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun ρ => ?_).symm
    rw [Equiv.coe_mulRight, map_mul,
      ← Equiv.prod_comp τ fun j => U (t j) (s (ρ j))]
    simp only [Perm.mul_apply]
    ring
  have hstep : transitionAmplitude χ U s t
      = c * c * ∑ τ : Perm (Fin N), χ τ * ∑ σ, χ σ * ∏ i, U (t (τ i)) (s (σ i)) := by
    have h : ∀ y, conj (occupationAmplitude χ t y)
        = c * ∑ τ : Perm (Fin N), χ τ * if y = t ∘ τ then 1 else 0 := by
      intro y
      rw [occupationAmplitude, map_mul, map_inv₀, Complex.conj_ofReal, map_sum, ← hc]
      congr 1
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [map_mul, hreal, apply_ite conj, map_one, map_zero]
    have hy : ∀ y : Fin N → Fin m,
        conj (occupationAmplitude χ t y) * throughNetwork U (occupationAmplitude χ s) y
          = ∑ τ : Perm (Fin N), if y = t ∘ τ then
              c * c * (χ τ * ∑ σ, χ σ * ∏ i, U (y i) (s (σ i))) else 0 := by
      intro y
      rw [h, throughNetwork_occupation, ← hc, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs <;> ring
    simp only [transitionAmplitude, hy]
    rw [Finset.sum_comm, Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Function.comp_apply]
  simp only [hstep, hperm, ← mul_assoc, hsq, one_mul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, hc2, one_mul]

/-- **Bosons**: the amplitude is the permanent of the submatrix of `U` with the rows `t` and the
columns `s`. -/
theorem transitionAmplitude_bosons (U : Matrix (Fin m) (Fin m) ℂ) (s t : Fin N → Fin m) :
    transitionAmplitude 1 U s t = (U.submatrix t s).permanent := by
  rw [transitionAmplitude_eq 1 (fun σ => by simp) (fun σ => by simp),
    ← Matrix.permanent_transpose]
  simp [Matrix.permanent]

/-- The sign of a permutation as a complex character. -/
def signCharacter : Perm (Fin N) →* ℂ :=
  ((Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)).comp Perm.sign

/-- **Fermions**: the amplitude is the determinant. -/
theorem transitionAmplitude_fermions (U : Matrix (Fin m) (Fin m) ℂ) (s t : Fin N → Fin m) :
    transitionAmplitude signCharacter U s t = (U.submatrix t s).det := by
  have h : ∀ σ : Perm (Fin N), signCharacter σ = ((Perm.sign σ : ℤ) : ℂ) := fun σ => by
    simp [signCharacter]
  rw [transitionAmplitude_eq signCharacter (fun σ => by rw [h, map_intCast])
    (fun σ => by
      rw [h, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]),
    ← Matrix.det_transpose, Matrix.det_apply']
  simp only [h]
  rfl

end PhysicsMath.Optics.QuantumOptics

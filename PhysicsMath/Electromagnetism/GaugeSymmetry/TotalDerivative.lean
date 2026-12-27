module

public import PhysicsMath.Electromagnetism.GaugeSymmetry.Invariants
public import PhysicsMath.Electromagnetism.GaugeSymmetry.PotentialField
public import PhysicsMath.Electromagnetism.Maxwell.StationaryAction

/-!
# `ε^μνρσ F_μν F_ρσ` is a total derivative

For a `C²` potential `A`,
`ε^μνρσ F_μν F_ρσ = 4 ∂_μ (ε^μνρσ A_ν ∂_ρ A_σ)`.
Hence adding a compactly supported variation to `A` does not change the integral of
`ε^μνρσ F_μν F_ρσ`, so this term does not contribute to the field equations. No physical assumption
is used.

## Main definitions
- `chernSimonsCurrent A`: `K^μ = ε^μνρσ A_ν ∂_ρ A_σ`
- `pseudoscalarAlong A`: the field `x ↦ ε^μνρσ F_μν(x) F_ρσ(x)`

## Main results
- `pseudoscalarAlong_eq_sum_partialDeriv`: `ε^μνρσ F_μν F_ρσ = 4 ∂_μ K^μ`
- `integral_pseudoscalarAlong_add_sub`: `∫ (P(A + a) - P(A)) d⁴x = 0` for compactly supported `a`,
  where `P = pseudoscalarAlong`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §27
-/

@[expose] public section

open MeasureTheory PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.GaugeSymmetry

open Maxwell (Potential)
open Mathematics (partialDeriv)

variable {A a : Potential}

/-- The current `K^μ = ε^μνρσ A_ν ∂_ρ A_σ`: the sum runs over the permutations
`(μ, ν, ρ, σ)` of `(0, 1, 2, 3)` with first entry `μ`. -/
noncomputable def chernSimonsCurrent (A : Potential) (x : FourVector) (μ : Fin 4) : ℝ :=
  ∑ p : Equiv.Perm (Fin 4) with p 0 = μ,
    ((Equiv.Perm.sign p : ℤ) : ℝ) * (A x (p 1) * partialDeriv (p 2) (fun y => A y (p 3)) x)

/-- The field `x ↦ ε^μνρσ F_μν(x) F_ρσ(x)` of a potential. -/
noncomputable def pseudoscalarAlong (A : Potential) (x : FourVector) : ℝ :=
  pseudoscalarInvariant (fieldStrength (potentialDeriv A x))

/-- Composing with an odd permutation `τ` of the positions changes the sign of a sum weighted by
the signs of the permutations. -/
theorem sum_sign_mul_comp_of_odd {τ : Equiv.Perm (Fin 4)} (hτ : Equiv.Perm.sign τ = -1)
    (f : Equiv.Perm (Fin 4) → ℝ) :
    ∑ p, ((Equiv.Perm.sign p : ℤ) : ℝ) * f (p * τ)
      = -∑ p, ((Equiv.Perm.sign p : ℤ) : ℝ) * f p := by
  rw [← Equiv.sum_comp (Equiv.mulRight τ) fun p => ((Equiv.Perm.sign p : ℤ) : ℝ) * f p,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [Equiv.Perm.sign_mul, hτ]

/-- `ε^μνρσ F_μν F_ρσ = 4 ε^μνρσ (∂_μ A_ν) (∂_ρ A_σ)`, for any matrix of derivatives. -/
theorem pseudoscalarInvariant_fieldStrength (d : Matrix (Fin 4) (Fin 4) ℝ) :
    pseudoscalarInvariant (fieldStrength d)
      = 4 * ∑ p : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign p : ℤ) : ℝ) * (d (p 0) (p 1) * d (p 2) (p 3)) := by
  have h01 := sum_sign_mul_comp_of_odd (τ := Equiv.swap 0 1) (by decide)
    fun p => d (p 0) (p 1) * d (p 2) (p 3)
  have h23 := sum_sign_mul_comp_of_odd (τ := Equiv.swap 2 3) (by decide)
    fun p => d (p 0) (p 1) * d (p 2) (p 3)
  have h0123 := sum_sign_mul_comp_of_odd (τ := Equiv.swap 2 3) (by decide)
    fun p => d (p 1) (p 0) * d (p 2) (p 3)
  have e : ∀ i j k : Fin 4, i ≠ j → i ≠ k → Equiv.swap j k i = i :=
    fun i j k => Equiv.swap_apply_of_ne_of_ne
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    e 0 2 3 (by decide) (by decide), e 1 2 3 (by decide) (by decide),
    e 2 0 1 (by decide) (by decide), e 3 0 1 (by decide) (by decide)] at h01 h23 h0123
  have expand : pseudoscalarInvariant (fieldStrength d)
      = (∑ p : Equiv.Perm (Fin 4),
            ((Equiv.Perm.sign p : ℤ) : ℝ) * (d (p 0) (p 1) * d (p 2) (p 3)))
        - (∑ p : Equiv.Perm (Fin 4),
            ((Equiv.Perm.sign p : ℤ) : ℝ) * (d (p 0) (p 1) * d (p 3) (p 2)))
        - (∑ p : Equiv.Perm (Fin 4),
            ((Equiv.Perm.sign p : ℤ) : ℝ) * (d (p 1) (p 0) * d (p 2) (p 3)))
        + ∑ p : Equiv.Perm (Fin 4),
            ((Equiv.Perm.sign p : ℤ) : ℝ) * (d (p 1) (p 0) * d (p 3) (p 2)) := by
    simp only [pseudoscalarInvariant, fieldStrength, Matrix.sub_apply, Matrix.transpose_apply,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [expand, h0123, h23, h01]
  ring

theorem differentiableAt_component (hA : Differentiable ℝ A) (ν : Fin 4) (x : FourVector) :
    DifferentiableAt ℝ (fun y => A y ν) x :=
  differentiableAt_pi.1 (hA x) ν

/-- The current of a `C²` potential is `C¹`. -/
theorem contDiff_chernSimonsCurrent (hA : ContDiff ℝ 2 A) (μ : Fin 4) :
    ContDiff ℝ 1 fun x => chernSimonsCurrent A x μ := by
  have h : ∀ ν, ContDiff ℝ 2 fun x => A x ν := contDiff_pi.1 hA
  exact ContDiff.sum fun p _ => contDiff_const.mul
    (((h (p 1)).of_le one_le_two).mul (Mathematics.contDiff_partialDeriv (n := 1) (h (p 3))))

/-- **`ε^μνρσ F_μν F_ρσ` is a total derivative**: it equals `4 ∂_μ (ε^μνρσ A_ν ∂_ρ A_σ)` for a
`C²` potential. -/
theorem pseudoscalarAlong_eq_sum_partialDeriv (hA : ContDiff ℝ 2 A) (x : FourVector) :
    pseudoscalarAlong A x
      = 4 * ∑ μ, partialDeriv μ (fun y => chernSimonsCurrent A y μ) x := by
  have h : ∀ ν, ContDiff ℝ 2 fun y => A y ν := contDiff_pi.1 hA
  have hA1 : ∀ ν, DifferentiableAt ℝ (fun y => A y ν) x := fun ν =>
    (h ν).differentiable two_ne_zero x
  have hdA : ∀ ρ ν, DifferentiableAt ℝ (partialDeriv ρ fun y => A y ν) x := fun ρ ν =>
    (Mathematics.contDiff_partialDeriv (n := 1) (h ν)).differentiable one_ne_zero x
  -- the product rule for one term of `K^μ`
  have hterm : ∀ (μ : Fin 4) (p : Equiv.Perm (Fin 4)),
      partialDeriv μ (fun y => ((Equiv.Perm.sign p : ℤ) : ℝ)
          * (A y (p 1) * partialDeriv (p 2) (fun z => A z (p 3)) y)) x
        = ((Equiv.Perm.sign p : ℤ) : ℝ)
            * (partialDeriv μ (fun y => A y (p 1)) x
              * partialDeriv (p 2) (fun y => A y (p 3)) x)
          + ((Equiv.Perm.sign p : ℤ) : ℝ)
            * (A x (p 1) * partialDeriv μ (partialDeriv (p 2) fun y => A y (p 3)) x) := by
    intro μ p
    rw [Mathematics.partialDeriv_const_mul _ ((hA1 _).fun_mul (hdA _ _))]
    rw [Mathematics.partialDeriv, fderiv_fun_mul (hA1 (p 1)) (hdA (p 2) (p 3))]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Mathematics.partialDeriv]
    ring
  have hdiv : ∑ μ, partialDeriv μ (fun y => chernSimonsCurrent A y μ) x
      = (∑ p : Equiv.Perm (Fin 4), ((Equiv.Perm.sign p : ℤ) : ℝ)
            * (partialDeriv (p 0) (fun y => A y (p 1)) x
              * partialDeriv (p 2) (fun y => A y (p 3)) x))
        + ∑ p : Equiv.Perm (Fin 4), ((Equiv.Perm.sign p : ℤ) : ℝ)
            * (A x (p 1) * partialDeriv (p 0) (partialDeriv (p 2) fun y => A y (p 3)) x) := by
    rw [← Finset.sum_add_distrib,
      ← Finset.sum_fiberwise Finset.univ (fun p : Equiv.Perm (Fin 4) => p 0)]
    refine Finset.sum_congr rfl fun μ _ => ?_
    unfold chernSimonsCurrent
    rw [Mathematics.partialDeriv_sum fun p _ => ((hA1 _).fun_mul (hdA _ _)).const_mul _]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hterm, (Finset.mem_filter.1 hp).2]
  -- the second derivatives cancel, since partial derivatives commute
  have hzero : ∑ p : Equiv.Perm (Fin 4), ((Equiv.Perm.sign p : ℤ) : ℝ)
      * (A x (p 1) * partialDeriv (p 0) (partialDeriv (p 2) fun y => A y (p 3)) x) = 0 := by
    have hs := sum_sign_mul_comp_of_odd (τ := Equiv.swap 0 2) (by decide)
      fun p => A x (p 1) * partialDeriv (p 0) (partialDeriv (p 2) fun y => A y (p 3)) x
    have e : ∀ i : Fin 4, i ≠ 0 → i ≠ 2 → Equiv.swap 0 2 i = i :=
      fun i => Equiv.swap_apply_of_ne_of_ne
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      e 1 (by decide) (by decide), e 3 (by decide) (by decide)] at hs
    have hc : ∀ p : Equiv.Perm (Fin 4),
        partialDeriv (p 2) (partialDeriv (p 0) fun y => A y (p 3)) x
          = partialDeriv (p 0) (partialDeriv (p 2) fun y => A y (p 3)) x :=
      fun p => Mathematics.partialDeriv_comm (h _) _ _ _
    simp only [hc] at hs
    linarith
  rw [hdiv, hzero, add_zero, pseudoscalarAlong, pseudoscalarInvariant_fieldStrength]
  rfl

/-- Adding a variation with compact support changes the current only on that support. -/
theorem hasCompactSupport_chernSimonsCurrent_sub (has : HasCompactSupport a)
    (hA : Differentiable ℝ A) (ha : Differentiable ℝ a) (μ : Fin 4) :
    HasCompactSupport fun x => chernSimonsCurrent (A + a) x μ - chernSimonsCurrent A x μ := by
  refine HasCompactSupport.of_support_subset_isCompact has fun x hx => ?_
  by_contra hmem
  refine hx (sub_eq_zero.2 (Finset.sum_congr rfl fun p _ => ?_))
  have h0 : a x = 0 := image_eq_zero_of_notMem_tsupport hmem
  have hd : ∀ ρ ν : Fin 4, partialDeriv ρ (fun y => a y ν) x = 0 := by
    intro ρ ν
    have hν : x ∉ tsupport fun y => a y ν := fun h =>
      hmem (tsupport_comp_subset (g := fun v : Fin 4 → ℝ => v ν) rfl a h)
    simp [Mathematics.partialDeriv, fderiv_of_notMem_tsupport ℝ hν]
  have hsum : partialDeriv (p 2) (fun y => (A + a) y (p 3)) x
      = partialDeriv (p 2) (fun y => A y (p 3)) x := by
    simp only [Pi.add_apply]
    rw [Mathematics.partialDeriv_add (differentiableAt_component hA _ _)
      (differentiableAt_component ha _ _), hd, add_zero]
  rw [hsum, Pi.add_apply, h0, add_zero]

/-- The change of `ε^μνρσ F_μν F_ρσ` under a compactly supported variation is the divergence of a
compactly supported `C¹` field, `4` times the change of the current. -/
theorem exists_pseudoscalarAlong_add_sub (hA : ContDiff ℝ 2 A) (ha : ContDiff ℝ 2 a)
    (has : HasCompactSupport a) :
    ∃ K : Fin 4 → FourVector → ℝ, (∀ μ, ContDiff ℝ 1 (K μ)) ∧ (∀ μ, HasCompactSupport (K μ)) ∧
      ∀ x, pseudoscalarAlong (A + a) x - pseudoscalarAlong A x
        = 4 * ∑ μ, partialDeriv μ (K μ) x := by
  refine ⟨fun μ x => chernSimonsCurrent (A + a) x μ - chernSimonsCurrent A x μ,
    fun μ => (contDiff_chernSimonsCurrent (hA.add ha) μ).sub (contDiff_chernSimonsCurrent hA μ),
    fun μ => hasCompactSupport_chernSimonsCurrent_sub has (hA.differentiable two_ne_zero)
      (ha.differentiable two_ne_zero) μ,
    fun x => ?_⟩
  rw [pseudoscalarAlong_eq_sum_partialDeriv (A := A + a) (hA.add ha),
    pseudoscalarAlong_eq_sum_partialDeriv hA, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  exact (Mathematics.partialDeriv_sub
    ((contDiff_chernSimonsCurrent (hA.add ha) μ).differentiable one_ne_zero x)
    ((contDiff_chernSimonsCurrent hA μ).differentiable one_ne_zero x)).symm

/-- The change of `ε^μνρσ F_μν F_ρσ` under a compactly supported variation is integrable. -/
theorem integrable_pseudoscalarAlong_add_sub (hA : ContDiff ℝ 2 A) (ha : ContDiff ℝ 2 a)
    (has : HasCompactSupport a) :
    Integrable fun x => pseudoscalarAlong (A + a) x - pseudoscalarAlong A x := by
  obtain ⟨K, hK, hKs, h⟩ := exists_pseudoscalarAlong_add_sub hA ha has
  simp only [h]
  exact (integrable_finsetSum _ fun μ _ =>
    (Mathematics.continuous_partialDeriv (hK μ)).integrable_of_hasCompactSupport
      (Mathematics.hasCompactSupport_partialDeriv (hKs μ))).const_mul 4

/-- **The action of `ε^μνρσ F_μν F_ρσ` does not change** under a compactly supported variation. -/
theorem integral_pseudoscalarAlong_add_sub (hA : ContDiff ℝ 2 A) (ha : ContDiff ℝ 2 a)
    (has : HasCompactSupport a) :
    ∫ x, (pseudoscalarAlong (A + a) x - pseudoscalarAlong A x) = 0 := by
  obtain ⟨K, hK, hKs, h⟩ := exists_pseudoscalarAlong_add_sub hA ha has
  have hi : ∀ μ, Integrable (partialDeriv μ (K μ)) := fun μ =>
    (Mathematics.continuous_partialDeriv (hK μ)).integrable_of_hasCompactSupport
      (Mathematics.hasCompactSupport_partialDeriv (hKs μ))
  simp only [h]
  rw [integral_const_mul, integral_finsetSum _ fun μ _ => hi μ]
  simp only [Mathematics.integral_partialDeriv_eq_zero (hK _) (hKs _), Finset.sum_const_zero,
    mul_zero]

end PhysicsMath.Electromagnetism.GaugeSymmetry

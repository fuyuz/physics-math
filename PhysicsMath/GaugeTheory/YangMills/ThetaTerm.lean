module

public import PhysicsMath.Electromagnetism.GaugeSymmetry.TotalDerivative
public import PhysicsMath.GaugeTheory.YangMills.FirstVariation

/-!
# `ε^μνρσ tr F_μν F_ρσ` is a total derivative

For a `C²` potential `A`,
`ε^μνρσ Re tr (F_μν F_ρσ) = 4 ∂_μ K^μ` with the Chern–Simons current
`K^μ = ε^μνρσ Re tr (A_ν ∂_ρ A_σ + (2/3) A_ν A_ρ A_σ)`.
Hence adding it to the Lagrangian density, with any constant factor `θ` (the "θ term"), does not
change the action under variations of compact support, and so not the field equations. No physical
assumption is used.

In the quantum theory and for topologically nontrivial fields the θ term has physical effects; for
a dilute gas of instantons see `Instantons/Theta.lean`.

## Main definitions
- `pseudoscalarContract F`: `ε^μνρσ Re tr (F_μν F_ρσ)` with `ε^0123 = 1`
- `chernSimonsCurrent A`: `K^μ`

## Main results
- `pseudoscalarContract_eq_sum_partialDeriv`: the total derivative
- `integrable_and_integral_pseudoscalarContract_add_sub`: `∫ (P(A + a) - P(A)) d⁴x = 0`
- `actionChange_add_theta`: the θ term does not change the change of the action

## References
- S.-S. Chern, J. Simons, *Characteristic forms and geometric invariants*, Ann. of Math. 99 (1974)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §19.2
-/

@[expose] public section

open MeasureTheory Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.YangMills

variable {n : ℕ} {A a : Potential n}

/-- The contraction `ε^μνρσ Re tr (F_μν F_ρσ)` with `ε^0123 = 1`. The sum runs over the
permutations, weighted by their signs, as the Levi-Civita symbol vanishes otherwise. -/
noncomputable def pseudoscalarContract (F : Fin 4 → Fin 4 → CMatrix n) : ℝ :=
  ∑ p : Equiv.Perm (Fin 4),
    ((Equiv.Perm.sign p : ℤ) : ℝ) * traceForm n (F (p 0) (p 1)) (F (p 2) (p 3))

/-- The **Chern–Simons current** `K^μ = ε^μνρσ Re tr (A_ν ∂_ρ A_σ + (2/3) A_ν A_ρ A_σ)`: the sum
runs over the permutations `(μ, ν, ρ, σ)` with first entry `μ`. -/
noncomputable def chernSimonsCurrent (A : Potential n) (x : FourVector) (μ : Fin 4) : ℝ :=
  ∑ p : Equiv.Perm (Fin 4) with p 0 = μ,
    ((Equiv.Perm.sign p : ℤ) : ℝ)
      * (traceForm n (A x (p 1)) (partialDeriv (p 2) (fun y => A y (p 3)) x)
        + 2 / 3 * traceForm n (A x (p 1)) (A x (p 2) * A x (p 3)))

/-! ### Reindexing sums over permutations -/

/-- Composing the positions with `τ` multiplies a sum weighted by the signs by `sign τ`. -/
theorem sum_sign_mul_comp (τ : Equiv.Perm (Fin 4)) (f : Equiv.Perm (Fin 4) → ℝ) :
    ∑ p, ((Equiv.Perm.sign p : ℤ) : ℝ) * f (p * τ)
      = ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∑ p, ((Equiv.Perm.sign p : ℤ) : ℝ) * f p := by
  rw [← Equiv.sum_comp (Equiv.mulRight τ) fun p => ((Equiv.Perm.sign p : ℤ) : ℝ) * f p,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;>
    simp [Equiv.Perm.sign_mul, h]

/-- Sums weighted by the signs agree if the summands differ by an even rearrangement. -/
theorem sum_sign_mul_eq_of_even {τ : Equiv.Perm (Fin 4)} (hτ : Equiv.Perm.sign τ = 1)
    {f g : Equiv.Perm (Fin 4) → ℝ} (h : ∀ p, g p = f (p * τ)) :
    ∑ p, ((Equiv.Perm.sign p : ℤ) : ℝ) * g p = ∑ p, ((Equiv.Perm.sign p : ℤ) : ℝ) * f p := by
  simp only [h, sum_sign_mul_comp τ f, hτ, Units.val_one, Int.cast_one, one_mul]

/-- A sum weighted by the signs vanishes if an odd rearrangement preserves the summand. -/
theorem sum_sign_mul_eq_zero_of_odd {τ : Equiv.Perm (Fin 4)} (hτ : Equiv.Perm.sign τ = -1)
    {f : Equiv.Perm (Fin 4) → ℝ} (h : ∀ p, f (p * τ) = f p) :
    ∑ p, ((Equiv.Perm.sign p : ℤ) : ℝ) * f p = 0 := by
  have := sum_sign_mul_comp τ f
  simp only [h, hτ, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at this
  linarith

/-- `ε^μνρσ tr ((G_μν - G_νμ)(G_ρσ - G_σρ)) = 4 ε^μνρσ tr (G_μν G_ρσ)`. -/
theorem pseudoscalarContract_antisymmetrize (G : Fin 4 → Fin 4 → CMatrix n) :
    pseudoscalarContract (fun μ ν => G μ ν - G ν μ)
      = 4 * ∑ p : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign p : ℤ) : ℝ) * traceForm n (G (p 0) (p 1)) (G (p 2) (p 3)) := by
  set S := ∑ p : Equiv.Perm (Fin 4),
    ((Equiv.Perm.sign p : ℤ) : ℝ) * traceForm n (G (p 0) (p 1)) (G (p 2) (p 3)) with hS
  have e : ∀ i j k : Fin 4, i ≠ j → i ≠ k → Equiv.swap j k i = i :=
    fun i j k => Equiv.swap_apply_of_ne_of_ne
  have odd : ∀ τ : Equiv.Perm (Fin 4), Equiv.Perm.sign τ = -1 →
      ∀ f : Equiv.Perm (Fin 4) → ℝ, ∑ p, ((Equiv.Perm.sign p : ℤ) : ℝ) * f (p * τ)
        = -∑ p, ((Equiv.Perm.sign p : ℤ) : ℝ) * f p := fun τ hτ f =>
    PhysicsMath.Electromagnetism.GaugeSymmetry.sum_sign_mul_comp_of_odd hτ f
  have h01 := odd (Equiv.swap 0 1) (by decide)
    fun p => traceForm n (G (p 0) (p 1)) (G (p 2) (p 3))
  have h23 := odd (Equiv.swap 2 3) (by decide)
    fun p => traceForm n (G (p 0) (p 1)) (G (p 2) (p 3))
  have h0123 := odd (Equiv.swap 2 3) (by decide)
    fun p => traceForm n (G (p 1) (p 0)) (G (p 2) (p 3))
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    e 0 2 3 (by decide) (by decide), e 1 2 3 (by decide) (by decide),
    e 2 0 1 (by decide) (by decide), e 3 0 1 (by decide) (by decide)] at h01 h23 h0123
  have expand : pseudoscalarContract (fun μ ν => G μ ν - G ν μ)
      = S
        - (∑ p : Equiv.Perm (Fin 4),
            ((Equiv.Perm.sign p : ℤ) : ℝ) * traceForm n (G (p 0) (p 1)) (G (p 3) (p 2)))
        - (∑ p : Equiv.Perm (Fin 4),
            ((Equiv.Perm.sign p : ℤ) : ℝ) * traceForm n (G (p 1) (p 0)) (G (p 2) (p 3)))
        + ∑ p : Equiv.Perm (Fin 4),
            ((Equiv.Perm.sign p : ℤ) : ℝ) * traceForm n (G (p 1) (p 0)) (G (p 3) (p 2)) := by
    rw [hS]
    simp only [pseudoscalarContract, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [map_sub, LinearMap.sub_apply]
    ring
  rw [expand, h0123, h23, h01, ← hS]
  ring

/-! ### The total derivative -/

theorem contDiff_chernSimonsCurrent (hA : ContDiff ℝ 2 A) (μ : Fin 4) :
    ContDiff ℝ 1 fun x => chernSimonsCurrent A x μ := by
  have h : ∀ ν, ContDiff ℝ 1 fun x => A x ν := fun ν =>
    (contDiff_component hA ν).of_le one_le_two
  refine ContDiff.sum fun p _ => contDiff_const.mul (ContDiff.add ?_ (contDiff_const.mul ?_))
  · exact contDiff_traceForm (h _) (contDiff_partialDeriv (n := 1) (contDiff_component hA _))
  · exact contDiff_traceForm (h _) ((h _).mul (h _))

/-- **`ε^μνρσ tr F_μν F_ρσ` is a total derivative**: it equals `4 ∂_μ K^μ` for a `C²`
potential. -/
theorem pseudoscalarContract_eq_sum_partialDeriv (hA : ContDiff ℝ 2 A) (x : FourVector) :
    pseudoscalarContract (fieldStrength A x)
      = 4 * ∑ μ, partialDeriv μ (fun y => chernSimonsCurrent A y μ) x := by
  set d : Fin 4 → Fin 4 → CMatrix n := fun μ ν => partialDeriv μ (fun y => A y ν) x with hd
  set b : Fin 4 → CMatrix n := A x with hb
  have hA1 : ∀ ν, DifferentiableAt ℝ (fun y => A y ν) x := fun ν =>
    differentiable_component (hA.differentiable two_ne_zero) ν x
  have hdA : ∀ ρ ν, DifferentiableAt ℝ (partialDeriv ρ fun y => A y ν) x := fun ρ ν =>
    (contDiff_partialDeriv (n := 1) (contDiff_component hA ν)).differentiable one_ne_zero x
  -- the three sums that occur
  set P := ∑ p : Equiv.Perm (Fin 4), ((Equiv.Perm.sign p : ℤ) : ℝ)
    * traceForm n (d (p 0) (p 1)) (d (p 2) (p 3)) with hP
  set Q := ∑ p : Equiv.Perm (Fin 4), ((Equiv.Perm.sign p : ℤ) : ℝ)
    * traceForm n (d (p 0) (p 1)) (b (p 2) * b (p 3)) with hQ
  have cyc : ∀ X Y Z : CMatrix n, traceForm n X (Y * Z) = traceForm n Y (Z * X) := by
    intro X Y Z
    rw [traceForm_apply, traceForm_apply, trace_mul_comm X, Matrix.mul_assoc]
  -- the left side
  have hleft : pseudoscalarContract (fieldStrength A x) = 4 * (P + 2 * Q) := by
    have e : fieldStrength A x
        = fun μ ν => (d μ ν + b μ * b ν) - (d ν μ + b ν * b μ) := by
      funext μ ν
      simp only [fieldStrength, hd, hb, Ring.lie_def]
      abel
    have h4 : ∑ p : Equiv.Perm (Fin 4), ((Equiv.Perm.sign p : ℤ) : ℝ)
        * traceForm n (b (p 0) * b (p 1)) (b (p 2) * b (p 3)) = 0 := by
      refine sum_sign_mul_eq_zero_of_odd
        (τ := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3) (by decide) fun p => ?_
      have h0 : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2 * Equiv.swap 2 3 :
          Equiv.Perm (Fin 4)) 0 = 1 := by decide
      have h1 : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2 * Equiv.swap 2 3 :
          Equiv.Perm (Fin 4)) 1 = 2 := by decide
      have h2 : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2 * Equiv.swap 2 3 :
          Equiv.Perm (Fin 4)) 2 = 3 := by decide
      have h3 : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2 * Equiv.swap 2 3 :
          Equiv.Perm (Fin 4)) 3 = 0 := by decide
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply p _ 1, Equiv.Perm.mul_apply p _ 2,
        Equiv.Perm.mul_apply p _ 3, h0, h1, h2, h3, traceForm_apply, traceForm_apply]
      congr 1
      rw [← Matrix.mul_assoc (b (p 1) * b (p 2)), trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have h3 : ∑ p : Equiv.Perm (Fin 4), ((Equiv.Perm.sign p : ℤ) : ℝ)
        * traceForm n (b (p 0) * b (p 1)) (d (p 2) (p 3)) = Q := by
      refine sum_sign_mul_eq_of_even
        (f := fun p => traceForm n (d (p 0) (p 1)) (b (p 2) * b (p 3)))
        (τ := Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) fun p => ?_
      have h0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 0 = 2 := by
        decide
      have h1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 := by
        decide
      have h2 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 2 = 0 := by
        decide
      have h3 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 3 = 1 := by
        decide
      simp only [Equiv.Perm.mul_apply p _ 0, Equiv.Perm.mul_apply p _ 1,
        Equiv.Perm.mul_apply p _ 2, Equiv.Perm.mul_apply p _ 3, h0, h1, h2, h3]
      exact traceForm_comm _ _
    rw [e, pseudoscalarContract_antisymmetrize]
    congr 1
    have expand : ∀ p : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign p : ℤ) : ℝ) * traceForm n (d (p 0) (p 1) + b (p 0) * b (p 1))
            (d (p 2) (p 3) + b (p 2) * b (p 3))
          = ((Equiv.Perm.sign p : ℤ) : ℝ) * traceForm n (d (p 0) (p 1)) (d (p 2) (p 3))
            + ((Equiv.Perm.sign p : ℤ) : ℝ) * traceForm n (d (p 0) (p 1)) (b (p 2) * b (p 3))
            + ((Equiv.Perm.sign p : ℤ) : ℝ) * traceForm n (b (p 0) * b (p 1)) (d (p 2) (p 3))
            + ((Equiv.Perm.sign p : ℤ) : ℝ)
              * traceForm n (b (p 0) * b (p 1)) (b (p 2) * b (p 3)) := fun p => by
      simp only [map_add, LinearMap.add_apply]
      ring
    simp only [expand, Finset.sum_add_distrib, h3, h4, ← hP, ← hQ]
    ring
  -- the divergence of the current
  have hterm : ∀ p : Equiv.Perm (Fin 4),
      partialDeriv (p 0) (fun y => ((Equiv.Perm.sign p : ℤ) : ℝ)
          * (traceForm n (A y (p 1)) (partialDeriv (p 2) (fun z => A z (p 3)) y)
            + 2 / 3 * traceForm n (A y (p 1)) (A y (p 2) * A y (p 3)))) x
        = ((Equiv.Perm.sign p : ℤ) : ℝ) * traceForm n (d (p 0) (p 1)) (d (p 2) (p 3))
          + ((Equiv.Perm.sign p : ℤ) : ℝ)
            * traceForm n (b (p 1)) (partialDeriv (p 0) (partialDeriv (p 2) fun y => A y (p 3)) x)
          + 2 / 3 * (((Equiv.Perm.sign p : ℤ) : ℝ)
              * traceForm n (d (p 0) (p 1)) (b (p 2) * b (p 3))
            + ((Equiv.Perm.sign p : ℤ) : ℝ)
              * traceForm n (b (p 1)) (d (p 0) (p 2) * b (p 3))
            + ((Equiv.Perm.sign p : ℤ) : ℝ)
              * traceForm n (b (p 1)) (b (p 2) * d (p 0) (p 3))) := by
    intro p
    have h23 : DifferentiableAt ℝ (fun y => A y (p 2) * A y (p 3)) x := (hA1 _).mul (hA1 _)
    have f1 : DifferentiableAt ℝ
        (fun y => traceForm n (A y (p 1)) (partialDeriv (p 2) (fun z => A z (p 3)) y)) x :=
      differentiableAt_bilinearMap (traceForm n) (hA1 _) (hdA _ _)
    have f2 : DifferentiableAt ℝ (fun y => traceForm n (A y (p 1)) (A y (p 2) * A y (p 3))) x :=
      differentiableAt_bilinearMap (traceForm n) (hA1 _) h23
    rw [partialDeriv_const_mul _ (f1.fun_add (f2.const_mul _)),
      partialDeriv_add f1 (f2.const_mul _), partialDeriv_const_mul _ f2,
      partialDeriv_traceForm (hA1 _) (hdA _ _), partialDeriv_traceForm (hA1 _) h23,
      partialDeriv_matrix_mul (hA1 _) (hA1 _)]
    simp only [hd, hb, map_add]
    ring
  have hdiv : ∑ μ, partialDeriv μ (fun y => chernSimonsCurrent A y μ) x
      = ∑ p : Equiv.Perm (Fin 4), partialDeriv (p 0) (fun y => ((Equiv.Perm.sign p : ℤ) : ℝ)
          * (traceForm n (A y (p 1)) (partialDeriv (p 2) (fun z => A z (p 3)) y)
            + 2 / 3 * traceForm n (A y (p 1)) (A y (p 2) * A y (p 3)))) x := by
    rw [← Finset.sum_fiberwise Finset.univ (fun p : Equiv.Perm (Fin 4) => p 0)]
    refine Finset.sum_congr rfl fun μ _ => ?_
    unfold chernSimonsCurrent
    rw [partialDeriv_sum fun p _ => ?_]
    · exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
    · refine DifferentiableAt.const_mul (DifferentiableAt.fun_add ?_ (DifferentiableAt.const_mul
        ?_ _)) _
      · exact differentiableAt_bilinearMap (traceForm n) (hA1 _) (hdA _ _)
      · exact differentiableAt_bilinearMap (traceForm n) (hA1 _) ((hA1 _).mul (hA1 _))
  -- the second derivatives cancel, since partial derivatives commute
  have hzero : ∑ p : Equiv.Perm (Fin 4), ((Equiv.Perm.sign p : ℤ) : ℝ)
      * traceForm n (b (p 1)) (partialDeriv (p 0) (partialDeriv (p 2) fun y => A y (p 3)) x)
      = 0 := by
    refine sum_sign_mul_eq_zero_of_odd (τ := Equiv.swap 0 2) (by decide) fun p => ?_
    have h1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by decide
    have h3 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by decide
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h1, h3]
    rw [partialDeriv_comm (contDiff_component hA _)]
  -- the two other terms equal `Q`
  have hQ2 : ∑ p : Equiv.Perm (Fin 4), ((Equiv.Perm.sign p : ℤ) : ℝ)
      * traceForm n (b (p 1)) (d (p 0) (p 2) * b (p 3)) = Q := by
    refine sum_sign_mul_eq_of_even
      (f := fun p => traceForm n (d (p 0) (p 1)) (b (p 2) * b (p 3)))
      (τ := Equiv.swap 1 2 * Equiv.swap 2 3) (by decide) fun p => ?_
    have h0 : (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0 = 0 := by decide
    have h1 : (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 2 := by decide
    have h2 : (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 := by decide
    have h3 : (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 1 := by decide
    simp only [Equiv.Perm.mul_apply p _ 0, Equiv.Perm.mul_apply p _ 1,
      Equiv.Perm.mul_apply p _ 2, Equiv.Perm.mul_apply p _ 3, h0, h1, h2, h3]
    exact cyc _ _ _
  have hQ3 : ∑ p : Equiv.Perm (Fin 4), ((Equiv.Perm.sign p : ℤ) : ℝ)
      * traceForm n (b (p 1)) (b (p 2) * d (p 0) (p 3)) = Q := by
    refine sum_sign_mul_eq_of_even
      (f := fun p => traceForm n (d (p 0) (p 1)) (b (p 2) * b (p 3)))
      (τ := Equiv.swap 1 3 * Equiv.swap 2 3) (by decide) fun p => ?_
    have h0 : (Equiv.swap (1 : Fin 4) 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0 = 0 := by decide
    have h1 : (Equiv.swap (1 : Fin 4) 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 3 := by decide
    have h2 : (Equiv.swap (1 : Fin 4) 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 1 := by decide
    have h3 : (Equiv.swap (1 : Fin 4) 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 := by decide
    simp only [Equiv.Perm.mul_apply p _ 0, Equiv.Perm.mul_apply p _ 1,
      Equiv.Perm.mul_apply p _ 2, Equiv.Perm.mul_apply p _ 3, h0, h1, h2, h3]
    exact (cyc _ _ _).trans (cyc _ _ _)
  rw [hleft, hdiv, Finset.sum_congr rfl fun p _ => hterm p]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← hP, ← hQ, hzero, hQ2, hQ3]
  ring

/-! ### The action of the θ term -/

/-- Adding a variation with compact support changes the current only on that support. -/
theorem hasCompactSupport_chernSimonsCurrent_sub (has : HasCompactSupport a)
    (hA : Differentiable ℝ A) (ha : Differentiable ℝ a) (μ : Fin 4) :
    HasCompactSupport fun x => chernSimonsCurrent (A + a) x μ - chernSimonsCurrent A x μ := by
  refine HasCompactSupport.intro has fun x hx => sub_eq_zero.2 ?_
  have h0 : a x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hsum : ∀ ρ ν : Fin 4, partialDeriv ρ (fun y => (A + a) y ν) x
      = partialDeriv ρ (fun y => A y ν) x := by
    intro ρ ν
    have hν : x ∉ tsupport fun y => a y ν := fun h =>
      hx (tsupport_comp_subset (g := fun v : Fin 4 → CMatrix n => v ν) rfl a h)
    have hz : partialDeriv ρ (fun y => a y ν) x = 0 :=
      congrArg (fun T : FourVector →L[ℝ] CMatrix n => T (Pi.single ρ 1))
        (fderiv_of_notMem_tsupport ℝ hν)
    simp only [Pi.add_apply]
    rw [partialDeriv_add (differentiable_component hA _ _) (differentiable_component ha _ _), hz,
      add_zero]
  unfold chernSimonsCurrent
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hsum, Pi.add_apply, h0, add_zero]

/-- The change of `ε^μνρσ tr F_μν F_ρσ` under a compactly supported variation is integrable and its
integral is zero. -/
theorem integrable_and_integral_pseudoscalarContract_add_sub (hA : ContDiff ℝ 2 A)
    (ha : ContDiff ℝ 2 a) (has : HasCompactSupport a) :
    Integrable (fun x => pseudoscalarContract (fieldStrength (A + a) x)
        - pseudoscalarContract (fieldStrength A x))
      ∧ ∫ x, (pseudoscalarContract (fieldStrength (A + a) x)
        - pseudoscalarContract (fieldStrength A x)) = 0 := by
  set K : Fin 4 → FourVector → ℝ :=
    fun μ x => chernSimonsCurrent (A + a) x μ - chernSimonsCurrent A x μ with hK
  have hKd : ∀ μ, ContDiff ℝ 1 (K μ) := fun μ =>
    (contDiff_chernSimonsCurrent (hA.add ha) μ).sub (contDiff_chernSimonsCurrent hA μ)
  have hKs : ∀ μ, HasCompactSupport (K μ) := fun μ =>
    hasCompactSupport_chernSimonsCurrent_sub has (hA.differentiable two_ne_zero)
      (ha.differentiable two_ne_zero) μ
  have h : (fun x => pseudoscalarContract (fieldStrength (A + a) x)
        - pseudoscalarContract (fieldStrength A x))
      = fun x => 4 * ∑ μ, partialDeriv μ (K μ) x := by
    funext x
    rw [pseudoscalarContract_eq_sum_partialDeriv (A := A + a) (hA.add ha),
      pseudoscalarContract_eq_sum_partialDeriv hA, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    exact (partialDeriv_sub
      ((contDiff_chernSimonsCurrent (hA.add ha) μ).differentiable one_ne_zero x)
      ((contDiff_chernSimonsCurrent hA μ).differentiable one_ne_zero x)).symm
  have hi : ∀ μ, Integrable (partialDeriv μ (K μ)) := fun μ =>
    (continuous_partialDeriv (hKd μ)).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv (hKs μ))
  rw [h]
  refine ⟨(integrable_finsetSum _ fun μ _ => hi μ).const_mul 4, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun μ _ => hi μ,
    Finset.sum_eq_zero fun μ _ => integral_partialDeriv_eq_zero (hKd μ) (hKs μ) μ, mul_zero]

/-- **The θ term does not contribute**: adding `θ ε^μνρσ tr F_μν F_ρσ` to the Lagrangian density
does not change the change of the action under a `C²` variation of compact support. So the
principle of stationary action, and with it the field equations, are the same. -/
theorem actionChange_add_theta (θ c : ℝ) {J : Current n} (hA : ContDiff ℝ 2 A)
    (hJ : Continuous J) (ha : ContDiff ℝ 2 a) (has : HasCompactSupport a) :
    ∫ x, ((lagrangianDensity c (A + a) J x + θ * pseudoscalarContract (fieldStrength (A + a) x))
        - (lagrangianDensity c A J x + θ * pseudoscalarContract (fieldStrength A x)))
      = ∫ x, (lagrangianDensity c (A + a) J x - lagrangianDensity c A J x) := by
  obtain ⟨hPi, hP⟩ := integrable_and_integral_pseudoscalarContract_add_sub hA ha has
  have hL : Integrable fun x => lagrangianDensity c (A + a) J x - lagrangianDensity c A J x := by
    obtain ⟨h1, h2, h3, h4⟩ := integrable_variations (c := c) hA hJ (ha.of_le one_le_two) has
    have h : (fun x => lagrangianDensity c (A + a) J x - lagrangianDensity c A J x)
        = fun x => linearVariation c A a J x + quadraticVariation c A a x
          + cubicVariation c A a x + quarticVariation c a x := by
      funext x
      have := lagrangianDensity_add_smul_sub (c := c) (J := J)
        (hA.differentiable two_ne_zero) (ha.differentiable two_ne_zero) 1 x
      simpa only [one_smul, one_pow, one_mul] using this
    rw [h]
    exact ((h1.add h2).add h3).add h4
  have e : ∀ x, (lagrangianDensity c (A + a) J x
          + θ * pseudoscalarContract (fieldStrength (A + a) x))
        - (lagrangianDensity c A J x + θ * pseudoscalarContract (fieldStrength A x))
      = (lagrangianDensity c (A + a) J x - lagrangianDensity c A J x)
        + θ * (pseudoscalarContract (fieldStrength (A + a) x)
          - pseudoscalarContract (fieldStrength A x)) := fun x => by ring
  simp only [e]
  rw [integral_add hL (hPi.const_mul θ), integral_const_mul, hP, mul_zero, add_zero]

end PhysicsMath.GaugeTheory.YangMills

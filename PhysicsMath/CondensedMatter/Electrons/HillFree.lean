module

public import PhysicsMath.CondensedMatter.Electrons.Hill

/-!
# Hill's equation without a potential

For `V = 0` the discriminant is `D(E) = 2 cos (√E a)`, so all positive energies lie in bands, and
`θ = √E a` is the phase of a Bloch wave. This is a test of the definitions of `Hill.lean`.

## Physical assumptions
Those of `Hill.lean`, with `V = 0`.

## Main results
- `discriminant_zero`

## References
- W. Magnus, S. Winkler, *Hill's Equation*, ch. 1
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Electrons

open Matrix Complex
open scoped Real

/-- Without a potential and for `E > 0` the discriminant is `2 cos (√E a)`: all positive energies
belong to the bands. -/
theorem discriminant_zero {E : ℝ} (hE : 0 < E) (a : ℝ) :
    discriminant (V := fun _ => 0) E continuous_const a = 2 * Real.cos (√E * a) := by
  set k := √E with hk
  have k0 : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hE).ne'
  have k2 : k ^ 2 = E := Real.sq_sqrt hE.le
  have zero : Function.Periodic (fun _ : ℝ => (0 : ℝ)) 1 := fun _ => rfl
  have dcos : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (Real.cos (k * x) : ℂ))
      (-(k : ℂ) * Real.sin (k * x)) x := fun x => by
    have h := (((hasDerivAt_id x).const_mul k).cos).ofReal_comp
    refine h.congr_deriv ?_
    simp only [id_eq]
    push_cast
    ring
  have dsin : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (Real.sin (k * x) : ℂ))
      ((k : ℂ) * Real.cos (k * x)) x := fun x => by
    have h := (((hasDerivAt_id x).const_mul k).sin).ofReal_comp
    refine h.congr_deriv ?_
    simp only [id_eq]
    push_cast
    ring
  have coefficient : ∀ x : ℝ, (((fun _ : ℝ => (0 : ℝ)) x - E : ℝ) : ℂ) = -(k : ℂ) ^ 2 := fun x => by
    rw [zero_sub, ← k2]
    push_cast
    ring
  have hC : IsHillSolution (fun _ => 0) E fun x : ℝ => (Real.cos (k * x) : ℂ) :=
    isHillSolution_of_hasDerivAt dcos fun x => by
      refine ((dsin x).const_mul (-(k : ℂ))).congr_deriv ?_
      rw [coefficient x]
      ring
  have hS : IsHillSolution (fun _ => 0) E fun x : ℝ => (k : ℂ)⁻¹ * Real.sin (k * x) :=
    isHillSolution_of_hasDerivAt (ψ' := fun x => (Real.cos (k * x) : ℂ))
      (fun x => ((dsin x).const_mul (k : ℂ)⁻¹).congr_deriv (by field_simp))
      fun x => by
        refine (dcos x).congr_deriv ?_
        rw [coefficient x]
        field_simp
  have c : cosSolution (V := fun _ => 0) E continuous_const
      = fun x : ℝ => (Real.cos (k * x) : ℂ) := by
    refine (isHillSolution_cos E _).ext continuous_const zero one_ne_zero hC (by simp) ?_
    rw [deriv_cosSolution_zero, (dcos 0).deriv]
    simp
  have s : sinSolution (V := fun _ => 0) E continuous_const
      = fun x : ℝ => (k : ℂ)⁻¹ * Real.sin (k * x) := by
    refine (isHillSolution_sin E _).ext continuous_const zero one_ne_zero hS (by simp) ?_
    rw [deriv_sinSolution_zero, ((dsin 0).const_mul (k : ℂ)⁻¹).deriv, mul_zero,
      Real.cos_zero, ofReal_one, mul_one, inv_mul_cancel₀ k0]
  have ds : deriv (sinSolution (V := fun _ => 0) E continuous_const) a = Real.cos (k * a) := by
    rw [s, ((dsin a).const_mul (k : ℂ)⁻¹).deriv, inv_mul_cancel_left₀ k0]
  rw [discriminant, monodromy, trace_fin_two_of, ds, c, add_re, ofReal_re]
  ring

end PhysicsMath.CondensedMatter.Electrons

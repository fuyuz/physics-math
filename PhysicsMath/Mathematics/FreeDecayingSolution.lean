module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Sqrt

/-!
# The equation `-φ'' = E φ` has no solution that vanishes far away

## Main results
- `eq_zero_of_free_of_tendsto`
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- A solution of `-φ'' = E φ` that vanishes far away with its derivative is zero. -/
theorem eq_zero_of_free_of_tendsto {E : ℝ} {φ φ' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt φ (φ' x) x)
    (h2 : ∀ x, HasDerivAt φ' (-E * φ x) x) (l1 : Tendsto φ (cocompact ℝ) (𝓝 0))
    (l2 : Tendsto φ' (cocompact ℝ) (𝓝 0)) : φ = 0 := by
  have const : ∀ {G : ℝ → ℝ} {l : Filter ℝ} [l.NeBot], (∀ x, HasDerivAt G 0 x) →
      Tendsto G l (𝓝 0) → ∀ x, G x = 0 := by
    intro G l _ hG h x
    have c : ∀ y, G y = G x := fun y =>
      is_const_of_deriv_eq_zero (fun z => (hG z).differentiableAt) (fun z => (hG z).deriv) y x
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun y => (c y).symm) h
  have bot1 := l1.mono_left (atBot_le_cocompact (α := ℝ))
  have bot2 := l2.mono_left (atBot_le_cocompact (α := ℝ))
  have top1 := l1.mono_left (atTop_le_cocompact (α := ℝ))
  rcases le_or_gt 0 E with hE | hE
  · have energy : ∀ x, φ' x ^ 2 + E * φ x ^ 2 = 0 := by
      refine const (l := atTop) (fun x => ?_) ?_
      · refine (((h2 x).pow 2).add (((h1 x).pow 2).const_mul E)).congr_deriv ?_
        push_cast
        ring
      · have := ((l2.mono_left (atTop_le_cocompact (α := ℝ))).pow 2).add ((top1.pow 2).const_mul E)
        simpa using this
    have d0 : ∀ x, φ' x = 0 := fun x => by
      have := energy x
      have a := sq_nonneg (φ' x)
      have b := mul_nonneg hE (sq_nonneg (φ x))
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    exact funext fun x => const (l := atTop) (fun x => d0 x ▸ h1 x) top1 x
  · set a := √(-E) with ha
    have a0 : 0 < a := Real.sqrt_pos.2 (neg_pos.2 hE)
    have a2 : a ^ 2 = -E := Real.sq_sqrt (neg_nonneg.2 hE.le)
    have g0 : ∀ x, (φ' x - a * φ x) * Real.exp (a * x) = 0 := by
      refine const (l := atBot) (fun x => ?_) ?_
      · have de : HasDerivAt (fun x => Real.exp (a * x)) (Real.exp (a * x) * a) x := by
          simpa using ((hasDerivAt_id x).const_mul a).exp
        refine (((h2 x).sub ((h1 x).const_mul a)).mul de).congr_deriv ?_
        simp only [Pi.sub_apply]
        linear_combination (-(φ x * Real.exp (a * x))) * a2
      · have e : Tendsto (fun x => Real.exp (a * x)) atBot (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot a0)
        simpa using (bot2.sub (bot1.const_mul a)).mul e
    have d : ∀ x, HasDerivAt φ (a * φ x) x := fun x => by
      have := (mul_eq_zero.1 (g0 x)).resolve_right (Real.exp_pos _).ne'
      exact (h1 x).congr_deriv (by linarith)
    have c : ∀ x, φ x * Real.exp (-(a * x)) = φ 0 := by
      have hc : ∀ x, HasDerivAt (fun x => φ x * Real.exp (-(a * x))) 0 x := fun x => by
        have de : HasDerivAt (fun x => Real.exp (-(a * x))) (Real.exp (-(a * x)) * -a) x := by
          simpa using ((hasDerivAt_id x).const_mul a).neg.exp
        exact ((d x).mul de).congr_deriv (by ring)
      intro x
      have := is_const_of_deriv_eq_zero (fun z => (hc z).differentiableAt)
        (fun z => (hc z).deriv) x 0
      simpa using this
    have phi0 : φ 0 = 0 := by
      have e : Tendsto (fun x => Real.exp (-(a * x))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop a0)
      have h := top1.mul e
      rw [mul_zero] at h
      exact tendsto_nhds_unique (tendsto_const_nhds.congr fun x => (c x).symm) h
    funext x
    have := c x
    rw [phi0] at this
    exact (mul_eq_zero.1 this).resolve_right (Real.exp_pos _).ne'

end PhysicsMath.Mathematics

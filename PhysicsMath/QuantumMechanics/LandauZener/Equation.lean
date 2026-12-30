module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.Basic

/-!
# Two levels whose difference of energies grows linearly in time

The amplitudes `c₁`, `c₂` of two states obey, in units in which the difference of the diagonal
energies is `t` and `ħ = 1`,
`i c₁' = (t/2) c₁ + G c₂`, `i c₂' = Ḡ c₁ - (t/2) c₂`,
with a constant coupling `G`. Physical units are restored in `Sweep.lean`.

## Physical assumptions
The Schrödinger equation. The Hamiltonian is an input that describes the system.

## Main definitions
- `IsSweepSolution G c₁ c₂`: the two equations for all times

## Main results
- `IsSweepSolution.inner_eq`: the inner product of two solutions does not depend on time
- `IsSweepSolution.norm_eq`: the total probability is conserved
- `IsSweepSolution.conjSwap`, `IsSweepSolution.reverse`: two more solutions from a solution

## References
- L. D. Landau, *Zur Theorie der Energieübertragung. II*, Phys. Z. Sowjetunion 2, 46 (1932)
- C. Zener, *Non-adiabatic crossing of energy levels*, Proc. R. Soc. Lond. A 137, 696 (1932)
-/

@[expose] public section

open Complex
open scoped ComplexConjugate

namespace PhysicsMath.QuantumMechanics.LandauZener

/-- The **linear sweep**: `i c₁' = (t/2) c₁ + G c₂` and `i c₂' = Ḡ c₁ - (t/2) c₂` for all times. -/
structure IsSweepSolution (G : ℂ) (c₁ c₂ : ℝ → ℂ) : Prop where
  /-- The equation of the first state, whose energy `t/2` rises. -/
  first : ∀ t, HasDerivAt c₁ (-I * (t / 2 * c₁ t + G * c₂ t)) t
  /-- The equation of the second state, whose energy `-t/2` falls. -/
  second : ∀ t, HasDerivAt c₂ (-I * (conj G * c₁ t - t / 2 * c₂ t)) t

namespace IsSweepSolution

variable {G : ℂ} {c₁ c₂ d₁ d₂ : ℝ → ℂ}

/-- **The inner product of two solutions is constant.** -/
theorem inner_eq (hc : IsSweepSolution G c₁ c₂) (hd : IsSweepSolution G d₁ d₂) (t u : ℝ) :
    conj (c₁ t) * d₁ t + conj (c₂ t) * d₂ t = conj (c₁ u) * d₁ u + conj (c₂ u) * d₂ u := by
  have h : ∀ x, HasDerivAt (fun t => conj (c₁ t) * d₁ t + conj (c₂ t) * d₂ t) 0 x := fun x => by
    refine (((hc.first x).star.mul (hd.first x)).add
      ((hc.second x).star.mul (hd.second x))).congr_deriv ?_
    simp only [star_def, map_mul, map_neg, map_add, map_sub, conj_I, conj_conj, map_div₀,
      conj_ofReal, map_ofNat]
    ring
  exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) t u

/-- **The total probability is conserved.** -/
theorem norm_eq (hc : IsSweepSolution G c₁ c₂) (t u : ℝ) :
    ‖c₁ t‖ ^ 2 + ‖c₂ t‖ ^ 2 = ‖c₁ u‖ ^ 2 + ‖c₂ u‖ ^ 2 := by
  have h := hc.inner_eq hc t u
  simp only [conj_mul'] at h
  exact_mod_cast h

/-- A multiple of a solution is a solution. -/
theorem const_mul (hc : IsSweepSolution G c₁ c₂) (k : ℂ) :
    IsSweepSolution G (fun t => k * c₁ t) (fun t => k * c₂ t) :=
  ⟨fun t => ((hc.first t).const_mul k).congr_deriv (by ring),
    fun t => ((hc.second t).const_mul k).congr_deriv (by ring)⟩

/-- The difference of two solutions is a solution. -/
theorem sub (hc : IsSweepSolution G c₁ c₂) (hd : IsSweepSolution G d₁ d₂) :
    IsSweepSolution G (fun t => c₁ t - d₁ t) (fun t => c₂ t - d₂ t) :=
  ⟨fun t => ((hc.first t).sub (hd.first t)).congr_deriv (by ring),
    fun t => ((hc.second t).sub (hd.second t)).congr_deriv (by ring)⟩

/-- The solution `(-c̄₂, c̄₁)`, orthogonal to `(c₁, c₂)`. -/
theorem conjSwap (hc : IsSweepSolution G c₁ c₂) :
    IsSweepSolution G (fun t => -conj (c₂ t)) (fun t => conj (c₁ t)) := by
  refine ⟨fun t => (hc.second t).star.neg.congr_deriv ?_,
    fun t => (hc.first t).star.congr_deriv ?_⟩ <;>
  · simp only [star_def, map_mul, map_neg, map_add, map_sub, conj_I, conj_conj, map_div₀,
      conj_ofReal, map_ofNat]
    ring

/-- The solution reversed in time, `(-c₁(-t), c₂(-t))`. -/
theorem reverse (hc : IsSweepSolution G c₁ c₂) :
    IsSweepSolution G (fun t => -c₁ (-t)) (fun t => c₂ (-t)) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · refine (((hc.first (-t)).scomp t (hasDerivAt_neg t)).neg).congr_deriv ?_
    rw [neg_one_smul, neg_neg, ofReal_neg]
    ring
  · refine ((hc.second (-t)).scomp t (hasDerivAt_neg t)).congr_deriv ?_
    rw [neg_one_smul, ofReal_neg]
    ring

end IsSweepSolution

end PhysicsMath.QuantumMechanics.LandauZener

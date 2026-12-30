module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.LinearCombination
public import PhysicsMath.Mathematics.PermutationSumFour
public import PhysicsMath.ParticlePhysics.ChiralSymmetry.QuarticAmplitude

/-!
# The three isospin-invariant quartic terms of the pion field and their amplitudes

With three fields `π_a` there are three quartic terms with at most two derivatives that are
invariant under isospin and Lorentz transformations: `(π²)²`, `(π·∂_μπ)(π·∂^μπ)` and
`π² (∂_μπ·∂^μπ)`. Their tree amplitudes for any four momenta have the form
`δ_ab δ_cd X_{ab,cd} + δ_ac δ_bd X_{ac,bd} + δ_ad δ_bc X_{ad,bc}`.

## Physical assumptions
The rule of `QuarticAmplitude.lean` (tree level).

## Main definitions
- `pionQuartic`, `pionDerivCurrent`, `pionKinetic`: the three terms
- `isospinDelta a i j`, `isospinSum a X`
- `mandelstamS`, `mandelstamT`, `mandelstamU`

## Main results
- `quarticAmplitude_pionQuartic`, `quarticAmplitude_pionDerivCurrent`,
  `quarticAmplitude_pionKinetic`

## References
- S. Weinberg, *Phenomenological Lagrangians*, Physica A 96, 327 (1979)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ChiralSymmetry

open Complex PhysicsMath.SpaceTime.Minkowski PhysicsMath.Mathematics

/-- The quartic term `(π_a π_a)²`. -/
noncomputable def pionQuartic : (Fin 4 → FieldJet 3) →ₘₗ[ℂ] ℂ :=
  ∑ a, ∑ b, quarticProduct (valueForm a) (valueForm a) (valueForm b) (valueForm b)

/-- The quartic term `(π_a ∂_μ π_a)(π_b ∂^μ π_b)`. -/
noncomputable def pionDerivCurrent : (Fin 4 → FieldJet 3) →ₘₗ[ℂ] ℂ :=
  ∑ a, ∑ b, ∑ μ, (metricSign μ : ℂ) •
    quarticProduct (valueForm a) (derivForm μ a) (valueForm b) (derivForm μ b)

/-- The quartic term `(π_b π_b)(∂_μ π_a ∂^μ π_a)`. -/
noncomputable def pionKinetic : (Fin 4 → FieldJet 3) →ₘₗ[ℂ] ℂ :=
  ∑ a, ∑ b, ∑ μ, (metricSign μ : ℂ) •
    quarticProduct (valueForm b) (valueForm b) (derivForm μ a) (derivForm μ a)

theorem pionQuartic_diagonal (v : FieldJet 3) :
    pionQuartic (fun _ => v) = (∑ a, v.1 a ^ 2) ^ 2 := by
  simp only [pionQuartic, _root_.sum_apply, quarticProduct_apply, valueForm_apply,
    pow_two, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem pionDerivCurrent_diagonal (v : FieldJet 3) :
    pionDerivCurrent (fun _ => v)
      = ∑ μ, (metricSign μ : ℂ) * (∑ a, v.1 a * v.2 μ a) ^ 2 := by
  simp only [pionDerivCurrent, _root_.sum_apply, _root_.smul_apply, quarticProduct_apply,
    valueForm_apply, derivForm_apply, smul_eq_mul]
  simp only [pow_two, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

theorem pionKinetic_diagonal (v : FieldJet 3) :
    pionKinetic (fun _ => v)
      = (∑ a, v.1 a ^ 2) * ∑ μ, (metricSign μ : ℂ) * ∑ a, v.2 μ a ^ 2 := by
  simp only [pionKinetic, _root_.sum_apply, _root_.smul_apply, quarticProduct_apply,
    valueForm_apply, derivForm_apply, smul_eq_mul]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]
  ring

/-! ### The amplitudes -/

/-- `δ_{a_i a_j}` for the isospins `a` of the four particles. -/
def isospinDelta (a : Fin 4 → Fin 3) (i j : Fin 4) : ℂ := if a i = a j then 1 else 0

theorem isospinDelta_comm (a : Fin 4 → Fin 3) (i j : Fin 4) :
    isospinDelta a i j = isospinDelta a j i := by
  simp only [isospinDelta, eq_comm]

/-- `δ_ab δ_cd X + δ_ac δ_bd Y + δ_ad δ_bc Z` for the isospins `a` of the particles. -/
def isospinSum (a : Fin 4 → Fin 3) (X Y Z : ℂ) : ℂ :=
  isospinDelta a 0 1 * isospinDelta a 2 3 * X + isospinDelta a 0 2 * isospinDelta a 1 3 * Y
    + isospinDelta a 0 3 * isospinDelta a 1 2 * Z

theorem isospinSum_add (a : Fin 4 → Fin 3) (X Y Z X' Y' Z' : ℂ) :
    isospinSum a X Y Z + isospinSum a X' Y' Z' = isospinSum a (X + X') (Y + Y') (Z + Z') := by
  simp only [isospinSum]
  ring

theorem mul_isospinSum (a : Fin 4 → Fin 3) (c X Y Z : ℂ) :
    c * isospinSum a X Y Z = isospinSum a (c * X) (c * Y) (c * Z) := by
  simp only [isospinSum]
  ring

/-- The plane waves of the four particles with momenta `p` and isospins `a`. -/
noncomputable def pionWaves (p : Fin 4 → FourVector) (a : Fin 4 → Fin 3) : Fin 4 → FieldJet 3 :=
  fun n => incomingWave (p n) (a n)

variable (p : Fin 4 → FourVector) (a : Fin 4 → Fin 3)

private theorem sum_value_value (i j : Fin 4) :
    ∑ b, (pionWaves p a i).1 b * (pionWaves p a j).1 b = isospinDelta a i j := by
  simp [pionWaves, incomingWave, isospinDelta, Pi.single_apply, eq_comm]

private theorem sum_value_deriv (i j : Fin 4) (μ : Fin 4) :
    ∑ b, (pionWaves p a i).1 b * (pionWaves p a j).2 μ b
      = isospinDelta a i j * (-I * (metricSign μ * p j μ : ℝ)) := by
  simp [pionWaves, incomingWave, isospinDelta, Pi.single_apply, eq_comm]

private theorem sum_deriv_deriv (i j : Fin 4) (μ : Fin 4) :
    ∑ b, (pionWaves p a i).2 μ b * (pionWaves p a j).2 μ b
      = isospinDelta a i j * (-I * (metricSign μ * p i μ : ℝ))
        * (-I * (metricSign μ * p j μ : ℝ)) := by
  simp [pionWaves, incomingWave, isospinDelta, Pi.single_apply, eq_comm]
  split_ifs <;> ring

/-- `∑ η^μμ (-i p_μ)(-i q_μ) = -p·q`. -/
private theorem sum_metricSign_wave (q r : FourVector) :
    ∑ μ, (metricSign μ : ℂ) * ((-I * (metricSign μ * q μ : ℝ)) * (-I * (metricSign μ * r μ : ℝ)))
      = -(minkowski q r : ℂ) := by
  have h : ∀ μ, (metricSign μ : ℂ) * ((-I * (metricSign μ * q μ : ℝ))
      * (-I * (metricSign μ * r μ : ℝ))) = -((metricSign μ * q μ * r μ : ℝ) : ℂ) := by
    intro μ
    have hm : (metricSign μ : ℂ) * metricSign μ = 1 := by
      rw [← ofReal_mul, metricSign_mul_self, ofReal_one]
    push_cast
    linear_combination ((metricSign μ : ℂ) * q μ * r μ * (metricSign μ * metricSign μ)) * I_sq
      - ((metricSign μ : ℂ) * q μ * r μ) * hm
  rw [Finset.sum_congr rfl fun μ _ => h μ, Finset.sum_neg_distrib, minkowski_eq_sum,
    Complex.ofReal_sum]

private theorem pionQuartic_waves (w : Fin 4 → Fin 4) :
    pionQuartic (pionWaves p a ∘ w)
      = isospinDelta a (w 0) (w 1) * isospinDelta a (w 2) (w 3) := by
  rw [← sum_value_value p a, ← sum_value_value p a, Finset.sum_mul_sum]
  simp only [pionQuartic, _root_.sum_apply, quarticProduct_apply, valueForm_apply,
    Function.comp_apply]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

private theorem pionDerivCurrent_waves (w : Fin 4 → Fin 4) :
    pionDerivCurrent (pionWaves p a ∘ w)
      = isospinDelta a (w 0) (w 1) * isospinDelta a (w 2) (w 3)
        * -(minkowski (p (w 1)) (p (w 3)) : ℂ) := by
  have h : pionDerivCurrent (pionWaves p a ∘ w)
      = ∑ μ, (metricSign μ : ℂ)
        * ((∑ b, (pionWaves p a (w 0)).1 b * (pionWaves p a (w 1)).2 μ b)
          * ∑ b, (pionWaves p a (w 2)).1 b * (pionWaves p a (w 3)).2 μ b) := by
    simp only [pionDerivCurrent, _root_.sum_apply, _root_.smul_apply, quarticProduct_apply,
      valueForm_apply, derivForm_apply, Function.comp_apply, smul_eq_mul]
    simp only [Fin.sum_univ_three, Fin.sum_univ_four]
    ring
  rw [h, ← sum_metricSign_wave, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [sum_value_deriv, sum_value_deriv]
  ring

private theorem pionKinetic_waves (w : Fin 4 → Fin 4) :
    pionKinetic (pionWaves p a ∘ w)
      = isospinDelta a (w 0) (w 1) * isospinDelta a (w 2) (w 3)
        * -(minkowski (p (w 2)) (p (w 3)) : ℂ) := by
  have h : pionKinetic (pionWaves p a ∘ w)
      = ∑ μ, (metricSign μ : ℂ)
        * ((∑ b, (pionWaves p a (w 0)).1 b * (pionWaves p a (w 1)).1 b)
          * ∑ b, (pionWaves p a (w 2)).2 μ b * (pionWaves p a (w 3)).2 μ b) := by
    simp only [pionKinetic, _root_.sum_apply, _root_.smul_apply, quarticProduct_apply,
      valueForm_apply, derivForm_apply, Function.comp_apply, smul_eq_mul]
    simp only [Fin.sum_univ_three, Fin.sum_univ_four]
    ring
  rw [h, ← sum_metricSign_wave, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [sum_value_value, sum_deriv_deriv]
  ring

/-- The amplitude of `(π²)²`. -/
theorem quarticAmplitude_pionQuartic :
    quarticAmplitude pionQuartic (pionWaves p a) = isospinSum a 8 8 8 := by
  simp only [quarticAmplitude, pionQuartic_waves]
  rw [sum_perm_fin_four fun i j k l => isospinDelta a i j * isospinDelta a k l]
  simp only [isospinDelta_comm a 1 0, isospinDelta_comm a 2 0, isospinDelta_comm a 3 0,
    isospinDelta_comm a 2 1, isospinDelta_comm a 3 1, isospinDelta_comm a 3 2, isospinSum]
  ring

/-- The amplitude of `(π·∂π)²`. -/
theorem quarticAmplitude_pionDerivCurrent :
    quarticAmplitude pionDerivCurrent (pionWaves p a)
      = isospinSum a (-2 * minkowski (p 0 + p 1) (p 2 + p 3))
          (-2 * minkowski (p 0 + p 2) (p 1 + p 3))
          (-2 * minkowski (p 0 + p 3) (p 1 + p 2)) := by
  simp only [quarticAmplitude, pionDerivCurrent_waves]
  rw [sum_perm_fin_four fun i j k l => isospinDelta a i j * isospinDelta a k l
    * -(minkowski (p j) (p l) : ℂ)]
  simp only [isospinDelta_comm a 1 0, isospinDelta_comm a 2 0, isospinDelta_comm a 3 0,
    isospinDelta_comm a 2 1, isospinDelta_comm a 3 1, isospinDelta_comm a 3 2,
    minkowski_comm (p 1) (p 0), minkowski_comm (p 2) (p 0), minkowski_comm (p 3) (p 0),
    minkowski_comm (p 2) (p 1), minkowski_comm (p 3) (p 1), minkowski_comm (p 3) (p 2),
    isospinSum, map_add, LinearMap.add_apply, ofReal_add]
  ring

/-- The amplitude of `π² (∂π)²`. -/
theorem quarticAmplitude_pionKinetic :
    quarticAmplitude pionKinetic (pionWaves p a)
      = isospinSum a (-4 * (minkowski (p 0) (p 1) + minkowski (p 2) (p 3)))
          (-4 * (minkowski (p 0) (p 2) + minkowski (p 1) (p 3)))
          (-4 * (minkowski (p 0) (p 3) + minkowski (p 1) (p 2))) := by
  simp only [quarticAmplitude, pionKinetic_waves]
  rw [sum_perm_fin_four fun i j k l => isospinDelta a i j * isospinDelta a k l
    * -(minkowski (p k) (p l) : ℂ)]
  simp only [isospinDelta_comm a 1 0, isospinDelta_comm a 2 0, isospinDelta_comm a 3 0,
    isospinDelta_comm a 2 1, isospinDelta_comm a 3 1, isospinDelta_comm a 3 2,
    minkowski_comm (p 1) (p 0), minkowski_comm (p 2) (p 0), minkowski_comm (p 3) (p 0),
    minkowski_comm (p 2) (p 1), minkowski_comm (p 3) (p 1), minkowski_comm (p 3) (p 2),
    isospinSum]
  ring

/-! ### The invariant energies -/

/-- `s = (p_a + p_b)²`. -/
def mandelstamS (p : Fin 4 → FourVector) : ℝ := minkowski (p 0 + p 1) (p 0 + p 1)

/-- `t = (p_a + p_c)²`. -/
def mandelstamT (p : Fin 4 → FourVector) : ℝ := minkowski (p 0 + p 2) (p 0 + p 2)

/-- `u = (p_a + p_d)²`. -/
def mandelstamU (p : Fin 4 → FourVector) : ℝ := minkowski (p 0 + p 3) (p 0 + p 3)

end PhysicsMath.ParticlePhysics.ChiralSymmetry

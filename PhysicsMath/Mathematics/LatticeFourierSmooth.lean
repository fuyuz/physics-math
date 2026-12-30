module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fourier series on a lattice with fast decaying coefficients

`k ↦ ∑_{R ∈ ℤⁿ} a_R e^{i k·R}` is twice continuously differentiable if
`∑ (∑ⱼ |R_j|)² |a_R|` converges. Pure analysis; no physical assumption is used.

## Main definitions
- `latticeSeries a`

## Main results
- `contDiff_two_latticeSeries`, `latticeSeries_add_two_pi`
- `summable_weight_of_finite_support`: the condition holds for finitely many coefficients
-/

@[expose] public section

open Complex
open scoped Real ContDiff

namespace PhysicsMath.Mathematics

variable {n : ℕ}

/-- The Fourier series `∑_R a_R e^{i k·R}` with coefficients on the lattice `ℤⁿ`. -/
noncomputable def latticeSeries (a : (Fin n → ℤ) → ℂ) (k : Fin n → ℝ) : ℂ :=
  ∑' R, a R * exp (I * (∑ j, k j * R j : ℝ))

/-- The weight `∑ⱼ |R_j|` of a lattice vector. -/
noncomputable def latticeWeight (R : Fin n → ℤ) : ℝ := ∑ j, |(R j : ℝ)|

/-- Finitely many nonzero coefficients satisfy the summability condition. -/
theorem summable_weight_of_finite_support {a : (Fin n → ℤ) → ℂ}
    (ha : (Function.support a).Finite) :
    Summable fun R => (1 + latticeWeight R) ^ 2 * ‖a R‖ :=
  summable_of_hasFiniteSupport (ha.subset fun R hR h => hR (by simp [h]))

theorem contDiff_two_latticeSeries {a : (Fin n → ℤ) → ℂ}
    (ha : Summable fun R => (1 + latticeWeight R) ^ 2 * ‖a R‖) :
    ContDiff ℝ 2 (latticeSeries a) := by
  have hw : ∀ R : Fin n → ℤ, 0 ≤ latticeWeight R := fun R =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  set L : (Fin n → ℤ) → ((Fin n → ℝ) →L[ℝ] ℝ) := fun R =>
    ∑ j, (R j : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j with hL
  have hLk : ∀ R k, L R k = ∑ j, k j * R j := fun R k => by
    simp [hL, mul_comm]
  have hLn : ∀ R, ‖L R‖ ≤ latticeWeight R := by
    intro R
    refine (L R).opNorm_le_bound (hw R) fun k => ?_
    rw [hLk, latticeWeight, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_mul, mul_comm, Real.norm_eq_abs (R j : ℝ)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm k j) (abs_nonneg _)
  set g : (Fin n → ℤ) → ℝ → ℂ := fun R t => a R * exp (I * t) with hg
  have hgc : ∀ R, ContDiff ℝ ∞ (g R) := fun R =>
    contDiff_const.mul (contDiff_exp.comp (contDiff_const.mul ofRealCLM.contDiff))
  have hgd : ∀ (m : ℕ) R t, iteratedDeriv m (g R) t = a R * (I ^ m * exp (I * t)) := by
    intro m
    induction m with
    | zero => intro R t; simp [hg]
    | succ m ih =>
      intro R t
      have e : iteratedDeriv m (g R) = fun t : ℝ => a R * (I ^ m * exp (I * t)) :=
        funext (ih R)
      have h : HasDerivAt (fun t : ℝ => a R * (I ^ m * exp (I * t)))
          (a R * (I ^ m * (exp (I * t) * (I * 1)))) t :=
        ((((hasDerivAt_id t).ofReal_comp.const_mul I).cexp).const_mul _).const_mul _
      rw [iteratedDeriv_succ, e, h.deriv, pow_succ]
      ring
  have hgn : ∀ (m : ℕ) R t, ‖iteratedFDeriv ℝ m (g R) t‖ = ‖a R‖ := by
    intro m R t
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hgd, norm_mul, norm_mul, norm_pow, norm_I,
      one_pow, one_mul, norm_exp_I_mul_ofReal, mul_one]
  have e : latticeSeries a = fun k => ∑' R, (g R ∘ L R) k := by
    funext k
    simp only [latticeSeries, Function.comp_apply, hg, hLk]
  rw [e]
  refine contDiff_tsum (v := fun _ R => (1 + latticeWeight R) ^ 2 * ‖a R‖)
    (fun R => ((hgc R).comp (L R).contDiff).of_le (by exact_mod_cast le_top))
    (fun _ _ => ha) fun m R k hm => ?_
  have hm2 : m ≤ 2 := by exact_mod_cast hm
  rw [(L R).iteratedFDeriv_comp_right (hgc R) k (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [hgn, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h1 : (1 : ℝ) ≤ 1 + latticeWeight R := le_add_of_nonneg_right (hw R)
  exact (pow_le_pow_left₀ (norm_nonneg _) ((hLn R).trans (le_add_of_nonneg_left zero_le_one))
    m).trans (pow_le_pow_right₀ h1 hm2)

/-- A lattice series has the period `2π` in every coordinate. -/
theorem latticeSeries_add_two_pi (a : (Fin n → ℤ) → ℂ) (i : Fin n) (k : Fin n → ℝ) :
    latticeSeries a (k + Pi.single i (2 * π)) = latticeSeries a k := by
  refine tsum_congr fun R => ?_
  have e1 : ∑ j, (Pi.single i (2 * π) : Fin n → ℝ) j * R j = (R i : ℝ) * (2 * π) := by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, mul_comm]
  have e : (∑ j, (k + Pi.single i (2 * π) : Fin n → ℝ) j * R j)
      = (∑ j, k j * R j) + (R i : ℝ) * (2 * π) := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, e1]
  have h : exp (I * ((R i : ℝ) * (2 * π) : ℝ)) = 1 := by
    rw [← exp_int_mul_two_pi_mul_I (R i)]
    push_cast
    ring_nf
  rw [e, ofReal_add, mul_add, exp_add, h, mul_one]

end PhysicsMath.Mathematics

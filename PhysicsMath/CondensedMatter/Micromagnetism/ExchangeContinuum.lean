module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.RiemannSum

/-!
# The continuum limit of the exchange energy

A chain of classical unit vectors at distance `a` with the energy `½J Σ |mᵢ - mᵢ₊₁|²`. If the
vectors are the values `mᵢ = m(ia)` of a continuously differentiable function on a length `L`,
the energy divided by `a = L/N` tends to `(J/2) ∫₀^L |m'|²`: the energy is `½Ja ∫ |m'|²` to
leading order. This is where the exchange term of micromagnetism comes from.

## Physical assumptions
The energy of the chain (classical Heisenberg interaction of neighbours) is an input that
describes the model. That the vectors are the values of a smooth function is the assumption of
slowly varying configurations.

Not covered: that the states of low energy of the chain are of this form, and lattices in higher
dimensions.

## Main definitions
- `chainExchangeEnergy J m a N`

## Main results
- `tendsto_chainExchangeEnergy`
-/

@[expose] public section

open MeasureTheory Set Filter Matrix PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.Micromagnetism

/-- The energy `½J Σ_{i<N} |m(ia) - m((i+1)a)|²` of a chain with distance `a`. -/
noncomputable def chainExchangeEnergy (J : ℝ) (m : ℝ → Fin 3 → ℝ) (a : ℝ) (N : ℕ) : ℝ :=
  J / 2 * ∑ i : Fin N,
    (m (i * a) - m ((i + 1) * a)) ⬝ᵥ (m (i * a) - m ((i + 1) * a))

/-- **The continuum limit of the exchange energy.** -/
theorem tendsto_chainExchangeEnergy (J L : ℝ) {m : ℝ → Fin 3 → ℝ} (hm : ContDiff ℝ 1 m) :
    Tendsto (fun N : ℕ => chainExchangeEnergy J m (L / N) N / (L / N)) atTop
      (𝓝 (J / 2 * ∫ x in (0 : ℝ)..L, deriv m x ⬝ᵥ deriv m x)) := by
  have hd : Continuous (deriv m) := hm.continuous_deriv le_rfl
  have hsq : Continuous fun x => deriv m x ⬝ᵥ deriv m x := by
    unfold dotProduct
    fun_prop
  -- the difference quotient as a continuous function of the spacing and the position
  set q : ℝ × (Fin 1 → ℝ) → Fin 3 → ℝ :=
    fun p => ∫ t in (0 : ℝ)..1, deriv m (L * p.2 0 + t * (L * p.1)) with hq
  have hqc : Continuous q :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  have hΦ : Continuous fun p => q p ⬝ᵥ q p := by
    unfold dotProduct
    fun_prop
  have h := (tendsto_cubeRiemannSum_family hΦ).const_mul (J / 2 * L)
  have hlim : J / 2 * L * ∫ y in Icc (0 : Fin 1 → ℝ) 1, q (0, y) ⬝ᵥ q (0, y)
      = J / 2 * ∫ x in (0 : ℝ)..L, deriv m x ⬝ᵥ deriv m x := by
    have h0 : ∀ y : Fin 1 → ℝ, q (0, y) = deriv m (L * y 0) := fun y => by
      simp [hq]
    have h1 : ∫ y in Icc (0 : Fin 1 → ℝ) 1, deriv m (L * y 0) ⬝ᵥ deriv m (L * y 0)
        = ∫ t in Icc (0 : ℝ) 1, deriv m (L * t) ⬝ᵥ deriv m (L * t) := by
      have h2 := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
        (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
        (fun t => deriv m (L * t) ⬝ᵥ deriv m (L * t)) (Icc 0 1)
      have e : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc 0 1 = Icc (0 : Fin 1 → ℝ) 1 := by
        ext y
        simp [Pi.le_def, Fin.forall_fin_one]
      rw [e] at h2
      exact h2
    simp only [h0]
    rw [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      mul_assoc, ← smul_eq_mul L, intervalIntegral.smul_integral_comp_mul_left
        (f := fun x => deriv m x ⬝ᵥ deriv m x), mul_zero, mul_one]
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hstep : ∀ i : ℕ, m ((i + 1) * (L / N)) - m (i * (L / N))
      = (L / N) • q (1 / N, fun _ => i / N) := fun i => by
    have h1 : ∀ t : ℝ, HasDerivAt (fun t => m (i * (L / N) + t * (L / N)))
        ((L / N) • deriv m (i * (L / N) + t * (L / N))) t := fun t => by
      have h2 : HasDerivAt (fun t : ℝ => i * (L / N) + t * (L / N)) (L / N) t := by
        simpa using ((hasDerivAt_id t).mul_const (L / N)).const_add (i * (L / N))
      exact (hm.differentiable one_ne_zero _).hasDerivAt.scomp t h2
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => h1 t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_smul, zero_mul, add_zero, one_mul] at h3
    rw [add_one_mul, ← h3, hq]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    congr 1
    ring
  have hsum : ∑ i : Fin N, (m (i * (L / N)) - m ((i + 1) * (L / N)))
        ⬝ᵥ (m (i * (L / N)) - m ((i + 1) * (L / N)))
      = (L / N) ^ 2 * ∑ x : Fin 1 → Fin N,
          q (1 / N, fun j => (x j : ℝ) / N) ⬝ᵥ q (1 / N, fun j => (x j : ℝ) / N) := by
    rw [Finset.mul_sum, ← (Equiv.funUnique (Fin 1) (Fin N)).sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : (fun j => (x j : ℝ) / N) = fun _ : Fin 1 => ((x default : ℕ) : ℝ) / N := by
      funext j
      rw [Subsingleton.elim j default]
    rw [← neg_sub, neg_dotProduct_neg, Equiv.funUnique_apply, hstep, e, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, sq, mul_assoc]
  rw [chainExchangeEnergy, hsum, pow_one]
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  · field_simp

end PhysicsMath.CondensedMatter.Micromagnetism

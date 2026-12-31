module

public import Mathlib.Algebra.Order.Chebyshev
public import PhysicsMath.QuantumMechanics.Computation.Grover

/-!
# No quantum algorithm searches faster than Grover's

The lower bound of Bennett, Bernstein, Brassard and Vazirani. A computation on a Hilbert space `H`
starts in an arbitrary state `ψ₀`, applies arbitrary unitary operators `U₀, …, U_{T-1}` and calls
the oracle before each of them. The orthogonal projection `Q (some x)` selects the part of the
state in which the oracle is asked about the item `x`, and `Q none` the part in which it is not
asked; the oracle of the marked item `x` changes the sign of the part `Q (some x)`. For
`H = ℂᴺ ⊗ K` these are the projections `|x⟩⟨x| ⊗ 1`, see `markOracle_singleton` for the register
of Grover's search, and `Q none` makes room for queries that are controlled by another register.
No assumption is made on `K`, so measurements with ancillas are covered.

Comparing with the computation in which nothing is marked gives `∑ x, ‖ψˣ - ψ‖² ≤ 4 T²`.

## Physical assumptions
None beyond the postulates of quantum mechanics. That the oracle can be called as a unitary
operator is an input that describes the system.

## Main definitions
- `queryOracle Q x`, `searchRun U O ψ₀`

## Main results
- `sum_norm_sq_searchRun_sub_le`: `∑ x, ‖ψˣ - ψ‖² ≤ 4 T²`
- `sqrt_mul_card_le`: if a measurement at the end names the marked item with a probability at least
  `p`, whichever item it is, then `√(p N) ≤ 1 + 2 T`

## Not covered
Algorithms for more than one marked item; measurements in the middle of the computation (they can
be postponed with ancillas, which is not proved here).

## References
- C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani, *Strengths and Weaknesses of Quantum
  Computing*, SIAM J. Comput. 26, 1510 (1997), doi 10.1137/S0097539796300933
-/

@[expose] public section

open Real

namespace PhysicsMath.QuantumMechanics.Computation

open Foundations Mathematics

variable {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype α]

/-- The oracle of the marked item `x`: it changes the sign of the part `Q (some x)` of the
state. -/
noncomputable def queryOracle (Q : ProjectiveMeasurement H (Option α)) (x : α) : H ≃ₗᵢ[ℂ] H :=
  reflectionOfStarProjection (Q.proj (some x)) (Q.isStarProjection _)

/-- The state of the computation after `t` calls of the oracle `O`, each followed by the unitary
operator `U t`. -/
def searchRun (U : ℕ → H ≃ₗᵢ[ℂ] H) (O : H ≃ₗᵢ[ℂ] H) (ψ₀ : H) : ℕ → H
  | 0 => ψ₀
  | t + 1 => U t (O (searchRun U O ψ₀ t))

omit [CompleteSpace H] in
/-- The computation preserves the norm. -/
theorem norm_searchRun (U : ℕ → H ≃ₗᵢ[ℂ] H) (O : H ≃ₗᵢ[ℂ] H) (ψ₀ : H) (t : ℕ) :
    ‖searchRun U O ψ₀ t‖ = ‖ψ₀‖ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [searchRun, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, ih]

/-- One call of the oracle of `x` moves the computation away from the one without a marked item by
at most twice the weight of the query `x`. -/
theorem norm_searchRun_sub_le (Q : ProjectiveMeasurement H (Option α)) (U : ℕ → H ≃ₗᵢ[ℂ] H)
    (ψ₀ : H) (x : α) (T : ℕ) :
    ‖searchRun U (queryOracle Q x) ψ₀ T - searchRun U (LinearIsometryEquiv.refl ℂ H) ψ₀ T‖
      ≤ 2 * ∑ t ∈ Finset.range T,
          ‖Q.proj (some x) (searchRun U (LinearIsometryEquiv.refl ℂ H) ψ₀ t)‖ := by
  induction T with
  | zero => simp [searchRun]
  | succ T ih =>
    set a := searchRun U (queryOracle Q x) ψ₀ T
    set b := searchRun U (LinearIsometryEquiv.refl ℂ H) ψ₀ T with hb
    have hstep : ‖queryOracle Q x a - b‖ ≤ ‖a - b‖ + 2 * ‖Q.proj (some x) b‖ := by
      have h1 : ‖queryOracle Q x b - b‖ = 2 * ‖Q.proj (some x) b‖ := by
        rw [queryOracle, reflectionOfStarProjection_apply, sub_sub_cancel_left, norm_neg,
          norm_smul, Complex.norm_two]
      rw [← h1, ← (queryOracle Q x).norm_map (a - b), map_sub]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [searchRun, searchRun, ← map_sub, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.coe_refl, id_eq, ← hb, Finset.sum_range_succ, mul_add]
    exact hstep.trans (add_le_add ih le_rfl)

/-- **The computations with and without a marked item stay close**, summed over all items:
`∑ x, ‖ψˣ - ψ‖² ≤ 4 T²`. -/
theorem sum_norm_sq_searchRun_sub_le (Q : ProjectiveMeasurement H (Option α))
    (U : ℕ → H ≃ₗᵢ[ℂ] H) (ψ₀ : State H) (T : ℕ) :
    ∑ x, ‖searchRun U (queryOracle Q x) ψ₀.vec T
        - searchRun U (LinearIsometryEquiv.refl ℂ H) ψ₀.vec T‖ ^ 2 ≤ 4 * (T : ℝ) ^ 2 := by
  set w := fun t => searchRun U (LinearIsometryEquiv.refl ℂ H) ψ₀.vec t
  have hw : ∀ t, ∑ x : α, ‖Q.proj (some x) (w t)‖ ^ 2 ≤ 1 := fun t => by
    have h := Q.sum_norm_sq (w t)
    rw [Fintype.sum_option, norm_searchRun, ψ₀.norm_vec, one_pow] at h
    exact le_of_add_le_of_nonneg_right h.le (sq_nonneg _)
  have hx : ∀ x, ‖searchRun U (queryOracle Q x) ψ₀.vec T - w T‖ ^ 2
      ≤ 4 * T * ∑ t ∈ Finset.range T, ‖Q.proj (some x) (w t)‖ ^ 2 := fun x => by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_searchRun_sub_le Q U ψ₀.vec x T) 2
    refine h.trans ?_
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range T)
      (f := fun t => ‖Q.proj (some x) (w t)‖)
    rw [Finset.card_range] at hcs
    rw [mul_pow]
    linarith
  calc ∑ x, ‖searchRun U (queryOracle Q x) ψ₀.vec T - w T‖ ^ 2
      ≤ ∑ x, 4 * T * ∑ t ∈ Finset.range T, ‖Q.proj (some x) (w t)‖ ^ 2 :=
        Finset.sum_le_sum fun x _ => hx x
    _ = 4 * T * ∑ t ∈ Finset.range T, ∑ x, ‖Q.proj (some x) (w t)‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 4 * T * ∑ t ∈ Finset.range T, (1 : ℝ) := by
        gcongr with t
        exact hw t
    _ = 4 * (T : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- The state of the computation with the marked item `x` after `T` calls. -/
noncomputable def searchState (Q : ProjectiveMeasurement H (Option α)) (U : ℕ → H ≃ₗᵢ[ℂ] H)
    (ψ₀ : State H) (x : α) (T : ℕ) : State H :=
  ⟨searchRun U (queryOracle Q x) ψ₀.vec T, by rw [norm_searchRun, ψ₀.norm_vec]⟩

/-- **The lower bound of Bennett, Bernstein, Brassard and Vazirani**: if after `T` calls of the
oracle a measurement names the marked item `x` with a probability at least `p`, for every `x`,
then `√(p N) ≤ 1 + 2 T`. -/
theorem sqrt_mul_card_le (Q : ProjectiveMeasurement H (Option α)) (U : ℕ → H ≃ₗᵢ[ℂ] H)
    (ψ₀ : State H) (T : ℕ) (M : ProjectiveMeasurement H α) {p : ℝ} {q : α → α → ℝ}
    (hq : ∀ x, IsBornDistribution M (searchState Q U ψ₀ x T) (q x)) (hp : ∀ x, p ≤ q x x) :
    √(p * Fintype.card α) ≤ 1 + 2 * T := by
  set w := searchRun U (LinearIsometryEquiv.refl ℂ H) ψ₀.vec T with hw
  set a : EuclideanSpace ℝ α := WithLp.toLp 2 fun x => ‖M.proj x w‖
  set d : EuclideanSpace ℝ α :=
    WithLp.toLp 2 fun x => ‖searchRun U (queryOracle Q x) ψ₀.vec T - w‖
  have ha : ‖a‖ = 1 := by
    have h : ‖a‖ ^ 2 = 1 := by
      simp only [a, EuclideanSpace.norm_sq_eq, norm_norm]
      rw [M.sum_norm_sq, hw, norm_searchRun, ψ₀.norm_vec, one_pow]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have hd : ‖d‖ ≤ 2 * T := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    simp only [d, EuclideanSpace.norm_sq_eq, norm_norm]
    exact (sum_norm_sq_searchRun_sub_le Q U ψ₀ T).trans_eq (by ring)
  have hx : ∀ x, √p ≤ a x + d x := fun x => by
    have h1 : √p ≤ ‖M.proj x (searchRun U (queryOracle Q x) ψ₀.vec T)‖ := by
      rw [← sqrt_sq (norm_nonneg _)]
      exact sqrt_le_sqrt ((hp x).trans_eq ((hq x).born x))
    have h2 : ‖M.proj x (searchRun U (queryOracle Q x) ψ₀.vec T - w)‖ ≤ d x := by
      have h := M.sum_norm_sq (searchRun U (queryOracle Q x) ψ₀.vec T - w)
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← h]
      exact Finset.single_le_sum
        (f := fun y => ‖M.proj y (searchRun U (queryOracle Q x) ψ₀.vec T - w)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
    refine h1.trans (le_trans ?_ (add_le_add le_rfl h2))
    rw [map_sub]
    exact norm_le_norm_add_norm_sub' _ _
  have hb : √(p * Fintype.card α) ≤ ‖a + d‖ := by
    rw [sqrt_mul' _ (Nat.cast_nonneg _), EuclideanSpace.norm_eq,
      ← sqrt_sq (sqrt_nonneg p), ← sqrt_mul (sq_nonneg _), mul_comm]
    refine sqrt_le_sqrt ?_
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact pow_le_pow_left₀ (sqrt_nonneg _) (hx x) 2
  exact hb.trans ((norm_add_le _ _).trans (by rw [ha]; linarith))

variable [DecidableEq α]

/-- The oracle of Grover's search with one marked item is the oracle considered here, for the
projections `|x⟩⟨x|` of the register. -/
theorem markOracle_singleton (x : α) :
    markOracle {x} = queryOracle (readRegister (some : α → Option α)) x := by
  refine LinearIsometryEquiv.ext fun ψ => PiLp.ext fun y => ?_
  rw [markOracle_apply, queryOracle, reflectionOfStarProjection_apply, PiLp.sub_apply,
    PiLp.smul_apply, readRegister_proj_apply]
  simp only [Finset.mem_singleton, Option.some.injEq, smul_eq_mul]
  split <;> ring

end PhysicsMath.QuantumMechanics.Computation

module

public import PhysicsMath.ClassicalMechanics.Oscillations.NormalModes

/-!
# Stability of the equilibrium

The equilibrium `q = 0` is stable in the sense that every motion stays bounded if and only if the
stiffness matrix `K` is positive definite. If `K(q, q) ≤ 0` for some `q ≠ 0` there is an unbounded
solution. The proof uses a mode with an eigenvalue `μ ≤ 0`, which grows exponentially for `μ < 0`
and linearly for `μ = 0`; these rates are not part of the statements.

## Physical assumptions
- The principle of stationary action, `IsStationary` (from `Lagrangian/Postulates.lean`).

## Not covered
Stability of the equilibrium of the nonlinear system that the quadratic Lagrangian approximates.

## Main results
- `OscillatingSystem.bounded_of_posDef`
- `OscillatingSystem.exists_unbounded_of_nonpos`
- `OscillatingSystem.forall_bounded_iff_posDef`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §23
-/

@[expose] public section

open PhysicsMath.Mathematics Real

namespace PhysicsMath.ClassicalMechanics.Oscillations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace NormalModes

variable {S : OscillatingSystem E} {ι : Type*} [DecidableEq ι] [Fintype ι] (N : NormalModes S ι)

/-- `K(q, q) = ∑ᵢ μᵢ yᵢ²` in normal coordinates. -/
theorem stiffness_self (q : E) :
    S.stiffness q q = ∑ i, N.eigenvalue i * N.basis.repr q i ^ 2 := by
  conv_lhs => arg 2; rw [← N.basis.sum_repr q]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, N.stiffness_apply, N.mass_apply_eq_repr, smul_eq_mul]
  ring

/-- `K` is positive definite if and only if all eigenvalues are positive. -/
theorem posDef_iff_eigenvalue_pos {ι : Type*} [DecidableEq ι] [Finite ι] (N : NormalModes S ι) :
    (∀ q, q ≠ 0 → 0 < S.stiffness q q) ↔ ∀ i, 0 < N.eigenvalue i := by
  have := Fintype.ofFinite ι
  constructor
  · intro h i
    have := h (N.basis i) (N.basis.ne_zero i)
    rwa [N.stiffness_eq, ite_eq_left rfl] at this
  · intro h q hq
    rw [N.stiffness_self]
    have : ∃ i, N.basis.repr q i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hq (N.basis.repr.injective (by ext i; simp [hc i]))
    obtain ⟨i, hi⟩ := this
    exact Finset.sum_pos' (fun j _ => mul_nonneg (h j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (h i) (by positivity)⟩

end NormalModes

namespace OscillatingSystem

variable (S : OscillatingSystem E) [FiniteDimensional ℝ E]

/-- **Stability**: if `K` is positive definite, every solution is bounded. -/
theorem bounded_of_posDef (hK : ∀ q, q ≠ 0 → 0 < S.stiffness q q) {q : ℝ → E}
    (hq : S.IsSolution q) : ∃ C, ∀ t, ‖q t‖ ≤ C := by
  obtain ⟨N⟩ := exists_normalModes S
  have hpos := N.posDef_iff_eigenvalue_pos.1 hK
  obtain ⟨a, b, rfl⟩ := (N.isSolution_iff_cos_sin hpos q).1 hq
  refine ⟨∑ i, (|a i| + |b i|) * ‖N.basis i‖, fun t => (norm_sum_le _ _).trans ?_⟩
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

/-- **Instability**: if `K(q₀, q₀) ≤ 0` for some `q₀ ≠ 0`, in particular if `K` has a negative
eigenvalue, there is an unbounded solution. -/
theorem exists_unbounded_of_nonpos {q₀ : E} (h₀ : q₀ ≠ 0) (hK : S.stiffness q₀ q₀ ≤ 0) :
    ∃ q : ℝ → E, S.IsSolution q ∧ ∀ C, ∃ t, C < ‖q t‖ := by
  obtain ⟨N⟩ := exists_normalModes S
  have : ∃ i, N.eigenvalue i ≤ 0 := by
    by_contra h
    push Not at h
    exact (N.posDef_iff_eigenvalue_pos.2 h q₀ h₀).not_ge hK
  obtain ⟨i, hi⟩ := this
  refine ⟨N.superposition 0 (Pi.single i 1), N.isSolution_superposition _ _, fun C => ?_⟩
  have hsup : ∀ t, N.superposition 0 (Pi.single i 1) t
      = sinMode (N.eigenvalue i) t • N.basis i := by
    intro t
    rw [NormalModes.superposition, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  -- the sine mode grows at least linearly
  have hgrow : ∀ t, 0 ≤ t → t ≤ sinMode (N.eigenvalue i) t := by
    intro t ht
    rcases hi.lt_or_eq with h | h
    · have hk : 0 < √(-N.eigenvalue i) := sqrt_pos.2 (neg_pos.2 h)
      rw [sinMode_of_neg h, le_div_iff₀ hk, mul_comm]
      exact self_le_sinh_iff.2 (mul_nonneg hk.le ht)
    · simp [h]
  have hn : 0 < ‖N.basis i‖ := norm_pos_iff.2 (N.basis.ne_zero i)
  refine ⟨(|C| + 1) / ‖N.basis i‖, ?_⟩
  set t := (|C| + 1) / ‖N.basis i‖ with ht
  have ht0 : 0 ≤ t := by positivity
  rw [hsup, norm_smul, Real.norm_of_nonneg (ht0.trans (hgrow t ht0))]
  calc C < |C| + 1 := (le_abs_self C).trans_lt (lt_add_one _)
    _ = t * ‖N.basis i‖ := by rw [ht, div_mul_cancel₀ _ hn.ne']
    _ ≤ sinMode (N.eigenvalue i) t * ‖N.basis i‖ :=
      mul_le_mul_of_nonneg_right (hgrow t ht0) hn.le

/-- **Every solution is bounded if and only if `K` is positive definite.** -/
theorem forall_bounded_iff_posDef :
    (∀ q, S.IsSolution q → ∃ C, ∀ t, ‖q t‖ ≤ C) ↔ ∀ q, q ≠ 0 → 0 < S.stiffness q q := by
  refine ⟨fun h q₀ h₀ => ?_, fun h q hq => S.bounded_of_posDef h hq⟩
  by_contra hc
  obtain ⟨q, hq, hunb⟩ := S.exists_unbounded_of_nonpos h₀ (not_lt.1 hc)
  obtain ⟨C, hC⟩ := h q hq
  obtain ⟨t, ht⟩ := hunb C
  exact (hC t).not_gt ht

end OscillatingSystem

end PhysicsMath.ClassicalMechanics.Oscillations

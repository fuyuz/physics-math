module

public import PhysicsMath.QuantumMechanics.ManyBody.LiebRobinson

/-!
# The evolved observable is almost local

For a local interaction, `τ_t A` of an operator `A` of the sites `X` is, up to an exponentially
small error, an operator of the sites within distance `r` of `X`: of the sites in the light cone,
if `r` exceeds `(v / μ) |t|`. The approximating operator is the normalized partial trace of `τ_t A`
over the other sites. Finite range is not needed, only `IsLocal`.

## Main definitions
- `neighbourhood X r`: the sites within distance `r` of `X`

## Main results
- `norm_heisenberg_sub_partialTrace_le`: `‖τ_t A - A'‖` is at most the Lieb–Robinson bound
- `exists_isSupportedOn_neighbourhood`: there is such an `A'` supported on `neighbourhood X r`

## References
- S. Bravyi, M. B. Hastings, F. Verstraete, Phys. Rev. Lett. 97, 050401 (2006)
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace PhysicsMath.QuantumMechanics.ManyBody

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [PseudoMetricSpace Λ]
variable {Q : Λ → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)]

open Classical in
/-- The sites within distance `r` of the set `X`. -/
noncomputable def neighbourhood (X : Finset Λ) (r : ℝ) : Finset Λ :=
  univ.filter fun y => ∃ x ∈ X, dist x y ≤ r

/-- `τ_t A` is close to its partial trace over the sites farther than `r` from `X`. -/
theorem norm_heisenberg_sub_partialTrace_le [∀ x, Nonempty (Q x)] (Φ : Interaction Q) {μ s : ℝ}
    (hΦ : Φ.IsLocal μ s) (hμ : 0 ≤ μ) {X : Finset Λ} {A : Op Q} (hA : IsSupportedOn X A) {r : ℝ}
    (hr : 0 ≤ r) (t : ℝ) :
    ‖heisenberg Φ.hamiltonian t A
        - partialTrace (neighbourhood X r) (heisenberg Φ.hamiltonian t A)‖
      ≤ 2 * ‖A‖ * X.card * (Real.exp (2 * s * |t|) - 1) * Real.exp (-μ * r) := by
  refine norm_sub_partialTrace_le fun V hVu hV => ?_
  have hXY : Disjoint X (neighbourhood X r)ᶜ := by
    refine disjoint_left.2 fun x hx hc => mem_compl.1 hc ?_
    exact mem_filter.2 ⟨mem_univ _, x, hx, by rwa [dist_self]⟩
  have hdist : ∀ x ∈ X, ∀ y ∈ (neighbourhood X r)ᶜ, r ≤ dist x y := by
    intro x hx y hy
    by_contra h
    exact mem_compl.1 hy (mem_filter.2 ⟨mem_univ _, x, hx, (not_le.1 h).le⟩)
  have hVn : ‖V‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial (Op Q) with _ | _
    · rw [Subsingleton.elim V 0, norm_zero]
      exact zero_le_one
    · exact (CStarRing.norm_of_mem_unitary hVu).le
  refine (lieb_robinson Φ hΦ hμ hA hV hXY hdist t).trans ?_
  have hnn : 0 ≤ 2 * ‖A‖ * X.card * (Real.exp (2 * s * |t|) - 1) * Real.exp (-μ * r) := by
    rcases X.eq_empty_or_nonempty with rfl | ⟨x, _⟩
    · simp
    have := hΦ.nonneg x
    have h : 0 ≤ Real.exp (2 * s * |t|) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
    positivity
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right hnn hVn)
  ring

/-- **Light-cone approximation**: there is an operator `A'` supported on the sites within distance
`r` of `X` with `‖τ_t A - A'‖ ≤ 2 ‖A‖ |X| (e^{2 s |t|} - 1) e^{-μ r}`. The constants do not depend
on the lattice. -/
theorem exists_isSupportedOn_neighbourhood [∀ x, Nonempty (Q x)] (Φ : Interaction Q) {μ s : ℝ}
    (hΦ : Φ.IsLocal μ s) (hμ : 0 ≤ μ) {X : Finset Λ} {A : Op Q} (hA : IsSupportedOn X A) {r : ℝ}
    (hr : 0 ≤ r) (t : ℝ) :
    ∃ A', IsSupportedOn (neighbourhood X r) A' ∧
      ‖heisenberg Φ.hamiltonian t A - A'‖
        ≤ 2 * ‖A‖ * X.card * (Real.exp (2 * s * |t|) - 1) * Real.exp (-μ * r) :=
  ⟨_, isSupportedOn_partialTrace _, norm_heisenberg_sub_partialTrace_le Φ hΦ hμ hA hr t⟩

end PhysicsMath.QuantumMechanics.ManyBody

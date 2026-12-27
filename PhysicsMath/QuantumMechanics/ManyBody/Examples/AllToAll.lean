module

public import PhysicsMath.QuantumMechanics.ManyBody.Examples.SpinSystem

/-!
# A system without locality: all pairs interact with the same strength

`H = J ∑_{i < j} σᶻ_i σᶻ_j` on `N` spins. Every pair is coupled with the strength `J`, however far
apart the two sites are. A site then has `N - 1` partners, and **no constant `s` independent of `N`
satisfies `IsLocal μ s`**, for any `μ ≥ 0`. So locality is a real restriction: the Lieb–Robinson
theorem of this directory gives no speed for this family. (This statement is about the hypothesis
of the theorem; it does not by itself say how fast information spreads in this model.)

## Main definitions
- `allToAll N J`: the interaction

## Main results
- `not_isLocal_allToAll`: for `J ≠ 0` there is no uniform locality constant
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace PhysicsMath.QuantumMechanics.ManyBody.Examples

open Interaction

variable (N : ℕ)

/-- The pairs of sites `i < j`. -/
abbrev Pair := {p : Site N × Site N // p.1 < p.2}

/-- The two sites of a pair. -/
def pairSupp (p : Pair N) : Finset (Site N) := {p.1.1, p.1.2}

/-- The interaction with the same coupling `J σᶻ_i σᶻ_j` between all pairs of sites. -/
noncomputable def allToAll (J : ℝ) : Interaction (Spins N) :=
  ofTerms (pairSupp N) (fun p => J • (sigmaZ p.1.1 * sigmaZ p.1.2))
    (fun _ => by
      simp only [← Complex.coe_smul]
      exact isSupportedOn_sigmaZ_mul.smul _)
    (fun p => (IsSelfAdjoint.all _).smul (isSelfAdjoint_sigmaZ_mul p.2.ne))

variable {N}

/-- The coupling of two sites has the norm `|J|`. -/
theorem norm_coupling (J : ℝ) (p : Pair N) : ‖J • (sigmaZ p.1.1 * sigmaZ p.1.2)‖ = |J| := by
  have hz : ∀ i : Site N, sigmaZ i ∈ unitary (Op (Spins N)) := by
    intro i
    have h : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitary _ := by
      rw [Unitary.mem_iff, star_eq_conjTranspose]
      constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [Unitary.mem_iff] at h ⊢
    unfold sigmaZ
    rw [← map_star, ← map_mul, ← map_mul, h.1, h.2, map_one]
    exact ⟨rfl, rfl⟩
  rw [norm_smul, Real.norm_eq_abs, CStarRing.norm_of_mem_unitary (mul_mem (hz _) (hz _)), mul_one]

/-- A pair is determined by its two sites. -/
theorem pairSupp_injective : Function.Injective (pairSupp N) := by
  rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h
  have h' : ({a, b} : Set (Site N)) = {c, d} := by
    have := congrArg (fun s : Finset (Site N) => (s : Set (Site N))) h
    simpa [pairSupp] using this
  rcases Set.pair_eq_pair_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd (hab.trans hcd) (lt_irrefl _)

/-- The term of a pair of sites is its coupling. -/
theorem allToAll_term (J : ℝ) (p : Pair N) :
    (allToAll N J).term (pairSupp N p) = J • (sigmaZ p.1.1 * sigmaZ p.1.2) := by
  have h : (univ.filter fun q => pairSupp N q = pairSupp N p) = {p} := by
    ext q
    simp [pairSupp_injective.eq_iff]
  change ∑ q with pairSupp N q = pairSupp N p, J • (sigmaZ q.1.1 * sigmaZ q.1.2) = _
  rw [h, sum_singleton]

/-- Each site has `N - 1` partners, so the sum in the locality condition grows with `N`. -/
theorem le_of_isLocal_allToAll {J μ s : ℝ} (hμ : 0 ≤ μ) (hN : 0 < N)
    (h : (allToAll N J).IsLocal μ s) : ((N - 1 : ℕ) : ℝ) * (2 * |J|) ≤ s := by
  set x : Site N := ⟨0, mem_range.2 hN⟩ with hx
  -- the pairs `(0, j)`
  set P : Finset (Pair N) := univ.filter fun p => p.1.1 = x with hP
  have hcard : N - 1 ≤ P.card := by
    have h1 : (univ.erase x).card = N - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe, card_range]
    rw [← h1]
    refine card_le_card_of_surjOn (fun p => p.1.2) fun j hj => ?_
    have hjx : j ≠ x := (mem_erase.1 hj).1
    have hlt : x < j := by
      change 0 < j.1
      exact Nat.pos_of_ne_zero fun h0 => hjx (Subtype.ext h0)
    exact ⟨⟨(x, j), hlt⟩, by simp [hP], rfl⟩
  have hsub : P.image (pairSupp N) ⊆ univ.filter fun Z => x ∈ Z := by
    intro Z hZ
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hZ
    have hp1 : p.1.1 = x := (mem_filter.1 hp).2
    simp [pairSupp, hp1]
  have hterm : ∀ p : Pair N,
      2 * |J| ≤ ‖(allToAll N J).term (pairSupp N p)‖ * weight μ (pairSupp N p) := by
    intro p
    rw [allToAll_term, norm_coupling, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hc : (pairSupp N p).card = 2 := card_pair p.2.ne
    rw [weight, hc, Nat.cast_ofNat]
    exact le_mul_of_one_le_right zero_le_two
      (Real.one_le_exp (mul_nonneg hμ Metric.diam_nonneg))
  calc ((N - 1 : ℕ) : ℝ) * (2 * |J|) ≤ P.card * (2 * |J|) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (by positivity)
    _ ≤ ∑ p ∈ P, ‖(allToAll N J).term (pairSupp N p)‖ * weight μ (pairSupp N p) := by
        rw [← nsmul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun p _ => hterm p
    _ = ∑ Z ∈ P.image (pairSupp N), ‖(allToAll N J).term Z‖ * weight μ Z :=
        (sum_image (f := fun Z => ‖(allToAll N J).term Z‖ * weight μ Z)
          pairSupp_injective.injOn).symm
    _ ≤ ∑ Z with x ∈ Z, ‖(allToAll N J).term Z‖ * weight μ Z :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          mul_nonneg (norm_nonneg _) (weight_nonneg _ _)
    _ ≤ s := h x

/-- **No locality**: for `J ≠ 0` and any `μ ≥ 0` there is no constant `s` such that the
interaction between all pairs is local with strength `s` for every number of spins. -/
theorem not_isLocal_allToAll {J μ : ℝ} (hJ : J ≠ 0) (hμ : 0 ≤ μ) :
    ¬∃ s, ∀ N, (allToAll N J).IsLocal μ s := by
  rintro ⟨s, hs⟩
  have hJ' : 0 < 2 * |J| := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (s / (2 * |J|))
  have h := le_of_isLocal_allToAll hμ n.succ_pos (hs (n + 1))
  rw [Nat.succ_sub_one] at h
  rw [div_lt_iff₀ hJ'] at hn
  linarith

end PhysicsMath.QuantumMechanics.ManyBody.Examples

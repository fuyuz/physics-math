module

public import PhysicsMath.Mathematics.PurityBootstrap
public import PhysicsMath.Mathematics.PurityGap
public import PhysicsMath.QuantumMechanics.ManyBody.FiniteSizeCriterion.Chain

/-!
# The finite size criterion for a gap

For a chain with reflection positive bond terms (`ReflectionBonds`) let
`Z(L, β) = tr exp (-β H_L)` be the partition function of the ring of `2L` units. It is a sum of
powers in two ways: in the direction of time, `Z = ∑_b (e^(-E_b))^β`, and in the direction of
space, `Z = ∑_a s_a^L`. The bootstrap between the two directions (`PurityBootstrap`) gives:

**If for some `L₀ ≥ 1`, `β₀ > 0` and `0 < u ≤ 1/100`, `Z(2L₀, β₀) ≥ (1-u) Z(L₀, β₀)²` and
`Z(2L₀, 2β₀) ≥ (1-u) Z(2L₀, β₀)²`, then for every `L ≥ 2L₀` the ring of `2L` units has a unique
ground state and a gap of at least `β₀⁻¹ log ((1-5u)/(5u))` above it.**

The assumption involves the rings of `2L₀` and `4L₀` units only. No common ground state of the
bond terms is needed, in contrast to Knabe's criterion.

## Physical assumptions
None beyond the postulates of quantum mechanics. The Hamiltonian describes the system.

## Main results
- `ReflectionBonds.isBootstrapArray_partitionSum`
- `ReflectionBonds.exists_isolated`: the gap for the eigenvalues
- `ReflectionBonds.exists_isGroundStateWithGap`: **the criterion**
- `ReflectionBonds.card_eigenvalues_lt`: one level below `E₀ + γ`

## Not covered
Rings of an odd number of units, and rings with fewer than `4L₀` units. Open chains.

## References
- T. Grover, *Extensions of the Haldane gap proof: higher dimensions, near degeneracy, fermions
  and tensor-network states*, arXiv:2611.07400 (2026)
- OpenAI, *The periodic spin-one Haldane gap*, preprint (24 September 2026),
  https://github.com/openai/math (family 268)
- S. Lu, *Bridging Gaps with Tensor Networks: From the Haldane Gap and Beyond*,
  arXiv:2611.11049 (2026)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.ManyBody.ReflectionBonds

open Matrix Finset Real PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.Canonical
open scoped ComplexOrder

variable {ι K K' : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype K] [Fintype K']
  (B : ReflectionBonds ι K K')

/-- The partition functions `Z(L, 2^j β₀)` satisfy the inequalities of the bootstrap in the length
`L` and in the level `j` of the inverse temperature. -/
theorem isBootstrapArray_partitionSum {β₀ : ℝ} (hβ : 0 < β₀) :
    IsBootstrapArray fun L j => B.partitionSum (2 ^ j * β₀) L := by
  refine ⟨fun j => B.isPowerSumLike_partitionSum (by positivity), ?_, ?_⟩
  all_goals
    intro L hL j
    have : NeZero L := ⟨by omega⟩
    simp only [B.partitionSum_eq, partitionFunction]
    set E := (B.isHermitian_hamiltonian L).eigenvalues with hE
    set w : (ZMod L → ι × ι) → ℝ := fun i => exp (-(2 ^ j * β₀) * E i) with hw
    have h1 : ∑ i, exp (-(2 ^ (j + 1) * β₀) * E i) = ∑ i, w i ^ 2 :=
      sum_congr rfl fun i _ => by
        rw [hw, ← exp_natCast_mul, pow_succ]
        push_cast
        ring_nf
  · rw [h1]
    exact sum_sq_le_sq_sum_of_nonneg fun i _ => (exp_pos _).le
  · have h2 : ∑ i, exp (-(2 ^ (j + 2) * β₀) * E i) = ∑ i, w i ^ 4 :=
      sum_congr rfl fun i _ => by
        rw [hw, ← exp_natCast_mul, pow_add]
        push_cast
        ring_nf
    rw [h1, h2]
    exact sq_sum_sq_sub_sum_pow_four_le _ fun i _ => (exp_pos _).le

/-- **The criterion, for the eigenvalues**: under the assumption on the rings of `2L₀` and `4L₀`
units, for every `L ≥ 2L₀` one level of the ring of `2L` units lies at least
`β₀⁻¹ log ((1-5u)/(5u))` below all others, counted with multiplicities. -/
theorem exists_isolated {β₀ u : ℝ} (hβ : 0 < β₀) (hu0 : 0 < u) (hu : u ≤ 1 / 100) {L₀ : ℕ}
    (hL₀ : 1 ≤ L₀)
    (hS : (1 - u) * B.partitionSum β₀ L₀ ^ 2 ≤ B.partitionSum β₀ (2 * L₀))
    (hT : (1 - u) * B.partitionSum β₀ (2 * L₀) ^ 2 ≤ B.partitionSum (2 * β₀) (2 * L₀))
    (L : ℕ) [NeZero L] (hL : 2 * L₀ ≤ L) :
    ∃ i₀, ∀ i ≠ i₀,
      (B.isHermitian_hamiltonian L).eigenvalues i₀ + β₀⁻¹ * log ((1 - 5 * u) / (5 * u))
        ≤ (B.isHermitian_hamiltonian L).eigenvalues i := by
  have hpure : IsPureAt (fun L j => B.partitionSum (2 ^ j * β₀) L) u L₀ 0 :=
    ⟨by simpa only [pow_zero, one_mul] using hS,
      by simpa only [pow_zero, one_mul, zero_add, pow_one] using hT⟩
  obtain ⟨j, hj⟩ :=
    hpure.exists_level (B.isBootstrapArray_partitionSum hβ) hL₀ hu0.le hu hL
  refine exists_isolated_of_purity (N := 2 ^ j) (x := 5 * u) hβ (by positivity) (by linarith)
    (by positivity) ?_
  have h2 : ∑ i, exp (-(2 ^ (j + 1) * β₀) * (B.isHermitian_hamiltonian L).eigenvalues i)
      = ∑ i, exp (-(2 ^ j * β₀) * (B.isHermitian_hamiltonian L).eigenvalues i) ^ 2 :=
    sum_congr rfl fun i _ => by
      rw [← exp_natCast_mul, pow_succ]
      push_cast
      ring_nf
  simp only [B.partitionSum_eq, partitionFunction] at hj
  rw [h2] at hj
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hj

/-- **The finite size criterion**: under the assumption on the rings of `2L₀` and `4L₀` units,
every ring of `2L ≥ 4L₀` units has a ground state `ψ` of energy `E₀` such that every vector
orthogonal to `ψ` has a mean energy of at least `E₀ + γ`, `γ = β₀⁻¹ log ((1-5u)/(5u))`. -/
theorem exists_isGroundStateWithGap {β₀ u : ℝ} (hβ : 0 < β₀) (hu0 : 0 < u) (hu : u ≤ 1 / 100)
    {L₀ : ℕ} (hL₀ : 1 ≤ L₀)
    (hS : (1 - u) * B.partitionSum β₀ L₀ ^ 2 ≤ B.partitionSum β₀ (2 * L₀))
    (hT : (1 - u) * B.partitionSum β₀ (2 * L₀) ^ 2 ≤ B.partitionSum (2 * β₀) (2 * L₀))
    (L : ℕ) [NeZero L] (hL : 2 * L₀ ≤ L) :
    ∃ E₀ ψ, IsGroundStateWithGap (B.hamiltonian L) E₀
      (β₀⁻¹ * log ((1 - 5 * u) / (5 * u))) ψ := by
  obtain ⟨i₀, h⟩ := B.exists_isolated hβ hu0 hu hL₀ hS hT L hL
  exact ⟨_, Mathematics.exists_isGroundStateWithGap (B.isHermitian_hamiltonian L) h⟩

/-- The gap of the criterion is positive. -/
theorem criterion_gap_pos {β₀ u : ℝ} (hβ : 0 < β₀) (hu0 : 0 < u) (hu : u ≤ 1 / 100) :
    0 < β₀⁻¹ * log ((1 - 5 * u) / (5 * u)) :=
  mul_pos (inv_pos.2 hβ) (log_pos ((one_lt_div (by positivity)).2 (by linarith)))

/-- **One level below `E₀ + γ`**: under the assumption of the criterion, exactly one eigenvalue of
the ring of `2L ≥ 4L₀` units, counted with its multiplicity, lies below `E₀ + γ`. -/
theorem card_eigenvalues_lt {β₀ u : ℝ} (hβ : 0 < β₀) (hu0 : 0 < u) (hu : u ≤ 1 / 100) {L₀ : ℕ}
    (hL₀ : 1 ≤ L₀)
    (hS : (1 - u) * B.partitionSum β₀ L₀ ^ 2 ≤ B.partitionSum β₀ (2 * L₀))
    (hT : (1 - u) * B.partitionSum β₀ (2 * L₀) ^ 2 ≤ B.partitionSum (2 * β₀) (2 * L₀))
    (L : ℕ) [NeZero L] (hL : 2 * L₀ ≤ L) :
    ∃ i₀, #{i | (B.isHermitian_hamiltonian L).eigenvalues i
      < (B.isHermitian_hamiltonian L).eigenvalues i₀
        + β₀⁻¹ * log ((1 - 5 * u) / (5 * u))} = 1 := by
  obtain ⟨i₀, h⟩ := B.exists_isolated hβ hu0 hu hL₀ hS hT L hL
  exact ⟨i₀, card_eigenvalues_lt_of_isolated (B.isHermitian_hamiltonian L)
    (criterion_gap_pos hβ hu0 hu) h⟩

end PhysicsMath.QuantumMechanics.ManyBody.ReflectionBonds

module

public import PhysicsMath.CondensedMatter.QuantumSpins.LiebSchultzMattis
public import PhysicsMath.CondensedMatter.QuantumSpins.WeaklyCoupled.SpinUnits
public import PhysicsMath.QuantumMechanics.ManyBody.FiniteSizeCriterion.Criterion

/-!
# The finite size criterion for the Heisenberg ring

The antiferromagnetic Heisenberg ring of `2L` spins `s = n/2` is a chain of units with one spin
each, mirrored by time reversal, `-S · S' = ∑_a S^a ⊗ (Θ S'^a Θ⁻¹)`. So it is reflection positive
for every spin, and the finite size criterion applies: **the partition functions of the rings of
`2 L₀` and `4 L₀` sites decide the existence of a gap for all rings of at least `4 L₀` sites.**

For half-odd-integer spin the assumption of the criterion can never hold, since by the theorem of
Lieb, Schultz and Mattis there is no unique ground state with a gap.

## Physical assumptions
None beyond the postulates of quantum mechanics. The Hamiltonian describes the system.

## Main definitions
- `ringSites`: the sites `ℤ/2L` as `L` pairs of neighbours
- `ringPartition n J β N`: `tr exp (-β H)` for the ring of `N` sites

## Main results
- `heisenberg_ring_gap`: **the finite size criterion for the Heisenberg ring**
- `not_heisenberg_ring_purity_of_odd`: for half-odd-integer spin the assumption never holds

## Not covered
Whether the assumption holds for spin `1`: a preprint of OpenAI (24 September 2026) reports a
verification by large numerical computations with error bounds, which would prove Haldane's
conjecture that the Heisenberg chain of spin `1` has a gap. This is not checked here; no statement
about spin `1` is made beyond the conditional one. Rings of an odd number of sites.

## References
- OpenAI, *The periodic spin-one Haldane gap*, preprint (24 September 2026),
  https://github.com/openai/math (family 268)
- T. Grover, *Extensions of the Haldane gap proof: higher dimensions, near degeneracy, fermions
  and tensor-network states*, arXiv:2611.07400 (2026)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumSpins

open Matrix Finset Real PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.Mathematics
  PhysicsMath.StatisticalMechanics.Canonical
open scoped ComplexOrder

/-! ### The sites of the ring -/

section Sites

variable {L : ℕ} [NeZero L]

/-- Every site of the ring of `2L` sites is `2j + b` for exactly one `j ∈ ℤ/L` and `b < 2`. -/
theorem bijective_ringSite : Function.Bijective
    fun p : ZMod L × Fin 2 => ((2 * p.1.val + p.2.val : ℕ) : ZMod (2 * L)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun p q h => ?_, by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin, mul_comm]⟩
  have hlt : ∀ r : ZMod L × Fin 2, 2 * r.1.val + r.2.val < 2 * L := fun r => by
    have := r.1.val_lt
    have := r.2.isLt
    omega
  have h1 := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (hlt p), ZMod.val_natCast_of_lt (hlt q)] at h1
  have := p.2.isLt
  have := q.2.isLt
  exact Prod.ext (ZMod.val_injective L (by omega)) (Fin.ext (by omega))

/-- The sites of the ring of `2L` sites as `L` pairs: `(j, b)` is the site `2j + b`. -/
noncomputable def ringSites : ZMod L × Fin 2 ≃ ZMod (2 * L) :=
  Equiv.ofBijective _ bijective_ringSite

/-- `(j, b)` is the site `2j + b`. -/
theorem ringSites_apply (j : ZMod L) (b : Fin 2) :
    ringSites (j, b) = ((2 * j.val + b.val : ℕ) : ZMod (2 * L)) := rfl

/-- The second site of a pair is the neighbour of the first one. -/
theorem ringSites_add_one_left (j : ZMod L) : ringSites (j, 0) + 1 = ringSites (j, 1) := by
  rw [ringSites_apply, ringSites_apply, Fin.val_zero, Fin.val_one]
  push_cast
  ring

/-- The first site of the next pair is the neighbour of the second site of a pair. -/
theorem ringSites_add_one_right (j : ZMod L) : ringSites (j, 1) + 1 = ringSites (j + 1, 0) := by
  rw [ringSites_apply, ringSites_apply, Fin.val_zero, Fin.val_one]
  have h : 2 * (j + 1).val = (2 * (j.val + 1)) % (2 * L) := by
    rw [Nat.mul_mod_mul_left, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  rw [add_zero, h, ZMod.natCast_mod]
  push_cast
  ring

/-- A sum over the ring is a sum over the pairs. -/
theorem sum_ringSites {M : Type*} [AddCommMonoid M] (F : ZMod (2 * L) → M) :
    ∑ x, F x = ∑ j : ZMod L, F (ringSites (j, 0)) + ∑ j : ZMod L, F (ringSites (j, 1)) := by
  rw [← ringSites.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, sum_add_distrib]

end Sites

/-! ### The ring as a chain of units -/

variable (n : ℕ) (J : ℝ) {L : ℕ} [NeZero L]

/-- The Heisenberg ring as a chain of units of one spin. -/
noncomputable def ringBonds :
    ReflectionBonds (Config fun _ : Unit => Fin (n + 1)) (↥(univ : Finset Unit) × Fin 3)
      (↥(univ : Finset Unit) × Fin 3) :=
  spinBonds n 0 isHermitian_zero (Equiv.refl Unit) univ univ J

/-- The sites of the spins of the units. -/
noncomputable def ringUnitSites : ZMod L × Fin 2 × Unit ≃ ZMod (2 * L) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit (Fin 2))).trans ringSites

/-- The chain of units is the Heisenberg ring of `2L` sites. -/
theorem ringBonds_hamiltonian_submatrix (hJ : 0 ≤ J) :
    ((ringBonds n J).hamiltonian L).submatrix (pairConfig n ringUnitSites)
        (pairConfig n ringUnitSites)
      = heisenberg n (ringCoupling (L := 2 * L) J) := by
  have h0 : (ringBonds n J).pairOnSite = 0 := by
    simp only [ringBonds, spinBonds, ReflectionBonds.pairOnSite, map_zero, zero_kronecker,
      kronecker_zero, add_zero]
  have hD : (∑ j : ZMod L, onSite (Q := fun _ =>
        (Config fun _ : Unit => Fin (n + 1)) × Config fun _ : Unit => Fin (n + 1)) j
        (ringBonds n J).pairOnSite).submatrix (pairConfig n (ringUnitSites (L := L)))
        (pairConfig n ringUnitSites) = 0 := by
    simp only [h0, map_zero, sum_const_zero, submatrix_zero, Pi.zero_apply]
  have hl : ∀ j : ZMod L, ringUnitSites (j, 0, ()) = ringSites (j, 0) := fun _ => rfl
  have hr : ∀ j : ZMod L, ringUnitSites (j, 1, ()) = ringSites (j, 1) := fun _ => rfl
  rw [ringBonds, spinBonds_hamiltonian_submatrix n _ _ _ _ _ hJ, ← ringBonds, hD, zero_add,
    heisenberg_ringCoupling, sum_ringSites, smul_add]
  congr 2
  · refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_unique, Equiv.refl_apply, ringSites_add_one_left]
    rfl
  · refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_unique, Equiv.refl_apply, ringSites_add_one_right, spinDot_comm]
    rfl

/-- The **partition function** `tr exp (-β H)` of the Heisenberg ring of `N` sites. -/
noncomputable def ringPartition (β : ℝ) (N : ℕ) [NeZero N] : ℝ :=
  partitionFunction (isHermitian_heisenberg n (ringCoupling (L := N) J)).eigenvalues β

/-- The partition function of the chain of units is that of the ring of `2L` sites. -/
theorem partitionSum_ringBonds (hJ : 0 ≤ J) (β : ℝ) :
    (ringBonds n J).partitionSum β L = ringPartition n J β (2 * L) := by
  have h := ringBonds_hamiltonian_submatrix n J (L := L) hJ
  have hH := (ringBonds n J).isHermitian_hamiltonian L
  have h' := sum_eigenvalues_submatrix_equiv hH (pairConfig n (ringUnitSites (L := L)))
    (hH.submatrix _) fun E => exp (-β * E)
  rw [ReflectionBonds.partitionSum_eq, ringPartition, partitionFunction, partitionFunction, ← h']
  congr 1
  funext i
  congr 3

/-- **The finite size criterion for the Heisenberg ring** of spins `n/2`: if for some `L₀`, `β₀`
and `u ≤ 1/100` the rings of `2L₀` and `4L₀` sites satisfy `Z(4L₀, β₀) ≥ (1-u) Z(2L₀, β₀)²` and
`Z(4L₀, 2β₀) ≥ (1-u) Z(4L₀, β₀)²`, then every ring of `2L ≥ 4L₀` sites has a unique ground state
and a gap of at least `β₀⁻¹ log ((1-5u)/(5u))` above it. -/
theorem heisenberg_ring_gap (hJ : 0 ≤ J) {β₀ u : ℝ} (hβ : 0 < β₀) (hu0 : 0 < u)
    (hu : u ≤ 1 / 100) (L₀ : ℕ) [NeZero L₀]
    (hS : (1 - u) * ringPartition n J β₀ (2 * L₀) ^ 2 ≤ ringPartition n J β₀ (2 * (2 * L₀)))
    (hT : (1 - u) * ringPartition n J β₀ (2 * (2 * L₀)) ^ 2
      ≤ ringPartition n J (2 * β₀) (2 * (2 * L₀)))
    (L : ℕ) [NeZero L] (hL : 2 * L₀ ≤ L) :
    ∃ E₀ ψ, IsGroundStateWithGap (heisenberg n (ringCoupling (L := 2 * L) J)) E₀
      (β₀⁻¹ * log ((1 - 5 * u) / (5 * u))) ψ := by
  have h := partitionSum_ringBonds n J (L := L₀) hJ β₀
  have h' := partitionSum_ringBonds n J (L := 2 * L₀) hJ
  obtain ⟨E₀, ψ, hg⟩ := (ringBonds n J).exists_isGroundStateWithGap hβ hu0 hu
    (Nat.one_le_iff_ne_zero.2 (NeZero.ne L₀)) (by rwa [h, h']) (by rwa [h', h']) L hL
  refine ⟨E₀, ψ ∘ pairConfig n ringUnitSites, ?_⟩
  rw [← ringBonds_hamiltonian_submatrix n J hJ]
  exact hg.submatrix _

/-- **For half-odd-integer spin the assumption of the criterion never holds**: a gap that does not
depend on the length would contradict the theorem of Lieb, Schultz and Mattis. -/
theorem not_heisenberg_ring_purity_of_odd (hn : Odd n) (hJ : 0 ≤ J) {β₀ u : ℝ} (hβ : 0 < β₀)
    (hu0 : 0 < u) (hu : u ≤ 1 / 100) (L₀ : ℕ) [NeZero L₀]
    (hS : (1 - u) * ringPartition n J β₀ (2 * L₀) ^ 2 ≤ ringPartition n J β₀ (2 * (2 * L₀))) :
    ¬(1 - u) * ringPartition n J β₀ (2 * (2 * L₀)) ^ 2
      ≤ ringPartition n J (2 * β₀) (2 * (2 * L₀)) := by
  intro hT
  set γ := β₀⁻¹ * log ((1 - 5 * u) / (5 * u)) with hγdef
  have hγ : 0 < γ := ReflectionBonds.criterion_gap_pos hβ hu0 hu
  set c : ℝ := 2 * π ^ 2 * J * (n / 2 * (n / 2 + 1)) with hc
  have hc0 : 0 ≤ c := by positivity
  -- a ring so long that the bound of Lieb, Schultz and Mattis lies below the gap
  obtain ⟨M, hM⟩ := exists_nat_gt (c / γ)
  set L := 2 * L₀ + M with hLdef
  have : NeZero L := ⟨by
    have := NeZero.ne L₀
    omega⟩
  obtain ⟨E₀, ψ, hg⟩ := heisenberg_ring_gap n J hJ hβ hu0 hu L₀ hS hT L (by omega)
  have hH := isHermitian_heisenberg n (ringCoupling (L := 2 * L) J)
  have hψ : IsUniqueGroundState (heisenberg n (ringCoupling (L := 2 * L) J)) E₀ ψ :=
    ⟨hg.normalized, hg.eigen, hg.posSemidef hH hγ.le, fun v hv => hg.eq_smul hH hγ hv⟩
  obtain ⟨E', hlt, hle, v, hv0, hv⟩ :=
    liebSchultzMattis_gap n (even_two_mul L) hn hJ hψ
  have horth : star ψ ⬝ᵥ v = 0 := by
    have h1 : star ψ ⬝ᵥ (heisenberg n (ringCoupling (L := 2 * L) J) *ᵥ v)
        = (E₀ : ℂ) * (star ψ ⬝ᵥ v) := by
      have h2 : star ψ ᵥ* heisenberg n (ringCoupling (L := 2 * L) J)
          = star (heisenberg n (ringCoupling (L := 2 * L) J) *ᵥ ψ) := by
        rw [star_mulVec, hH.eq]
      rw [dotProduct_mulVec, h2, hg.eigen, star_smul, smul_dotProduct, Complex.star_def,
        Complex.conj_ofReal, smul_eq_mul]
    rw [hv, dotProduct_smul, smul_eq_mul] at h1
    by_contra h3
    exact hlt.ne' (Complex.ofReal_injective (mul_right_cancel₀ h3 h1))
  have hpos : 0 < (star v ⬝ᵥ v).re :=
    (Complex.pos_iff.1 (dotProduct_star_self_pos_iff.2 hv0)).1
  have h1 := hg.above v horth
  rw [hv, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at h1
  have h2 : E₀ + γ ≤ E' := le_of_mul_le_mul_right h1 hpos
  have h3 : c / (2 * L : ℕ) < γ := by
    have hL0 : (0 : ℝ) < ((2 * L : ℕ) : ℝ) :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne (2 * L)))
    have hML : (M : ℝ) ≤ ((2 * L : ℕ) : ℝ) := by exact_mod_cast (show M ≤ 2 * L by omega)
    rw [div_lt_iff₀ hL0, mul_comm]
    rw [div_lt_iff₀ hγ] at hM
    exact hM.trans_le (mul_le_mul_of_nonneg_right hML hγ.le)
  rw [← hc] at hle
  linarith

end PhysicsMath.CondensedMatter.QuantumSpins

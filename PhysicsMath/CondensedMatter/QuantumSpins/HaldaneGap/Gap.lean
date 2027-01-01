module

public import PhysicsMath.CondensedMatter.QuantumSpins.HaldaneGap.FourSpins
public import PhysicsMath.CondensedMatter.QuantumSpins.HaldaneGap.GroundStates
public import PhysicsMath.Mathematics.KnabeCriterion

/-!
# The energy gap of the AKLT chain

On every ring of `N ≥ 4` spins `1` the AKLT Hamiltonian satisfies `H² ≥ (1/6) H`. The ground state
is unique (`GroundStates.lean`), and every state orthogonal to it has at least the energy `1/6`,
**uniformly in the length of the ring**. The proof is Knabe's: on four neighbouring spins the three
bonds satisfy `h² ≥ (4/9) h`, and `4/9 > 1/3` gives `H² ≥ (3/2) (4/9 - 1/3) H`.

This is the opposite of what happens for spins one half: by the theorem of Lieb, Schultz and Mattis
(`LiebSchultzMattis.lean`) a Heisenberg ring of length `L` with a unique ground state has a further
state within `C/L` above it. That chains of integer spins differ was Haldane's prediction (1983).
The AKLT Hamiltonian is the Heisenberg Hamiltonian with an added biquadratic term. For the
Heisenberg chain of spins `1` itself the argument below does not work, because its bond terms do
not have a common ground state; a computer-assisted proof of its gap was published only in 2026
(see Lu, who verifies and sharpens it). The reduction of such a gap to two short rings is in
`WeaklyCoupled/Ring.lean`.

## Physical assumptions
None beyond the postulates of quantum mechanics; the Hamiltonian describes the system.

## Main results
- `posSemidef_akltHamiltonian_sq_sub`: `H² ≥ H/6`
- `akltHamiltonian_eigenvalue_eq_zero_or_le`: no energy in `(0, 1/6)`
- `akltHamiltonian_gap`: `⟨ψ, H ψ⟩ ≥ (1/6) ⟨ψ, ψ⟩` for `ψ` orthogonal to the AKLT state

## Not covered
The best constant: numerically the gap of long rings is `0.350`.

## References
- F. D. M. Haldane, *Nonlinear Field Theory of Large-Spin Heisenberg Antiferromagnets:
  Semiclassically Quantized Solitons of the One-Dimensional Easy-Axis Néel State*, Phys. Rev. Lett.
  50, 1153 (1983)
- I. Affleck, T. Kennedy, E. H. Lieb, H. Tasaki, *Rigorous results on valence-bond ground states in
  antiferromagnets*, Phys. Rev. Lett. 59, 799 (1987)
- I. Affleck, T. Kennedy, E. H. Lieb, H. Tasaki, *Valence bond ground states in isotropic quantum
  antiferromagnets*, Commun. Math. Phys. 115, 477 (1988)
- S. Knabe, *Energy gaps and elementary excitations for certain VBS-quantum antiferromagnets*, J.
  Stat. Phys. 52, 627 (1988)
- S. Lu, *Bridging Gaps with Tensor Networks: From the Haldane Gap and Beyond*, arXiv:2611.11049
  (2026)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.Mathematics

/-- Three neighbouring bonds of a ring of at least four sites have the gap of four spins. -/
private theorem posSemidef_akltWindow (N : ℕ) (x : ZMod (N + 4)) :
    ((∑ k ∈ range 3, akltBond (Λ := ZMod (N + 4)) (x + k) (x + k + 1))
        * (∑ k ∈ range 3, akltBond (x + k) (x + k + 1))
      - ((4 / 9 : ℝ) : ℂ) • ∑ k ∈ range 3, akltBond (x + k) (x + k + 1)).PosSemidef := by
  set f : Fin 4 → ZMod (N + 4) := fun k => x + (k : ℕ) with hf
  have hinj : Function.Injective f := by
    intro i j h
    have h' := add_left_cancel h
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (by omega : (i : ℕ) < N + 4),
      Nat.mod_eq_of_lt (by omega : (j : ℕ) < N + 4)] at h'
    exact Fin.ext h'
  have h : embedSites hinj akltFourSpins
      = ∑ k ∈ range 3, akltBond (x + k) (x + k + 1) := by
    rw [akltFourSpins, map_sum, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ => ?_
    rw [embedSites_akltBond hinj Fin.castSucc_lt_succ.ne]
    simp only [hf, Fin.val_castSucc, Fin.val_succ, Nat.cast_add_one, add_assoc]
  have h49 : ((4 / 9 : ℝ) : ℂ) = 4 / 9 := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_ofNat]
  have hpos := map_nonneg (embedSites (n := 2) hinj) posSemidef_akltFourSpins.nonneg
  rw [map_sub, map_mul, map_smul, h, nonneg_iff_posSemidef] at hpos
  rwa [h49]

/-- **The gap of the AKLT chain**: `H² ≥ (1/6) H` on every ring of at least four spins `1`. -/
theorem posSemidef_akltHamiltonian_sq_sub (N : ℕ) :
    (akltHamiltonian (N + 4) * akltHamiltonian (N + 4)
      - (6⁻¹ : ℂ) • akltHamiltonian (N + 4)).PosSemidef := by
  have : Fact (1 < N + 4) := ⟨by omega⟩
  have hne : ∀ i : ZMod (N + 4), i ≠ i + 1 := fun i => left_eq_add.not.2 one_ne_zero
  have h := posSemidef_knabe (N := N + 4) (n := 3) (by omega) (by omega)
    (fun i => akltBond (Λ := ZMod (N + 4)) i (i + 1)) (fun i => isHermitian_akltBond _ _)
    (fun i => akltBond_mul_self (hne i)) (fun i j h1 h2 => ?_) (posSemidef_akltWindow N)
  · have h6 : ((((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) * (4 / 9 - 1 / ((3 : ℕ) : ℝ)) : ℝ) : ℂ)
        = 6⁻¹ := by
      rw [show ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) * (4 / 9 - 1 / ((3 : ℕ) : ℝ)) = 6⁻¹ by
        norm_num, Complex.ofReal_inv, Complex.ofReal_ofNat]
    rw [h6] at h
    exact h
  · rcases eq_or_ne i j with rfl | hij
    · exact Commute.refl _
    exact commute_akltBond hij h2 (Ne.symm h1) fun e => hij (add_right_cancel e)

/-- **No energy of the AKLT ring lies in `(0, 1/6)`.** -/
theorem akltHamiltonian_eigenvalue_eq_zero_or_le (N : ℕ) {E : ℝ}
    {v : Config (fun _ : Fin (N + 4) => Fin (2 + 1)) → ℂ} (hv : v ≠ 0)
    (h : akltHamiltonian (N + 4) *ᵥ v = (E : ℂ) • v) : E = 0 ∨ 6⁻¹ ≤ E := by
  refine eq_zero_or_le_of_posSemidef_sq_sub (posSemidef_akltHamiltonian _) ?_ hv h
  rw [Complex.ofReal_inv, Complex.ofReal_ofNat]
  exact posSemidef_akltHamiltonian_sq_sub N

/-- **The energy gap of the AKLT chain**: on every ring of at least four spins `1`, a state
orthogonal to the ground state has at least the energy `1/6`. -/
theorem akltHamiltonian_gap (N : ℕ) {ψ : Config (fun _ : Fin (N + 4) => Fin (2 + 1)) → ℂ}
    (hψ : star (akltState (N + 4)) ⬝ᵥ ψ = 0) :
    6⁻¹ * sqNorm ψ ≤ quadForm (akltHamiltonian (N + 4)) ψ := by
  refine le_quadForm_of_posSemidef_sq_sub (posSemidef_akltHamiltonian _) ?_ fun v hv => ?_
  · rw [Complex.ofReal_inv, Complex.ofReal_ofNat]
    exact posSemidef_akltHamiltonian_sq_sub N
  · obtain ⟨c, rfl⟩ := (akltHamiltonian_mulVec_eq_zero_iff (N + 1) v).1 hv
    rw [star_smul, smul_dotProduct, hψ, smul_zero]

end PhysicsMath.CondensedMatter.QuantumSpins

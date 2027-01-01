module

public import PhysicsMath.QuantumMechanics.ManyBodyLocalization.DisorderedChain.Chain

/-!
# Without disorder the same chain transmits signals

The chain of `Chain.lean` without fields, `λ = 0`, with two spins: at `t = π/2` the operator
`σᶻ` of the first spin has become `σᶻ` of the second one, and its commutator with `σˣ` of the
second spin has the largest possible size, `2`. So the bound of `ZeroVelocity.lean` is due to the
disorder.

## Physical assumptions
As in `Chain.lean`.

## Not covered
Long chains without disorder, where the amplitudes of the one-particle problem spread (the
transport is shown here only for two spins); that the signal of the long chain travels with a
finite velocity.

## Main results
- `heisenberg_sigmaZ_two_spins`: `τ_{π/2} σᶻ_0 = σᶻ_1`
- `norm_commutator_two_spins`: `‖[τ_{π/2} σᶻ_0, σˣ_1]‖ = 2`

## References
- E. Hamza, R. Sims, G. Stolz, *Dynamical Localization in Disordered Quantum Spin Systems*, Commun.
  Math. Phys. **315**, 215 (2012)
-/

@[expose] public section

open Matrix Finset Complex
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace PhysicsMath.QuantumMechanics.ManyBodyLocalization

open ManyBody ManyBody.Examples Mathematics CondensedMatter.AndersonLocalization

/-- The site `0` of the chain of two spins. -/
def firstSite : Site 2 := (siteEquiv 2).symm 0

/-- The site `1` of the chain of two spins. -/
def secondSite : Site 2 := (siteEquiv 2).symm 1

private theorem sum_two {M : Type*} [AddCommMonoid M] (F : Site 2 → M) :
    ∑ k, F k = F firstSite + F secondSite := by
  rw [← Equiv.sum_comp (siteEquiv 2).symm F, Fin.sum_univ_two]
  rfl

/-- Without fields, after the time `π/2` the fermion has moved to the other site:
`τ_{π/2} c_0 = i c_1`. -/
theorem heisenberg_fermion_two_spins (ω : Site 2 → ℝ) :
    heisenberg (chainHamiltonian 2 0 ω) (Real.pi / 2) (fermion firstSite)
      = I • fermion secondSite := by
  have h01 : firstSite ≠ secondSite := fun h => by
    simpa using (siteEquiv 2).symm.injective h
  have hd : Nat.dist firstSite.1 secondSite.1 = 1 := by decide
  have hd' : Nat.dist secondSite.1 firstSite.1 = 1 := by decide
  -- the two modes of one particle, with the energies `∓ 1`
  have hmode : ∀ (s : ℂ) (E : ℝ), s * s = 1 → (E : ℂ) = -s →
      heisenberg (chainHamiltonian 2 0 ω) (Real.pi / 2) (fermion firstSite + s • fermion secondSite)
        = oscillation E (-(Real.pi / 2)) • (fermion firstSite + s • fermion secondSite) := by
    intro s E hs hE
    have hsc : conj s = s := by
      rcases mul_self_eq_one_iff.1 hs with rfl | rfl <;> simp
    set u : Site 2 → ℂ := fun k => if k = firstSite then 1 else s with hu
    have hsum : ∑ k, conj (u k) • fermion k = fermion firstSite + s • fermion secondSite := by
      rw [sum_two]
      simp [hu, h01.symm, hsc]
    have heig : hamiltonian (chainHopping 2) 0 ω *ᵥ u = (E : ℂ) • u := by
      have hH : ∀ x y : Site 2, hamiltonian (chainHopping 2) 0 ω x y
          = if Nat.dist x.1 y.1 = 1 then -1 else 0 := fun x y => by
        rw [hamiltonian, Matrix.add_apply, diagonal_apply]
        simp [chainHopping]
      funext x
      obtain ⟨i, rfl⟩ := (siteEquiv 2).symm.surjective x
      simp only [mulVec, dotProduct, sum_two, hH, Pi.smul_apply, smul_eq_mul]
      fin_cases i
      · change (if Nat.dist firstSite.1 firstSite.1 = 1 then (-1 : ℂ) else 0) * u firstSite
            + (if Nat.dist firstSite.1 secondSite.1 = 1 then (-1 : ℂ) else 0) * u secondSite
          = (E : ℂ) * u firstSite
        simp [hu, h01.symm, hd, Nat.dist_self, hE]
      · change (if Nat.dist secondSite.1 firstSite.1 = 1 then (-1 : ℂ) else 0) * u firstSite
            + (if Nat.dist secondSite.1 secondSite.1 = 1 then (-1 : ℂ) else 0) * u secondSite
          = (E : ℂ) * u secondSite
        simp [hu, h01.symm, hd', Nat.dist_self, hE, hs]
    have h := heisenberg_mode 0 ω u E heig (Real.pi / 2)
    rwa [hsum] at h
  have hp := hmode 1 (-1) (one_mul 1) (by norm_num)
  have hm := hmode (-1) 1 (by norm_num) (by norm_num)
  have hI : oscillation (-1) (-(Real.pi / 2)) = I := by
    rw [oscillation, neg_one_mul, neg_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
  have hI' : oscillation 1 (-(Real.pi / 2)) = -I := by
    rw [oscillation, one_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
      ← Complex.exp_neg_pi_div_two_mul_I]
    congr 1
    ring
  rw [hI, map_add, map_smul, one_smul, one_smul] at hp
  rw [hI', map_add, map_smul, neg_one_smul, neg_one_smul] at hm
  have h := congrArg₂ (· + ·) hp hm
  have e1 : ∀ x y : Op (Spins 2), x + y + (x + -y) = (2 : ℂ) • x := fun x y => by
    rw [two_smul]
    abel
  have e2 : I • (fermion firstSite + fermion secondSite)
        + -I • (fermion firstSite + -fermion secondSite)
      = (2 : ℂ) • (I • fermion secondSite) := by
    rw [two_smul, smul_add, smul_add, neg_smul, neg_smul, smul_neg, neg_neg]
    abel
  have h' := (e1 _ _).symm.trans (h.trans e2)
  exact smul_right_injective _ (two_ne_zero' ℂ) h'

/-- Without fields the spin operator `σᶻ` of the first site has moved to the second one at
`t = π/2`. -/
theorem heisenberg_sigmaZ_two_spins (ω : Site 2 → ℝ) :
    heisenberg (chainHamiltonian 2 0 ω) (Real.pi / 2) (sigmaZ firstSite) = sigmaZ secondSite := by
  have hz : ∀ l : Site 2, sigmaZ l = (2 : ℂ) • (star (fermion l) * fermion l) - 1 := by
    intro l
    rw [star_eq_conjTranspose, conjTranspose_fermion_mul_fermion, onSite_up_eq, smul_smul,
      mul_inv_cancel₀ (two_ne_zero' ℂ), one_smul, add_sub_cancel_left]
  rw [hz, hz, map_sub, map_smul, map_one, map_mul, map_star, heisenberg_fermion_two_spins,
    star_smul, smul_mul_smul_comm, Complex.star_def, conj_I, neg_mul, I_mul_I, neg_neg, one_smul]

/-- **Without disorder a signal arrives**: the commutator `[τ_{π/2} σᶻ_0, σˣ_1]` has the norm
`2`, the largest possible for operators of norm one. -/
theorem norm_commutator_two_spins (ω : Site 2 → ℝ) :
    ‖heisenberg (chainHamiltonian 2 0 ω) (Real.pi / 2) (sigmaZ firstSite) * sigmaX secondSite
        - sigmaX secondSite
          * heisenberg (chainHamiltonian 2 0 ω) (Real.pi / 2) (sigmaZ firstSite)‖ = 2 := by
  set U : Op (Spins 2) := onSite secondSite !![0, 1; -1, 0] with hU
  have h : sigmaZ secondSite * sigmaX secondSite - sigmaX secondSite * sigmaZ secondSite
      = (2 : ℂ) • U := by
    have e : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0]
        - !![0, 1; 1, 0] * !![1, 0; 0, -1] = (2 : ℂ) • !![0, 1; -1, 0] := by
      ext a b
      fin_cases a <;> fin_cases b <;> norm_num
    have h := congrArg (onSite (Q := Spins 2) secondSite) e
    rw [map_sub, map_mul, map_mul, map_smul] at h
    exact h
  have hUu : U ∈ unitary (Op (Spins 2)) := by
    have h1 : star (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; -1, 0] = 1 := by
      rw [star_eq_conjTranspose]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h2 : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * star !![0, 1; -1, 0] = 1 := by
      rw [star_eq_conjTranspose]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [Unitary.mem_iff, hU, ← map_star, ← map_mul, ← map_mul, h1, h2, map_one]
    exact ⟨rfl, rfl⟩
  rw [heisenberg_sigmaZ_two_spins, h, norm_smul, CStarRing.norm_of_mem_unitary hUu,
    RCLike.norm_ofNat, mul_one]

end PhysicsMath.QuantumMechanics.ManyBodyLocalization

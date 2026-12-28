module

public import PhysicsMath.QuantumMechanics.ManyBody.Examples.SpinSystem
public import PhysicsMath.QuantumMechanics.ManyBody.LiebRobinson

/-!
# The transverse-field Ising chain: one speed for every length

`H = -J ∑_{i} σᶻ_i σᶻ_{i+1} - h ∑_i σˣ_i` on an open chain of `N` spins. The Hamiltonian is an
input. The interaction is local with strength `s = 4 |J| e^μ + |h|`, **for every `N`**, so the
Lieb–Robinson bound holds with the velocity `v = 2 (4 |J| e^μ + |h|)` for chains of every length.

## Main definitions
- `ising N J h`: the interaction of the chain

## Main results
- `hamiltonian_ising`: its Hamiltonian is the Ising Hamiltonian
- `isLocal_ising`: it is local with constants that do not depend on `N`
- `lieb_robinson_ising`: the resulting bound

The ground state, its gap and the phase transition at `h = J` are the subject of
`CondensedMatter/QuantumPhaseTransitions/`.

## References
- S. Sachdev, *Quantum Phase Transitions*, Ch. 5
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace PhysicsMath.QuantumMechanics.ManyBody.Examples

open Interaction

variable (N : ℕ)

/-- The bonds of the open chain: pairs of neighbouring sites `i`, `i + 1`. -/
abbrev Bond := {p : Site N × Site N // p.2.1 = p.1.1 + 1}

/-- The sites on which the terms of the Ising chain act: the bonds and the single sites. -/
def isingSupp : Bond N ⊕ Site N → Finset (Site N)
  | .inl b => {b.1.1, b.1.2}
  | .inr i => {i}

/-- The terms of the Ising chain: the couplings of the bonds and the field on the sites. -/
noncomputable def isingTerm (J h : ℝ) : Bond N ⊕ Site N → Op (Spins N)
  | .inl b => (-J) • (sigmaZ b.1.1 * sigmaZ b.1.2)
  | .inr i => (-h) • sigmaX i

variable {N}

/-- The two sites of a bond are different. -/
theorem bond_ne (b : Bond N) : b.1.1 ≠ b.1.2 := by
  intro h
  have h2 := b.2
  rw [← h] at h2
  omega

/-- The interaction of the transverse-field Ising chain of `N` spins with coupling `J` and field
`h`. -/
noncomputable def ising (N : ℕ) (J h : ℝ) : Interaction (Spins N) :=
  ofTerms (isingSupp N) (isingTerm N J h)
    (fun k => by
      cases k with
      | inl b =>
        simp only [isingTerm, ← Complex.coe_smul]
        exact isSupportedOn_sigmaZ_mul.smul _
      | inr i =>
        simp only [isingTerm, ← Complex.coe_smul]
        exact (isSupportedOn_sigmaX i).smul _)
    (fun k => by
      cases k with
      | inl b => exact (IsSelfAdjoint.all _).smul (isSelfAdjoint_sigmaZ_mul (bond_ne b))
      | inr i => exact (IsSelfAdjoint.all _).smul (isSelfAdjoint_sigmaX i))

/-- The Hamiltonian is `-J ∑ σᶻ_i σᶻ_{i+1} - h ∑ σˣ_i`. -/
theorem hamiltonian_ising (J h : ℝ) :
    ((ising N J h).hamiltonian : Op (Spins N))
      = (-J) • ∑ b : Bond N, sigmaZ b.1.1 * sigmaZ b.1.2 + (-h) • ∑ i : Site N, sigmaX i := by
  rw [ising, hamiltonian_ofTerms, Fintype.sum_sum_type, smul_sum, smul_sum]
  rfl

/-- At most two bonds of a chain contain a given site. -/
theorem card_bonds_le (x : Site N) :
    (univ.filter fun b : Bond N => x ∈ isingSupp N (.inl b)).card ≤ 2 := by
  have hsub : (univ.filter fun b : Bond N => x ∈ isingSupp N (.inl b))
      ⊆ (univ.filter fun b : Bond N => b.1.1 = x) ∪ univ.filter fun b : Bond N => b.1.2 = x := by
    intro b hb
    simp only [isingSupp, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at hb
    simp only [mem_union, mem_filter, mem_univ, true_and]
    exact hb.imp Eq.symm Eq.symm
  have h1 : (univ.filter fun b : Bond N => b.1.1 = x).card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    rw [mem_filter] at ha hb
    have hfst : a.1.1 = b.1.1 := ha.2.trans hb.2.symm
    have hsnd : a.1.2 = b.1.2 := Subtype.ext (by rw [a.2, b.2, hfst])
    exact Subtype.ext (Prod.ext hfst hsnd)
  have h2 : (univ.filter fun b : Bond N => b.1.2 = x).card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    rw [mem_filter] at ha hb
    have hsnd : a.1.2 = b.1.2 := ha.2.trans hb.2.symm
    have hfst : a.1.1 = b.1.1 := by
      refine Subtype.ext ?_
      have ha2 := a.2
      have hb2 := b.2
      rw [hsnd] at ha2
      omega
    exact Subtype.ext (Prod.ext hfst hsnd)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add h1 h2))

/-- The weight of a bond is at most `2 e^μ`. -/
theorem weight_bond_le {μ : ℝ} (hμ : 0 ≤ μ) (b : Bond N) :
    weight μ (isingSupp N (.inl b)) ≤ 2 * Real.exp μ := by
  have hd : dist b.1.1 b.1.2 ≤ 1 := by
    rw [Subtype.dist_eq, Nat.dist_eq, b.2, Nat.cast_add, Nat.cast_one, sub_add_cancel_left,
      abs_neg, abs_one]
  have hdiam : Metric.diam ({b.1.1, b.1.2} : Set (Site N)) ≤ 1 := by
    rw [Metric.diam_pair]
    exact hd
  have hcard : (({b.1.1, b.1.2} : Finset (Site N)).card : ℝ) ≤ 2 := by
    exact_mod_cast card_le_two
  simp only [weight, isingSupp, coe_insert, coe_singleton]
  refine mul_le_mul hcard (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le zero_le_two
  exact mul_le_of_le_one_right hμ hdiam

/-- The weight of a single site is one. -/
theorem weight_site (μ : ℝ) (i : Site N) : weight μ (isingSupp N (.inr i)) = 1 := by
  simp [weight, isingSupp]

/-- **Locality of the Ising chain**: for every `μ ≥ 0` the interaction is local with strength
`4 |J| e^μ + |h|`, which does not depend on the length `N`. -/
theorem isLocal_ising (N : ℕ) (J h : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    (ising N J h).IsLocal μ (4 * |J| * Real.exp μ + |h|) := by
  refine isLocal_ofTerms fun x => ?_
  rw [sum_filter, Fintype.sum_sum_type, ← sum_filter, ← sum_filter]
  refine add_le_add ?_ ?_
  · have hterm : ∀ b : Bond N,
        ‖isingTerm N J h (.inl b)‖ * weight μ (isingSupp N (.inl b))
          ≤ |J| * (2 * Real.exp μ) := by
      intro b
      refine mul_le_mul ?_ (weight_bond_le hμ b) (weight_nonneg _ _) (abs_nonneg _)
      simp only [isingTerm]
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_sigmaZ_mul_le _ _)
    refine (sum_le_card_nsmul _ _ _ fun b _ => hterm b).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_bonds_le x))
      (by positivity)).trans_eq ?_
    push_cast
    ring
  · have hfil : (univ.filter fun i : Site N => x ∈ isingSupp N (.inr i)) = {x} := by
      ext i
      simp [isingSupp, eq_comm]
    rw [hfil, sum_singleton, weight_site, mul_one]
    simp only [isingTerm]
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_sigmaX_le _)

/-- **Lieb–Robinson bound for the Ising chain**: one velocity `v = 2 (4 |J| e^μ + |h|)` serves
chains of every length. -/
theorem lieb_robinson_ising (N : ℕ) (J h : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) {X Y : Finset (Site N)}
    {A B : Op (Spins N)} (hA : IsSupportedOn X A) (hB : IsSupportedOn Y B) (hXY : Disjoint X Y)
    {r : ℝ} (hr : ∀ x ∈ X, ∀ y ∈ Y, r ≤ dist x y) (t : ℝ) :
    ‖heisenberg (ising N J h).hamiltonian t A * B
        - B * heisenberg (ising N J h).hamiltonian t A‖
      ≤ 2 * ‖A‖ * ‖B‖ * X.card
        * (Real.exp (2 * (4 * |J| * Real.exp μ + |h|) * |t|) - 1) * Real.exp (-μ * r) :=
  lieb_robinson _ (isLocal_ising N J h hμ) hμ hA hB hXY hr t

end PhysicsMath.QuantumMechanics.ManyBody.Examples

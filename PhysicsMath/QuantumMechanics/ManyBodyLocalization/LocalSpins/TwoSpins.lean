module

public import PhysicsMath.QuantumMechanics.ManyBodyLocalization.LocalSpins.Saturation

/-!
# Two spins, and a cut without couplings

The purity formula of `Saturation.lean` in the simplest cases: with one coupling `J` and two spins
the entropy oscillates between `0` and `log 2`; without couplings across the cut there is no
entanglement at any time.

## Physical assumptions
As in `Basic.lean`: no new postulate, `ħ = 1`.

## Not covered
Initial states other than all spins along `x`.

## Main results
- `entanglementEntropy_eq_zero_of_no_crossing`: without couplings across the cut
- `entanglementEntropy_two_spins_eq_zero`, `entanglementEntropy_two_spins_eq_log_two`: two spins

## References
- J. H. Bardarson, F. Pollmann, J. E. Moore, *Unbounded Growth of Entanglement in Models of
  Many-Body Localization*, Phys. Rev. Lett. **109**, 017202 (2012)
-/

@[expose] public section

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace PhysicsMath.QuantumMechanics.ManyBodyLocalization

open Foundations MixedStates MixedStates.DensityOperator Entropy ManyBody ManyBody.Examples
  Mathematics

variable {N : ℕ}

/-- **Without couplings across the cut there is no entanglement**, at any time. -/
theorem entanglementEntropy_eq_zero_of_no_crossing (f : Site N → ℝ) {V : Site N → Site N → ℝ}
    (hV : ∀ i j, V i j = V j i) (X : Finset (Site N)) (hX : ∀ i ∈ X, ∀ j ∉ X, V i j = 0)
    {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1
      (toObservable (localSpins (pairCouplings f V)).hamiltonian) ψ)
    (h0 : ψ 0 = (xState N).vec) (t : ℝ)
    (χ : State (EuclideanSpace ℂ (Config (Spins N)))) (hχ : χ.vec = ψ t) :
    entanglementEntropy χ X = 0 := by
  have hc : ∀ a b j, crossFrequency V X a b j = 0 := fun a b j =>
    sum_eq_zero fun i _ => by rw [hX i.1 i.2 j.1 j.2, zero_mul]
  have hp : (reducedState χ X).purity = 1 := by
    rw [purity_pairCouplings f hV X h h0 t χ hχ]
    simp only [hc, zero_mul, cos_zero, one_pow, prod_const_one, sum_const, card_univ,
      nsmul_eq_mul, mul_one]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    push_cast
    rw [← mul_pow, ← mul_pow]
    norm_num
  rw [entanglementEntropy, vonNeumannEntropy_eq_zero_iff]
  exact (purity_eq_one_iff _).1 hp

/-- The purity of one of two coupled spins is `(1 + cos² (2 J t)) / 2`. -/
theorem purity_two_spins (f : Site N → ℝ) {V : Site N → Site N → ℝ} (hV : ∀ i j, V i j = V j i)
    {i j : Site N} {X : Finset (Site N)} (hX : X = {i}) (hXc : Xᶜ = {j})
    {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1
      (toObservable (localSpins (pairCouplings f V)).hamiltonian) ψ)
    (h0 : ψ 0 = (xState N).vec) (t : ℝ)
    (χ : State (EuclideanSpace ℂ (Config (Spins N)))) (hχ : χ.vec = ψ t) :
    (reducedState χ X).purity = (1 + cos (2 * V i j * t) ^ 2) / 2 := by
  have hj : j ∉ X := mem_compl.1 (hXc ▸ mem_singleton_self j)
  have hi : i ∈ X := hX ▸ mem_singleton_self i
  let _u : Unique {i // i ∈ X} :=
    ⟨⟨⟨i, hi⟩⟩, fun y => Subtype.ext (mem_singleton.1 (hX ▸ y.2))⟩
  let _v : Unique {j // j ∉ X} :=
    ⟨⟨⟨j, hj⟩⟩, fun y => Subtype.ext (mem_singleton.1 (hXc ▸ mem_compl.2 y.2))⟩
  have hc : ∀ a b : Inside (Spins N) X, crossFrequency V X a b default
      = V i j * (spinSign (a default) - spinSign (b default)) := fun a b => by
    rw [crossFrequency, Fintype.sum_unique]
    rfl
  have hsum : ∀ F : Fin 2 → ℝ, ∑ a : Inside (Spins N) X, F (a default) = ∑ q, F q := fun F =>
    Equiv.sum_comp (Equiv.funUnique {i // i ∈ X} (Fin 2)) F
  have hsum2 : ∀ F : Fin 2 → Fin 2 → ℝ,
      ∑ a : Inside (Spins N) X, ∑ b : Inside (Spins N) X, F (a default) (b default)
        = ∑ q, ∑ r, F q r := fun F => by
    rw [hsum fun q => ∑ b : Inside (Spins N) X, F q (b default)]
    exact sum_congr rfl fun q _ => hsum (F q)
  have h1 : X.card = 1 := by rw [hX, Finset.card_singleton]
  rw [purity_pairCouplings f hV X h h0 t χ hχ, h1]
  simp only [Fintype.prod_unique, hc]
  rw [hsum2 fun q r => cos (V i j * (spinSign q - spinSign r) * t) ^ 2]
  simp only [Fin.sum_univ_two, spinSign_zero, spinSign_one, sub_self, mul_zero, zero_mul,
    cos_zero]
  have e1 : V i j * (1 - -1) * t = 2 * V i j * t := by ring
  have e2 : V i j * (-1 - 1) * t = -(2 * V i j * t) := by ring
  rw [e1, e2, cos_neg]
  ring

/-- When `cos² (2 J t) = 1`, as at `t = 0`, the two spins are not entangled. -/
theorem entanglementEntropy_two_spins_eq_zero (f : Site N → ℝ) {V : Site N → Site N → ℝ}
    (hV : ∀ i j, V i j = V j i) {i j : Site N} {X : Finset (Site N)} (hX : X = {i})
    (hXc : Xᶜ = {j}) {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1
      (toObservable (localSpins (pairCouplings f V)).hamiltonian) ψ)
    (h0 : ψ 0 = (xState N).vec) {t : ℝ} (ht : cos (2 * V i j * t) ^ 2 = 1)
    (χ : State (EuclideanSpace ℂ (Config (Spins N)))) (hχ : χ.vec = ψ t) :
    entanglementEntropy χ X = 0 := by
  have hp := purity_two_spins f hV hX hXc h h0 t χ hχ
  rw [ht] at hp
  rw [entanglementEntropy, vonNeumannEntropy_eq_zero_iff]
  exact (purity_eq_one_iff _).1 (hp.trans (by norm_num))

/-- When `cos (2 J t) = 0`, the two spins are maximally entangled: `S = log 2`. -/
theorem entanglementEntropy_two_spins_eq_log_two (f : Site N → ℝ) {V : Site N → Site N → ℝ}
    (hV : ∀ i j, V i j = V j i) {i j : Site N} {X : Finset (Site N)} (hX : X = {i})
    (hXc : Xᶜ = {j}) {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1
      (toObservable (localSpins (pairCouplings f V)).hamiltonian) ψ)
    (h0 : ψ 0 = (xState N).vec) {t : ℝ} (ht : cos (2 * V i j * t) = 0)
    (χ : State (EuclideanSpace ℂ (Config (Spins N)))) (hχ : χ.vec = ψ t) :
    entanglementEntropy χ X = log 2 := by
  have hp := purity_two_spins f hV hX hXc h h0 t χ hχ
  rw [ht] at hp
  refine le_antisymm ?_ ?_
  · refine (vonNeumannEntropy_le_log_finrank _).trans_eq ?_
    rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hX,
      Finset.card_singleton, pow_one, Nat.cast_ofNat]
  · refine le_trans (le_of_eq ?_) (neg_log_purity_le_vonNeumannEntropy (reducedState χ X))
    rw [hp, show ((1 : ℝ) + 0 ^ 2) / 2 = 2⁻¹ by norm_num, log_inv, neg_neg]

end PhysicsMath.QuantumMechanics.ManyBodyLocalization

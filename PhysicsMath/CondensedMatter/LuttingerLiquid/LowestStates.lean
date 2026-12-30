module

public import Mathlib.Order.SuccPred.Int
public import PhysicsMath.CondensedMatter.LuttingerLiquid.Fock
public import PhysicsMath.CondensedMatter.LuttingerLiquid.Kronig

/-!
# The lowest states with a given number of particles

A state with `n` particles above the sea which is annihilated by all `ρ(-q)`, `q > 0`, has by
Kronig's identity the energy `n(n + 1)/2`. In the Fock space this is the lowest energy of all
configurations with `n` particles, and only one configuration has it: the filled sea with `n` more
particles. So such a state is a multiple of it.

## Physical assumptions
Those of `NumberEnergy.lean`.

## Main results
- `energy_eq_of_density_neg_eq_zero`: the energy `n(n + 1)/2`
- `number_fockSpace_apply`, `energy_fockSpace_apply`: number and energy are diagonal in the
  configurations
- `le_configEnergy`, `configEnergy_eq_iff`: the lowest energy with `n` particles
- `eq_smul_of_density_neg_eq_zero`: **the only states with `n` particles that are annihilated by
  all `ρ(-q)` are the multiples of a filled sea**

## Not covered
That the states `ρ(q₁) ⋯ ρ(q_m)` applied to these span the Fock space (the completeness of the
boson description).

## References
- D. C. Mattis, E. H. Lieb, *Exact Solution of a Many-Fermion System and Its Associated Boson
  Field*, J. Math. Phys. **6**, 304 (1965)
- F. D. M. Haldane, *'Luttinger liquid theory' of one-dimensional quantum fluids. I*, J. Phys. C
  **14**, 2585 (1981)
-/

@[expose] public section

open Finset
open scoped symmDiff

namespace PhysicsMath.CondensedMatter.LuttingerLiquid

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {c c' : ℤ → Module.End ℂ V} {Ω v : V}
  {n l : ℤ} {S : Finset ℤ}

/-- A state with `n` particles that is annihilated by all `ρ(-q)` has the energy `n(n + 1)/2`. -/
theorem energy_eq_of_density_neg_eq_zero (h : IsFilledSea c c' Ω)
    (hN : number h.toIsSeaFermions v = (n : ℂ) • v)
    (hρ : ∀ q, 0 < q → density h.toIsSeaFermions (-q) v = 0) :
    energy h.toIsSeaFermions v = ((n : ℂ) * (n + 1) / 2) • v := by
  have hW : waveEnergy h.toIsSeaFermions v = 0 := by
    rw [waveEnergy, PhysicsMath.Mathematics.finsumEnd_apply]
    refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
    split_ifs with hq
    · rw [mul_apply_eq_comp, hρ q hq, map_zero]
    · rw [LinearMap.zero_apply]
  rw [kronig_identity h, hW, add_zero, hN, map_smul, hN, smul_smul, ← add_smul, smul_smul]
  congr 1
  ring

/-! ### The configurations -/

/-- The number of particles of a configuration: particles above zero minus holes below. -/
def configNumber (S : Finset ℤ) : ℤ :=
  (S.filter (0 < ·)).card - (S.filter (¬0 < ·)).card

/-- The energy of a configuration, `∑_{l ∈ S} |l|`. -/
def configEnergy (S : Finset ℤ) : ℤ := ∑ l ∈ S, |l|

/-- The configuration of lowest energy with `n` particles: the filled sea up to the level `n`. -/
def filledTo (n : ℤ) : Finset ℤ := if 0 ≤ n then Icc 1 n else Icc (n + 1) 0

private theorem normalOccupation_single (l : ℤ) (S : Finset ℤ) :
    normalOccupation fockAnnihilation fockCreation l (Finsupp.single S 1)
      = (if l ∈ S then (if 0 < l then 1 else -1 : ℂ) else 0) • Finsupp.single S 1 := by
  have hocc : occupation fockAnnihilation fockCreation l (Finsupp.single S 1)
      = if isOccupied S l = true then Finsupp.single S 1 else 0 := by
    rw [occupation, mul_apply_eq_comp, fockAnnihilation, fockCreation, fockOperator_single]
    split_ifs with h
    · have h1 : isOccupied (S ∆ {l}) l = false := by
        rw [isOccupied_flip, h]
        simp
      have h2 : fermionSign (S ∆ {l}) l = fermionSign S l := by
        rw [fermionSign_flip, ite_eq_right (lt_irrefl l), one_mul]
      rw [map_smul, fockOperator_single, ite_eq_left h1, h2, smul_smul, fermionSign_mul_self,
        one_smul, symmDiff_symmDiff_cancel_right]
    · rw [map_zero]
  rw [normalOccupation_apply, hocc]
  by_cases hl : 0 < l
  · have h0 : ¬l ≤ 0 := by omega
    by_cases hS : l ∈ S <;> simp [isOccupied, hl, h0, hS]
  · have h0 : l ≤ 0 := by omega
    by_cases hS : l ∈ S <;> simp [isOccupied, hl, h0, hS]

private theorem isWindow_single {M : ℤ} (hS : S ⊆ Icc (-M) M) (hM : 0 ≤ M) :
    IsWindow fockAnnihilation fockCreation (Finsupp.single S 1) M := by
  constructor
  · intro l hl
    have h : l ∉ S := fun h => by
      have := (mem_Icc.1 (hS h)).2
      omega
    have h0 : ¬l ≤ 0 := by omega
    rw [fockAnnihilation, fockOperator_single, ite_eq_right (by simp [isOccupied, h, h0])]
  · intro l hl
    have h : l ∉ S := fun h => by
      have := (mem_Icc.1 (hS h)).1
      omega
    have h0 : l ≤ 0 := by omega
    rw [fockCreation, fockOperator_single, ite_eq_right (by simp [isOccupied, h, h0])]

private theorem exists_subset_window (S : Finset ℤ) : ∃ M : ℤ, 0 ≤ M ∧ S ⊆ Icc (-M) M := by
  refine ⟨∑ l ∈ S, |l|, sum_nonneg fun _ _ => abs_nonneg _, fun l hl => ?_⟩
  rw [mem_Icc, ← abs_le]
  exact single_le_sum (f := fun l : ℤ => |l|) (fun _ _ => abs_nonneg _) hl

private theorem number_single (S : Finset ℤ) :
    number isFilledSea_fock.toIsSeaFermions (Finsupp.single S 1)
      = (configNumber S : ℂ) • Finsupp.single S 1 := by
  obtain ⟨M, hM, hS⟩ := exists_subset_window S
  rw [number_eq_sum _ (isWindow_single hS hM) hM Subset.rfl]
  simp only [normalOccupation_single, ← sum_smul]
  rw [sum_ite_mem, inter_eq_right.2 hS, sum_ite, sum_const, sum_const, configNumber]
  push_cast
  simp [sub_eq_add_neg]

private theorem energy_single (S : Finset ℤ) :
    energy isFilledSea_fock.toIsSeaFermions (Finsupp.single S 1)
      = (configEnergy S : ℂ) • Finsupp.single S 1 := by
  obtain ⟨M, hM, hS⟩ := exists_subset_window S
  rw [energy_eq_sum _ (isWindow_single hS hM) hM Subset.rfl]
  simp only [normalOccupation_single, smul_smul, ← sum_smul, mul_ite, mul_zero]
  rw [sum_ite_mem, inter_eq_right.2 hS, configEnergy, Int.cast_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  split_ifs with h
  · rw [mul_one, abs_of_pos h]
  · rw [mul_neg_one, abs_of_nonpos (not_lt.1 h), Int.cast_neg]

private theorem apply_of_diagonal (A : Module.End ℂ FockSpace) (a : Finset ℤ → ℂ)
    (hA : ∀ S, A (Finsupp.single S 1) = a S • Finsupp.single S 1) (v : FockSpace)
    (S : Finset ℤ) : A v S = a S * v S := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, _root_.add_apply, _root_.add_apply, hv, hw, mul_add]
  | single T z =>
    rw [← Finsupp.smul_single_one, map_smul, hA, _root_.smul_apply, _root_.smul_apply,
      _root_.smul_apply]
    rcases eq_or_ne T S with rfl | h
    · simp [mul_comm]
    · simp [h]

/-- The number of particles is diagonal in the configurations. -/
theorem number_fockSpace_apply (v : FockSpace) (S : Finset ℤ) :
    number isFilledSea_fock.toIsSeaFermions v S = configNumber S * v S :=
  apply_of_diagonal _ _ number_single v S

/-- The energy is diagonal in the configurations. -/
theorem energy_fockSpace_apply (v : FockSpace) (S : Finset ℤ) :
    energy isFilledSea_fock.toIsSeaFermions v S = configEnergy S * v S :=
  apply_of_diagonal _ _ energy_single v S

/-! ### The lowest energy -/

/-- `p` different positive integers have at least the sum `1 + ⋯ + p`, and only `{1, …, p}` has
it. -/
private theorem sum_Icc_le_sum {A : Finset ℤ} (hA : ∀ a ∈ A, 0 < a) :
    ∑ a ∈ Icc 1 (A.card : ℤ), a ≤ ∑ a ∈ A, a
      ∧ (∑ a ∈ A, a = ∑ a ∈ Icc 1 (A.card : ℤ), a → A = Icc 1 (A.card : ℤ)) := by
  set I := Icc 1 (A.card : ℤ) with hI
  have hcard : (A \ I).card = (I \ A).card := card_sdiff_comm (by simp [hI])
  have h1 : ((A.card : ℤ) + 1) * (A \ I).card ≤ ∑ a ∈ A \ I, a := by
    rw [mul_comm, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun a ha => ?_
    rw [Finset.mem_sdiff, hI, mem_Icc] at ha
    have := hA a ha.1
    omega
  have h2 : ∑ a ∈ I \ A, a ≤ (A.card : ℤ) * (I \ A).card := by
    rw [mul_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun a ha => ?_
    rw [Finset.mem_sdiff, hI, mem_Icc] at ha
    omega
  have key : ∑ a ∈ I, a + (A \ I).card ≤ ∑ a ∈ A, a := by
    have e1 := sum_inter_add_sum_sdiff A I fun a => a
    have e2 := sum_inter_add_sum_sdiff I A fun a => a
    rw [inter_comm] at e2
    rw [← hcard] at h2
    linear_combination h1 + h2 + e1 - e2
  refine ⟨le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) key, fun h => ?_⟩
  have h0 : (A \ I).card = 0 := by omega
  rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h0
  exact eq_of_subset_of_card_le h0 (by simp [hI])

private theorem two_mul_sum_Icc (p : ℕ) : 2 * ∑ a ∈ Icc 1 (p : ℤ), a = p * (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.cast_add_one, ← insert_Icc_right_eq_Icc_add_one (by omega),
      sum_insert (by simp)]
    linear_combination ih

/-- The bound `n(n + 1)/2 ≤ ∑|l|`, and the configurations which attain it. -/
private theorem configEnergy_bound (S : Finset ℤ) :
    configNumber S * (configNumber S + 1) ≤ 2 * configEnergy S
      ∧ (2 * configEnergy S = configNumber S * (configNumber S + 1)
          → S = filledTo (configNumber S)) := by
  set P := S.filter (0 < ·) with hP
  set Q := S.filter (¬0 < ·) with hQ
  set R := Q.image (fun l => 1 - l) with hR
  have hinj : Set.InjOn (fun l : ℤ => 1 - l) Q := fun a _ b _ h => sub_right_injective h
  have hRc : R.card = Q.card := card_image_of_injOn hinj
  have hRpos : ∀ a ∈ R, 0 < a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
    rw [hQ, mem_filter] at hb
    omega
  have hPpos : ∀ a ∈ P, 0 < a := fun a ha => (mem_filter.1 ha).2
  have hE : configEnergy S = ∑ a ∈ P, a + (∑ a ∈ R, a - Q.card) := by
    have e1 : ∑ a ∈ P, |a| = ∑ a ∈ P, a :=
      sum_congr rfl fun a ha => abs_of_pos (hPpos a ha)
    have e2 : ∑ a ∈ Q, |a| = ∑ a ∈ R, a - Q.card := by
      rw [hR, sum_image hinj, card_eq_sum_ones, Nat.cast_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun a ha => ?_
      have h0 : a ≤ 0 := not_lt.1 (mem_filter.1 ha).2
      rw [abs_of_nonpos h0, Nat.cast_one]
      ring
    rw [configEnergy, ← sum_filter_add_sum_filter_not S (0 < ·), e1, e2]
  have hn : configNumber S = P.card - Q.card := rfl
  obtain ⟨hP1, hP2⟩ := sum_Icc_le_sum hPpos
  obtain ⟨hR1, hR2⟩ := sum_Icc_le_sum hRpos
  have tP := two_mul_sum_Icc P.card
  have tR := two_mul_sum_Icc R.card
  rw [hRc] at hR1 hR2 tR
  have hpq : (0 : ℤ) ≤ P.card * Q.card := by positivity
  have key : 2 * configEnergy S - configNumber S * (configNumber S + 1)
      = 2 * (∑ a ∈ P, a - ∑ a ∈ Icc 1 (P.card : ℤ), a)
        + 2 * (∑ a ∈ R, a - ∑ a ∈ Icc 1 (Q.card : ℤ), a)
        + 2 * ((P.card : ℤ) * Q.card) := by
    rw [hE, hn]
    linear_combination tP + tR
  refine ⟨by omega, fun h => ?_⟩
  have h0 : (P.card : ℤ) * Q.card = 0 := by omega
  have hPI : P = Icc 1 (P.card : ℤ) := hP2 (by omega)
  have hRI : R = Icc 1 (Q.card : ℤ) := hR2 (by omega)
  have hS : P ∪ Q = S := filter_union_filter_not_eq _ S
  have hQI : Q = Icc (1 - (Q.card : ℤ)) 0 := by
    refine eq_of_subset_of_card_le (fun a ha => ?_) (by rw [Int.card_Icc]; omega)
    have h1 : 1 - a ∈ R := mem_image_of_mem _ ha
    rw [hRI, mem_Icc] at h1
    rw [mem_Icc]
    omega
  rcases mul_eq_zero.1 h0 with hp | hq
  · have hP0 : P = ∅ := card_eq_zero.1 (by exact_mod_cast hp)
    conv_lhs => rw [← hS, hP0, empty_union, hQI]
    rw [filledTo, hn, hp]
    split_ifs with hs
    · rw [Icc_eq_empty (by omega), Icc_eq_empty (by omega)]
    · congr 1
      omega
  · have hQ0 : Q = ∅ := card_eq_zero.1 (by exact_mod_cast hq)
    conv_lhs => rw [← hS, hQ0, union_empty, hPI]
    rw [filledTo, hn, hq, sub_zero, ite_eq_left (Nat.cast_nonneg _)]

/-- Every configuration with `n` particles has at least the energy `n(n + 1)/2`. -/
theorem le_configEnergy (S : Finset ℤ) :
    configNumber S * (configNumber S + 1) ≤ 2 * configEnergy S :=
  (configEnergy_bound S).1

private theorem configNumber_filledTo (n : ℤ) : configNumber (filledTo n) = n := by
  rw [configNumber, filledTo]
  split_ifs with h
  · rw [filter_true_of_mem fun a ha => ?_, filter_false_of_mem fun a ha => ?_, card_empty,
      Int.card_Icc]
    · omega
    · rw [mem_Icc] at ha
      omega
    · rw [mem_Icc] at ha
      omega
  · rw [filter_false_of_mem fun a ha => ?_, filter_true_of_mem fun a ha => ?_, card_empty,
      Int.card_Icc]
    · omega
    · rw [mem_Icc] at ha
      omega
    · rw [mem_Icc] at ha
      omega

private theorem two_mul_configEnergy_filledTo (n : ℤ) :
    2 * configEnergy (filledTo n) = n * (n + 1) := by
  rw [configEnergy, filledTo]
  split_ifs with h
  · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [sum_congr rfl fun a ha => abs_of_pos (by rw [mem_Icc] at ha; omega), two_mul_sum_Icc]
  · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n - 1 by omega)
    have e : ∑ a ∈ Icc (n + 1) 0, |a| = ∑ a ∈ Icc 1 (p : ℤ), a := by
      refine sum_bij_ne_zero (fun a _ _ => -a) (fun a ha h0 => ?_)
        (fun a _ _ b _ _ e => neg_injective e) (fun b hb _ => ?_) (fun a ha _ => ?_)
      · rw [mem_Icc] at ha ⊢
        have : a ≠ 0 := fun h => h0 (by simp [h])
        omega
      · rw [mem_Icc] at hb
        refine ⟨-b, mem_Icc.2 (by omega), ?_, neg_neg b⟩
        rw [abs_neg, ne_eq, abs_eq_zero]
        omega
      · rw [mem_Icc] at ha
        exact abs_of_nonpos ha.2
    have hn : n = -(p : ℤ) - 1 := by omega
    rw [e, two_mul_sum_Icc, hn]
    ring

/-- **Exactly one configuration with `n` particles has the lowest energy**: the filled sea up to the
level `n`. -/
theorem configEnergy_eq_iff (S : Finset ℤ) (n : ℤ) :
    configNumber S = n ∧ 2 * configEnergy S = n * (n + 1) ↔ S = filledTo n := by
  constructor
  · rintro ⟨rfl, h⟩
    exact (configEnergy_bound S).2 h
  · rintro rfl
    exact ⟨configNumber_filledTo n, two_mul_configEnergy_filledTo n⟩

/-- **A state with `n` particles that is annihilated by all `ρ(-q)` is a multiple of the filled sea
with `n` more particles.** -/
theorem eq_smul_of_density_neg_eq_zero {v : FockSpace}
    (hN : number isFilledSea_fock.toIsSeaFermions v = (n : ℂ) • v)
    (hρ : ∀ q, 0 < q → density isFilledSea_fock.toIsSeaFermions (-q) v = 0) :
    v = v (filledTo n) • Finsupp.single (filledTo n) 1 := by
  have hH := energy_eq_of_density_neg_eq_zero isFilledSea_fock hN hρ
  rw [Finsupp.smul_single_one]
  refine Finsupp.ext fun S => ?_
  rcases eq_or_ne S (filledTo n) with rfl | hS
  · rw [Finsupp.single_eq_same]
  rw [Finsupp.single_eq_of_ne hS]
  by_contra h0
  refine hS ((configEnergy_eq_iff S n).1 ⟨?_, ?_⟩)
  · have h := congrArg (fun w : FockSpace => w S) hN
    simp only [number_fockSpace_apply, _root_.smul_apply, smul_eq_mul] at h
    exact_mod_cast mul_right_cancel₀ h0 h
  · have h := congrArg (fun w : FockSpace => w S) hH
    simp only [energy_fockSpace_apply, _root_.smul_apply, smul_eq_mul] at h
    have h' := mul_right_cancel₀ h0 h
    have : (2 : ℂ) * configEnergy S = n * (n + 1) := by
      rw [h']
      ring
    exact_mod_cast this

/-- The filled seas are such states: they have `n` particles and are annihilated by all `ρ(-q)`,
`q > 0`. -/
theorem number_density_filledTo {q : ℤ} (hq : 0 < q) (n : ℤ) :
    number isFilledSea_fock.toIsSeaFermions (Finsupp.single (filledTo n) 1)
        = (n : ℂ) • Finsupp.single (filledTo n) 1
      ∧ density isFilledSea_fock.toIsSeaFermions (-q) (Finsupp.single (filledTo n) 1) = 0 := by
  set s := isFilledSea_fock.toIsSeaFermions with hs
  have hN : number s (Finsupp.single (filledTo n) 1)
      = (n : ℂ) • Finsupp.single (filledTo n) 1 := by
    rw [number_single, configNumber_filledTo]
  refine ⟨hN, Finsupp.ext fun S => by_contra fun h0 => ?_⟩
  set w := density s (-q) (Finsupp.single (filledTo n) 1) with hw
  have hH : energy s (Finsupp.single (filledTo n) 1)
      = (configEnergy (filledTo n) : ℂ) • Finsupp.single (filledTo n) 1 := energy_single _
  have h1 : number s w = (n : ℂ) • w := by rw [hw, number_density_comm, hN, map_smul]
  have h2 : energy s w = ((configEnergy (filledTo n) : ℂ) - q) • w := by
    have h := energy_density_commutator s (-q) (Finsupp.single (filledTo n) 1)
    rw [hH, map_smul, ← hw, sub_eq_iff_eq_add] at h
    rw [h, Int.cast_neg]
    module
  have e1 := congrArg (fun u : FockSpace => u S) h1
  have e2 := congrArg (fun u : FockSpace => u S) h2
  simp only [number_fockSpace_apply, energy_fockSpace_apply, _root_.smul_apply,
    smul_eq_mul] at e1 e2
  have c1 : configNumber S = n := by exact_mod_cast mul_right_cancel₀ h0 e1
  have c2 : configEnergy S = configEnergy (filledTo n) - q := by
    exact_mod_cast mul_right_cancel₀ h0 e2
  have h3 := le_configEnergy S
  have h4 := two_mul_configEnergy_filledTo n
  rw [c1, c2] at h3
  omega

end PhysicsMath.CondensedMatter.LuttingerLiquid

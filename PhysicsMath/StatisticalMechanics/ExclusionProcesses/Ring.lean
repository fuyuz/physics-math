module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import PhysicsMath.StatisticalMechanics.ExclusionProcesses.Moves
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.EntropyProduction

/-!
# The exclusion process on a ring

`N` particles on the `L` sites of a ring, at most one per site. A particle jumps to the right with
rate `p` and to the left with rate `q` if the target is free. The uniform distribution on the
configurations is stationary for all `p` and `q`. It satisfies detailed balance exactly if `p = q`,
and the mean current through a bond is `(p - q) N (L - N) / (L (L - 1))`: for `p ≠ q` it is a
stationary state out of equilibrium. The heights of the corresponding growing surface are in
`InterfaceGrowth/ExclusionHeight.lean`.

## Physical assumptions
Those of `StochasticThermodynamics.Postulates`: a Markov jump process. The exclusion process is a
description of a system, not a further assumption.

## Main definitions
- `Sector L N`: the configurations of `N` particles
- `ringRates p q`, `uniform`

## Main results
- `isStationary_uniform`
- `isIrreducible_ringRates`, `eq_uniform`: for `p, q > 0` it is the only stationary distribution
- `detailedBalance_iff`: for `0 < N < L` and `L ≥ 3`, detailed balance holds iff `p = q`
- `mean_current`: the current `(p - q) N (L - N) / (L (L - 1))`
- `entropyProductionRate_pos`: for `p ≠ q` the entropy production is positive

## Not covered
The hydrodynamic limit and fluctuations of the current of the asymmetric process.

## References
- B. Derrida, *Non-equilibrium steady states: fluctuations and large deviations of the density and
  of the current*, J. Stat. Mech. P07023 (2007)
-/

@[expose] public section

open Finset
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.ExclusionProcesses

/-- The number of particles of a configuration. -/
def particleNumber {σ : Type*} [Fintype σ] (η : σ → Bool) : ℕ := #{i | η i = true}

/-- Moving the occupations around does not change the number of particles. -/
theorem particleNumber_comp_perm {σ : Type*} [Fintype σ] (η : σ → Bool) (e : Equiv.Perm σ) :
    particleNumber (η ∘ e) = particleNumber η := by
  refine card_bij (fun i _ => e i) (fun i hi => ?_) (fun i _ j _ h => e.injective h) fun j hj => ?_
  · simpa using hi
  · exact ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩

theorem sum_occupation {σ : Type*} [Fintype σ] (η : σ → Bool) :
    ∑ i, occupation η i = particleNumber η := by
  simp only [occupation, particleNumber, sum_boole]

variable {L N : ℕ} [NeZero L] {p q : ℝ}

/-- The configurations of `N` particles on the ring of `L` sites. -/
abbrev Sector (L N : ℕ) [NeZero L] : Type := {η : ZMod L → Bool // particleNumber η = N}

/-- Exchanging the occupations of two sites. -/
def exchange (x y : ZMod L) (η : Sector L N) : Sector L N :=
  ⟨η.1 ∘ Equiv.swap x y, (particleNumber_comp_perm _ _).trans η.2⟩

theorem exchange_involutive (x y : ZMod L) :
    Function.Involutive (exchange (N := N) x y) := fun η => by
  refine Subtype.ext (funext fun i => ?_)
  simp only [exchange, Function.comp_apply, Equiv.swap_apply_self]

/-- The rate of the exchange across the bond `(x, x + 1)`: `p` for a particle that jumps to the
right and `q` for one that jumps to the left. -/
def bondRate (p q : ℝ) (x : ZMod L) (η : Sector L N) : ℝ :=
  p * (occupation η.1 x * (1 - occupation η.1 (x + 1)))
    + q * ((1 - occupation η.1 x) * occupation η.1 (x + 1))

/-- The rates of the exclusion process on the ring. -/
def ringRates (p q : ℝ) : Sector L N → Sector L N → ℝ :=
  moveRates (fun x => exchange x (x + 1)) (bondRate p q)

/-- The uniform distribution on the configurations of `N` particles. -/
noncomputable def uniform (L N : ℕ) [NeZero L] : Sector L N → ℝ :=
  fun _ => (Fintype.card (Sector L N) : ℝ)⁻¹

theorem bondRate_nonneg (hp : 0 ≤ p) (hq : 0 ≤ q) (x : ZMod L) (η : Sector L N) :
    0 ≤ bondRate p q x η := by
  unfold bondRate occupation
  split_ifs <;> norm_num [hp, hq]

theorem isRateMatrix_ringRates (hp : 0 ≤ p) (hq : 0 ≤ q) :
    IsRateMatrix (ringRates (L := L) (N := N) p q) :=
  isRateMatrix_moveRates fun x η => bondRate_nonneg hp hq x η

/-- There are configurations with `N ≤ L` particles. -/
theorem nonempty_sector (h : N ≤ L) : Nonempty (Sector L N) := by
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset (ZMod L)))
    (n := N) (by rwa [card_univ, ZMod.card])
  refine ⟨⟨fun i => decide (i ∈ s), ?_⟩⟩
  rw [← hs, particleNumber]
  congr 1
  ext i
  simp

theorem isDistribution_uniform (h : N ≤ L) : IsDistribution (uniform L N) := by
  have := nonempty_sector h
  refine ⟨fun _ => inv_nonneg.2 (Nat.cast_nonneg _), ?_⟩
  simp only [uniform, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

private theorem bondRate_exchange (p q : ℝ) (x : ZMod L) (η : Sector L N) :
    bondRate p q x (exchange x (x + 1) η) - bondRate p q x η
      = (p - q) * (occupation η.1 (x + 1) - occupation η.1 x) := by
  have h1 : occupation (exchange x (x + 1) η).1 x = occupation η.1 (x + 1) := by
    simp only [occupation, exchange, Function.comp_apply, Equiv.swap_apply_left]
  have h2 : occupation (exchange x (x + 1) η).1 (x + 1) = occupation η.1 x := by
    simp only [occupation, exchange, Function.comp_apply, Equiv.swap_apply_right]
  rw [bondRate, bondRate, h1, h2]
  ring

/-- **The uniform distribution is stationary** for all `p` and `q`: a configuration has as many
blocks of particles that can lose a particle on the right as on the left. -/
theorem isStationary_uniform (p q : ℝ) :
    IsStationaryDistribution (ringRates p q) (uniform L N) := by
  refine isStationary_of_balance (fun x => exchange_involutive x (x + 1)) fun η => ?_
  simp only [uniform, ← mul_sub, ← mul_sum, bondRate_exchange]
  have hshift : ∑ x, occupation η.1 (x + 1) = ∑ x, occupation η.1 x :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) (occupation η.1)
  rw [sum_sub_distrib, hshift, sub_self, mul_zero, mul_zero]

/-- A step of the process: an exchange of neighbours that happens with a positive rate. -/
private theorem reach_exchange (hp : 0 < p) (hq : 0 < q) (x : ZMod L) (η : Sector L N) :
    Relation.ReflTransGen (fun a b : Sector L N => ∃ m, exchange m (m + 1) a = b
      ∧ 0 < bondRate p q m a) η (exchange x (x + 1) η) := by
  by_cases h : η.1 x = η.1 (x + 1)
  · have : exchange x (x + 1) η = η := by
      refine Subtype.ext (funext fun i => ?_)
      simp only [exchange, Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h1 h2
      exacts [h1 ▸ h.symm, h2 ▸ h, rfl]
    rw [this]
  · refine .single ⟨x, rfl, ?_⟩
    cases h1 : η.1 x <;> cases h2 : η.1 (x + 1) <;> simp [bondRate, occupation, h1, h2, hp, hq]
      at h ⊢

private theorem exists_perm_comp {σ : Type*} [Fintype σ] {η η' : σ → Bool}
    (h : particleNumber η = particleNumber η') : ∃ e : Equiv.Perm σ, η' = η ∘ e := by
  classical
  have h1 : Fintype.card {i // η' i = true} = Fintype.card {i // η i = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h.symm
  let e1 := Fintype.equivOfCardEq h1
  refine ⟨e1.extendSubtype, funext fun i => ?_⟩
  rw [Function.comp_apply]
  by_cases hi : η' i = true
  · rw [hi, e1.extendSubtype_mem i hi]
  · rw [Bool.not_eq_true] at hi
    have := e1.extendSubtype_not_mem i (by rw [hi]; exact Bool.false_ne_true)
    rw [hi, eq_comm, ← Bool.not_eq_true]
    exact this

/-- For `p, q > 0` every configuration with `N` particles can be reached from every other one. -/
theorem isIrreducible_ringRates (hp : 0 < p) (hq : 0 < q) :
    IsIrreducible (ringRates (L := L) (N := N) p q) := by
  refine isIrreducible_of_moves (fun x η => bondRate_nonneg hp.le hq.le x η) fun η η' => ?_
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  obtain ⟨e, he⟩ := exists_perm_comp (η.2.trans η'.2.symm)
  have key : ∀ e : Equiv.Perm (Fin (n + 1)), ∀ a : Sector (n + 1) N,
      Relation.ReflTransGen (fun a b : Sector (n + 1) N => ∃ m, exchange m (m + 1) a = b
        ∧ 0 < bondRate p q m a) a ⟨a.1 ∘ e, (particleNumber_comp_perm _ _).trans a.2⟩ := by
    intro e
    have he : e ∈ Submonoid.closure
        (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    induction he using Submonoid.closure_induction with
    | mem s hs =>
      obtain ⟨i, rfl⟩ := hs
      intro a
      have hsucc : (i.castSucc + 1 : Fin (n + 1)) = i.succ := Fin.coeSucc_eq_succ
      have h := reach_exchange (L := n + 1) hp hq i.castSucc a
      refine Eq.mp (congrArg _ (Subtype.ext ?_)) h
      simp only [exchange]
      exact congrArg (fun k => a.1 ∘ Equiv.swap i.castSucc k) hsucc
    | one => exact fun a => .refl
    | mul s t _ _ hs ht => exact fun a => (hs a).trans (ht _)
  have h : (⟨η.1 ∘ e, (particleNumber_comp_perm _ _).trans η.2⟩ : Sector (n + 1) N) = η' :=
    Subtype.ext he.symm
  exact h ▸ key e η

/-- **For `p, q > 0` the uniform distribution is the only stationary one.** -/
theorem eq_uniform (hp : 0 < p) (hq : 0 < q) (h : N ≤ L) {P : Sector L N → ℝ}
    (hP : IsDistribution P) (hstat : IsStationaryDistribution (ringRates p q) P) :
    P = uniform L N := by
  have hr := isRateMatrix_ringRates (L := L) (N := N) hp.le hq.le
  have hirr := isIrreducible_ringRates (L := L) (N := N) hp hq
  rw [eq_stationaryDistribution hr hirr hP hstat,
    eq_stationaryDistribution hr hirr (isDistribution_uniform h) (isStationary_uniform p q)]

/-! ### Detailed balance and the current -/

omit [NeZero L] in
private theorem one_ne_zero_of_three (hL : 3 ≤ L) : (1 : ZMod L) ≠ 0 ∧ (1 : ZMod L) + 1 ≠ 0 := by
  have h : ∀ k : ℕ, 0 < k → k < L → (k : ZMod L) ≠ 0 := fun k hk hkL h0 =>
    Nat.not_lt.2 (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k L).1 h0)) hkL
  have h1 := h 1 one_pos (by omega)
  have h2 := h 2 two_pos (by omega)
  rw [Nat.cast_one] at h1
  rw [Nat.cast_ofNat, ← one_add_one_eq_two] at h2
  exact ⟨h1, h2⟩

/-- A configuration with a particle at `0` and none at `1`. -/
private theorem exists_particle_hole (hL : 3 ≤ L) (h0 : 0 < N) (hN : N < L) :
    ∃ η : Sector L N, η.1 0 = true ∧ η.1 1 = false := by
  have h01 : (0 : ZMod L) ≠ 1 := (one_ne_zero_of_three hL).1.symm
  obtain ⟨s, hs0, hs1, hs⟩ := exists_subsuperset_card_eq
    (s := {(0 : ZMod L)}) (t := univ.erase 1) (n := N)
    (singleton_subset_iff.2 (mem_erase.2 ⟨h01, mem_univ _⟩)) (by rwa [card_singleton])
    (by rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]; omega)
  refine ⟨⟨fun i => decide (i ∈ s), ?_⟩, ?_, ?_⟩
  · rw [← hs, particleNumber]
    congr 1
    ext i
    simp
  · simpa using singleton_subset_iff.1 hs0
  · simpa using fun h => (mem_erase.1 (hs1 h)).1 rfl

/-- With a particle at `0` and a hole at `1`, only the bond `(0, 1)` leads to the exchanged
configuration. -/
private theorem eq_zero_of_exchange_eq (hL : 3 ≤ L) {η : Sector L N} (h0 : η.1 0 = true)
    (h1 : η.1 1 = false) {y : ZMod L} (h : exchange y (y + 1) η = exchange 0 (0 + 1) η) :
    y = 0 := by
  obtain ⟨ne1, ne2⟩ := one_ne_zero_of_three hL
  have at0 := congrFun (congrArg Subtype.val h) 0
  have at1 := congrFun (congrArg Subtype.val h) 1
  simp only [exchange, Function.comp_apply, zero_add, Equiv.swap_apply_left,
    Equiv.swap_apply_right] at at0 at1
  rw [h1] at at0
  rw [h0] at at1
  by_contra hy
  have hy1 : y + 1 = 0 := by
    by_contra hy1
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hy) (Ne.symm hy1), h0] at at0
    exact Bool.false_ne_true at0.symm
  have h1y : (1 : ZMod L) ≠ y := fun h => ne2 (h ▸ hy1)
  have h1y1 : (1 : ZMod L) ≠ y + 1 := hy1 ▸ ne1
  rw [Equiv.swap_apply_of_ne_of_ne h1y h1y1, h1] at at1
  exact Bool.false_ne_true at1

/-- The rates between the two configurations across the bond `(0, 1)` are `p` and `q`. -/
private theorem exists_rates_eq (p q : ℝ) (hL : 3 ≤ L) (h0 : 0 < N) (hN : N < L) :
    ∃ η η' : Sector L N, η ≠ η' ∧ ringRates p q η η' = p ∧ ringRates p q η' η = q := by
  obtain ⟨η, h0η, h1η⟩ := exists_particle_hole hL h0 hN
  set η' := exchange 0 (0 + 1) η with hη'
  have h0' : η'.1 0 = false := by
    simp only [hη', exchange, Function.comp_apply, zero_add, Equiv.swap_apply_left, h1η]
  have h1' : η'.1 1 = true := by
    simp only [hη', exchange, Function.comp_apply, zero_add, Equiv.swap_apply_right, h0η]
  have hne : η ≠ η' := fun h => by
    rw [← h, h0η] at h0'
    exact Bool.false_ne_true h0'.symm
  have hback : exchange 0 (0 + 1) η' = η := exchange_involutive _ _ η
  refine ⟨η, η', hne, ?_, ?_⟩
  · rw [ringRates, moveRates, sum_eq_single 0]
    · rw [ite_eq_left hη'.symm]
      simp [bondRate, occupation, h0η, h1η]
    · exact fun y _ hy => ite_eq_right fun h => hy (eq_zero_of_exchange_eq hL h0η h1η h)
    · exact fun h => absurd (mem_univ _) h
  · rw [ringRates, moveRates, sum_eq_single 0]
    · rw [ite_eq_left hback]
      simp [bondRate, occupation, h0', h1']
    · refine fun y _ hy => ite_eq_right fun h => hy (eq_zero_of_exchange_eq hL h0η h1η ?_)
      have h' := congrArg (exchange y (y + 1)) h
      rw [exchange_involutive y (y + 1) η'] at h'
      exact h'.symm.trans hη'
    · exact fun h => absurd (mem_univ _) h

/-- **Detailed balance holds exactly for the symmetric process** (`0 < N < L`, `L ≥ 3`). -/
theorem detailedBalance_iff (hL : 3 ≤ L) (h0 : 0 < N) (hN : N < L) :
    (∀ η η', flux (ringRates p q) (uniform L N) η η'
      = flux (ringRates p q) (uniform L N) η' η) ↔ p = q := by
  constructor
  · intro h
    obtain ⟨η, η', hne, h1, h2⟩ := exists_rates_eq p q hL h0 hN
    have := h η η'
    rw [flux, flux, ite_eq_right hne, ite_eq_right hne.symm, h1, h2, uniform, uniform] at this
    have hne' := nonempty_sector (L := L) hN.le
    exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) this
  · rintro rfl η η'
    refine flux_eq_flux_of_move (fun x => exchange_involutive x (x + 1)) (fun x η => ?_) η η'
    have h := bondRate_exchange p p x η
    rw [sub_self, zero_mul, sub_eq_zero] at h
    rw [h, uniform, uniform]

/-- The number of particle–hole pairs at two given sites does not depend on the sites. -/
private theorem sum_particle_hole_eq {x y x' y' : ZMod L} (hxy : x ≠ y) (hxy' : x' ≠ y') :
    ∑ η : Sector L N, occupation η.1 x * (1 - occupation η.1 y)
      = ∑ η : Sector L N, occupation η.1 x' * (1 - occupation η.1 y') := by
  obtain ⟨e, hx, hy⟩ : ∃ e : Equiv.Perm (ZMod L), e x = x' ∧ e y = y' := by
    refine ⟨(Equiv.swap x x').trans (Equiv.swap (Equiv.swap x x' y) y'), ?_, ?_⟩
    · have h1 : x' ≠ Equiv.swap x x' y := fun h =>
        hxy ((Equiv.swap x x').injective ((Equiv.swap_apply_left x x').trans h))
      rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 hxy']
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
  let g : Equiv.Perm (Sector L N) :=
    { toFun := fun η => ⟨η.1 ∘ e, (particleNumber_comp_perm _ _).trans η.2⟩
      invFun := fun η => ⟨η.1 ∘ e.symm, (particleNumber_comp_perm _ _).trans η.2⟩
      left_inv := fun η => Subtype.ext (funext fun i => by simp)
      right_inv := fun η => Subtype.ext (funext fun i => by simp) }
  rw [← Equiv.sum_comp g fun η : Sector L N => occupation η.1 x * (1 - occupation η.1 y)]
  exact sum_congr rfl fun η _ => by
    simp only [g, occupation, Equiv.coe_fn_mk, Function.comp_apply, hx, hy]

/-- The probability of a particle at `x` and a hole at `y ≠ x` is `N (L - N) / (L (L - 1))`. -/
theorem mean_particle_hole (hL : 2 ≤ L) (hN : N ≤ L) {x y : ZMod L} (hxy : x ≠ y) :
    meanOf (uniform L N) (fun η => occupation η.1 x * (1 - occupation η.1 y))
      = N * (L - N) / (L * (L - 1)) := by
  have := nonempty_sector hN
  set A := ∑ η : Sector L N, occupation η.1 x * (1 - occupation η.1 y) with hA
  have hpair : ∀ a b : ZMod L,
      ∑ η : Sector L N, occupation η.1 a * (1 - occupation η.1 b)
        = A - if a = b then A else 0 := by
    intro a b
    split_ifs with h
    · rw [h, sub_self]
      refine sum_eq_zero fun η _ => ?_
      unfold occupation
      split_ifs <;> norm_num
    · rw [sub_zero]
      exact sum_particle_hole_eq h hxy
  have htot : ∑ a : ZMod L, ∑ b : ZMod L,
      ∑ η : Sector L N, occupation η.1 a * (1 - occupation η.1 b)
        = Fintype.card (Sector L N) * (N * (L - N)) := by
    have h1 : ∀ η : Sector L N,
        ∑ a : ZMod L, ∑ b : ZMod L, occupation η.1 a * (1 - occupation η.1 b)
          = (N : ℝ) * (L - N) := fun η => by
      rw [← sum_mul_sum, sum_sub_distrib, sum_occupation, η.2, sum_const, card_univ, ZMod.card,
        nsmul_eq_mul, mul_one]
    rw [sum_congr rfl fun a _ => sum_comm, sum_comm, sum_congr rfl fun η _ => h1 η, sum_const,
      card_univ, nsmul_eq_mul]
  simp only [hpair, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, sum_ite_eq,
    mem_univ, ite_true] at htot
  have hmean : meanOf (uniform L N) (fun η => occupation η.1 x * (1 - occupation η.1 y))
      = (Fintype.card (Sector L N) : ℝ)⁻¹ * A := by
    rw [meanOf, hA, mul_sum]
    exact sum_congr rfl fun η _ => by rw [uniform]
  have hC : (Fintype.card (Sector L N) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (L : ℝ) - 1 ≠ 0 := by linarith
  have hL0 : (L : ℝ) ≠ 0 := by linarith
  rw [hmean, eq_div_iff (mul_ne_zero hL0 hL1), inv_mul_eq_div, div_mul_eq_mul_div, div_eq_iff hC]
  linear_combination htot

/-- **The stationary current through a bond** is `(p - q) N (L - N) / (L (L - 1))`. -/
theorem mean_current (p q : ℝ) (hL : 2 ≤ L) (hN : N ≤ L) (x : ZMod L) :
    meanOf (uniform L N) (fun η => p * (occupation η.1 x * (1 - occupation η.1 (x + 1)))
        - q * ((1 - occupation η.1 x) * occupation η.1 (x + 1)))
      = (p - q) * (N * (L - N) / (L * (L - 1))) := by
  have : Fact (1 < L) := ⟨hL⟩
  have hx : x ≠ x + 1 := fun h => one_ne_zero (α := ZMod L) (left_eq_add.1 h)
  have h1 := mean_particle_hole hL hN hx
  have h2 := mean_particle_hole hL hN hx.symm
  have hsplit : meanOf (uniform L N) (fun η => p * (occupation η.1 x * (1 - occupation η.1 (x + 1)))
        - q * ((1 - occupation η.1 x) * occupation η.1 (x + 1)))
      = p * meanOf (uniform L N) (fun η => occupation η.1 x * (1 - occupation η.1 (x + 1)))
        - q * meanOf (uniform L N) (fun η => occupation η.1 (x + 1) * (1 - occupation η.1 x)) := by
    simp only [meanOf, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun η _ => by ring
  rw [hsplit, h1, h2, sub_mul]

/-- **For `p ≠ q` the stationary state produces entropy** (`p, q > 0`, `0 < N < L`, `L ≥ 3`). -/
theorem entropyProductionRate_pos (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (hL : 3 ≤ L)
    (h0 : 0 < N) (hN : N < L) :
    0 < entropyProductionRate (ringRates p q) (uniform L N) := by
  have := nonempty_sector hN.le
  have hC : (0 : ℝ) < (Fintype.card (Sector L N) : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hr := isRateMatrix_ringRates (L := L) (N := N) hp.le hq.le
  have hrev : IsReversible (ringRates (L := L) (N := N) p q) := fun a b _ => by
    have key : ∀ a b : Sector L N, 0 < ringRates p q a b → 0 < ringRates p q b a := by
      intro a b h
      obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
      rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at hx
      obtain ⟨hab', hc⟩ := hx
      have hab : exchange x (x + 1) a = b := hab'
      have hba : exchange x (x + 1) b = a := hab ▸ exchange_involutive _ _ a
      have hpos : 0 < bondRate p q x b := by
        have h1 := bondRate_exchange p q x a
        rw [hab] at h1
        revert h1 hc
        rw [← hab]
        unfold bondRate occupation exchange
        simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        cases a.1 x <;> cases a.1 (x + 1) <;> simp [hp, hq]
      refine lt_of_lt_of_le hpos (le_of_eq_of_le (ite_eq_left hba).symm
        (single_le_sum (f := fun m => if exchange m (m + 1) b = a then bondRate p q m b else 0)
          (fun m _ => ?_) (mem_univ x)))
      split_ifs
      exacts [bondRate_nonneg hp.le hq.le m b, le_rfl]
    exact ⟨key a b, key b a⟩
  have hpos : ∀ η, 0 < uniform L N η := fun _ => hC
  refine lt_of_lt_of_le ?_ (sum_current_sq_div_activity_le hr hrev hpos)
  obtain ⟨η, η', hne, h1, h2⟩ := exists_rates_eq p q hL h0 hN
  have hterm : ∀ a b, 0 ≤ current (ringRates p q) (uniform L N) a b ^ 2
      / activity (ringRates p q) (uniform L N) a b := fun a b =>
    div_nonneg (sq_nonneg _) (add_nonneg (flux_nonneg hr (fun i => (hpos i).le) a b)
      (flux_nonneg hr (fun i => (hpos i).le) b a))
  refine sum_pos' (fun a _ => sum_nonneg fun b _ => hterm a b)
    ⟨η, mem_univ _, sum_pos' (fun b _ => hterm η b) ⟨η', mem_univ _, ?_⟩⟩
  rw [current, activity, flux, flux, ite_eq_right hne, ite_eq_right hne.symm, h1, h2, uniform,
    uniform]
  refine div_pos (sq_pos_of_ne_zero ?_) (add_pos (mul_pos hC hp) (mul_pos hC hq))
  rw [← mul_sub]
  exact mul_ne_zero hC.ne' (sub_ne_zero.2 hpq)

end PhysicsMath.StatisticalMechanics.ExclusionProcesses

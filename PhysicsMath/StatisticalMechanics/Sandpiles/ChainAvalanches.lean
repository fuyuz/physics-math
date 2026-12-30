module

public import Mathlib.Order.Interval.Finset.SuccPred
public import PhysicsMath.StatisticalMechanics.Sandpiles.Chain
public import PhysicsMath.StatisticalMechanics.Sandpiles.Counting

/-!
# The avalanches of the one-dimensional sandpile

Every avalanche of the chain can be written down, and with it the recurrent configurations: those
with at most one empty site.

## Physical assumptions
The rule of toppling of `Toppling.lean`, the random addition of grains of `Stationary.lean` and the
assumption that an avalanche is over before the next grain is added. These are inputs that describe
a model.

## Main results
- `chain_avalanche`: **every avalanche** (Ruelle and Sen): a grain falls on a site `x`; with
  `a < x < b` the nearest places without a grain, the site `y` with `a < y < b` topples
  `min(x - a, b - x, y - a, b - y)` times, the number of topplings is `(x - a) (b - x)`, and
  afterwards the empty site is `a + b - x`
- `isRecurrent_chain_iff`: the recurrent configurations are those with at most one empty site
- `card_recurrentConfigs_chain`, `det_chainMatrix`: there are `N + 1` of them

## References
- D. Dhar, *Self-organized critical state of sandpile automaton models*, Phys. Rev. Lett. **64**,
  1613 (1990)
- P. Ruelle, S. Sen, *Toppling distributions in one-dimensional Abelian sandpiles*, J. Phys. A
  **25**, L1257 (1992)
-/

@[expose] public section

open Finset Matrix

namespace PhysicsMath.StatisticalMechanics.Sandpiles

variable {N : ℕ}

/-! ### Every avalanche -/

/-- The sites strictly between `a` and `b`. -/
private def between (N : ℕ) (a b : ℤ) : Finset (Fin N) :=
  univ.filter fun y => a < chainPos y ∧ chainPos y < b

private theorem mem_between {a b : ℤ} {y : Fin N} :
    y ∈ between N a b ↔ a < chainPos y ∧ chainPos y < b := by simp [between]

private theorem card_between {a b : ℤ} (ha : 0 ≤ a) (hb : b ≤ N + 1) (hab : a < b) :
    ((between N a b).card : ℤ) = b - a - 1 := by
  have h : (between N a b).card = (Ioo a b).card := by
    refine card_nbij chainPos (fun y hy => mem_Ioo.2 (mem_between.1 hy))
      (fun y _ z _ h => chainPos_inj.1 h) fun p hp => ?_
    rw [mem_coe, mem_Ioo] at hp
    obtain ⟨y, rfl⟩ := exists_chainPos_eq (N := N) (p := p) (by omega) (by omega)
    exact ⟨y, mem_between.2 hp, rfl⟩
  rw [h, Int.card_Ioo]
  omega

/-- Toppling every site between `a` and `b` once: grains leave the two sites next to `a` and `b`,
and the places `a` and `b` receive one. -/
private theorem indicator_vecMul {a b : ℤ} (ha : 0 ≤ a) (hb : b ≤ N + 1) (y : Fin N) :
    ((fun w => if w ∈ between N a b then (1 : ℤ) else 0) ᵥ* chainMatrix N) y
      = 2 * (if a < chainPos y ∧ chainPos y < b then 1 else 0)
        - (if a < chainPos y + 1 ∧ chainPos y + 1 < b then 1 else 0)
        - (if a < chainPos y - 1 ∧ chainPos y - 1 < b then 1 else 0) := by
  set g : ℤ → ℝ := fun p => if a < p ∧ p < b then 1 else 0 with hg
  have h := realMatrix_chain_mulVec_of_zero (N := N) (g := g)
    (ite_eq_right (by omega)) (ite_eq_right (by omega)) y
  have e : (realMatrix (chainMatrix N) *ᵥ fun z => g (chainPos z)) y
      = ((((fun w => if w ∈ between N a b then (1 : ℤ) else 0) ᵥ* chainMatrix N) y : ℤ) : ℝ) := by
    simp only [mulVec, vecMul, dotProduct, Int.cast_sum, Int.cast_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [realMatrix_apply, chainMatrix_comm y w, mul_comm]
    simp only [mem_between, hg, Int.cast_ite, Int.cast_one, Int.cast_zero]
  rw [e] at h
  simp only [hg] at h
  exact_mod_cast h

/-- A wave: all sites between `a` and `b` can topple once each, after a grain has been added at
one of them, `x`. -/
private theorem exists_isLegal_wave {a b : ℤ} {η : Fin N → ℤ} {x : Fin N} (hax : a < chainPos x)
    (hxb : chainPos x < b) (h1 : ∀ y, a < chainPos y → chainPos y < b → η y = 1) :
    ∃ l, IsLegal (chainMatrix N) (η + grains (Pi.single x 1)) l ∧
      counts l = fun y => if y ∈ between N a b then 1 else 0 := by
  refine exists_isLegal_of_burns fun G hG hne => ?_
  -- the site of `G` closest to `x`
  obtain ⟨z, hz, hmin⟩ := exists_min_image G (fun y => (chainPos y - chainPos x).natAbs) hne
  have hzF := mem_between.1 (hG hz)
  have hηz : η z = 1 := h1 z hzF.1 hzF.2
  have hnn : ∀ y ∈ between N a b \ G, 0 ≤ -chainMatrix N y z := fun y hy => by
    have hyz : y ≠ z := fun e => (mem_sdiff.1 hy).2 (e ▸ hz)
    exact neg_nonneg.2 ((isTopplingMatrix_chain N).offDiag_nonpos y z hyz)
  refine ⟨z, hz, ?_⟩
  rw [chainMatrix_self, Pi.add_apply, hηz]
  rcases eq_or_ne z x with rfl | hzx
  · simp only [grains, Pi.single_eq_same]
    have := sum_nonneg hnn
    omega
  have hpos : chainPos z ≠ chainPos x := fun e => hzx (chainPos_inj.1 e)
  obtain ⟨w, hw⟩ := exists_chainPos_eq (N := N)
    (p := if chainPos x < chainPos z then chainPos z - 1 else chainPos z + 1)
    (by
      have := one_le_chainPos z
      have := one_le_chainPos x
      split_ifs <;> omega)
    (by
      have := chainPos_le z
      have := chainPos_le x
      split_ifs <;> omega)
  have hwF : w ∈ between N a b := by
    rw [mem_between, hw]
    split_ifs <;> omega
  have hwG : w ∉ G := fun h => by
    have := hmin w h
    rw [hw] at this
    split_ifs at this <;> omega
  have hwz : -chainMatrix N w z = 1 := by
    have hne' : w ≠ z := fun e => hwG (e ▸ hz)
    have hw' := hw
    simp only [chainPos] at hw' hpos
    rw [chainMatrix, ite_eq_right hne']
    split_ifs at hw'
    · rw [ite_eq_left (show (z : ℤ) = w + 1 by omega),
        ite_eq_right (show ¬(z : ℤ) = w - 1 by omega)]
      rfl
    · rw [ite_eq_right (show ¬(z : ℤ) = w + 1 by omega),
        ite_eq_left (show (z : ℤ) = w - 1 by omega)]
      rfl
  have h := single_le_sum hnn (mem_sdiff.2 ⟨hwF, hwG⟩)
  rw [hwz] at h
  have h0 : 0 ≤ grains (Pi.single x 1 : Fin N → ℕ) z := grains_nonneg _ z
  omega

/-- **Every avalanche of the chain** (Ruelle and Sen). A grain falls on the site `x`; `a` and `b`
are the nearest places without a grain on both sides, which are empty sites or the ends `0` and
`N + 1`. Then the odometer, the size of the avalanche and the final configuration are as follows. -/
theorem chain_avalanche {η : Fin N → ℤ} (hη : η ∈ stableConfigs (chainMatrix N)) {x : Fin N}
    {a b : ℤ} (ha : 0 ≤ a) (hax : a < chainPos x) (hxb : chainPos x < b) (hb : b ≤ N + 1)
    (h1 : ∀ y, a < chainPos y → chainPos y < b → η y = 1)
    (h0 : ∀ y, chainPos y = a ∨ chainPos y = b → η y = 0) :
    (∀ y, odometer (chainMatrix N) (η + grains (Pi.single x 1)) y
        = max 0 (min (min (chainPos x - a) (b - chainPos x))
          (min (chainPos y - a) (b - chainPos y)))) ∧
      ∑ y, odometer (chainMatrix N) (η + grains (Pi.single x 1)) y
        = (chainPos x - a) * (b - chainPos x) ∧
      ∀ y, stabilize (chainMatrix N) (η + grains (Pi.single x 1)) y
        = if chainPos y = a + b - chainPos x then 0
          else if chainPos y = a ∨ chainPos y = b then 1 else η y := by
  have hΔ := isTopplingMatrix_chain N
  induction hn : (min (chainPos x - a) (b - chainPos x)).toNat using Nat.strong_induction_on
    generalizing a b η with
  | _ n ih =>
    obtain ⟨l, hl, hc⟩ := exists_isLegal_wave hax hxb h1
    set e : Fin N → ℤ := η + grains (Pi.single x 1) with he
    have hstab := mem_stableConfigs.1 hη
    have he0 : 0 ≤ e := add_nonneg hstab.1 (grains_nonneg _)
    set η' : Fin N → ℤ := fun y => η y - (2 * (if a < chainPos y ∧ chainPos y < b then 1 else 0)
      - (if a < chainPos y + 1 ∧ chainPos y + 1 < b then 1 else 0)
      - (if a < chainPos y - 1 ∧ chainPos y - 1 < b then 1 else 0)) with hη'
    have hwave : topple (chainMatrix N) e (counts l) = η' + grains (Pi.single x 1) := by
      funext y
      rw [hc, topple, Pi.sub_apply, indicator_vecMul ha hb]
      simp only [he, hη', Pi.add_apply]
      ring
    have hg : ∀ y, grains (Pi.single x 1 : Fin N → ℕ) y
        = if chainPos y = chainPos x then 1 else 0 := fun y => by
      simp only [grains, Pi.single_apply, chainPos_inj]
      split_ifs <;> rfl
    have h01 : ∀ y, 0 ≤ η y ∧ η y < 2 := fun y =>
      ⟨hstab.1 y, by simpa only [chainMatrix_self] using hstab.2 y⟩
    have hodo := hl.odometer_eq_add hΔ he0
    have hfin := hl.stabilize_eq hΔ he0
    rw [hwave, hc] at hodo
    rw [hwave] at hfin
    have hsum1 : ∑ y : Fin N, (if y ∈ between N a b then (1 : ℤ) else 0) = b - a - 1 := by
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one,
        card_between ha hb (hax.trans hxb)]
    by_cases hbase : chainPos x = a + 1 ∨ chainPos x = b - 1
    · -- the last wave: the result is stable
      have hval : ∀ y, η' y + grains (Pi.single x 1) y
          = if chainPos y = a + b - chainPos x then 0
            else if chainPos y = a ∨ chainPos y = b then 1 else η y := fun y => by
        have hy := h01 y
        have hy1 := h1 y
        have hy0 := h0 y
        rw [hg]
        simp only [hη']
        split_ifs <;> omega
      have hstable : IsStable (chainMatrix N) (η' + grains (Pi.single x 1)) := fun y => by
        have := h01 y
        rw [chainMatrix_self, Pi.add_apply, hval]
        split_ifs <;> omega
      rw [odometer_of_isStable hΔ.offDiag_nonpos hstable, add_zero] at hodo
      rw [stabilize_of_isStable hΔ.offDiag_nonpos hstable] at hfin
      refine ⟨fun y => ?_, ?_, fun y => ?_⟩
      · rw [hodo]
        simp only [mem_between]
        split_ifs <;> omega
      · rw [hodo, hsum1]
        rcases hbase with h | h
        · rw [h]
          ring
        · rw [h]
          ring
      · rw [hfin, Pi.add_apply, hval]
    · -- the next wave starts one site further in
      have hax' : a + 1 < chainPos x := by omega
      have hxb' : chainPos x < b - 1 := by omega
      have h1' : ∀ y, a + 1 < chainPos y → chainPos y < b - 1 → η' y = 1 := fun y hy hy' => by
        have := h1 y (by omega) (by omega)
        simp only [hη']
        split_ifs <;> omega
      have h0' : ∀ y, chainPos y = a + 1 ∨ chainPos y = b - 1 → η' y = 0 := fun y hy => by
        have := h1 y (by omega) (by omega)
        simp only [hη']
        split_ifs <;> omega
      have hmem : η' ∈ stableConfigs (chainMatrix N) := by
        refine mem_stableConfigs.2 ⟨fun y => ?_, fun y => ?_⟩
        all_goals
          have hy := h01 y
          have hy1 := h1 y
          have hy0 := h0 y
          try rw [chainMatrix_self]
          simp only [hη', Pi.zero_apply]
          split_ifs <;> omega
      obtain ⟨hu, hs, hf⟩ := ih (min (chainPos x - (a + 1)) (b - 1 - chainPos x)).toNat
        (by omega) hmem (a := a + 1) (b := b - 1) (by omega) hax' hxb' (by omega) h1' h0' rfl
      refine ⟨fun y => ?_, ?_, fun y => ?_⟩
      · rw [hodo, Pi.add_apply, hu]
        simp only [mem_between]
        split_ifs <;> omega
      · simp only [hodo, Pi.add_apply, sum_add_distrib, hsum1, hs]
        ring
      · rw [hfin, hf, show a + 1 + (b - 1) - chainPos x = a + b - chainPos x by ring]
        have hy1 := h1 y
        have hy0 := h0 y
        simp only [hη']
        split_ifs <;> omega

/-! ### The recurrent configurations -/

/-- A configuration with at most one empty site. -/
private def AtMostOneEmpty (η : Fin N → ℤ) : Prop := ∀ y z, η y = 0 → η z = 0 → y = z

private theorem exists_gap {η : Fin N → ℤ} (h01 : ∀ y, 0 ≤ η y ∧ η y < 2)
    (hS : AtMostOneEmpty η) {x : Fin N} (hx : η x = 1) :
    ∃ a b : ℤ, 0 ≤ a ∧ a < chainPos x ∧ chainPos x < b ∧ b ≤ N + 1 ∧
      (∀ y, a < chainPos y → chainPos y < b → η y = 1) ∧
      (∀ y, chainPos y = a ∨ chainPos y = b → η y = 0) ∧
      ∀ y, η y = 0 → chainPos y = a ∨ chainPos y = b := by
  have hx1 := one_le_chainPos x
  have hx2 := chainPos_le x
  have h1 : ∀ y, η y ≠ 0 → η y = 1 := fun y h => by
    have := h01 y
    omega
  by_cases h : ∃ z, η z = 0
  swap
  · push Not at h
    refine ⟨0, N + 1, le_rfl, by omega, by omega, le_rfl, fun y _ _ => h1 y (h y),
      fun y hy => ?_, fun y hy => absurd hy (h y)⟩
    have := one_le_chainPos y
    have := chainPos_le y
    omega
  obtain ⟨z, hz⟩ := h
  have hzx : chainPos z ≠ chainPos x := fun e => by
    rw [chainPos_inj.1 e, hx] at hz
    exact one_ne_zero hz
  have hz1 := one_le_chainPos z
  have hz2 := chainPos_le z
  have huniq : ∀ y, chainPos y ≠ chainPos z → η y = 1 := fun y h =>
    h1 y fun hy => h (chainPos_inj.2 (hS y z hy hz))
  have hzero : ∀ y, η y = 0 → chainPos y = chainPos z := fun y hy => chainPos_inj.2 (hS y z hy hz)
  have hat : ∀ y, chainPos y = chainPos z → η y = 0 := fun y hy => chainPos_inj.1 hy ▸ hz
  rcases lt_or_gt_of_ne hzx with h | h
  · refine ⟨chainPos z, N + 1, by omega, h, by omega, le_rfl,
      fun y hy _ => huniq y hy.ne', fun y hy => ?_, fun y hy => .inl (hzero y hy)⟩
    have := chainPos_le y
    exact hat y (by omega)
  · refine ⟨0, chainPos z, le_rfl, by omega, h, by omega,
      fun y _ hy => huniq y hy.ne, fun y hy => ?_, fun y hy => .inr (hzero y hy)⟩
    have := one_le_chainPos y
    exact hat y (by omega)

private theorem atMostOneEmpty_addGrain (x : Fin N)
    {η : StableConfig (chainMatrix N)} (hS : AtMostOneEmpty (η : Fin N → ℤ)) :
    AtMostOneEmpty
      (addGrain (isTopplingMatrix_chain N) x η : StableConfig (chainMatrix N)).1 := by
  have h01 : ∀ y, 0 ≤ (η : Fin N → ℤ) y ∧ (η : Fin N → ℤ) y < 2 := fun y =>
    ⟨η.nonneg y, by simpa only [chainMatrix_self] using η.isStable y⟩
  have hcoe : (addGrain (isTopplingMatrix_chain N) x η : StableConfig (chainMatrix N)).1
      = stabilize (chainMatrix N) (η + grains (Pi.single x 1)) := rfl
  rw [hcoe]
  have hg : ∀ y, grains (Pi.single x 1 : Fin N → ℕ) y = if y = x then 1 else 0 := fun y => by
    simp only [grains, Pi.single_apply]
    split_ifs <;> rfl
  by_cases hx : (η : Fin N → ℤ) x = 0
  · have hstable : IsStable (chainMatrix N) (η + grains (Pi.single x 1)) := fun y => by
      have := h01 y
      rw [chainMatrix_self, Pi.add_apply, hg]
      split_ifs with h
      · subst h
        omega
      · omega
    rw [stabilize_of_isStable (isTopplingMatrix_chain N).offDiag_nonpos hstable]
    intro y z hy hz
    have key : ∀ w, ((η : Fin N → ℤ) + grains (Pi.single x 1)) w = 0 → (η : Fin N → ℤ) w = 0 :=
      fun w hw => by
        have := h01 w
        have := grains_nonneg (Pi.single x 1 : Fin N → ℕ) w
        rw [Pi.add_apply] at hw
        simp only [Pi.zero_apply] at this
        omega
    exact hS y z (key y hy) (key z hz)
  · have hx1 : (η : Fin N → ℤ) x = 1 := by
      have := h01 x
      omega
    obtain ⟨a, b, ha, hax, hxb, hb, h1, h0, hz⟩ := exists_gap h01 hS hx1
    have hav := (chain_avalanche η.2 ha hax hxb hb h1 h0).2.2
    have key : ∀ w, stabilize (chainMatrix N) (η + grains (Pi.single x 1)) w = 0 →
        chainPos w = a + b - chainPos x := fun w hw => by
      rw [hav] at hw
      split_ifs at hw with h2 h3
      · exact h2
      · exact absurd hw one_ne_zero
      · exact absurd (hz w hw) h3
    exact fun y z hy hz => chainPos_inj.1 ((key y hy).trans (key z hz).symm)

/-- **The recurrent configurations of the chain are those with at most one empty site.** -/
theorem isRecurrent_chain_iff (η : StableConfig (chainMatrix N)) :
    IsRecurrent (isTopplingMatrix_chain N) η
      ↔ ∀ y z, (η : Fin N → ℤ) y = 0 → (η : Fin N → ℤ) z = 0 → y = z := by
  set hΔ := isTopplingMatrix_chain N
  have hmax : ∀ y, (maxConfig hΔ : Fin N → ℤ) y = 1 := fun y => by
    rw [coe_maxConfig, chainMatrix_self]
    rfl
  constructor
  · intro h
    obtain ⟨ξ, rfl⟩ := isRecurrent_iff_exists_addGrains_maxConfig.1 h
    change AtMostOneEmpty (addGrains hΔ ξ (maxConfig hΔ)).1
    refine grains_induction (P := fun ξ => AtMostOneEmpty (addGrains hΔ ξ (maxConfig hΔ)).1)
      ?_ (fun ξ x ih => ?_) ξ
    · rw [addGrains_zero]
      intro y _ hy
      rw [hmax] at hy
      exact absurd hy one_ne_zero
    · rw [← addGrains_addGrains]
      exact atMostOneEmpty_addGrain x ih
  intro hS
  have h01 : ∀ y, 0 ≤ (η : Fin N → ℤ) y ∧ (η : Fin N → ℤ) y < 2 := fun y =>
    ⟨η.nonneg y, by simpa only [chainMatrix_self] using η.isStable y⟩
  by_cases h : ∃ z, (η : Fin N → ℤ) z = 0
  swap
  · push Not at h
    have e : η = maxConfig hΔ := Subtype.ext <| funext fun y => by
      have := h01 y
      have := h y
      rw [hmax]
      omega
    exact e ▸ isRecurrent_maxConfig
  obtain ⟨z, hz⟩ := h
  have hz1 := one_le_chainPos z
  have hz2 := chainPos_le z
  obtain ⟨x, hx⟩ := exists_chainPos_eq (N := N) (p := N + 1 - chainPos z) (by omega) (by omega)
  have hx1 := one_le_chainPos x
  have hx2 := chainPos_le x
  -- a grain on the full chain at `x` leaves the empty site at `N + 1 - x`
  have hav := (chain_avalanche (maxConfig hΔ).2 (x := x) (a := 0) (b := N + 1) le_rfl
    (by omega) (by omega) le_rfl (fun y _ _ => hmax y) fun y hy => by
      have := one_le_chainPos y
      have := chainPos_le y
      omega).2.2
  have e : η = addGrain hΔ x (maxConfig hΔ) := Subtype.ext <| funext fun y => by
    have hy1 := one_le_chainPos y
    have hy2 := chainPos_le y
    change _ = stabilize (chainMatrix N) ((maxConfig hΔ : Fin N → ℤ) + grains (Pi.single x 1)) y
    rw [hav, hmax, show (0 : ℤ) + (N + 1) - chainPos x = chainPos z by omega,
      ite_eq_right (show ¬(chainPos y = 0 ∨ chainPos y = N + 1) by omega)]
    split_ifs with h
    · rw [chainPos_inj.1 h, hz]
    · have := h01 y
      have : (η : Fin N → ℤ) y ≠ 0 := fun hy => h (chainPos_inj.2 (hS y z hy hz))
      omega
  exact e ▸ isRecurrent_maxConfig.addGrains _

/-- **The chain has `N + 1` recurrent configurations.** -/
theorem card_recurrentConfigs_chain (N : ℕ) :
    (recurrentConfigs (isTopplingMatrix_chain N)).card = N + 1 := by
  set hΔ := isTopplingMatrix_chain N
  have hmem : ∀ z : Fin N,
      Function.update (maxConfig hΔ : Fin N → ℤ) z 0 ∈ stableConfigs (chainMatrix N) := fun z => by
    have h : ∀ y, 0 ≤ Function.update (maxConfig hΔ : Fin N → ℤ) z 0 y ∧
        Function.update (maxConfig hΔ : Fin N → ℤ) z 0 y < 2 := fun y => by
      rw [Function.update_apply, coe_maxConfig, chainMatrix_self]
      split_ifs <;> omega
    exact mem_stableConfigs.2 ⟨fun y => (h y).1, fun y => by
      rw [chainMatrix_self]; exact (h y).2⟩
  set f : Option (Fin N) → StableConfig (chainMatrix N) := fun o =>
    o.elim (maxConfig hΔ) fun z => ⟨_, hmem z⟩ with hf
  have hmax : ∀ y, (maxConfig hΔ : Fin N → ℤ) y = 1 := fun y => by
    rw [coe_maxConfig, chainMatrix_self]
    rfl
  have hzero : ∀ o y, (f o : Fin N → ℤ) y = 0 ↔ o = some y := by
    rintro (_ | z) y
    · simp [hf, hmax]
    · simp only [hf, Option.elim_some, Function.update_apply, hmax, Option.some_inj]
      split_ifs with h
      · simp [h]
      · simp [Ne.symm h]
  have himage : recurrentConfigs hΔ = univ.image f := by
    ext η
    rw [mem_recurrentConfigs, isRecurrent_chain_iff, mem_image]
    constructor
    swap
    · rintro ⟨o, -, rfl⟩ y z hy hz
      rw [hzero] at hy hz
      exact Option.some_inj.1 (hy.symm.trans hz)
    intro hS
    have h01 : ∀ y, 0 ≤ (η : Fin N → ℤ) y ∧ (η : Fin N → ℤ) y < 2 := fun y =>
      ⟨η.nonneg y, by simpa only [chainMatrix_self] using η.isStable y⟩
    by_cases h : ∃ z, (η : Fin N → ℤ) z = 0
    · obtain ⟨z, hz⟩ := h
      refine ⟨some z, mem_univ _, Subtype.ext <| funext fun y => ?_⟩
      change Function.update (maxConfig hΔ : Fin N → ℤ) z 0 y = _
      rw [Function.update_apply, hmax]
      split_ifs with hy
      · rw [hy, hz]
      · have := h01 y
        have : (η : Fin N → ℤ) y ≠ 0 := fun h => hy (hS y z h hz)
        omega
    · push Not at h
      refine ⟨none, mem_univ _, Subtype.ext <| funext fun y => ?_⟩
      have := h01 y
      have := h y
      change (maxConfig hΔ : Fin N → ℤ) y = _
      rw [hmax]
      omega
  have hinj : Function.Injective f := fun o o' h => by
    refine Option.ext fun y => ?_
    rw [← hzero, ← hzero, h]
  rw [himage, card_image_of_injective _ hinj, card_univ, Fintype.card_option, Fintype.card_fin]

/-- The determinant of the toppling matrix of the chain is `N + 1`. -/
theorem det_chainMatrix (N : ℕ) : (chainMatrix N).det = N + 1 := by
  rw [← card_recurrentConfigs (isTopplingMatrix_chain N), card_recurrentConfigs_chain,
    Nat.cast_add_one]

end PhysicsMath.StatisticalMechanics.Sandpiles

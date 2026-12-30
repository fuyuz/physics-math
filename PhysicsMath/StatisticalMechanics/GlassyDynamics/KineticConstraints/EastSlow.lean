module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Bounds
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.KineticConstraints.EastBarrier

/-!
# The East model relaxes more slowly than by Arrhenius' law

Let `λ = log₂ (1/q)`, `m = ⌊λ/2⌋` and `q ≤ 1/4`. For every length `L ≥ 2^m` the spectral gap is at
most `2 · 2^{-λ²/4 + λ/2}`: the relaxation time is at least `½ √q 2^{λ²/4}`. For `T → 0` this is
of the order `e^{c/T²}` and grows faster than `e^{C/T}` for every `C`, although nothing happens in
equilibrium. The slow function is the indicator of the set of the configurations whose first `2^m`
sites can be reached from the filled ones with at most `m` empty sites: its flux goes through
configurations with `m` empty sites among the first `2^m`, which are rare.

A system started in equilibrium inside this set remembers it for a long time
(`le_probability_barrierSet`).

## Physical assumptions (inputs that describe the system)
The East model (`East.lean`).

## Main results
- `spectralGap_eastRates_le`
- `exists_spectralGap_eastRates_le_exp`: slower than `e^{-C/T}` for every `C`
- `le_probability_barrierSet`: memory along the solutions of the master equation

## Not covered
The exact asymptotics `e^{(1/(2 T² log 2))(1 + o(1))}` of the relaxation time (Cancrini,
Martinelli, Roberto and Toninelli); the constant `λ²/4` here is half of it. The positivity of the
gap, uniformly in `L`, is in `EastGap.lean`.

## References
- D. Aldous, P. Diaconis, *The Asymmetric One-Dimensional Constrained Ising Model: Rigorous
  Results*, J. Stat. Phys. **107**, 945 (2002)
- N. Cancrini, F. Martinelli, C. Roberto, C. Toninelli, *Kinetically constrained spin models*,
  Probab. Theory Relat. Fields **140**, 459 (2008)
- P. Sollich, M. R. Evans, Phys. Rev. Lett. **83**, 3238 (1999)
-/

@[expose] public section

open Finset Relation
open scoped symmDiff

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

open Mathematics StochasticThermodynamics

variable {L m : ℕ} {q T : ℝ}

open Classical in
/-- The configurations whose first `2^m` sites can be reached from the filled ones with at most `m`
empty sites. -/
noncomputable def barrierSet (m L : ℕ) : Finset (Finset (Fin L)) :=
  {S | PebbleReach m ∅ (blockSites (2 ^ m) S)}

theorem mem_barrierSet {S : Finset (Fin L)} :
    S ∈ barrierSet m L ↔ PebbleReach m ∅ (blockSites (2 ^ m) S) := by
  classical
  simp [barrierSet]

/-- One leaves the set only through configurations with `m` empty sites in the block, by emptying
one more of its sites. -/
private theorem of_leaving {S : Finset (Fin L)} {x : Fin L} (hS : S ∈ barrierSet m L)
    (hx : IsFree S x) (hout : flipSite S x ∉ barrierSet m L) :
    #(blockSites (2 ^ m) S) = m ∧ x ∉ S := by
  rw [mem_barrierSet] at hS hout
  rcases blockSites_flipSite (M := 2 ^ m) hx with ⟨_, h⟩ | ⟨hxM, hstep, heq⟩
  · exact absurd (h ▸ hS) hout
  have hcard : #(blockSites (2 ^ m) S) ≤ m := by
    rcases ReflTransGen.cases_tail hS with h | ⟨_, _, h⟩
    · simp [h]
    · exact h.2.2
  have hbig : m < #(blockSites (2 ^ m) (flipSite S x)) := by
    by_contra h
    exact hout (hS.tail ⟨hstep, hcard, by omega⟩)
  have hxS : x ∉ S := fun hmem => by
    have hin : x.val + 1 ∈ blockSites (2 ^ m) S := mem_blockSites.2 ⟨⟨x, hmem, rfl⟩, hxM⟩
    have : blockSites (2 ^ m) (flipSite S x) = (blockSites (2 ^ m) S).erase (x.val + 1) := by
      rw [heq]
      ext s
      rw [Finset.mem_symmDiff, Finset.mem_singleton, mem_erase]
      by_cases hs : s = x.val + 1 <;> simp [hs, hin]
    rw [this] at hbig
    exact absurd (card_erase_le.trans hcard) (not_le.2 hbig)
  refine ⟨le_antisymm hcard ?_, hxS⟩
  have : #(blockSites (2 ^ m) (flipSite S x)) ≤ #(blockSites (2 ^ m) S) + 1 := by
    rw [heq]
    refine (card_le_card symmDiff_le_sup).trans ((Finset.card_union_le _ _).trans ?_)
    rw [card_singleton]
  omega

private theorem card_filter_val_lt (M : ℕ) : #{x : Fin L | x.val + 1 ≤ M} ≤ M := by
  refine (card_le_card_of_injOn (t := range M) (·.val) (fun x hx => ?_)
    Fin.val_injective.injOn).trans_eq (card_range M)
  simp only [coe_filter, Set.mem_ofPred_eq] at hx
  simp only [coe_range, Set.mem_Iio]
  have := hx.2
  omega

/-- The probability to have at least `k` given sites empty is small: union bound. -/
private theorem sum_productWeight_card_le (hq : 0 ≤ q) (hq1 : q ≤ 1) (M k : ℕ)
    (B : Finset (Finset (Fin L))) (hB : ∀ S ∈ B, k ≤ #(blockSites M S)) :
    ∑ S ∈ B, productWeight q S ≤ (M : ℝ) ^ k * q ^ k := by
  have hw : ∀ S : Finset (Fin L), 0 ≤ productWeight q S := fun S =>
    mul_nonneg (pow_nonneg hq _) (pow_nonneg (sub_nonneg.2 hq1) _)
  set first : Finset (Fin L) := {x | x.val + 1 ≤ M} with hfirst
  calc ∑ S ∈ B, productWeight q S
      ≤ ∑ S ∈ B, ∑ A ∈ first.powersetCard k, if A ⊆ S then productWeight q S else 0 := by
        refine sum_le_sum fun S hS => ?_
        have h := hB S hS
        rw [card_blockSites] at h
        obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq h
        have hAf : A ∈ first.powersetCard k := mem_powersetCard.2
          ⟨fun a ha => mem_filter.2 ⟨mem_univ _, (mem_filter.1 (hA ha)).2⟩, hAc⟩
        refine le_trans (le_of_eq ?_) (single_le_sum (fun A _ => ?_) hAf)
        · have hAS : A ⊆ S := hA.trans (filter_subset _ _)
          simp [hAS]
        · split_ifs
          exacts [hw S, le_rfl]
    _ = ∑ A ∈ first.powersetCard k, ∑ S ∈ B, if A ⊆ S then productWeight q S else 0 := sum_comm
    _ ≤ ∑ A ∈ first.powersetCard k, q ^ k := by
        refine sum_le_sum fun A hA => ?_
        rw [← (mem_powersetCard.1 hA).2, ← sum_productWeight_superset q A, ← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
          fun S _ _ => hw S
    _ = (#first).choose k * q ^ k := by rw [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ (M : ℝ) ^ k * q ^ k := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq _)
        exact_mod_cast (Nat.choose_le_pow _ _).trans
          (Nat.pow_le_pow_left (card_filter_val_lt M) _)

/-- The numbers needed for the bound: with `λ = log₂ (1/q)` and `m = ⌊λ/2⌋`. -/
private theorem barrier_numbers (hq : 0 < q) (hq4 : q ≤ 1 / 4)
    (hm : m = ⌊Real.logb 2 q⁻¹ / 2⌋₊) :
    1 ≤ m ∧ (2 : ℝ) ^ m * q ≤ 1 / 2
      ∧ 2 * ((2 : ℝ) ^ m) ^ (m + 1) * q ^ m
        ≤ 2 * (2 : ℝ) ^ (-(Real.logb 2 q⁻¹) ^ 2 / 4 + Real.logb 2 q⁻¹ / 2) := by
  set l := Real.logb 2 q⁻¹ with hl
  have hq2 : (2 : ℝ) ^ (-l) = q := by
    rw [Real.rpow_neg zero_le_two, hl,
      Real.rpow_logb two_pos (by norm_num) (inv_pos.2 hq), inv_inv]
  have hl2 : 2 ≤ l := by
    rw [hl, Real.le_logb_iff_rpow_le one_lt_two (inv_pos.2 hq), Real.rpow_two,
      le_inv_comm₀ (by positivity) hq]
    exact hq4.trans_eq (by norm_num)
  have hm1 : 1 ≤ m := by
    rw [hm]
    exact Nat.le_floor (by push_cast; linarith)
  have hml : (m : ℝ) ≤ l / 2 := by
    rw [hm]
    exact Nat.floor_le (by linarith)
  have hlm : l / 2 < m + 1 := by
    rw [hm]
    exact Nat.lt_floor_add_one _
  have hpow : ∀ a b : ℕ, ((2 : ℝ) ^ a) * q ^ b = (2 : ℝ) ^ ((a : ℝ) - l * b) := fun a b => by
    rw [← hq2, ← Real.rpow_natCast (2 ^ (-l)) b, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast 2 a, ← Real.rpow_add two_pos]
    congr 1
    ring
  refine ⟨hm1, ?_, ?_⟩
  · have h := hpow m 1
    rw [pow_one, Nat.cast_one, mul_one] at h
    rw [h, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  · rw [mul_assoc, ← pow_mul, hpow]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) zero_le_two
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 hml) (sub_nonneg.2 hlm.le)]

/-- The flux out of the set is small compared with the variance of its indicator. -/
private theorem barrierSet_bounds (hq : 0 < q) (hq4 : q ≤ 1 / 4)
    (hm : m = ⌊Real.logb 2 q⁻¹ / 2⌋₊) (hL : 2 ^ m ≤ L) :
    let f : Finset (Fin L) → ℝ := fun S => if S ∈ barrierSet m L then 1 else 0
    0 < weightedVariance (productWeight q) f ∧
      chainDirichletForm (eastRates q L) (productWeight q) f
        ≤ 2 * (2 : ℝ) ^ (-(Real.logb 2 q⁻¹) ^ 2 / 4 + Real.logb 2 q⁻¹ / 2)
          * weightedVariance (productWeight q) f := by
  intro f
  obtain ⟨hm1, hMq, hnum⟩ := barrier_numbers hq hq4 hm
  have hq1 : q ≤ 1 := by linarith
  have hw : ∀ S : Finset (Fin L), 0 ≤ productWeight q S := fun S =>
    mul_nonneg (pow_nonneg hq.le _) (pow_nonneg (sub_nonneg.2 hq1) _)
  set B := barrierSet m L with hB
  set P := ∑ S ∈ B, productWeight q S with hP
  have hcompl : ∑ S ∈ Bᶜ, productWeight q S = 1 - P := by
    rw [hP, eq_sub_iff_add_eq, sum_compl_add_sum, sum_productWeight]
  -- the probability of the set is at least one half
  have hlow : 1 / 2 ≤ P := by
    have h : ∑ S ∈ Bᶜ, productWeight q S ≤ ((2 ^ m : ℕ) : ℝ) ^ 1 * q ^ 1 := by
      refine sum_productWeight_card_le hq.le hq1 _ _ _ fun S hS => ?_
      refine card_pos.2 (ne_empty_iff_nonempty.1 fun h => mem_compl.1 hS ?_)
      rw [hB, mem_barrierSet, h]
      exact .refl
    rw [hcompl, pow_one, pow_one, Nat.cast_pow, Nat.cast_ofNat] at h
    linarith
  -- the last site of the block is filled in the set
  have hup : q ≤ 1 - P := by
    have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    set x0 : Fin L := ⟨2 ^ m - 1, by omega⟩ with hx0
    have h := sum_productWeight_superset q ({x0} : Finset (Fin L))
    rw [card_singleton, pow_one] at h
    refine h.symm.trans_le (le_of_le_of_eq ?_ hcompl)
    refine sum_le_sum_of_subset_of_nonneg (fun S hS => mem_compl.2 fun hSB => ?_) fun S _ _ => hw S
    rw [hB, mem_barrierSet] at hSB
    have hmem : 2 ^ m ∈ blockSites (2 ^ m) S := mem_blockSites.2
      ⟨⟨x0, singleton_subset_iff.1 (mem_filter.1 hS).2, by simp only [hx0]; omega⟩, le_rfl⟩
    have := PebbleReach.add_one_le_two_pow hSB hmem
    omega
  have hvar : weightedVariance (productWeight q) f = P * (1 - P) :=
    weightedVariance_indicator (sum_productWeight q L) B
  have hvarq : q / 2 ≤ P * (1 - P) := by
    have := mul_le_mul hlow hup hq.le (by linarith)
    linarith
  refine ⟨hvar ▸ lt_of_lt_of_le (by linarith) hvarq, ?_⟩
  have hD : chainDirichletForm (eastRates q L) (productWeight q) f
      ≤ (((2 ^ m : ℕ) : ℝ) ^ m * q ^ m) * (((2 ^ m : ℕ) : ℝ) * q) := by
    rw [chainDirichletForm_indicator (eastRates_reversible q)]
    set C := {S ∈ B | #(blockSites (2 ^ m) S) = m} with hC
    have hrow : ∀ S ∈ B, ∑ S' ∈ Bᶜ, productWeight q S * eastRates q L S S'
        ≤ if #(blockSites (2 ^ m) S) = m
            then productWeight q S * (((2 ^ m : ℕ) : ℝ) * q) else 0 := by
      intro S hS
      have h1 : ∑ S' ∈ Bᶜ, eastRates q L S S'
          = ∑ S', eastRates q L S S' * if S' ∈ Bᶜ then 1 else 0 := by
        simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
      have h2 : ∑ S' ∈ Bᶜ, eastRates q L S S'
          ≤ ∑ x : Fin L, if #(blockSites (2 ^ m) S) = m ∧ x.val + 1 ≤ 2 ^ m then q else 0 := by
        rw [h1, sum_eastRates_mul]
        refine sum_le_sum fun x _ => ?_
        by_cases hout : IsFree S x ∧ flipSite S x ∈ Bᶜ
        · obtain ⟨hf, ho⟩ := hout
          rw [mem_compl] at ho
          obtain ⟨hc, hxS⟩ := of_leaving hS hf ho
          have hxM : x.val + 1 ≤ 2 ^ m := by
            rcases blockSites_flipSite (M := 2 ^ m) hf with ⟨_, h⟩ | ⟨h, _⟩
            · rw [hB, mem_barrierSet, h, ← mem_barrierSet, ← hB] at ho
              exact absurd hS ho
            · exact h
          rw [ite_eq_left hf, ite_eq_right hxS, ite_eq_left (mem_compl.2 ho), mul_one,
            ite_eq_left ⟨hc, hxM⟩]
        · have h0 : (if IsFree S x then (if x ∈ S then 1 - q else q)
              * (if flipSite S x ∈ Bᶜ then (1 : ℝ) else 0) else 0) = 0 := by
            by_cases hf : IsFree S x
            · rw [ite_eq_left hf, ite_eq_right fun h => hout ⟨hf, h⟩, mul_zero]
            · rw [ite_eq_right hf]
          rw [h0]
          split_ifs
          exacts [hq.le, le_rfl]
      rw [← mul_sum]
      split_ifs with hc
      · refine mul_le_mul_of_nonneg_left (h2.trans ?_) (hw S)
        simp only [hc, true_and]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_val_lt _) hq.le
      · simp only [hc, false_and, ite_false, sum_const_zero] at h2
        exact mul_nonpos_of_nonneg_of_nonpos (hw S) h2
    refine (sum_le_sum hrow).trans ?_
    rw [← sum_filter, ← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) hq.le)
    exact sum_productWeight_card_le hq.le hq1 _ _ _ fun S hS => (mem_filter.1 hS).2.ge
  refine hD.trans ?_
  rw [hvar, Nat.cast_pow, Nat.cast_ofNat]
  refine le_trans ?_ (mul_le_mul hnum hvarq (by linarith) (by positivity))
  refine le_of_eq ?_
  rw [pow_succ]
  ring

/-- **The relaxation of the East model is slow**: for `q ≤ 1/4`, `λ = log₂ (1/q)` and every length
`L ≥ 2^⌊λ/2⌋`, the spectral gap is at most `2 · 2^{-λ²/4 + λ/2}`. -/
theorem spectralGap_eastRates_le (hq : 0 < q) (hq4 : q ≤ 1 / 4)
    (hL : 2 ^ ⌊Real.logb 2 q⁻¹ / 2⌋₊ ≤ L) :
    spectralGap (eastRates q L) (productWeight q)
      ≤ 2 * (2 : ℝ) ^ (-(Real.logb 2 q⁻¹) ^ 2 / 4 + Real.logb 2 q⁻¹ / 2) := by
  have hq1 : q ≤ 1 := by linarith
  obtain ⟨hvar, hD⟩ := barrierSet_bounds (L := L) hq hq4 rfl hL
  refine (spectralGap_le_div (fun S => ?_) (fun S S' _ => eastRates_nonneg hq.le hq1 S S')
    hvar).trans ((div_le_iff₀ hvar).2 hD)
  exact mul_nonneg (pow_nonneg hq.le _) (pow_nonneg (sub_nonneg.2 hq1) _)

/-- **Slower than Arrhenius' law**: for every `C`, at low temperatures the spectral gap of long
enough chains is below `e^{-C/T}`. -/
theorem exists_spectralGap_eastRates_le_exp (C : ℝ) :
    ∃ T₀ > 0, ∀ T ∈ Set.Ioo 0 T₀, ∃ L₀, ∀ L ≥ L₀,
      spectralGap (eastRates (emptyProbability T) L) (productWeight (emptyProbability T))
        ≤ Real.exp (-C / T) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := max (4 * Real.log 2 * (max C 0 + 1)) 4 with hK
  have hK4 : (4 : ℝ) ≤ K := le_max_right _ _
  refine ⟨K⁻¹, inv_pos.2 (by linarith), fun T hT => ?_⟩
  obtain ⟨hT0, hTK⟩ := hT
  set q := emptyProbability T with hq
  refine ⟨2 ^ ⌊Real.logb 2 q⁻¹ / 2⌋₊, fun L hL => ?_⟩
  -- `x = log (1/q)` is at least `1/T`
  set x := Real.log q⁻¹ with hx
  have hqinv : q⁻¹ = 1 + Real.exp (1 / T) := by rw [hq, emptyProbability, inv_inv]
  have hxT : 1 / T ≤ x := by
    rw [hx, hqinv, Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hKT : K < 1 / T := by
    rw [one_div]
    exact (lt_inv_comm₀ hT0 (by linarith)).1 hTK
  have hxK : K ≤ x := hKT.le.trans hxT
  have hq4 : q ≤ 1 / 4 := by
    have h : 4 ≤ q⁻¹ := by
      rw [hqinv]
      have := Real.add_one_le_exp (1 / T)
      linarith
    rw [one_div]
    exact (le_inv_comm₀ (by norm_num) emptyProbability_pos).1 h
  refine (spectralGap_eastRates_le emptyProbability_pos hq4 hL).trans ?_
  have hl : Real.logb 2 q⁻¹ = x / Real.log 2 := rfl
  rw [hl, Real.rpow_def_of_pos two_pos]
  have h2 : (2 : ℝ) * Real.exp (Real.log 2 * (-(x / Real.log 2) ^ 2 / 4 + x / Real.log 2 / 2))
      = Real.exp (Real.log 2 - x ^ 2 / (4 * Real.log 2) + x / 2) := by
    have h : ∀ y, (2 : ℝ) * Real.exp y = Real.exp (Real.log 2 + y) := fun y => by
      rw [Real.exp_add, Real.exp_log two_pos]
    rw [h]
    congr 1
    field_simp
    ring
  rw [h2, Real.exp_le_exp, neg_div]
  have hCT : C / T ≤ max C 0 * x := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hxT (le_max_right _ _))
  have hsq : (max C 0 + 1) * x ≤ x ^ 2 / (4 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right ((le_max_left _ 4).trans hxK) (show 0 ≤ x by linarith)
    nlinarith
  have hlog1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have : max C 0 * x + Real.log 2 - x ^ 2 / (4 * Real.log 2) + x / 2 ≤ 0 := by nlinarith
  linarith

/-- **The memory of the initial state**: a system started in equilibrium inside the set
`barrierSet` is still found there, with an excess of probability `(1 - π(B)) e^{-γ t}` over the
equilibrium value, where `γ = 2 · 2^{-λ²/4 + λ/2}` is very small. -/
theorem le_probability_barrierSet (hq : 0 < q) (hq4 : q ≤ 1 / 4) (hm : m = ⌊Real.logb 2 q⁻¹ / 2⌋₊)
    (hL : 2 ^ m ≤ L) {p : ℝ → Finset (Fin L) → ℝ}
    (hp : SolvesMasterEquation (fun _ => eastRates q L) p (Set.Ici 0))
    (h0 : ∀ S, p 0 S = if S ∈ barrierSet m L
      then productWeight q S / ∑ S' ∈ barrierSet m L, productWeight q S' else 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (1 - ∑ S ∈ barrierSet m L, productWeight q S)
        * Real.exp (-(2 * (2 : ℝ) ^ (-(Real.logb 2 q⁻¹) ^ 2 / 4 + Real.logb 2 q⁻¹ / 2)) * t)
      ≤ (∑ S ∈ barrierSet m L, p t S) - ∑ S ∈ barrierSet m L, productWeight q S := by
  set B := barrierSet m L with hB
  set P := ∑ S ∈ B, productWeight q S with hP
  set γ := 2 * (2 : ℝ) ^ (-(Real.logb 2 q⁻¹) ^ 2 / 4 + Real.logb 2 q⁻¹ / 2) with hγ
  have hq1 : q < 1 := by linarith
  have hπ : ∀ S : Finset (Fin L), 0 < productWeight q S := productWeight_pos hq hq1
  have hbounds := barrierSet_bounds (L := L) hq hq4 hm hL
  obtain ⟨hvar, hD⟩ := hbounds
  rw [← hB] at hvar hD
  rw [← hγ] at hD
  have hvarP : weightedVariance (productWeight q) (fun S => if S ∈ B then (1 : ℝ) else 0)
      = P * (1 - P) := weightedVariance_indicator (sum_productWeight q L) B
  have hP0 : 0 < P := by
    refine sum_pos (fun S _ => hπ S) ⟨∅, ?_⟩
    rw [hB, mem_barrierSet]
    simp only [blockSites, image_empty, filter_empty]
    exact ReflTransGen.refl
  have hP1 : 0 < 1 - P := pos_of_mul_pos_right (hvarP ▸ hvar) hP0.le
  -- the density relative to equilibrium solves `u' = L u`
  set u : ℝ → Finset (Fin L) → ℝ := fun s S => p s S / productWeight q S - 1 with hu
  have hsol : ∀ s, 0 ≤ s → ∀ S, HasDerivWithinAt (fun v => u v S)
      (chainGenerator (eastRates q L) (u s) S) (Set.Ici 0) s := by
    intro s hs S
    refine (((hp s hs S).div_const _).sub_const 1).congr_deriv ?_
    rw [div_eq_iff (hπ S).ne', masterRHS, chainGenerator, sum_mul]
    refine sum_congr rfl fun S' _ => ?_
    rcases eq_or_ne S S' with rfl | h
    · simp [flux]
    · beta_reduce
      rw [flux, flux, ite_eq_right h.symm, ite_eq_right h, hu]
      have h1 := (hπ S).ne'
      have h2 := (hπ S').ne'
      have hr : eastRates q L S' S
          = productWeight q S * eastRates q L S S' / productWeight q S' := by
        rw [eq_div_iff h2, mul_comm, eastRates_reversible]
      rw [hr]
      field_simp
      ring
  have hu0 : ∀ S, u 0 S = (if S ∈ B then (1 : ℝ) else 0) / P - 1 := fun S => by
    have := (hπ S).ne'
    simp only [hu, h0]
    split_ifs
    · field_simp
    · simp
  have hmean : weightedMean (productWeight q) (fun S => if S ∈ B then (1 : ℝ) else 0) = P := by
    simp [weightedMean, hP]
  have hg : ∑ S, productWeight q S * u 0 S * u 0 S = (1 - P) / P := by
    have h : ∑ S, productWeight q S * u 0 S * u 0 S
        = weightedVariance (productWeight q) (fun S => if S ∈ B then (1 : ℝ) else 0) / P ^ 2 := by
      rw [weightedVariance, hmean, sum_div]
      refine sum_congr rfl fun S _ => ?_
      rw [hu0]
      field_simp
    rw [h, hvarP]
    field_simp
  have hDu : chainDirichletForm (eastRates q L) (productWeight q) (u 0)
      = chainDirichletForm (eastRates q L) (productWeight q)
          (fun S => if S ∈ B then (1 : ℝ) else 0) / P ^ 2 := by
    rw [chainDirichletForm, chainDirichletForm, div_right_comm]
    congr 1
    rw [sum_div]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun S' _ => ?_
    rw [hu0, hu0]
    ring
  have hratio : chainDirichletForm (eastRates q L) (productWeight q) (u 0)
      / (∑ S, productWeight q S * u 0 S * u 0 S) ≤ γ := by
    rw [hg, hDu, div_le_iff₀ (div_pos hP1 hP0), div_le_iff₀ (by positivity)]
    refine hD.trans_eq ?_
    rw [hvarP]
    field_simp
  have hcorr := exp_mul_le_correlation (eastRates_reversible q) hsol (fun S => (hπ S).le)
    (hg ▸ div_pos hP1 hP0) ht
  have hsum : ∑ S, p t S = 1 := by
    have hp' : SolvesMasterEquation (fun _ => eastRates q L) p (Set.Icc 0 t) := fun s hs i =>
      (hp s hs.1 i).mono Set.Icc_subset_Ici_self
    rw [sum_eq_of_solves hp' t ⟨ht, le_rfl⟩]
    simp only [h0, sum_ite_mem, univ_inter]
    rw [← sum_div, ← hP, div_self hP0.ne']
  have hrhs : ∑ S, productWeight q S * u 0 S * u t S = (∑ S ∈ B, p t S) / P - 1 := by
    have h : ∀ S, productWeight q S * u 0 S * u t S
        = (if S ∈ B then p t S else 0) / P - (if S ∈ B then productWeight q S else 0) / P
          - p t S + productWeight q S := fun S => by
      have := (hπ S).ne'
      rw [hu0]
      simp only [hu]
      split_ifs <;> field_simp <;> ring
    simp only [h, sum_add_distrib, sum_sub_distrib, ← sum_div, sum_ite_mem, univ_inter]
    rw [← hP, hsum, sum_productWeight, div_self hP0.ne']
    ring
  rw [hg, hrhs] at hcorr
  have hexp : Real.exp (-γ * t) ≤ Real.exp (-(chainDirichletForm (eastRates q L)
      (productWeight q) (u 0) / ((1 - P) / P)) * t) := by
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (hg ▸ hratio)) ht
  have h := (mul_le_mul_of_nonneg_left hexp (div_pos hP1 hP0).le).trans hcorr
  have h' := mul_le_mul_of_nonneg_right h hP0.le
  have e1 : (1 - P) / P * Real.exp (-γ * t) * P = (1 - P) * Real.exp (-γ * t) := by
    field_simp
  have e2 : ((∑ S ∈ B, p t S) / P - 1) * P = (∑ S ∈ B, p t S) - P := by
    field_simp
  rwa [e1, e2] at h'

end PhysicsMath.StatisticalMechanics.GlassyDynamics

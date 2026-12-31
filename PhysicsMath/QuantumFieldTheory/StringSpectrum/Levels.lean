module

public import PhysicsMath.Mathematics.ExponentialSeriesAsymptotics
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# The zero point energy of the oscillators and the number of states of a level

The transverse oscillators of a string have the frequencies `n = 1, 2, …`. Their zero point energies
add up to a divergent sum; regulated by `e^(-εn)` it is `1/ε²`, which is taken to be absorbed, plus
the constant `-1/12`. The states of `d` such oscillators at the level `N` are counted by the
coefficient of `q^N` in `∏ (1 - qⁿ)^(-d)`.

## Physical assumptions
Those of `CriticalDimension`: the model of the string. That the finite part of the regulated sum is
the zero point energy is a prescription of renormalization; with `24` transverse oscillators it
gives `-1`, the constant in the condition `(L_0 - 1) ψ = 0` used there.

## Main definitions
- `levelStates d N`: the occupation numbers of the modes of `d` oscillators with the level `N`

## Main results
- `tendsto_sum_mul_exp_sub`: `∑ n e^(-εn) - 1/ε² → -1/12`
- `tendsto_zeroPointEnergy`: for `24` oscillators the zero point energy is `-1`
- `ncard_levelStates`: the number of states is the coefficient of `q^N` in `∏ (1 - qⁿ)^(-d)`
- `ncard_levelStates_twentyFour`: `1, 24, 324, 3200`

## Not covered
The asymptotic growth of the number of states (Hardy, Ramanujan) and the temperature of Hagedorn.

## References
- C. Lovelace, *Pomeron form factors and dual Regge cuts*, Phys. Lett. B **34**, 500 (1971),
  doi 10.1016/0370-2693(71)90665-4
- P. Goddard, J. Goldstone, C. Rebbi, C. B. Thorn, *Quantum dynamics of a massless relativistic
  string*, Nucl. Phys. B **56**, 109 (1973), doi 10.1016/0550-3213(73)90223-X
-/

@[expose] public noncomputable section

namespace PhysicsMath.QuantumFieldTheory.StringSpectrum

open Filter Real PowerSeries Finset
open scoped Topology

/-! ### The constant -/

/-- **The regulated sum of the frequencies**: `∑ n e^(-εn) - 1/ε² → -1/12` for `ε → 0⁺`. -/
theorem tendsto_sum_mul_exp_sub :
    Tendsto (fun ε : ℝ => (∑' n : ℕ, (n : ℝ) * exp (-(ε * n))) - 1 / ε ^ 2) (𝓝[>] 0)
      (𝓝 (-(1 / 12))) := by
  refine (PhysicsMath.Mathematics.tendsto_inv_two_cosh_sub_one.mono_left
    (nhdsGT_le_nhdsNE 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have r1 : exp (-ε) < 1 := exp_lt_one_iff.2 (neg_neg_of_pos hε)
  have r : ‖exp (-ε)‖ < 1 := by rwa [norm_of_nonneg (exp_pos _).le]
  have e : (∑' n : ℕ, (n : ℝ) * exp (-(ε * n))) = exp (-ε) / (1 - exp (-ε)) ^ 2 := by
    rw [← tsum_coe_mul_geometric_of_norm_lt_one r]
    refine tsum_congr fun n => ?_
    rw [← exp_natCast_mul]
    congr 2
    ring
  have d : (1 - exp (-ε)) ≠ 0 := (sub_pos.2 r1).ne'
  have c : 2 * (cosh ε - 1) = (1 - exp (-ε)) ^ 2 / exp (-ε) := by
    rw [cosh_eq, eq_div_iff (exp_pos _).ne']
    have : exp ε * exp (-ε) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    linear_combination this
  rw [e, c, one_div_div]

/-- **The zero point energy of `24` transverse oscillators** is `-1`: half of the frequencies of
each, without the divergent term. -/
theorem tendsto_zeroPointEnergy :
    Tendsto (fun ε : ℝ => 24 * (((∑' n : ℕ, (n : ℝ) * exp (-(ε * n))) - 1 / ε ^ 2) / 2))
      (𝓝[>] 0) (𝓝 (-1)) := by
  have h := (tendsto_sum_mul_exp_sub.div_const 2).const_mul 24
  rwa [show (24 : ℝ) * (-(1 / 12) / 2) = -1 by norm_num] at h

/-! ### The number of states -/

/-- The states of `d` oscillators at the level `N`: occupation numbers `a (i, k)` of the mode with
the frequency `k + 1` of the oscillator `i` with `∑ a (i, k) (k + 1) = N`. -/
def levelStates (d N : ℕ) : Set ((Fin d × ℕ) →₀ ℕ) :=
  {a | Finsupp.weight (fun x : Fin d × ℕ => x.2 + 1) a = N}

/-- The series `∑ q^(mk)`, which is `(1 - q^k)^(-1)`. -/
private def geometric (k : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => if k ∣ m then 1 else 0

private theorem geometric_eq_expand {k : ℕ} (hk : k ≠ 0) :
    geometric k = expand k hk (PowerSeries.mk 1) := by
  ext m
  rw [geometric, coeff_mk, coeff_expand]
  rfl

private theorem inv_one_sub_X_pow {k : ℕ} (hk : k ≠ 0) :
    (1 - X ^ k : ℚ⟦X⟧)⁻¹ = geometric k := by
  have h : constantCoeff (1 - X ^ k : ℚ⟦X⟧) ≠ 0 := by
    rw [map_sub, map_one, map_pow, constantCoeff_X, zero_pow hk, sub_zero]
    exact one_ne_zero
  rw [PowerSeries.inv_eq_iff_mul_eq_one h, geometric_eq_expand hk]
  have := congrArg (expand (R := ℚ) k hk) (mk_one_mul_one_sub_eq_one (S := ℚ))
  rwa [map_mul, map_sub, map_one, expand_X] at this

private theorem weight_eq_sum {d M : ℕ} {a : (Fin d × ℕ) →₀ ℕ}
    (h : a.support ⊆ univ ×ˢ range M) :
    Finsupp.weight (fun x : Fin d × ℕ => x.2 + 1) a
      = ∑ x ∈ univ ×ˢ range M, a x * (x.2 + 1) := by
  rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset a h]
  · rfl
  · exact fun _ _ => zero_smul ℕ _

private theorem support_subset_of_mem {d N M : ℕ} (hNM : N ≤ M) {a : (Fin d × ℕ) →₀ ℕ}
    (ha : a ∈ levelStates d N) : a.support ⊆ univ ×ˢ range M := fun x hx => by
  have h := Finsupp.le_weight_of_ne_zero' (fun x : Fin d × ℕ => x.2 + 1)
    (Finsupp.mem_support_iff.1 hx)
  rw [levelStates, Set.mem_ofPred_eq] at ha
  simp only [mem_product, mem_univ, mem_range, true_and]
  rw [ha] at h
  omega

/-- **The number of states at the level `N`** is the coefficient of `q^N` in
`∏_(n ≤ M) (1 - qⁿ)^(-d)`, for every `M ≥ N`. -/
theorem ncard_levelStates (d : ℕ) {N M : ℕ} (hNM : N ≤ M) :
    (levelStates d N).Finite ∧
      ((levelStates d N).ncard : ℚ)
        = coeff N (∏ n ∈ range M, (1 - X ^ (n + 1) : ℚ⟦X⟧)⁻¹ ^ d) := by
  set s : Finset (Fin d × ℕ) := univ ×ˢ range M with hs
  set A := (s.finsuppAntidiag N).filter fun l => ∀ x ∈ s, x.2 + 1 ∣ l x with hA
  -- the coefficient counts the ways to write `N` as a sum of multiples
  have count : coeff N (∏ n ∈ range M, (1 - X ^ (n + 1) : ℚ⟦X⟧)⁻¹ ^ d) = (A.card : ℚ) := by
    have e : ∏ n ∈ range M, (1 - X ^ (n + 1) : ℚ⟦X⟧)⁻¹ ^ d = ∏ x ∈ s, geometric (x.2 + 1) := by
      rw [hs, prod_product_right]
      refine prod_congr rfl fun n _ => ?_
      change _ = ∏ _i : Fin d, geometric (n + 1)
      rw [prod_const, card_univ, Fintype.card_fin, inv_one_sub_X_pow (Nat.succ_ne_zero n)]
    rw [e, coeff_prod, hA, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [geometric, coeff_mk]
    rw [prod_boole, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  -- the multiples are the occupation numbers
  have bij : Set.BijOn (fun a : (Fin d × ℕ) →₀ ℕ =>
      Finsupp.onFinset s (fun x => if x ∈ s then a x * (x.2 + 1) else 0)
        (fun x hx => by
          by_contra h
          exact hx (ite_eq_right h))) (levelStates d N) A := by
    refine ⟨fun a ha => ?_, fun a ha b hb e => ?_, fun l hl => ?_⟩
    · have sup := support_subset_of_mem hNM ha
      rw [hA, mem_coe, mem_filter, mem_finsuppAntidiag]
      refine ⟨⟨?_, Finsupp.support_onFinset_subset⟩, fun x hx => ?_⟩
      · rw [levelStates, Set.mem_ofPred_eq, weight_eq_sum sup] at ha
        refine (sum_congr rfl fun x hx => ?_).trans ha
        rw [Finsupp.onFinset_apply, ite_eq_left hx]
      · rw [Finsupp.onFinset_apply, ite_eq_left hx]
        exact dvd_mul_left _ _
    · ext x
      have h := DFunLike.congr_fun e x
      simp only [Finsupp.onFinset_apply] at h
      by_cases hx : x ∈ s
      · rw [ite_eq_left hx, ite_eq_left hx] at h
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) h
      · rw [Finsupp.notMem_support_iff.1 fun c => hx (support_subset_of_mem hNM ha c),
          Finsupp.notMem_support_iff.1 fun c => hx (support_subset_of_mem hNM hb c)]
    · rw [hA, mem_coe, mem_filter, mem_finsuppAntidiag] at hl
      obtain ⟨⟨sum, sup⟩, dvd⟩ := hl
      let a : (Fin d × ℕ) →₀ ℕ := Finsupp.onFinset s (fun x => l x / (x.2 + 1)) fun x hx => by
        refine sup (Finsupp.mem_support_iff.2 fun c => hx ?_)
        rw [c, Nat.zero_div]
      have asup : a.support ⊆ s := Finsupp.support_onFinset_subset
      have mul : ∀ x ∈ s, a x * (x.2 + 1) = l x := fun x hx =>
        Nat.div_mul_cancel (dvd x hx)
      refine ⟨a, ?_, ?_⟩
      · rw [levelStates, Set.mem_ofPred_eq, weight_eq_sum asup, ← sum]
        exact Finset.sum_congr rfl mul
      · ext x
        rw [Finsupp.onFinset_apply]
        split_ifs with hx
        · exact mul x hx
        · exact (Finsupp.notMem_support_iff.1 fun c => hx (sup c)).symm
  have fin : (levelStates d N).Finite :=
    Set.Finite.of_finite_image (bij.image_eq ▸ A.finite_toSet) bij.injOn
  refine ⟨fin, ?_⟩
  rw [count, ← Set.ncard_coe_finset A, ← bij.image_eq, bij.injOn.ncard_image]

/-- **The first levels of `24` transverse oscillators** have `1, 24, 324, 3200` states. -/
theorem ncard_levelStates_twentyFour :
    (levelStates 24 0).ncard = 1 ∧ (levelStates 24 1).ncard = 24 ∧
      (levelStates 24 2).ncard = 324 ∧ (levelStates 24 3).ncard = 3200 := by
  have key : ∀ N, N ≤ 3 → ((levelStates 24 N).ncard : ℚ)
      = coeff N (∏ n ∈ range 3, (1 - X ^ (n + 1) : ℚ⟦X⟧)⁻¹ ^ 24) := fun N hN =>
    (ncard_levelStates 24 hN).2
  have power : ∀ k (hk : k ≠ 0), (1 - X ^ k : ℚ⟦X⟧)⁻¹ ^ 24
      = expand k hk (PowerSeries.mk fun n => ((23 + n).choose 23 : ℚ)) := fun k hk => by
    rw [inv_one_sub_X_pow hk, geometric_eq_expand hk, ← map_pow,
      mk_one_pow_eq_mk_choose_add (S := ℚ) (d := 23)]
  simp only [prod_range_succ, prod_range_zero, one_mul] at key
  rw [power (0 + 1) one_ne_zero, power (1 + 1) two_ne_zero, power (2 + 1) three_ne_zero] at key
  have h0 := key 0 (by norm_num)
  have h1 := key 1 (by norm_num)
  have h2 := key 2 (by norm_num)
  have h3 := key 3 le_rfl
  simp only [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    sum_range_zero, coeff_expand, coeff_mk] at h0 h1 h2 h3
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial] at h0 h1 h2 h3
  refine ⟨?_, by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
  exact Set.ncard_eq_one.2 h0

end PhysicsMath.QuantumFieldTheory.StringSpectrum

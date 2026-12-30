module

public import PhysicsMath.StatisticalMechanics.RenormalizationGroup.DiamondLattice

/-!
# Hierarchical lattices with other numbers of branches

If every bond is replaced by `c` parallel branches of `b` bonds in series, the decimation of a
branch sends `t = tanh K` to `t^b` (`Chain.lean`) and the couplings of parallel branches add, so
that the renormalization map is `t ↦ tanh (c artanh (t^b))`. For `c = 1`, the chain, it has no
fixed point between `0` and `1`; for `b ≥ 2` and `c ≥ 2` it has one, the candidate for a critical
point. For
`b = c = 2` it is the map of the diamond lattice. That the fixed point is unique, and that it
repels, is not proved for general `b` and `c`.

## Physical assumptions
That this map describes the decimation on the lattice with `b` and `c` is assumed here; it is
proved for `b = c = 2` in `DiamondLattice.lean`, and for `c = 1` in `Chain.lean`.

## Main definitions
- `branchingMap b c`

## Main results
- `branchingMap_two_two`, `branchingMap_one_lt`, `exists_fixedPoint_branchingMap`

## References
- R. B. Griffiths, M. Kaufman, *Spin systems on hierarchical lattices. Introduction and
  thermodynamic limit*, Phys. Rev. B 26, 5022 (1982)
-/

@[expose] public section

open Real Set

namespace PhysicsMath.StatisticalMechanics.RenormalizationGroup

/-- The map of the hierarchical lattice in which every bond is replaced by `c` parallel branches
of `b` bonds in series: a branch has `tanh K_b = t^b` (`blockCoupling`), and the couplings of
parallel branches add. -/
noncomputable def branchingMap (b c : ℕ) (t : ℝ) : ℝ := tanh (c * artanh (t ^ b))

/-- `tanh (c artanh x)` is a rational function of `x`. -/
private theorem tanh_nat_mul_artanh (c : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    tanh (c * artanh x)
      = ((1 + x) ^ c - (1 - x) ^ c) / ((1 + x) ^ c + (1 - x) ^ c) := by
  have h1 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  have he : exp (c * artanh x) ^ 2 = (1 + x) ^ c / (1 - x) ^ c := by
    rw [← exp_natCast_mul, Nat.cast_ofNat,
      show (2 : ℝ) * (c * artanh x) = c * (2 * artanh x) by ring, exp_natCast_mul, two_mul,
      exp_add, ← sq, exp_artanh hx, sq_sqrt (div_nonneg h1.le h2.le), div_pow]
  have h : tanh (c * artanh x)
      = (exp (c * artanh x) ^ 2 - 1) / (exp (c * artanh x) ^ 2 + 1) := by
    rw [tanh_eq, exp_neg]
    have := exp_pos (c * artanh x)
    field_simp
  have h3 := pow_pos h1 c
  have h4 := pow_pos h2 c
  rw [h, he]
  field_simp

/-- Two branches of two bonds give the diamond lattice. -/
theorem branchingMap_two_two {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    branchingMap 2 2 t = diamondMap t := by
  have h : t ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (abs_lt.2 ⟨ht.1, ht.2⟩)
  have h4 : (0 : ℝ) < 1 + t ^ 4 := by positivity
  rw [branchingMap, tanh_nat_mul_artanh _ ⟨by linarith [sq_nonneg t], h⟩, diamondMap,
    div_eq_div_iff (by positivity) h4.ne']
  ring

/-- With one branch the lattice is a chain, and there is no fixed point in `(0, 1)`. -/
theorem branchingMap_one_lt {b : ℕ} (hb : 2 ≤ b) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    branchingMap b 1 t < t := by
  have h : t ^ b < 1 := pow_lt_one₀ ht.1.le ht.2 (by lia)
  rw [branchingMap, Nat.cast_one, one_mul, tanh_artanh ⟨by linarith [pow_pos ht.1 b], h⟩]
  simpa using pow_lt_pow_right_of_lt_one₀ ht.1 ht.2 (by lia : 1 < b)

/-- **With at least two branches of at least two bonds there is a nontrivial fixed point**, a
candidate for a critical point: the map flows down near `0` and up near `1`. -/
theorem exists_fixedPoint_branchingMap {b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) :
    ∃ t ∈ Ioo (0 : ℝ) 1, branchingMap b c t = t := by
  have hb0 : b ≠ 0 := by lia
  have hc2 : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hmem : ∀ t : ℝ, t ∈ Ico (0 : ℝ) 1 → t ^ b ∈ Ioo (-1 : ℝ) 1 := fun t ht =>
    ⟨lt_of_lt_of_le (by norm_num) (pow_nonneg ht.1 b), pow_lt_one₀ ht.1 ht.2 hb0⟩
  -- a point near `0` that flows down
  set s : ℝ := 1 / (2 * c) with hs
  have hs0 : 0 < s := by positivity
  have hs4 : s ≤ 1 / 4 := by
    rw [hs, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsI : s ∈ Ico (0 : ℝ) 1 := ⟨hs0.le, by linarith⟩
  have hsmall : branchingMap b c s < s := by
    have hx0 : 0 ≤ s ^ b := pow_nonneg hs0.le b
    have hx2 : s ^ b ≤ s ^ 2 := pow_le_pow_of_le_one hs0.le hsI.2.le hb
    have hx16 : s ^ b ≤ 1 / 16 := hx2.trans (by nlinarith)
    have ha : artanh (s ^ b) ≤ s ^ b / (1 - (s ^ b) ^ 2) := by
      simpa using artanh_le_sum_range_add hx0 (hmem s hsI).2 0
    have htanh : ∀ y : ℝ, 0 ≤ y → tanh y ≤ y := fun y hy => by
      have hmono : Monotone fun z => z - tanh z := by
        have hd : ∀ z, HasDerivAt (fun z => z - tanh z) (1 - 1 / cosh z ^ 2) z := fun z => by
          have h := (hasDerivAt_sinh z).div (hasDerivAt_cosh z) (cosh_pos z).ne'
          rw [show tanh = sinh / cosh from funext tanh_eq_sinh_div_cosh]
          refine (hasDerivAt_id z).sub (h.congr_deriv ?_)
          rw [← cosh_sq_sub_sinh_sq z]
          ring
        refine monotone_of_deriv_nonneg (fun z => (hd z).differentiableAt) fun z => ?_
        rw [(hd z).deriv, sub_nonneg, div_le_one (pow_pos (cosh_pos z) 2)]
        exact one_le_pow₀ (one_le_cosh z)
      have h := hmono hy
      simp only [tanh_zero, sub_zero] at h
      linarith
    have h0 : 0 ≤ c * artanh (s ^ b) :=
      mul_nonneg (Nat.cast_nonneg _) (artanh_nonneg hx0)
    have hden : (0 : ℝ) < 1 - (s ^ b) ^ 2 := by nlinarith
    have hlt : s ^ b / (1 - (s ^ b) ^ 2) < 2 * s ^ 2 := by
      rw [div_lt_iff₀ hden]
      have : 0 < s ^ 2 := by positivity
      nlinarith
    refine (htanh _ h0).trans_lt ?_
    calc (c : ℝ) * artanh (s ^ b) < c * (2 * s ^ 2) :=
          mul_lt_mul_of_pos_left (ha.trans_lt hlt) (by positivity)
      _ = s := by
          rw [hs]
          field_simp
  -- a point near `1` that flows up
  set ε : ℝ := 1 / (4 * (b : ℝ) ^ c) with hε
  have hbc : (4 : ℝ) ≤ (b : ℝ) ^ c :=
    le_trans (by norm_num) ((pow_le_pow_left₀ two_pos.le hb2 2).trans
      (pow_le_pow_right₀ (by linarith) hc))
  have hε0 : 0 < ε := by positivity
  have hε16 : ε ≤ 1 / 16 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hu : 1 - ε ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hbig : 1 - ε < branchingMap b c (1 - ε) := by
    set x := (1 - ε) ^ b with hx
    have hx01 := hmem _ hu
    have hx0 : 0 ≤ x := pow_nonneg hu.1 b
    have h1x : 0 < 1 - x := by linarith [hx01.2]
    have hbern : 1 - x ≤ b * ε := by
      have h := one_add_mul_le_pow (a := -ε) (by linarith) b
      rw [← sub_eq_add_neg, ← hx] at h
      linarith
    have hp : 0 < (1 + x) ^ c := pow_pos (by linarith) c
    have hm : 0 < (1 - x) ^ c := pow_pos h1x c
    have hp1 : 1 ≤ (1 + x) ^ c := one_le_pow₀ (by linarith)
    have hgap : 1 - branchingMap b c (1 - ε) ≤ 2 * (1 - x) ^ c := by
      rw [branchingMap, ← hx, tanh_nat_mul_artanh c hx01, one_sub_div (by positivity),
        div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left
        (show 1 ≤ (1 + x) ^ c + (1 - x) ^ c by linarith) hm.le]
    have h2 : (1 - x) ^ c ≤ (b : ℝ) ^ c * ε ^ 2 := by
      refine (pow_le_pow_left₀ h1x.le hbern c).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0.le (by linarith) hc)
        (by positivity)
    have h3 : (b : ℝ) ^ c * ε ^ 2 = ε / 4 := by
      rw [hε]
      field_simp
    linarith
  -- the intermediate value theorem
  have hsu : s ≤ 1 - ε := by linarith
  have hcont : ContinuousOn (fun t => branchingMap b c t - t) (Icc s (1 - ε)) := by
    have hsub : ∀ t ∈ Icc s (1 - ε), t ∈ Ico (0 : ℝ) 1 := fun t ht =>
      ⟨hs0.le.trans ht.1, ht.2.trans_lt hu.2⟩
    have hrat : ContinuousOn (fun t : ℝ => ((1 + t ^ b) ^ c - (1 - t ^ b) ^ c)
        / ((1 + t ^ b) ^ c + (1 - t ^ b) ^ c) - t) (Icc s (1 - ε)) := by
      refine (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_).sub continuousOn_id
      have h := hmem t (hsub t ht)
      exact (add_pos (pow_pos (by linarith [h.1]) c) (pow_pos (by linarith [h.2]) c)).ne'
    refine hrat.congr fun t ht => ?_
    rw [branchingMap, tanh_nat_mul_artanh c (hmem t (hsub t ht))]
  obtain ⟨t, ht, h0⟩ := intermediate_value_Icc hsu hcont
    (show (0 : ℝ) ∈ Icc (branchingMap b c s - s) (branchingMap b c (1 - ε) - (1 - ε)) from
      ⟨by linarith, by linarith⟩)
  exact ⟨t, ⟨hs0.trans_le ht.1, ht.2.trans_lt hu.2⟩, sub_eq_zero.1 h0⟩

end PhysicsMath.StatisticalMechanics.RenormalizationGroup

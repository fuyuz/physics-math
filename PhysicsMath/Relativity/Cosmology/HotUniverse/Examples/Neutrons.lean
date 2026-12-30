module

public import PhysicsMath.Relativity.Cosmology.HotUniverse.NeutronBounds
public import PhysicsMath.Relativity.Cosmology.HotUniverse.NeutronExpansion
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Between an eighth and a sixth of the baryons are left as neutrons

For `0.25 ≤ b ≤ 0.26` the fraction of neutrons that is left over lies between `0.125` and `0.17`.
The measured numbers give such a `b`: `Q = 1.29333 MeV`, `g_* = 10.75`, `τ_n = 879 s`,
`ħ = 6.582119569·10⁻²² MeV s` and `G = ħ/M_P²` with `M_P = 1.220890·10²² MeV` (`c = 1`).

The bounds use the values of the integrand at the multiples of `1/4` only
(`NeutronBounds.lean`); all of them follow from `e^{-1/4}`.

## Inputs
The rate of Bernstein, Brown and Feinberg with its factor `255`, `g_*` and the measured numbers.

## Main results
- `neutronFreezeOut_mem_Ioo`
- `neutronParameter_measured_mem`: `b ∈ [0.25, 0.26]`
- `neutronFreezeOut_measured_mem`

## References
- J. Bernstein, L. S. Brown, G. Feinberg, *Cosmological helium production simplified*, Rev. Mod.
  Phys. 61, 25 (1989)
-/

@[expose] public section

open Real Set

namespace PhysicsMath.Relativity.Cosmology

private theorem exp_neg_quarter :
    (0.7788007 : ℝ) ≤ exp (-(1 / 4)) ∧ exp (-(1 / 4)) ≤ (0.7788008 : ℝ) := by
  have h : exp (-(1 / 4)) ^ 4 = (exp 1)⁻¹ := by
    rw [← exp_natCast_mul, ← exp_neg]
    norm_num
  constructor
  · refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (exp_pos _).le ?_
    rw [h, le_inv_comm₀ (by positivity) (exp_pos _)]
    exact exp_one_lt_d9.le.trans (by norm_num)
  · refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    rw [h, inv_le_comm₀ (exp_pos _) (by positivity)]
    exact le_trans (by norm_num) exp_one_gt_d9.le

/-- `e^{-k/4}`. -/
private theorem exp_neg_quarters (k : ℕ) :
    (0.7788007 : ℝ) ^ k ≤ exp (-(k / 4)) ∧ exp (-(k / 4)) ≤ (0.7788008 : ℝ) ^ k := by
  have h : exp (-(k / 4)) = exp (-(1 / 4)) ^ k := by
    rw [← exp_natCast_mul]
    ring_nf
  rw [h]
  exact ⟨pow_le_pow_left₀ (by norm_num) exp_neg_quarter.1 k,
    pow_le_pow_left₀ (exp_pos _).le exp_neg_quarter.2 k⟩

private theorem equilibrium_bounds (k : ℕ) :
    (0.7788007 : ℝ) ^ k / (1 + 0.7788007 ^ k) ≤ equilibriumNeutronFraction (k / 4) ∧
      equilibriumNeutronFraction (k / 4) ≤ (0.7788008 : ℝ) ^ k / (1 + 0.7788008 ^ k) := by
  have h : equilibriumNeutronFraction (k / 4) = exp (-(k / 4)) / (1 + exp (-(k / 4))) := by
    rw [equilibriumNeutronFraction, exp_neg]
    have := (exp_pos ((k : ℝ) / 4)).ne'
    field_simp
    ring
  have hm : ∀ u v : ℝ, 0 ≤ u → u ≤ v → u / (1 + u) ≤ v / (1 + v) := fun u v hu huv => by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  rw [h]
  exact ⟨hm _ _ (by positivity) (exp_neg_quarters k).1,
    hm _ _ (exp_pos _).le (exp_neg_quarters k).2⟩

/-- A lower bound for `e^{-c}`, `0 ≤ c ≤ 8`, from the Taylor series of `e^{c/8}`. -/
private theorem le_exp_neg_of_taylor {c lo : ℝ} (h0 : 0 ≤ c) (h8 : c ≤ 8) (hlo : 0 ≤ lo)
    (h : lo * ((∑ m ∈ Finset.range 6, (c / 8) ^ m / m.factorial)
      + (c / 8) ^ 6 * 7 / (Nat.factorial 6 * 6)) ^ 8 ≤ 1) : lo ≤ exp (-c) := by
  have hb := exp_bound' (x := c / 8) (by positivity) (by linarith) (n := 6) (by norm_num)
  have he : exp c = exp (c / 8) ^ 8 := by
    rw [← exp_natCast_mul]
    ring_nf
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _), he]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le ?_ 8) hlo) h
  exact_mod_cast hb

/-- An upper bound for `e^{-c}`, `0 ≤ c`, from the Taylor series of `e^{c/8}`. -/
private theorem exp_neg_le_of_taylor {c hi : ℝ} (h0 : 0 ≤ c) (hhi : 0 ≤ hi)
    (h : 1 ≤ hi * (∑ m ∈ Finset.range 8, (c / 8) ^ m / m.factorial) ^ 8) : exp (-c) ≤ hi := by
  have hb := sum_le_exp_of_nonneg (x := c / 8) (by positivity) 8
  have he : exp c = exp (c / 8) ^ 8 := by
    rw [← exp_natCast_mul]
    ring_nf
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _), he]
  refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hb 8) hhi)
  positivity

private theorem low_4 : (0.07744 : ℝ) ≤ exp (-(0.26 * freezeOutExponent (4 / 4))) := by
  have hu := (exp_neg_quarters 4).2
  push_cast at hu
  have hc : 0.26 * freezeOutExponent (4 / 4) ≤ 0.26 * (4 / (4 / 4) ^ 3 + 3 / (4 / 4) ^ 2 + 1 / (4 / 4)
        + (4 / (4 / 4) ^ 3 + 1 / (4 / 4) ^ 2) * 0.7788008 ^ 4) := by
    unfold freezeOutExponent
    gcongr
  refine le_trans ?_ (exp_le_exp.2 (neg_le_neg hc))
  refine le_exp_neg_of_taylor (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem low_5 : (0.23694 : ℝ) ≤ exp (-(0.26 * freezeOutExponent (5 / 4))) := by
  have hu := (exp_neg_quarters 5).2
  push_cast at hu
  have hc : 0.26 * freezeOutExponent (5 / 4) ≤ 0.26 * (4 / (5 / 4) ^ 3 + 3 / (5 / 4) ^ 2 + 1 / (5 / 4)
        + (4 / (5 / 4) ^ 3 + 1 / (5 / 4) ^ 2) * 0.7788008 ^ 5) := by
    unfold freezeOutExponent
    gcongr
  refine le_trans ?_ (exp_le_exp.2 (neg_le_neg hc))
  refine le_exp_neg_of_taylor (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem low_6 : (0.39744 : ℝ) ≤ exp (-(0.26 * freezeOutExponent (6 / 4))) := by
  have hu := (exp_neg_quarters 6).2
  push_cast at hu
  have hc : 0.26 * freezeOutExponent (6 / 4) ≤ 0.26 * (4 / (6 / 4) ^ 3 + 3 / (6 / 4) ^ 2 + 1 / (6 / 4)
        + (4 / (6 / 4) ^ 3 + 1 / (6 / 4) ^ 2) * 0.7788008 ^ 6) := by
    unfold freezeOutExponent
    gcongr
  refine le_trans ?_ (exp_le_exp.2 (neg_le_neg hc))
  refine le_exp_neg_of_taylor (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem low_7 : (0.52424 : ℝ) ≤ exp (-(0.26 * freezeOutExponent (7 / 4))) := by
  have hu := (exp_neg_quarters 7).2
  push_cast at hu
  have hc : 0.26 * freezeOutExponent (7 / 4) ≤ 0.26 * (4 / (7 / 4) ^ 3 + 3 / (7 / 4) ^ 2 + 1 / (7 / 4)
        + (4 / (7 / 4) ^ 3 + 1 / (7 / 4) ^ 2) * 0.7788008 ^ 7) := by
    unfold freezeOutExponent
    gcongr
  refine le_trans ?_ (exp_le_exp.2 (neg_le_neg hc))
  refine le_exp_neg_of_taylor (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem low_8 : (0.61792 : ℝ) ≤ exp (-(0.26 * freezeOutExponent (8 / 4))) := by
  have hu := (exp_neg_quarters 8).2
  push_cast at hu
  have hc : 0.26 * freezeOutExponent (8 / 4) ≤ 0.26 * (4 / (8 / 4) ^ 3 + 3 / (8 / 4) ^ 2 + 1 / (8 / 4)
        + (4 / (8 / 4) ^ 3 + 1 / (8 / 4) ^ 2) * 0.7788008 ^ 8) := by
    unfold freezeOutExponent
    gcongr
  refine le_trans ?_ (exp_le_exp.2 (neg_le_neg hc))
  refine le_exp_neg_of_taylor (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem low_9 : (0.68662 : ℝ) ≤ exp (-(0.26 * freezeOutExponent (9 / 4))) := by
  have hu := (exp_neg_quarters 9).2
  push_cast at hu
  have hc : 0.26 * freezeOutExponent (9 / 4) ≤ 0.26 * (4 / (9 / 4) ^ 3 + 3 / (9 / 4) ^ 2 + 1 / (9 / 4)
        + (4 / (9 / 4) ^ 3 + 1 / (9 / 4) ^ 2) * 0.7788008 ^ 9) := by
    unfold freezeOutExponent
    gcongr
  refine le_trans ?_ (exp_le_exp.2 (neg_le_neg hc))
  refine le_exp_neg_of_taylor (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem low_11 : (0.77639 : ℝ) ≤ exp (-(0.26 * freezeOutExponent (11 / 4))) := by
  have hu := (exp_neg_quarters 11).2
  push_cast at hu
  have hc : 0.26 * freezeOutExponent (11 / 4) ≤ 0.26 * (4 / (11 / 4) ^ 3 + 3 / (11 / 4) ^ 2 + 1 / (11 / 4)
        + (4 / (11 / 4) ^ 3 + 1 / (11 / 4) ^ 2) * 0.7788008 ^ 11) := by
    unfold freezeOutExponent
    gcongr
  refine le_trans ?_ (exp_le_exp.2 (neg_le_neg hc))
  refine le_exp_neg_of_taylor (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem low_14 : (0.84909 : ℝ) ≤ exp (-(0.26 * freezeOutExponent (14 / 4))) := by
  have hu := (exp_neg_quarters 14).2
  push_cast at hu
  have hc : 0.26 * freezeOutExponent (14 / 4) ≤ 0.26 * (4 / (14 / 4) ^ 3 + 3 / (14 / 4) ^ 2 + 1 / (14 / 4)
        + (4 / (14 / 4) ^ 3 + 1 / (14 / 4) ^ 2) * 0.7788008 ^ 14) := by
    unfold freezeOutExponent
    gcongr
  refine le_trans ?_ (exp_le_exp.2 (neg_le_neg hc))
  refine le_exp_neg_of_taylor (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem up_3 : exp (-(0.25 * freezeOutExponent (3 / 4))) ≤ (0.00467 : ℝ) := by
  have hu := (exp_neg_quarters 3).1
  push_cast at hu
  have hc : 0.25 * (4 / (3 / 4) ^ 3 + 3 / (3 / 4) ^ 2 + 1 / (3 / 4)
        + (4 / (3 / 4) ^ 3 + 1 / (3 / 4) ^ 2) * 0.7788007 ^ 3) ≤ 0.25 * freezeOutExponent (3 / 4) := by
    unfold freezeOutExponent
    gcongr
  refine (exp_le_exp.2 (neg_le_neg hc)).trans ?_
  refine exp_neg_le_of_taylor (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem up_4 : exp (-(0.25 * freezeOutExponent (4 / 4))) ≤ (0.08545 : ℝ) := by
  have hu := (exp_neg_quarters 4).1
  push_cast at hu
  have hc : 0.25 * (4 / (4 / 4) ^ 3 + 3 / (4 / 4) ^ 2 + 1 / (4 / 4)
        + (4 / (4 / 4) ^ 3 + 1 / (4 / 4) ^ 2) * 0.7788007 ^ 4) ≤ 0.25 * freezeOutExponent (4 / 4) := by
    unfold freezeOutExponent
    gcongr
  refine (exp_le_exp.2 (neg_le_neg hc)).trans ?_
  refine exp_neg_le_of_taylor (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem up_5 : exp (-(0.25 * freezeOutExponent (5 / 4))) ≤ (0.25045 : ℝ) := by
  have hu := (exp_neg_quarters 5).1
  push_cast at hu
  have hc : 0.25 * (4 / (5 / 4) ^ 3 + 3 / (5 / 4) ^ 2 + 1 / (5 / 4)
        + (4 / (5 / 4) ^ 3 + 1 / (5 / 4) ^ 2) * 0.7788007 ^ 5) ≤ 0.25 * freezeOutExponent (5 / 4) := by
    unfold freezeOutExponent
    gcongr
  refine (exp_le_exp.2 (neg_le_neg hc)).trans ?_
  refine exp_neg_le_of_taylor (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem up_6 : exp (-(0.25 * freezeOutExponent (6 / 4))) ≤ (0.41181 : ℝ) := by
  have hu := (exp_neg_quarters 6).1
  push_cast at hu
  have hc : 0.25 * (4 / (6 / 4) ^ 3 + 3 / (6 / 4) ^ 2 + 1 / (6 / 4)
        + (4 / (6 / 4) ^ 3 + 1 / (6 / 4) ^ 2) * 0.7788007 ^ 6) ≤ 0.25 * freezeOutExponent (6 / 4) := by
    unfold freezeOutExponent
    gcongr
  refine (exp_le_exp.2 (neg_le_neg hc)).trans ?_
  refine exp_neg_le_of_taylor (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem up_7 : exp (-(0.25 * freezeOutExponent (7 / 4))) ≤ (0.53744 : ℝ) := by
  have hu := (exp_neg_quarters 7).1
  push_cast at hu
  have hc : 0.25 * (4 / (7 / 4) ^ 3 + 3 / (7 / 4) ^ 2 + 1 / (7 / 4)
        + (4 / (7 / 4) ^ 3 + 1 / (7 / 4) ^ 2) * 0.7788007 ^ 7) ≤ 0.25 * freezeOutExponent (7 / 4) := by
    unfold freezeOutExponent
    gcongr
  refine (exp_le_exp.2 (neg_le_neg hc)).trans ?_
  refine exp_neg_le_of_taylor (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem up_8 : exp (-(0.25 * freezeOutExponent (8 / 4))) ≤ (0.62948 : ℝ) := by
  have hu := (exp_neg_quarters 8).1
  push_cast at hu
  have hc : 0.25 * (4 / (8 / 4) ^ 3 + 3 / (8 / 4) ^ 2 + 1 / (8 / 4)
        + (4 / (8 / 4) ^ 3 + 1 / (8 / 4) ^ 2) * 0.7788007 ^ 8) ≤ 0.25 * freezeOutExponent (8 / 4) := by
    unfold freezeOutExponent
    gcongr
  refine (exp_le_exp.2 (neg_le_neg hc)).trans ?_
  refine exp_neg_le_of_taylor (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem up_10 : exp (-(0.25 * freezeOutExponent (10 / 4))) ≤ (0.74637 : ℝ) := by
  have hu := (exp_neg_quarters 10).1
  push_cast at hu
  have hc : 0.25 * (4 / (10 / 4) ^ 3 + 3 / (10 / 4) ^ 2 + 1 / (10 / 4)
        + (4 / (10 / 4) ^ 3 + 1 / (10 / 4) ^ 2) * 0.7788007 ^ 10) ≤ 0.25 * freezeOutExponent (10 / 4) := by
    unfold freezeOutExponent
    gcongr
  refine (exp_le_exp.2 (neg_le_neg hc)).trans ?_
  refine exp_neg_le_of_taylor (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem up_12 : exp (-(0.25 * freezeOutExponent (12 / 4))) ≤ (0.81308 : ℝ) := by
  have hu := (exp_neg_quarters 12).1
  push_cast at hu
  have hc : 0.25 * (4 / (12 / 4) ^ 3 + 3 / (12 / 4) ^ 2 + 1 / (12 / 4)
        + (4 / (12 / 4) ^ 3 + 1 / (12 / 4) ^ 2) * 0.7788007 ^ 12) ≤ 0.25 * freezeOutExponent (12 / 4) := by
    unfold freezeOutExponent
    gcongr
  refine (exp_le_exp.2 (neg_le_neg hc)).trans ?_
  refine exp_neg_le_of_taylor (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem up_16 : exp (-(0.25 * freezeOutExponent (16 / 4))) ≤ (0.88200 : ℝ) := by
  have hu := (exp_neg_quarters 16).1
  push_cast at hu
  have hc : 0.25 * (4 / (16 / 4) ^ 3 + 3 / (16 / 4) ^ 2 + 1 / (16 / 4)
        + (4 / (16 / 4) ^ 3 + 1 / (16 / 4) ^ 2) * 0.7788007 ^ 16) ≤ 0.25 * freezeOutExponent (16 / 4) := by
    unfold freezeOutExponent
    gcongr
  refine (exp_le_exp.2 (neg_le_neg hc)).trans ?_
  refine exp_neg_le_of_taylor (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem up_22 : exp (-(0.25 * freezeOutExponent (22 / 4))) ≤ (0.92653 : ℝ) := by
  have hu := (exp_neg_quarters 22).1
  push_cast at hu
  have hc : 0.25 * (4 / (22 / 4) ^ 3 + 3 / (22 / 4) ^ 2 + 1 / (22 / 4)
        + (4 / (22 / 4) ^ 3 + 1 / (22 / 4) ^ 2) * 0.7788007 ^ 22) ≤ 0.25 * freezeOutExponent (22 / 4) := by
    unfold freezeOutExponent
    gcongr
  refine (exp_le_exp.2 (neg_le_neg hc)).trans ?_
  refine exp_neg_le_of_taylor (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem low_piece (j k : ℕ) {d e : ℝ} (hj : 0 < j) (hjk : j ≤ k)
    (hd : d ≤ (0.7788007 : ℝ) ^ j / (1 + 0.7788007 ^ j)
      - (0.7788008 : ℝ) ^ k / (1 + 0.7788008 ^ k))
    (hd0 : 0 ≤ d) (he0 : 0 ≤ e) (he : e ≤ exp (-(0.26 * freezeOutExponent (j / 4)))) :
    d * e + neutronTail 0.26 (k / 4) ≤ neutronTail 0.26 (j / 4) := by
  have hX : d ≤ equilibriumNeutronFraction (j / 4) - equilibriumNeutronFraction (k / 4) :=
    hd.trans (sub_le_sub (equilibrium_bounds j).1 (equilibrium_bounds k).2)
  refine le_trans (add_le_add (mul_le_mul hX he he0 (hd0.trans hX)) le_rfl)
    (add_neutronTail_le (by norm_num) (by positivity) ?_)
  gcongr

private theorem up_piece (j k : ℕ) {d e : ℝ} (hj : 0 < j) (hjk : j ≤ k)
    (hd : (0.7788008 : ℝ) ^ j / (1 + 0.7788008 ^ j)
      - (0.7788007 : ℝ) ^ k / (1 + 0.7788007 ^ k) ≤ d)
    (hd0 : 0 ≤ d) (he : exp (-(0.25 * freezeOutExponent (k / 4))) ≤ e) :
    neutronTail 0.25 (j / 4) ≤ d * e + neutronTail 0.25 (k / 4) := by
  have hX : equilibriumNeutronFraction (j / 4) - equilibriumNeutronFraction (k / 4) ≤ d :=
    (sub_le_sub (equilibrium_bounds j).2 (equilibrium_bounds k).1).trans hd
  refine le_trans (neutronTail_le_add (by norm_num) (by positivity) ?_)
    (add_le_add (mul_le_mul hX he (exp_pos _).le hd0) le_rfl)
  gcongr

private theorem lower_026 : (0.125 : ℝ) < neutronFreezeOut 0.26 := by
  have h4 := low_piece 4 5 (d := 0.04624) (e := 0.07744) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast low_4)
  have h5 := low_piece 5 6 (d := 0.04027) (e := 0.23694) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast low_5)
  have h6 := low_piece 6 7 (d := 0.03437) (e := 0.39744) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast low_6)
  have h7 := low_piece 7 8 (d := 0.02884) (e := 0.52424) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast low_7)
  have h8 := low_piece 8 9 (d := 0.02385) (e := 0.61792) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast low_8)
  have h9 := low_piece 9 11 (d := 0.03526) (e := 0.68662) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast low_9)
  have h11 := low_piece 11 14 (d := 0.03077) (e := 0.77639) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast low_11)
  have hX : (0.02931 : ℝ) ≤ equilibriumNeutronFraction ((14 : ℕ) / 4) :=
    le_trans (by norm_num) (equilibrium_bounds 14).1
  have he : (0.84909 : ℝ) ≤ exp (-(0.26 * freezeOutExponent ((14 : ℕ) / 4))) := by
    exact_mod_cast low_14
  have hend := (mul_le_mul hX he (by norm_num) (le_trans (by norm_num) hX)).trans
    (le_neutronTail (b := 0.26) (t := (14 : ℕ) / 4) (by norm_num) (by norm_num))
  have h0 := neutronTail_le_neutronFreezeOut (b := 0.26) (s := (4 : ℕ) / 4)
    (by norm_num) (by norm_num)
  linarith

private theorem upper_025 : neutronFreezeOut 0.25 < (0.17 : ℝ) := by
  have hX0 : 1 / 2 - equilibriumNeutronFraction ((3 : ℕ) / 4) ≤ 0.17918 := by
    have := (equilibrium_bounds 3).1
    norm_num at this ⊢
    linarith
  have he0 : exp (-(0.25 * freezeOutExponent ((3 : ℕ) / 4))) ≤ 0.00467 := by
    exact_mod_cast up_3
  have h0 := (neutronFreezeOut_le_add_neutronTail (b := 0.25) (s := (3 : ℕ) / 4)
    (by norm_num) (by norm_num)).trans
    (add_le_add (mul_le_mul hX0 he0 (exp_pos _).le (by norm_num)) le_rfl)
  have h3 := up_piece 3 4 (d := 0.05188) (e := 0.08545) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by exact_mod_cast up_4)
  have h4 := up_piece 4 5 (d := 0.04625) (e := 0.25045) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by exact_mod_cast up_5)
  have h5 := up_piece 5 6 (d := 0.04028) (e := 0.41181) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by exact_mod_cast up_6)
  have h6 := up_piece 6 7 (d := 0.03438) (e := 0.53744) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by exact_mod_cast up_7)
  have h7 := up_piece 7 8 (d := 0.02885) (e := 0.62948) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by exact_mod_cast up_8)
  have h8 := up_piece 8 10 (d := 0.04335) (e := 0.74637) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by exact_mod_cast up_10)
  have h10 := up_piece 10 12 (d := 0.02844) (e := 0.81308) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by exact_mod_cast up_12)
  have h12 := up_piece 12 16 (d := 0.02944) (e := 0.88200) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by exact_mod_cast up_16)
  have h16 := up_piece 16 22 (d := 0.01392) (e := 0.92653) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by exact_mod_cast up_22)
  have hend : neutronTail 0.25 ((22 : ℕ) / 4) ≤ 0.00408 :=
    (neutronTail_le (by norm_num) (by norm_num)).trans
      ((equilibrium_bounds 22).2.trans (by norm_num))
  linarith

/-- **The fraction of neutrons that is left over** lies between `0.125` and `0.17` for every
`b ∈ [0.25, 0.26]`. -/
theorem neutronFreezeOut_mem_Ioo {b : ℝ} (hb : b ∈ Icc (0.25 : ℝ) 0.26) :
    neutronFreezeOut b ∈ Ioo (0.125 : ℝ) 0.17 := by
  have h0 : (0 : ℝ) ≤ b := le_trans (by norm_num) hb.1
  have h25 : (0.25 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.2 (by norm_num)
  have h26 : (0.26 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.2 (by norm_num)
  exact ⟨lower_026.trans_le (strictAntiOn_neutronFreezeOut.antitoneOn h0 h26 hb.2),
    (strictAntiOn_neutronFreezeOut.antitoneOn h25 h0 hb.1).trans_lt upper_025⟩

/-- **The measured numbers give `b ∈ [0.25, 0.26]`** (about `0.256`). -/
theorem neutronParameter_measured_mem :
    neutronParameter 879 (hubbleAtThreshold (6.582119569e-22 / 1.220890e22 ^ 2)
      6.582119569e-22 10.75 1.29333) ∈ Icc (0.25 : ℝ) 0.26 := by
  set H := hubbleAtThreshold (6.582119569e-22 / 1.220890e22 ^ 2) 6.582119569e-22 10.75 1.29333
    with hH
  have hsq : H ^ 2 = 8 * π ^ 3 * 10.75 * 1.29333 ^ 4
      / (90 * 6.582119569e-22 ^ 2 * 1.220890e22 ^ 2) := by
    rw [hH, hubbleAtThreshold_sq (by positivity) (by norm_num) (by norm_num) (by norm_num)]
    ring
  have h1 : (3.14 : ℝ) ^ 3 ≤ π ^ 3 := pow_le_pow_left₀ (by norm_num) pi_gt_d2.le 3
  have h2 : π ^ 3 ≤ (3.15 : ℝ) ^ 3 := pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 3
  have h0 : 0 ≤ H := sqrt_nonneg _
  have hlo : (1.117 : ℝ) ≤ H := by
    refine le_of_pow_le_pow_left₀ two_ne_zero h0 ?_
    rw [hsq]
    refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by norm_num))
      (by norm_num)) (by positivity))
    norm_num
  have hhi : H ≤ 1.16 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    rw [hsq]
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by norm_num))
      (by norm_num)) (by positivity)) ?_
    norm_num
  have hH0 : 0 < H := lt_of_lt_of_le (by norm_num) hlo
  unfold neutronParameter
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith

/-- The fraction of neutrons that is left over, for the measured numbers. -/
theorem neutronFreezeOut_measured_mem :
    neutronFreezeOut (neutronParameter 879 (hubbleAtThreshold
      (6.582119569e-22 / 1.220890e22 ^ 2) 6.582119569e-22 10.75 1.29333))
      ∈ Ioo (0.125 : ℝ) 0.17 :=
  neutronFreezeOut_mem_Ioo neutronParameter_measured_mem

end PhysicsMath.Relativity.Cosmology

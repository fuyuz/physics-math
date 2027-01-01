module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import PhysicsMath.Mathematics.TorusRadius
public import PhysicsMath.StatisticalMechanics.VectorSpins.LongRangeOrder
public import PhysicsMath.StatisticalMechanics.VectorSpins.NComponents

/-!
# No order with a continuous symmetry in one and two dimensions

The bound of McBryan and Spencer with `a` a logarithm of the distance from `x`, cut off at the
distance `R` of `y`: in one and two dimensions the correlations of spins with `N ≥ 2` components
decay at least like a power,

`|⟨φ_x · φ_y⟩| ≤ (N/2) e^{8βδ²} (R + 1)^{-δ/2}`,  `δ = min 1 (1/(128 β))`,

uniformly in the size of the torus, at **every** temperature. So `⟨‖M‖²⟩ → 0` for growing tori:
there is no magnetic order. The distance is that of the torus in the maximum norm.

## Physical assumptions
Those of `NComponents.lean`: the canonical state of the nearest neighbour energy, and a measure
of one unit spin that is invariant under the orthogonal maps of `ℝ^N`.

## Main results
- `abs_torusMean_inner_le_rpow`: **the power law** for the correlations
- `torusMean_norm_sq_magnetization_le`: the bound on `⟨‖M‖²⟩`
- `exists_torusMean_norm_sq_magnetization_lt`: **no long-range order**

## Not covered
The optimal exponent, the Kosterlitz–Thouless transition of the plane rotator, the quantum case
(`CondensedMatter/QuantumSpins/MerminWagner.lean`), and the absence of order at high temperature
in three dimensions and more.

## References
- O. A. McBryan, T. Spencer, *On the decay of correlations in SO(n)-symmetric ferromagnets*, Commun.
  Math. Phys. **53**, 299 (1977)
- N. D. Mermin, *Absence of Ordering in Certain Classical Systems*, J. Math. Phys. **8**, 1061
  (1967)
-/

@[expose] public section

open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace PhysicsMath.StatisticalMechanics.VectorSpins

open PhysicsMath.CondensedMatter.LatticeVibrations PhysicsMath.Mathematics

variable {d L N : ℕ} [NeZero L] {ν : Measure (Spin N)} {β : ℝ}

/-- `∑_{n=1}^R 1/(n+1) ≤ log (R+1)`. -/
private theorem sum_Icc_inv_succ_le_log (R : ℕ) :
    ∑ n ∈ Icc 1 R, ((n : ℝ) + 1)⁻¹ ≤ log (R + 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h := one_sub_inv_le_log_of_pos
      (show (0 : ℝ) < (((R + 1 : ℕ) : ℝ) + 1) / ((R : ℝ) + 1) by positivity)
    rw [inv_div, log_div (by positivity) (by positivity)] at h
    have e : 1 - ((R : ℝ) + 1) / (((R + 1 : ℕ) : ℝ) + 1) = (((R + 1 : ℕ) : ℝ) + 1)⁻¹ := by
      push_cast
      field_simp
      ring
    rw [e] at h
    push_cast at h ih ⊢
    linarith

private theorem cosh_sub_one_le_sq {t : ℝ} (ht : |t| ≤ 1) : cosh t - 1 ≤ t ^ 2 := by
  have h1 : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 ht
  have h0 : (0 : ℝ) ≤ t ^ 2 / 2 := by positivity
  have h2 := abs_exp_sub_one_le (x := t ^ 2 / 2) (by rw [abs_of_nonneg h0]; linarith)
  rw [abs_of_nonneg h0] at h2
  linarith [cosh_le_exp_half_sq t, le_abs_self (exp (t ^ 2 / 2) - 1)]

/-- The step of the logarithmic profile. -/
private theorem abs_log_succ_sub_le {m n : ℕ} (h : m = n + 1) :
    |log ((m : ℝ) + 1) - log ((n : ℝ) + 1)| ≤ ((n : ℝ) + 1)⁻¹ := by
  subst h
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : log ((n : ℝ) + 1) ≤ log (((n + 1 : ℕ) : ℝ) + 1) :=
    log_le_log hn (by push_cast; linarith)
  rw [abs_of_nonneg (sub_nonneg.2 hle), ← log_div (by positivity) hn.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  push_cast
  field_simp
  ring

/-- The logarithmic profile cut off at `R` changes between radii `r`, `r'` that differ by at most
one by at most `1`, by at most `2/(r+1)` inside the cutoff, and not at all outside. -/
private theorem abs_log_min_sub_le {r r' : ℕ} (R : ℕ) (h1 : r' ≤ r + 1) (h2 : r ≤ r' + 1) :
    |log ((min r' R : ℕ) + 1) - log ((min r R : ℕ) + 1)| ≤ 1 ∧
      |log ((min r' R : ℕ) + 1) - log ((min r R : ℕ) + 1)|
        ≤ if r ≤ R then 2 / ((r : ℝ) + 1) else 0 := by
  rcases eq_or_ne (min r R) (min r' R) with h | h
  · rw [h, sub_self, abs_zero]
    exact ⟨zero_le_one, by split_ifs <;> positivity⟩
  have hrR : r ≤ R := by omega
  set n := min (min r R) (min r' R) with hn
  have hlog : |log ((min r' R : ℕ) + 1) - log ((min r R : ℕ) + 1)| ≤ ((n : ℝ) + 1)⁻¹ := by
    rcases Nat.lt_or_ge (min r R) (min r' R) with h3 | h3
    · rw [show n = min r R by omega]
      exact abs_log_succ_sub_le (by omega)
    · rw [show n = min r' R by omega, abs_sub_comm]
      exact abs_log_succ_sub_le (by omega)
  refine ⟨hlog.trans (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))), ?_⟩
  rw [ite_eq_left hrR]
  refine hlog.trans ?_
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have : r + 1 ≤ 2 * (n + 1) := by omega
  exact_mod_cast this

/-- In one and two dimensions there are at most `8n` points of radius `n ≥ 1`. -/
private theorem shell_le_eight_mul (hd : d ≤ 2) {n : ℕ} (hn : 1 ≤ n) :
    (2 * n + 1) ^ d - (2 * n - 1) ^ d ≤ 8 * n := by
  interval_cases d
  · simp
  · rw [pow_one, pow_one]
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show (2 * (m + 1) + 1) ^ 2 = (2 * m + 1) ^ 2 + 8 * (m + 1) by ring,
      Nat.add_sub_cancel_left]

/-- In one and two dimensions the sum of `1/(|u - x| + 1)²` over a ball of radius `R` grows at most
like `log R`. -/
private theorem sum_inv_sq_torusRadius_le (hd : d ≤ 2) (x : Site d L) (R : ℕ) :
    ∑ u : Site d L, (if torusRadius (u - x) ≤ R then (((torusRadius (u - x) : ℝ) + 1) ^ 2)⁻¹
      else 0) ≤ 1 + 8 * log (R + 1) := by
  set f : ℕ → ℝ := fun n => if n ≤ R then (((n : ℝ) + 1) ^ 2)⁻¹ else 0 with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by
    rw [hf]
    dsimp only
    split_ifs <;> positivity
  rw [Fintype.sum_equiv (Equiv.subRight x) (fun u => f (torusRadius (u - x)))
    (fun u => f (torusRadius u)) fun u => rfl]
  refine (sum_torusRadius_le hf0).trans (add_le_add (by simp [hf]) ?_)
  have hterm : ∀ n ∈ Icc 1 (L / 2), (((2 * n + 1) ^ d - (2 * n - 1) ^ d : ℕ) : ℝ) * f n
      ≤ if n ≤ R then 8 * ((n : ℝ) + 1)⁻¹ else 0 := by
    intro n hn
    rw [hf]
    dsimp only
    split_ifs
    swap
    · rw [mul_zero]
    have hshell : (((2 * n + 1) ^ d - (2 * n - 1) ^ d : ℕ) : ℝ) ≤ 8 * ((n : ℝ) + 1) := by
      have : (2 * n + 1) ^ d - (2 * n - 1) ^ d ≤ 8 * (n + 1) :=
        (shell_le_eight_mul hd (mem_Icc.1 hn).1).trans (by omega)
      exact_mod_cast this
    refine (mul_le_mul_of_nonneg_right hshell (by positivity)).trans_eq ?_
    field_simp
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
    fun _ _ _ => by positivity).trans (sum_Icc_inv_succ_le_log R)) (by positivity)
  rw [mem_filter, mem_Icc] at hn
  exact mem_Icc.2 ⟨hn.1.1, hn.2⟩

/-- **The cost of the logarithmic profile** in one and two dimensions grows like the logarithm of
the distance. -/
private theorem sum_cosh_profile_le (hd : d ≤ 2) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (x : Site d L) (R : ℕ) (a : Site d L → ℝ)
    (ha : a = fun u => δ * (log (R + 1) - log ((min (torusRadius (u - x)) R : ℕ) + 1))) :
    ∑ b : Site d L × Fin d, (cosh (a b.1 - a (b.1 + step b.2)) - 1)
      ≤ 8 * δ ^ 2 + 64 * δ ^ 2 * log (R + 1) := by
  set g : Site d L → ℝ := fun u => if torusRadius (u - x) ≤ R
    then (((torusRadius (u - x) : ℝ) + 1) ^ 2)⁻¹ else 0 with hg
  have hbond : ∀ (u : Site d L) (i : Fin d),
      cosh (a u - a (u + step i)) - 1 ≤ 4 * δ ^ 2 * g u := by
    intro u i
    have hstep : u + step i - x = u - x + Pi.single i 1 := add_sub_right_comm _ _ _
    have h := abs_log_min_sub_le (r := torusRadius (u - x))
      (r' := torusRadius (u + step i - x)) R
      (by rw [hstep]; exact torusRadius_add_single_le _ _)
      (by rw [hstep]; exact torusRadius_le_add_single _ _)
    have hdiff : a u - a (u + step i)
        = δ * (log ((min (torusRadius (u + step i - x)) R : ℕ) + 1)
          - log ((min (torusRadius (u - x)) R : ℕ) + 1)) := by
      rw [ha]
      dsimp only
      ring
    have habs : |a u - a (u + step i)| = δ * |log ((min (torusRadius (u + step i - x)) R : ℕ) + 1)
        - log ((min (torusRadius (u - x)) R : ℕ) + 1)| := by
      rw [hdiff, abs_mul, abs_of_nonneg hδ0]
    refine (cosh_sub_one_le_sq (habs.trans_le
      ((mul_le_mul hδ1 h.1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)))).trans ?_
    rw [← sq_abs, habs]
    refine (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left h.2 hδ0) 2).trans_eq ?_
    rw [hg]
    dsimp only
    split_ifs
    · rw [mul_pow, div_pow]
      ring
    · ring
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun u _ => sum_le_sum fun i _ => hbond u i).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  have hsum : ∑ u, g u ≤ 1 + 8 * log (R + 1) := sum_inv_sq_torusRadius_le hd x R
  have hg0 : 0 ≤ ∑ u, g u := sum_nonneg fun u _ => by
    rw [hg]
    dsimp only
    split_ifs <;> positivity
  refine (mul_le_mul (show (d : ℝ) ≤ 2 by exact_mod_cast hd)
    (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity) zero_le_two).trans_eq ?_
  ring

variable [IsFiniteMeasure ν] [NeZero ν]

/-- **The correlations decay like a power** in one and two dimensions, at every temperature:
`|⟨φ_x · φ_y⟩| ≤ (N/2) e^{8βδ²} (|x - y| + 1)^{-δ/2}` with `δ = min 1 (1/(128 β))`, for every
size of the torus. -/
theorem abs_torusMean_inner_le_rpow (hd : d ≤ 2) (hN : 2 ≤ N) (hrot : IsRotationInvariant ν)
    (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (hβ : 0 < β) (x y : Site d L) :
    |torusMean ν β (fun φ : Site d L → Spin N => ⟪φ x, φ y⟫_ℝ)|
      ≤ N / 2 * exp (8 * β * min 1 (1 / (128 * β)) ^ 2)
        * ((torusRadius (y - x) : ℝ) + 1) ^ (-(min 1 (1 / (128 * β)) / 2)) := by
  set δ := min 1 (1 / (128 * β)) with hδ
  set R := torusRadius (y - x) with hR
  have hδ0 : 0 ≤ δ := le_min zero_le_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδβ : 64 * β * δ ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right 1 (1 / (128 * β)))
      (show (0 : ℝ) ≤ 64 * β by positivity)
    rw [← hδ] at h
    refine h.trans_eq ?_
    field_simp
    ring
  set a : Site d L → ℝ := fun u =>
    δ * (log (R + 1) - log ((min (torusRadius (u - x)) R : ℕ) + 1)) with ha
  have hlog : 0 ≤ log ((R : ℝ) + 1) := log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hax : a x - a y = δ * log (R + 1) := by
    simp only [ha, sub_self, torusRadius_zero, Nat.zero_min, Nat.cast_zero, zero_add, log_one,
      sub_zero, ← hR, min_self, sub_self, mul_zero]
  have h := abs_torusMean_inner_le hN hrot hν hβ.le a x y
  have hsum := sum_cosh_profile_le hd hδ0 hδ1 x R a ha
  refine h.trans ?_
  rw [mul_assoc, rpow_def_of_pos (by positivity), ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
  rw [hax]
  have h1 := mul_le_mul_of_nonneg_left hsum hβ.le
  have h2 := mul_le_mul_of_nonneg_right hδβ (mul_nonneg hδ0 hlog)
  linear_combination h1 + h2

/-- **The magnetization in one and two dimensions**: splitting the sum over the sites at the
distance `K`,
`⟨‖M‖²⟩ ≤ C ((2K+1)^d / L^d + (K+1)^{-c})`, with `C = (N/2) e^{8βδ²}`, `c = δ/2`. -/
theorem torusMean_norm_sq_magnetization_le (hd : d ≤ 2) (hN : 2 ≤ N)
    (hrot : IsRotationInvariant ν) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (hβ : 0 < β) (K : ℕ) :
    torusMean ν β (fun φ : Site d L → Spin N => ‖magnetization φ‖ ^ 2)
      ≤ N / 2 * exp (8 * β * min 1 (1 / (128 * β)) ^ 2)
        * ((2 * K + 1) ^ d / (L : ℝ) ^ d
          + ((K : ℝ) + 1) ^ (-(min 1 (1 / (128 * β)) / 2))) := by
  set c := min 1 (1 / (128 * β)) / 2 with hc
  set C := (N : ℝ) / 2 * exp (8 * β * min 1 (1 / (128 * β)) ^ 2) with hC
  have hc0 : 0 ≤ c := div_nonneg (le_min zero_le_one (by positivity)) zero_le_two
  have hC0 : 0 ≤ C := by positivity
  have hV : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d
  have hterm : ∀ x : Site d L, torusMean ν β (fun φ : Site d L → Spin N => ⟪φ 0, φ x⟫_ℝ)
      ≤ C * ((if torusRadius x ≤ K then 1 else 0) + ((K : ℝ) + 1) ^ (-c)) := by
    intro x
    have h := (le_abs_self _).trans (abs_torusMean_inner_le_rpow hd hN hrot hν hβ 0 x)
    rw [sub_zero, ← hc, ← hC] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    split_ifs with hx
    · refine le_add_of_le_of_nonneg ?_ (rpow_nonneg (by positivity) _)
      exact rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_left (Nat.cast_nonneg _))
        (neg_nonpos.2 hc0)
    · rw [zero_add]
      refine rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.2 hc0)
      exact add_le_add (Nat.cast_le.2 (le_of_not_ge hx)) le_rfl
  have hcount : ∑ x : Site d L, (if torusRadius x ≤ K then (1 : ℝ) else 0) ≤ (2 * K + 1) ^ d := by
    rw [sum_boole]
    exact_mod_cast card_torusRadius_le (d := d) (L := L) K
  rw [torusMean_norm_sq_magnetization_eq hν]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hterm x)
    (inv_nonneg.2 hV.le)).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  rw [mul_add, inv_mul_cancel_left₀ hV.ne', inv_mul_eq_div]
  exact add_le_add (div_le_div_of_nonneg_right hcount hV.le) le_rfl

/-- **No long-range order in one and two dimensions** for spins with `N ≥ 2` components, at any
temperature: `⟨‖M‖²⟩ → 0` for growing tori. -/
theorem exists_torusMean_norm_sq_magnetization_lt (hd1 : 1 ≤ d) (hd : d ≤ 2) (hN : 2 ≤ N)
    (hrot : IsRotationInvariant ν) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (hβ : 0 < β) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      torusMean ν β (fun φ : Site d L → Spin N => ‖magnetization φ‖ ^ 2) < ε := by
  set c := min 1 (1 / (128 * β)) / 2 with hc
  set C := (N : ℝ) / 2 * exp (8 * β * min 1 (1 / (128 * β)) ^ 2) with hC
  have hc0 : 0 < c := div_pos (lt_min one_pos (by positivity)) two_pos
  have hC0 : 0 ≤ C := by positivity
  have h1 : Filter.Tendsto (fun K : ℕ => C * ((K : ℝ) + 1) ^ (-c)) Filter.atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop hc0).comp
      (Filter.tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa using h.const_mul C
  obtain ⟨K, hK⟩ := (h1.eventually_lt_const (half_pos hε)).exists
  set A : ℝ := C * (2 * K + 1) ^ d with hA
  have h2 : Filter.Tendsto (fun L : ℕ => A / (L : ℝ) ^ d) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((Filter.tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 (h2.eventually_lt_const (half_pos hε))
  refine ⟨L₀, fun L _ hL => ?_⟩
  refine (torusMean_norm_sq_magnetization_le hd hN hrot hν hβ K).trans_lt ?_
  rw [← hc, ← hC, mul_add, ← mul_div_assoc, ← hA]
  linarith [hL₀ L hL]

end PhysicsMath.StatisticalMechanics.VectorSpins

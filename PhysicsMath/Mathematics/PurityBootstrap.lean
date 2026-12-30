module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import PhysicsMath.Mathematics.PowerSumLike

/-!
# The bootstrap of the purity of two families of weights

Let `Z L j` be power-sum-like in `L` (`IsPowerSumLike`), and let it satisfy the analogous
inequalities in `j`, as `∑ₐ wₐ^(2^j)` does. The two quotients `Z (2L) j / (Z L j)²` and
`Z L (j+1) / (Z L j)²` are at most `1`; they are close to `1` exactly if one weight dominates.
If both are close to `1` at one point, they converge to `1` quadratically along `(2^k L, j + k)`,
and by convexity of `log Z` in `L` also for all lengths in between. Pure mathematics; no physical
assumption is used.

## Main definitions
- `IsBootstrapArray Z`: the inequalities in both directions
- `IsPureAt Z u L j`: both quotients at `(L, j)` are at least `1 - u`

## Main results
- `IsPureAt.double`: `IsPureAt Z u L j → IsPureAt Z (5u²) (2L) (j+1)`
- `IsPureAt.iterate`: the deviation at `(2^k L, k)` is at most `(5u)^(2^k) / 5`
- `IsPowerSumLike.log_secant_le`: `log F` lies below its secants
- `IsPureAt.interpolate`: all lengths between `2L` and `4L`
- `IsPureAt.exists_level`: every length `ℓ ≥ 2L₀` has a level `j` with
  `Z ℓ (j+1) ≥ (1 - (5u)^(2^j)) (Z ℓ j)²`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Finset Real

/-- If `b ≥ (1 - 3u) a²` and the defect `b² - c` is at most half the square of the defect
`a² - b`, then `c ≥ (1 - 5u²) b²`. -/
theorem one_sub_sq_mul_le_of_defect {a b c u : ℝ} (hle : b ≤ a ^ 2)
    (hsq : b ^ 2 - c ≤ (a ^ 2 - b) ^ 2 / 2) (hu : u ≤ 1 / 100)
    (h : (1 - 3 * u) * a ^ 2 ≤ b) : (1 - 5 * u ^ 2) * b ^ 2 ≤ c := by
  have h1 : (a ^ 2 - b) ^ 2 ≤ (3 * u * a ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.2 hle) (by linarith) 2
  have h2 : (97 / 100 * a ^ 2) ^ 2 ≤ b ^ 2 :=
    pow_le_pow_left₀ (by positivity) (le_trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg a)) h) 2
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 5 * u ^ 2 by positivity)
  nlinarith [mul_nonneg (sq_nonneg u) (sq_nonneg (a ^ 2))]

/-- `Z L j` is power-sum-like in the length `L`, and satisfies the corresponding inequalities in
the level `j` (for `Z L j = ∑ₐ wₐ(L)^(2^j)`). -/
structure IsBootstrapArray (Z : ℕ → ℕ → ℝ) : Prop where
  /-- At every level `Z` is power-sum-like in the length. -/
  space : ∀ j, IsPowerSumLike (Z · j)
  /-- `Z L (j+1) ≤ (Z L j)²`. -/
  le_sq : ∀ L, 1 ≤ L → ∀ j, Z L (j + 1) ≤ Z L j ^ 2
  /-- The defect of `le_sq` at `j + 1` is at most half the square of the defect at `j`. -/
  sq_sub_le : ∀ L, 1 ≤ L → ∀ j,
    Z L (j + 1) ^ 2 - Z L (j + 2) ≤ (Z L j ^ 2 - Z L (j + 1)) ^ 2 / 2

/-- The purity at `(L, j)`: `Z (2L) j ≥ (1-u) (Z L j)²` and `Z (2L) (j+1) ≥ (1-u) (Z (2L) j)²`. -/
structure IsPureAt (Z : ℕ → ℕ → ℝ) (u : ℝ) (L j : ℕ) : Prop where
  /-- Purity in the direction of the length, at `(L, j)`. -/
  space : (1 - u) * Z L j ^ 2 ≤ Z (2 * L) j
  /-- Purity in the direction of the level, at `(2L, j)`. -/
  level : (1 - u) * Z (2 * L) j ^ 2 ≤ Z (2 * L) (j + 1)

variable {Z : ℕ → ℕ → ℝ} {u : ℝ} {L j : ℕ}

/-- **The update rule**: purity `1 - u` at `(L, j)` gives purity `1 - 5u²` at `(2L, j+1)`. -/
theorem IsPureAt.double (hZ : IsBootstrapArray Z) (h : IsPureAt Z u L j) (hL : 1 ≤ L)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 100) : IsPureAt Z (5 * u ^ 2) (2 * L) (j + 1) := by
  have h2L : 1 ≤ 2 * L := by omega
  have h4L : 1 ≤ 2 * (2 * L) := by omega
  have hv : (0 : ℝ) ≤ 1 - u := by linarith
  have huu : u ^ 2 ≤ u * (1 / 100) := by rw [sq]; exact mul_le_mul_of_nonneg_left hu hu0
  have h5 : (0 : ℝ) ≤ 1 - 5 * u ^ 2 := by linarith
  have pos : ∀ {M}, 1 ≤ M → ∀ k, 0 ≤ Z M k := fun hM k => ((hZ.space k).pos _ hM).le
  -- the length `L` at the next level
  have h1 : (1 - 3 * u) * Z L (j + 1) ^ 2 ≤ Z (2 * L) (j + 1) := by
    have a : ((1 - u) * Z L j ^ 2) ^ 2 ≤ Z (2 * L) j ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hv (sq_nonneg _)) h.space 2
    have b : Z L (j + 1) ^ 2 ≤ (Z L j ^ 2) ^ 2 :=
      pow_le_pow_left₀ (pos hL _) (hZ.le_sq L hL j) 2
    have c : 1 - 3 * u ≤ (1 - u) ^ 3 := by nlinarith [mul_nonneg (sq_nonneg u) hv]
    calc (1 - 3 * u) * Z L (j + 1) ^ 2 ≤ (1 - u) ^ 3 * (Z L j ^ 2) ^ 2 :=
          mul_le_mul c b (sq_nonneg _) (pow_nonneg hv 3)
      _ = (1 - u) * ((1 - u) * Z L j ^ 2) ^ 2 := by ring
      _ ≤ (1 - u) * Z (2 * L) j ^ 2 := mul_le_mul_of_nonneg_left a hv
      _ ≤ Z (2 * L) (j + 1) := h.level
  have hS : (1 - 5 * u ^ 2) * Z (2 * L) (j + 1) ^ 2 ≤ Z (2 * (2 * L)) (j + 1) :=
    one_sub_sq_mul_le_of_defect ((hZ.space _).le_sq L hL)
      ((hZ.space _).sq_sub_le L hL) hu h1
  -- the length `4L` at the level `j`
  have h3 : (1 - 3 * u) * Z (2 * (2 * L)) j ^ 2 ≤ Z (2 * (2 * L)) (j + 1) := by
    have a : ((1 - u) * Z (2 * L) j ^ 2) ^ 2 ≤ Z (2 * L) (j + 1) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hv (sq_nonneg _)) h.level 2
    have b : Z (2 * (2 * L)) j ^ 2 ≤ (Z (2 * L) j ^ 2) ^ 2 :=
      pow_le_pow_left₀ (pos h4L _) ((hZ.space j).le_sq _ h2L) 2
    have c : 1 - 3 * u ≤ (1 - 5 * u ^ 2) * (1 - u) ^ 2 := by
      have d : (0 : ℝ) ≤ u - 4 * u ^ 2 := by linarith
      nlinarith [mul_nonneg (mul_nonneg hu0 hu0) hu0,
        mul_nonneg (mul_nonneg hu0 hu0) (show (0 : ℝ) ≤ 2 * u - u ^ 2 by nlinarith)]
    calc (1 - 3 * u) * Z (2 * (2 * L)) j ^ 2
        ≤ ((1 - 5 * u ^ 2) * (1 - u) ^ 2) * (Z (2 * L) j ^ 2) ^ 2 :=
          mul_le_mul c b (sq_nonneg _) (mul_nonneg h5 (sq_nonneg _))
      _ = (1 - 5 * u ^ 2) * ((1 - u) * Z (2 * L) j ^ 2) ^ 2 := by ring
      _ ≤ (1 - 5 * u ^ 2) * Z (2 * L) (j + 1) ^ 2 := mul_le_mul_of_nonneg_left a h5
      _ ≤ _ := hS
  exact ⟨hS, one_sub_sq_mul_le_of_defect (hZ.le_sq _ h4L j)
    (hZ.sq_sub_le _ h4L j) hu h3⟩

/-- Quadratic convergence: along `(2^k L, k)` the deviation is at most `(5u)^(2^k) / 5`. -/
theorem IsPureAt.iterate (hZ : IsBootstrapArray Z) (h : IsPureAt Z u L 0) (hL : 1 ≤ L)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 100) (k : ℕ) :
    IsPureAt Z ((5 * u) ^ 2 ^ k / 5) (2 ^ k * L) k := by
  induction k with
  | zero =>
    have e : 5 * u / 5 = u := by ring
    rwa [pow_zero, pow_one, one_mul, e]
  | succ k ih =>
    have h5 : (0 : ℝ) ≤ 5 * u := by linarith
    have hle : (5 * u) ^ 2 ^ k / 5 ≤ u := by
      have := pow_le_of_le_one h5 (by linarith) (pow_ne_zero k two_ne_zero)
      linarith
    have h' := ih.double hZ (le_trans hL (Nat.le_mul_of_pos_left L (by positivity)))
      (div_nonneg (pow_nonneg h5 _) (by norm_num)) (hle.trans hu)
    have e : 5 * ((5 * u) ^ 2 ^ k / 5) ^ 2 = (5 * u) ^ 2 ^ (k + 1) / 5 := by
      rw [pow_succ 2 k, pow_mul]
      ring
    have e' : 2 * (2 ^ k * L) = 2 ^ (k + 1) * L := by ring
    rwa [e, e'] at h'

/-- A sequence with nondecreasing increments lies below its secants. -/
private theorem secant_le {g : ℕ → ℝ}
    (hg : ∀ n, 1 ≤ n → g (n + 1) - g n ≤ g (n + 2) - g (n + 1)) {a b c : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) :
    (g b - g a) * ((c : ℝ) - b) ≤ (g c - g b) * ((b : ℝ) - a) := by
  set d : ℕ → ℝ := fun n => g (n + 1) - g n with hd
  have mono : ∀ m n, 1 ≤ m → m ≤ n → d m ≤ d n := fun m n hm hmn => by
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hmn ih => exact ih.trans (hg n (hm.trans hmn))
  have h1 : g b - g a ≤ ((b : ℝ) - a) * d b := by
    rw [← sum_Ico_sub g hab, ← Nat.cast_sub hab, ← Nat.card_Ico, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun k hk =>
      mono k b (ha.trans (mem_Ico.1 hk).1) (mem_Ico.1 hk).2.le
  have h2 : ((c : ℝ) - b) * d b ≤ g c - g b := by
    rw [← sum_Ico_sub g hbc, ← Nat.cast_sub hbc, ← Nat.card_Ico, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun k hk => mono b k (ha.trans hab) (mem_Ico.1 hk).1
  have hcb : (0 : ℝ) ≤ (c : ℝ) - b := sub_nonneg.2 (Nat.cast_le.2 hbc)
  have hba : (0 : ℝ) ≤ (b : ℝ) - a := sub_nonneg.2 (Nat.cast_le.2 hab)
  calc (g b - g a) * ((c : ℝ) - b) ≤ ((b : ℝ) - a) * d b * ((c : ℝ) - b) :=
        mul_le_mul_of_nonneg_right h1 hcb
    _ = ((c : ℝ) - b) * d b * ((b : ℝ) - a) := by ring
    _ ≤ (g c - g b) * ((b : ℝ) - a) := mul_le_mul_of_nonneg_right h2 hba

/-- **Convexity of `log F`** for a power-sum-like `F`: it lies below its secants. -/
theorem IsPowerSumLike.log_secant_le {F : ℕ → ℝ} (hF : IsPowerSumLike F) {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    (log (F b) - log (F a)) * ((c : ℝ) - b) ≤ (log (F c) - log (F b)) * ((b : ℝ) - a) := by
  refine secant_le (g := fun n => log (F n)) (fun n hn => ?_) ha hab hbc
  have h0 := hF.pos n hn
  have h2 := hF.pos (n + 2) (by omega)
  have h := log_le_log (pow_pos (hF.pos (n + 1) (by omega)) 2) (hF.sq_le_mul n hn)
  rw [log_pow, log_mul h0.ne' h2.ne', Nat.cast_ofNat] at h
  linarith

/-- **All lengths in between**: purity `1 - u` at `(L, j)` bounds the purity in the direction of
the level at every length `ℓ` between `2L` and `4L`. -/
theorem IsPureAt.interpolate (hZ : IsBootstrapArray Z) (h : IsPureAt Z u L j) (hL : 1 ≤ L)
    (hu : u < 1) {ℓ : ℕ} (h1 : 2 * L ≤ ℓ) (h2 : ℓ ≤ 4 * L) :
    (1 - u) ^ 5 * Z ℓ j ^ 2 ≤ Z ℓ (j + 1) := by
  have hℓ : 1 ≤ ℓ := by omega
  have h2L : 1 ≤ 2 * L := by omega
  have h4L : 1 ≤ 4 * L := by omega
  have e4 : 2 * (2 * L) = 4 * L := by ring
  have pos : ∀ {M}, 1 ≤ M → ∀ k, 0 < Z M k := fun hM k => (hZ.space k).pos _ hM
  have hv : 0 < 1 - u := by linarith
  -- logarithms of the inequalities
  have logsq : ∀ {a b c : ℝ}, 0 < a → 0 < b → 0 < c → a * b ^ 2 ≤ c →
      log a + 2 * log b ≤ log c := fun ha hb _ h => by
    have := log_le_log (mul_pos ha (pow_pos hb 2)) h
    rwa [log_mul ha.ne' (pow_pos hb 2).ne', log_pow, Nat.cast_ofNat] at this
  have logle : ∀ {a b : ℝ}, 0 < a → 0 < b → a ≤ b ^ 2 → log a ≤ 2 * log b := fun ha _ h => by
    have := log_le_log ha h
    rwa [log_pow, Nat.cast_ofNat] at this
  have hs : log (1 - u) + 2 * log (Z L j) ≤ log (Z (2 * L) j) :=
    logsq hv (pos hL _) (pos h2L _) h.space
  have ht : log (1 - u) + 2 * log (Z (2 * L) j) ≤ log (Z (2 * L) (j + 1)) :=
    logsq hv (pos h2L _) (pos h2L _) h.level
  have htL : log (Z L (j + 1)) ≤ 2 * log (Z L j) :=
    logle (pos hL _) (pos hL _) (hZ.le_sq L hL j)
  have hs2 : log (Z (4 * L) j) ≤ 2 * log (Z (2 * L) j) :=
    logle (pos h4L _) (pos h2L _) (e4 ▸ (hZ.space j).le_sq _ h2L)
  have c1 := (hZ.space (j + 1)).log_secant_le hL (by omega : L ≤ 2 * L) h1
  have c2 := (hZ.space j).log_secant_le h2L h1 h2
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set θ : ℝ := ((ℓ : ℝ) - 2 * L) / (2 * L) with hθ
  have hℓθ : (ℓ : ℝ) = 2 * L + 2 * L * θ := by
    rw [hθ]
    field_simp
    ring
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 (by exact_mod_cast h1)) (by positivity)
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    have : (ℓ : ℝ) ≤ 4 * L := by exact_mod_cast h2
    linarith
  push_cast at c1 c2
  rw [hℓθ] at c1 c2
  have d1 : log (Z (2 * L) (j + 1))
        + 2 * θ * (log (Z (2 * L) (j + 1)) - log (Z L (j + 1))) ≤ log (Z ℓ (j + 1)) := by
    refine le_of_mul_le_mul_right ?_ hL0
    linear_combination c1
  have d2 : log (Z ℓ j) ≤ (1 - θ) * log (Z (2 * L) j) + θ * log (Z (4 * L) j) := by
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 * L by positivity)
    linear_combination c2
  have hlog : log (1 - u) ≤ 0 := log_nonpos hv.le
    (by
      by_contra hc
      have h3 : 0 < Z L j ^ 2 := pow_pos (pos hL _) 2
      have h4 := (mul_lt_mul_of_pos_right (not_le.1 hc) h3).trans_le
        (h.space.trans ((hZ.space j).le_sq L hL))
      rw [one_mul] at h4
      exact lt_irrefl _ h4)
  have key : 5 * log (1 - u) + 2 * log (Z ℓ j) ≤ log (Z ℓ (j + 1)) := by
    have a := mul_le_mul_of_nonneg_left
      (show 2 * log (1 - u) ≤ log (Z (2 * L) (j + 1)) - log (Z L (j + 1))
          + log (Z (2 * L) j) - log (Z (4 * L) j) by linarith)
      (show 0 ≤ 2 * θ by positivity)
    have b := mul_le_mul_of_nonpos_right hθ1 hlog
    linear_combination a + d1 + 2 * d2 + ht + 4 * b
  have := exp_le_exp.2 key
  rwa [exp_add, exp_log (pos hℓ _),
    show (5 : ℝ) * log (1 - u) = log ((1 - u) ^ 5) by rw [log_pow, Nat.cast_ofNat],
    exp_log (pow_pos hv 5),
    show (2 : ℝ) * log (Z ℓ j) = log (Z ℓ j ^ 2) by rw [log_pow, Nat.cast_ofNat],
    exp_log (pow_pos (pos hℓ _) 2)] at this

/-- **Every large length has a pure level**: from purity `1 - u` at `(L₀, 0)`, every length
`ℓ ≥ 2 L₀` has a level `j` at which `Z ℓ (j+1) ≥ (1 - (5u)^(2^j)) (Z ℓ j)²`. -/
theorem IsPureAt.exists_level (hZ : IsBootstrapArray Z) {L₀ : ℕ} (h : IsPureAt Z u L₀ 0)
    (hL : 1 ≤ L₀) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 100) {ℓ : ℕ} (hℓ : 2 * L₀ ≤ ℓ) :
    ∃ j, (1 - (5 * u) ^ 2 ^ j) * Z ℓ j ^ 2 ≤ Z ℓ (j + 1) := by
  set j := Nat.log 2 (ℓ / (2 * L₀)) with hj
  have hq : ℓ / (2 * L₀) ≠ 0 := (Nat.div_pos hℓ (by omega)).ne'
  have h1 : 2 * (2 ^ j * L₀) ≤ ℓ := by
    have := (Nat.le_div_iff_mul_le (by omega)).1 (Nat.pow_log_le_self 2 hq)
    rw [← hj] at this
    linarith
  have h2 : ℓ ≤ 4 * (2 ^ j * L₀) := by
    have := (Nat.div_lt_iff_lt_mul (by omega)).1
      (Nat.lt_pow_succ_log_self one_lt_two (ℓ / (2 * L₀)))
    rw [← hj, Nat.succ_eq_add_one, pow_succ] at this
    linarith
  refine ⟨j, ?_⟩
  set x : ℝ := (5 * u) ^ 2 ^ j with hx
  have hx0 : 0 ≤ x := pow_nonneg (by linarith) _
  have hx1 : x ≤ 5 * u := pow_le_of_le_one (by linarith) (by linarith) (pow_ne_zero j two_ne_zero)
  have hL' : 1 ≤ 2 ^ j * L₀ := le_trans hL (Nat.le_mul_of_pos_left L₀ (by positivity))
  have h3 := (h.iterate hZ hL hu0 hu j).interpolate hZ hL' (by linarith) h1 h2
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) h3
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(x / 5) by linarith) 5
  rw [← sub_eq_add_neg, Nat.cast_ofNat, ← hx] at *
  linarith

end PhysicsMath.Mathematics

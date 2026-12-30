module

public import PhysicsMath.CondensedMatter.OpticalLattices.MottLobes

/-!
# Bosons in an optical lattice: the boundary and the tip of the Mott lobes

For the Gutzwiller energy of `MottLobes.lean` the state with `n` atoms per site is **not a local
minimum if `zJ c > 1`**. The lobe of the boundary `zJ c = 1` ends at
`U/(zJ) = (√(n+1) + √n)² = 2n + 1 + 2√(n(n+1))`, about `5.83` for `n = 1`.

## Physical assumptions
- Those of `MottLobes.lean`.

## Main results
- `mott_not_isLocalMin`: **outside the lobe the Mott state is unstable**
- `exists_lobe_lt_one_iff`, `sq_sqrt_add_sqrt`, `lobe_tip_one`: **the tip of the lobe**

## References
- M. P. A. Fisher, P. B. Weichman, G. Grinstein, D. S. Fisher, *Boson localization and the
  superfluid-insulator transition*, Phys. Rev. B **40**, 546 (1989)
-/

@[expose] public section

open Finset Complex PhysicsMath.Mathematics
open scoped ComplexConjugate

namespace PhysicsMath.CondensedMatter.OpticalLattices

variable {U μ t : ℝ} {N n : ℕ}

/-- **A state with the occupations `n - 1`, `n` and `n + 1`** and real amplitudes `v`, `y`, `u`,
where `v = 0` if there are no atoms (`n = 0`). -/
private theorem exists_threeLevel_state {y u v : ℝ} (hN : n < N) (hv : n = 0 → v = 0)
    (hsum : y ^ 2 + u ^ 2 + v ^ 2 = 1) :
    ∃ f : ℕ → ℂ, IsSiteState N f ∧ fluctuation N n f = u ^ 2 + v ^ 2 ∧
      gutzwillerEnergy U μ t N f - onSiteEnergy U μ n = (U * n - μ) * u ^ 2
        + (μ - U * (n - 1)) * v ^ 2 - t * (y * (√(n + 1) * u + √n * v)) ^ 2 := by
  set F : ℕ → ℝ := fun m =>
    if m = n then y else if m = n + 1 then u else if m + 1 = n then v else 0 with hF
  have Fn : F n = y := by simp [hF]
  have Fu : F (n + 1) = u := by simp [hF]
  -- the sums over the occupations have three terms
  have Fsum : ∀ w : ℕ → ℝ, ∑ m ∈ range (N + 1), F m ^ 2 * w m
      = y ^ 2 * w n + u ^ 2 * w (n + 1) + v ^ 2 * w (n - 1) := by
    intro w
    have e : ∀ m, F m ^ 2 * w m = (if m = n then y ^ 2 * w n else 0)
        + (if m = n + 1 then u ^ 2 * w (n + 1) else 0)
        + (if m = n - 1 then v ^ 2 * w (n - 1) else 0) := by
      intro m
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · have v0 := hv h0
        by_cases h1 : m = n
        · rw [h1, Fn, v0]
          simp
        by_cases h2 : m = n + 1
        · rw [h2, Fu, v0]
          simp
        simp [hF, h1, h2, v0]
      · by_cases h1 : m = n
        · rw [h1, Fn, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
          ring
        by_cases h2 : m = n + 1
        · rw [h2, Fu, ite_eq_right (by omega : ¬n + 1 = n), ite_eq_left rfl,
            ite_eq_right (by omega)]
          ring
        by_cases h3 : m + 1 = n
        · have h4 : m = n - 1 := by omega
          have e : F m = v := by
            simp only [hF, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          rw [e, ite_eq_right h1, ite_eq_right h2, ite_eq_left h4, h4]
          ring
        · have h4 : ¬m = n - 1 := by omega
          have e : F m = 0 := by simp only [hF, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          rw [e, ite_eq_right h1, ite_eq_right h2, ite_eq_right h4]
          ring
    simp only [e, sum_add_distrib, sum_ite_eq', mem_range]
    rw [ite_eq_left (by omega : n < N + 1), ite_eq_left (by omega : n + 1 < N + 1),
      ite_eq_left (by omega : n - 1 < N + 1)]
  have normF : ∀ m, ‖(F m : ℂ)‖ ^ 2 = F m ^ 2 := fun m => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have state : IsSiteState N fun m => (F m : ℂ) := by
    have e := Fsum fun _ => 1
    simp only [mul_one] at e
    rw [IsSiteState]
    simp only [normF, e, hsum]
  have fluct : fluctuation N n (fun m => (F m : ℂ)) = u ^ 2 + v ^ 2 := by
    have e := add_sum_erase (range (N + 1)) (fun m => ‖(F m : ℂ)‖ ^ 2)
      (mem_range.2 (by omega : n < N + 1))
    rw [state, ← fluctuation, normF, Fn] at e
    linear_combination e - hsum
  have alpha : orderParameter N (fun m => (F m : ℂ))
      = ((y * (√(n + 1) * u + √n * v) : ℝ) : ℂ) := by
    have e : ∀ m : ℕ, √(m + 1) * F m * F (m + 1)
        = (if m = n then √(n + 1) * y * u else 0)
          + (if m + 1 = n then √n * v * y else 0) := by
      intro m
      by_cases h1 : m = n
      · rw [h1, Fn, Fu, ite_eq_left rfl, ite_eq_right (by omega), add_zero]
      by_cases h2 : m + 1 = n
      · have e : F m = v := by
          simp only [hF, ite_eq_right h1, ite_eq_right (by omega : ¬m = n + 1), ite_eq_left h2]
        have r : √((m : ℝ) + 1) = √n := by
          rw [← h2, Nat.cast_add_one]
        rw [e, r, h2, Fn, ite_eq_right h1, ite_eq_left rfl, zero_add]
      rw [ite_eq_right h1, ite_eq_right h2, add_zero]
      by_cases h3 : m = n + 1
      · have e : F (m + 1) = 0 := by
          simp only [hF, ite_eq_right (by omega : ¬m + 1 = n),
            ite_eq_right (by omega : ¬m + 1 = n + 1), ite_eq_right (by omega : ¬m + 1 + 1 = n)]
        rw [e, mul_zero]
      · have e : F m = 0 := by simp only [hF, ite_eq_right h1, ite_eq_right h3, ite_eq_right h2]
        rw [e, mul_zero, zero_mul]
    have s2 : ∑ m ∈ range N, (if m + 1 = n then √n * v * y else 0) = √n * v * y := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · simp [h0]
      · have r : ∀ m, (m + 1 = n) = (m = n - 1) := fun m => propext (by omega)
        simp only [r, sum_ite_eq', mem_range]
        rw [ite_eq_left (by omega : n - 1 < N)]
    have total : ∑ m ∈ range N, √(m + 1) * F m * F (m + 1)
        = y * (√(n + 1) * u + √n * v) := by
      simp only [e, sum_add_distrib, s2, sum_ite_eq', mem_range, ite_eq_left hN]
      ring
    rw [← total, orderParameter]
    push_cast
    exact sum_congr rfl fun m _ => by rw [conj_ofReal]
  refine ⟨_, state, fluct, ?_⟩
  have gapu : onSiteEnergy U μ (n + 1) = onSiteEnergy U μ n + (U * n - μ) := by
    unfold onSiteEnergy
    push_cast
    ring
  have gapd : v ^ 2 * onSiteEnergy U μ (n - 1)
      = v ^ 2 * (onSiteEnergy U μ n + (μ - U * (n - 1))) := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [hv h0]
      ring
    · obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      congr 1
      unfold onSiteEnergy
      rw [hk, Nat.add_sub_cancel]
      push_cast
      ring
  rw [gutzwillerEnergy, alpha, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [normF]
  rw [Fsum, gapd, gapu]
  linear_combination onSiteEnergy U μ n * hsum

/-- **Outside the lobe the Mott state is not a local minimum**: if `zJ c > 1`, there are
normalized states as close to it as one likes with a lower energy. -/
theorem mott_not_isLocalMin (hp : μ < U * n) (hm : U * (n - 1) < μ)
    (h : 1 < t * lobe U μ n) (hN : n < N) {η : ℝ} (hη : 0 < η) :
    ∃ f : ℕ → ℂ, IsSiteState N f ∧ fluctuation N n f < η ∧ fluctuation N n f ≠ 0 ∧
      gutzwillerEnergy U μ t N f < onSiteEnergy U μ n := by
  set p := U * n - μ with hpdef
  set q := μ - U * (n - 1) with hqdef
  have p0 : 0 < p := sub_pos.2 hp
  have q0 : 0 < q := sub_pos.2 hm
  set c := lobe U μ n with hc
  have c0 : 0 ≤ c := by
    rw [hc, lobe]
    positivity
  have tc : 0 < t * c := lt_trans one_pos h
  have t0 : 0 < t := pos_of_mul_pos_left tc c0
  have c1 : 0 < c := pos_of_mul_pos_right tc t0.le
  set a := √(n + 1) / p with ha
  set b := √n / q with hb
  set d := a ^ 2 + b ^ 2 with hd
  have d0 : 0 < d := by
    have : 0 < a := div_pos (Real.sqrt_pos.2 (by positivity)) p0
    positivity
  -- a small enough step
  obtain ⟨x, x0, x1, x2, x3⟩ : ∃ x > 0, x ^ 2 * d < η ∧ x ^ 2 * d < 1 ∧
      x ^ 2 * d < (t * c - 1) / (t * c) := by
    set m := min (min η 1) ((t * c - 1) / (t * c)) with hmdef
    have m0 : 0 < m := lt_min (lt_min hη one_pos) (div_pos (by linarith) tc)
    have e : √(m / (2 * d)) ^ 2 * d = m / 2 := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    have lt : √(m / (2 * d)) ^ 2 * d < m := by
      rw [e]
      linarith
    exact ⟨_, Real.sqrt_pos.2 (by positivity),
      lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
      lt.trans_le (min_le_right _ _)⟩
  set y := √(1 - x ^ 2 * d) with hy
  have y2 : y ^ 2 = 1 - x ^ 2 * d := Real.sq_sqrt (by linarith)
  obtain ⟨f, state, fluct, energy⟩ := exists_threeLevel_state (U := U) (μ := μ) (t := t)
    (y := y) (u := x * a) (v := x * b) hN (fun h0 => by simp [hb, h0])
    (by rw [y2, hd]; ring)
  have fluct' : fluctuation N n f = x ^ 2 * d := by
    rw [fluct, hd]
    ring
  refine ⟨f, state, fluct' ▸ x1, fluct' ▸ (mul_pos (pow_pos x0 2) d0).ne', ?_⟩
  have quad : p * a ^ 2 + q * b ^ 2 = c := by
    rw [ha, hb, div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hc,
      lobe, ← hpdef, ← hqdef]
    field_simp
  have lin : √(n + 1) * a + √n * b = c := by
    rw [ha, hb, mul_div_assoc', mul_div_assoc', Real.mul_self_sqrt (by positivity),
      Real.mul_self_sqrt (by positivity)]
    rfl
  have value : gutzwillerEnergy U μ t N f - onSiteEnergy U μ n
      = x ^ 2 * c * (1 - t * c * y ^ 2) := by
    rw [energy, ← hpdef, ← hqdef,
      show √(n + 1) * (x * a) + √n * (x * b) = x * c by rw [← lin]; ring]
    linear_combination x ^ 2 * quad
  have neg : 1 - t * c * y ^ 2 < 0 := by
    rw [y2]
    rw [lt_div_iff₀ tc] at x3
    linear_combination x3
  have := mul_neg_of_pos_of_neg (mul_pos (pow_pos x0 2) c1) neg
  linarith

/-- **The tip of the lobe**: there is a chemical potential with `zJ c < 1` in the interval of the
`n`-th lobe exactly if `U/(zJ) > (√(n+1) + √n)²`. -/
theorem exists_lobe_lt_one_iff (ht : 0 < t) :
    (∃ μ, μ < U * n ∧ U * (n - 1) < μ ∧ t * lobe U μ n < 1)
      ↔ (√(n + 1) + √n) ^ 2 < U / t := by
  set a := √((n : ℝ) + 1) with ha
  set b := √(n : ℝ) with hb
  have a0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have b0 : 0 ≤ b := Real.sqrt_nonneg _
  have a2 : a ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  have b2 : b ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  rw [lt_div_iff₀ ht, mul_comm ((a + b) ^ 2) t]
  constructor
  · rintro ⟨μ, hp, hm, h⟩
    have hU : 0 < U := by linarith
    have p0 : 0 < U * n - μ := sub_pos.2 hp
    have q0 : 0 < μ - U * (n - 1) := sub_pos.2 hm
    have cs := sq_sqrt_mul_add_le (a := (n : ℝ) + 1) (b := n) p0 q0 (by positivity)
      (Nat.cast_nonneg n) (a / (U * n - μ)) (b / (μ - U * (n - 1)))
    have e1 : a * (a / (U * n - μ)) + b * (b / (μ - U * (n - 1))) = lobe U μ n := by
      rw [mul_div_assoc', mul_div_assoc', ← sq, ← sq, a2, b2, lobe]
    have e2 : (U * n - μ) * (a / (U * n - μ)) ^ 2
        + (μ - U * (n - 1)) * (b / (μ - U * (n - 1))) ^ 2 = lobe U μ n := by
      rw [lobe, ← a2, ← b2]
      field_simp
    rw [← ha, ← hb, e1, e2, show ((n : ℝ) + 1) / (U * n - μ) + n / (μ - U * (n - 1))
      = lobe U μ n from rfl, ← sq] at cs
    -- `(a + b)² ≤ U c`
    have ab := sq_sqrt_mul_add_le (a := (n : ℝ) + 1) (b := n) p0 q0 (by positivity)
      (Nat.cast_nonneg n) 1 1
    rw [← ha, ← hb, show ((n : ℝ) + 1) / (U * n - μ) + n / (μ - U * (n - 1))
      = lobe U μ n from rfl] at ab
    have eU : (U * n - μ) * 1 ^ 2 + (μ - U * (n - 1)) * 1 ^ 2 = U := by ring
    rw [eU, mul_one, mul_one] at ab
    have h1 := mul_le_mul_of_nonneg_left ab ht.le
    have h2 := mul_lt_mul_of_pos_right h hU
    linear_combination h1 + h2
  · intro h
    have s0 : 0 < a + b := by linarith
    have hU : 0 < U := by
      have : t * (a + b) ^ 2 < U := h
      exact lt_trans (mul_pos ht (pow_pos s0 2)) this
    have U0 := hU.ne'
    -- the best chemical potential divides the interval in the ratio `√(n+1) : √n`
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have a1 : a = 1 := by
        rw [ha, h0]
        simp
      have b1 : b = 0 := by
        rw [hb, h0]
        simp
      rw [a1, b1, add_zero, one_pow, mul_one] at h
      set d := (U - t) / 2 with hd
      refine ⟨-(U - d), ?_, ?_, ?_⟩
      · rw [h0]
        push_cast
        linarith
      · rw [h0]
        push_cast
        linarith
      · have e : lobe U (-(U - d)) n = 1 / (U - d) := by
          rw [lobe, h0]
          push_cast
          ring
        rw [e, mul_one_div, div_lt_one (by linarith)]
        linarith
    · have bpos : 0 < b := Real.sqrt_pos.2 (by exact_mod_cast h0)
      set p := U * a / (a + b) with hp
      set q := U * b / (a + b) with hq
      have p0 : 0 < p := by positivity
      have q0 : 0 < q := by positivity
      have pq : p + q = U := by
        rw [hp, hq]
        field_simp
      refine ⟨U * n - p, by linarith, by linarith, ?_⟩
      have e : lobe U (U * n - p) n = (a + b) ^ 2 / U := by
        have e1 : U * n - (U * n - p) = p := by ring
        have e2 : U * n - p - U * (n - 1) = q := by linear_combination -pq
        rw [lobe, e1, e2, ← a2, ← b2, hp, hq]
        have := a0.ne'
        have := bpos.ne'
        field_simp
      rw [e, mul_div_assoc', div_lt_one hU]
      exact h

/-- `(√(n+1) + √n)² = 2n + 1 + 2√(n(n+1))`. -/
theorem sq_sqrt_add_sqrt (n : ℕ) :
    (√((n : ℝ) + 1) + √n) ^ 2 = 2 * n + 1 + 2 * √(n * (n + 1)) := by
  rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg n),
    Real.sqrt_mul (Nat.cast_nonneg n)]
  ring

/-- For `n = 1` the tip lies at `U/(zJ) = 3 + 2√2`, between `5.82` and `5.83`. -/
theorem lobe_tip_one :
    (√((1 : ℕ) + 1 : ℝ) + √(1 : ℕ)) ^ 2 ∈ Set.Ioo (5.82 : ℝ) 5.83 := by
  have h : (√((1 : ℕ) + 1 : ℝ) + √(1 : ℕ)) ^ 2 = 3 + 2 * √2 := by
    rw [sq_sqrt_add_sqrt]
    norm_num
  have l : 1.41 < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have u : √2 < 1.415 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [h]
  constructor <;> linarith

end PhysicsMath.CondensedMatter.OpticalLattices

module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PhysicsMath.Mathematics.AiryOscillation

/-!
# The zeros of the function of Airy

All real zeros of `Ai` are negative. For every `n ≥ 1` there is exactly one zero `-aₙ` with
`|ζₙ - (n - ¼) π| < π/4`, where `ζₙ = (2/3) aₙ^{3/2}`; these are all zeros, and
`ζₙ - (n - ¼) π → 0`. No physical assumption is used.

## Main definitions
- `airyZero n`: the number `aₙ`, for `n ≥ 1`

## Main results
- `airy_neg_pos_of_pow_le`: no zero with `ζ ≤ 1/2`
- `existsUnique_airy_zero`, `airy_eq_zero_iff`: the zeros
- `airyZero_strictMono`, `tendsto_airyZeta_airyZero`
- `airyZero_one_mem`: `2.27 < a₁ < 2.37`

## References
- F. W. J. Olver, *Error bounds for the Liouville–Green (or WKB) approximation*, Proc. Camb. Phil.
  Soc. **57**, 790 (1961)
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace PhysicsMath.Mathematics

/-- `Ai (-t) > 0` for `0 ≤ t ≤ x` with `x^{3/2} ≤ 3/4`, by comparison with a cosine. -/
theorem airy_neg_pos_of_pow_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ^ 3 ≤ (3 / 4) ^ 2) :
    0 < airy (-x) := by
  set k := √x with hk
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hk2 : k ^ 2 = x := Real.sq_sqrt hx
  have hkx : k * x ≤ 3 / 4 := by
    refine (pow_le_pow_iff_left₀ (mul_nonneg hk0 hx) (by norm_num) two_ne_zero).1 ?_
    have e : (k * x) ^ 2 = x ^ 3 := by rw [mul_pow, hk2]; ring
    rwa [e]
  set u : ℝ → ℝ := fun t => airy (-t) with hu
  set v : ℝ → ℝ := fun t => -airy' (-t) with hv
  have du : ∀ t, HasDerivAt u (v t) t := fun t => by
    simpa [u, v, Function.comp_def] using (hasDerivAt_airy (-t)).comp t (hasDerivAt_neg t)
  have dv : ∀ t, HasDerivAt v (-(t * u t)) t := fun t => by
    have h := ((hasDerivAt_airy' (-t)).comp t (hasDerivAt_neg t)).fun_neg
    refine h.congr_deriv ?_
    simp only [u]
    ring
  have uc : Continuous u := continuous_iff_continuousAt.2 fun t => (du t).continuousAt
  have u0 : 0 < u 0 := by
    simpa [u] using airy_pos le_rfl
  have v0 : 0 < v 0 := by
    simpa [v] using neg_pos.2 (airy'_neg le_rfl)
  by_contra hcon
  -- the first zero
  set Z := Icc 0 x ∩ u ⁻¹' {0} with hZ
  have Zne : Z.Nonempty := by
    obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' hx uc.continuousOn
      ⟨not_lt.1 hcon, u0.le⟩
    exact ⟨t, ht, h0⟩
  have Zc : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage uc)
  obtain ⟨s, hs⟩ := Zc.exists_isLeast Zne
  obtain ⟨⟨hs0, hsx⟩, us⟩ := hs.1
  have us' : u s = 0 := us
  have upos : ∀ t ∈ Ico 0 s, 0 < u t := fun t ht => by
    by_contra h
    obtain ⟨r, hr, h0⟩ := intermediate_value_Icc' ht.1 uc.continuousOn ⟨not_lt.1 h, u0.le⟩
    have rs : r < s := hr.2.trans_lt ht.2
    exact absurd (hs.2 ⟨⟨hr.1, rs.le.trans hsx⟩, h0⟩) (not_le.2 rs)
  have cpos : ∀ t ∈ Icc 0 s, 0 < Real.cos (k * t) := fun t ht => by
    have h1 : k * t ≤ 3 / 4 := (mul_le_mul_of_nonneg_left (ht.2.trans hsx) hk0).trans hkx
    have h2 : 0 ≤ k * t := mul_nonneg hk0 ht.1
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  set W : ℝ → ℝ := fun t => v t * Real.cos (k * t) + u t * (Real.sin (k * t) * k) with hW
  have dk : ∀ t : ℝ, HasDerivAt (fun t => k * t) k t := fun t => by
    simpa using (hasDerivAt_id t).const_mul k
  have dW : ∀ t, HasDerivAt W ((x - t) * u t * Real.cos (k * t)) t := fun t => by
    refine (((dv t).mul (dk t).cos).add ((du t).mul ((dk t).sin.mul_const k))).congr_deriv ?_
    rw [← hk2]
    ring
  have Wmono : MonotoneOn W (Icc 0 s) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (dW t).continuousAt.continuousWithinAt)
      (fun t _ => (dW t).hasDerivWithinAt) fun t ht => by
        rw [interior_Icc] at ht
        exact mul_nonneg (mul_nonneg (sub_nonneg.2 (ht.2.le.trans hsx))
          (upos t ⟨ht.1.le, ht.2⟩).le) (cpos t ⟨ht.1.le, ht.2.le⟩).le
  have Wpos : ∀ t ∈ Icc 0 s, 0 < W t := fun t ht => by
    have h := Wmono ⟨le_rfl, hs0⟩ ht ht.1
    have e : W 0 = v 0 := by simp [W]
    exact v0.trans_le (e ▸ h)
  have dq : ∀ t ∈ Icc 0 s, HasDerivAt (fun t => u t / Real.cos (k * t))
      (W t / Real.cos (k * t) ^ 2) t := fun t ht => by
    refine ((du t).div (dk t).cos (cpos t ht).ne').congr_deriv ?_
    simp only [W]
    ring
  have qmono : MonotoneOn (fun t => u t / Real.cos (k * t)) (Icc 0 s) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (dq t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dq t (interior_subset ht)).hasDerivWithinAt) fun t ht =>
        div_nonneg (Wpos t (interior_subset ht)).le (sq_nonneg _)
  have h := qmono ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
  simp only [us', zero_div, mul_zero, Real.cos_zero, div_one] at h
  exact absurd u0 (not_lt.2 h)

theorem airyZeta_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ airyZeta x :=
  mul_nonneg (by norm_num) (Real.rpow_nonneg hx _)

theorem airyZeta_strictMonoOn : StrictMonoOn airyZeta (Ici 0) := fun _ ha _ _ hab =>
  mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha hab (by norm_num)) (by norm_num)

theorem continuous_airyZeta : Continuous airyZeta :=
  continuous_const.mul (Real.continuous_rpow_const (by norm_num))

/-- `ζ² = (4/9) x³`. -/
theorem airyZeta_sq {x : ℝ} (hx : 0 ≤ x) : airyZeta x ^ 2 = 4 / 9 * x ^ 3 := by
  have e : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast x 3]
    norm_num
  rw [airyZeta, mul_pow, e]
  ring

/-- Every `ζ ≥ 0` is the value at some `x ≥ 0`. -/
theorem exists_airyZeta_eq {z : ℝ} (hz : 0 ≤ z) : ∃ x, 0 ≤ x ∧ airyZeta x = z := by
  have h : 0 ≤ 3 / 2 * z := by positivity
  refine ⟨(3 / 2 * z) ^ (2 / 3 : ℝ), Real.rpow_nonneg h _, ?_⟩
  rw [airyZeta, ← Real.rpow_mul h]
  norm_num
  ring

private theorem half_lt_airyZeta {a : ℝ} (ha : 0 < a) (h0 : airy (-a) = 0) :
    1 / 2 < airyZeta a := by
  by_contra h
  have h1 := pow_le_pow_left₀ (airyZeta_nonneg ha.le) (not_lt.1 h) 2
  rw [airyZeta_sq ha.le] at h1
  exact (airy_neg_pos_of_pow_le ha.le (by linarith)).ne' h0

/-- The error bound in the form `5/(36 c - 5)` for `ζ ≥ c`. -/
private theorem exp_error_le {a c : ℝ} (hc : 1 / 2 ≤ c) (h : c ≤ airyZeta a) :
    Real.exp (5 / (36 * airyZeta a)) - 1 ≤ 5 / (36 * c - 5) := by
  have h1 : 0 < 36 * c - 5 := by linarith
  have h2 : 0 < airyZeta a := lt_of_lt_of_le (by linarith) h
  have h3 : 5 / (36 * airyZeta a) ≤ 5 / (36 * c) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have h4 : 5 / (36 * c) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h5 := Real.exp_bound_div_one_sub_of_interval
    (show 0 ≤ 5 / (36 * c) by positivity) h4
  have e : 1 / (1 - 5 / (36 * c)) - 1 = 5 / (36 * c - 5) := by
    have : (36 : ℝ) * c ≠ 0 := by positivity
    rw [one_sub_div this, one_div_div, div_sub_one h1.ne']
    ring
  linarith [Real.exp_le_exp.2 h3]

private theorem abs_cos_le_of_zero {a : ℝ} (ha : 0 < a) (h0 : airy (-a) = 0) :
    |Real.cos (airyZeta a - π / 4)| ≤ Real.exp (5 / (36 * airyZeta a)) - 1 := by
  have h := (abs_airy_neg_sub_le ha).1
  rwa [h0, mul_zero, zero_sub, abs_neg] at h

private theorem seven_tenths_lt : (7 / 10 : ℝ) < √2 / 2 := by
  have h : (7 / 5 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- The interval of `ζ` in which the `n`-th zero lies. -/
private theorem cos_sin_at {a : ℝ} {n : ℕ} (h : |airyZeta a - (n - 1 / 4) * π| ≤ π / 4) :
    √2 / 2 ≤ |Real.sin (airyZeta a - π / 4)| := by
  set β := n * π - (airyZeta a - π / 4) with hβ
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have e : airyZeta a - π / 4 = n * π - β := by rw [hβ]; ring
  have key : √2 / 2 ≤ Real.sin β := by
    have hd : |β - π / 2| ≤ π / 4 := by
      rw [abs_le, hβ]
      constructor <;> linarith
    have h3 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (β - π / 2))
      (by linarith [Real.pi_pos]) hd
    rwa [Real.cos_pi_div_four, Real.cos_abs, Real.cos_sub_pi_div_two] at h3
  rw [e, Real.sin_nat_mul_pi_sub, abs_neg, abs_mul, abs_neg_one_pow, one_mul]
  exact key.trans (le_abs_self _)

private theorem half_lt_of_mem {a : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (h : |airyZeta a - (n - 1 / 4) * π| ≤ π / 4) : π / 2 ≤ airyZeta a := by
  have h1 := (abs_le.1 h).1
  have : (1 : ℝ) * π ≤ n * π :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) Real.pi_pos.le
  linarith

/-- **For every `n ≥ 1` there is exactly one zero `-a` with `|ζ(a) - (n - ¼) π| < π/4`.** -/
theorem existsUnique_airy_zero {n : ℕ} (hn : 1 ≤ n) :
    ∃! a, 0 < a ∧ airy (-a) = 0 ∧ |airyZeta a - (n - 1 / 4) * π| < π / 4 := by
  have hπ := Real.pi_gt_three
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnπ : (1 : ℝ) * π ≤ n * π := mul_le_mul_of_nonneg_right hn' Real.pi_pos.le
  obtain ⟨t₁, t10, z1⟩ := exists_airyZeta_eq (z := (n - 1 / 2) * π) (by
    exact mul_nonneg (by linarith) Real.pi_pos.le)
  obtain ⟨t₂, t20, z2⟩ := exists_airyZeta_eq (z := n * π) (by positivity)
  have t12 : t₁ < t₂ := by
    refine (airyZeta_strictMonoOn.lt_iff_lt t10 t20).1 ?_
    rw [z1, z2]
    linarith
  have pos : ∀ t, airyZeta t = (n - 1 / 2) * π ∨ airyZeta t = n * π → 0 ≤ t → 0 < t := by
    intro t ht t0
    refine lt_of_le_of_ne t0 fun e => ?_
    rw [← e, airyZeta, Real.zero_rpow (by norm_num), mul_zero] at ht
    rcases ht with h | h <;> linarith
  have t1pos := pos t₁ (Or.inl z1) t10
  have t2pos := pos t₂ (Or.inr z2) t20
  -- the sign at the two ends
  have sign : ∀ t, 0 < t → 1 / 2 ≤ airyZeta t → ∀ σ : ℝ, |σ| = 1 →
      σ * Real.cos (airyZeta t - π / 4) = √2 / 2 → 0 < σ * airy (-t) := by
    intro t t0 ht σ hσ hc
    have h := (abs_airy_neg_sub_le t0).1
    have e := h.trans (exp_error_le le_rfl ht)
    have h' : |σ * (√π * t ^ (1 / 4 : ℝ) * airy (-t)) - √2 / 2| ≤ 5 / (36 * (1 / 2) - 5) := by
      rw [← hc, ← mul_sub, abs_mul, hσ, one_mul]
      exact e
    have h2 := (abs_le.1 h').1
    have h3 := seven_tenths_lt
    have h4 : 0 < σ * (√π * t ^ (1 / 4 : ℝ) * airy (-t)) := by
      norm_num at h2
      linarith
    have h5 : 0 < √π * t ^ (1 / 4 : ℝ) :=
      mul_pos (Real.sqrt_pos.2 Real.pi_pos) (Real.rpow_pos_of_pos t0 _)
    refine pos_of_mul_pos_right (a := √π * t ^ (1 / 4 : ℝ)) ?_ h5.le
    linarith [show σ * (√π * t ^ (1 / 4 : ℝ) * airy (-t))
      = √π * t ^ (1 / 4 : ℝ) * (σ * airy (-t)) by ring]
  set σ : ℝ := (-1) ^ n with hσ
  have hσ1 : |σ| = 1 := abs_neg_one_pow n
  have hσ2 : σ * σ = 1 := by
    rw [hσ, ← mul_pow]
    norm_num
  have s1 : 0 < -σ * airy (-t₁) := by
    refine sign t₁ t1pos (by rw [z1]; linarith) (-σ) (by rw [abs_neg, hσ1]) ?_
    have e : airyZeta t₁ - π / 4 = n * π - 3 * (π / 4) := by rw [z1]; ring
    have c : Real.cos (3 * (π / 4)) = -(√2 / 2) := by
      have e3 : 3 * (π / 4) = π - π / 4 := by ring
      rw [e3, Real.cos_pi_sub, Real.cos_pi_div_four]
    rw [e, Real.cos_nat_mul_pi_sub, c, ← hσ]
    linear_combination (√2 / 2) * hσ2
  have s2 : 0 < σ * airy (-t₂) := by
    refine sign t₂ t2pos (by rw [z2]; linarith) σ hσ1 ?_
    have e : airyZeta t₂ - π / 4 = n * π - π / 4 := by rw [z2]
    rw [e, Real.cos_nat_mul_pi_sub, Real.cos_pi_div_four, ← hσ, ← mul_assoc, hσ2, one_mul]
  have cont : Continuous fun t => σ * airy (-t) :=
    continuous_const.mul (continuous_airy.comp continuous_neg)
  obtain ⟨a, ha, h0⟩ := intermediate_value_Ioo t12.le cont.continuousOn
    (show (0 : ℝ) ∈ Ioo (σ * airy (-t₁)) (σ * airy (-t₂)) from
      ⟨by linarith, s2⟩)
  have a0 : 0 < a := t1pos.trans ha.1
  have h0' : airy (-a) = 0 := by
    have : σ ≠ 0 := fun h => by rw [h, abs_zero] at hσ1; exact zero_ne_one hσ1
    exact (mul_eq_zero.1 h0).resolve_left this
  have mem : |airyZeta a - (n - 1 / 4) * π| < π / 4 := by
    have l := airyZeta_strictMonoOn t10 a0.le ha.1
    have r := airyZeta_strictMonoOn a0.le t20 ha.2
    rw [z1] at l
    rw [z2] at r
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨a, ⟨a0, h0', mem⟩, fun b ⟨b0, hb, memb⟩ => ?_⟩
  -- uniqueness: between two zeros the derivative of `t^{1/4} Ai (-t)` vanishes
  by_contra hne
  have no : ∀ x y, 0 < x → x < y → airy (-x) = 0 → airy (-y) = 0 →
      |airyZeta x - (n - 1 / 4) * π| < π / 4 → |airyZeta y - (n - 1 / 4) * π| < π / 4 →
      False := by
    intro x y x0 xy hx hy mx my
    set f : ℝ → ℝ := fun t => t ^ (1 / 4 : ℝ) * airy (-t) with hf
    have df : ∀ t, 0 < t → HasDerivAt f (1 / 4 * t ^ (1 / 4 - 1 : ℝ) * airy (-t)
        + t ^ (1 / 4 : ℝ) * -airy' (-t)) t := fun t t0 => by
      have d := (hasDerivAt_airy (-t)).comp t (hasDerivAt_neg t)
      rw [mul_neg_one] at d
      exact (Real.hasDerivAt_rpow_const (Or.inl t0.ne')).mul d
    obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_zero (f := f) xy
      (fun t ht => (df t (x0.trans_le ht.1)).continuousAt.continuousWithinAt)
      (by simp only [f, hx, hy, mul_zero]) (fun t ht => df t (x0.trans ht.1))
    have c0 : 0 < c := x0.trans hc.1
    have mc : |airyZeta c - (n - 1 / 4) * π| ≤ π / 4 := by
      have l := airyZeta_strictMonoOn x0.le c0.le hc.1
      have r := airyZeta_strictMonoOn c0.le (x0.trans xy).le hc.2
      have h1 := (abs_lt.1 mx).1
      have h2 := (abs_lt.1 my).2
      rw [abs_le]
      constructor <;> linarith
    have b2 := (abs_airy_neg_sub_le c0).2
    have z : (c ^ (1 / 4 : ℝ))⁻¹ * airy' (-c) - (c ^ (1 / 4 : ℝ))⁻¹ / (4 * c) * airy (-c)
        = 0 := by
      have q0 : 0 < c ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos c0 _
      have e : c ^ (1 / 4 - 1 : ℝ) = c ^ (1 / 4 : ℝ) / c := by
        rw [Real.rpow_sub c0, Real.rpow_one]
      rw [e] at h
      have key : (c ^ (1 / 4 : ℝ))⁻¹ * airy' (-c)
          - (c ^ (1 / 4 : ℝ))⁻¹ / (4 * c) * airy (-c)
          = -(1 / 4 * (c ^ (1 / 4 : ℝ) / c) * airy (-c) + c ^ (1 / 4 : ℝ) * -airy' (-c))
            / (c ^ (1 / 4 : ℝ)) ^ 2 := by
        field_simp
        ring
      rw [key, h, neg_zero, zero_div]
    rw [z, mul_zero, zero_sub, abs_neg] at b2
    have e := b2.trans (exp_error_le le_rfl (le_trans (by linarith)
      (half_lt_of_mem hn mc)))
    have s := cos_sin_at mc
    have h3 := seven_tenths_lt
    norm_num at e
    linarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact no b a b0 h hb h0' memb mem
  · exact no a b a0 h h0' hb mem memb

/-- The number `aₙ`, for `n ≥ 1`: `Ai (-aₙ) = 0`. -/
noncomputable def airyZero (n : ℕ) : ℝ :=
  Classical.epsilon fun a => 0 < a ∧ airy (-a) = 0 ∧ |airyZeta a - (n - 1 / 4) * π| < π / 4

theorem airyZero_spec {n : ℕ} (hn : 1 ≤ n) :
    0 < airyZero n ∧ airy (-airyZero n) = 0 ∧
      |airyZeta (airyZero n) - (n - 1 / 4) * π| < π / 4 :=
  Classical.epsilon_spec (existsUnique_airy_zero hn).exists

theorem airyZero_pos {n : ℕ} (hn : 1 ≤ n) : 0 < airyZero n := (airyZero_spec hn).1

theorem airy_neg_airyZero {n : ℕ} (hn : 1 ≤ n) : airy (-airyZero n) = 0 := (airyZero_spec hn).2.1

theorem airyZero_lt_airyZero {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) : airyZero m < airyZero n := by
  have hn : 1 ≤ n := hm.trans hmn.le
  refine (airyZeta_strictMonoOn.lt_iff_lt (airyZero_pos hm).le (airyZero_pos hn).le).1 ?_
  have h1 := (abs_lt.1 (airyZero_spec hm).2.2).2
  have h2 := (abs_lt.1 (airyZero_spec hn).2.2).1
  have : ((m : ℝ) + 1) * π ≤ n * π :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) Real.pi_pos.le
  linarith [Real.pi_pos]

theorem airyZero_strictMono : StrictMono fun n => airyZero (n + 1) := fun m _ h =>
  airyZero_lt_airyZero (Nat.le_add_left 1 m) (Nat.add_lt_add_right h 1)

/-- **These are all zeros**: `Ai x = 0` exactly for `x = -aₙ`, `n ≥ 1`. -/
theorem airy_eq_zero_iff (x : ℝ) : airy x = 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ x = -airyZero n := by
  constructor
  swap
  · rintro ⟨n, hn, rfl⟩
    exact airy_neg_airyZero hn
  intro h
  have x0 : x < 0 := by
    by_contra hx
    exact (airy_pos (not_lt.1 hx)).ne' h
  set a := -x with ha
  have a0 : 0 < a := neg_pos.2 x0
  have h0 : airy (-a) = 0 := by rwa [ha, neg_neg]
  have z := half_lt_airyZeta a0 h0
  have c := (abs_cos_le_of_zero a0 h0).trans (exp_error_le le_rfl z.le)
  norm_num at c
  have hπ := Real.pi_pos
  set k := ⌊airyZeta a / π⌋₊ with hk
  have k1 : (k : ℝ) * π ≤ airyZeta a := by
    have := Nat.floor_le (div_nonneg (airyZeta_nonneg a0.le) hπ.le)
    exact (le_div_iff₀ hπ).1 this
  have k2 : airyZeta a < (k + 1) * π := (div_lt_iff₀ hπ).1 (Nat.lt_floor_add_one _)
  have large : π / 2 < airyZeta a - k * π := by
    by_contra hcon
    set β := airyZeta a - k * π - π / 4 with hβ
    have hd : |β| ≤ π / 4 := by
      rw [abs_le]
      constructor <;> linarith
    have h3 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg β) (by linarith) hd
    rw [Real.cos_pi_div_four, Real.cos_abs] at h3
    have e : airyZeta a - π / 4 = β + k * π := by rw [hβ]; ring
    rw [e, Real.cos_add_nat_mul_pi, abs_mul, abs_neg_one_pow, one_mul] at c
    have := seven_tenths_lt
    linarith [le_abs_self (Real.cos β)]
  refine ⟨k + 1, Nat.le_add_left 1 k, ?_⟩
  have mem : |airyZeta a - (((k + 1 : ℕ) : ℝ) - 1 / 4) * π| < π / 4 := by
    rw [abs_lt]
    push_cast
    constructor <;> linarith
  have := (existsUnique_airy_zero (Nat.le_add_left 1 k)).unique ⟨a0, h0, mem⟩
    (airyZero_spec (Nat.le_add_left 1 k))
  rw [← this, ha, neg_neg]

/-- **`ζₙ - (n - ¼) π → 0`.** -/
theorem tendsto_airyZeta_airyZero :
    Tendsto (fun n : ℕ => airyZeta (airyZero n) - (n - 1 / 4) * π) atTop (𝓝 0) := by
  set δ := fun n : ℕ => airyZeta (airyZero n) - (n - 1 / 4) * π with hδ
  have hπ := Real.pi_pos
  have zlim : Tendsto (fun n : ℕ => airyZeta (airyZero n)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Tendsto.atTop_add (tendsto_natCast_atTop_atTop.atTop_mul_const hπ)
        (tendsto_const_nhds (x := -(π / 2))))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have := (abs_lt.1 (airyZero_spec hn).2.2).1
    linarith
  have err : Tendsto (fun n : ℕ => Real.exp (5 / (36 * airyZeta (airyZero n))) - 1)
      atTop (𝓝 0) := by
    have h : Tendsto (fun z : ℝ => Real.exp (5 / (36 * z)) - 1) atTop (𝓝 (Real.exp 0 - 1)) :=
      ((tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))).rexp).sub_const 1
    rw [Real.exp_zero, sub_self] at h
    exact h.comp zlim
  have s : Tendsto (fun n => Real.sin (δ n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ err
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h := abs_cos_le_of_zero (airyZero_pos hn) (airy_neg_airyZero hn)
    have e : δ n = (airyZeta (airyZero n) - π / 4 + π / 2) - n * π := by
      simp only [hδ]
      ring
    rwa [Real.norm_eq_abs, e, Real.sin_sub_nat_mul_pi, abs_mul, abs_neg_one_pow, one_mul,
      Real.sin_add_pi_div_two]
  have a := (Real.continuous_arcsin.tendsto 0).comp s
  rw [Real.arcsin_zero] at a
  refine a.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := abs_lt.1 (airyZero_spec hn).2.2
  exact Real.arcsin_sin (show -(π / 2) ≤ δ n by simp only [hδ]; linarith [h.1])
    (show δ n ≤ π / 2 by simp only [hδ]; linarith [h.2])

/-- **The first zero**: `2.27 < a₁ < 2.37` (the value is `2.33811…`). -/
theorem airyZero_one_mem : airyZero 1 ∈ Ioo (227 / 100 : ℝ) (237 / 100) := by
  obtain ⟨a0, h0, mem⟩ := airyZero_spec le_rfl
  set a := airyZero 1
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  set δ := airyZeta a - ((1 : ℕ) - 1 / 4) * π with hδ
  rw [Nat.cast_one] at hδ
  have hs : |Real.sin δ| = |Real.cos (airyZeta a - π / 4)| := by
    have e : δ = (airyZeta a - π / 4) - π / 2 := by
      rw [hδ]
      ring
    rw [e, Real.sin_sub_pi_div_two, abs_neg]
  have jordan : 2 / π * |δ| ≤ |Real.sin δ| :=
    Real.mul_abs_le_abs_sin (mem.le.trans (by linarith))
  -- first step: `ζ > π/2`
  have z1 : 157 / 100 ≤ airyZeta a := by
    have := (abs_lt.1 mem).1
    linarith
  have c1 := (abs_cos_le_of_zero a0 h0).trans (exp_error_le (by norm_num) z1)
  rw [← hs] at c1
  have d1 : |δ| ≤ 16 / 100 := by
    have h := jordan.trans c1
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at h
    norm_num at h
    linarith
  -- second step
  have z2 : 219 / 100 ≤ airyZeta a := by
    have := (abs_le.1 d1).1
    linarith
  have c2 := (abs_cos_le_of_zero a0 h0).trans (exp_error_le (by norm_num) z2)
  rw [← hs] at c2
  have d2 : |δ| ≤ 69 / 1000 := by
    have cube : |δ| - |δ| ^ 3 / 6 ≤ |Real.sin δ| := by
      rcases eq_or_lt_of_le (abs_nonneg δ) with h | h
      · rw [← h]
        norm_num
      · have e : Real.sin |δ| ≤ |Real.sin δ| := by
          rcases abs_choice δ with e | e <;> rw [e]
          · exact le_abs_self _
          · rw [Real.sin_neg]
            exact neg_le_abs _
        exact (Real.sin_gt_sub_cube h).le.trans e
    have h3 : |δ| ^ 3 ≤ (16 / 100) ^ 2 * |δ| := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) d1 2) (abs_nonneg _)
    have h := cube.trans c2
    norm_num at h h3
    linarith
  obtain ⟨l, r⟩ := abs_le.1 d2
  have zl : 2287 / 1000 ≤ airyZeta a := by linarith
  have zr : airyZeta a ≤ 2426 / 1000 := by linarith
  have q := airyZeta_sq a0.le
  constructor
  · have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2287 / 1000) zl 2
    rw [q] at h
    exact (pow_lt_pow_iff_left₀ (by norm_num) a0.le three_ne_zero).1
      (lt_of_lt_of_le (by norm_num) (show (2287 / 1000 : ℝ) ^ 2 * (9 / 4) ≤ a ^ 3 by linarith))
  · have h := pow_le_pow_left₀ (airyZeta_nonneg a0.le) zr 2
    rw [q] at h
    exact (pow_lt_pow_iff_left₀ a0.le (by norm_num) three_ne_zero).1
      (lt_of_le_of_lt (show a ^ 3 ≤ (2426 / 1000 : ℝ) ^ 2 * (9 / 4) by linarith) (by norm_num))

end PhysicsMath.Mathematics

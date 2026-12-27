module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import PhysicsMath.CondensedMatter.ChernInsulators.HallConductance

/-!
# The Qi–Wu–Zhang model

The two-band model `d(k) = (sin k₁, sin k₂, m - cos k₁ - cos k₂)` on the square lattice. Its gap
closes exactly for `m ∈ {-2, 0, 2}`, and the Chern number of the lower band, with the convention
`C = (1 / 2πi) ∫∫ tr (P [∂₁P, ∂₂P])`, is

| `m` | `m < -2` | `-2 < m < 0` | `0 < m < 2` | `2 < m` |
|-----|----------|--------------|-------------|---------|
| `C` | `0`      | `-1`         | `1`         | `0`     |

For `|m| > 2` one Bloch state can be chosen smoothly on the whole torus. For `0 < m < 2` two are
needed: one on the square `|k_i| ≤ π/2`, one on its complement. By Stokes' theorem `C` is then the
winding number of `sin k₁ + i sin k₂` around the boundary of the square.

## Physical assumptions
Non-interacting electrons with two orbitals per site of a square lattice. The Hamiltonian is an
input.

## Main results
- `exists_gap_closing_iff`: the gap closes exactly for `m ∈ {-2, 0, 2}`
- `chernNumber_of_two_lt`, `chernNumber_of_lt_neg_two`: `C = 0` for `|m| > 2`
- `chernNumber_of_pos_of_lt_two`: `C = 1` for `0 < m < 2`
- `chernNumber_of_neg_two_lt_of_neg`: `C = -1` for `-2 < m < 0`
- `hallConductivity_of_pos_of_lt_two`: the Hall conductance `σ_yx` is `-e²/h` for `0 < m < 2`

## References
- X.-L. Qi, Y.-S. Wu, S.-C. Zhang, Phys. Rev. B **74**, 085308 (2006)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ChernInsulators.QiWuZhang

open Matrix Set Complex
open PhysicsMath.Mathematics
open scoped Real ComplexConjugate Topology

/-- `d(k) = (sin k₁, sin k₂, m - cos k₁ - cos k₂)`. -/
noncomputable def d (m : ℝ) (k : ℝ × ℝ) : Fin 3 → ℝ :=
  ![Real.sin k.1, Real.sin k.2, m - Real.cos k.1 - Real.cos k.2]

/-- `d(k) = 0` needs `sin k₁ = sin k₂ = 0` and `m = cos k₁ + cos k₂`. -/
theorem d_eq_zero_iff (m : ℝ) (k : ℝ × ℝ) :
    d m k = 0 ↔ Real.sin k.1 = 0 ∧ Real.sin k.2 = 0 ∧ m = Real.cos k.1 + Real.cos k.2 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [d] at h0 h1 h2
    exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i <;> simp [d, h0, h1, h2]

/-- **The gap closes exactly for `m ∈ {-2, 0, 2}`.** -/
theorem exists_gap_closing_iff (m : ℝ) : (∃ k, d m k = 0) ↔ m = -2 ∨ m = 0 ∨ m = 2 := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨h1, h2, h3⟩ := (d_eq_zero_iff m k).1 hk
    have hc : ∀ x, Real.sin x = 0 → Real.cos x = 1 ∨ Real.cos x = -1 := fun x hx => by
      have := Real.sin_sq_add_cos_sq x
      rw [hx] at this
      exact sq_eq_one_iff.1 (by linarith)
    rcases hc _ h1 with a | a <;> rcases hc _ h2 with b | b <;> rw [a, b] at h3 <;>
      norm_num at h3 <;> simp [h3]
  · rintro (h | h | h)
    · exact ⟨(π, π), (d_eq_zero_iff _ _).2 (by norm_num [h])⟩
    · exact ⟨(π, 0), (d_eq_zero_iff _ _).2 (by norm_num [h])⟩
    · exact ⟨(0, 0), (d_eq_zero_iff _ _).2 (by norm_num [h])⟩

/-- The model is a gapped two-band model for `m ∉ {-2, 0, 2}`. -/
theorem isGapped {m : ℝ} (h1 : m ≠ -2) (h2 : m ≠ 0) (h3 : m ≠ 2) : IsGappedTwoBand (d m) where
  smooth i := by
    fin_cases i
    · exact Real.contDiff_sin.comp contDiff_fst
    · exact Real.contDiff_sin.comp contDiff_snd
    · exact (contDiff_const.sub (Real.contDiff_cos.comp contDiff_fst)).sub
        (Real.contDiff_cos.comp contDiff_snd)
  ne_zero k hk := by
    rcases (exists_gap_closing_iff m).1 ⟨k, hk⟩ with h | h | h
    exacts [h1 h, h2 h, h3 h]
  periodic_fst k := by simp [d]
  periodic_snd k := by simp [d]

theorem dNorm_sq_eq (m : ℝ) (k : ℝ × ℝ) : dNorm (d m) k ^ 2
    = Real.sin k.1 ^ 2 + Real.sin k.2 ^ 2 + (m - Real.cos k.1 - Real.cos k.2) ^ 2 := by
  rw [IsGappedTwoBand.dNorm_sq, Fin.sum_univ_three]
  simp [d]

theorem abs_third_le_dNorm (m : ℝ) (k : ℝ × ℝ) : |d m k 2| ≤ dNorm (d m) k := by
  refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [dNorm_sq_eq]
  simp only [d, cons_val]
  nlinarith [sq_nonneg (Real.sin k.1), sq_nonneg (Real.sin k.2)]

/-- **`C = 0` for `m > 2`.** -/
theorem chernNumber_of_two_lt {m : ℝ} (h : 2 < m) : chernNumber (lowerBand (d m)) = 0 := by
  have hd := isGapped (m := m) (by linarith) (by linarith) h.ne'
  refine hd.chernNumber_eq_zero_of_north fun k => ?_
  have h2 : 0 < d m k 2 := by
    simp only [d, cons_val]
    linarith [Real.cos_le_one k.1, Real.cos_le_one k.2]
  linarith [hd.dNorm_pos k]

/-- **`C = 0` for `m < -2`.** -/
theorem chernNumber_of_lt_neg_two {m : ℝ} (h : m < -2) : chernNumber (lowerBand (d m)) = 0 := by
  have hd := isGapped (m := m) h.ne (by linarith) (by linarith)
  refine hd.chernNumber_eq_zero_of_south fun k => ?_
  have h2 : d m k 2 < 0 := by
    simp only [d, cons_val]
    linarith [Real.neg_one_le_cos k.1, Real.neg_one_le_cos k.2]
  linarith [hd.dNorm_pos k]

/-! ### The phase `0 < m < 2` -/

/-- `∫ d log (1 + i s sin t)` over `[-π/2, π/2]`. -/
theorem integral_log_sin (s : ℝ) :
    (∫ t in -(π / 2)..π / 2, (s : ℂ) * I * Real.cos t / (1 + (s : ℂ) * I * Real.sin t))
      = Complex.log (1 + s * I) - Complex.log (1 - s * I) := by
  have hre : ∀ t : ℝ, (1 + (s : ℂ) * I * Real.sin t).re = 1 := fun t => by
    simp [Complex.sin_ofReal_im]
  have hne : ∀ t : ℝ, 1 + (s : ℂ) * I * Real.sin t ≠ 0 := fun t h => by
    have := congrArg Complex.re h
    rw [hre] at this
    simp at this
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.log (1 + (s : ℂ) * I * Real.sin t))
      ((s : ℂ) * I * Real.cos t / (1 + (s : ℂ) * I * Real.sin t)) t := by
    intro t
    have h : HasDerivAt (fun t : ℝ => 1 + (s : ℂ) * I * Real.sin t) ((s : ℂ) * I * Real.cos t) t :=
      (((Real.hasDerivAt_sin t).ofReal_comp).const_mul _).const_add 1
    exact h.clog_real (Or.inl (by rw [hre]; exact one_pos))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt fun t _ => hder t]
  · simp [sub_eq_add_neg]
  · refine Continuous.intervalIntegrable ?_ _ _
    exact (by fun_prop : Continuous fun t : ℝ => (s : ℂ) * I * Real.cos t).div (by fun_prop) hne

theorem log_one_add_I_sub : Complex.log (1 + I) - Complex.log (1 - I) = π / 2 * I := by
  have harg : Complex.arg (1 + I) = π / 4 := by
    have h : (1 + I : ℂ) = (√2 : ℝ) * (Complex.cos (π / 4 : ℝ) + Complex.sin (π / 4 : ℝ) * I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
        Real.sin_pi_div_four]
      have : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
        rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]
        norm_num
      push_cast at this ⊢
      linear_combination (-(1 + I) / 2) * this
    rw [h, Complex.arg_mul_cos_add_sin_mul_I (by positivity)]
    constructor <;> linarith [Real.pi_pos]
  have hconj : (1 - I : ℂ) = conj (1 + I) := by simp [sub_eq_add_neg]
  rw [hconj, Complex.log_conj _ (by rw [harg]; linarith [Real.pi_pos]), Complex.sub_conj,
    Complex.log_im, harg]
  push_cast
  ring

/-- `z = d₁ + i d₂`, conjugated. -/
noncomputable def zbar (k : ℝ × ℝ) : ℂ := Real.sin k.1 - I * Real.sin k.2

section Winding

variable {m : ℝ} (hd : IsGappedTwoBand (d m))

/-- On the common domain of the two frames their transition function is `conj z / (d₃ - |d|)`. -/
theorem transition_apply {k : ℝ × ℝ} (hk : 0 < dNorm (d m) k - d m k 2) :
    hd.southFrame.transition hd.northFrame k 0 0
      = zbar k / ((d m k 2 : ℂ) - dNorm (d m) k) := by
  have hρ : (d m k 2 : ℂ) - dNorm (d m) k ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (sub_pos.1 hk).ne
  have hsq : (dNorm (d m) k : ℂ) ^ 2
      = (d m k 0 : ℂ) ^ 2 + (d m k 1) ^ 2 + (d m k 2) ^ 2 := by
    have h := IsGappedTwoBand.dNorm_sq (d := d m) k
    rw [Fin.sum_univ_three] at h
    exact_mod_cast h
  have hu : ∀ i, northState (d m) k i
      = zbar k / ((d m k 2 : ℂ) - dNorm (d m) k) * southState (d m) k i := by
    intro i
    have hz : zbar k = d m k 0 - I * d m k 1 := by simp [zbar, d]
    rw [hz, div_mul_eq_mul_div, eq_div_iff hρ]
    fin_cases i
    · simp [northState, southState]
    · simp [northState, southState]
      linear_combination hsq + (d m k 1 : ℂ) ^ 2 * I_sq
  have h1 := congrFun (congrFun (hd.southFrame.left_inv k hk) 0) 0
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  change (∑ i, hd.southFrame.W k 0 i * northState (d m) k i) = _
  change (∑ i, hd.southFrame.W k 0 i * southState (d m) k i) = 1 at h1
  simp only [hu, mul_left_comm _ (zbar k / _), ← Finset.mul_sum, h1, mul_one]

/-- The difference of the two connections along an edge of the square is, up to the derivative of
`log (|d| - d₃)`, the logarithmic derivative of `conj z`. -/
theorem integral_connection_sub (p e : ℝ × ℝ) (L : ℝ) (w w' : ℝ → ℂ)
    (hw : ∀ t : ℝ, zbar (p + t • e) = w t) (hw' : ∀ t, HasDerivAt w (w' t) t)
    (hw'c : Continuous w') (hw0 : ∀ t, w t ≠ 0)
    (hS : ∀ t : ℝ, 0 < dNorm (d m) (p + t • e) - d m (p + t • e) 2)
    (hN : ∀ t ∈ uIcc 0 L, 0 < dNorm (d m) (p + t • e) + d m (p + t • e) 2)
    (hend : dNorm (d m) (p + L • e) - d m (p + L • e) 2 = dNorm (d m) p - d m p 2) :
    (∫ t in (0 : ℝ)..L, hd.northFrame.connection e (p + t • e))
      - (∫ t in (0 : ℝ)..L, hd.southFrame.connection e (p + t • e))
      = ∫ t in (0 : ℝ)..L, w' t / w t := by
  set ρ : ℝ → ℝ := fun t => dNorm (d m) (p + t • e) - d m (p + t • e) 2 with hρ
  have hρs : ContDiff ℝ 1 ρ := by
    have h : ContDiff ℝ 2 fun q => dNorm (d m) q - d m q 2 := hd.contDiff_dNorm.sub (hd.smooth 2)
    exact (h.of_le one_le_two).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  set ρ' := deriv ρ with hρ'
  have hρd : ∀ t, HasDerivAt ρ (ρ' t) t := fun t =>
    (hρs.differentiable one_ne_zero t).hasDerivAt
  have hρ'c : Continuous ρ' := hρs.continuous_deriv_one
  have hρ0 : ∀ t, ρ t ≠ 0 := fun t => (hS t).ne'
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun t => (hw' t).continuousAt
  have key : ∀ t ∈ uIcc 0 L, hd.northFrame.connection e (p + t • e)
      = hd.southFrame.connection e (p + t • e) + (w' t / w t - ((ρ' t / ρ t : ℝ) : ℂ)) := by
    intro t ht
    have hkS : p + t • e ∈ {k | 0 < dNorm (d m) k - d m k 2} := hS t
    have hkN : p + t • e ∈ {k | 0 < dNorm (d m) k + d m k 2} := hN t ht
    rw [hd.southFrame.connection_eq_add hd.northFrame hkS hkN]
    congr 1
    have hg : ∀ s, hd.southFrame.transition hd.northFrame (p + s • e) 0 0
        = -(w s / (ρ s : ℂ)) := by
      intro s
      rw [transition_apply hd (hS s), hw, hρ]
      push_cast
      rw [← div_neg, neg_sub]
    have hsm : SmoothMatrixAt 2 (hd.southFrame.transition hd.northFrame) (p + t • e) :=
      (hd.southFrame.smooth_W _ hkS).mul (hd.northFrame.smooth_V _ hkN)
    have hg' : matrixDeriv e (hd.southFrame.transition hd.northFrame) (p + t • e) 0 0
        = -((w' t * ρ t - w t * ρ' t) / (ρ t : ℂ) ^ 2) := by
      have h1 := hasDerivAt_apply_line (e := e) (k := p) (t := t) (i := 0) (j := 0)
        (hsm.differentiableAt two_ne_zero 0 0)
      have h2 := ((hw' t).div (hρd t).ofReal_comp (ofReal_ne_zero.2 (hρ0 t))).neg
      exact h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s => hg s))
    have hinv := congrFun (congrFun
      (hd.northFrame.transition_mul_transition hd.southFrame hkN hkS) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hinv
    rw [hg] at hinv
    have hρC : (ρ t : ℂ) ≠ 0 := ofReal_ne_zero.2 (hρ0 t)
    have hw0' := hw0 t
    have hh : hd.northFrame.transition hd.southFrame (p + t • e) 0 0 = -((ρ t : ℂ) / w t) := by
      rw [eq_inv_of_mul_eq_one_left hinv, inv_neg, inv_div]
    simp only [Matrix.trace, Finset.univ_unique, Fin.default_eq_zero, Matrix.diag_apply,
      Matrix.mul_apply, Finset.sum_singleton]
    rw [hh, hg', ofReal_div]
    field_simp
  have i1 : IntervalIntegrable (fun t => w' t / w t) MeasureTheory.volume 0 L :=
    (hw'c.div hwc hw0).intervalIntegrable _ _
  have hlc : Continuous fun t => ρ' t / ρ t := hρ'c.div hρs.continuous hρ0
  have i2 : IntervalIntegrable (fun t => ((ρ' t / ρ t : ℝ) : ℂ)) MeasureTheory.volume 0 L :=
    (continuous_ofReal.comp hlc).intervalIntegrable _ _
  have hlog : (∫ t in (0 : ℝ)..L, ρ' t / ρ t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hρd t).log (hρ0 t)) (hlc.intervalIntegrable _ _)]
    have : ρ L = ρ 0 := by simp only [hρ, zero_smul, add_zero, hend]
    rw [this, sub_self]
  have hSi : IntervalIntegrable (fun t => hd.southFrame.connection e (p + t • e))
      MeasureTheory.volume 0 L :=
    (hd.southFrame.continuousOn_connection_line fun t _ => hS t).intervalIntegrable
  rw [intervalIntegral.integral_congr key, intervalIntegral.integral_add hSi (i1.sub i2),
    intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_ofReal, hlog, ofReal_zero,
    sub_zero, add_sub_cancel_left]

end Winding

section Square

variable {m : ℝ}

/-- The south frame is defined on the square `|k_i| ≤ π/2` for `0 < m < 2`, and on the whole of its
boundary lines. -/
theorem pos_sub_of_third_neg {k : ℝ × ℝ} (h : Real.sin k.1 ≠ 0 ∨ Real.sin k.2 ≠ 0 ∨ d m k 2 < 0) :
    0 < dNorm (d m) k - d m k 2 := by
  have h0 : 0 ≤ dNorm (d m) k := Real.sqrt_nonneg _
  rcases lt_or_ge (d m k 2) 0 with h2 | h2
  · linarith
  have hs : Real.sin k.1 ≠ 0 ∨ Real.sin k.2 ≠ 0 := by
    rcases h with h | h | h
    exacts [Or.inl h, Or.inr h, absurd h h2.not_gt]
  have : d m k 2 ^ 2 < dNorm (d m) k ^ 2 := by
    rw [dNorm_sq_eq]
    simp only [d, cons_val]
    rcases hs with h | h
    · nlinarith [pow_two_pos_of_ne_zero h, sq_nonneg (Real.sin k.2)]
    · nlinarith [pow_two_pos_of_ne_zero h, sq_nonneg (Real.sin k.1)]
  exact sub_pos.2 (lt_of_pow_lt_pow_left₀ 2 h0 this)

theorem pos_add_of_third_pos {k : ℝ × ℝ} (h : Real.sin k.1 ≠ 0 ∨ Real.sin k.2 ≠ 0 ∨ 0 < d m k 2) :
    0 < dNorm (d m) k + d m k 2 := by
  have h0 : 0 ≤ dNorm (d m) k := Real.sqrt_nonneg _
  rcases lt_or_ge 0 (d m k 2) with h2 | h2
  · linarith
  have hs : Real.sin k.1 ≠ 0 ∨ Real.sin k.2 ≠ 0 := by
    rcases h with h | h | h
    exacts [Or.inl h, Or.inr h, absurd h h2.not_gt]
  have : (-d m k 2) ^ 2 < dNorm (d m) k ^ 2 := by
    rw [neg_sq, dNorm_sq_eq]
    simp only [d, cons_val]
    rcases hs with h | h
    · nlinarith [pow_two_pos_of_ne_zero h, sq_nonneg (Real.sin k.2)]
    · nlinarith [pow_two_pos_of_ne_zero h, sq_nonneg (Real.sin k.1)]
  have := lt_of_pow_lt_pow_left₀ 2 h0 this
  linarith

/-- The south frame is defined on the square `[-π/2, π/2]²` for `m < 2`. -/
theorem south_mem (h2 : m < 2) {x y : ℝ} (hx : x ∈ Icc (-(π / 2)) (π / 2))
    (hy : y ∈ Icc (-(π / 2)) (π / 2)) :
    0 < dNorm (d m) (x, y) - d m (x, y) 2 := by
  refine pos_sub_of_third_neg ?_
  have hπ := Real.pi_pos
  have key : ∀ t ∈ Icc (-(π / 2)) (π / 2), Real.sin t = 0 → t = 0 := fun t ht h =>
    (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2])).1 h
  by_cases h1 : Real.sin x = 0
  swap
  · exact Or.inl h1
  by_cases h3 : Real.sin y = 0
  swap
  · exact Or.inr (Or.inl h3)
  refine Or.inr (Or.inr ?_)
  simp only [d, cons_val, key x hx h1, key y hy h3, Real.cos_zero]
  linarith

/-- The north frame is defined where one momentum lies in `[π/2, 3π/2]`. -/
theorem north_mem (h0 : 0 < m) {x y : ℝ}
    (h : x ∈ Icc (π / 2) (3 * π / 2) ∨ y ∈ Icc (π / 2) (3 * π / 2)) :
    0 < dNorm (d m) (x, y) + d m (x, y) 2 := by
  refine pos_add_of_third_pos ?_
  have hπ := Real.pi_pos
  have key : ∀ t ∈ Icc (π / 2) (3 * π / 2), Real.sin t = 0 → Real.cos t = -1 := by
    intro t ht h
    have h' : Real.sin (t - π) = 0 := by rw [Real.sin_sub_pi, h, neg_zero]
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2])).1 h'
    rw [sub_eq_zero.1 this, Real.cos_pi]
  by_cases h1 : Real.sin x = 0
  swap
  · exact Or.inl h1
  by_cases h3 : Real.sin y = 0
  swap
  · exact Or.inr (Or.inl h3)
  refine Or.inr (Or.inr ?_)
  simp only [d, cons_val]
  rcases h with h | h
  · rw [key x h h1]
    linarith [Real.cos_le_one y, h0]
  · rw [key y h h3]
    linarith [Real.cos_le_one x, h0]

/-- **`C = 1` for `0 < m < 2`.** -/
theorem chernNumber_of_pos_of_lt_two (h0 : 0 < m) (h2 : m < 2) :
    chernNumber (lowerBand (d m)) = 1 := by
  have hd := isGapped (m := m) (by linarith) h0.ne' h2.ne
  have hP := hd.isBand.toIsPeriodicIdempotent
  have hπ := Real.pi_pos
  set a : ℝ := -(π / 2) with ha
  set b : ℝ := π / 2 with hb
  set c : ℝ := 3 * π / 2 with hc
  have hab : a ≤ b := by rw [ha, hb]; linarith
  have hbc : b ≤ c := by rw [hb, hc]; linarith
  have hac : a + 2 * π = c := by rw [ha, hc]; ring
  have hbL : a + π = b := by rw [ha, hb]; ring
  set F := projectionCurvature (lowerBand (d m)) with hF
  have hFc : Continuous F := hP.continuous_curvature
  -- cut the period square into four squares
  have hint : ∀ u v : ℝ, Continuous fun x => ∫ y in u..v, F (x, y) := fun u v =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => F (x, y)) hFc u v
  have hsplit : ∀ x, (∫ y in a..c, F (x, y))
      = (∫ y in a..b, F (x, y)) + ∫ y in b..c, F (x, y) := by
    intro x
    have h : Continuous fun y => F (x, y) := hFc.comp (by fun_prop)
    exact (intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ _)
      (h.intervalIntegrable _ _)).symm
  have hsplit2 : ∀ u v : ℝ, (∫ x in u..v, ∫ y in a..c, F (x, y))
      = (∫ x in u..v, ∫ y in a..b, F (x, y)) + ∫ x in u..v, ∫ y in b..c, F (x, y) := by
    intro u v
    simp only [hsplit]
    exact intervalIntegral.integral_add ((hint _ _).intervalIntegrable _ _)
      ((hint _ _).intervalIntegrable _ _)
  have htot : (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, F (x, y))
      = (∫ x in a..b, ∫ y in a..b, F (x, y)) + (∫ x in a..b, ∫ y in b..c, F (x, y))
        + ((∫ x in b..c, ∫ y in a..b, F (x, y)) + ∫ x in b..c, ∫ y in b..c, F (x, y)) := by
    rw [← hP.integral_curvature_period a a, hac, ← hF,
      ← intervalIntegral.integral_add_adjacent_intervals (b := b)
        ((hint a c).intervalIntegrable _ _) ((hint a c).intervalIntegrable _ _), hsplit2, hsplit2]
  -- Stokes on each of them
  have hS : uIcc a b ×ˢ uIcc a b ⊆ {k | 0 < dNorm (d m) k - d m k 2} := by
    rw [uIcc_of_le hab]
    exact fun k hk => south_mem h2 hk.1 hk.2
  have hN1 : uIcc a b ×ˢ uIcc b c ⊆ {k | 0 < dNorm (d m) k + d m k 2} := by
    rw [uIcc_of_le hbc]
    exact fun k hk => north_mem h0 (Or.inr hk.2)
  have hN2 : uIcc b c ×ˢ uIcc a b ⊆ {k | 0 < dNorm (d m) k + d m k 2} := by
    rw [uIcc_of_le hbc]
    exact fun k hk => north_mem h0 (Or.inl hk.1)
  have hN3 : uIcc b c ×ˢ uIcc b c ⊆ {k | 0 < dNorm (d m) k + d m k 2} := by
    rw [uIcc_of_le hbc]
    exact fun k hk => north_mem h0 (Or.inl hk.1)
  rw [hF] at htot
  rw [hd.southFrame.integral_curvature hS, hd.northFrame.integral_curvature hN1,
    hd.northFrame.integral_curvature hN2, hd.northFrame.integral_curvature hN3] at htot
  -- the north connection is periodic
  have hper : ∀ τ : ℝ × ℝ, (∀ k, d m (k + τ) = d m k) → ∀ e k,
      hd.northFrame.connection e (k + τ) = hd.northFrame.connection e k := by
    intro τ hτ e k
    have hn : ∀ k, dNorm (d m) (k + τ) = dNorm (d m) k := fun k => by simp only [dNorm, hτ]
    have hs : ∀ k, northState (d m) (k + τ) = northState (d m) k := fun k => by
      simp only [northState, hτ, hn]
    have hW : hd.northFrame.W (k + τ) = hd.northFrame.W k := by
      ext i j
      simp [IsGappedTwoBand.northFrame, vectorFrame, hs, hn, hτ]
    have hV : matrixDeriv e hd.northFrame.V (k + τ) = matrixDeriv e hd.northFrame.V k := by
      ext i j
      have hVp : ∀ x, hd.northFrame.V (x + τ) i j = hd.northFrame.V x i j := fun x => by
        simp [IsGappedTwoBand.northFrame, vectorFrame, hs]
      have := fderiv_comp_add_right τ (𝕜 := ℝ) (f := fun x => hd.northFrame.V x i j) (x := k)
      simp only [hVp] at this
      rw [matrixDeriv_apply, matrixDeriv_apply, this]
    rw [ProjectionFrame.connection, ProjectionFrame.connection, hW, hV]
  have hper1 : ∀ y, hd.northFrame.connection (0, 1) (c, y)
      = hd.northFrame.connection (0, 1) (a, y) := by
    intro y
    rw [← hper (2 * π, 0) hd.periodic_fst _ (a, y)]
    simp [hac]
  have hper2 : ∀ x, hd.northFrame.connection (1, 0) (x, c)
      = hd.northFrame.connection (1, 0) (x, a) := by
    intro x
    rw [← hper (0, 2 * π) hd.periodic_snd _ (x, a)]
    simp [hac]
  simp only [hper1, hper2] at htot
  -- the edges of the central square
  have hshift : ∀ f : ℝ → ℂ, (∫ x in a..b, f x) = ∫ t in (0 : ℝ)..π, f (a + t) := by
    intro f
    rw [intervalIntegral.integral_comp_add_left, add_zero, hbL]
  have sa : Real.sin a = -1 := by rw [ha, Real.sin_neg, Real.sin_pi_div_two]
  have sb : Real.sin b = 1 := by rw [hb, Real.sin_pi_div_two]
  have ca : Real.cos a = 0 := by rw [ha, Real.cos_neg, Real.cos_pi_div_two]
  have cb : Real.cos b = 0 := by rw [hb, Real.cos_pi_div_two]
  have edge : ∀ (p e : ℝ × ℝ) (w w' : ℝ → ℂ), (∀ t, zbar (p + t • e) = w t) →
      (∀ t, HasDerivAt w (w' t) t) → Continuous w' → (∀ t, w t ≠ 0) →
      (∀ t : ℝ, Real.sin (p + t • e).1 ≠ 0 ∨ Real.sin (p + t • e).2 ≠ 0) →
      Real.cos p.1 = 0 → Real.cos p.2 = 0 → Real.cos (p + π • e).1 = 0 →
      Real.cos (p + π • e).2 = 0 → Real.sin p.1 ^ 2 = 1 → Real.sin p.2 ^ 2 = 1 →
      Real.sin (p + π • e).1 ^ 2 = 1 → Real.sin (p + π • e).2 ^ 2 = 1 →
      (∫ t in (0 : ℝ)..π, hd.northFrame.connection e (p + t • e))
        - (∫ t in (0 : ℝ)..π, hd.southFrame.connection e (p + t • e))
        = ∫ t in (0 : ℝ)..π, w' t / w t := by
    intro p e w w' hw hw' hw'c hw0 hsin c1 c2 c3 c4 s1 s2 s3 s4
    have hsin' : ∀ t : ℝ, Real.sin (p + t • e).1 ≠ 0 ∨ Real.sin (p + t • e).2 ≠ 0 ∨
        d m (p + t • e) 2 < 0 := fun t => (hsin t).elim Or.inl fun h => Or.inr (Or.inl h)
    have hsin'' : ∀ t : ℝ, Real.sin (p + t • e).1 ≠ 0 ∨ Real.sin (p + t • e).2 ≠ 0 ∨
        0 < d m (p + t • e) 2 := fun t => (hsin t).elim Or.inl fun h => Or.inr (Or.inl h)
    refine integral_connection_sub hd p e π w w' hw hw' hw'c hw0
      (fun t => pos_sub_of_third_neg (hsin' t)) (fun t _ => pos_add_of_third_pos (hsin'' t)) ?_
    have hr : ∀ k : ℝ × ℝ, Real.cos k.1 = 0 → Real.cos k.2 = 0 → Real.sin k.1 ^ 2 = 1 →
        Real.sin k.2 ^ 2 = 1 → dNorm (d m) k - d m k 2 = √(2 + m ^ 2) - m := by
      intro k k1 k2 k3 k4
      have h5 : dNorm (d m) k ^ 2 = 2 + m ^ 2 := by
        rw [dNorm_sq_eq, k1, k2, k3, k4]
        ring
      have : dNorm (d m) k = √(2 + m ^ 2) := by
        rw [← h5]
        exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
      simp [this, d, k1, k2]
    rw [hr _ c3 c4 s3 s4, hr _ c1 c2 s1 s2]
  -- the winding of `conj z`, edge by edge
  have J : ∀ s : ℝ, (∫ t in (0 : ℝ)..π, (s : ℂ) * I * Real.cos (a + t)
      / (1 + (s : ℂ) * I * Real.sin (a + t)))
      = Complex.log (1 + s * I) - Complex.log (1 - s * I) := by
    intro s
    rw [← integral_log_sin s, ← ha, ← hb,
      hshift fun t => (s : ℂ) * I * Real.cos t / (1 + (s : ℂ) * I * Real.sin t)]
  have J1 := J 1
  have J2 := J (-1)
  simp only [ofReal_one, one_mul, ofReal_neg, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg] at J1 J2
  rw [log_one_add_I_sub] at J1
  rw [show Complex.log (1 - I) - Complex.log (1 + I) = -(π / 2 * I) by
    rw [← log_one_add_I_sub, neg_sub]] at J2
  have hsinD : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (Real.sin (a + t) : ℂ)) (Real.cos (a + t)) t :=
    fun t => ((Real.hasDerivAt_sin (a + t)).comp_const_add a t).ofReal_comp
  have hne : ∀ (u v : ℝ), v ≠ 0 → (u : ℂ) + v * I ≠ 0 := fun u v hv h => by
    have := congrArg Complex.im h
    simp at this
    exact hv this
  have hne' : ∀ (u v : ℝ), u ≠ 0 → (u : ℂ) + v * I ≠ 0 := fun u v hu h => by
    have := congrArg Complex.re h
    simp at this
    exact hu this
  -- bottom
  have E1 := edge (a, a) (1, 0) (fun t => Real.sin (a + t) + I) (fun t => Real.cos (a + t))
    (fun t => by simp [zbar, sa]) (fun t => (hsinD t).add_const I) (by fun_prop)
    (fun t => by simpa using hne (Real.sin (a + t)) 1 one_ne_zero)
    (fun t => Or.inr (by simp [sa])) ca ca (by simp [hbL, cb]) (by simp [ca]) (by simp [sa])
    (by simp [sa]) (by simp [hbL, sb]) (by simp [sa])
  -- right
  have E2 := edge (b, a) (0, 1) (fun t => 1 - I * Real.sin (a + t))
    (fun t => -(I * Real.cos (a + t)))
    (fun t => by simp [zbar, sb]) (fun t => ((hsinD t).const_mul I).const_sub 1) (by fun_prop)
    (fun t => by
      have := hne' 1 (-Real.sin (a + t)) one_ne_zero
      simpa [sub_eq_add_neg, mul_comm] using this)
    (fun t => Or.inl (by simp [sb])) cb ca (by simp [cb]) (by simp [hbL, cb]) (by simp [sb])
    (by simp [sa]) (by simp [sb]) (by simp [hbL, sb])
  -- top
  have E3 := edge (a, b) (1, 0) (fun t => Real.sin (a + t) - I) (fun t => Real.cos (a + t))
    (fun t => by simp [zbar, sb]) (fun t => (hsinD t).sub_const I) (by fun_prop)
    (fun t => by
      have := hne (Real.sin (a + t)) (-1) (by norm_num)
      simpa [sub_eq_add_neg] using this)
    (fun t => Or.inr (by simp [sb])) ca cb (by simp [hbL, cb]) (by simp [cb]) (by simp [sa])
    (by simp [sb]) (by simp [hbL, sb]) (by simp [sb])
  -- left
  have E4 := edge (a, a) (0, 1) (fun t => -1 - I * Real.sin (a + t))
    (fun t => -(I * Real.cos (a + t)))
    (fun t => by simp [zbar, sa]) (fun t => ((hsinD t).const_mul I).const_sub (-1)) (by fun_prop)
    (fun t => by
      have := hne' (-1) (-Real.sin (a + t)) (by norm_num)
      simpa [sub_eq_add_neg, mul_comm] using this)
    (fun t => Or.inl (by simp [sa])) ca ca (by simp [ca]) (by simp [hbL, cb]) (by simp [sa])
    (by simp [sa]) (by simp [sa]) (by simp [hbL, sb])
  have W1 : (∫ t in (0 : ℝ)..π, (Real.cos (a + t) : ℂ) / (Real.sin (a + t) + I))
      = -(π / 2 * I) := by
    rw [← J2]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h1 := hne (Real.sin (a + t)) 1 one_ne_zero
    have h2 := hne' 1 (-Real.sin (a + t)) one_ne_zero
    simp only [ofReal_one, one_mul, ofReal_neg] at h1 h2
    have h3 : 1 - I * (Real.sin (a + t) : ℂ) ≠ 0 := by
      simpa [sub_eq_add_neg, mul_comm] using h2
    rw [div_eq_div_iff h1 h3]
    linear_combination (Real.cos (a + t) : ℂ) * I_sq
  have W2 : (∫ t in (0 : ℝ)..π, -(I * Real.cos (a + t)) / (1 - I * Real.sin (a + t)))
      = -(π / 2 * I) := J2
  have W3 : (∫ t in (0 : ℝ)..π, (Real.cos (a + t) : ℂ) / (Real.sin (a + t) - I))
      = π / 2 * I := by
    rw [← J1]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h1 : (Real.sin (a + t) : ℂ) - I ≠ 0 := by
      have := hne (Real.sin (a + t)) (-1) (by norm_num)
      simpa [sub_eq_add_neg] using this
    have h2 : 1 + I * (Real.sin (a + t) : ℂ) ≠ 0 := by
      have := hne' 1 (Real.sin (a + t)) one_ne_zero
      simpa [mul_comm] using this
    rw [div_eq_div_iff h1 h2]
    linear_combination (Real.cos (a + t) : ℂ) * I_sq
  have W4 : (∫ t in (0 : ℝ)..π, -(I * Real.cos (a + t)) / (-1 - I * Real.sin (a + t)))
      = π / 2 * I := by
    rw [← J1]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [show (-1 : ℂ) - I * Real.sin (a + t) = -(1 + I * Real.sin (a + t)) by ring, neg_div_neg_eq]
  rw [W1] at E1
  rw [W2] at E2
  rw [W3] at E3
  rw [W4] at E4
  have p1 : ∀ t : ℝ, (a, a) + t • ((1, 0) : ℝ × ℝ) = (a + t, a) := fun t => by simp
  have p2 : ∀ t : ℝ, (b, a) + t • ((0, 1) : ℝ × ℝ) = (b, a + t) := fun t => by simp
  have p3 : ∀ t : ℝ, (a, b) + t • ((1, 0) : ℝ × ℝ) = (a + t, b) := fun t => by simp
  have p4 : ∀ t : ℝ, (a, a) + t • ((0, 1) : ℝ × ℝ) = (a, a + t) := fun t => by simp
  simp only [p1] at E1
  simp only [p2] at E2
  simp only [p3] at E3
  simp only [p4] at E4
  rw [← hshift fun x => hd.northFrame.connection (1, 0) (x, a),
    ← hshift fun x => hd.southFrame.connection (1, 0) (x, a)] at E1
  rw [← hshift fun y => hd.northFrame.connection (0, 1) (b, y),
    ← hshift fun y => hd.southFrame.connection (0, 1) (b, y)] at E2
  rw [← hshift fun x => hd.northFrame.connection (1, 0) (x, b),
    ← hshift fun x => hd.southFrame.connection (1, 0) (x, b)] at E3
  rw [← hshift fun y => hd.northFrame.connection (0, 1) (a, y),
    ← hshift fun y => hd.southFrame.connection (0, 1) (a, y)] at E4
  have hval : (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
      projectionCurvature (lowerBand (d m)) (x, y)) = 2 * π * I := by
    rw [htot]
    linear_combination -E1 - E2 + E3 + E4
  rw [chernNumber, chernIntegral, hval, inv_mul_cancel₀ two_pi_I_ne_zero]

end Square

/-! ### The phase `-2 < m < 0` -/

theorem lowerBand_add_pi (m : ℝ) (k : ℝ × ℝ) :
    lowerBand (d m) (k + (π, π)) = 1 - lowerBand (d (-m)) k := by
  have h : d m (k + (π, π)) = -d (-m) k := by
    funext i
    fin_cases i
    · simp [d, Real.sin_add_pi]
    · simp [d, Real.sin_add_pi]
    · simp [d, Real.cos_add_pi]
      ring
  have hn : dNorm (d m) (k + (π, π)) = dNorm (d (-m)) k := by
    simp only [dNorm, h, Pi.neg_apply, neg_sq]
  have hu : unitVector (d m) (k + (π, π)) = -unitVector (d (-m)) k := by
    funext i
    simp only [unitVector, h, hn, Pi.neg_apply, neg_div]
  have hp : ∀ v : Fin 3 → ℝ, pauliVector (-v) = -pauliVector v := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliVector] <;> ring
  rw [lowerBand, lowerBand, hu, hp]
  module

/-- `C(m) = -C(-m)`. -/
theorem chernNumber_neg {m : ℝ} (hd : IsGappedTwoBand (d (-m))) (hd' : IsGappedTwoBand (d m)) :
    chernNumber (lowerBand (d m)) = -chernNumber (lowerBand (d (-m))) := by
  have hP := hd'.isBand.toIsPeriodicIdempotent
  have hQ := hd.isBand.toIsPeriodicIdempotent
  have hF : ∀ k, projectionCurvature (lowerBand (d m)) (k + (π, π))
      = -projectionCurvature (lowerBand (d (-m))) k := by
    intro k
    have hD : ∀ e, matrixDeriv e (lowerBand (d m)) (k + (π, π))
        = -matrixDeriv e (lowerBand (d (-m))) k := by
      intro e
      ext i j
      have h1 := fderiv_comp_add_right (π, π) (𝕜 := ℝ) (f := fun x => lowerBand (d m) x i j)
        (x := k)
      have h2 : (fun x => lowerBand (d m) (x + (π, π)) i j)
          = fun x => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j - lowerBand (d (-m)) x i j :=
        funext fun x => by rw [lowerBand_add_pi, Matrix.sub_apply]
      rw [matrixDeriv_apply, Matrix.neg_apply, matrixDeriv_apply, ← h1, h2, fderiv_const_sub]
      rfl
    have htr : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, (A * B - B * A).trace = 0 := fun A B => by
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    rw [projectionCurvature, projectionCurvature, hD, hD, lowerBand_add_pi]
    simp only [neg_mul_neg]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htr, zero_sub]
  have key : (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
        projectionCurvature (lowerBand (d m)) (x, y))
      = -∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
        projectionCurvature (lowerBand (d (-m))) (x, y) := by
    rw [← hP.integral_curvature_period π π]
    have h1 := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
      (fun x => ∫ y in π..π + 2 * π, projectionCurvature (lowerBand (d m)) (x, y)) π
    rw [zero_add, add_comm (2 * π)] at h1
    rw [← h1, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
      (fun y => projectionCurvature (lowerBand (d m)) (x + π, y)) π
    rw [zero_add, add_comm (2 * π)] at h2
    rw [← h2, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ => ?_
    exact hF (x, y)
  rw [chernNumber, chernNumber, chernIntegral, chernIntegral, key, mul_neg]

/-- **`C = -1` for `-2 < m < 0`.** -/
theorem chernNumber_of_neg_two_lt_of_neg {m : ℝ} (h2 : -2 < m) (h0 : m < 0) :
    chernNumber (lowerBand (d m)) = -1 := by
  rw [chernNumber_neg (isGapped (by linarith) (by linarith) (by linarith))
    (isGapped (by linarith) h0.ne (by linarith)),
    chernNumber_of_pos_of_lt_two (neg_pos.2 h0) (by linarith)]

/-- **The Hall conductance** `σ_yx` **of the Qi–Wu–Zhang model** is `-e²/h` for `0 < m < 2`. -/
theorem hallConductivity_of_pos_of_lt_two {m : ℝ} (h0 : 0 < m) (h2 : m < 2) (e ħ : ℝ) :
    let hd := isGapped (m := m) (by linarith) h0.ne' h2.ne
    let hH := hd.isGappedHamiltonian
    hallConductivity e ħ (twoBandHamiltonian (d m)) hH.eigenvectors hH.energies hH.filled
      = -(e ^ 2 / (2 * π * ħ) : ℝ) := by
  intro hd hH
  rw [hH.hallConductivity_eq, hd.filledBand_eq_lowerBand, chernNumber_of_pos_of_lt_two h0 h2,
    mul_one]

end PhysicsMath.CondensedMatter.ChernInsulators.QiWuZhang

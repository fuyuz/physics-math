module

public import Mathlib.Topology.Order.Compact
public import PhysicsMath.CondensedMatter.Electrons.AlternatingChain
public import PhysicsMath.CondensedMatter.PeierlsInstability.PlaneWaves

/-!
# Peierls's instability: the theorem of Kennedy and Lieb

For a ring of even length `N` every configuration of the hoppings that minimizes the energy
`E(w) = (κ/2) ∑ (w_i - b)² - ∑_λ |λ(T_w)|` of `Ring.lean` has period two,

`w_i = x + (-1)^i δ`,

and a minimizer exists. The energy of such a chain is

`(N κ/2) ((x - b)² + δ²) - ∑_k 2 √(x² cos² k + δ² sin² k)`, `k = 2π n/N`,

with the two bands `±2√(x² cos² k + δ² sin² k)`, which are those of the chain with the
alternating hoppings `x + δ` and `x - δ` (`Electrons/AlternatingChain.lean`). The distance of the
bands is `4 min(|x|, |δ|)` for the momenta `k` of an infinite chain. If `N` is a multiple of `4`,
the momentum `π/2` occurs, and the minimizer is never the undistorted chain: `δ ≠ 0` for every
stiffness `κ`.

The proof compares a configuration with the chain of period two that has the same means of `w_i²`
and `w_i w_{i+1}`. For plane waves `φ_k` the norm `‖T_w φ_k‖` depends only on these two means, so
`∑ |λ|` is at most `∑_k ‖T_w φ_k‖`, which is the value for that chain.

## Physical assumptions
Those of `PeierlsInstability/Ring.lean`; `κ, b > 0` (`b ≠ 0` for the period two). The comparison
with a chain of period two and the existence of a minimizer hold for every `b`.

## Main results
- `exists_alternating_le`: **some chain of period two has at most the energy of `w`**
- `eq_alternating_of_isMinimizer`: **every minimizer has period two**
- `exists_isMinimizer`: a minimizer exists
- `isLeast_bandGap`: its band gap
- `apply_zero_ne_apply_one_of_isMinimizer`: **for `4 ∣ N` the chain is dimerized**

## Not covered
Rings of odd length, the motion of the nuclei, the interaction of the electrons, temperature.

## References
- T. Kennedy, E. H. Lieb, *Proof of the Peierls instability in one dimension*, Phys. Rev. Lett.
  **59**, 1309 (1987)
- W. P. Su, J. R. Schrieffer, A. J. Heeger, *Solitons in polyacetylene*, Phys. Rev. Lett. **42**,
  1698 (1979)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.PeierlsInstability

open Matrix Finset Filter
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.Electrons
open scoped Real ComplexConjugate

variable {N : ℕ} [NeZero N]

/-- A configuration of the hoppings minimizes the energy of the ring. -/
def IsMinimizer (κ b : ℝ) (w : ZMod N → ℝ) : Prop :=
  ∀ w' : ZMod N → ℝ, peierlsEnergy κ b w ≤ peierlsEnergy κ b w'

/-! ### The theorem of Kennedy and Lieb -/

private theorem sum_sq_add_succ (w : ZMod N → ℝ) (c : ℝ) :
    ∑ i, (w i + w (i + 1) - 2 * c) ^ 2
      = 4 * N * ((meanSq w + meanProd w) / 2 - 2 * c * meanHop w + c ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h : ∀ i, (w i + w (i + 1) - 2 * c) ^ 2 = w i ^ 2 + w (i + 1) ^ 2
      + 2 * (w i * w (i + 1)) - 4 * c * w i - 4 * c * w (i + 1) + 4 * c ^ 2 := fun i => by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, sum_add_shift (fun i => w i ^ 2), sum_add_shift w]
  rw [meanSq, meanProd, meanHop]
  field_simp
  ring

private theorem meanSq_add_meanProd_nonneg (w : ZMod N → ℝ) : 0 ≤ meanSq w + meanProd w := by
  have h := sum_sq_add_succ w 0
  have h0 : 0 ≤ ∑ i, (w i + w (i + 1) - 2 * 0) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rw [h, mul_zero, zero_mul, sub_zero, sq, mul_zero, add_zero] at h0
  have hN0 : (0 : ℝ) < 4 * N :=
    mul_pos four_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N)))
  linarith [nonneg_of_mul_nonneg_right h0 hN0]

private theorem meanSq_sub_meanProd_nonneg (w : ZMod N → ℝ) : 0 ≤ meanSq w - meanProd w := by
  have h : ∑ i, (w i - w (i + 1)) ^ 2 = 2 * ∑ i, w i ^ 2 - 2 * ∑ i, w i * w (i + 1) := by
    have e : ∀ i, (w i - w (i + 1)) ^ 2
        = w i ^ 2 + w (i + 1) ^ 2 - 2 * (w i * w (i + 1)) := fun i => by ring
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_add_shift (fun i => w i ^ 2)]
    ring
  have h0 : 0 ≤ ∑ i, (w i - w (i + 1)) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rw [meanSq, meanProd, ← sub_div]
  exact div_nonneg (by linarith) (Nat.cast_nonneg N)

/-- A chain of period two with the same means of `w_i²` and `w_i w_{i+1}` has at most the energy
of `w`, by the amount `N κ b (x - N⁻¹ ∑ w_i)`. Both signs of `x` are allowed. -/
private theorem chainEnergy_add_le (κ b : ℝ) (w : ZMod N → ℝ) {x : ℝ}
    (hx2 : x ^ 2 = (meanSq w + meanProd w) / 2) :
    chainEnergy N κ b x (√((meanSq w - meanProd w) / 2))
      + N * (κ * b * (x - meanHop w)) ≤ peierlsEnergy κ b w := by
  set δ := √((meanSq w - meanProd w) / 2) with hδ
  have hδ2 : δ ^ 2 = (meanSq w - meanProd w) / 2 :=
    Real.sq_sqrt (div_nonneg (meanSq_sub_meanProd_nonneg w) two_pos.le)
  have hlevel : levelSum w ≤ ∑ k : ZMod N, 2 * bandEnergy x δ (momentum k) := by
    refine (sum_abs_eigenvalues_le (isHermitian_ringHopping w) (planeBasis N)).trans
      (le_of_eq (sum_congr rfl fun k _ => ?_))
    have h0 : 0 ≤ 2 * bandEnergy x δ (momentum k) := mul_nonneg two_pos.le (Real.sqrt_nonneg _)
    rw [planeBasis_apply]
    refine (sq_eq_sq₀ (norm_nonneg _) h0).1 ?_
    rw [norm_sq_ringHopping_planeState, four_mul_sq_bandEnergy, hx2, hδ2]
    ring
  have hy : meanSq w = x ^ 2 + δ ^ 2 := by
    rw [hx2, hδ2]
    ring
  rw [peierlsEnergy, elasticEnergy_eq, chainEnergy, hy]
  linear_combination hlevel

private theorem abs_meanHop_le (w : ZMod N → ℝ) :
    |meanHop w| ≤ √((meanSq w + meanProd w) / 2) := by
  refine Real.abs_le_sqrt ?_
  have h := sum_sq_add_succ w (meanHop w)
  have h0 : 0 ≤ ∑ i, (w i + w (i + 1) - 2 * meanHop w) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hN0 : (0 : ℝ) < 4 * N :=
    mul_pos four_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N)))
  rw [h] at h0
  linarith [nonneg_of_mul_nonneg_right h0 hN0]

variable {κ b : ℝ}

private theorem sq_sqrt_meanSq_add_meanProd (w : ZMod N → ℝ) :
    √((meanSq w + meanProd w) / 2) ^ 2 = (meanSq w + meanProd w) / 2 :=
  Real.sq_sqrt (div_nonneg (meanSq_add_meanProd_nonneg w) two_pos.le)

/-- **Some chain of period two has at most the energy of `w`.** -/
theorem exists_alternating_le (hN : Even N) (hκ : 0 ≤ κ) (w : ZMod N → ℝ) :
    ∃ x δ, peierlsEnergy κ b (alternating x δ : ZMod N → ℝ) ≤ peierlsEnergy κ b w := by
  set r := √((meanSq w + meanProd w) / 2) with hr
  have hm := abs_le.1 (abs_meanHop_le w)
  -- the mean hopping `x` of the chain gets the sign of `b`
  obtain ⟨x, hx, hbx⟩ : ∃ x, x ^ 2 = r ^ 2 ∧ 0 ≤ b * (x - meanHop w) := by
    rcases le_total 0 b with hb | hb
    · exact ⟨r, rfl, mul_nonneg hb (sub_nonneg.2 hm.2)⟩
    · exact ⟨-r, neg_sq r,
        mul_nonneg_of_nonpos_of_nonpos hb (sub_nonpos.2 hm.1)⟩
  refine ⟨x, √((meanSq w - meanProd w) / 2), ?_⟩
  rw [peierlsEnergy_alternating hN]
  refine le_trans (le_add_of_nonneg_right ?_)
    (chainEnergy_add_le κ b w (hx.trans (sq_sqrt_meanSq_add_meanProd w)))
  rw [mul_assoc κ]
  exact mul_nonneg (Nat.cast_nonneg N) (mul_nonneg hκ hbx)

/-- **The theorem of Kennedy and Lieb**: every configuration that minimizes the energy of a ring
of even length has period two. -/
theorem eq_alternating_of_isMinimizer (hN : Even N) (hκ : 0 < κ) (hb : b ≠ 0)
    {w : ZMod N → ℝ} (hw : IsMinimizer κ b w) : ∃ x δ, w = alternating x δ := by
  set m := meanHop w with hm
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  -- the square of the mean of `w` is `(y + z)/2`
  have hx : (meanSq w + meanProd w) / 2 = m ^ 2 := by
    set r := √((meanSq w + meanProd w) / 2) with hr
    have hm' := abs_le.1 (abs_meanHop_le w)
    obtain ⟨x, hx, hbx⟩ : ∃ x, x ^ 2 = r ^ 2 ∧ 0 ≤ b * (x - m) := by
      rcases le_total 0 b with hb | hb
      · exact ⟨r, rfl, mul_nonneg hb (sub_nonneg.2 hm'.2)⟩
      · exact ⟨-r, neg_sq r, mul_nonneg_of_nonpos_of_nonpos hb (sub_nonpos.2 hm'.1)⟩
    have hx2 := hx.trans (sq_sqrt_meanSq_add_meanProd w)
    have h1 := hw (alternating x (√((meanSq w - meanProd w) / 2)))
    rw [peierlsEnergy_alternating hN] at h1
    have h2 := chainEnergy_add_le κ b w hx2
    have h3 : N * κ * (b * (x - m)) ≤ 0 := by
      rw [← hm, mul_assoc κ, ← mul_assoc (N : ℝ)] at h2
      linarith
    have h4 : b * (x - m) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h3 (mul_pos hN0 hκ)) hbx
    rw [← sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hb), hx2]
  -- hence `w_i + w_{i+1}` is constant
  have hsum : ∀ i, w i + w (i + 1) = 2 * m := by
    intro i
    have h := sum_sq_add_succ w m
    have h0 : ∑ i, (w i + w (i + 1) - 2 * m) ^ 2 = 0 := by
      rw [h, hx, ← hm]
      ring
    have h3 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h0 i (mem_univ i)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  refine ⟨m, w 0 - m, funext fun i => ?_⟩
  have h : ∀ n : ℕ, w n = alternating m (w 0 - m) (n : ZMod N) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, alternating, altSign_zero]
      ring
    | succ n ih =>
      have h1 := hsum n
      rw [ih] at h1
      rw [Nat.cast_succ, alternating, altSign_add_one hN]
      rw [alternating] at h1
      linear_combination h1
  simpa only [ZMod.natCast_zmod_val] using h i.val

/-! ### Existence of a minimizer -/

theorem bandEnergy_nonneg (x δ k : ℝ) : 0 ≤ bandEnergy x δ k := Real.sqrt_nonneg _

theorem bandEnergy_le (x δ k : ℝ) : bandEnergy x δ k ≤ |x| + |δ| := by
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  have h1 := mul_le_of_le_one_right (sq_nonneg x) (Real.cos_sq_le_one k)
  have h2 := mul_le_of_le_one_right (sq_nonneg δ) (Real.sin_sq_le_one k)
  nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg δ), sq_abs x, sq_abs δ]

theorem continuous_bandEnergy (k : ℝ) : Continuous fun p : ℝ × ℝ => bandEnergy p.1 p.2 k := by
  unfold bandEnergy
  fun_prop

/-- Where the elastic energy does not exceed the bound `2 (|x| + |δ|)` of the electrons, the
hoppings are bounded. -/
theorem le_of_elastic_le (hκ : 0 < κ) {x δ : ℝ}
    (h : κ / 2 * ((x - b) ^ 2 + δ ^ 2) ≤ 2 * (|x| + |δ|)) :
    max |x| |δ| ≤ 2 * |b| + 32 / κ := by
  have hb := abs_nonneg b
  set r := max |x| |δ| with hr
  by_contra hc
  rw [not_le] at hc
  have h32 : 0 < 32 / κ := div_pos (by norm_num) hκ
  have hsq : (r - |b|) ^ 2 ≤ (x - b) ^ 2 + δ ^ 2 := by
    rcases max_cases |x| |δ| with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [← hr] at h1
    · have h2 : abs (r - abs b) ≤ abs (x - b) := by
        rw [h1]
        exact abs_abs_sub_abs_le x b
      nlinarith [sq_le_sq.2 h2, sq_nonneg δ]
    · have h2 : (r - |b|) ^ 2 ≤ δ ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg (by linarith), ← h1]
        linarith
      nlinarith [sq_nonneg (x - b)]
  have hsum : |x| + |δ| ≤ 2 * r := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have h1 : (r / 2) ^ 2 ≤ (r - |b|) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : κ / 2 * (r / 2) ^ 2 ≤ 4 * r := by
    have h3 := mul_le_mul_of_nonneg_left (h1.trans hsq) (half_pos hκ).le
    linarith
  have h3 : 32 < κ * r := by
    have h4 : 32 / κ < r := by linarith
    rwa [div_lt_iff₀' hκ] at h4
  nlinarith [show 0 < r by linarith]

theorem exists_forall_chainEnergy_le (hκ : 0 < κ) :
    ∃ x δ, ∀ x' δ', chainEnergy N κ b x δ ≤ chainEnergy N κ b x' δ' := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hc : Continuous fun p : ℝ × ℝ => chainEnergy N κ b p.1 p.2 := by
    unfold chainEnergy
    have := fun k => continuous_bandEnergy k
    fun_prop
  have h0 : chainEnergy N κ b b 0 ≤ 0 := by
    rw [chainEnergy, sub_self, sq, mul_zero, add_zero, mul_zero, mul_zero, zero_sub, neg_nonpos]
    exact sum_nonneg fun k _ => mul_nonneg two_pos.le (bandEnergy_nonneg _ _ _)
  have h := hc.exists_forall_le' (b, 0) (by
    filter_upwards [(isCompact_closedBall (0 : ℝ × ℝ) (2 * |b| + 32 / κ)).compl_mem_cocompact]
      with p hp
    by_contra hcon
    rw [not_le] at hcon
    refine hp (mem_closedBall_zero_iff.2 (le_of_elastic_le hκ ?_))
    have h1 : ∑ k : ZMod N, 2 * bandEnergy p.1 p.2 (momentum k)
        ≤ N * (2 * (|p.1| + |p.2|)) := by
      refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (bandEnergy_le _ _ _)
        two_pos.le).trans_eq ?_
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    have h2 := hcon.trans_le h0
    rw [chainEnergy] at h2
    exact le_of_mul_le_mul_left (by linarith) hN0)
  obtain ⟨p, hp⟩ := h
  exact ⟨p.1, p.2, fun x δ => hp (x, δ)⟩

/-- **A minimizer exists.** -/
theorem exists_isMinimizer (hN : Even N) (hκ : 0 < κ) :
    ∃ x δ, IsMinimizer κ b (alternating x δ : ZMod N → ℝ) := by
  obtain ⟨x, δ, h⟩ := exists_forall_chainEnergy_le (N := N) (b := b) hκ
  refine ⟨x, δ, fun w => ?_⟩
  obtain ⟨x', δ', h'⟩ := exists_alternating_le hN hκ.le w
  rw [peierlsEnergy_alternating hN] at h' ⊢
  exact (h x' δ').trans h'

/-! ### The gap -/

/-- The bands of the chain `x + (-1)^i δ` are those of the chain with the alternating hoppings
`x + δ` and `x - δ`, with the momentum `2k` of the cell of two sites. -/
theorem norm_chainFactor_eq (x δ k : ℝ) :
    ‖chainFactor (x + δ) (x - δ) (2 * k)‖ = 2 * bandEnergy x δ k := by
  have h0 : 0 ≤ 2 * bandEnergy x δ k := mul_nonneg two_pos.le (bandEnergy_nonneg _ _ _)
  refine (sq_eq_sq₀ (norm_nonneg _) h0).1 ?_
  rw [four_mul_sq_bandEnergy, chainFactor, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  linear_combination (x - δ) ^ 2 * Real.sin_sq_add_cos_sq (2 * k)

/-- **The band gap** of the chain `x + (-1)^i δ`: the bands `±2 √(x² cos² k + δ² sin² k)` come as
close as `4 min(|x|, |δ|)`. -/
theorem isLeast_bandGap (x δ : ℝ) :
    IsLeast (Set.range fun k => 2 * (2 * bandEnergy x δ k)) (4 * min |x| |δ|) := by
  have h := isLeast_norm_chainFactor (x + δ) (x - δ)
  have he : |(|x + δ| - |x - δ|)| = 2 * min |x| |δ| := by
    refine (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg two_pos.le
      (le_min (abs_nonneg _) (abs_nonneg _)))).1 ?_
    have hprod : |x + δ| * |x - δ| = |x ^ 2 - δ ^ 2| := by
      rw [← abs_mul]
      congr 1
      ring
    have e : (|x + δ| - |x - δ|) ^ 2 = 2 * x ^ 2 + 2 * δ ^ 2 - 2 * |x ^ 2 - δ ^ 2| := by
      rw [sub_sq, sq_abs, sq_abs, mul_assoc, hprod]
      ring
    rw [sq_abs, e]
    rcases le_total |δ| |x| with h | h
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 (sq_le_sq.2 h)), mul_pow, sq_abs]
      ring
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 (sq_le_sq.2 h)), mul_pow, sq_abs]
      ring
  have e : 4 * min |x| |δ| = 2 * |(|x + δ| - |x - δ|)| := by
    rw [he]
    ring
  rw [e]
  constructor
  · obtain ⟨θ, hθ⟩ := h.1
    refine ⟨θ / 2, ?_⟩
    dsimp only at hθ ⊢
    rw [← norm_chainFactor_eq, mul_div_cancel₀ θ two_ne_zero, hθ]
  · rintro _ ⟨k, rfl⟩
    dsimp only
    rw [← norm_chainFactor_eq]
    exact mul_le_mul_of_nonneg_left (h.2 ⟨_, rfl⟩) two_pos.le

/-! ### The distortion -/

/-- If `4 ∣ N`, the momenta `π/2` and `3π/2` occur, and their levels gain `4 |δ|`. -/
private theorem four_mul_abs_le (hN : 4 ∣ N) (x δ : ℝ) :
    4 * |δ| ≤ ∑ k : ZMod N, 2 * bandEnergy x δ (momentum k)
      - ∑ k : ZMod N, 2 * bandEnergy x 0 (momentum k) := by
  obtain ⟨n, hn⟩ := hN
  have hN0 := NeZero.ne N
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  have hmom : ∀ j : ℕ, j < 4 → momentum ((j * n : ℕ) : ZMod N) = j * (π / 2) := by
    intro j hj
    have hlt : j * n < N := by
      rw [hn]
      exact Nat.mul_lt_mul_of_pos_right hj (by lia)
    rw [momentum, ZMod.val_natCast_of_lt hlt, hn]
    push_cast
    field_simp
    ring
  set f : ZMod N → ℝ := fun k =>
    2 * bandEnergy x δ (momentum k) - 2 * bandEnergy x 0 (momentum k) with hf
  have hf0 : ∀ k, 0 ≤ f k := by
    intro k
    refine sub_nonneg.2 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) two_pos.le)
    have := mul_nonneg (sq_nonneg δ) (sq_nonneg (Real.sin (momentum k)))
    linarith
  have hval : ∀ k : ZMod N, Real.cos (momentum k) = 0 → Real.sin (momentum k) ^ 2 = 1 →
      f k = 2 * |δ| := by
    intro k hc hs
    simp [hf, bandEnergy, hc, hs, Real.sqrt_sq_eq_abs]
  have hne : ((1 * n : ℕ) : ZMod N) ≠ ((3 * n : ℕ) : ZMod N) := by
    intro h
    have h' := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by lia), ZMod.val_natCast_of_lt (by lia)] at h'
    lia
  have h1 : f ((1 * n : ℕ) : ZMod N) = 2 * |δ| := by
    have h : momentum ((1 * n : ℕ) : ZMod N) = π / 2 :=
      (hmom 1 (by norm_num)).trans (by rw [Nat.cast_one, one_mul])
    exact hval _ (by rw [h, Real.cos_pi_div_two]) (by rw [h, Real.sin_pi_div_two, one_pow])
  have h3 : f ((3 * n : ℕ) : ZMod N) = 2 * |δ| := by
    have h := hmom 3 (by norm_num)
    have e : ((3 : ℕ) : ℝ) * (π / 2) = π / 2 + π := by
      push_cast
      ring
    rw [e] at h
    refine hval _ (by rw [h, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]) ?_
    rw [h, Real.sin_add_pi, Real.sin_pi_div_two, neg_one_sq]
  have h := sum_le_univ_sum_of_nonneg (s := {((1 * n : ℕ) : ZMod N), ((3 * n : ℕ) : ZMod N)}) hf0
  rw [sum_pair hne, h1, h3, hf, sum_sub_distrib] at h
  linarith

/-- **For `4 ∣ N` the chain is dimerized**: whatever the stiffness, a minimizer is not uniform. -/
theorem apply_zero_ne_apply_one_of_isMinimizer (hN : 4 ∣ N) (hκ : 0 < κ) (hb : 0 < b)
    {w : ZMod N → ℝ} (hw : IsMinimizer κ b w) : w 0 ≠ w 1 := by
  have heven : Even N := even_iff_two_dvd.2 ((by norm_num : (2 : ℕ) ∣ 4).trans hN)
  obtain ⟨x, δ, rfl⟩ := eq_alternating_of_isMinimizer heven hκ hb.ne' hw
  intro h
  have h1 : altSign (1 : ZMod N) = -1 := by
    have h := altSign_add_one heven (0 : ZMod N)
    rwa [zero_add, altSign_zero] at h
  have hδ : δ = 0 := by
    simp only [alternating, altSign_zero, h1] at h
    linarith
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  set d := 4 / (κ * N) with hd
  have hd0 : 0 < d := by positivity
  have h2 := hw (alternating x d)
  rw [peierlsEnergy_alternating heven, peierlsEnergy_alternating heven, hδ, chainEnergy,
    chainEnergy] at h2
  have h3 := four_mul_abs_le hN x d
  rw [abs_of_pos hd0] at h3
  have h4 : (N : ℝ) * (κ / 2 * d ^ 2) = 2 * d := by
    rw [hd]
    field_simp
    ring
  have e : (N : ℝ) * (κ / 2 * ((x - b) ^ 2 + d ^ 2))
      = N * (κ / 2 * ((x - b) ^ 2 + 0 ^ 2)) + N * (κ / 2 * d ^ 2) := by ring
  rw [e, h4] at h2
  linarith

end PhysicsMath.CondensedMatter.PeierlsInstability

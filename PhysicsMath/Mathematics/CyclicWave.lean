module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import PhysicsMath.Mathematics.CyclicSums

/-!
# Waves that run around a cycle

On every bond `i → i + 1` of a cycle there are two positive numbers `F i`, `G i` with the same
difference `J > 0`, and on every site a weight `m i > 0`. A complex function `u ≠ 0` satisfies
`F (i+1) (u (i+2) - u (i+1)) - G i (u (i+1) - u i) = λ m (i+1) u (i+1)` with `Im λ > 0`. Then `u`
has no zero, it turns in the positive sense on every bond, and `Re λ < 0`. Pure mathematics; no
physical assumption is used.

## Main definitions
- `IsCyclicWave F G m J lam u`
- `bondRatio u i = u (i + 1) / u i`

## Main results
- `IsCyclicWave.ne_zero_apply`, `IsCyclicWave.bondRatio_im_pos`
- `IsCyclicWave.re_neg`
- `IsCyclicWave.prod_bondRatio`
-/

@[expose] public section

open Complex Finset
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

variable {N : ℕ}

/-- A solution `u ≠ 0` of the wave equation on a cycle with the circulation `F i - G i = J > 0` and
`Im λ > 0`. -/
structure IsCyclicWave (F G m : ZMod N → ℝ) (J : ℝ) (lam : ℂ) (u : ZMod N → ℂ) : Prop where
  F_pos : ∀ i, 0 < F i
  G_pos : ∀ i, 0 < G i
  m_pos : ∀ i, 0 < m i
  J_pos : 0 < J
  /-- The circulation is the same on every bond. -/
  sub_eq : ∀ i, F i - G i = J
  im_pos : 0 < lam.im
  ne_zero : u ≠ 0
  /-- The wave equation at the site `i + 1`. -/
  eq : ∀ i, F (i + 1) * (u (i + 1 + 1) - u (i + 1)) - G i * (u (i + 1) - u i)
    = lam * m (i + 1) * u (i + 1)

/-- The factor by which `u` changes on the bond `i → i + 1`. -/
noncomputable def bondRatio (u : ZMod N → ℂ) (i : ZMod N) : ℂ := u (i + 1) / u i

namespace IsCyclicWave

variable {F G m : ZMod N → ℝ} {J : ℝ} {lam : ℂ} {u : ZMod N → ℂ}

/-- The imaginary part of the wave equation multiplied with the conjugate of `u`. -/
theorem cross_succ (h : IsCyclicWave F G m J lam u) (i : ZMod N) :
    F (i + 1) * (conj (u (i + 1)) * u (i + 1 + 1)).im
      = G i * (conj (u i) * u (i + 1)).im + lam.im * m (i + 1) * normSq (u (i + 1)) := by
  have h1 := h.eq i
  have hr := congrArg re h1
  have hi := congrArg im h1
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
    add_zero, mul_zero] at hr hi
  simp only [mul_im, conj_re, conj_im, normSq_apply]
  linear_combination (u (i + 1)).re * hi - (u (i + 1)).im * hr

/-- The real part of the wave equation multiplied with the conjugate of `u`. -/
theorem dot_succ (h : IsCyclicWave F G m J lam u) (i : ZMod N) :
    F (i + 1) * ((conj (u (i + 1)) * u (i + 1 + 1)).re - normSq (u (i + 1)))
      + G i * ((conj (u (i + 1)) * u i).re - normSq (u (i + 1)))
      = lam.re * m (i + 1) * normSq (u (i + 1)) := by
  have h1 := h.eq i
  have hr := congrArg re h1
  have hi := congrArg im h1
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
    add_zero, mul_zero] at hr hi
  simp only [mul_re, conj_re, conj_im, normSq_apply]
  linear_combination (u (i + 1)).re * hr + (u (i + 1)).im * hi

variable [NeZero N]

theorem cross_nonneg (h : IsCyclicWave F G m J lam u) (i : ZMod N) :
    0 ≤ (conj (u i) * u (i + 1)).im := by
  obtain ⟨k, hk⟩ := Finite.exists_min fun i => F i * (conj (u i) * u (i + 1)).im
  have hs := h.cross_succ (k - 1)
  rw [sub_add_cancel] at hs
  have h1 := hk (k - 1)
  rw [sub_add_cancel] at h1
  have h2 : 0 ≤ lam.im * m k * normSq (u k) :=
    mul_nonneg (mul_pos h.im_pos (h.m_pos k)).le (normSq_nonneg _)
  have h3 : 0 ≤ (conj (u (k - 1)) * u k).im := by
    by_contra h3
    have h4 := mul_neg_of_pos_of_neg h.J_pos (not_le.1 h3)
    rw [← h.sub_eq (k - 1)] at h4
    linarith
  have h5 : 0 ≤ F k * (conj (u k) * u (k + 1)).im := by
    rw [hs]
    exact add_nonneg (mul_nonneg (h.G_pos _).le h3) h2
  exact nonneg_of_mul_nonneg_right (h5.trans (hk i)) (h.F_pos i)

/-- **The wave turns in the positive sense on every bond.** -/
theorem cross_pos (h : IsCyclicWave F G m J lam u) (i : ZMod N) :
    0 < (conj (u i) * u (i + 1)).im := by
  refine lt_of_le_of_ne (h.cross_nonneg i) fun hi => h.ne_zero ?_
  have key : ∀ j, (conj (u (j + 1)) * u (j + 1 + 1)).im = 0 →
      (conj (u j) * u (j + 1)).im = 0 ∧ u (j + 1) = 0 := fun j hj => by
    have h1 := h.cross_succ j
    have h2 := mul_nonneg (h.G_pos j).le (h.cross_nonneg j)
    have h3 := mul_pos h.im_pos (h.m_pos (j + 1))
    have h4 := mul_nonneg h3.le (normSq_nonneg (u (j + 1)))
    rw [hj, mul_zero] at h1
    exact ⟨(mul_eq_zero.1 (by linarith : G j * _ = 0)).resolve_left (h.G_pos j).ne',
      normSq_eq_zero.1 ((mul_eq_zero.1 (by linarith : lam.im * m (j + 1) * _ = 0)).resolve_left
        h3.ne')⟩
  have hall := forall_of_cyclic_step_back (P := fun j => (conj (u j) * u (j + 1)).im = 0) hi.symm
    fun j hj => (key j hj).1
  funext j
  have := (key (j - 1) (by rw [sub_add_cancel]; exact hall j)).2
  rwa [sub_add_cancel] at this

/-- The wave has no zero. -/
theorem ne_zero_apply (h : IsCyclicWave F G m J lam u) (i : ZMod N) : u i ≠ 0 := fun h0 => by
  have := h.cross_pos i
  rw [h0, map_zero, zero_mul, zero_im] at this
  exact this.false

theorem bondRatio_eq (h : IsCyclicWave F G m J lam u) (i : ZMod N) :
    bondRatio u i = conj (u i) * u (i + 1) * ((normSq (u i))⁻¹ : ℝ) := by
  have h0 : conj (u i) ≠ 0 := (map_ne_zero _).2 (h.ne_zero_apply i)
  have := h.ne_zero_apply i
  rw [bondRatio, ofReal_inv, normSq_eq_conj_mul_self]
  field_simp

theorem bondRatio_im_pos (h : IsCyclicWave F G m J lam u) (i : ZMod N) :
    0 < (bondRatio u i).im := by
  rw [h.bondRatio_eq, im_mul_ofReal]
  exact mul_pos (h.cross_pos i) (inv_pos.2 (normSq_pos.2 (h.ne_zero_apply i)))

/-- The factors around the cycle multiply to `1`. -/
theorem prod_bondRatio (h : IsCyclicWave F G m J lam u) : ∏ i, bondRatio u i = 1 := by
  simp only [bondRatio]
  rw [prod_div_distrib, prod_cyclic_succ,
    div_self (prod_ne_zero_iff.2 fun i _ => h.ne_zero_apply i)]

/-- **The wave decays**: `Re λ < 0`. -/
theorem re_neg (h : IsCyclicWave F G m J lam u) : lam.re < 0 := by
  obtain ⟨k, hk⟩ := Finite.exists_max fun i => normSq (u i)
  have hs := h.dot_succ (k - 1)
  rw [sub_add_cancel] at hs
  have hpos := normSq_pos.2 (h.ne_zero_apply k)
  have h1 : ∀ z : ℂ, normSq z ≤ normSq (u k) → (conj (u k) * z).re ≤ normSq (u k) := fun z hz => by
    have h2 := normSq_nonneg (u k - z)
    rw [normSq_sub] at h2
    have h3 : (u k * conj z).re = (conj (u k) * z).re := by
      simp only [mul_re, conj_re, conj_im]
      ring
    linarith
  have h2 : (conj (u k) * u (k + 1)).re < normSq (u k) := by
    refine lt_of_le_of_ne (h1 _ (hk _)) fun he => ?_
    have h3 : normSq (conj (u k) * u (k + 1)) = normSq (u k) * normSq (u (k + 1)) := by
      rw [normSq_mul, normSq_conj]
    rw [normSq_apply (conj (u k) * u (k + 1)), he] at h3
    have h4 := mul_le_mul_of_nonneg_left (hk (k + 1)) hpos.le
    have h5 := mul_pos (h.cross_pos k) (h.cross_pos k)
    linarith
  have h3 := mul_neg_of_pos_of_neg (h.F_pos k) (sub_neg.2 h2)
  have h4 := mul_nonpos_of_nonneg_of_nonpos (h.G_pos (k - 1)).le
    (sub_nonpos.2 (h1 _ (hk (k - 1))))
  have h5 : lam.re * (m k * normSq (u k)) < 0 := by
    rw [← mul_assoc]
    linarith
  exact neg_of_mul_neg_left h5 (mul_pos (h.m_pos k) hpos).le

end IsCyclicWave

end PhysicsMath.Mathematics

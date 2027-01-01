module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecificLimits.Normed
public import PhysicsMath.Mathematics.CyclicWave

/-!
# The factors of a wave on a cycle as functions of the exponent

For a wave with the exponent `z` on a cycle (`CyclicWave.lean`) the factors `r i = u (i+1) / u i`
solve `F (i+1) (r (i+1) - 1) = G i (1 - 1 / r i) + z m (i+1)`. Here this equation is solved for
every `z` in the upper half-plane, without the condition `∏ r i = 1`: there is exactly one solution
with `Im (r i) > 0` on all bonds, and it is a holomorphic function of `z`.

The equation determines each factor from the one before. This step maps the upper half-plane into
itself and contracts the hyperbolic distance, `|r - s|² / (Im r Im s)`, by a factor that is smaller
than one uniformly on bounded sets of `z` with a positive distance from the real axis. So the
iteration converges locally uniformly. Near `z = 0` it stays close to the constant wave `r i = 1`,
because `G i < F i`. Pure mathematics; no physical assumption is used.

## Main definitions
- `IsCirculation F G m J`: the numbers on the bonds and sites
- `IsCyclicRatio F G m z r`: the equation for the factors

## Main results
- `ratio_step_contraction`: **one step contracts the hyperbolic distance**
- `IsCyclicRatio.unique`: the factors are determined by the exponent
- `exists_ratioFunctions`: **the factors exist and are holomorphic functions of the exponent**, with
  `r i z = 1 + O(z)` at `0`
-/

@[expose] public section

open Complex Filter Finset Topology

namespace PhysicsMath.Mathematics

variable {N : ℕ} {F G m : ZMod N → ℝ} {J : ℝ} {z : ℂ}

/-- Positive numbers `F i`, `G i` on the bonds of a cycle with the same difference `J > 0` on every
bond, and positive weights `m i` on the sites. -/
structure IsCirculation (F G m : ZMod N → ℝ) (J : ℝ) : Prop where
  F_pos : ∀ i, 0 < F i
  G_pos : ∀ i, 0 < G i
  m_pos : ∀ i, 0 < m i
  J_pos : 0 < J
  /-- The circulation is the same on every bond. -/
  sub_eq : ∀ i, F i - G i = J

/-- The factors `r i = u (i + 1) / u i` of a wave with the exponent `z` that turns in the positive
sense on every bond; the product of the factors around the cycle is arbitrary. -/
def IsCyclicRatio (F G m : ZMod N → ℝ) (z : ℂ) (r : ZMod N → ℂ) : Prop :=
  ∀ i, 0 < (r i).im ∧ F (i + 1) * (r (i + 1) - 1) = G i * (1 - (r i)⁻¹) + z * m (i + 1)

/-- The imaginary part of the equation for the factors at one site. -/
theorem im_ratio_step {f g μ : ℝ} {r r' : ℂ} (h : f * (r' - 1) = g * (1 - r⁻¹) + z * μ) :
    f * r'.im = g * (r.im / normSq r) + z.im * μ := by
  have hi := congrArg im h
  simp only [sub_im, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, mul_zero, inv_im,
    one_im, sub_zero, zero_sub] at hi
  rw [hi]
  ring

/-- **One step is a contraction** for the hyperbolic distance of two factors. -/
theorem ratio_step_contraction {f g μ : ℝ} (hf : 0 < f) (hg : 0 < g) (hμ : 0 < μ) (hz : 0 < z.im)
    {r r' s s' : ℂ} (hr : 0 < r.im) (hs : 0 < s.im) (h : f * (r' - 1) = g * (1 - r⁻¹) + z * μ)
    (h' : f * (s' - 1) = g * (1 - s⁻¹) + z * μ) :
    (1 + z.im * μ * r.im / g) * (normSq (r' - s') / (r'.im * s'.im))
      ≤ normSq (r - s) / (r.im * s.im) := by
  have hne : ∀ {r : ℂ}, 0 < r.im → r ≠ 0 := fun h h0 => by simp [h0] at h
  have hr0 := hne hr
  have hs0 := hne hs
  have hnr := normSq_pos.2 hr0
  have hns := normSq_pos.2 hs0
  have e1 : f ^ 2 * normSq (r' - s') = g ^ 2 * (normSq (r - s) / (normSq r * normSq s)) := by
    have h1 : f * (r' - s') = g * ((r - s) / (r * s)) := by
      field_simp
      field_simp at h h'
      linear_combination s * h - r * h'
    have h2 := congrArg normSq h1
    rw [normSq_mul, normSq_mul, normSq_ofReal, normSq_ofReal, normSq_div, normSq_mul] at h2
    linear_combination h2
  have e2 := im_ratio_step h
  have e3 := im_ratio_step h'
  have h1 : g * (r.im / normSq r) * (1 + z.im * μ * r.im / g) ≤ f * r'.im := by
    have h3 : r.im ^ 2 / normSq r ≤ 1 := by
      rw [div_le_one hnr, normSq_apply]
      nlinarith [mul_self_nonneg r.re]
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos hz hμ).le
    rw [e2, mul_add, mul_one]
    refine add_le_add_right (le_of_eq_of_le ?_ (h4.trans_eq (mul_one _))) _
    field_simp
  have h2 : g * (s.im / normSq s) ≤ f * s'.im := by
    rw [e3]
    linarith [mul_pos hz hμ]
  have hr' : 0 < r'.im := by
    refine pos_of_mul_pos_right (lt_of_lt_of_le ?_ h1) hf.le
    positivity
  have hs' : 0 < s'.im := by
    refine pos_of_mul_pos_right (lt_of_lt_of_le ?_ h2) hf.le
    positivity
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h3 (normSq_nonneg (r - s))
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_of_mul_le_mul_left ?_ (pow_pos hf 2)
  calc f ^ 2 * ((1 + z.im * μ * r.im / g) * normSq (r' - s') * (r.im * s.im))
      = (1 + z.im * μ * r.im / g) * (f ^ 2 * normSq (r' - s')) * (r.im * s.im) := by ring
    _ = normSq (r - s) * (g * (r.im / normSq r) * (1 + z.im * μ * r.im / g)
          * (g * (s.im / normSq s))) := by
        rw [e1]
        field_simp
    _ ≤ normSq (r - s) * (f * r'.im * (f * s'.im)) := h4
    _ = f ^ 2 * (normSq (r - s) * (r'.im * s'.im)) := by ring

variable [NeZero N]

/-- **The factors are determined by the exponent.** -/
theorem IsCyclicRatio.unique (h : IsCirculation F G m J) (hz : 0 < z.im) {r s : ZMod N → ℂ}
    (hr : IsCyclicRatio F G m z r) (hs : IsCyclicRatio F G m z s) : r = s := by
  obtain ⟨k, hk⟩ := Finite.exists_max fun i => normSq (r i - s i) / ((r i).im * (s i).im)
  have h1 := ratio_step_contraction (h.F_pos _) (h.G_pos (k - 1)) (h.m_pos _) hz (hr (k - 1)).1
    (hs (k - 1)).1 (hr (k - 1)).2 (hs (k - 1)).2
  have h2 := hk (k - 1)
  rw [sub_add_cancel] at h1
  have h3 : 0 < z.im * m k * (r (k - 1)).im / G (k - 1) :=
    div_pos (mul_pos (mul_pos hz (h.m_pos k)) (hr (k - 1)).1) (h.G_pos _)
  have h4 : normSq (r k - s k) / ((r k).im * (s k).im) ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (a := z.im * m k * (r (k - 1)).im / G (k - 1)) ?_ h3
    linarith
  funext i
  have h5 := mul_pos (hr i).1 (hs i).1
  have h6 := (div_le_iff₀ h5).1 ((hk i).trans h4)
  rw [zero_mul] at h6
  exact sub_eq_zero.1 (normSq_eq_zero.1 (le_antisymm h6 (normSq_nonneg _)))

/-- The iteration of the equation for the factors, which starts with the value of the constant wave
on the bond before the site `0`. -/
noncomputable def ratioIter (F G m : ZMod N → ℝ) (z : ℂ) : ℕ → ℂ
  | 0 => 1 + z * m 0 / F 0
  | n + 1 => 1 + (G n * (1 - (ratioIter F G m z n)⁻¹) + z * m (n + 1)) / F (n + 1)

private theorem exists_le_of_pos {f : ZMod N → ℝ} (hf : ∀ i, 0 < f i) : ∃ a, 0 < a ∧ ∀ i, a ≤ f i :=
  let ⟨k, hk⟩ := Finite.exists_min f
  ⟨f k, hf k, hk⟩

omit [NeZero N] in
theorem ratioIter_zero (h : IsCirculation F G m J) (z : ℂ) :
    F 0 * (ratioIter F G m z 0 - 1) = z * m 0 := by
  have := ofReal_ne_zero.2 (h.F_pos 0).ne'
  rw [ratioIter]
  field_simp
  ring

omit [NeZero N] in
theorem ratioIter_succ (h : IsCirculation F G m J) (z : ℂ) (n : ℕ) :
    F (n + 1) * (ratioIter F G m z (n + 1) - 1)
      = G n * (1 - (ratioIter F G m z n)⁻¹) + z * m (n + 1) := by
  have := ofReal_ne_zero.2 (h.F_pos (n + 1)).ne'
  rw [ratioIter, add_sub_cancel_left, mul_div_cancel₀ _ this]

omit [NeZero N] in
private theorem le_im_ratioIter (h : IsCirculation F G m J) {a : ℝ} (ha0 : 0 < a)
    (ha : ∀ i, a ≤ m i / F i) (hz : 0 < z.im) (n : ℕ) : z.im * a ≤ (ratioIter F G m z n).im := by
  have key : ∀ (i : ZMod N) (r : ℂ), z.im * m i ≤ F i * r.im → z.im * a ≤ r.im := fun i r hr => by
    have h1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ (h.F_pos i)).1 (ha i)) hz.le
    exact le_of_mul_le_mul_left (by linarith) (h.F_pos i)
  induction n with
  | zero =>
    have h1 := congrArg im (ratioIter_zero h z)
    simp only [mul_im, sub_im, one_im, ofReal_re, ofReal_im, zero_mul, add_zero, mul_zero,
      sub_zero, zero_add] at h1
    exact key 0 _ h1.ge
  | succ n ih =>
    refine key (n + 1) _ ?_
    rw [im_ratio_step (ratioIter_succ h z n)]
    exact le_add_of_nonneg_left (mul_nonneg (h.G_pos _).le
      (div_nonneg ((mul_pos hz ha0).le.trans ih) (normSq_nonneg _)))

private theorem ratioIter_im_pos (h : IsCirculation F G m J) (hz : 0 < z.im) (n : ℕ) :
    0 < (ratioIter F G m z n).im := by
  obtain ⟨a, ha0, ha⟩ := exists_le_of_pos fun i => div_pos (h.m_pos i) (h.F_pos i)
  exact (mul_pos hz ha0).trans_le (le_im_ratioIter h ha0 ha hz n)

private theorem differentiableOn_ratioIter (h : IsCirculation F G m J) (n : ℕ) :
    DifferentiableOn ℂ (fun z => ratioIter F G m z n) {z | 0 < z.im} := by
  induction n with
  | zero =>
    simp only [ratioIter]
    fun_prop
  | succ n ih =>
    simp only [ratioIter]
    have h1 : DifferentiableOn ℂ (fun z => (ratioIter F G m z n)⁻¹) {z | 0 < z.im} :=
      ih.inv fun z hz h0 => by
        have := ratioIter_im_pos h hz n
        rw [h0, zero_im] at this
        exact this.false
    fun_prop

/-- The iterates are bounded, uniformly for `z` in a bounded set with a positive distance from
the real axis. -/
private theorem exists_norm_ratioIter_le (h : IsCirculation F G m J) {p : ℝ} (hp0 : 0 < p)
    (B : ℝ) : ∃ D : ℝ, ∀ z : ℂ, ‖z‖ < B → (∀ n, p ≤ (ratioIter F G m z n).im) →
      ∀ n, ‖ratioIter F G m z n‖ ≤ D := by
  obtain ⟨k, hk⟩ := Finite.exists_max fun i : ZMod N =>
    1 + (G i * (1 + p⁻¹) + B * m (i + 1)) / F (i + 1)
  refine ⟨1 + (G k * (1 + p⁻¹) + B * m (k + 1)) / F (k + 1), fun z hzB hlow n => ?_⟩
  have key : ∀ (i : ZMod N) (r w : ℂ), F (i + 1) * (r - 1) = w + z * m (i + 1) →
      ‖w‖ ≤ G i * (1 + p⁻¹) → ‖r‖ ≤ 1 + (G k * (1 + p⁻¹) + B * m (k + 1)) / F (k + 1) :=
    fun i r w h1 h2 => by
      have hF := h.F_pos (i + 1)
      have h3 : F (i + 1) * ‖r - 1‖ ≤ G i * (1 + p⁻¹) + B * m (i + 1) := by
        have h4 := congrArg norm h1
        rw [norm_mul, norm_real, Real.norm_of_nonneg hF.le] at h4
        rw [h4]
        refine (norm_add_le _ _).trans (add_le_add h2 ?_)
        rw [norm_mul, norm_real, Real.norm_of_nonneg (h.m_pos _).le]
        exact mul_le_mul_of_nonneg_right hzB.le (h.m_pos _).le
      have h5 : ‖r‖ ≤ 1 + ‖r - 1‖ := by
        have := norm_add_le 1 (r - 1)
        rwa [add_sub_cancel, norm_one] at this
      refine h5.trans ((add_le_add_right ?_ 1).trans (hk i))
      rwa [le_div_iff₀ hF, mul_comm]
  cases n with
  | zero =>
    refine key (-1) _ 0 ?_ ?_
    · rw [neg_add_cancel, zero_add, ratioIter_zero h]
    · rw [norm_zero]
      exact mul_nonneg (h.G_pos _).le (by positivity)
  | succ n =>
    refine key n _ _ (ratioIter_succ h z n) ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg (h.G_pos _).le]
    refine mul_le_mul_of_nonneg_left ?_ (h.G_pos _).le
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_inv]
    exact add_le_add_right (inv_anti₀ hp0 ((hlow n).trans ((le_abs_self _).trans
      (abs_im_le_norm _)))) 1

/-- Two sequences in the strip `p ≤ Im`, bounded imaginary parts, whose hyperbolic distance
shrinks by the factor `Q⁻¹` in every step approach each other like `√Q⁻¹ ^ n`. -/
private theorem norm_sub_le_of_contraction {x y : ℕ → ℂ} {p D Q : ℝ} (hp : 0 < p) (hQ : 0 < Q)
    (hx : ∀ n, p ≤ (x n).im ∧ (x n).im ≤ D) (hy : ∀ n, p ≤ (y n).im ∧ (y n).im ≤ D)
    (h : ∀ n, Q * (normSq (x (n + 1) - y (n + 1)) / ((x (n + 1)).im * (y (n + 1)).im))
      ≤ normSq (x n - y n) / ((x n).im * (y n).im)) (n : ℕ) :
    ‖x n - y n‖ ≤ D / p * ‖x 0 - y 0‖ * √Q⁻¹ ^ n := by
  set δ : ℕ → ℝ := fun n => normSq (x n - y n) / ((x n).im * (y n).im) with hδ
  have hD : 0 ≤ D := hp.le.trans ((hx 0).1.trans (hx 0).2)
  have him : ∀ n, 0 < (x n).im * (y n).im := fun n =>
    mul_pos (hp.trans_le (hx n).1) (hp.trans_le (hy n).1)
  have hδn : δ n ≤ δ 0 * Q⁻¹ ^ n := by
    induction n with
    | zero => rw [pow_zero, mul_one]
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hQ, mul_comm]
      exact (h n).trans ih
  have hδ0 : δ 0 ≤ ‖x 0 - y 0‖ ^ 2 / (p * p) := by
    simp only [hδ]
    rw [normSq_eq_norm_sq]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hp hp)
      (mul_le_mul (hx 0).1 (hy 0).1 hp.le (hp.le.trans (hx 0).1))
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [← normSq_eq_norm_sq]
  refine ((div_le_iff₀ (him n)).1 hδn).trans ?_
  have h3 : 0 ≤ Q⁻¹ ^ n := by positivity
  calc δ 0 * Q⁻¹ ^ n * ((x n).im * (y n).im)
      ≤ ‖x 0 - y 0‖ ^ 2 / (p * p) * Q⁻¹ ^ n * (D * D) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hδ0 h3)
          (mul_le_mul (hx n).2 (hy n).2 (hp.le.trans (hy n).1) hD) (him n).le (by positivity)
    _ = (D / p * ‖x 0 - y 0‖ * √Q⁻¹ ^ n) ^ 2 := by
        have h4 : (√Q⁻¹ ^ n) ^ 2 = Q⁻¹ ^ n := by
          rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (inv_nonneg.2 hQ.le)]
        rw [mul_pow (D / p * _), h4]
        ring

/-- **The iteration converges like a geometric series**, uniformly on bounded sets with a positive
distance from the real axis. -/
private theorem exists_ratioIter_bound (h : IsCirculation F G m J) {η B : ℝ} (hη : 0 < η) :
    ∃ K q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ z : ℂ, η < z.im → ‖z‖ < B → ∀ n,
      ‖ratioIter F G m z (n + N) - ratioIter F G m z n‖ ≤ K * q ^ n := by
  obtain ⟨a, ha0, ha⟩ := exists_le_of_pos fun i => div_pos (h.m_pos i) (h.F_pos i)
  obtain ⟨b, hb0, hb⟩ := exists_le_of_pos fun i => div_pos (h.m_pos (i + 1)) (h.G_pos i)
  set p := η * a with hp
  have hp0 : 0 < p := mul_pos hη ha0
  obtain ⟨D, hD⟩ := exists_norm_ratioIter_le h hp0 B
  set Q := 1 + η * b * p with hQ
  have hQ1 : 1 < Q := lt_add_of_pos_right _ (by positivity)
  have hQ0 : 0 < Q := by linarith
  refine ⟨D / p * (2 * D), √Q⁻¹, Real.sqrt_nonneg _, ?_, fun z hzη hzB n => ?_⟩
  · rw [Real.sqrt_lt' one_pos, one_pow]
    exact inv_lt_one_of_one_lt₀ hQ1
  have hz : 0 < z.im := hη.trans hzη
  have hlow : ∀ n, p ≤ (ratioIter F G m z n).im := fun n =>
    (mul_le_mul_of_nonneg_right hzη.le ha0.le).trans (le_im_ratioIter h ha0 ha hz n)
  have hup := hD z hzB hlow
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hup 0)
  have him : ∀ n, (ratioIter F G m z n).im ≤ D := fun n =>
    (le_abs_self _).trans ((abs_im_le_norm _).trans (hup n))
  have hstep : ∀ n,
      Q * (normSq (ratioIter F G m z (n + 1 + N) - ratioIter F G m z (n + 1))
          / ((ratioIter F G m z (n + 1 + N)).im * (ratioIter F G m z (n + 1)).im))
        ≤ normSq (ratioIter F G m z (n + N) - ratioIter F G m z n)
          / ((ratioIter F G m z (n + N)).im * (ratioIter F G m z n).im) := fun n => by
    have e1 : ((n + N : ℕ) : ZMod N) = n := by simp
    rw [Nat.add_right_comm n 1 N]
    have h1 := ratioIter_succ h z (n + N)
    rw [e1] at h1
    have h2 := ratio_step_contraction (h.F_pos _) (h.G_pos _) (h.m_pos _) hz
      (hp0.trans_le (hlow (n + N))) (hp0.trans_le (hlow n)) h1 (ratioIter_succ h z n)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) h2
    · have h3 : η * b * p ≤ z.im * (m (n + 1) / G n) * (ratioIter F G m z (n + N)).im :=
        mul_le_mul (mul_le_mul hzη.le (hb n) hb0.le hz.le) (hlow _) hp0.le
          (mul_nonneg hz.le (hb0.le.trans (hb n)))
      rw [hQ]
      refine add_le_add_right (h3.trans_eq ?_) 1
      ring
    · exact div_nonneg (normSq_nonneg _) (mul_nonneg (hp0.le.trans (hlow _))
        (hp0.le.trans (hlow _)))
  have hsub : ‖ratioIter F G m z (0 + N) - ratioIter F G m z 0‖ ≤ 2 * D :=
    (norm_sub_le _ _).trans (by linarith [hup (0 + N), hup 0])
  refine (norm_sub_le_of_contraction (x := fun n => ratioIter F G m z (n + N))
    (y := ratioIter F G m z) hp0 hQ0 (fun n => ⟨hlow _, him _⟩) (fun n => ⟨hlow _, him _⟩)
    hstep n).trans ?_
  gcongr

/-- **Near `0` the factors stay near `1`.** -/
private theorem exists_ratioIter_sub_one_le (h : IsCirculation F G m J) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ < δ → ∀ n, ‖ratioIter F G m z n - 1‖ ≤ C * ‖z‖ := by
  obtain ⟨f, hf0, hf⟩ := exists_le_of_pos h.F_pos
  obtain ⟨k, hk⟩ := Finite.exists_max m
  obtain ⟨l, hl⟩ := Finite.exists_max fun i => G i / F i
  set g := G l / F l with hg
  have hg0 : 0 < g := div_pos (h.G_pos l) (h.F_pos l)
  have hg1 : g < 1 := (div_lt_one (h.F_pos l)).2 (by linarith [h.sub_eq l, h.J_pos])
  have hM := h.m_pos k
  have hg2 : 0 < 1 - g := sub_pos.2 hg1
  set C := m k * (1 + g) / (1 - g) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C / f, f * (1 - g) / (2 * C), by positivity, fun z hz n => ?_⟩
  rw [lt_div_iff₀ (by positivity)] at hz
  have hz0 := norm_nonneg z
  have hstep : m k * ‖z‖ = C * ‖z‖ * ((1 - g) / (1 + g)) := by
    rw [hC]
    field_simp
  have key : F n * ‖ratioIter F G m z n - 1‖ ≤ C * ‖z‖ := by
    have hmz : ∀ i, ‖z * m i‖ ≤ m k * ‖z‖ := fun i => by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (h.m_pos i).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hk i) hz0
    have hnorm : ∀ (i : ZMod N) (r : ℂ), ‖F i * (r - 1)‖ = F i * ‖r - 1‖ := fun i r => by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (h.F_pos i).le]
    induction n with
    | zero =>
      rw [← hnorm, Nat.cast_zero, ratioIter_zero h]
      refine (hmz 0).trans (hstep.trans_le (mul_le_of_le_one_right (by positivity) ?_))
      rw [div_le_one (by positivity)]
      linarith
    | succ n ih =>
      set r := ratioIter F G m z n with hr
      have hF := h.F_pos n
      have h1 : ‖r - 1‖ ≤ (1 - g) / 2 := by
        have h2 := mul_le_mul_of_nonneg_right (hf n) (norm_nonneg (r - 1))
        refine le_of_mul_le_mul_left ?_ hf0
        linarith
      have h2 : (1 + g) / 2 ≤ ‖r‖ := by
        have := norm_sub_le r (r - 1)
        rw [sub_sub_cancel, norm_one] at this
        linarith
      have hr0 : 0 < ‖r‖ := lt_of_lt_of_le (by positivity) h2
      have h3 : ‖(G n : ℂ) * (1 - r⁻¹)‖ ≤ C * ‖z‖ * (2 * g / (1 + g)) := by
        have h4 : 1 - r⁻¹ = (r - 1) / r := by
          have := norm_pos_iff.1 hr0
          field_simp
        have h5 : G n ≤ g * F n := (div_le_iff₀ hF).1 (hl n)
        rw [norm_mul, norm_real, Real.norm_of_nonneg (h.G_pos n).le, h4, norm_div]
        calc G n * (‖r - 1‖ / ‖r‖) ≤ g * F n * (‖r - 1‖ / ((1 + g) / 2)) :=
              mul_le_mul h5 (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) h2)
                (by positivity) (by positivity)
          _ = F n * ‖r - 1‖ * (2 * g / (1 + g)) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right ih (by positivity)
      rw [Nat.cast_succ, ← hnorm, ratioIter_succ h]
      refine (norm_add_le _ _).trans ((add_le_add h3 ((hmz _).trans_eq hstep)).trans_eq ?_)
      rw [← mul_add, ← add_div]
      rw [show 2 * g + (1 - g) = 1 + g by ring, div_self (by positivity), mul_one]
  rw [div_mul_eq_mul_div, le_div_iff₀ hf0, mul_comm]
  exact (mul_le_mul_of_nonneg_right (hf n) (norm_nonneg _)).trans key

/-- The limit of every `N`-th term of the iteration, as a series. -/
private noncomputable def ratioLimit (F G m : ZMod N → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ratioIter F G m z n
    + ∑' k : ℕ, (ratioIter F G m z (n + k * N + N) - ratioIter F G m z (n + k * N))

/-- The terms of the series are bounded by a geometric series. -/
private theorem norm_term_le {K q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1)
    (h : ∀ n, ‖ratioIter F G m z (n + N) - ratioIter F G m z n‖ ≤ K * q ^ n) (n k : ℕ) :
    ‖ratioIter F G m z (n + k * N + N) - ratioIter F G m z (n + k * N)‖ ≤ |K| * q ^ k := by
  have h2 : k ≤ n + k * N :=
    (Nat.le_mul_of_pos_right k (NeZero.pos N)).trans (Nat.le_add_left _ _)
  calc _ ≤ K * q ^ (n + k * N) := h _
    _ ≤ |K| * q ^ (n + k * N) := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    _ ≤ |K| * q ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1.le h2) (abs_nonneg K)

private theorem tendsto_ratioIter (h : IsCirculation F G m J) (hz : 0 < z.im) (n : ℕ) :
    Tendsto (fun k : ℕ => ratioIter F G m z (n + k * N)) atTop (𝓝 (ratioLimit F G m n z)) := by
  obtain ⟨K, q, hq0, hq1, hK⟩ := exists_ratioIter_bound h (B := ‖z‖ + 1) (half_pos hz)
  have h1 := norm_term_le hq0 hq1 (hK z (half_lt_self hz) (lt_add_one _)) n
  have h2 := (Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hq0 hq1).mul_left |K|) h1).hasSum.tendsto_sum_nat.const_add
      (ratioIter F G m z n)
  refine h2.congr fun k => ?_
  have h3 : ∀ j, ratioIter F G m z (n + j * N + N) = ratioIter F G m z (n + (j + 1) * N) :=
    fun j => by rw [add_mul, one_mul, add_assoc]
  simp only [h3]
  rw [Finset.sum_range_sub fun j => ratioIter F G m z (n + j * N), zero_mul, add_zero,
    add_sub_cancel]

private theorem differentiableOn_ratioLimit (h : IsCirculation F G m J) (n : ℕ) :
    DifferentiableOn ℂ (ratioLimit F G m n) {z | 0 < z.im} := fun z hz => by
  obtain ⟨K, q, hq0, hq1, hK⟩ := exists_ratioIter_bound h (B := ‖z‖ + 1) (half_pos hz)
  set U : Set ℂ := {w | z.im / 2 < w.im ∧ ‖w‖ < ‖z‖ + 1} with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_norm continuous_const)
  have hUs : U ⊆ {z | 0 < z.im} := fun w hw => (half_pos hz).trans hw.1
  have hd := fun n => (differentiableOn_ratioIter h n).mono hUs
  have h1 : DifferentiableOn ℂ (ratioLimit F G m n) U :=
    (hd n).add (differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one hq0 hq1).mul_left |K|)
      (fun k => (hd (n + k * N + N)).sub (hd (n + k * N))) hUo fun k w hw =>
        norm_term_le hq0 hq1 (hK w hw.1 hw.2) n k)
  exact (h1.differentiableAt (hUo.mem_nhds ⟨half_lt_self hz, lt_add_one _⟩)).differentiableWithinAt

/-- **The factors exist for every exponent in the upper half-plane, and they are holomorphic
functions of it.** For `z → 0` they tend to the value `1` of the constant wave. -/
theorem exists_ratioFunctions (h : IsCirculation F G m J) : ∃ r : ZMod N → ℂ → ℂ,
    (∀ i, DifferentiableOn ℂ (r i) {z | 0 < z.im})
      ∧ (∀ z : ℂ, 0 < z.im → IsCyclicRatio F G m z fun i => r i z)
      ∧ ∃ C δ : ℝ, 0 < δ ∧ ∀ z : ℂ, 0 < z.im → ‖z‖ < δ → ∀ i, ‖r i z - 1‖ ≤ C * ‖z‖ := by
  refine ⟨fun i => ratioLimit F G m i.val, fun i => differentiableOn_ratioLimit h _,
    fun z hz i => ?_, ?_⟩
  · obtain ⟨a, ha0, ha⟩ := exists_le_of_pos fun i => div_pos (h.m_pos i) (h.F_pos i)
    have him : ∀ n, 0 < (ratioLimit F G m n z).im := fun n =>
      (mul_pos hz ha0).trans_le (ge_of_tendsto ((continuous_im.tendsto _).comp
        (tendsto_ratioIter h hz n)) (.of_forall fun k => le_im_ratioIter h ha0 ha hz _))
    refine ⟨him _, ?_⟩
    have hper : Function.Periodic (fun n => ratioLimit F G m n z) N := fun n => by
      refine tendsto_nhds_unique (tendsto_ratioIter h hz (n + N)) ?_
      refine ((tendsto_ratioIter h hz n).comp (tendsto_add_atTop_nat 1)).congr fun k => ?_
      simp only [Function.comp_apply]
      congr 1
      ring
    have e1 : ratioLimit F G m (i + 1).val z = ratioLimit F G m (i.val + 1) z := by
      rw [← hper.map_mod_nat (i.val + 1), ← ZMod.val_natCast, Nat.cast_add, Nat.cast_one,
        ZMod.natCast_zmod_val]
    have h1 : ratioLimit F G m i.val z ≠ 0 := fun h0 => by
      have := him i.val
      rw [h0, zero_im] at this
      exact this.false
    have h2 := ((tendsto_ratioIter h hz (i.val + 1)).sub_const 1).const_mul (F (i + 1) : ℂ)
    have h3 := ((((tendsto_ratioIter h hz i.val).inv₀ h1).const_sub 1).const_mul
      (G i : ℂ)).add_const (z * m (i + 1))
    beta_reduce
    rw [e1]
    refine tendsto_nhds_unique h2 (h3.congr fun k => ?_)
    have h4 := ratioIter_succ h z (i.val + k * N)
    have e2 : ((i.val + k * N : ℕ) : ZMod N) = i := by simp
    rw [e2] at h4
    rw [Nat.add_right_comm, h4]
  · obtain ⟨C, δ, hδ, hC⟩ := exists_ratioIter_sub_one_le h
    exact ⟨C, δ, hδ, fun z hz hzδ i => le_of_tendsto
      ((tendsto_ratioIter h hz i.val).sub_const 1).norm (.of_forall fun k => hC z hzδ _)⟩

end PhysicsMath.Mathematics

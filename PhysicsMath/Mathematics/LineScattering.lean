module

public import PhysicsMath.Mathematics.LineModes

/-!
# Scattering of waves by a potential on a line

For a real frequency `ω` a solution of `χ'' = (V(x) - ω²) χ` may behave like
`A e^{-iωx} + R e^{iωx}` at `+∞` and like `T e^{-iωx}` at `-∞`: a wave `A` comes in from the right,
`R` is reflected and `T` passes. Pure analysis; no physical assumption is used.

## Main definitions
- `IsLineScatteringWave V ω χ χ' A R T`

## Main results
- `IsLineScatteringWave.normSq_eq`: `|A|² = |R|² + |T|²`
- `IsLineScatteringWave.unique`: `A` determines `R` and `T`
- `IsLineScatteringWave.darboux`: the potentials `W² ∓ W' - k²`, `W → k` at both ends, scatter alike

## Not covered
Existence of scattering waves.
-/

@[expose] public section

open Filter Set Complex
open scoped Topology ComplexConjugate

namespace PhysicsMath.Mathematics

variable {V : ℝ → ℝ} {ω : ℝ} {χ χ' η η' : ℝ → ℂ} {A R T R' T' : ℂ}

/-- The solution `χ` is `A e^{-iωx} + R e^{iωx} + o(1)` at `+∞` and `T e^{-iωx} + o(1)` at `-∞`,
with the corresponding derivatives. -/
structure IsLineScatteringWave (V : ℝ → ℝ) (ω : ℝ) (χ χ' : ℝ → ℂ) (A R T : ℂ) : Prop
    extends IsLineMode V ω χ χ' where
  /-- The incoming and the reflected wave far to the right. -/
  right : Tendsto (fun x : ℝ => χ x - (A * exp (-(I * ω * x)) + R * exp (I * ω * x))) atTop (𝓝 0)
  /-- The derivative far to the right. -/
  right_deriv : Tendsto (fun x : ℝ => χ' x - I * ω * (R * exp (I * ω * x)
    - A * exp (-(I * ω * x)))) atTop (𝓝 0)
  /-- The transmitted wave far to the left. -/
  left : Tendsto (fun x : ℝ => χ x - T * exp (-(I * ω * x))) atBot (𝓝 0)
  /-- The derivative far to the left. -/
  left_deriv : Tendsto (fun x : ℝ => χ' x + I * ω * (T * exp (-(I * ω * x)))) atBot (𝓝 0)

private theorem norm_wave (ω x : ℝ) : ‖exp (I * ω * x)‖ = 1 := by
  rw [mul_assoc, ← ofReal_mul, norm_exp_I_mul_ofReal]

private theorem norm_wave_neg (ω x : ℝ) : ‖exp (-(I * ω * x))‖ = 1 := by
  rw [exp_neg, norm_inv, norm_wave, inv_one]

private theorem conj_wave (ω x : ℝ) : conj (exp (I * ω * x)) = exp (-(I * ω * x)) := by
  rw [← exp_conj, map_mul, map_mul, conj_I, conj_ofReal, conj_ofReal, neg_mul, neg_mul]

private theorem conj_wave_neg (ω x : ℝ) : conj (exp (-(I * ω * x))) = exp (I * ω * x) := by
  rw [← conj_wave, Complex.conj_conj]

/-- If `a - p → 0` and `b - q → 0` with `p`, `q` bounded, then `ā b - p̄ q → 0`. -/
private theorem tendsto_current {l : Filter ℝ} {a b p q : ℝ → ℂ} {P Q : ℝ}
    (ha : Tendsto (fun x => a x - p x) l (𝓝 0)) (hb : Tendsto (fun x => b x - q x) l (𝓝 0))
    (hp : ∀ x, ‖p x‖ ≤ P) (hq : ∀ x, ‖q x‖ ≤ Q) :
    Tendsto (fun x => conj (a x) * b x - conj (p x) * q x) l (𝓝 0) := by
  have hc : Tendsto (fun x => conj (a x - p x)) l (𝓝 0) := by
    have := (continuous_conj.tendsto _).comp ha
    rwa [map_zero] at this
  have bounded : ∀ {f : ℝ → ℂ} {C : ℝ}, (∀ x, ‖f x‖ ≤ C) →
      IsBoundedUnder (· ≤ ·) l (norm ∘ f) := fun h => isBoundedUnder_of ⟨_, h⟩
  have h1 := hc.zero_mul_isBoundedUnder_le (bounded hq)
  have h2 := hc.mul hb
  have h3 := hb.zero_mul_isBoundedUnder_le (bounded (f := fun x => conj (p x))
    fun x => (RCLike.norm_conj _).trans_le (hp x))
  have := (h1.add h2).add h3
  rw [mul_zero, add_zero, add_zero] at this
  refine this.congr fun x => ?_
  rw [map_sub]
  ring

namespace IsLineScatteringWave

/-- **Conservation of the current**: `|A|² = |R|² + |T|²`. -/
theorem normSq_eq (h : IsLineScatteringWave V ω χ χ' A R T) (hω : ω ≠ 0) :
    normSq A = normSq R + normSq T := by
  set J : ℝ → ℝ := fun x => (conj (χ x) * χ' x).im with hJ
  have hd : ∀ x, HasDerivAt J 0 x := by
    intro x
    have d := imCLM.hasFDerivAt.comp_hasDerivAt x ((h.hasDerivAt x).star.mul (h.equation x))
    refine d.congr_deriv ?_
    have e : star (χ' x) * χ' x + star (χ x) * (((V x : ℂ) - ω ^ 2) * χ x)
        = (normSq (χ' x) + (V x - ω ^ 2) * normSq (χ x) : ℝ) := by
      push_cast
      rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self, starRingEnd_apply, starRingEnd_apply]
      ring
    rw [imCLM_apply, e, ofReal_im]
  have const : ∀ x, J x = J 0 := fun x =>
    is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) x 0
  have nA : ∀ (z : ℂ) (x : ℝ), ‖z * exp (I * ω * x)‖ = ‖z‖ := fun z x => by
    rw [norm_mul, norm_wave, mul_one]
  have nB : ∀ (z : ℂ) (x : ℝ), ‖z * exp (-(I * ω * x))‖ = ‖z‖ := fun z x => by
    rw [norm_mul, norm_wave_neg, mul_one]
  -- the limit on the right
  have right : J 0 = ω * (normSq R - normSq A) := by
    have c := tendsto_current h.right h.right_deriv (P := ‖A‖ + ‖R‖)
      (Q := ‖(I * ω : ℂ)‖ * (‖R‖ + ‖A‖))
      (fun x => (norm_add_le _ _).trans_eq (by rw [nA, nB]))
      (fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (by rw [nA, nB]))
          (norm_nonneg _))
    have c' := (continuous_im.tendsto _).comp c
    have e : ∀ x : ℝ, (conj (χ x) * χ' x - conj (A * exp (-(I * ω * x)) + R * exp (I * ω * x))
        * (I * ω * (R * exp (I * ω * x) - A * exp (-(I * ω * x))))).im
          = J x - ω * (normSq R - normSq A) := by
      intro x
      have u : exp (I * ω * x) * exp (-(I * ω * x)) = 1 := by
        rw [← exp_add, add_neg_cancel, exp_zero]
      set p := exp (I * ω * x) with hp
      set m := exp (-(I * ω * x)) with hm
      set z := conj R * A * (m * m) with hz
      have cz : conj z = conj A * R * (p * p) := by
        rw [hz, map_mul, map_mul, map_mul, Complex.conj_conj, hm, conj_wave_neg, ← hp]
        ring
      have key : conj (A * m + R * p) * (I * ω * (R * p - A * m))
          = I * ω * ((normSq R - normSq A : ℝ) + (conj z - z)) := by
        rw [cz, hz, map_add, map_mul, map_mul]
        have cp : conj p = m := conj_wave ω x
        have cm : conj m = p := conj_wave_neg ω x
        rw [cp, cm]
        push_cast
        rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
        linear_combination (I * ω * (conj R * R - conj A * A)) * u
      have i : (conj z - z).re = 0 := by rw [sub_re, conj_re, sub_self]
      rw [sub_im, key, mul_assoc, I_mul_im, re_ofReal_mul, add_re, ofReal_re, i, add_zero]
    have t : Tendsto (fun x => J x - ω * (normSq R - normSq A)) atTop (𝓝 0) := by
      rw [zero_im] at c'
      exact c'.congr e
    have t' : Tendsto (fun _ : ℝ => J 0 - ω * (normSq R - normSq A)) atTop (𝓝 0) :=
      t.congr fun x => by rw [const]
    exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds t')
  -- the limit on the left
  have left : J 0 = -(ω * normSq T) := by
    have hl : Tendsto (fun x : ℝ => χ' x - -(I * ω * (T * exp (-(I * ω * x))))) atBot (𝓝 0) :=
      h.left_deriv.congr fun x => by rw [sub_neg_eq_add]
    have c := tendsto_current h.left hl (P := ‖T‖) (Q := ‖(I * ω : ℂ)‖ * ‖T‖)
      (fun x => (nB _ _).le)
      (fun x => by rw [norm_neg, norm_mul, nB])
    have c' := (continuous_im.tendsto _).comp c
    have e : ∀ x : ℝ, (conj (χ x) * χ' x - conj (T * exp (-(I * ω * x)))
        * -(I * ω * (T * exp (-(I * ω * x))))).im = J x - -(ω * normSq T) := by
      intro x
      have u : exp (I * ω * x) * exp (-(I * ω * x)) = 1 := by
        rw [← exp_add, add_neg_cancel, exp_zero]
      have key : conj (T * exp (-(I * ω * x))) * -(I * ω * (T * exp (-(I * ω * x))))
          = I * (-(ω * normSq T) : ℝ) := by
        rw [map_mul, conj_wave_neg]
        push_cast
        rw [normSq_eq_conj_mul_self]
        linear_combination (-(I * ω * (conj T * T))) * u
      rw [sub_im, key, I_mul_im, ofReal_re]
    have t : Tendsto (fun x => J x - -(ω * normSq T)) atBot (𝓝 0) := by
      rw [zero_im] at c'
      exact c'.congr e
    have t' : Tendsto (fun _ : ℝ => J 0 - -(ω * normSq T)) atBot (𝓝 0) :=
      t.congr fun x => by rw [const]
    exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds t')
  have := right.symm.trans left
  exact mul_left_cancel₀ hω (by linear_combination -this)

/-- Differences of scattering waves are scattering waves. -/
theorem sub {A₂ R₂ T₂ : ℂ} (h : IsLineScatteringWave V ω χ χ' A R T)
    (h' : IsLineScatteringWave V ω η η' A₂ R₂ T₂) :
    IsLineScatteringWave V ω (χ - η) (χ' - η') (A - A₂) (R - R₂) (T - T₂) := by
  refine ⟨⟨fun x => (h.hasDerivAt x).sub (h'.hasDerivAt x),
    fun x => ((h.equation x).sub (h'.equation x)).congr_deriv (by rw [Pi.sub_apply, mul_sub])⟩,
    ?_, ?_, ?_, ?_⟩
  all_goals simp only [Pi.sub_apply]
  · have := h.right.sub h'.right
    rw [sub_zero] at this
    exact this.congr fun x => by ring
  · have := h.right_deriv.sub h'.right_deriv
    rw [sub_zero] at this
    exact this.congr fun x => by ring
  · have := h.left.sub h'.left
    rw [sub_zero] at this
    exact this.congr fun x => by ring
  · have := h.left_deriv.sub h'.left_deriv
    rw [sub_zero] at this
    exact this.congr fun x => by ring

/-- Multiples of scattering waves are scattering waves. -/
theorem const_mul (h : IsLineScatteringWave V ω χ χ' A R T) (c : ℂ) :
    IsLineScatteringWave V ω (fun x => c * χ x) (fun x => c * χ' x) (c * A) (c * R) (c * T) := by
  refine ⟨⟨fun x => (h.hasDerivAt x).const_mul c,
    fun x => ((h.equation x).const_mul c).congr_deriv (by ring)⟩, ?_, ?_, ?_, ?_⟩
  · have := h.right.const_mul c
    rw [mul_zero] at this
    exact this.congr fun x => by ring
  · have := h.right_deriv.const_mul c
    rw [mul_zero] at this
    exact this.congr fun x => by ring
  · have := h.left.const_mul c
    rw [mul_zero] at this
    exact this.congr fun x => by ring
  · have := h.left_deriv.const_mul c
    rw [mul_zero] at this
    exact this.congr fun x => by ring

/-- **The incoming amplitude determines the reflected and the transmitted one.** -/
theorem unique (h : IsLineScatteringWave V ω χ χ' A R T)
    (h' : IsLineScatteringWave V ω η η' A R' T') (hω : ω ≠ 0) : R = R' ∧ T = T' := by
  have e := (h.sub h').normSq_eq hω
  rw [sub_self, map_zero] at e
  obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg (normSq_nonneg _) (normSq_nonneg _)).1 e.symm
  exact ⟨sub_eq_zero.1 (normSq_eq_zero.1 a), sub_eq_zero.1 (normSq_eq_zero.1 b)⟩

/-- Stretching by `k > 0` keeps the amplitudes and divides the frequency by `k`. -/
theorem rescale (h : IsLineScatteringWave V ω χ χ' A R T) {k : ℝ} (hk : 0 < k) :
    IsLineScatteringWave (fun x => V (x / k) / k ^ 2) (ω / k) (fun x => χ (x / k))
      (fun x => χ' (x / k) / k) A R T := by
  have top : Tendsto (fun x : ℝ => x / k) atTop atTop := tendsto_id.atTop_div_const hk
  have bot : Tendsto (fun x : ℝ => x / k) atBot atBot := tendsto_id.atBot_div_const hk
  have e : ∀ x : ℝ, I * ((ω / k : ℝ) : ℂ) * x = I * ω * (x / k : ℝ) := fun x => by
    push_cast
    ring
  have m := h.toIsLineMode.rescale hk.ne'
  rw [← ofReal_div] at m
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · refine (h.right.comp top).congr fun x => ?_
    rw [Function.comp_apply, e]
  · have := (h.right_deriv.comp top).div_const (k : ℂ)
    rw [zero_div] at this
    refine this.congr fun x => ?_
    rw [Function.comp_apply, e, ofReal_div ω]
    ring
  · refine (h.left.comp bot).congr fun x => ?_
    rw [Function.comp_apply, e]
  · have := (h.left_deriv.comp bot).div_const (k : ℂ)
    rw [zero_div] at this
    refine this.congr fun x => ?_
    rw [Function.comp_apply, e, ofReal_div ω]
    ring

/-- **The transformation of Darboux keeps the scattering**: if `W → k` at both ends, `χ' + W χ`
scatters in the potential `W² + W' - k²` with the amplitudes multiplied by `k ∓ iω`. -/
theorem darboux {W W' : ℝ → ℝ} {k : ℝ} (hW : ∀ x, HasDerivAt W (W' x) x)
    (top : Tendsto W atTop (𝓝 k)) (bot : Tendsto W atBot (𝓝 k))
    (h : IsLineScatteringWave (fun x => W x ^ 2 - W' x + -k ^ 2) ω χ χ' A R T) :
    IsLineScatteringWave (fun x => W x ^ 2 + W' x + -k ^ 2) ω (fun x => χ' x + W x * χ x)
      (fun x => ((W x ^ 2 + -k ^ 2 : ℝ) - (ω : ℂ) ^ 2) * χ x + W x * χ' x)
      ((k - I * ω) * A) ((k + I * ω) * R) ((k - I * ω) * T) := by
  have lim : ∀ {l : Filter ℝ}, Tendsto W l (𝓝 k) →
      Tendsto (fun x => (W x : ℂ) - k) l (𝓝 0)
        ∧ Tendsto (fun x => ((W x ^ 2 + -k ^ 2 : ℝ) : ℂ)) l (𝓝 0)
        ∧ Tendsto (fun x => (W x : ℂ)) l (𝓝 k) := by
    intro l hl
    have c : Tendsto (fun x => (W x : ℂ)) l (𝓝 k) := (continuous_ofReal.tendsto _).comp hl
    refine ⟨by simpa using c.sub_const (k : ℂ), ?_, c⟩
    have := (c.pow 2).sub_const ((k : ℂ) ^ 2)
    rw [sub_self] at this
    exact this.congr fun x => by push_cast; ring
  have bounded : ∀ {l : Filter ℝ} {f : ℝ → ℂ} {C : ℝ}, (∀ x, ‖f x‖ ≤ C) →
      IsBoundedUnder (· ≤ ·) l (norm ∘ f) := fun h => isBoundedUnder_of ⟨_, h⟩
  have nA : ∀ (z : ℂ) (x : ℝ), ‖z * exp (I * ω * x)‖ = ‖z‖ := fun z x => by
    rw [norm_mul, norm_wave, mul_one]
  have nB : ∀ (z : ℂ) (x : ℝ), ‖z * exp (-(I * ω * x))‖ = ‖z‖ := fun z x => by
    rw [norm_mul, norm_wave_neg, mul_one]
  -- `a - p → 0` with `p` bounded gives `c a → c' p` if `c → c'`
  have prod : ∀ {l : Filter ℝ} {c a p : ℝ → ℂ} {c' : ℂ} {P : ℝ}, Tendsto c l (𝓝 c') →
      Tendsto (fun x => a x - p x) l (𝓝 0) → (∀ x, ‖p x‖ ≤ P) →
      Tendsto (fun x => c x * a x - c' * p x) l (𝓝 0) := by
    intro l c a p c' P hc ha hp
    have h1 : Tendsto (fun x => (c x - c') * p x) l (𝓝 0) :=
      (show Tendsto (fun x => c x - c') l (𝓝 0) by simpa using hc.sub_const c')
        |>.zero_mul_isBoundedUnder_le (bounded hp)
    have := (hc.mul ha).add h1
    rw [mul_zero, add_zero] at this
    exact this.congr fun x => by ring
  have hR : ∀ x : ℝ, ‖A * exp (-(I * ω * x)) + R * exp (I * ω * x)‖ ≤ ‖A‖ + ‖R‖ := fun x =>
    (norm_add_le _ _).trans_eq (by rw [nA, nB])
  have hR' : ∀ x : ℝ, ‖I * ω * (R * exp (I * ω * x) - A * exp (-(I * ω * x)))‖
      ≤ ‖(I * ω : ℂ)‖ * (‖R‖ + ‖A‖) := fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (by rw [nA, nB]))
      (norm_nonneg _)
  have hT : ∀ x : ℝ, ‖T * exp (-(I * ω * x))‖ ≤ ‖T‖ := fun x => (nB _ _).le
  have hT' : ∀ x : ℝ, ‖-(I * ω * (T * exp (-(I * ω * x))))‖ ≤ ‖(I * ω : ℂ)‖ * ‖T‖ :=
    fun x => by rw [norm_neg, norm_mul, nB]
  have ld : Tendsto (fun x : ℝ => χ' x - -(I * ω * (T * exp (-(I * ω * x))))) atBot (𝓝 0) :=
    h.left_deriv.congr fun x => by rw [sub_neg_eq_add]
  obtain ⟨-, qt, ct⟩ := lim top
  obtain ⟨-, qb, cb⟩ := lim bot
  have hI : (I * ω : ℂ) ^ 2 = -(ω : ℂ) ^ 2 := by rw [mul_pow, I_sq, neg_one_mul]
  refine ⟨h.toIsLineMode.darboux hW, ?_, ?_, ?_, ?_⟩
  · have := h.right_deriv.add (prod ct h.right hR)
    rw [add_zero] at this
    exact this.congr fun x => by ring
  · have := (prod (qt.sub_const ((ω : ℂ) ^ 2)) h.right hR).add (prod ct h.right_deriv hR')
    rw [add_zero] at this
    refine this.congr fun x => ?_
    linear_combination (A * exp (-(I * ω * x)) + R * exp (I * ω * x)) * hI
  · have := ld.add (prod cb h.left hT)
    rw [add_zero] at this
    exact this.congr fun x => by ring
  · have := (prod (qb.sub_const ((ω : ℂ) ^ 2)) h.left hT).add (prod cb ld hT')
    rw [add_zero] at this
    refine this.congr fun x => ?_
    linear_combination (T * exp (-(I * ω * x))) * hI

end IsLineScatteringWave

end PhysicsMath.Mathematics

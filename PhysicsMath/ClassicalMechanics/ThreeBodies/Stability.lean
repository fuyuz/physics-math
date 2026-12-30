module

public import PhysicsMath.ClassicalMechanics.ThreeBodies.Equilibria
public import PhysicsMath.Mathematics.GyroscopicLinearSystem

/-!
# Linear stability of the points of Lagrange

Near an equilibrium `p` the equations of the restricted three-body problem are, to first order,
`ξ'' + 2i ξ' = DF(p) ξ`. At the triangular points the characteristic polynomial is
`λ⁴ + λ² + (27/4) μ(1 - μ)`, and every solution is bounded exactly if `27 μ(1 - μ) < 1`
(**Routh's** condition), that is for `μ < 0.0385…`, a mass ratio above about `24.96`.
The collinear points are unstable for every `μ`.

This is **linear** stability only. That the triangular points are stable for the full equations
(for most `μ` below Routh's value, by the theory of Kolmogorov, Arnold and Moser) is not claimed.

## Physical assumptions
Those of `Restricted.lean`; the linearization is the approximation for small departures.

## Main definitions
- `IsLinearizedMotion`, `IsLinearlyStable`

## Main results
- `isGyroscopicMotion_triangular`: the linearized equations at a triangular point
- `isLinearlyStable_triangular_iff`: stable exactly for `27 μ(1 - μ) < 1`
- `routh_condition_iff`, `routh_value_mem`: the critical value `μ = 0.0385…`
- `not_isLinearlyStable_collinear`: the three points on the line are unstable
- `routh_sun_jupiter`, `routh_earth_moon`: both satisfy Routh's condition

## References
- E. J. Routh, *On Laplace's Three Particles, with a Supplement on the Stability of Steady
  Motion*, Proc. Lond. Math. Soc. **s1-6**, 86 (1874), doi 10.1112/plms/s1-6.1.86
-/

@[expose] public section

open Real Filter Topology PhysicsMath.Mathematics
open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.ThreeBodies

/-- A solution `ξ`, with velocity `η`, of the equations linearized at the point `p`. -/
structure IsLinearizedMotion (μ : ℝ) (p : ℂ) (ξ η : ℝ → ℂ) : Prop where
  /-- `η` is the velocity. -/
  hasDerivAt_position : ∀ t, HasDerivAt ξ (η t) t
  /-- The equations linearized at `p`, with the force of Coriolis. -/
  hasDerivAt_velocity : ∀ t,
    HasDerivAt η (fderiv ℝ (rotatingForce μ) p (ξ t) - 2 * Complex.I * η t) t

/-- Every solution of the linearized equations stays bounded in the future. -/
def IsLinearlyStable (μ : ℝ) (p : ℂ) : Prop :=
  ∀ ξ η, IsLinearizedMotion μ p ξ η → ∃ M, ∀ t, 0 ≤ t → ‖ξ t‖ ≤ M

/-- The solution which rests at the equilibrium. -/
theorem isLinearizedMotion_zero (μ : ℝ) (p : ℂ) : IsLinearizedMotion μ p 0 0 := by
  constructor <;> intro t <;> simp

/-- The derivative of `d/|d|³` in the direction `h`. -/
private noncomputable def pullDeriv (d h : ℂ) : ℂ :=
  (‖d‖ ^ 3)⁻¹ • h - (3 * ⟪d, h⟫_ℝ / ‖d‖ ^ 5) • d

private theorem hasFDerivAt_pull {c p : ℂ} (hp : p ≠ c) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z : ℂ => (‖z - c‖ ^ 3)⁻¹ • (z - c)) L p ∧
      ∀ h, L h = pullDeriv (p - c) h := by
  have h0 : ‖p - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hp)
  have hd := (hasFDerivAt_id (𝕜 := ℝ) p).sub_const c
  have h2 := hd.norm_sq.sqrt (pow_ne_zero 2 h0)
  simp only [sqrt_sq (norm_nonneg _), id] at h2
  have h3 := ((hasDerivAt_pow 3 ‖p - c‖).inv (pow_ne_zero 3 h0)).comp_hasFDerivAt p h2
  refine ⟨_, h3.smul hd, fun h => ?_⟩
  simp only [ContinuousLinearMap.comp_id, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul, Function.comp_apply, Pi.inv_apply, pullDeriv]
  rw [sub_eq_add_neg ((‖p - c‖ ^ 3)⁻¹ • h), ← neg_smul]
  congr 2
  field_simp

private theorem fderiv_rotatingForce_apply {μ : ℝ} {p : ℂ} (h1 : p ≠ ((-μ : ℝ) : ℂ))
    (h2 : p ≠ ((1 - μ : ℝ) : ℂ)) (h : ℂ) :
    fderiv ℝ (rotatingForce μ) p h = h - (1 - μ) • pullDeriv (p - ((-μ : ℝ) : ℂ)) h
      - μ • pullDeriv (p - ((1 - μ : ℝ) : ℂ)) h := by
  obtain ⟨L₁, d1, e1⟩ := hasFDerivAt_pull h1
  obtain ⟨L₂, d2, e2⟩ := hasFDerivAt_pull h2
  have d := ((hasFDerivAt_id (𝕜 := ℝ) p).sub (d1.const_smul (1 - μ))).sub (d2.const_smul μ)
  have e : rotatingForce μ = fun z => z - (1 - μ) • ((‖z - ((-μ : ℝ) : ℂ)‖ ^ 3)⁻¹
      • (z - ((-μ : ℝ) : ℂ))) - μ • ((‖z - ((1 - μ : ℝ) : ℂ)‖ ^ 3)⁻¹
      • (z - ((1 - μ : ℝ) : ℂ))) := by
    funext z
    simp only [rotatingForce, gravity, smul_smul, div_eq_mul_inv]
    abel
  have hf : HasFDerivAt (rotatingForce μ)
      (ContinuousLinearMap.id ℝ ℂ - (1 - μ) • L₁ - μ • L₂) p := by
    rw [e]
    exact d
  rw [hf.fderiv]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, e1, e2]

/-- If `DF(p)` has the symmetric matrix `(a b; b c)`, the linearized equations are the linear
system with a gyroscopic term. -/
theorem isLinearizedMotion_iff {μ a b c : ℝ} {p : ℂ}
    (hL : ∀ h : ℂ, fderiv ℝ (rotatingForce μ) p h
      = ⟨a * h.re + b * h.im, b * h.re + c * h.im⟩) {ξ η : ℝ → ℂ} :
    IsLinearizedMotion μ p ξ η ↔ IsGyroscopicMotion a b c (fun t => (ξ t).re)
      (fun t => (ξ t).im) (fun t => (η t).re) fun t => (η t).im := by
  have re : ∀ {f : ℝ → ℂ} {d : ℂ} {t : ℝ}, HasDerivAt f d t →
      HasDerivAt (fun s => (f s).re) d.re t :=
    fun h => Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h
  have im : ∀ {f : ℝ → ℂ} {d : ℂ} {t : ℝ}, HasDerivAt f d t →
      HasDerivAt (fun s => (f s).im) d.im t :=
    fun h => Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ h
  have join : ∀ {f : ℝ → ℂ} {d : ℂ} {t : ℝ}, HasDerivAt (fun s => (f s).re) d.re t →
      HasDerivAt (fun s => (f s).im) d.im t → HasDerivAt f d t := fun {f d t} h1 h2 => by
    have h := h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)
    simp only [Complex.re_add_im] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => (Complex.re_add_im (f s)).symm)
  have vre : ∀ t, (fderiv ℝ (rotatingForce μ) p (ξ t) - 2 * Complex.I * η t).re
      = 2 * (η t).im + a * (ξ t).re + b * (ξ t).im := fun t => by
    rw [hL]
    simp
    ring
  have vim : ∀ t, (fderiv ℝ (rotatingForce μ) p (ξ t) - 2 * Complex.I * η t).im
      = -(2 * (η t).re) + b * (ξ t).re + c * (ξ t).im := fun t => by
    rw [hL]
    simp
    ring
  constructor
  · intro h
    exact ⟨fun t => re (h.hasDerivAt_position t), fun t => im (h.hasDerivAt_position t),
      fun t => vre t ▸ re (h.hasDerivAt_velocity t), fun t => vim t ▸ im (h.hasDerivAt_velocity t)⟩
  · intro h
    refine ⟨fun t => join (h.hasDerivAt_x t) (h.hasDerivAt_y t), fun t => join ?_ ?_⟩
    · rw [vre]
      exact h.hasDerivAt_u t
    · rw [vim]
      exact h.hasDerivAt_v t

/-- An unbounded solution of the linear system gives instability. -/
private theorem not_isLinearlyStable_of {μ a b c : ℝ} {p : ℂ}
    (hL : ∀ h : ℂ, fderiv ℝ (rotatingForce μ) p h
      = ⟨a * h.re + b * h.im, b * h.re + c * h.im⟩)
    (h : ∃ x y u v, IsGyroscopicMotion a b c x y u v ∧ ¬∃ M, ∀ t, 0 ≤ t → |x t| ≤ M) :
    ¬IsLinearlyStable μ p := by
  obtain ⟨x, y, u, v, hm, hu⟩ := h
  intro hs
  obtain ⟨M, hM⟩ := hs (fun t => ⟨x t, y t⟩) (fun t => ⟨u t, v t⟩)
    ((isLinearizedMotion_iff hL).2 hm)
  exact hu ⟨M, fun t ht => (Complex.abs_re_le_norm ⟨x t, y t⟩).trans (hM t ht)⟩

/-! ### The triangular points -/

variable {μ s : ℝ}

private theorem fderiv_triangular (hs : s ^ 2 = 1) (h : ℂ) :
    fderiv ℝ (rotatingForce μ) (triangularPoint μ s) h
      = ⟨3 / 4 * h.re + s * (3 * √3 / 4) * (1 - 2 * μ) * h.im,
        s * (3 * √3 / 4) * (1 - 2 * μ) * h.re + 9 / 4 * h.im⟩ := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have him : (triangularPoint μ s).im ≠ 0 :=
    mul_ne_zero (fun h => by simp [h] at hs) (by positivity)
  have ne : ∀ c : ℝ, triangularPoint μ s ≠ (c : ℂ) := fun c h =>
    him (by rw [h, Complex.ofReal_im])
  have d1 : triangularPoint μ s - ((-μ : ℝ) : ℂ) = ⟨1 / 2, s * (√3 / 2)⟩ := by
    apply Complex.ext <;> simp [triangularPoint]
  have d2 : triangularPoint μ s - ((1 - μ : ℝ) : ℂ) = ⟨-(1 / 2), s * (√3 / 2)⟩ := by
    apply Complex.ext <;> simp [triangularPoint]
    ring
  have n : ∀ x : ℝ, x ^ 2 = 1 / 4 → ‖(⟨x, s * (√3 / 2)⟩ : ℂ)‖ = 1 := fun x hx => by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [Complex.sq_norm, Complex.normSq_mk]
    linear_combination hx + √3 ^ 2 / 4 * hs + h3 / 4
  rw [fderiv_rotatingForce_apply (ne _) (ne _), d1, d2, pullDeriv, pullDeriv,
    n _ (by norm_num), n _ (by norm_num)]
  apply Complex.ext
  · simp [Complex.inner]
    ring
  · simp [Complex.inner]
    linear_combination (3 / 4) * h.im * s ^ 2 * h3 + (9 / 4) * h.im * hs

/-- **The linearized equations at a triangular point** (`s = ±1`): the coefficients are `3/4`,
`±(3√3/4)(1 - 2μ)`, `9/4`, and the characteristic polynomial is `λ⁴ + λ² + (27/4)μ(1 - μ)`. -/
theorem isGyroscopicMotion_triangular (hs : s ^ 2 = 1) {ξ η : ℝ → ℂ} :
    (IsLinearizedMotion μ (triangularPoint μ s) ξ η ↔
      IsGyroscopicMotion (3 / 4) (s * (3 * √3 / 4) * (1 - 2 * μ)) (9 / 4) (fun t => (ξ t).re)
        (fun t => (ξ t).im) (fun t => (η t).re) fun t => (η t).im) ∧
      4 - 3 / 4 - 9 / 4 = (1 : ℝ) ∧
      3 / 4 * (9 / 4) - (s * (3 * √3 / 4) * (1 - 2 * μ)) ^ 2 = 27 / 4 * (μ * (1 - μ)) := by
  refine ⟨isLinearizedMotion_iff (fderiv_triangular hs), by norm_num, ?_⟩
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  linear_combination -(9 / 16) * (1 - 2 * μ) ^ 2 * (√3 ^ 2 * hs + h3)

/-- **Routh's condition**: a triangular point is linearly stable exactly if
`27 μ(1 - μ) < 1`. -/
theorem isLinearlyStable_triangular_iff (h0 : 0 < μ) (h1 : μ < 1) (hs : s ^ 2 = 1) :
    IsLinearlyStable μ (triangularPoint μ s) ↔ 27 * μ * (1 - μ) < 1 := by
  set b := s * (3 * √3 / 4) * (1 - 2 * μ) with hb
  set q := 27 / 4 * (μ * (1 - μ)) with hq
  have hdet : 3 / 4 * (9 / 4) - b ^ 2 = q :=
    (isGyroscopicMotion_triangular (μ := μ) (ξ := 0) (η := 0) hs).2.2
  have q0 : 0 < q := mul_pos (by norm_num) (mul_pos h0 (sub_pos.2 h1))
  have hL := fderiv_triangular (μ := μ) hs
  rw [← hb] at hL
  have poly : ∀ l : ℂ, l ^ 4 + l ^ 2 + q = 0 →
      l ^ 4 + (4 - ((3 / 4 : ℝ) : ℂ) - ((9 / 4 : ℝ) : ℂ)) * l ^ 2
        + (((3 / 4 : ℝ) : ℂ) * ((9 / 4 : ℝ) : ℂ) - (b : ℂ) ^ 2) = 0 := fun l hl => by
    have e : (((3 / 4 : ℝ) : ℂ) * ((9 / 4 : ℝ) : ℂ) - (b : ℂ) ^ 2) = (q : ℂ) := by
      exact_mod_cast hdet
    rw [e, ← hl]
    push_cast
    ring
  constructor
  · intro hst
    by_contra hc
    have q4 : 1 / 4 ≤ q := by
      rw [hq]
      linarith [not_lt.1 hc]
    rcases q4.eq_or_lt with h4 | h4
    · set ω := √(1 / 2) with hω
      have w2 : (ω : ℂ) ^ 2 = 1 / 2 := by
        rw [← Complex.ofReal_pow, hω, sq_sqrt (by norm_num)]
        norm_num
      have i2 : (Complex.I * ω) ^ 2 = -(1 / 2) := by
        rw [mul_pow, Complex.I_sq, w2]
        ring
      refine not_isLinearlyStable_of hL (exists_unbounded_of_double_root (ω := ω)
        (by positivity) (poly _ ?_) ?_) hst
      · rw [show (Complex.I * ω) ^ 4 = ((Complex.I * ω) ^ 2) ^ 2 by ring, i2, ← h4]
        push_cast
        ring
      · rw [show (Complex.I * ω) ^ 3 = (Complex.I * ω) ^ 2 * (Complex.I * ω) by ring, i2]
        push_cast
        ring
    · set w : ℂ := ⟨-(1 / 2), √(q - 1 / 4)⟩ with hw
      have wim : w.im ≠ 0 := (sqrt_pos.2 (sub_pos.2 h4)).ne'
      have hw0 : w ^ 2 + w + q = 0 := by
        have h := mul_self_sqrt (sub_pos.2 h4).le
        apply Complex.ext
        · simp only [hw, pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.zero_re]
          linear_combination -h
        · simp only [hw, pow_two, Complex.add_im, Complex.mul_im, Complex.ofReal_im,
            Complex.zero_im]
          ring
      obtain ⟨l₀, hl₀⟩ : ∃ l : ℂ, l ^ 2 = w :=
        ⟨w ^ ((2 : ℕ) : ℂ)⁻¹, Complex.cpow_nat_inv_pow w two_ne_zero⟩
      obtain ⟨l, hl, hre⟩ : ∃ l : ℂ, l ^ 2 = w ∧ 0 ≤ l.re := by
        rcases le_total 0 l₀.re with h | h
        · exact ⟨l₀, hl₀, h⟩
        · exact ⟨-l₀, by rw [neg_sq, hl₀], by simpa using h⟩
      have key : l.re ≠ 0 ∧ l.im ≠ 0 := by
        have h : w.im = 2 * l.re * l.im := by
          rw [← hl, pow_two, Complex.mul_im]
          ring
        rw [h] at wim
        exact ⟨fun e => wim (by simp [e]), fun e => wim (by simp [e])⟩
      refine not_isLinearlyStable_of hL (exists_unbounded_of_root (l := l) (poly _ ?_)
        (hre.lt_of_ne' key.1) fun e => key.2 ?_) hst
      · rw [show l ^ 4 = (l ^ 2) ^ 2 by ring, hl, hw0]
      · simpa using congrArg Complex.im e
  · intro hc ξ η hm
    have hD : 0 < 1 - 4 * q := by
      rw [hq]
      linarith
    have r1 : √(1 - 4 * q) < 1 := (sqrt_lt' one_pos).2 (by linarith)
    have r0 := sqrt_pos.2 hD
    have hr := sq_sqrt hD.le
    obtain ⟨M, hM⟩ := ((isLinearizedMotion_iff hL).1 hm).bounded
      (k₁ := (1 + √(1 - 4 * q)) / 2) (k₂ := (1 - √(1 - 4 * q)) / 2) (by linarith) (by linarith)
      (fun h => by linarith) (by ring) (by
        rw [hdet]
        linear_combination -(1 / 4) * hr)
    exact ⟨M + M, fun t _ => (Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add (hM t).1 (hM t).2)⟩

/-- **Routh's value**: for the smaller mass `μ ≤ 1/2` the condition means
`μ < (1 - √(23/27))/2 = 0.03852…` -/
theorem routh_condition_iff (h : μ ≤ 1 / 2) :
    27 * μ * (1 - μ) < 1 ↔ μ < (1 - √(23 / 27)) / 2 := by
  have e : √(23 / 27) < 1 - 2 * μ ↔ 23 / 27 < (1 - 2 * μ) ^ 2 := sqrt_lt (by norm_num) (by linarith)
  constructor
  · intro hc
    linarith [e.2 (by nlinarith)]
  · intro hc
    nlinarith [e.1 (by linarith)]

/-- Routh's value lies between `0.0385` and `0.0386`. -/
theorem routh_value_mem : (1 - √(23 / 27)) / 2 ∈ Set.Ioo (0.0385 : ℝ) 0.0386 := by
  have a : √(23 / 27) < 0.923 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have b : 0.9228 < √(23 / 27) := (lt_sqrt (by norm_num)).2 (by norm_num)
  constructor <;> linarith

/-- **Sun and Jupiter** (`μ = 9.54·10⁻⁴`) satisfy Routh's condition. -/
theorem routh_sun_jupiter :
    IsLinearlyStable 9.54e-4 (triangularPoint 9.54e-4 1) :=
  (isLinearlyStable_triangular_iff (by norm_num) (by norm_num) (one_pow 2)).2 (by norm_num)

/-- **Earth and moon** (`μ = 0.01215`) satisfy Routh's condition. -/
theorem routh_earth_moon :
    IsLinearlyStable 0.01215 (triangularPoint 0.01215 1) :=
  (isLinearlyStable_triangular_iff (by norm_num) (by norm_num) (one_pow 2)).2 (by norm_num)

/-! ### The collinear points -/

/-- **The three points on the line are unstable** for every `μ`. -/
theorem not_isLinearlyStable_collinear {x : ℝ} (h0 : 0 < μ) (h1 : μ < 1)
    (he : IsEquilibrium μ x) : ¬IsLinearlyStable μ x := by
  obtain ⟨hx1, hx2, hf⟩ := isEquilibrium_ofReal_iff.1 he
  set r := |x + μ| with hr
  set q := |x - (1 - μ)| with hq
  have r0 : 0 < r := abs_pos.2 fun h => hx1 (by linarith)
  have q0 : 0 < q := abs_pos.2 (sub_ne_zero.2 hx2)
  set A := (1 - μ) / r ^ 3 + μ / q ^ 3 with hA
  have h1' : 0 < 1 - μ := sub_pos.2 h1
  have hf' : x * (1 - A) = μ * (1 - μ) * ((r ^ 3)⁻¹ - (q ^ 3)⁻¹) := by
    rw [lineForce, ← hr, ← hq] at hf
    rw [hA]
    linear_combination hf
  have A1 : 1 < A := by
    have cube : ∀ u v : ℝ, 0 < u → u < v → (v ^ 3)⁻¹ < (u ^ 3)⁻¹ := fun u v hu huv =>
      inv_strictAnti₀ (pow_pos hu 3) (pow_lt_pow_left₀ huv hu.le three_ne_zero)
    have k := mul_pos h0 h1'
    rcases lt_or_gt_of_ne hx1 with h | h
    · have e1 : r = -(x + μ) := abs_of_neg (by linarith)
      have e2 : q = -(x - (1 - μ)) := abs_of_neg (by linarith)
      have := mul_pos k (sub_pos.2 (cube r q r0 (by linarith)))
      rw [← hf'] at this
      have := neg_of_mul_pos_right this (show x ≤ 0 by linarith)
      linarith
    rcases lt_or_gt_of_ne hx2 with h' | h'
    · have e1 : r = x + μ := abs_of_pos (by linarith)
      have e2 : q = -(x - (1 - μ)) := abs_of_neg (by linarith)
      have one : ∀ u : ℝ, 0 < u → u < 1 → 1 < (u ^ 3)⁻¹ := fun u hu hu1 =>
        (one_lt_inv₀ (pow_pos hu 3)).2 (pow_lt_one₀ hu.le hu1 three_ne_zero)
      have a := mul_lt_mul_of_pos_left (one r r0 (by linarith)) h1'
      have b := mul_lt_mul_of_pos_left (one q q0 (by linarith)) h0
      rw [hA, div_eq_mul_inv, div_eq_mul_inv]
      linarith
    · have e1 : r = x + μ := abs_of_pos (by linarith)
      have e2 : q = x - (1 - μ) := abs_of_pos (by linarith)
      have := mul_neg_of_pos_of_neg k (sub_neg.2 (cube q r q0 (by linarith)))
      rw [← hf'] at this
      have := neg_of_mul_neg_right this (show 0 ≤ x by linarith)
      linarith
  have hL : ∀ h : ℂ, fderiv ℝ (rotatingForce μ) x h
      = ⟨(1 + 2 * A) * h.re + 0 * h.im, 0 * h.re + (1 - A) * h.im⟩ := fun h => by
    have ne1 : (x : ℂ) ≠ ((-μ : ℝ) : ℂ) := he.ne_first
    have ne2 : (x : ℂ) ≠ ((1 - μ : ℝ) : ℂ) := he.ne_second
    have key : ∀ (c : ℝ), x - c ≠ 0 →
        pullDeriv ((x : ℂ) - c) h = ⟨-(2 * h.re / |x - c| ^ 3), h.im / |x - c| ^ 3⟩ :=
        fun c hc => by
      have h0 : |x - c| ≠ 0 := abs_ne_zero.2 hc
      have sq : |x - c| ^ 2 = (x - c) ^ 2 := sq_abs _
      have ip : ⟪((x - c : ℝ) : ℂ), h⟫_ℝ = (x - c) * h.re := by
        rw [Complex.inner]
        simp
        ring
      rw [pullDeriv, ← Complex.ofReal_sub, ip, Complex.norm_real, norm_eq_abs]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.smul_re, Complex.ofReal_re, smul_eq_mul]
        field_simp
        rw [sq]
        ring
      · simp only [Complex.sub_im, Complex.smul_im, Complex.ofReal_im, smul_eq_mul, mul_zero,
          sub_zero]
        field_simp
    rw [fderiv_rotatingForce_apply ne1 ne2, key _ (fun h => hx1 (by linarith)),
      key _ (sub_ne_zero.2 hx2), sub_neg_eq_add, ← hr, ← hq, hA]
    apply Complex.ext
    · simp
      ring
    · simp
      ring
  refine not_isLinearlyStable_of hL ?_
  have hc : (1 + 2 * A) * (1 - A) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  set D := (2 - A) ^ 2 - 4 * ((1 + 2 * A) * (1 - A)) with hD
  have D0 : 0 ≤ D := by
    rw [hD]
    nlinarith
  have hs : |2 - A| < √D := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_lt_sqrt (sq_nonneg _) (by rw [hD]; linarith)
  set k := (-(2 - A) + √D) / 2 with hk
  have k0 : 0 < k := by
    rw [hk]
    linarith [le_abs_self (2 - A)]
  have hk0 : k ^ 2 + (2 - A) * k + (1 + 2 * A) * (1 - A) = 0 := by
    rw [hk]
    linear_combination (1 / 4) * sq_sqrt D0 + (1 / 4) * hD
  refine exists_unbounded_of_root (l := (√k : ℂ)) ?_ (by simpa using sqrt_pos.2 k0) ?_
  · have e : ((√k : ℝ) : ℂ) ^ 2 = (k : ℂ) := by rw [← Complex.ofReal_pow, sq_sqrt k0.le]
    rw [show ((√k : ℝ) : ℂ) ^ 4 = (((√k : ℝ) : ℂ) ^ 2) ^ 2 by ring, e]
    have := congrArg (fun r : ℝ => (r : ℂ)) hk0
    push_cast at this ⊢
    linear_combination this
  · simpa using (sqrt_pos.2 k0).ne'

end PhysicsMath.ClassicalMechanics.ThreeBodies

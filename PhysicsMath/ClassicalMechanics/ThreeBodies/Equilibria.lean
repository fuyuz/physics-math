module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import PhysicsMath.ClassicalMechanics.ThreeBodies.Restricted

/-!
# The five points of Lagrange and the radius of Hill

The third body can rest in the turning frame at exactly five points: three on the line through
the two bodies, one in each of the intervals which these cut out, and the two points which form an
equilateral triangle with the bodies. For a small second mass `μ` the two collinear points next to
it have the distance `(μ/3)^(1/3)` from it.

## Physical assumptions
Those of `Restricted.lean`: the restricted three-body problem in the plane, with circular motion of
the two bodies.

## Main definitions
- `IsEquilibrium`, `triangularPoint`, `lineForce`

## Main results
- `isEquilibrium_iff_isRestrictedMotion`: the points where the force vanishes are those at which
  the body can rest
- `isEquilibrium_iff_of_im_ne_zero`: off the line these are the two triangular points
- `existsUnique_line_left`, `existsUnique_line_middle`, `existsUnique_line_right`: one point in each
  interval of the line
- `exists_equilibria`: **exactly five** points
- `tendsto_hill_inner`, `tendsto_hill_outer`: the distance of the two points next to the second
  body from it is `(μ/3)^(1/3) (1 + o(1))`
-/

@[expose] public section

open Real Set Filter Topology

namespace PhysicsMath.ClassicalMechanics.ThreeBodies

/-- A point away from the two bodies at which the force of the turning frame vanishes. -/
structure IsEquilibrium (μ : ℝ) (p : ℂ) : Prop where
  /-- The point is not the first body. -/
  ne_first : p ≠ ((-μ : ℝ) : ℂ)
  /-- The point is not the second body. -/
  ne_second : p ≠ ((1 - μ : ℝ) : ℂ)
  /-- Centrifugal force and attraction cancel. -/
  force_eq_zero : rotatingForce μ p = 0

variable {μ x : ℝ} {p : ℂ}

theorem isEquilibrium_iff_isRestrictedMotion :
    IsEquilibrium μ p ↔ IsRestrictedMotion μ (fun _ => p) 0 := by
  constructor
  · intro h
    refine ⟨fun _ => h.ne_first, fun _ => h.ne_second, fun t => hasDerivAt_const t p, fun t => ?_⟩
    simp [h.force_eq_zero]
  · intro h
    refine ⟨h.ne_first 0, h.ne_second 0, ?_⟩
    have := (h.hasDerivAt_velocity 0).unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
    simpa using this

/-! ### The triangular points -/

/-- The point with the distance `1` from both bodies, above the line for `s = 1` and below it for
`s = -1`. -/
noncomputable def triangularPoint (μ s : ℝ) : ℂ := ⟨1 / 2 - μ, s * (√3 / 2)⟩

private theorem re_im_rotatingForce (μ : ℝ) (p : ℂ) :
    (rotatingForce μ p).re = p.re - (1 - μ) / ‖p - ((-μ : ℝ) : ℂ)‖ ^ 3 * (p.re + μ)
        - μ / ‖p - ((1 - μ : ℝ) : ℂ)‖ ^ 3 * (p.re - (1 - μ)) ∧
      (rotatingForce μ p).im = p.im - (1 - μ) / ‖p - ((-μ : ℝ) : ℂ)‖ ^ 3 * p.im
        - μ / ‖p - ((1 - μ : ℝ) : ℂ)‖ ^ 3 * p.im := by
  simp only [rotatingForce, gravity, Complex.add_re, Complex.sub_re, Complex.neg_re,
    Complex.smul_re, Complex.ofReal_re, Complex.add_im, Complex.sub_im, Complex.neg_im,
    Complex.smul_im, Complex.ofReal_im, smul_eq_mul]
  constructor <;> ring

private theorem norm_sub_ofReal_sq (p : ℂ) (c : ℝ) : ‖p - (c : ℂ)‖ ^ 2 = (p.re - c) ^ 2
    + p.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- **Off the line** the body can rest exactly at the two points which form an equilateral
triangle with the two bodies. -/
theorem isEquilibrium_iff_of_im_ne_zero (h0 : 0 < μ) (h1 : μ < 1) (hy : p.im ≠ 0) :
    IsEquilibrium μ p ↔ p = triangularPoint μ 1 ∨ p = triangularPoint μ (-1) := by
  have d1 := norm_sub_ofReal_sq p (-μ)
  have d2 := norm_sub_ofReal_sq p (1 - μ)
  have ne : ∀ c : ℝ, p ≠ (c : ℂ) := fun c h => hy (by rw [h, Complex.ofReal_im])
  have hs : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  constructor
  · intro h
    have r1 : 0 < ‖p - ((-μ : ℝ) : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 (ne _))
    have r2 : 0 < ‖p - ((1 - μ : ℝ) : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 (ne _))
    have hre := (re_im_rotatingForce μ p).1
    have him := (re_im_rotatingForce μ p).2
    rw [h.force_eq_zero, Complex.zero_re] at hre
    rw [h.force_eq_zero, Complex.zero_im] at him
    set r := ‖p - ((-μ : ℝ) : ℂ)‖
    set q := ‖p - ((1 - μ : ℝ) : ℂ)‖
    set a := (1 - μ) / r ^ 3 with ha
    set b := μ / q ^ 3 with hb
    have hab : a + b = 1 := by
      refine mul_right_cancel₀ hy ?_
      linear_combination him
    have hab' : a = 1 - μ ∧ b = μ := by
      have : a = 1 - μ := by linear_combination hre + (1 - μ - p.re) * hab
      exact ⟨this, by linear_combination hab - this⟩
    have r31 : r ^ 3 = 1 := by
      have := hab'.1
      rw [ha, div_eq_iff (pow_ne_zero 3 r1.ne')] at this
      exact mul_left_cancel₀ (sub_ne_zero.2 h1.ne') (by rw [mul_one]; exact this.symm)
    have q31 : q ^ 3 = 1 := by
      have := hab'.2
      rw [hb, div_eq_iff (pow_ne_zero 3 r2.ne')] at this
      exact mul_left_cancel₀ h0.ne' (by rw [mul_one]; exact this.symm)
    have e1 : r = 1 := (pow_eq_one_iff_of_nonneg r1.le (by norm_num)).1 r31
    have e2 : q = 1 := (pow_eq_one_iff_of_nonneg r2.le (by norm_num)).1 q31
    rw [e1] at d1
    rw [e2] at d2
    have hx : p.re = 1 / 2 - μ := by linear_combination (d2 - d1) / 2
    have hy2 : p.im ^ 2 = (√3 / 2) ^ 2 := by
      rw [hx] at d1
      linear_combination -d1 - hs / 4
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy2 with h | h
    · exact Or.inl (Complex.ext hx (by rw [h]; simp [triangularPoint]))
    · exact Or.inr (Complex.ext hx (by rw [h]; simp [triangularPoint]))
  · intro h
    have key : p.re = 1 / 2 - μ ∧ p.im ^ 2 = 3 / 4 := by
      rcases h with h | h <;> rw [h] <;> constructor <;> simp only [triangularPoint] <;>
        linear_combination hs / 4
    have e : ∀ c : ℝ, (p.re - c) ^ 2 = 1 / 4 → ‖p - (c : ℂ)‖ = 1 := fun c hc => by
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      rw [norm_sub_ofReal_sq, hc, key.2]
      norm_num
    have e1 := e (-μ) (by rw [key.1]; ring)
    have e2 := e (1 - μ) (by rw [key.1]; ring)
    refine ⟨ne _, ne _, Complex.ext ?_ ?_⟩
    · rw [(re_im_rotatingForce μ p).1, e1, e2, key.1, Complex.zero_re]
      ring
    · rw [(re_im_rotatingForce μ p).2, e1, e2, Complex.zero_im]
      ring

/-! ### The collinear points -/

/-- The force on the line through the two bodies. -/
noncomputable def lineForce (μ x : ℝ) : ℝ :=
  x - (1 - μ) * ((x + μ) / |x + μ| ^ 3) - μ * ((x - (1 - μ)) / |x - (1 - μ)| ^ 3)

theorem rotatingForce_ofReal (μ x : ℝ) : rotatingForce μ x = (lineForce μ x : ℂ) := by
  have e : ∀ c : ℝ, ‖(x : ℂ) - c‖ = |x - c| := fun c => by
    rw [← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs]
  apply Complex.ext
  · rw [(re_im_rotatingForce μ x).1, e, e, Complex.ofReal_re, Complex.ofReal_re, sub_neg_eq_add,
      lineForce]
    ring
  · rw [(re_im_rotatingForce μ x).2, Complex.ofReal_im, Complex.ofReal_im]
    ring

theorem isEquilibrium_ofReal_iff :
    IsEquilibrium μ x ↔ x ≠ -μ ∧ x ≠ 1 - μ ∧ lineForce μ x = 0 := by
  constructor
  · rintro ⟨a, b, c⟩
    rw [rotatingForce_ofReal, Complex.ofReal_eq_zero] at c
    exact ⟨fun h => a (by rw [h]), fun h => b (by rw [h]), c⟩
  · rintro ⟨a, b, c⟩
    exact ⟨fun h => a (Complex.ofReal_injective h), fun h => b (Complex.ofReal_injective h),
      by rw [rotatingForce_ofReal, c, Complex.ofReal_zero]⟩

/-- `(x - c)/|x - c|³` decreases on each side of `c`. -/
private theorem pull_le {c x y : ℝ} (hxy : x ≤ y) (h : 0 < x - c ∨ y - c < 0) :
    (y - c) / |y - c| ^ 3 ≤ (x - c) / |x - c| ^ 3 := by
  have pos : ∀ z : ℝ, 0 < z → z / |z| ^ 3 = (z ^ 2)⁻¹ := fun z hz => by
    rw [abs_of_pos hz]
    field_simp
  have neg : ∀ z : ℝ, z < 0 → z / |z| ^ 3 = -((-z) ^ 2)⁻¹ := fun z hz => by
    rw [abs_of_neg hz]
    have := hz.ne
    field_simp
  rcases h with h | h
  · have hy : 0 < y - c := by linarith
    rw [pos _ h, pos _ hy]
    exact inv_anti₀ (pow_pos h 2) (pow_le_pow_left₀ h.le (by linarith) 2)
  · have hx : x - c < 0 := by linarith
    rw [neg _ h, neg _ hx, neg_le_neg_iff]
    exact inv_anti₀ (pow_pos (neg_pos.2 h) 2) (pow_le_pow_left₀ (neg_pos.2 h).le (by linarith) 2)

/-- On an interval which contains neither body the force increases strictly. -/
private theorem strictMonoOn_lineForce (h0 : 0 < μ) (h1 : μ < 1) {s : Set ℝ} (hs : s.OrdConnected)
    (ha : -μ ∉ s) (hb : 1 - μ ∉ s) : StrictMonoOn (lineForce μ) s := by
  intro x hx y hy hxy
  have side : ∀ c ∉ s, 0 < x - c ∨ y - c < 0 := fun c hc => by
    by_contra h
    push Not at h
    exact hc (hs.out hx hy ⟨by linarith [h.1], by linarith [h.2]⟩)
  have p1 := pull_le hxy.le (side _ ha)
  rw [sub_neg_eq_add, sub_neg_eq_add] at p1
  have p2 := pull_le hxy.le (side _ hb)
  have q1 := mul_le_mul_of_nonneg_left p1 (sub_pos.2 h1).le
  have q2 := mul_le_mul_of_nonneg_left p2 h0.le
  simp only [lineForce]
  linarith

private theorem continuousOn_lineForce {s : Set ℝ} (ha : -μ ∉ s) (hb : 1 - μ ∉ s) :
    ContinuousOn (lineForce μ) s := by
  intro x hx
  have a : |x + μ| ^ 3 ≠ 0 := pow_ne_zero 3 <| abs_ne_zero.2 fun h =>
    ha (by rwa [show -μ = x by linarith])
  have b : |x - (1 - μ)| ^ 3 ≠ 0 := pow_ne_zero 3 <| abs_ne_zero.2 fun h =>
    hb (by rwa [show 1 - μ = x by linarith])
  unfold lineForce
  fun_prop (disch := assumption)

/-- A zero of the force in an interval on which it takes a negative and a positive value. -/
private theorem existsUnique_zero (h0 : 0 < μ) (h1 : μ < 1) {s : Set ℝ} (hs : s.OrdConnected)
    (ha : -μ ∉ s) (hb : 1 - μ ∉ s) {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) (hfu : lineForce μ u < 0)
    (hfv : 0 < lineForce μ v) : ∃! x, x ∈ s ∧ lineForce μ x = 0 := by
  have hm := strictMonoOn_lineForce h0 h1 hs ha hb
  have huv : u ≤ v := ((hm.lt_iff_lt hu hv).1 (hfu.trans hfv)).le
  have hsub : Icc u v ⊆ s := hs.out hu hv
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc huv
    ((continuousOn_lineForce ha hb).mono hsub) ⟨hfu.le, hfv.le⟩
  exact ⟨x, ⟨hsub hx, hfx⟩, fun y hy => hm.injOn hy.1 (hsub hx) (hy.2.trans hfx.symm)⟩

private theorem lineForce_left (h0 : 0 < μ) (h1 : μ < 1) :
    lineForce μ (-3) < 0 ∧ 0 < lineForce μ 3 := by
  have b : ∀ z : ℝ, 1 ≤ |z| → |z / |z| ^ 3| ≤ 1 := fun z hz => by
    have hz0 : 0 < |z| := one_pos.trans_le hz
    rw [abs_div, abs_pow, abs_abs, div_le_one (pow_pos hz0 3)]
    exact le_self_pow₀ hz three_ne_zero
  have bd : ∀ x : ℝ, |x| = 3 → |(1 - μ) * ((x + μ) / |x + μ| ^ 3)
      + μ * ((x - (1 - μ)) / |x - (1 - μ)| ^ 3)| ≤ 1 := fun x hx => by
    have e1 : 1 ≤ |x + μ| := by
      have := abs_sub_abs_le_abs_add x μ
      rw [abs_of_pos h0] at this
      linarith
    have e2 : 1 ≤ |x - (1 - μ)| := by
      have := abs_sub_abs_le_abs_sub x (1 - μ)
      rw [abs_of_pos (sub_pos.2 h1)] at this
      linarith
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (sub_pos.2 h1), abs_of_pos h0]
    have q1 := mul_le_mul_of_nonneg_left (b _ e1) (sub_pos.2 h1).le
    have q2 := mul_le_mul_of_nonneg_left (b _ e2) h0.le
    linarith
  have l := abs_le.1 (bd (-3) (by norm_num))
  have r := abs_le.1 (bd 3 (by norm_num))
  constructor <;> unfold lineForce
  · linarith [l.1]
  · linarith [r.2]

private theorem lineForce_near (h0 : 0 < μ) (h1 : μ < 1) {m c d : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hmc : d ^ 2 ≤ m / 8) (hd : 0 < d) (hd2 : d ≤ 1 / 2) (hc : c = -μ ∨ c = 1 - μ)
    (hmass : c = -μ → m = 1 - μ) (hmass' : c = 1 - μ → m = μ) :
    lineForce μ (c + d) < 0 ∧ 0 < lineForce μ (c - d) := by
  have pos : d / |d| ^ 3 = (d ^ 2)⁻¹ := by
    rw [abs_of_pos hd]
    field_simp
  have neg : -d / |-d| ^ 3 = -(d ^ 2)⁻¹ := by
    rw [abs_neg, neg_div, pos]
  have big : 8 ≤ m * (d ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hd 2)]
    linarith
  have other : ∀ z : ℝ, 1 / 2 ≤ |z| → |z / |z| ^ 3| ≤ 4 := fun z hz => by
    have hz0 : 0 < |z| := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hz
    rw [abs_div, abs_pow, abs_abs, div_le_iff₀ (pow_pos hz0 3)]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hz 2) hz0.le
    nlinarith
  have half : ∀ e : ℝ, |e| = d → 1 / 2 ≤ |1 + e| ∧ 1 / 2 ≤ |-1 + e| := fun e he => by
    have := abs_le.1 (he.le.trans hd2)
    exact ⟨le_abs.2 (Or.inl (by linarith [this.1])),
      le_abs.2 (Or.inr (by linarith [this.2]))⟩
  have hp := half d (abs_of_pos hd)
  have hn := half (-d) (by rw [abs_neg, abs_of_pos hd])
  rcases hc with rfl | rfl
  · obtain rfl := hmass rfl
    have a1 := abs_le.1 (other _ hp.2)
    have a2 := abs_le.1 (other _ hn.2)
    have e1 : -μ + d + μ = d := by ring
    have e2 : -μ + d - (1 - μ) = -1 + d := by ring
    have e3 : -μ - d + μ = -d := by ring
    have e4 : -μ - d - (1 - μ) = -1 + -d := by ring
    unfold lineForce
    rw [e1, e2, e3, e4, pos, neg]
    have q1 := mul_le_mul_of_nonneg_left a1.1 h0.le
    have q2 := mul_le_mul_of_nonneg_left a2.2 h0.le
    constructor <;> linarith
  · obtain rfl := hmass' rfl
    have a1 := abs_le.1 (other _ hp.1)
    have a2 := abs_le.1 (other _ hn.1)
    have e1 : 1 - m + d + m = 1 + d := by ring
    have e2 : 1 - m + d - (1 - m) = d := by ring
    have e3 : 1 - m - d + m = 1 + -d := by ring
    have e4 : 1 - m - d - (1 - m) = -d := by ring
    unfold lineForce
    rw [e1, e2, e3, e4, pos, neg]
    have q1 := mul_le_mul_of_nonneg_left a1.1 (sub_pos.2 h1).le
    have q2 := mul_le_mul_of_nonneg_left a2.2 (sub_pos.2 h1).le
    constructor <;> linarith

private theorem exists_small (h0 : 0 < μ) (h1 : μ < 1) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 4 ∧ d ^ 2 ≤ μ / 8 ∧ d ^ 2 ≤ (1 - μ) / 8 := by
  have h1' : 0 < 1 - μ := sub_pos.2 h1
  set k := μ * (1 - μ) with hk
  have k0 : 0 < k := mul_pos h0 h1'
  have k1 : k ≤ μ := mul_le_of_le_one_right h0.le (by linarith)
  have k2 : k ≤ 1 - μ := mul_le_of_le_one_left h1'.le h1.le
  have k4 : k ≤ 1 / 4 := by nlinarith [sq_nonneg (μ - 1 / 2)]
  have sq : (k / 4) ^ 2 ≤ k / 8 := by nlinarith [mul_le_mul_of_nonneg_left k4 k0.le]
  exact ⟨k / 4, by positivity, by linarith, sq.trans (by linarith), sq.trans (by linarith)⟩

/-- One equilibrium beyond the first body. -/
theorem existsUnique_line_left (h0 : 0 < μ) (h1 : μ < 1) :
    ∃! x, x < -μ ∧ lineForce μ x = 0 := by
  obtain ⟨d, hd, hd4, -, hd1⟩ := exists_small h0 h1
  have near := lineForce_near h0 h1 (c := -μ) (sub_pos.2 h1) (by linarith) hd1 hd (by linarith)
    (Or.inl rfl) (fun _ => rfl) (fun h => by linarith)
  exact existsUnique_zero h0 h1 (s := Iio (-μ)) ordConnected_Iio (lt_irrefl _)
    (by rw [mem_Iio]; linarith) (u := -3) (v := -μ - d) (by rw [mem_Iio]; linarith)
    (by rw [mem_Iio]; linarith) (lineForce_left h0 h1).1 near.2

/-- One equilibrium between the two bodies. -/
theorem existsUnique_line_middle (h0 : 0 < μ) (h1 : μ < 1) :
    ∃! x, x ∈ Ioo (-μ) (1 - μ) ∧ lineForce μ x = 0 := by
  obtain ⟨d, hd, hd4, hdμ, hd1⟩ := exists_small h0 h1
  have n1 := lineForce_near h0 h1 (c := -μ) (sub_pos.2 h1) (by linarith) hd1 hd (by linarith)
    (Or.inl rfl) (fun _ => rfl) (fun h => by linarith)
  have n2 := lineForce_near h0 h1 (c := 1 - μ) h0 h1.le hdμ hd (by linarith) (Or.inr rfl)
    (fun h => by linarith) (fun _ => rfl)
  exact existsUnique_zero h0 h1 (s := Ioo (-μ) (1 - μ)) ordConnected_Ioo
    (fun h => lt_irrefl _ h.1) (fun h => lt_irrefl _ h.2) (u := -μ + d) (v := 1 - μ - d)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ n1.1 n2.2

/-- One equilibrium beyond the second body. -/
theorem existsUnique_line_right (h0 : 0 < μ) (h1 : μ < 1) :
    ∃! x, 1 - μ < x ∧ lineForce μ x = 0 := by
  obtain ⟨d, hd, hd4, hdμ, -⟩ := exists_small h0 h1
  have near := lineForce_near h0 h1 (c := 1 - μ) h0 h1.le hdμ hd (by linarith) (Or.inr rfl)
    (fun h => by linarith) (fun _ => rfl)
  exact existsUnique_zero h0 h1 (s := Ioi (1 - μ)) ordConnected_Ioi
    (by rw [mem_Ioi]; linarith) (lt_irrefl _) (u := 1 - μ + d) (v := 3)
    (by rw [mem_Ioi]; linarith) (by rw [mem_Ioi]; linarith) near.1 (lineForce_left h0 h1).2

/-- **The five points of Lagrange**: there are exactly five points at which the third body can
rest, three on the line in the three intervals and the two triangular points. -/
theorem exists_equilibria (h0 : 0 < μ) (h1 : μ < 1) :
    ∃ x₁ x₂ x₃ : ℝ, x₁ < -μ ∧ x₂ ∈ Ioo (-μ) (1 - μ) ∧ 1 - μ < x₃ ∧
      ∀ p : ℂ, IsEquilibrium μ p ↔ p = x₁ ∨ p = x₂ ∨ p = x₃ ∨
        p = triangularPoint μ 1 ∨ p = triangularPoint μ (-1) := by
  obtain ⟨x₁, ⟨a1, f1⟩, u1⟩ := existsUnique_line_left h0 h1
  obtain ⟨x₂, ⟨a2, f2⟩, u2⟩ := existsUnique_line_middle h0 h1
  obtain ⟨x₃, ⟨a3, f3⟩, u3⟩ := existsUnique_line_right h0 h1
  refine ⟨x₁, x₂, x₃, a1, a2, a3, fun p => ?_⟩
  have line : ∀ x : ℝ, x ≠ -μ → x ≠ 1 - μ → lineForce μ x = 0 → IsEquilibrium μ x :=
    fun x a b c => isEquilibrium_ofReal_iff.2 ⟨a, b, c⟩
  have tri : ∀ s : ℝ, s ^ 2 = 1 → (triangularPoint μ s).im ≠ 0 := fun s hs => by
    refine mul_ne_zero (fun h => by simp [h] at hs) (by positivity)
  by_cases hy : p.im = 0
  · have hp : p = (p.re : ℂ) := Complex.ext rfl (by simp [hy])
    constructor
    · intro h
      rw [hp] at h ⊢
      obtain ⟨a, b, c⟩ := isEquilibrium_ofReal_iff.1 h
      rcases lt_or_gt_of_ne a with h | h
      · exact Or.inl (congrArg _ (u1 _ ⟨h, c⟩))
      rcases lt_or_gt_of_ne b with h' | h'
      · exact Or.inr (Or.inl (congrArg _ (u2 _ ⟨⟨h, h'⟩, c⟩)))
      · exact Or.inr (Or.inr (Or.inl (congrArg _ (u3 _ ⟨h', c⟩))))
    · rintro (h | h | h | h | h)
      · rw [h]
        exact line _ a1.ne (by linarith) f1
      · rw [h]
        exact line _ a2.1.ne' a2.2.ne f2
      · rw [h]
        exact line _ (by linarith) a3.ne' f3
      · exact absurd (h ▸ hy) (tri 1 (one_pow 2))
      · exact absurd (h ▸ hy) (tri (-1) (by norm_num))
  · rw [isEquilibrium_iff_of_im_ne_zero h0 h1 hy]
    have ne : ∀ x : ℝ, p ≠ x := fun x h => hy (by rw [h, Complex.ofReal_im])
    simp [ne]

/-! ### The radius of Hill -/

/-- `ρ/(μ/3)^(1/3) → 1` if `ρ → 0` and `ρ³/μ → 1/3`. -/
private theorem tendsto_div_rpow {l : Filter ℝ} {ρ g : ℝ → ℝ} (hg : Tendsto g l (𝓝 3))
    (h : ∀ᶠ μ in l, 0 < μ ∧ 0 < ρ μ ∧ μ = ρ μ ^ 3 * g μ) :
    Tendsto (fun μ => ρ μ / (μ / 3) ^ (1 / 3 : ℝ)) l (𝓝 1) := by
  have h3 : Tendsto (fun μ => (3 / g μ) ^ (1 / 3 : ℝ)) l (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (3 : ℝ))).div hg three_ne_zero).rpow_const
      (p := (1 / 3 : ℝ)) (Or.inr (by norm_num))
    simpa using this
  refine h3.congr' ?_
  filter_upwards [h] with μ ⟨hμ, hρ, e⟩
  have hg0 : 0 < g μ := pos_of_mul_pos_right (e ▸ hμ) (pow_nonneg hρ.le 3)
  have c : (ρ μ ^ 3) ^ (1 / 3 : ℝ) = ρ μ := by
    rw [one_div]
    exact_mod_cast pow_rpow_inv_natCast hρ.le three_ne_zero
  have e' : μ / 3 = ρ μ ^ 3 / (3 / g μ) := by
    conv_lhs => rw [e]
    field_simp
  rw [e', div_rpow (pow_nonneg hρ.le 3) (div_nonneg zero_le_three hg0.le), c,
    div_div_cancel₀ hρ.ne']

private theorem tendsto_zero_of_cube_le {ρ : ℝ → ℝ} {k : ℝ}
    (h : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < ρ μ ∧ ρ μ ^ 3 ≤ k * μ) : Tendsto ρ (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun μ : ℝ => (k * μ) ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun μ : ℝ => k * μ) (𝓝[>] 0) (𝓝 (k * 0)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul k
    rw [mul_zero] at this
    simpa using this.rpow_const (p := (1 / 3 : ℝ)) (Or.inr (by norm_num))
  refine squeeze_zero' (h.mono fun μ h => h.1.le) (h.mono fun μ ⟨hρ, hc⟩ => ?_) h1
  have c : (ρ μ ^ 3) ^ (1 / 3 : ℝ) = ρ μ := by
    rw [one_div]
    exact_mod_cast pow_rpow_inv_natCast hρ.le three_ne_zero
  calc ρ μ = (ρ μ ^ 3) ^ (1 / 3 : ℝ) := c.symm
    _ ≤ (k * μ) ^ (1 / 3 : ℝ) := rpow_le_rpow (pow_nonneg hρ.le 3) hc (by norm_num)

/-- **The radius of Hill**, inner point: a family of equilibria between the bodies, at the
distance `ρ` from the second body, has `ρ = (μ/3)^(1/3) (1 + o(1))` for `μ → 0`. -/
theorem tendsto_hill_inner {ρ : ℝ → ℝ}
    (h : ∀ᶠ μ in 𝓝[>] 0, ρ μ ∈ Ioo 0 1 ∧ IsEquilibrium μ ((1 - μ - ρ μ : ℝ) : ℂ)) :
    Tendsto (fun μ => ρ μ / (μ / 3) ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
  set D : ℝ → ℝ := fun r => (1 - r) ^ 2 + r ^ 2 - r ^ 2 * (1 - r) ^ 2 with hD
  set N : ℝ → ℝ := fun r => 3 - 3 * r + r ^ 2 with hN
  have bounds : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < D r ∧ D r ≤ 1 ∧ 1 ≤ N r := fun r hr => by
    have h1 : 0 < 1 - r := sub_pos.2 hr.2
    refine ⟨?_, ?_, ?_⟩
    · have : r ^ 2 * (1 - r) ^ 2 < (1 - r) ^ 2 :=
        mul_lt_of_lt_one_left (pow_pos h1 2) (pow_lt_one₀ hr.1.le hr.2 two_ne_zero)
      simp only [hD]
      linarith [sq_nonneg r]
    · simp only [hD]
      nlinarith [mul_pos hr.1 h1, sq_nonneg (r * (1 - r))]
    · simp only [hN]
      nlinarith [mul_pos hr.1 h1]
  have key : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < μ ∧ ρ μ ∈ Ioo 0 1 ∧ μ * D (ρ μ) = ρ μ ^ 3 * N (ρ μ) := by
    filter_upwards [h, self_mem_nhdsWithin] with μ ⟨hr, he⟩ (hμ : 0 < μ)
    refine ⟨hμ, hr, ?_⟩
    have f := (isEquilibrium_ofReal_iff.1 he).2.2
    have h1 : 0 < 1 - ρ μ := sub_pos.2 hr.2
    have e1 : 1 - μ - ρ μ + μ = 1 - ρ μ := by ring
    have e2 : 1 - μ - ρ μ - (1 - μ) = -ρ μ := by ring
    rw [lineForce, e1, e2, abs_neg, abs_of_pos h1, abs_of_pos hr.1] at f
    have := h1.ne'
    have := hr.1.ne'
    field_simp at f
    simp only [hD, hN]
    linear_combination f
  have h0 : Tendsto ρ (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_of_cube_le (k := 1) (key.mono fun μ ⟨hμ, hr, e⟩ => ⟨hr.1, ?_⟩)
    have b := bounds _ hr
    calc ρ μ ^ 3 ≤ ρ μ ^ 3 * N (ρ μ) := le_mul_of_one_le_right (pow_nonneg hr.1.le 3) b.2.2
      _ = μ * D (ρ μ) := e.symm
      _ ≤ 1 * μ := by rw [one_mul]; exact mul_le_of_le_one_right hμ.le b.2.1
  refine tendsto_div_rpow (g := fun μ => N (ρ μ) / D (ρ μ)) ?_
    (key.mono fun μ ⟨hμ, hr, e⟩ => ⟨hμ, hr.1, ?_⟩)
  · have cN : Continuous N := by fun_prop
    have cD : Continuous D := by fun_prop
    have := ((cN.tendsto 0).comp h0).div ((cD.tendsto 0).comp h0) (by simp [hD])
    simpa [hN, hD, Function.comp_def, Pi.div_def] using this
  · rw [← mul_div_assoc, ← e, mul_div_cancel_right₀ _ (bounds _ hr).1.ne']

/-- **The radius of Hill**, outer point: the same for a family of equilibria beyond the second
body. -/
theorem tendsto_hill_outer {ρ : ℝ → ℝ}
    (h : ∀ᶠ μ in 𝓝[>] 0, 0 < ρ μ ∧ IsEquilibrium μ ((1 - μ + ρ μ : ℝ) : ℂ)) :
    Tendsto (fun μ => ρ μ / (μ / 3) ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
  set D : ℝ → ℝ := fun r => (1 + r) ^ 2 * (1 + r ^ 2) - r ^ 2 with hD
  set N : ℝ → ℝ := fun r => 3 + 3 * r + r ^ 2 with hN
  have key : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < μ ∧ 0 < ρ μ ∧ μ * D (ρ μ) = ρ μ ^ 3 * N (ρ μ) := by
    filter_upwards [h, self_mem_nhdsWithin] with μ ⟨hr, he⟩ (hμ : 0 < μ)
    refine ⟨hμ, hr, ?_⟩
    have f := (isEquilibrium_ofReal_iff.1 he).2.2
    have h1 : 0 < 1 + ρ μ := by linarith
    have e1 : 1 - μ + ρ μ + μ = 1 + ρ μ := by ring
    have e2 : 1 - μ + ρ μ - (1 - μ) = ρ μ := by ring
    rw [lineForce, e1, e2, abs_of_pos h1, abs_of_pos hr] at f
    have := h1.ne'
    have := hr.ne'
    field_simp at f
    simp only [hD, hN]
    linear_combination -f
  have small : ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ < 1 / 3 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  have h0 : Tendsto ρ (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_of_cube_le (k := 3) ((key.and small).mono fun μ ⟨⟨hμ, hr, e⟩, hs⟩ =>
      ⟨hr, ?_⟩)
    have lt1 : ρ μ < 1 := by
      by_contra hc
      push Not at hc
      have h1 : D (ρ μ) ≤ ρ μ * D (ρ μ) := le_mul_of_one_le_left (by
        simp only [hD]
        nlinarith [sq_nonneg (ρ μ), sq_nonneg (1 + ρ μ)]) hc
      have h2 : D (ρ μ) / 3 < ρ μ ^ 3 * N (ρ μ) := by
        have r2 : 1 ≤ ρ μ ^ 2 := one_le_pow₀ hc
        have r3 : ρ μ ^ 2 ≤ ρ μ ^ 3 := pow_le_pow_right₀ hc (by norm_num)
        have r4 : ρ μ ^ 3 ≤ ρ μ ^ 4 := pow_le_pow_right₀ hc (by norm_num)
        have r5 : ρ μ ^ 4 ≤ ρ μ ^ 5 := pow_le_pow_right₀ hc (by norm_num)
        have r1 : ρ μ ≤ ρ μ ^ 2 := le_self_pow₀ hc two_ne_zero
        simp only [hD, hN]
        nlinarith
      have h3 : μ * D (ρ μ) ≤ 1 / 3 * D (ρ μ) := mul_le_mul_of_nonneg_right hs.le (by
        simp only [hD]
        nlinarith [sq_nonneg (ρ μ), sq_nonneg (1 + ρ μ)])
      linarith
    have D9 : D (ρ μ) ≤ 8 := by
      have a : (1 + ρ μ) ^ 2 ≤ 4 := by nlinarith
      have b : 1 + ρ μ ^ 2 ≤ 2 := by nlinarith
      have := mul_le_mul a b (by positivity) (by norm_num)
      simp only [hD]
      nlinarith [sq_nonneg (ρ μ)]
    have N3 : 3 ≤ N (ρ μ) := by
      simp only [hN]
      nlinarith
    have q1 := mul_le_mul_of_nonneg_left N3 (pow_nonneg hr.le 3)
    have q2 := mul_le_mul_of_nonneg_left D9 hμ.le
    linarith
  have Dpos : ∀ r : ℝ, 0 < r → 0 < D r := fun r hr => by
    simp only [hD]
    nlinarith [mul_pos hr hr, sq_nonneg (r ^ 2), pow_pos hr 3]
  refine tendsto_div_rpow (g := fun μ => N (ρ μ) / D (ρ μ)) ?_
    (key.mono fun μ ⟨hμ, hr, e⟩ => ⟨hμ, hr, ?_⟩)
  · have cN : Continuous N := by fun_prop
    have cD : Continuous D := by fun_prop
    have := ((cN.tendsto 0).comp h0).div ((cD.tendsto 0).comp h0) (by simp [hD])
    simpa [hN, hD, Function.comp_def, Pi.div_def] using this
  · rw [← mul_div_assoc, ← e, mul_div_cancel_right₀ _ (Dpos _ hr).ne']

end PhysicsMath.ClassicalMechanics.ThreeBodies

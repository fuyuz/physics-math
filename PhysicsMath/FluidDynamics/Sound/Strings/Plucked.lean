module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhysicsMath.FluidDynamics.Sound.Strings.Energy
public import PhysicsMath.Mathematics.CosineCompleteness
public import PhysicsMath.Mathematics.SineBasis
public import PhysicsMath.Mathematics.SineSquareSum

/-!
# The plucked string

A string of the length `L` is pulled aside by `h` at the point `a` and released from rest. Its
motion is the series `∑ b_n sin(nπx/L) cos(nπct/L)` with
`b_n = 2hL²/(π²n²a(L - a)) sin(πna/L)`. It is d'Alembert's `(S(x - ct) + S(x + ct))/2` with the
odd `2L`-periodic continuation `S` of the initial triangle, and it returns after the time `2L/c`.
The triangle has a corner, so the motion is not twice differentiable: the wave equation holds in
the sense that the motion is a **uniform limit of twice differentiable solutions**. A tone whose
node is the point of plucking is absent (Young), and the energies of the modes add up to the
energy of the initial triangle.

## Physical assumptions
The ideal string (`IsString`) with held ends, and the triangle as the initial displacement, an
idealization of a finger or plectrum.

## Main definitions
- `pluckedShape`, `pluckedAmplitude`, `pluckedSine`, `pluckedMotion`

## Main results
- `pluckedAmplitude_eq_integral`: the `b_n` are the coefficients of the triangle
- `pluckedSine_eqOn`: the series of the triangle converges to it
- `pluckedMotion_eq_dAlembert`, `pluckedMotion_initial`, `pluckedMotion_ends`,
  `pluckedMotion_even`, `pluckedMotion_periodic`
- `tendstoUniformly_pluckedMotion`: the uniform limit of solutions of the wave equation
- `pluckedAmplitude_eq_zero_iff`: Young's law
- `stringEnergy_mode`, `hasSum_pluckedEnergy`, `integral_pluckedShape_energy`

## References
- H. von Helmholtz, *Theorie der Luftschwingungen in Röhren mit offenen Enden*, J. reine angew.
  Math. **57**, 1 (1860), doi 10.1515/crll.1860.57.1
-/

@[expose] public section

open Real Set MeasureTheory Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.FluidDynamics.Sound

/-- The triangle with the height `h` at `a`, zero at `0` and `L`. -/
noncomputable def pluckedShape (L a h x : ℝ) : ℝ :=
  if x ≤ a then h * x / a else h * (L - x) / (L - a)

/-- The amplitude `2hL²/(π²n²a(L - a)) sin(πna/L)` of the `n`-th tone. -/
noncomputable def pluckedAmplitude (L a h : ℝ) (n : ℕ) : ℝ :=
  2 * h * L ^ 2 / (π ^ 2 * n ^ 2 * a * (L - a)) * sin (π * n * a / L)

/-- The series `∑ b_n sin(nπx/L)`. -/
noncomputable def pluckedSine (L a h x : ℝ) : ℝ :=
  ∑' n : ℕ, pluckedAmplitude L a h n * sin (n * π * x / L)

/-- The motion of the plucked string, `∑ b_n sin(nπx/L) cos(nπct/L)`. -/
noncomputable def pluckedMotion (c L a h t x : ℝ) : ℝ :=
  ∑' n : ℕ, pluckedAmplitude L a h n * sin (n * π * x / L) * cos (n * π * c * t / L)

variable {c L a h : ℝ}

private noncomputable def bound (L a h : ℝ) (n : ℕ) : ℝ :=
  |2 * h * L ^ 2 / (π ^ 2 * a * (L - a))| * (1 / (n : ℝ) ^ 2)

private theorem summable_bound (L a h : ℝ) : Summable (bound L a h) :=
  (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _

private theorem abs_amplitude_le (L a h : ℝ) (n : ℕ) :
    |pluckedAmplitude L a h n| ≤ bound L a h n := by
  have e : pluckedAmplitude L a h n
      = 2 * h * L ^ 2 / (π ^ 2 * a * (L - a)) * (1 / (n : ℝ) ^ 2) * sin (π * n * a / L) := by
    unfold pluckedAmplitude
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [e, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2)]
  exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)

private theorem norm_term_le (L a h x : ℝ) (n : ℕ) :
    ‖pluckedAmplitude L a h n * sin (n * π * x / L)‖ ≤ bound L a h n := by
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (abs_amplitude_le ..)

private theorem summable_term (L a h x : ℝ) :
    Summable fun n : ℕ => pluckedAmplitude L a h n * sin (n * π * x / L) :=
  Summable.of_norm_bounded (summable_bound L a h) (norm_term_le L a h x)

theorem continuous_pluckedSine (L a h : ℝ) : Continuous (pluckedSine L a h) :=
  continuous_tsum (fun n => by fun_prop) (summable_bound L a h) fun n x => norm_term_le L a h x n

theorem continuous_pluckedShape (ha : a ≠ 0) (haL : L - a ≠ 0) :
    Continuous (pluckedShape L a h) := by
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    fun x hx => ?_
  rw [hx]
  field_simp

private theorem hasDerivAt_primitive_left (k x : ℝ) (hk : k ≠ 0) :
    HasDerivAt (fun x => sin (k * x) / k ^ 2 - x * cos (k * x) / k) (x * sin (k * x)) x := by
  have d : HasDerivAt (fun x => k * x) k x := by simpa using (hasDerivAt_id' x).const_mul k
  refine ((d.sin.div_const (k ^ 2)).sub (((hasDerivAt_id' x).mul d.cos).div_const k)).congr_deriv ?_
  field_simp
  ring

private theorem hasDerivAt_primitive_right (L k x : ℝ) (hk : k ≠ 0) :
    HasDerivAt (fun x => -((L - x) * cos (k * x)) / k - sin (k * x) / k ^ 2)
      ((L - x) * sin (k * x)) x := by
  have d : HasDerivAt (fun x => k * x) k x := by simpa using (hasDerivAt_id' x).const_mul k
  refine ((((hasDerivAt_id' x).const_sub L).mul d.cos).neg.div_const k |>.sub
    (d.sin.div_const (k ^ 2))).congr_deriv ?_
  field_simp
  ring

/-- **The amplitudes** `b_n` are the coefficients `(2/L) ∫ f sin(nπx/L)` of the triangle. -/
theorem pluckedAmplitude_eq_integral (ha : 0 < a) (haL : a < L) {n : ℕ} (hn : n ≠ 0) :
    pluckedAmplitude L a h n
      = 2 / L * ∫ x in (0 : ℝ)..L, pluckedShape L a h x * sin (n * π * x / L) := by
  have hL : 0 < L := ha.trans haL
  have haL' : L - a ≠ 0 := (sub_pos.2 haL).ne'
  set k := (n : ℝ) * π / L with hk
  have hk0 : k ≠ 0 := div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hn) pi_ne_zero) hL.ne'
  have hkL : k * L = n * π := by
    rw [hk]
    field_simp
  have e : ∀ x : ℝ, (n : ℝ) * π * x / L = k * x := fun x => by
    rw [hk]
    ring
  simp only [e]
  have hf : Continuous fun x => pluckedShape L a h x * sin (k * x) :=
    (continuous_pluckedShape ha.ne' haL').mul (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a) (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)]
  have h1 : ∫ x in (0 : ℝ)..a, pluckedShape L a h x * sin (k * x)
      = h / a * (sin (k * a) / k ^ 2 - a * cos (k * a) / k) := by
    have : ∫ x in (0 : ℝ)..a, pluckedShape L a h x * sin (k * x)
        = ∫ x in (0 : ℝ)..a, h / a * (x * sin (k * x)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le ha.le] at hx
      simp only [pluckedShape, ite_eq_left hx.2]
      ring
    rw [this, intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_primitive_left k x hk0)
      ((by fun_prop : Continuous fun x => x * sin (k * x)).intervalIntegrable _ _)]
    simp
  have h2 : ∫ x in a..L, pluckedShape L a h x * sin (k * x)
      = h / (L - a) * ((L - a) * cos (k * a) / k + sin (k * a) / k ^ 2) := by
    have : ∫ x in a..L, pluckedShape L a h x * sin (k * x)
        = ∫ x in a..L, h / (L - a) * ((L - x) * sin (k * x)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le haL.le] at hx
      rcases hx.1.eq_or_lt with rfl | hxa
      · simp only [pluckedShape, ite_eq_left le_rfl]
        field_simp
      · simp only [pluckedShape, ite_eq_right hxa.not_ge]
        ring
    rw [this, intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_primitive_right L k x hk0)
      ((by fun_prop : Continuous fun x => (L - x) * sin (k * x)).intervalIntegrable _ _)]
    have hs : sin (k * L) = 0 := by rw [hkL, sin_nat_mul_pi]
    simp only [sub_self, zero_mul, neg_zero, zero_div, hs]
    ring
  have eb : π * n * a / L = k * a := by
    rw [hk]
    ring
  have hπ : π ^ 2 * (n : ℝ) ^ 2 = k ^ 2 * L ^ 2 := by
    rw [hk]
    field_simp
  rw [h1, h2, pluckedAmplitude, eb, hπ]
  have := ha.ne'
  have := hL.ne'
  field_simp
  ring

/-- **The series of the triangle converges to it** on the string. -/
theorem pluckedSine_eqOn (ha : 0 < a) (haL : a < L) :
    EqOn (pluckedSine L a h) (pluckedShape L a h) (Icc 0 L) := by
  have hL : 0 < L := ha.trans haL
  have haL' : L - a ≠ 0 := (sub_pos.2 haL).ne'
  have hf := continuous_pluckedShape (h := h) ha.ne' haL'
  have hS := continuous_pluckedSine L a h
  -- the coefficients of the series
  have coeff : ∀ m : ℕ, ∫ x in (0 : ℝ)..L, sin ((m + 1) * π * x / L) * pluckedSine L a h x
      = pluckedAmplitude L a h (m + 1) * (L / 2) := by
    intro m
    set F : ℕ → ℝ → ℝ := fun n x =>
      sin ((m + 1) * π * x / L) * (pluckedAmplitude L a h n * sin (n * π * x / L)) with hF
    have hsum : HasSum (fun n => ∫ x in (0 : ℝ)..L, F n x)
        (∫ x in (0 : ℝ)..L, sin ((m + 1) * π * x / L) * pluckedSine L a h x) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (bound := fun n _ => bound L a h n) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
      · exact (by fun_prop : Continuous (F n)).aestronglyMeasurable
      · refine ae_of_all _ fun x _ => ?_
        simp only [hF, norm_mul]
        rw [← norm_mul (pluckedAmplitude L a h n)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)).trans
          (norm_term_le ..)
      · exact ae_of_all _ fun _ _ => summable_bound L a h
      · exact intervalIntegrable_const
      · exact ae_of_all _ fun x _ => (summable_term L a h x).hasSum.mul_left _
    have hterm : ∀ n : ℕ, ∫ x in (0 : ℝ)..L, F n x
        = pluckedAmplitude L a h n
          * ∫ x in (0 : ℝ)..L, sin ((m + 1) * π * x / L) * sin (n * π * x / L) := by
      intro n
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => by
        simp only [hF]
        ring
    have hsingle : HasSum (fun n => ∫ x in (0 : ℝ)..L, F n x)
        (pluckedAmplitude L a h (m + 1) * (L / 2)) := by
      have e : (∫ x in (0 : ℝ)..L, F (m + 1) x) = pluckedAmplitude L a h (m + 1) * (L / 2) := by
        rw [hterm]
        push_cast
        rw [integral_sin_mul_sin hL, ite_eq_left rfl]
      rw [← e]
      refine hasSum_single (m + 1) fun n hn => ?_
      rcases n with _ | k
      · rw [hterm]
        simp [pluckedAmplitude]
      · rw [hterm]
        push_cast
        rw [integral_sin_mul_sin hL, ite_eq_right (fun h => hn (by rw [h])), mul_zero]
    exact hsum.unique hsingle
  set g : ℝ → ℂ := fun x => ((pluckedSine L a h x - pluckedShape L a h x : ℝ) : ℂ) with hg
  have hgc : Continuous g := Complex.continuous_ofReal.comp (hS.sub hf)
  have h0 := eqOn_zero_of_integral_sin_eq_zero hL hgc fun m => by
    have hc : Continuous fun x => sin ((m + 1) * π * x / L) := by fun_prop
    have e : (fun x => (sin ((m + 1) * π * x / L) : ℂ) * g x)
        = fun x => ((sin ((m + 1) * π * x / L) * pluckedSine L a h x
          - pluckedShape L a h x * sin ((m + 1) * π * x / L) : ℝ) : ℂ) := by
      funext x
      simp only [hg]
      push_cast
      ring
    rw [e, intervalIntegral.integral_ofReal, intervalIntegral.integral_sub
      (f := fun x => sin ((m + 1) * π * x / L) * pluckedSine L a h x)
      (g := fun x => pluckedShape L a h x * sin ((m + 1) * π * x / L))
      ((hc.mul hS).intervalIntegrable _ _) ((hf.mul hc).intervalIntegrable _ _), coeff]
    have hc2 := pluckedAmplitude_eq_integral (h := h) ha haL (n := m + 1) (Nat.succ_ne_zero m)
    push_cast at hc2
    rw [hc2]
    have := hL.ne'
    norm_cast
    push_cast
    field_simp
    ring
  intro x hx
  have := h0 hx
  simp only [hg, Pi.zero_apply] at this
  exact sub_eq_zero.1 (Complex.ofReal_eq_zero.1 this)

/-- **D'Alembert's form**: the motion is `(S(x - ct) + S(x + ct))/2`. -/
theorem pluckedMotion_eq_dAlembert (c L a h t x : ℝ) :
    pluckedMotion c L a h t x
      = (pluckedSine L a h (x - c * t) + pluckedSine L a h (x + c * t)) / 2 := by
  rw [pluckedMotion, pluckedSine, pluckedSine,
    ← (summable_term L a h _).tsum_add (summable_term L a h _), ← tsum_div_const]
  refine tsum_congr fun n => ?_
  have e1 : (n : ℝ) * π * (x - c * t) / L = n * π * x / L - n * π * c * t / L := by ring
  have e2 : (n : ℝ) * π * (x + c * t) / L = n * π * x / L + n * π * c * t / L := by ring
  rw [e1, e2, sin_sub, sin_add]
  ring

/-- **The initial displacement** is the triangle. -/
theorem pluckedMotion_initial (ha : 0 < a) (haL : a < L) (c : ℝ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    pluckedMotion c L a h 0 x = pluckedShape L a h x := by
  rw [pluckedMotion_eq_dAlembert, mul_zero, sub_zero, add_zero, add_self_div_two,
    pluckedSine_eqOn ha haL hx]

/-- **Released from rest**: the motion is even in the time. -/
theorem pluckedMotion_even (c L a h t x : ℝ) :
    pluckedMotion c L a h (-t) x = pluckedMotion c L a h t x := by
  rw [pluckedMotion_eq_dAlembert, pluckedMotion_eq_dAlembert, mul_neg, sub_neg_eq_add,
    ← sub_eq_add_neg, add_comm]

/-- **The ends are held.** -/
theorem pluckedMotion_ends (c a h t : ℝ) (hL : L ≠ 0) :
    pluckedMotion c L a h t 0 = 0 ∧ pluckedMotion c L a h t L = 0 := by
  constructor
  · simp [pluckedMotion]
  · have : ∀ n : ℕ, sin (n * π * L / L) = 0 := fun n => by
      rw [mul_div_cancel_right₀ _ hL, sin_nat_mul_pi]
    simp [pluckedMotion, this]

/-- **The motion returns** after the time `2L/c`. -/
theorem pluckedMotion_periodic (hc : c ≠ 0) (hL : L ≠ 0) (a h t x : ℝ) :
    pluckedMotion c L a h (t + 2 * L / c) x = pluckedMotion c L a h t x := by
  refine tsum_congr fun n => ?_
  have e : (n : ℝ) * π * c * (t + 2 * L / c) / L = n * π * c * t / L + n * (2 * π) := by
    field_simp
  rw [e, cos_add_nat_mul_two_pi]

/-- **In which sense the wave equation holds**: the motion is the uniform limit of the partial
sums, which are twice differentiable solutions of the wave equation. -/
theorem tendstoUniformly_pluckedMotion (c L a h : ℝ) :
    ∃ Y : ℕ → ℝ → ℝ → ℝ, (∀ N, IsWave1D c (Y N)) ∧
      TendstoUniformly (fun N => ↿(Y N)) ↿(pluckedMotion c L a h) atTop := by
  refine ⟨fun N t x => ∑ n ∈ Finset.range N,
    pluckedAmplitude L a h n * sin (n * π * x / L) * cos (n * π * c * t / L), fun N => ?_, ?_⟩
  · set F : ℝ → ℝ := fun z => ∑ n ∈ Finset.range N,
      pluckedAmplitude L a h n / 2 * sin (n * π * z / L) with hF
    have hF2 : ContDiff ℝ 2 F := ContDiff.sum fun n _ => by fun_prop
    have e : (fun t x => ∑ n ∈ Finset.range N,
        pluckedAmplitude L a h n * sin (n * π * x / L) * cos (n * π * c * t / L))
        = fun t x => F (x - c * t) + F (x + c * t) := by
      funext t x
      simp only [hF, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have e1 : (n : ℝ) * π * (x - c * t) / L = n * π * x / L - n * π * c * t / L := by ring
      have e2 : (n : ℝ) * π * (x + c * t) / L = n * π * x / L + n * π * c * t / L := by ring
      rw [e1, e2, sin_sub, sin_add]
      ring
    beta_reduce
    rw [e]
    exact isWave1D_add c hF2 hF2
  · refine tendstoUniformly_tsum_nat (summable_bound L a h) fun n p => ?_
    obtain ⟨t, x⟩ := p
    change ‖pluckedAmplitude L a h n * sin (n * π * x / L) * cos (n * π * c * t / L)‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)).trans (norm_term_le ..)

/-- **Young's law**: the `n`-th tone is absent exactly if the string is plucked at one of its
nodes, `sin(πna/L) = 0`. -/
theorem pluckedAmplitude_eq_zero_iff (ha : 0 < a) (haL : a < L) (hh : h ≠ 0) {n : ℕ}
    (hn : n ≠ 0) : pluckedAmplitude L a h n = 0 ↔ sin (π * n * a / L) = 0 := by
  have h1 : L ≠ 0 := (ha.trans haL).ne'
  have h2 : L - a ≠ 0 := (sub_pos.2 haL).ne'
  have h3 : 2 * h * L ^ 2 / (π ^ 2 * n ^ 2 * a * (L - a)) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hh) (pow_ne_zero 2 h1))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 pi_ne_zero)
        (pow_ne_zero 2 (Nat.cast_ne_zero.2 hn))) ha.ne') h2)
  rw [pluckedAmplitude, mul_eq_zero, or_iff_right h3]

/-- **The energy of a mode** `b sin(nπx/L) cos(nπct/L)` of a string, `c² = τ/μ`, is
`τπ²n²b²/(4L)`. -/
theorem stringEnergy_mode {μ τ : ℝ} (hc : μ * c ^ 2 = τ) (hL : 0 < L) (b t : ℝ) {n : ℕ}
    (hn : n ≠ 0) :
    stringEnergy μ τ L (fun t x => b * sin (n * π * x / L) * cos (n * π * c * t / L)) t
      = τ * π ^ 2 * n ^ 2 * b ^ 2 / (4 * L) := by
  set k := (n : ℝ) * π / L with hk
  have hk0 : k ≠ 0 := div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hn) pi_ne_zero) hL.ne'
  have ex : ∀ x : ℝ, (n : ℝ) * π * x / L = k * x := fun x => by
    rw [hk]
    ring
  have et : ∀ s : ℝ, (n : ℝ) * π * c * s / L = k * c * s := fun s => by
    rw [hk]
    ring
  have dt : ∀ x : ℝ, deriv (fun s => b * sin (k * x) * cos (k * c * s)) t
      = -(b * sin (k * x) * (k * c) * sin (k * c * t)) := fun x => by
    have d : HasDerivAt (fun s => k * c * s) (k * c) t := by
      simpa using (hasDerivAt_id' t).const_mul (k * c)
    rw [(d.cos.const_mul _).deriv]
    ring
  have dx : ∀ x : ℝ, deriv (fun y => b * sin (k * y) * cos (k * c * t)) x
      = b * (cos (k * x) * k) * cos (k * c * t) := fun x => by
    have d : HasDerivAt (fun y => k * y) k x := by simpa using (hasDerivAt_id' x).const_mul k
    exact ((d.sin.const_mul b).mul_const _).deriv
  have hkL : k * L = n * π := by
    rw [hk]
    field_simp
  have hcos : ∫ x in (0 : ℝ)..L, cos (2 * (k * x)) = 0 := by
    have h2 : (2 * k) ≠ 0 := mul_ne_zero two_ne_zero hk0
    have e : (fun x => cos (2 * (k * x))) = fun x => cos (2 * k * x) :=
      funext fun x => by rw [mul_assoc]
    rw [e, intervalIntegral.integral_comp_mul_left _ h2, integral_cos, mul_zero, sin_zero,
      sub_zero, mul_assoc, hkL, show 2 * ((n : ℝ) * π) = ((2 * n : ℕ) : ℝ) * π by push_cast; ring,
      sin_nat_mul_pi, smul_zero]
  have eint : ∀ x : ℝ, (μ * (-(b * sin (k * x) * (k * c) * sin (k * c * t))) ^ 2
        + τ * (b * (cos (k * x) * k) * cos (k * c * t)) ^ 2) / 2
      = τ * b ^ 2 * k ^ 2 / 4
        + τ * b ^ 2 * k ^ 2 / 4 * (cos (k * c * t) ^ 2 - sin (k * c * t) ^ 2)
          * cos (2 * (k * x)) := fun x => by
    rw [cos_two_mul, ← hc]
    linear_combination (μ * c ^ 2 * b ^ 2 * k ^ 2 * sin (k * c * t) ^ 2 / 2) * sin_sq_add_cos_sq
        (k * x)
      + (μ * c ^ 2 * b ^ 2 * k ^ 2 / 4) * sin_sq_add_cos_sq (k * c * t)
  simp only [stringEnergy, ex, et, dt, dx, eint]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((by fun_prop : Continuous fun x => _ * cos (2 * (k * x))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hcos, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
  rw [hk]
  field_simp

/-- **The energies of the modes add up** to `(τh²/2)(1/a + 1/(L - a))`. -/
theorem hasSum_pluckedEnergy (τ h : ℝ) (ha : 0 < a) (haL : a < L) :
    HasSum (fun n : ℕ => τ * π ^ 2 * n ^ 2 * pluckedAmplitude L a h n ^ 2 / (4 * L))
      (τ * h ^ 2 / 2 * (1 / a + 1 / (L - a))) := by
  have hL : 0 < L := ha.trans haL
  have haL' : L - a ≠ 0 := (sub_pos.2 haL).ne'
  have hx : a / L ∈ Icc (0 : ℝ) 1 := ⟨(div_pos ha hL).le, (div_le_one hL).2 haL.le⟩
  have hs := (hasSum_sin_sq_div_sq hx).mul_left
    (τ * h ^ 2 * L ^ 3 / (π ^ 2 * a ^ 2 * (L - a) ^ 2))
  have e : τ * h ^ 2 * L ^ 3 / (π ^ 2 * a ^ 2 * (L - a) ^ 2)
      * (π ^ 2 * (a / L) * (1 - a / L) / 2) = τ * h ^ 2 / 2 * (1 / a + 1 / (L - a)) := by
    have := ha.ne'
    have := hL.ne'
    have := pi_ne_zero
    field_simp
    ring
  rw [e] at hs
  refine hs.congr_fun fun n => ?_
  have earg : π * n * (a / L) = π * n * a / L := by ring
  rcases eq_or_ne n 0 with rfl | hn
  · simp [pluckedAmplitude]
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have := ha.ne'
  have := hL.ne'
  have := pi_ne_zero
  rw [earg, pluckedAmplitude]
  field_simp
  ring

/-- The energy `∫ τ f'²/2` of the initial triangle is the sum of the energies of the modes. -/
theorem integral_pluckedShape_energy (τ h : ℝ) (ha : 0 < a) (haL : a < L) :
    ∫ x in (0 : ℝ)..L, τ * deriv (pluckedShape L a h) x ^ 2 / 2
      = τ * h ^ 2 / 2 * (1 / a + 1 / (L - a)) := by
  have haL' : L - a ≠ 0 := (sub_pos.2 haL).ne'
  have d1 : ∀ x < a, deriv (pluckedShape L a h) x = h / a := fun x hx => by
    have he : pluckedShape L a h =ᶠ[𝓝 x] fun y => h / a * y := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [pluckedShape, ite_eq_left (le_of_lt hy)]
      ring
    rw [he.deriv_eq, ((hasDerivAt_id' x).const_mul (h / a)).deriv, mul_one]
  have d2 : ∀ x, a < x → deriv (pluckedShape L a h) x = -(h / (L - a)) := fun x hx => by
    have he : pluckedShape L a h =ᶠ[𝓝 x] fun y => h / (L - a) * (L - y) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [pluckedShape, ite_eq_right (not_le.2 hy)]
      ring
    rw [he.deriv_eq, (((hasDerivAt_id' x).const_sub L).const_mul (h / (L - a))).deriv, mul_neg,
      mul_one]
  have e1 : ∀ᵐ x, x ∈ uIoc 0 a →
      τ * deriv (pluckedShape L a h) x ^ 2 / 2 = τ * (h / a) ^ 2 / 2 := by
    filter_upwards [Measure.ae_ne volume a] with x hxa hx
    rw [uIoc_of_le ha.le] at hx
    rw [d1 x (lt_of_le_of_ne hx.2 hxa)]
  have e2 : ∀ᵐ x, x ∈ uIoc a L →
      τ * deriv (pluckedShape L a h) x ^ 2 / 2 = τ * (h / (L - a)) ^ 2 / 2 := by
    refine ae_of_all _ fun x hx => ?_
    rw [uIoc_of_le haL.le] at hx
    rw [d2 x hx.1, neg_sq]
  have i1 : IntervalIntegrable (fun x => τ * deriv (pluckedShape L a h) x ^ 2 / 2) volume 0 a :=
    (intervalIntegrable_const (c := τ * (h / a) ^ 2 / 2)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 (e1.mono fun x hx hm => (hx hm).symm))
  have i2 : IntervalIntegrable (fun x => τ * deriv (pluckedShape L a h) x ^ 2 / 2) volume a L :=
    (intervalIntegrable_const (c := τ * (h / (L - a)) ^ 2 / 2)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 (e2.mono fun x hx hm => (hx hm).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_ae e1, intervalIntegral.integral_congr_ae e2,
    intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  have := ha.ne'
  field_simp

end PhysicsMath.FluidDynamics.Sound

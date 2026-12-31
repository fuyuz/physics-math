module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A model of the cascade of energy

The motions of the wave number `λʲ` (`λ > 1` in the applications) are described by one number
`a_j`, which is fed by the level below and, if `a_{j+1} ≥ 0`, feeds the level above:
`a_j' = λʲ a_{j-1}² - λʲ⁺¹ a_j a_{j+1} - ν λ²ʲ a_j + f δ_{j0}`, with `a_{-1} = 0`
(Desnyansky and Novikov; Katz and Pavlović).

The energy `½ Σ_{j ≤ J} a_j²` of the first levels changes by the work of the force, the friction
and the flux `Π_J = λᴶ⁺¹ a_J² a_{J+1}` to higher levels. Without friction there is a stationary
state in which this flux is the same through every level, `a_j = f^{1/2} λ^{-1/3} λ^{-j/3}`
(the exponent `1/3` of Kolmogorov): the work of the force disappears into ever smaller motions,
although `ν = 0`. It is the only stationary state with positive `a_j` that does not grow faster
than exponentially in `j`.

## Physical assumptions
The equations describe a system (`IsShellSolution`); they are not postulates.
- The model of the cascade. It is **not derived** from the equations of Euler or of Navier and
  Stokes: it keeps one number per scale and only the transfer to the next smaller scale.

## Main definitions
- `shellRate`, `IsShellSolution`, `IsStationaryShell`
- `shellEnergy`, `shellFlux`, `kolmogorovState`

## Main results
- `IsShellSolution.hasDerivAt_shellEnergy`: the balance of energy of the first `J + 1` levels
- `isStationaryShell_kolmogorov`, `shellFlux_kolmogorov`: the stationary state with constant flux
- `IsStationaryShell.eq_kolmogorov`: it is the only one with `a_j ≤ C Mʲ`
- `isStationaryShell_kolmogorov_mul_rpow`: without this bound there are others

## Not covered
The existence of solutions that depend on time, the stability of the stationary state, finite
time blow-up, stationary states with friction, the statistics of real turbulence.

## References
- A. N. Kolmogorov, *The local structure of turbulence in incompressible viscous fluid for very
  large Reynolds numbers* (1941), reprinted in Proc. R. Soc. A **434**, 9 (1991)
- N. H. Katz, N. Pavlović, *Finite time blow-up for a dyadic model of the Euler equations*,
  Trans. Amer. Math. Soc. **357**, 695 (2005)
- A. Cheskidov, S. Friedlander, N. Pavlović, *Inviscid dyadic model of turbulence: The fixed
  point and Onsager's conjecture*, J. Math. Phys. **48**, 065503 (2007)
-/

@[expose] public section

open Filter Real
open scoped Topology

namespace PhysicsMath.FluidDynamics.Turbulence

/-- The rate of change of the level `j` in the state `a`: the gain `λʲ a_{j-1}²` from the level
below (the force `f` for `j = 0`), the loss `λʲ⁺¹ a_j a_{j+1}` to the level above and the
friction `ν λ²ʲ a_j`. -/
def shellRate (lam ν f : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  (if j = 0 then f else lam ^ j * a (j - 1) ^ 2)
    - lam ^ (j + 1) * a j * a (j + 1) - ν * lam ^ (2 * j) * a j

/-- A solution of the **model of the cascade** for the times `t ≥ 0`. -/
def IsShellSolution (lam ν f : ℝ) (a : ℕ → ℝ → ℝ) : Prop :=
  ∀ j t, 0 ≤ t → HasDerivAt (a j) (shellRate lam ν f (fun k => a k t) j) t

/-- A stationary state of the model: every rate vanishes. -/
def IsStationaryShell (lam ν f : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ j, shellRate lam ν f a j = 0

/-- The energy `½ Σ_{j ≤ J} a_j²` of the levels up to `J`. -/
noncomputable def shellEnergy (J : ℕ) (a : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range (J + 1), a j ^ 2) / 2

/-- The flux of energy `Π_J = λᴶ⁺¹ a_J² a_{J+1}` from the levels up to `J` to the higher ones. -/
def shellFlux (lam : ℝ) (J : ℕ) (a : ℕ → ℝ) : ℝ :=
  lam ^ (J + 1) * a J ^ 2 * a (J + 1)

variable {lam ν f : ℝ}

/-- A stationary state is a solution that does not depend on time. -/
theorem IsStationaryShell.isShellSolution {a : ℕ → ℝ} (h : IsStationaryShell lam ν f a) :
    IsShellSolution lam ν f fun j _ => a j := fun j t _ => by
  simpa only [h j] using hasDerivAt_const t (a j)

private theorem sum_mul_shellRate (a : ℕ → ℝ) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), a j * shellRate lam ν f a j
      = f * a 0 - ν * ∑ j ∈ Finset.range (J + 1), lam ^ (2 * j) * a j ^ 2
        - shellFlux lam J a := by
  induction J with
  | zero =>
    simp [shellRate, shellFlux]
    ring
  | succ J ih =>
    rw [Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun j => lam ^ (2 * j) * a j ^ 2) (J + 1)]
    simp only [shellRate, shellFlux, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel]
    ring

/-- **The balance of energy**: the energy of the levels up to `J` changes by the work `f a_0` of
the force, the friction and the flux to the higher levels. -/
theorem IsShellSolution.hasDerivAt_shellEnergy {a : ℕ → ℝ → ℝ} (h : IsShellSolution lam ν f a)
    (J : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => shellEnergy J fun j => a j s)
      (f * a 0 t - ν * ∑ j ∈ Finset.range (J + 1), lam ^ (2 * j) * a j t ^ 2
        - shellFlux lam J fun j => a j t) t := by
  have hs : HasDerivAt (fun s => ∑ j ∈ Finset.range (J + 1), a j s ^ 2)
      (∑ j ∈ Finset.range (J + 1),
        2 * a j t ^ 1 * shellRate lam ν f (fun k => a k t) j) t :=
    HasDerivAt.fun_sum fun j _ => (h j t ht).fun_pow 2
  refine (hs.div_const 2).congr_deriv ?_
  rw [← sum_mul_shellRate (fun j => a j t) J, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### The stationary state with a constant flux -/

/-- The factor `λ^{-1/3}` between the levels of the state of Kolmogorov. -/
noncomputable def cascadeRatio (lam : ℝ) : ℝ := lam ^ (-(3 : ℝ)⁻¹)

theorem cascadeRatio_pos (hlam : 0 < lam) : 0 < cascadeRatio lam := rpow_pos_of_pos hlam _

theorem mul_cascadeRatio_pow_three (hlam : 0 < lam) : lam * cascadeRatio lam ^ 3 = 1 := by
  have h : (lam ^ (3 : ℝ)⁻¹) ^ 3 = lam := by
    simpa using rpow_inv_natCast_pow hlam.le (n := 3) three_ne_zero
  rw [cascadeRatio, rpow_neg hlam.le, inv_pow, h, mul_inv_cancel₀ hlam.ne']

/-- The **state of Kolmogorov** `a_j = f^{1/2} λ^{-1/3} λ^{-j/3}`. -/
noncomputable def kolmogorovState (lam f : ℝ) (j : ℕ) : ℝ := √f * cascadeRatio lam ^ (j + 1)

theorem kolmogorovState_pos (hlam : 0 < lam) (hf : 0 < f) (j : ℕ) :
    0 < kolmogorovState lam f j :=
  mul_pos (sqrt_pos.2 hf) (pow_pos (cascadeRatio_pos hlam) _)

/-- The state of Kolmogorov is stationary without friction. -/
theorem isStationaryShell_kolmogorov (hlam : 0 < lam) (hf : 0 ≤ f) :
    IsStationaryShell lam 0 f (kolmogorovState lam f) := by
  have h3 := mul_cascadeRatio_pow_three hlam
  have hs : √f ^ 2 = f := sq_sqrt hf
  intro j
  cases j with
  | zero =>
    simp only [shellRate, kolmogorovState, ite_true, zero_add, pow_one, zero_mul, sub_zero]
    linear_combination (-(√f ^ 2)) * h3 - hs
  | succ j =>
    simp only [shellRate, kolmogorovState, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ite_false, Nat.add_sub_cancel, zero_mul, sub_zero]
    linear_combination (-(lam ^ (j + 1) * √f ^ 2 * cascadeRatio lam ^ (2 * j + 2))) * h3

/-- **The flux through every level equals the work of the force**, `Π_J = f a_0`. -/
theorem shellFlux_kolmogorov (hlam : 0 < lam) (hf : 0 ≤ f) (J : ℕ) :
    shellFlux lam J (kolmogorovState lam f) = f * kolmogorovState lam f 0 := by
  have h3 : (lam * cascadeRatio lam ^ 3) ^ (J + 1) = 1 := by
    rw [mul_cascadeRatio_pow_three hlam, one_pow]
  have hs : √f ^ 2 = f := sq_sqrt hf
  simp only [shellFlux, kolmogorovState]
  calc lam ^ (J + 1) * (√f * cascadeRatio lam ^ (J + 1)) ^ 2
        * (√f * cascadeRatio lam ^ (J + 1 + 1))
      = √f ^ 2 * (√f * cascadeRatio lam ^ (0 + 1))
          * (lam * cascadeRatio lam ^ 3) ^ (J + 1) := by ring
    _ = f * (√f * cascadeRatio lam ^ (0 + 1)) := by rw [h3, hs, mul_one]

/-! ### Which stationary states there are -/

/-- Without a bound there are further positive stationary states: the state of Kolmogorov times
`c^{(1 + 2 (-2)ʲ)/3}`, for every `c > 0`. For `c ≠ 1` these factors grow doubly exponentially on
every second level. -/
theorem isStationaryShell_kolmogorov_mul_rpow (hlam : 0 < lam) (hf : 0 ≤ f) {c : ℝ}
    (hc : 0 < c) :
    IsStationaryShell lam 0 f
      fun j => kolmogorovState lam f j * c ^ ((1 + 2 * (-2 : ℝ) ^ j) / 3) := by
  set e : ℕ → ℝ := fun j => (1 + 2 * (-2 : ℝ) ^ j) / 3 with he
  have hrec : ∀ j, (c ^ e j) ^ 2 = c ^ e (j + 1) * c ^ e (j + 2) := fun j => by
    rw [sq, ← rpow_add hc, ← rpow_add hc]
    congr 1
    simp only [he, pow_succ]
    ring
  have h := isStationaryShell_kolmogorov hlam hf
  intro j
  cases j with
  | zero =>
    have h0 := h 0
    simp only [shellRate, ite_true, zero_add, pow_one, zero_mul, sub_zero] at h0 ⊢
    norm_num [rpow_neg_one]
    field_simp
    linear_combination h0
  | succ j =>
    have h1 := h (j + 1)
    simp only [shellRate, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel, zero_mul, sub_zero] at h1 ⊢
    have h2 := hrec j
    simp only [he] at h2 ⊢
    linear_combination
      (c ^ ((1 + 2 * (-2 : ℝ) ^ (j + 1)) / 3) * c ^ ((1 + 2 * (-2 : ℝ) ^ (j + 2)) / 3)) * h1
      + lam ^ (j + 1) * kolmogorovState lam f j ^ 2 * h2

/-- The solutions of `β₁ = -β₀`, `β_{j+2} = 2 β_j - β_{j+1}` that stay below a line vanish. -/
private theorem eq_zero_of_recurrence_of_le {β : ℕ → ℝ} {A B : ℝ} (h1 : β 1 = -β 0)
    (hrec : ∀ j, β (j + 2) = 2 * β j - β (j + 1)) (hle : ∀ j : ℕ, β j ≤ A + B * j) :
    β 0 = 0 := by
  have hform : ∀ j, β j = β 0 * (1 + 2 * (-2) ^ j) / 3 ∧
      β (j + 1) = β 0 * (1 + 2 * (-2) ^ (j + 1)) / 3 := by
    intro j
    induction j with
    | zero => exact ⟨by ring, by rw [zero_add, h1]; ring⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec, ih.1, ih.2]
      ring
  by_contra h0
  have habs : 0 < |β 0| := abs_pos.2 h0
  -- on every second level `β` grows like `4ⁿ`
  have hgrow : ∀ n : ℕ, ∃ j : ℕ, j ≤ 2 * n + 1 ∧ |β 0| * ((2 / 3) * 4 ^ n) ≤ β j := by
    intro n
    have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    have e : (-2 : ℝ) ^ (2 * n) = 4 ^ n := by
      rw [pow_mul]
      norm_num
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · refine ⟨2 * n + 1, le_rfl, ?_⟩
      rw [(hform (2 * n + 1)).1, pow_succ, e, abs_of_neg hneg]
      nlinarith
    · refine ⟨2 * n, by lia, ?_⟩
      rw [(hform (2 * n)).1, e, abs_of_pos hpos]
      nlinarith
  have hlim : Tendsto (fun n : ℕ => (|A| + |B|) * (1 / 4 : ℝ) ^ n
      + 2 * |B| * (n * (1 / 4 : ℝ) ^ n)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num)
    have h2 := tendsto_self_mul_const_pow_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num)
    simpa using (h1.const_mul (|A| + |B|)).add (h2.const_mul (2 * |B|))
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (mul_pos habs (by norm_num : (0 : ℝ) < 2 / 3))).exists
  obtain ⟨j, hj, hβ⟩ := hgrow n
  have hj' : (j : ℝ) ≤ 2 * n + 1 := by exact_mod_cast hj
  have hline : β j ≤ |A| + |B| + 2 * |B| * n := by
    refine (hle j).trans ?_
    have hB : B * j ≤ |B| * (2 * n + 1) :=
      (mul_le_mul_of_nonneg_right (le_abs_self B) (Nat.cast_nonneg j)).trans
        (mul_le_mul_of_nonneg_left hj' (abs_nonneg B))
    linarith [le_abs_self A]
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have e : (|A| + |B|) * (1 / 4 : ℝ) ^ n + 2 * |B| * (n * (1 / 4 : ℝ) ^ n)
      = (|A| + |B| + 2 * |B| * n) / 4 ^ n := by
    rw [div_pow, one_pow]
    ring
  rw [e, div_lt_iff₀ h4] at hn
  linarith

/-- **The stationary state is unique**: a stationary state without friction with positive `a_j`
that grows at most exponentially, `a_j ≤ C Mʲ`, is the state of Kolmogorov. -/
theorem IsStationaryShell.eq_kolmogorov (hlam : 0 < lam) {a : ℕ → ℝ}
    (h : IsStationaryShell lam 0 f a) (hpos : ∀ j, 0 < a j) {C M : ℝ}
    (hle : ∀ j, a j ≤ C * M ^ j) : a = kolmogorovState lam f := by
  have h0 : f = lam * a 0 * a 1 := by
    have := h 0
    simp only [shellRate, ite_true, zero_add, pow_one, zero_mul, sub_zero] at this
    linear_combination this
  have hf : 0 < f := h0 ▸ mul_pos (mul_pos hlam (hpos 0)) (hpos 1)
  have hC : 0 < C := by simpa using (hpos 0).trans_le (hle 0)
  have hM : 0 < M := pos_of_mul_pos_right (by simpa using (hpos 1).trans_le (hle 1)) hC.le
  set k := kolmogorovState lam f with hk
  have hkpos : ∀ j, 0 < k j := kolmogorovState_pos hlam hf
  have hks := isStationaryShell_kolmogorov hlam hf.le
  set β : ℕ → ℝ := fun j => log (a j) - log (k j) with hβ
  have hlog : ∀ u v w : ℝ, 0 < v → 0 < w → u ^ 2 = lam * v * w → 0 < u →
      2 * log u = log lam + log v + log w := by
    intro u v w hv hw huv _
    have e : log (u ^ 2) = log (lam * v * w) := by rw [huv]
    rw [log_pow, log_mul (mul_ne_zero hlam.ne' hv.ne') hw.ne',
      log_mul hlam.ne' hv.ne'] at e
    exact_mod_cast e
  have hsq : ∀ b : ℕ → ℝ, IsStationaryShell lam 0 f b → ∀ j,
      b j ^ 2 = lam * b (j + 1) * b (j + 2) := by
    intro b hb j
    have := hb (j + 1)
    simp only [shellRate, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel, zero_mul, sub_zero] at this
    refine mul_left_cancel₀ (pow_ne_zero (j + 1) hlam.ne') ?_
    rw [pow_succ lam (j + 1)] at this
    linear_combination this
  have h1 : β 1 = -β 0 := by
    have hk0 := hks 0
    simp only [shellRate, ite_true, zero_add, pow_one, zero_mul, sub_zero, ← hk] at hk0
    have e : log (lam * a 0 * a 1) = log (lam * k 0 * k 1) := by
      congr 1
      linear_combination hk0 - h0
    rw [log_mul (mul_ne_zero hlam.ne' (hpos 0).ne') (hpos 1).ne', log_mul hlam.ne' (hpos 0).ne',
      log_mul (mul_ne_zero hlam.ne' (hkpos 0).ne') (hkpos 1).ne',
      log_mul hlam.ne' (hkpos 0).ne'] at e
    simp only [hβ]
    linarith
  have hrec : ∀ j, β (j + 2) = 2 * β j - β (j + 1) := by
    intro j
    have ha := hlog _ _ _ (hpos (j + 1)) (hpos (j + 2)) (hsq a h j) (hpos j)
    have hk' := hlog _ _ _ (hkpos (j + 1)) (hkpos (j + 2)) (hsq k hks j) (hkpos j)
    simp only [hβ]
    linarith
  have hline : ∀ j : ℕ, β j ≤ (log C - log √f - log (cascadeRatio lam))
      + (log M - log (cascadeRatio lam)) * j := by
    intro j
    have hr := cascadeRatio_pos hlam
    have e1 : log (a j) ≤ log C + j * log M := by
      rw [← log_pow, ← log_mul hC.ne' (pow_ne_zero j hM.ne')]
      exact log_le_log (hpos j) (hle j)
    have e2 : log (k j) = log √f + ((j : ℝ) + 1) * log (cascadeRatio lam) := by
      rw [hk, kolmogorovState, log_mul (sqrt_pos.2 hf).ne' (pow_ne_zero _ hr.ne'), log_pow]
      push_cast
      ring
    simp only [hβ, e2]
    linarith
  have hβ0 := eq_zero_of_recurrence_of_le h1 hrec hline
  have hzero : ∀ j, β j = 0 ∧ β (j + 1) = 0 := by
    intro j
    induction j with
    | zero => exact ⟨hβ0, by rw [zero_add, h1, hβ0, neg_zero]⟩
    | succ j ih => exact ⟨ih.2, by rw [hrec, ih.1, ih.2, mul_zero, sub_zero]⟩
  funext j
  exact log_injOn_pos (hpos j) (hkpos j) (sub_eq_zero.1 (hzero j).1)

end PhysicsMath.FluidDynamics.Turbulence

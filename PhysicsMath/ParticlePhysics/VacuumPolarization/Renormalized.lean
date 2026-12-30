module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.ParticlePhysics.VacuumPolarization.Tensor

/-!
# The renormalized polarization function and the limits of the regulators

The limit `ε → 0⁺` of the polarization function of `Tensor.lean` below the threshold, and the
limit in which the masses of the regulators tend to infinity:

`Π(q²) - Π(0) → Π̂(q²) = (2α/π) ∫₀¹ x (1-x) log (1 - x (1-x) q²/m²) dx`,

independently of the regulators, while `Π(0) → -∞`.

## Physical assumptions
Those of `Tensor.lean`: the amplitude of the loop and the regularization of Pauli and Villars are
inputs that describe the interaction; no postulate is added.

## Main definitions
- `regulatedPolarization α c m q²`: the function at `ε = 0`, with regulators
- `renormalizedPolarization α m q²`: `Π̂(q²)`

## Main results
- `existsUnique_regulators`: two masses fix the weights of the regulators
- `tendsto_polarization_nhdsGT_zero`: the limit `ε → 0⁺` for `q² < 4 m²`
- `tendsto_regulatedPolarization_sub`: `Π(q²) - Π(0) → Π̂(q²)`
- `tendsto_regulatedPolarization_zero_add_log`: `Π(0) + (α/3π) log (Λ²/m²)` converges
- `tendsto_regulatedPolarization_zero_atBot`: `Π(0) → -∞`

## References
- J. Schwinger, *Quantum Electrodynamics. II. Vacuum Polarization and Self-Energy*, Phys. Rev.
  75, 651 (1949)
- W. Pauli, F. Villars, *On the Invariant Regularization in Relativistic Quantum Theory*,
  Rev. Mod. Phys. 21, 434 (1949)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §7.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.VacuumPolarization

open Complex MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Real Topology

variable {ι : Type*} [Fintype ι] (c m : ι → ℝ) {α M q2 x : ℝ}

/-- The part of the polarization function of one species of mass `M` at `ε = 0`. -/
noncomputable def speciesPolarization (α M q2 : ℝ) : ℝ :=
  2 * α / π * ∫ x in (0 : ℝ)..1, x * (1 - x) * Real.log (loopDelta M q2 x)

/-- **The polarization function at `ε = 0`** with the regulators,
`(2α/π) ∫₀¹ x (1-x) ∑ c_i log Δ_i dx`. -/
noncomputable def regulatedPolarization (α : ℝ) (c m : ι → ℝ) (q2 : ℝ) : ℝ :=
  ∑ i, c i * speciesPolarization α (m i) q2

/-- **The renormalized polarization function**
`Π̂(q²) = (2α/π) ∫₀¹ x (1-x) log (1 - x (1-x) q²/m²) dx` of the electron of mass `m`. It is
meant for `q² < 4 m²`; above that see `Dispersion.lean`. -/
noncomputable def renormalizedPolarization (α m q2 : ℝ) : ℝ :=
  2 * α / π * ∫ x in (0 : ℝ)..1, x * (1 - x) * Real.log (1 - x * (1 - x) * q2 / m ^ 2)

/-! ### Positivity of the arguments -/

theorem loopDelta_pos (hM : M ≠ 0) (hq : q2 < 4 * M ^ 2) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < loopDelta M q2 x := by
  have h0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
  have h4 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hM2 : 0 < M ^ 2 := by positivity
  unfold loopDelta
  rcases le_or_gt q2 0 with h | h
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos h0 h]
  · nlinarith [mul_le_mul_of_nonneg_right h4 h.le]

theorem one_sub_mul_div_pos (hM : M ≠ 0) (hq : q2 < 4 * M ^ 2) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < 1 - x * (1 - x) * q2 / M ^ 2 := by
  have hM2 : 0 < M ^ 2 := by positivity
  have e : 1 - x * (1 - x) * q2 / M ^ 2 = loopDelta M q2 x / M ^ 2 := by
    unfold loopDelta
    field_simp
  rw [e]
  exact div_pos (loopDelta_pos hM hq hx) hM2

theorem intervalIntegrable_log_loopDelta (hM : M ≠ 0) (hq : q2 < 4 * M ^ 2) :
    IntervalIntegrable (fun x => x * (1 - x) * Real.log (loopDelta M q2 x)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable (ContinuousOn.mul (by fun_prop) ?_)
  rw [uIcc_of_le zero_le_one]
  refine ContinuousOn.log (by unfold loopDelta; fun_prop) fun x hx => ?_
  exact (loopDelta_pos hM hq hx).ne'

theorem intervalIntegrable_log_one_sub (hM : M ≠ 0) (hq : q2 < 4 * M ^ 2) :
    IntervalIntegrable (fun x => x * (1 - x) * Real.log (1 - x * (1 - x) * q2 / M ^ 2))
      volume 0 1 := by
  refine ContinuousOn.intervalIntegrable (ContinuousOn.mul (by fun_prop) ?_)
  rw [uIcc_of_le zero_le_one]
  refine ContinuousOn.log (by fun_prop) fun x hx => ?_
  exact (one_sub_mul_div_pos hM hq hx).ne'

theorem integral_mul_one_sub : ∫ x in (0 : ℝ)..1, x * (1 - x) = 1 / 6 := by
  have e : ∀ x : ℝ, x * (1 - x) = x - x ^ 2 := fun x => by ring
  simp only [e]
  rw [intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun x => x ^ 2)
    (continuous_id.intervalIntegrable _ _) ((continuous_pow 2).intervalIntegrable _ _),
    integral_id, integral_pow]
  norm_num

/-! ### The limit `ε → 0⁺` -/

/-- **The limit `ε → 0⁺`** of the polarization function below the threshold of every species. -/
theorem tendsto_polarization_nhdsGT_zero (α : ℝ) (hm : ∀ i, m i ≠ 0)
    (hq : ∀ i, q2 < 4 * m i ^ 2) :
    Tendsto (fun ε => polarization α c m ε q2) (𝓝[>] 0)
      (𝓝 (regulatedPolarization α c m q2 : ℂ)) := by
  set F : ℝ → ℝ → ℂ := fun ε x => ((x * (1 - x) : ℝ) : ℂ)
    * ∑ i, (c i : ℂ) * log ((loopDelta (m i) q2 x : ℂ) - ε * I) with hF
  have hcont : ContinuousAt (fun ε => ∫ x in (0 : ℝ)..1, F ε x) 0 := by
    have h1 : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ,
        (loopDelta (m i) q2 x : ℂ) - ε * I ∈ slitPlane := by
      intro i x hx ε
      exact Or.inl (by simpa using loopDelta_pos (hm i) (hq i) hx)
    -- clamp the parameter to the interval
    set p : ℝ → ℝ := fun x => max 0 (min x 1) with hp
    have hpm : ∀ x, p x ∈ Icc (0 : ℝ) 1 := fun x =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    have hpc : Continuous p := by fun_prop
    have h2 : Continuous (Function.uncurry fun ε x => F ε (p x)) := by
      unfold Function.uncurry
      simp only [hF]
      refine Continuous.mul (by fun_prop) (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (Continuous.clog ?_ fun w => h1 i _ (hpm _) _))
      unfold loopDelta
      fun_prop
    have h3 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) h2 0 1
    refine h3.continuousAt.congr (Eventually.of_forall fun ε => ?_)
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [hp, min_eq_left hx.2, max_eq_right hx.1]
  have h0 : (2 * α / π : ℂ) * ∫ x in (0 : ℝ)..1, F 0 x
      = (regulatedPolarization α c m q2 : ℂ) := by
    have hcongr : ∫ x in (0 : ℝ)..1, F 0 x = ∫ x in (0 : ℝ)..1,
        ((∑ i, c i * (x * (1 - x) * Real.log (loopDelta (m i) q2 x)) : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      simp only [hF, ofReal_zero, zero_mul, sub_zero]
      rw [ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← ofReal_log (loopDelta_pos (hm i) (hq i) hx).le]
      push_cast
      ring
    rw [hcongr, intervalIntegral.integral_ofReal, intervalIntegral.integral_finsetSum
      fun i _ => (intervalIntegrable_log_loopDelta (hm i) (hq i)).const_mul _]
    simp only [regulatedPolarization, speciesPolarization,
      intervalIntegral.integral_const_mul, ofReal_sum, ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [← h0]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).const_mul _

/-! ### The regulators -/

/-- **Two regulators of different masses fix their weights** from the two conditions
`∑ c_i = 0`, `∑ c_i m_i² = 0`, the electron having the weight `1`. -/
theorem existsUnique_regulators (me : ℝ) {M₁ M₂ : ℝ} (h : M₁ ^ 2 ≠ M₂ ^ 2) :
    ∃! w : ℝ × ℝ, 1 + w.1 + w.2 = 0 ∧ me ^ 2 + w.1 * M₁ ^ 2 + w.2 * M₂ ^ 2 = 0 := by
  have h' : M₁ ^ 2 - M₂ ^ 2 ≠ 0 := sub_ne_zero.2 h
  refine ⟨((M₂ ^ 2 - me ^ 2) / (M₁ ^ 2 - M₂ ^ 2), (me ^ 2 - M₁ ^ 2) / (M₁ ^ 2 - M₂ ^ 2)),
    ⟨?_, ?_⟩, fun w hw => ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · obtain ⟨h1, h2⟩ := hw
    have e1 : w.1 = (M₂ ^ 2 - me ^ 2) / (M₁ ^ 2 - M₂ ^ 2) := by
      rw [eq_div_iff h']
      linear_combination h2 - M₂ ^ 2 * h1
    refine Prod.ext e1 ?_
    dsimp only
    rw [eq_div_iff h']
    linear_combination -h2 + M₁ ^ 2 * h1

/-- At `q² = 0` one species contributes `(α/3π) log M²`. -/
theorem speciesPolarization_zero (α M : ℝ) :
    speciesPolarization α M 0 = α / (3 * π) * Real.log (M ^ 2) := by
  simp only [speciesPolarization, loopDelta, mul_zero, sub_zero]
  rw [intervalIntegral.integral_mul_const, integral_mul_one_sub]
  ring

/-- **The subtraction**: `Π_M(q²) - Π_M(0) = Π̂_M(q²)` for one species. -/
theorem speciesPolarization_sub (α : ℝ) (hM : M ≠ 0) (hq : q2 < 4 * M ^ 2) :
    speciesPolarization α M q2 - speciesPolarization α M 0 = renormalizedPolarization α M q2 := by
  have h0 : (0 : ℝ) < 4 * M ^ 2 := by positivity
  rw [speciesPolarization, speciesPolarization, renormalizedPolarization, ← mul_sub,
    ← intervalIntegral.integral_sub (intervalIntegrable_log_loopDelta hM hq)
      (intervalIntegrable_log_loopDelta hM h0)]
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  have e : 1 - x * (1 - x) * q2 / M ^ 2 = loopDelta M q2 x / loopDelta M 0 x := by
    simp only [loopDelta, mul_zero, sub_zero]
    field_simp
  rw [e, Real.log_div (loopDelta_pos hM hq hx).ne' (loopDelta_pos hM h0 hx).ne']
  ring

/-- A heavy species contributes little to the subtracted function. -/
theorem tendsto_renormalizedPolarization_mass {X : Type*} {l : Filter X} {M : X → ℝ}
    (hM : Tendsto M l atTop) (α q2 : ℝ) :
    Tendsto (fun n => renormalizedPolarization α (M n) q2) l (𝓝 0) := by
  have h2 : Tendsto (fun n => |2 * α / π| * (2 * (|q2| / M n ^ 2))) l (𝓝 0) := by
    have := ((tendsto_const_nhds (x := |q2|)).div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp hM)).const_mul (2 : ℝ)
    simpa using this.const_mul |2 * α / π|
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [hM.eventually_ge_atTop (|q2| + 1)] with n hn
  set N := M n
  have hN1 : 1 ≤ N := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hn
  have hN : 0 < N ^ 2 := by nlinarith
  have hq2 : |q2| ≤ N ^ 2 := by nlinarith [abs_nonneg q2]
  have hbound : ∀ x ∈ uIoc (0 : ℝ) 1,
      ‖x * (1 - x) * Real.log (1 - x * (1 - x) * q2 / N ^ 2)‖ ≤ 2 * (|q2| / N ^ 2) := by
    intro x hx
    rw [uIoc_of_le zero_le_one] at hx
    have h0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1.le (sub_nonneg.2 hx.2)
    have h4 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    set y := x * (1 - x) * q2 / N ^ 2 with hy
    have hy1 : |y| ≤ |q2| / N ^ 2 := by
      rw [hy, abs_div, abs_mul, abs_of_nonneg h0, abs_of_pos hN]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (abs_nonneg _) (by linarith)) hN.le
    have hy2 : |y| ≤ 1 / 2 := by
      rw [hy, abs_div, abs_mul, abs_of_nonneg h0, abs_of_pos hN, div_le_iff₀ hN]
      nlinarith [mul_le_mul h4 hq2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hlog : |Real.log (1 - y)| ≤ 2 * |y| := by
      have h1 : 0 < 1 - y := by linarith [le_abs_self y]
      have hup := Real.log_le_sub_one_of_pos h1
      have hlo := Real.one_sub_inv_le_log_of_pos h1
      have h3 : -(2 * |y|) ≤ 1 - (1 - y)⁻¹ := by
        have h5 : 1 - (1 - y)⁻¹ = -y / (1 - y) := by
          field_simp
          ring
        rw [h5, le_div_iff₀ h1]
        nlinarith [le_abs_self y, neg_abs_le y, abs_nonneg y]
      exact abs_le.2 ⟨h3.trans hlo, by linarith [neg_abs_le y, abs_nonneg y]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (hlog.trans ?_)
    exact mul_le_mul_of_nonneg_left hy1 (by norm_num)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_one, mul_one] at h
  rw [renormalizedPolarization, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- **The regulators drop out**: for regulators with bounded weights `w n k` whose masses
`M n k` tend to infinity, `Π(q²) - Π(0) → Π̂(q²)`. -/
theorem tendsto_regulatedPolarization_sub {X κ : Type*} [Fintype κ] {l : Filter X}
    {w M : X → κ → ℝ} {C me : ℝ} (hw : ∀ n k, |w n k| ≤ C)
    (hM : ∀ k, Tendsto (fun n => M n k) l atTop) (hme : me ≠ 0) (α : ℝ) {q2 : ℝ}
    (hq : q2 < 4 * me ^ 2) :
    Tendsto (fun n => (speciesPolarization α me q2 + regulatedPolarization α (w n) (M n) q2)
      - (speciesPolarization α me 0 + regulatedPolarization α (w n) (M n) 0)) l
      (𝓝 (renormalizedPolarization α me q2)) := by
  have hreg : Tendsto (fun n => ∑ k, w n k * renormalizedPolarization α (M n k) q2) l (𝓝 0) := by
    have h : ∀ k, Tendsto (fun n => w n k * renormalizedPolarization α (M n k) q2) l (𝓝 0) := by
      intro k
      have h0 := tendsto_renormalizedPolarization_mass (hM k) α q2
      refine squeeze_zero_norm (a := fun n => C * ‖renormalizedPolarization α (M n k) q2‖)
        (fun n => ?_) (by simpa using h0.norm.const_mul C)
      rw [norm_mul, Real.norm_eq_abs (w n k)]
      exact mul_le_mul_of_nonneg_right (hw n k) (norm_nonneg _)
    simpa using tendsto_finsetSum Finset.univ fun k _ => h k
  have h := (tendsto_const_nhds (x := renormalizedPolarization α me q2)).add hreg
  rw [add_zero] at h
  refine h.congr' ?_
  have hev : ∀ᶠ n in l, ∀ k, M n k ≠ 0 ∧ q2 < 4 * M n k ^ 2 := by
    refine eventually_all.2 fun k => ?_
    filter_upwards [(hM k).eventually_ge_atTop (|q2| + 1)] with n hn
    have h1 : 1 ≤ M n k := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hn
    exact ⟨(one_pos.trans_le h1).ne', by nlinarith [le_abs_self q2]⟩
  filter_upwards [hev] with n hn
  have e : ∑ k, w n k * renormalizedPolarization α (M n k) q2
      = regulatedPolarization α (w n) (M n) q2 - regulatedPolarization α (w n) (M n) 0 := by
    simp only [regulatedPolarization, ← Finset.sum_sub_distrib, ← mul_sub]
    exact Finset.sum_congr rfl fun k _ => by
      rw [speciesPolarization_sub α (hn k).1 (hn k).2]
  rw [e, ← speciesPolarization_sub α hme hq]
  ring

/-- **`Π(0)` diverges logarithmically**: for regulators with the masses `m₁² = a Λ²` and
`m₂² = b Λ²`, `Π(0) + (α/3π) log (Λ²/m²)` converges as `Λ → ∞`. -/
theorem tendsto_regulatedPolarization_zero_add_log {me a b : ℝ} (hme : me ≠ 0) (ha : 0 < a)
    (hb : 0 < b) (hab : a ≠ b) (α : ℝ) :
    Tendsto (fun Λ : ℝ => speciesPolarization α me 0 + regulatedPolarization α
        ![(b * Λ ^ 2 - me ^ 2) / (a * Λ ^ 2 - b * Λ ^ 2),
          (me ^ 2 - a * Λ ^ 2) / (a * Λ ^ 2 - b * Λ ^ 2)] ![√a * Λ, √b * Λ] 0
        + α / (3 * π) * Real.log (Λ ^ 2 / me ^ 2)) atTop
      (𝓝 (α / (3 * π) * ((b * Real.log a - a * Real.log b) / (a - b)))) := by
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
  have hinv : Tendsto (fun Λ : ℝ => me ^ 2 / Λ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h := ((((hinv.const_sub b).div_const (a - b)).mul_const (Real.log a)).add
    (((hinv.sub_const a).div_const (a - b)).mul_const (Real.log b))).const_mul (α / (3 * π))
  have e : α / (3 * π) * ((b - 0) / (a - b) * Real.log a + (0 - a) / (a - b) * Real.log b)
      = α / (3 * π) * ((b * Real.log a - a * Real.log b) / (a - b)) := by
    field_simp
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Λ hΛ
  have hΛ2 : (Λ : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hΛ.ne'
  have h1 : (√a * Λ) ^ 2 = a * Λ ^ 2 := by rw [mul_pow, Real.sq_sqrt ha.le]
  have h2 : (√b * Λ) ^ 2 = b * Λ ^ 2 := by rw [mul_pow, Real.sq_sqrt hb.le]
  have hden : a * Λ ^ 2 - b * Λ ^ 2 ≠ 0 := by
    rw [← sub_mul]
    exact mul_ne_zero hab' hΛ2
  simp only [regulatedPolarization, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, speciesPolarization_zero, h1, h2]
  rw [Real.log_mul ha.ne' hΛ2, Real.log_mul hb.ne' hΛ2, Real.log_div hΛ2 (pow_ne_zero 2 hme)]
  field_simp
  ring

/-- **`Π(0) → -∞`** as the masses of the regulators tend to infinity, for `α > 0`. -/
theorem tendsto_regulatedPolarization_zero_atBot {me a b : ℝ} (hme : me ≠ 0) (ha : 0 < a)
    (hb : 0 < b) (hab : a ≠ b) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun Λ : ℝ => speciesPolarization α me 0 + regulatedPolarization α
        ![(b * Λ ^ 2 - me ^ 2) / (a * Λ ^ 2 - b * Λ ^ 2),
          (me ^ 2 - a * Λ ^ 2) / (a * Λ ^ 2 - b * Λ ^ 2)] ![√a * Λ, √b * Λ] 0) atTop atBot := by
  have h := tendsto_regulatedPolarization_zero_add_log hme ha hb hab α
  have hlog : Tendsto (fun Λ : ℝ => α / (3 * π) * Real.log (Λ ^ 2 / me ^ 2)) atTop atTop := by
    have hme2 : 0 < me ^ 2 := by positivity
    exact (Real.tendsto_log_atTop.comp ((tendsto_pow_atTop two_ne_zero).atTop_div_const
      hme2)).const_mul_atTop (div_pos hα (by positivity))
  refine (h.add_atBot (tendsto_neg_atTop_atBot.comp hlog)).congr fun Λ => ?_
  rw [Function.comp_apply, add_neg_cancel_right]

end PhysicsMath.ParticlePhysics.VacuumPolarization

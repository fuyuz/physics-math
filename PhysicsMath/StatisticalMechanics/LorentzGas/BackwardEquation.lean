module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.Order.Floor
public import PhysicsMath.StatisticalMechanics.LorentzGas.RandomFlight

/-!
# The equation of the random flight

The expectation `u(t, y, w) = E φ(X_t, V_t)` of the random flight that starts at `y` with the
velocity `w` solves the **backward linear Boltzmann equation**

`∂_t u = w·∇_y u + λ ∫ (w·m)₋ (u(y, w - 2 (w·m) m) - u(y, w)) dm`, `u(0, y, w) = φ(y, w)`.

It is proved in three forms: as an integral equation (`flightExpectation_isFlightSolution`), as a
derivative along the free flight for continuous `φ` (`IsFlightSolution.hasDerivAt_characteristic`)
and as the differential equation for differentiable `φ`
(`hasDerivAt_flightExpectation`). The integral equation has only one bounded continuous solution.

## Physical assumptions
None. This is a theorem about the random flight.

## References
- H. Spohn, *The Lorentz process converges to a random flight process*, Commun. Math. Phys. **60**
  (1978) 277
-/

@[expose] public section

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
open scoped ENNReal Topology Nat ContDiff

namespace PhysicsMath.StatisticalMechanics.LorentzGas

variable {lam t M : ℝ} {y w : Space3} {n : ℕ} {f : Space3 × Space3 → ℝ}

/-! ## The gain term -/

/-- The gain term `λ ∫ (w·m)₋ g(w - 2 (w·m) m) dm` of the collisions. -/
noncomputable def gain (lam : ℝ) (g : Space3 → ℝ) (w : Space3) : ℝ :=
  ∫ m, lam * max (-(w ⬝ᵥ m)) 0 * g (reflect m w) ∂sphereMeasure 3

/-- The unit sphere. -/
def unitSphere : Set Space3 := {m | m ⬝ᵥ m = 1}

theorem isCompact_unitSphere : IsCompact unitSphere := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Space3) 1)
    (isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const) fun m hm => ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : m i * m i ≤ m ⬝ᵥ m :=
    Finset.single_le_sum (f := fun j => m j * m j) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [hm] at h
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [mul_self_nonneg (m i - 1), mul_self_nonneg (m i + 1)]

theorem restrict_unitSphere : (sphereMeasure 3).restrict unitSphere = sphereMeasure 3 :=
  Measure.restrict_eq_self_of_ae_mem ae_dotProduct_self_eq_one

theorem integrable_sphereMeasure {g : Space3 → ℝ} (hg : Continuous g) :
    Integrable g (sphereMeasure 3) := by
  have h := hg.continuousOn.integrableOn_compact (μ := sphereMeasure 3) isCompact_unitSphere
  rwa [IntegrableOn, restrict_unitSphere] at h

theorem continuous_reflect_comp {α : Type*} [TopologicalSpace α] {g h : α → Space3}
    (hg : Continuous g) (hh : Continuous h) : Continuous fun a => reflect (g a) (h a) :=
  continuous_reflect.comp (hg.prodMk hh)

theorem continuous_gain_weight (lam : ℝ) {α : Type*} [TopologicalSpace α] {g h : α → Space3}
    (hg : Continuous g) (hh : Continuous h) :
    Continuous fun a => lam * max (-(g a ⬝ᵥ h a)) 0 :=
  continuous_const.mul ((hg.dotProduct hh).neg.max continuous_const)

theorem integrable_gain (lam : ℝ) {g : Space3 → ℝ} (hg : Continuous g) (w : Space3) :
    Integrable (fun m => lam * max (-(w ⬝ᵥ m)) 0 * g (reflect m w)) (sphereMeasure 3) :=
  integrable_sphereMeasure ((continuous_gain_weight lam continuous_const continuous_id).mul
    (hg.comp (continuous_reflect_comp continuous_id continuous_const)))

theorem continuous_gain (lam : ℝ) {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    [LocallyCompactSpace α]
    {g : α → Space3 → ℝ} {w : α → Space3} (hg : Continuous (Function.uncurry g))
    (hw : Continuous w) : Continuous fun a => gain lam (g a) (w a) := by
  have h : Continuous (Function.uncurry fun (a : α) (m : Space3) =>
      lam * max (-(w a ⬝ᵥ m)) 0 * g a (reflect m (w a))) :=
    (continuous_gain_weight lam (hw.comp continuous_fst) continuous_snd).mul
      (hg.comp (continuous_fst.prodMk
        (continuous_reflect_comp continuous_snd (hw.comp continuous_fst))))
  have := continuous_parametric_integral_of_continuous (μ := sphereMeasure 3) h
    isCompact_unitSphere
  simpa only [restrict_unitSphere, gain] using this

theorem integral_gain_weight (hlam : 0 ≤ lam) (w : Space3) :
    ∫ m, lam * max (-(w ⬝ᵥ m)) 0 ∂sphereMeasure 3 = collisionRate lam w := by
  have h0 : ∀ m : Space3, 0 ≤ lam * max (-(w ⬝ᵥ m)) 0 := fun m =>
    mul_nonneg hlam (le_max_right _ _)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0)
    (continuous_gain_weight lam continuous_const continuous_id).aestronglyMeasurable]
  have : ∀ m : Space3, ENNReal.ofReal (lam * max (-(w ⬝ᵥ m)) 0)
      = ENNReal.ofReal (lam * -(w ⬝ᵥ m)) := by
    intro m
    rw [ENNReal.ofReal_mul hlam, ENNReal.ofReal_mul hlam, ENNReal.ofReal_max,
      ENNReal.ofReal_zero, max_eq_left zero_le]
  rw [lintegral_congr this, lintegral_collisionNormals hlam,
    ENNReal.toReal_ofReal (collisionRate_nonneg hlam w)]

theorem abs_gain_le (hlam : 0 ≤ lam) {g : Space3 → ℝ} {w : Space3} {B : ℝ}
    (hB : ∀ m : Space3, m ⬝ᵥ m = 1 → |g (reflect m w)| ≤ B) :
    |gain lam g w| ≤ collisionRate lam w * B := by
  rw [← integral_gain_weight hlam, ← integral_mul_const, ← Real.norm_eq_abs, gain]
  refine norm_integral_le_of_norm_le ((integrable_sphereMeasure
    (continuous_gain_weight lam continuous_const continuous_id)).mul_const B) ?_
  filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with m hm
  have h0 : 0 ≤ lam * max (-(w ⬝ᵥ m)) 0 := mul_nonneg hlam (le_max_right _ _)
  rw [norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hB m hm) h0

theorem gain_nonneg (hlam : 0 ≤ lam) {g : Space3 → ℝ} (hg : ∀ v, 0 ≤ g v) (w : Space3) :
    0 ≤ gain lam g w :=
  integral_nonneg fun _ => mul_nonneg (mul_nonneg hlam (le_max_right _ _)) (hg _)

/-! ## The expectation in the random flight -/

/-- The part of `E φ(X_t, V_t)` from `n` collisions. -/
noncomputable def flightTerm (lam : ℝ) (f : Space3 × Space3 → ℝ) :
    ℕ → ℝ → Space3 → Space3 → ℝ
  | 0, t, y, w => exp (-(collisionRate lam w * t)) * f (y + t • w, w)
  | n + 1, t, y, w => ∫ τ in (0 : ℝ)..t, exp (-(collisionRate lam w * (t - τ)))
      * gain lam (fun v => flightTerm lam f n τ (y + (t - τ) • w) v) w

/-- The expectation `u(t, y, w) = E φ(X_t, V_t)`, as the sum over the number of collisions. -/
noncomputable def flightExpectation (lam : ℝ) (f : Space3 × Space3 → ℝ) (t : ℝ) (y w : Space3) :
    ℝ :=
  ∑' n, flightTerm lam f n t y w

/-- `u` solves the backward equation with the initial values `f`, in the integrated form
`u(t) = e^{-at} f(free flight) + ∫_0^t e^{-a(t-τ)} (gain of u(τ)) dτ`. -/
def IsFlightSolution (lam : ℝ) (f : Space3 × Space3 → ℝ) (u : ℝ → Space3 → Space3 → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ y w, u t y w = exp (-(collisionRate lam w * t)) * f (y + t • w, w)
    + ∫ τ in (0 : ℝ)..t, exp (-(collisionRate lam w * (t - τ)))
      * gain lam (fun v => u τ (y + (t - τ) • w) v) w

theorem continuous_step (lam : ℝ) {u : ℝ → Space3 → Space3 → ℝ}
    (hu : Continuous fun q : ℝ × Space3 × Space3 => u q.1 q.2.1 q.2.2) :
    Continuous fun q : (ℝ × Space3 × Space3) × ℝ =>
      exp (-(collisionRate lam q.1.2.2 * (q.1.1 - q.2)))
        * gain lam (fun v => u q.2 (q.1.2.1 + (q.1.1 - q.2) • q.1.2.2) v) q.1.2.2 := by
  have ha : Continuous fun q : (ℝ × Space3 × Space3) × ℝ => collisionRate lam q.1.2.2 :=
    (continuous_collisionRate lam).comp (by fun_prop)
  refine ((ha.mul (by fun_prop)).neg.rexp).mul (continuous_gain lam ?_ (by fun_prop))
  exact hu.comp (by fun_prop : Continuous fun z : ((ℝ × Space3 × Space3) × ℝ) × Space3 =>
    (z.1.2, z.1.1.2.1 + (z.1.1.1 - z.1.2) • z.1.1.2.2, z.2))

theorem continuous_flightTerm (lam : ℝ) (hf : Continuous f) (n : ℕ) :
    Continuous fun q : ℝ × Space3 × Space3 => flightTerm lam f n q.1 q.2.1 q.2.2 := by
  induction n with
  | zero =>
    have ha : Continuous fun q : ℝ × Space3 × Space3 => collisionRate lam q.2.2 :=
      (continuous_collisionRate lam).comp (by fun_prop)
    exact ((ha.mul continuous_fst).neg.rexp).mul (hf.comp (by fun_prop))
  | succ n ih =>
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := (0 : ℝ))
      (continuous_step lam ih) continuous_fst

theorem continuous_integrand (lam : ℝ) {u : ℝ → Space3 → Space3 → ℝ}
    (hu : Continuous fun q : ℝ × Space3 × Space3 => u q.1 q.2.1 q.2.2) (t : ℝ) (y w : Space3) :
    Continuous fun τ => exp (-(collisionRate lam w * (t - τ)))
      * gain lam (fun v => u τ (y + (t - τ) • w) v) w := by
  refine Continuous.mul (by fun_prop) (continuous_gain lam ?_ continuous_const)
  exact hu.comp (by fun_prop : Continuous fun z : ℝ × Space3 =>
    (z.1, y + (t - z.1) • w, z.2))

theorem abs_flightTerm_le (hlam : 0 ≤ lam) (hfM : ∀ z, |f z| ≤ M) (ht : 0 ≤ t) (n : ℕ)
    (y w : Space3) : |flightTerm lam f n t y w| ≤ M * poissonWeight (collisionRate lam w) t n := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfM 0)
  induction n generalizing t y w with
  | zero =>
    rw [flightTerm, abs_mul, abs_of_pos (exp_pos _), mul_comm M]
    simpa [poissonWeight] using mul_le_mul_of_nonneg_left (hfM _) (exp_nonneg _)
  | succ n ih =>
    set a := collisionRate lam w with ha
    have ha0 : 0 ≤ a := collisionRate_nonneg hlam w
    have hsub : ∫ τ in (0 : ℝ)..t, a * exp (-(a * (t - τ))) * poissonWeight a τ n
        = poissonWeight a t (n + 1) := by
      rw [← integral_renewal]
      have := intervalIntegral.integral_comp_sub_left
        (fun s => a * exp (-(a * s)) * poissonWeight a (t - s) n) (a := 0) (b := t) t
      simp only [sub_sub_cancel, sub_self, sub_zero] at this
      exact this
    rw [flightTerm, ← hsub, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs, ← ha]
    refine intervalIntegral.norm_integral_le_of_norm_le ht
      (Eventually.of_forall fun τ hτ => ?_) (Continuous.intervalIntegrable ?_ _ _)
    · have hg := abs_gain_le (g := fun v => flightTerm lam f n τ (y + (t - τ) • w) v) (w := w)
        (B := M * poissonWeight a τ n) hlam fun m hm => by
          have := ih (t := τ) hτ.1.le (y + (t - τ) • w) (reflect m w)
          rwa [collisionRate_reflect hm] at this
      rw [norm_mul, Real.norm_of_nonneg (exp_nonneg _), Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left hg (exp_nonneg _)).trans_eq ?_
      rw [← ha]
      ring
    · unfold poissonWeight
      fun_prop

theorem summable_flightTerm (hlam : 0 ≤ lam) (hfM : ∀ z, |f z| ≤ M) (ht : 0 ≤ t) (y w : Space3) :
    Summable fun n => flightTerm lam f n t y w :=
  Summable.of_norm_bounded ((hasSum_poissonWeight (collisionRate lam w) t).summable.mul_left M)
    fun n => abs_flightTerm_le hlam hfM ht n y w

theorem abs_flightExpectation_le (hlam : 0 ≤ lam) (hfM : ∀ z, |f z| ≤ M) (ht : 0 ≤ t)
    (y w : Space3) : |flightExpectation lam f t y w| ≤ M := by
  have h := (hasSum_poissonWeight (collisionRate lam w) t).mul_left M
  rw [mul_one] at h
  exact tsum_of_norm_bounded (f := fun n => flightTerm lam f n t y w) h
    fun n => abs_flightTerm_le hlam hfM ht n y w

/-- A bound of the terms that is uniform for bounded times and speeds. -/
theorem abs_flightTerm_le_uniform (hlam : 0 ≤ lam) (hfM : ∀ z, |f z| ≤ M) {T r : ℝ}
    (ht : t ∈ Icc 0 T) (hw : radius w ≤ r) (n : ℕ) (y : Space3) :
    |flightTerm lam f n t y w| ≤ M * ((lam * π * r * T) ^ n / n !) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfM 0)
  have ha0 : 0 ≤ collisionRate lam w := collisionRate_nonneg hlam w
  refine (abs_flightTerm_le hlam hfM ht.1 n y w).trans (mul_le_mul_of_nonneg_left ?_ hM)
  have har : collisionRate lam w ≤ lam * π * r :=
    mul_le_mul_of_nonneg_left hw (mul_nonneg hlam pi_pos.le)
  refine (mul_le_of_le_one_left (div_nonneg (pow_nonneg (mul_nonneg ha0 ht.1) _)
    (Nat.cast_nonneg _)) (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha0 ht.1)))).trans ?_
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg ha0 ht.1)
    (mul_le_mul har ht.2 ht.1 (ha0.trans har)) n) (Nat.cast_nonneg _)

theorem continuousOn_flightExpectation (hlam : 0 ≤ lam) (hf : Continuous f)
    (hfM : ∀ z, |f z| ≤ M) :
    ContinuousOn (fun q : ℝ × Space3 × Space3 => flightExpectation lam f q.1 q.2.1 q.2.2)
      (Ici (0 : ℝ) ×ˢ univ) := by
  refine continuousOn_of_locally_continuousOn fun q _ => ?_
  refine ⟨{p | p.1 < q.1 + 1 ∧ radius p.2.2 < radius q.2.2 + 1},
    (isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt (continuous_radius_space3.comp (by fun_prop)) continuous_const),
    ⟨by linarith, by linarith⟩, ?_⟩
  refine continuousOn_tsum (fun n => (continuous_flightTerm lam hf n).continuousOn)
    ((Real.summable_pow_div_factorial
      (lam * π * (radius q.2.2 + 1) * (q.1 + 1))).mul_left M) fun n p hp => ?_
  exact abs_flightTerm_le_uniform hlam hfM ⟨hp.1.1, hp.2.1.le⟩ hp.2.2.le n _

/-- **The integral equation** of the random flight. -/
theorem flightExpectation_isFlightSolution (hlam : 0 ≤ lam) (hf : Continuous f)
    (hfM : ∀ z, |f z| ≤ M) : IsFlightSolution lam f (flightExpectation lam f) := by
  intro t ht y w
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfM 0)
  set a := collisionRate lam w with ha
  have ha0 : 0 ≤ a := collisionRate_nonneg hlam w
  set b : ℕ → ℝ := fun n => M * ((a * t) ^ n / n !) with hb
  have hbs : Summable b := (Real.summable_pow_div_factorial _).mul_left M
  have hbound : ∀ τ ∈ Icc 0 t, ∀ n, ∀ m : Space3, m ⬝ᵥ m = 1 → ∀ z,
      |flightTerm lam f n τ z (reflect m w)| ≤ b n := by
    intro τ hτ n m hm z
    have := abs_flightTerm_le_uniform (t := τ) (w := reflect m w) (r := radius w) hlam hfM hτ
      (radius_reflect hm w).le n z
    exact this
  -- the sum under the integral over the normals
  have hgain : ∀ τ ∈ Icc 0 t, ∀ z, HasSum (fun n => gain lam (fun v => flightTerm lam f n τ z v) w)
      (gain lam (fun v => flightExpectation lam f τ z v) w) := by
    intro τ hτ z
    refine hasSum_integral_of_dominated_convergence
      (fun n m => lam * max (-(w ⬝ᵥ m)) 0 * b n)
      (fun n => (integrable_gain lam ((continuous_flightTerm lam hf n).comp
        (by fun_prop : Continuous fun v : Space3 => (τ, z, v))) w).aestronglyMeasurable)
      (fun n => ?_) (Eventually.of_forall fun m => hbs.mul_left _) ?_
      (Eventually.of_forall fun m => ?_)
    · filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with m hm
      have h0 : 0 ≤ lam * max (-(w ⬝ᵥ m)) 0 := mul_nonneg hlam (le_max_right _ _)
      rw [norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hbound τ hτ n m hm z) h0
    · simp_rw [tsum_mul_left]
      exact (integrable_sphereMeasure
        (continuous_gain_weight lam continuous_const continuous_id)).mul_const _
    · exact (summable_flightTerm hlam hfM hτ.1 z (reflect m w)).hasSum.mul_left _
  have hint : HasSum (fun n => flightTerm lam f (n + 1) t y w)
      (∫ τ in (0 : ℝ)..t, exp (-(a * (t - τ)))
        * gain lam (fun v => flightExpectation lam f τ (y + (t - τ) • w) v) w) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => a * b n)
      (fun n => (continuous_integrand lam (continuous_flightTerm lam hf n) t y w
        ).aestronglyMeasurable) (fun n => Eventually.of_forall fun τ hτ => ?_)
      (Eventually.of_forall fun _ _ => hbs.mul_left _) intervalIntegrable_const
      (Eventually.of_forall fun τ hτ => ?_)
    all_goals rw [uIoc_of_le ht] at hτ
    · have hτ' : τ ∈ Icc 0 t := Ioc_subset_Icc_self hτ
      have hg := abs_gain_le (g := fun v => flightTerm lam f n τ (y + (t - τ) • w) v) (w := w)
        (B := b n) hlam fun m hm => hbound τ hτ' n m hm _
      rw [norm_mul, Real.norm_of_nonneg (exp_nonneg _), Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha0 (sub_nonneg.2 hτ.2))))).trans hg
    · exact (hgain τ (Ioc_subset_Icc_self hτ) _).mul_left _
  rw [flightExpectation, (summable_flightTerm hlam hfM ht y w).tsum_eq_zero_add, hint.tsum_eq,
    flightTerm, ← ha]

/-! ## Uniqueness -/

/-- **Uniqueness**: the integral equation has only one bounded continuous solution. -/
theorem IsFlightSolution.unique (hlam : 0 ≤ lam) {u u' : ℝ → Space3 → Space3 → ℝ}
    (h : IsFlightSolution lam f u) (h' : IsFlightSolution lam f u')
    (hc : ContinuousOn (fun q : ℝ × Space3 × Space3 => u q.1 q.2.1 q.2.2) (Ici (0 : ℝ) ×ˢ univ))
    (hc' : ContinuousOn (fun q : ℝ × Space3 × Space3 => u' q.1 q.2.1 q.2.2) (Ici (0 : ℝ) ×ˢ univ))
    {B : ℝ} (hB : ∀ t, 0 ≤ t → ∀ y w, |u t y w| ≤ B) (hB' : ∀ t, 0 ≤ t → ∀ y w, |u' t y w| ≤ B)
    (ht : 0 ≤ t) (y w : Space3) : u t y w = u' t y w := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl 0 0)
  have hcont : ∀ {v : ℝ → Space3 → Space3 → ℝ},
      ContinuousOn (fun q : ℝ × Space3 × Space3 => v q.1 q.2.1 q.2.2) (Ici (0 : ℝ) ×ˢ univ) →
      Continuous fun q : ℝ × Space3 × Space3 => v (max q.1 0) q.2.1 q.2.2 := by
    intro v hv
    exact hv.comp_continuous (by fun_prop : Continuous fun q : ℝ × Space3 × Space3 =>
      (max q.1 0, q.2.1, q.2.2)) fun q => ⟨le_max_right q.1 0, mem_univ _⟩
  have key : ∀ n : ℕ, ∀ t, 0 ≤ t → ∀ y w,
      |u t y w - u' t y w| ≤ 2 * B * ((collisionRate lam w * t) ^ n / n !) := by
    intro n
    induction n with
    | zero =>
      intro t ht y w
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      exact (abs_sub _ _).trans (by linarith [hB t ht y w, hB' t ht y w])
    | succ n ih =>
      intro t ht y w
      set a := collisionRate lam w with ha
      have ha0 : 0 ≤ a := collisionRate_nonneg hlam w
      -- the integrands are continuous for nonnegative times
      have hintv : ∀ {v : ℝ → Space3 → Space3 → ℝ},
          ContinuousOn (fun q : ℝ × Space3 × Space3 => v q.1 q.2.1 q.2.2) (Ici (0 : ℝ) ×ˢ univ) →
          IntervalIntegrable (fun τ => exp (-(a * (t - τ)))
            * gain lam (fun z => v τ (y + (t - τ) • w) z) w) volume 0 t := by
        intro v hv
        have := (continuous_integrand lam (u := fun τ y w => v (max τ 0) y w) (hcont hv) t y w
          ).intervalIntegrable (μ := volume) 0 t
        refine this.congr fun τ hτ => ?_
        rw [uIoc_of_le ht] at hτ
        simp only [max_eq_left hτ.1.le, ← ha]
      have hslice : ∀ {v : ℝ → Space3 → Space3 → ℝ},
          ContinuousOn (fun q : ℝ × Space3 × Space3 => v q.1 q.2.1 q.2.2) (Ici (0 : ℝ) ×ˢ univ) →
          ∀ τ, 0 ≤ τ → ∀ z, Continuous fun w => v τ z w := by
        intro v hv τ hτ z
        exact hv.comp_continuous (by fun_prop : Continuous fun w : Space3 => (τ, z, w))
          fun _ => ⟨hτ, mem_univ _⟩
      have hdiff : u t y w - u' t y w = ∫ τ in (0 : ℝ)..t, (exp (-(a * (t - τ)))
          * gain lam (fun z => u τ (y + (t - τ) • w) z) w
          - exp (-(a * (t - τ))) * gain lam (fun z => u' τ (y + (t - τ) • w) z) w) := by
        rw [intervalIntegral.integral_sub (hintv hc) (hintv hc'), h t ht, h' t ht, ← ha]
        ring
      have hpow : ∫ τ in (0 : ℝ)..t, a * (2 * B * ((a * τ) ^ n / n !))
          = 2 * B * ((a * t) ^ (n + 1) / (n + 1)!) := by
        have : ∀ τ : ℝ, a * (2 * B * ((a * τ) ^ n / n !))
            = (2 * B * a ^ (n + 1) / n !) * τ ^ n := by
          intro τ
          rw [mul_pow, pow_succ]
          ring
        simp_rw [this]
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow n.succ_ne_zero, sub_zero,
          mul_pow, Nat.factorial_succ]
        have : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
        push_cast
        field_simp
      rw [hdiff, ← hpow, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le ht
        (Eventually.of_forall fun τ hτ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hτ0 : 0 ≤ τ := hτ.1.le
      have hsub : gain lam (fun z => u τ (y + (t - τ) • w) z) w
          - gain lam (fun z => u' τ (y + (t - τ) • w) z) w
          = gain lam (fun z => u τ (y + (t - τ) • w) z - u' τ (y + (t - τ) • w) z) w := by
        unfold gain
        rw [← integral_sub (integrable_gain lam (hslice hc τ hτ0 _) w)
          (integrable_gain lam (hslice hc' τ hτ0 _) w)]
        exact integral_congr_ae (Eventually.of_forall fun m => by ring)
      rw [← mul_sub, hsub, norm_mul, Real.norm_of_nonneg (exp_nonneg _), Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (abs_nonneg _)
        (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha0 (sub_nonneg.2 hτ.2))))).trans ?_
      refine abs_gain_le hlam fun m hm => ?_
      have := ih τ hτ0 (y + (t - τ) • w) (reflect m w)
      rwa [collisionRate_reflect hm] at this
  have hlim : Tendsto (fun n => 2 * B * ((collisionRate lam w * t) ^ n / n !)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop
      (collisionRate lam w * t)).const_mul (2 * B)
  have := ge_of_tendsto' hlim fun n => key n t ht y w
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-! ## The relation to the law of the random flight -/

theorem flightTerm_nonneg (hlam : 0 ≤ lam) (hf0 : ∀ z, 0 ≤ f z) (ht : 0 ≤ t) (n : ℕ)
    (y w : Space3) : 0 ≤ flightTerm lam f n t y w := by
  induction n generalizing t y w with
  | zero => exact mul_nonneg (exp_nonneg _) (hf0 _)
  | succ n ih =>
    refine intervalIntegral.integral_nonneg ht fun τ hτ => mul_nonneg (exp_nonneg _) ?_
    exact gain_nonneg hlam (fun v => ih hτ.1 _ _) _

theorem flightIntegral_ofReal (hlam : 0 ≤ lam) (hf : Continuous f) (hf0 : ∀ z, 0 ≤ f z)
    (ht : 0 ≤ t) (n : ℕ) (y w : Space3) :
    flightIntegral lam n (fun z => ENNReal.ofReal (f z)) t y w
      = ENNReal.ofReal (flightTerm lam f n t y w) := by
  induction n generalizing t y w with
  | zero => rw [flightIntegral, flightTerm, ENNReal.ofReal_mul (exp_nonneg _)]
  | succ n ih =>
    set a := collisionRate lam w with ha
    set g : ℝ → ℝ := fun s => exp (-(a * s))
      * gain lam (fun v => flightTerm lam f n (t - s) (y + s • w) v) w with hg
    have hgc : Continuous g := by
      have h := (continuous_integrand lam (continuous_flightTerm lam hf n) t y w).comp
        (by fun_prop : Continuous fun s : ℝ => t - s)
      refine h.congr fun s => ?_
      simp only [Function.comp_apply, sub_sub_cancel, hg, ← ha]
    have hstep : ∀ s ∈ Ioo 0 t, ∫⁻ m, ENNReal.ofReal (lam * -(w ⬝ᵥ m))
          * ENNReal.ofReal (exp (-(a * s)))
          * flightIntegral lam n (fun z => ENNReal.ofReal (f z)) (t - s) (y + s • w)
            (reflect m w) ∂sphereMeasure 3 = ENNReal.ofReal (g s) := by
      intro s hs
      have hts : 0 ≤ t - s := sub_nonneg.2 hs.2.le
      have hcn : Continuous fun v => flightTerm lam f n (t - s) (y + s • w) v :=
        (continuous_flightTerm lam hf n).comp
          (by fun_prop : Continuous fun v : Space3 => (t - s, y + s • w, v))
      rw [hg]
      dsimp only
      rw [ENNReal.ofReal_mul (exp_nonneg _), gain,
        ofReal_integral_eq_lintegral_ofReal (integrable_gain lam hcn w)
          (Eventually.of_forall fun m => mul_nonneg (mul_nonneg hlam (le_max_right _ _))
            (flightTerm_nonneg hlam hf0 hts n _ _)),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun m => ?_
      rw [ih hts, ENNReal.ofReal_mul (mul_nonneg hlam (le_max_right _ _)),
        ENNReal.ofReal_mul hlam, ENNReal.ofReal_mul hlam, ENNReal.ofReal_max,
        ENNReal.ofReal_zero, max_eq_left zero_le]
      ring
    have hsub : ∫ s in (0 : ℝ)..t, g s = flightTerm lam f (n + 1) t y w := by
      have := intervalIntegral.integral_comp_sub_left g (a := 0) (b := t) t
      simp only [sub_self, sub_zero] at this
      rw [← this, flightTerm]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      simp only [hg, sub_sub_cancel, ← ha]
    rw [flightIntegral, ← ha, setLIntegral_congr_fun measurableSet_Ioo hstep,
      setLIntegral_congr (Ioo_ae_eq_Ioc (α := ℝ) (μ := volume)),
      ← ofReal_integral_eq_lintegral_ofReal hgc.integrableOn_Ioc,
      ← intervalIntegral.integral_of_le ht, hsub]
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    exact mul_nonneg (exp_nonneg _)
      (gain_nonneg hlam (fun v => flightTerm_nonneg hlam hf0 (sub_nonneg.2 hs.2) n _ _) w)

theorem flightTerm_add_const (lam : ℝ) (hf : Continuous f) (c : ℝ) (n : ℕ) (t : ℝ)
    (y w : Space3) : flightTerm lam (fun z => f z + c) n t y w
      = flightTerm lam f n t y w + flightTerm lam (fun _ => c) n t y w := by
  induction n generalizing t y w with
  | zero => simp only [flightTerm, mul_add]
  | succ n ih =>
    have hc : Continuous fun _ : Space3 × Space3 => c := continuous_const
    simp only [flightTerm]
    rw [← intervalIntegral.integral_add
      ((continuous_integrand lam (continuous_flightTerm lam hf n) t y w).intervalIntegrable _ _)
      ((continuous_integrand lam (continuous_flightTerm lam hc n) t y w).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    rw [← mul_add]
    unfold gain
    rw [← integral_add]
    · refine congrArg _ (integral_congr_ae (Eventually.of_forall fun m => ?_))
      dsimp only
      rw [ih, mul_add]
    · exact integrable_gain lam ((continuous_flightTerm lam hf n).comp
        (by fun_prop : Continuous fun v : Space3 => (τ, y + (t - τ) • w, v))) w
    · exact integrable_gain lam ((continuous_flightTerm lam hc n).comp
        (by fun_prop : Continuous fun v : Space3 => (τ, y + (t - τ) • w, v))) w

/-- The series is the expectation with respect to the law of the random flight. -/
theorem integral_flightLaw (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hf : Continuous f)
    (hfM : ∀ z, |f z| ≤ M) (y w : Space3) :
    ∫ z, f z ∂flightLaw lam t y w = flightExpectation lam f t y w := by
  have := isProbabilityMeasure_flightLaw hlam ht y w
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfM 0)
  have hpos : ∀ (g : Space3 × Space3 → ℝ), Continuous g → (∀ z, 0 ≤ g z) → ∀ B, (∀ z, |g z| ≤ B) →
      ∫ z, g z ∂flightLaw lam t y w = flightExpectation lam g t y w := by
    intro g hg hg0 B hgB
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0) hg.aestronglyMeasurable,
      lintegral_flightLaw lam t y w hg.measurable.ennreal_ofReal]
    simp_rw [flightIntegral_ofReal hlam hg hg0 ht]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => flightTerm_nonneg hlam hg0 ht n y w)
      (summable_flightTerm hlam hgB ht y w), ENNReal.toReal_ofReal
      (tsum_nonneg fun n => flightTerm_nonneg hlam hg0 ht n y w), flightExpectation]
  have h0 : ∀ z, 0 ≤ f z + M := fun z => by
    have := (abs_le.1 (hfM z)).1
    linarith
  have hfM' : ∀ z, |f z + M| ≤ 2 * M := fun z => by
    rw [abs_of_nonneg (h0 z)]
    have := (abs_le.1 (hfM z)).2
    linarith
  have hcM : ∀ _ : Space3 × Space3, |M| ≤ M := fun _ => (abs_of_nonneg hM).le
  have h1 := hpos (fun z => f z + M) (hf.add continuous_const) h0 (2 * M) hfM'
  have h2 := hpos (fun _ => M) continuous_const (fun _ => hM) M hcM
  have hint : Integrable f (flightLaw lam t y w) :=
    Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall hfM)
  rw [integral_add hint (integrable_const M)] at h1
  have h3 : flightExpectation lam (fun z => f z + M) t y w
      = flightExpectation lam f t y w + flightExpectation lam (fun _ => M) t y w := by
    unfold flightExpectation
    rw [← (summable_flightTerm hlam hfM ht y w).tsum_add (summable_flightTerm hlam hcM ht y w)]
    exact tsum_congr fun n => flightTerm_add_const lam hf M n t y w
  rw [h3, h2] at h1
  exact add_right_cancel h1

/-! ## The initial values and the semigroup property -/

theorem IsFlightSolution.zero_time {u : ℝ → Space3 → Space3 → ℝ} (h : IsFlightSolution lam f u)
    (y w : Space3) : u 0 y w = f (y, w) := by
  rw [h 0 le_rfl]
  simp

/-- **The semigroup property** (Chapman–Kolmogorov). -/
theorem flightExpectation_add (hlam : 0 ≤ lam) (hf : Continuous f) (hfM : ∀ z, |f z| ≤ M)
    {s : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (y w : Space3) :
    flightExpectation lam f (t + s) y w
      = flightExpectation lam (fun z => flightExpectation lam f s z.1 z.2) t y w := by
  set g : Space3 × Space3 → ℝ := fun z => flightExpectation lam f s z.1 z.2 with hg
  have hcont := continuousOn_flightExpectation hlam hf hfM
  have hgc : Continuous g := hcont.comp_continuous
    (by fun_prop : Continuous fun z : Space3 × Space3 => (s, z.1, z.2))
    fun _ => ⟨hs, mem_univ _⟩
  have hgM : ∀ z, |g z| ≤ M := fun z => abs_flightExpectation_le hlam hfM hs _ _
  set u := fun t y w => flightExpectation lam f (t + s) y w with hu
  have hsol : IsFlightSolution lam g u := by
    intro t ht y w
    set a := collisionRate lam w with ha
    have hsolf := flightExpectation_isFlightSolution hlam hf hfM
    set I : ℝ → ℝ := fun τ => exp (-(a * (t + s - τ)))
      * gain lam (fun v => flightExpectation lam f τ (y + (t + s - τ) • w) v) w with hI
    have hII : ∀ b c, 0 ≤ b → b ≤ c → IntervalIntegrable I volume b c := by
      intro b c hb hbc
      have hmax : Continuous fun q : ℝ × Space3 × Space3 =>
          flightExpectation lam f (max q.1 0) q.2.1 q.2.2 :=
        hcont.comp_continuous (by fun_prop : Continuous fun q : ℝ × Space3 × Space3 =>
          (max q.1 0, q.2.1, q.2.2)) fun q => ⟨le_max_right q.1 0, mem_univ _⟩
      refine ((continuous_integrand lam (u := fun τ y w => flightExpectation lam f (max τ 0) y w)
        hmax (t + s) y w).intervalIntegrable (μ := volume) b c).congr fun τ hτ => ?_
      rw [uIoc_of_le hbc] at hτ
      simp only [max_eq_left (hb.trans hτ.1.le), hI, ← ha]
    have h1 := hsolf (t + s) (add_nonneg ht hs) y w
    have h2 := hsolf s hs (y + t • w) w
    have h3 : (∫ τ in (0 : ℝ)..s, I τ) = exp (-(a * t)) * ∫ τ in (0 : ℝ)..s,
        exp (-(a * (s - τ)))
          * gain lam (fun v => flightExpectation lam f τ (y + t • w + (s - τ) • w) v) w := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      have e1 : y + t • w + (s - τ) • w = y + (t + s - τ) • w := by
        rw [add_assoc, ← add_smul, add_sub_assoc]
      have e2 : exp (-(a * (t + s - τ))) = exp (-(a * t)) * exp (-(a * (s - τ))) := by
        rw [← exp_add]
        congr 1
        ring
      simp only [hI, e1, e2, mul_assoc]
    have h4 : (∫ τ in s..t + s, I τ) = ∫ τ in (0 : ℝ)..t, exp (-(a * (t - τ)))
        * gain lam (fun v => u τ (y + (t - τ) • w) v) w := by
      have := intervalIntegral.integral_comp_add_right I (a := 0) (b := t) s
      rw [zero_add] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      simp only [hI, hu, show t + s - (τ + s) = t - τ by ring]
    have h5 : y + (t + s) • w = y + t • w + s • w := by
      rw [add_assoc, add_smul]
    change flightExpectation lam f (t + s) y w = _
    rw [h1, ← ha]
    change exp (-(a * (t + s))) * f (y + (t + s) • w, w) + (∫ τ in (0 : ℝ)..t + s, I τ) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hII 0 s le_rfl hs)
      (hII s (t + s) hs (le_add_of_nonneg_left ht)), h3, h4, hg]
    dsimp only
    rw [h2, ← ha, h5, mul_add (exp (-(a * t))), ← mul_assoc (exp (-(a * t))), ← exp_add,
      show -(a * t) + -(a * s) = -(a * (t + s)) by ring]
    ring
  have huc : ContinuousOn (fun q : ℝ × Space3 × Space3 => u q.1 q.2.1 q.2.2)
      (Ici (0 : ℝ) ×ˢ univ) :=
    hcont.comp (by fun_prop : Continuous fun q : ℝ × Space3 × Space3 =>
      (q.1 + s, q.2.1, q.2.2)).continuousOn
      fun q hq => ⟨add_nonneg (hq.1 : (0 : ℝ) ≤ q.1) hs, mem_univ _⟩
  exact hsol.unique hlam (flightExpectation_isFlightSolution hlam hgc hgM) huc
    (continuousOn_flightExpectation hlam hgc hgM)
    (fun t ht y w => abs_flightExpectation_le hlam hfM (add_nonneg ht hs) y w)
    (fun t ht y w => abs_flightExpectation_le hlam hgM ht y w) ht y w

/-! ## The differential equation -/

/-- The right side `λ ∫ (w·m)₋ (u(y, w') - u(y, w)) dm` of the collisions, as gain minus loss. -/
noncomputable def collisionTerm' (lam : ℝ) (g : Space3 → ℝ) (w : Space3) : ℝ :=
  gain lam g w - collisionRate lam w * g w

theorem collisionTerm'_eq_integral (hlam : 0 ≤ lam) {g : Space3 → ℝ} (hg : Continuous g)
    (w : Space3) : collisionTerm' lam g w
      = lam * ∫ m, max (-(w ⬝ᵥ m)) 0 * (g (reflect m w) - g w) ∂sphereMeasure 3 := by
  have h1 : Integrable (fun m => lam * max (-(w ⬝ᵥ m)) 0 * g w) (sphereMeasure 3) :=
    integrable_sphereMeasure
      ((continuous_gain_weight lam continuous_const continuous_id).mul continuous_const)
  have h2 : collisionRate lam w * g w
      = ∫ m, lam * max (-(w ⬝ᵥ m)) 0 * g w ∂sphereMeasure 3 := by
    rw [integral_mul_const, integral_gain_weight hlam]
  rw [collisionTerm', h2, gain, ← integral_sub (integrable_gain lam hg w) h1,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun m => by ring)

/-- **The equation along the free flight**: for a continuous solution,
`d/dt u(t, z - t w, w)` is the collision term. -/
theorem IsFlightSolution.hasDerivAt_characteristic {u : ℝ → Space3 → Space3 → ℝ}
    (h : IsFlightSolution lam f u)
    (hc : ContinuousOn (fun q : ℝ × Space3 × Space3 => u q.1 q.2.1 q.2.2) (Ici (0 : ℝ) ×ˢ univ))
    (ht : 0 < t) (z w : Space3) :
    HasDerivAt (fun s => u s (z - s • w) w)
      (collisionTerm' lam (fun v => u t (z - t • w) v) w) t := by
  set a := collisionRate lam w with ha
  set g : ℝ → ℝ := fun τ => gain lam (fun v => u (max τ 0) (z - τ • w) v) w with hg
  have hgc : Continuous g := by
    refine continuous_gain lam ?_ continuous_const
    exact hc.comp_continuous (by fun_prop : Continuous fun q : ℝ × Space3 =>
      (max q.1 0, z - q.1 • w, q.2)) fun q => ⟨le_max_right q.1 0, mem_univ _⟩
  have hI : Continuous fun τ => exp (a * τ) * g τ := (by fun_prop : Continuous
    fun τ => exp (a * τ)).mul hgc
  have hrep : ∀ s, 0 ≤ s → u s (z - s • w) w
      = exp (-(a * s)) * (f (z, w) + ∫ τ in (0 : ℝ)..s, exp (a * τ) * g τ) := by
    intro s hs
    rw [h s hs, ← ha, sub_add_cancel, mul_add, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hs] at hτ
    have e1 : z - s • w + (s - τ) • w = z - τ • w := by
      rw [sub_smul]
      abel
    have e2 : exp (-(a * (s - τ))) = exp (-(a * s)) * exp (a * τ) := by
      rw [← exp_add]
      congr 1
      ring
    simp only [hg, max_eq_left hτ.1, e1, e2, mul_assoc]
  have h1 : HasDerivAt (fun s => exp (-(a * s))) (-a * exp (-(a * t))) t := by
    have := (((hasDerivAt_id t).const_mul a).neg).exp
    simp only [id_eq, mul_one] at this
    rwa [mul_comm] at this
  have h2 := (hI.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (f (z, w))
  have h3 := h1.mul h2
  have hval : -a * exp (-(a * t)) * (f (z, w) + ∫ τ in (0 : ℝ)..t, exp (a * τ) * g τ)
      + exp (-(a * t)) * (exp (a * t) * g t)
      = collisionTerm' lam (fun v => u t (z - t • w) v) w := by
    have e1 : exp (-(a * t)) * exp (a * t) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    have e2 : g t = gain lam (fun v => u t (z - t • w) v) w := by
      simp only [hg, max_eq_left ht.le]
    rw [collisionTerm', ← ha, hrep t ht.le, ← mul_assoc (exp (-(a * t))), e1, e2]
    ring
  rw [hval] at h3
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  exact hrep s hs.le

/-! ### Differentiable initial values -/

theorem pathState_add (n : ℕ) (p : Collisions n) (y w : Space3) (t : ℝ) :
    pathState n p y w t = (y + (pathState n p 0 w t).1, (pathState n p 0 w t).2) := by
  induction n generalizing y w t with
  | zero => simp [pathState]
  | succ n ih =>
    simp only [pathState]
    split_ifs
    · simp
    · rw [ih _ (y + (p 0).1 • w), ih _ (0 + (p 0).1 • w), zero_add, add_assoc]

/-- The random flight is invariant under translations. -/
theorem flightLaw_eq_map (lam t : ℝ) (y w : Space3) :
    flightLaw lam t y w = (flightLaw lam t 0 w).map fun z => (y + z.1, z.2) := by
  have hT : Measurable fun z : Space3 × Space3 => (y + z.1, z.2) := by fun_prop
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg hT, lintegral_flightLaw lam t y w hg,
    lintegral_flightLaw lam t 0 w (f := fun z => g (y + z.1, z.2)) (hg.comp hT)]
  refine tsum_congr fun n => ?_
  rw [← lintegral_flightWeight lam n hg,
    ← lintegral_flightWeight lam n (f := fun z => g (y + z.1, z.2)) (hg.comp hT)]
  refine lintegral_congr fun p => ?_
  rw [pathState_add n p y]

theorem flightExpectation_eq_integral_translate (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hf : Continuous f)
    (hfM : ∀ z, |f z| ≤ M) (y w : Space3) :
    flightExpectation lam f t y w = ∫ z, f (y + z.1, z.2) ∂flightLaw lam t 0 w := by
  rw [← integral_flightLaw hlam ht hf hfM, flightLaw_eq_map,
    integral_map (by fun_prop : Measurable fun z : Space3 × Space3 => (y + z.1, z.2)).aemeasurable
      hf.aestronglyMeasurable]

/-- The derivative in the position may be taken under the expectation. -/
theorem hasFDerivAt_flightExpectation (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hf : ContDiff ℝ 1 f)
    (hfM : ∀ z, |f z| ≤ M) {M' : ℝ} (hfM' : ∀ z, ‖fderiv ℝ f z‖ ≤ M') (y w : Space3) :
    HasFDerivAt (fun y => flightExpectation lam f t y w)
      (∫ z, (fderiv ℝ f (y + z.1, z.2)).comp (ContinuousLinearMap.inl ℝ Space3 Space3)
        ∂flightLaw lam t 0 w) y := by
  have := isProbabilityMeasure_flightLaw hlam ht 0 w
  have hfc := hf.continuous
  have hf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hF' : ∀ x : Space3, Continuous fun z : Space3 × Space3 =>
      (fderiv ℝ f (x + z.1, z.2)).comp (ContinuousLinearMap.inl ℝ Space3 Space3) := fun x =>
    (hf'.comp (by fun_prop : Continuous fun z : Space3 × Space3 => (x + z.1, z.2))).clm_comp
      continuous_const
  have h : HasFDerivAt (fun x => ∫ z, f (x + z.1, z.2) ∂flightLaw lam t 0 w)
      (∫ z, (fderiv ℝ f (y + z.1, z.2)).comp (ContinuousLinearMap.inl ℝ Space3 Space3)
        ∂flightLaw lam t 0 w) y := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (bound := fun _ => M')
      (F' := fun x z => (fderiv ℝ f (x + z.1, z.2)).comp (ContinuousLinearMap.inl ℝ Space3 Space3))
      univ_mem (Eventually.of_forall fun x => (hfc.comp
        (by fun_prop : Continuous fun z : Space3 × Space3 => (x + z.1, z.2))).aestronglyMeasurable)
      (Integrable.of_bound (hfc.comp (by fun_prop : Continuous
        fun z : Space3 × Space3 => (y + z.1, z.2))).aestronglyMeasurable M
        (Eventually.of_forall fun z => hfM _))
      (hF' y).aestronglyMeasurable (Eventually.of_forall fun z x _ => ?_)
      (integrable_const (μ := flightLaw lam t 0 w) M')
      (Eventually.of_forall fun z x _ => ?_)
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul (hfM' _) (ContinuousLinearMap.norm_inl_le_one ℝ Space3 Space3)
        (norm_nonneg _) ((norm_nonneg _).trans (hfM' 0))).trans_eq (mul_one _)
    · have h1 : HasFDerivAt (fun x : Space3 => (x + z.1, z.2))
          (ContinuousLinearMap.inl ℝ Space3 Space3) x :=
        ((hasFDerivAt_id x).add_const z.1).prodMk (hasFDerivAt_const z.2 x)
      exact ((hf.differentiable one_ne_zero) _).hasFDerivAt.comp x h1
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  exact flightExpectation_eq_integral_translate hlam ht hfc hfM x w

/-- **The backward linear Boltzmann equation**:
`∂_t u = w·∇_y u + λ ∫ (w·m)₋ (u(y, w') - u(y, w)) dm`. -/
theorem hasDerivAt_flightExpectation (hlam : 0 ≤ lam) (ht : 0 < t) (hf : ContDiff ℝ 1 f)
    (hfM : ∀ z, |f z| ≤ M) {M' : ℝ} (hfM' : ∀ z, ‖fderiv ℝ f z‖ ≤ M') (y w : Space3) :
    HasDerivAt (fun s => flightExpectation lam f s y w)
      (fderiv ℝ (fun y => flightExpectation lam f t y w) y w
        + collisionTerm' lam (fun v => flightExpectation lam f t y v) w) t := by
  have hfc := hf.continuous
  set u := flightExpectation lam f with hu
  have hsol : IsFlightSolution lam f u := flightExpectation_isFlightSolution hlam hfc hfM
  have huc := continuousOn_flightExpectation hlam hfc hfM
  rw [← hu] at huc
  set F : ℝ → Space3 → ℝ := fun τ x => collisionTerm' lam (fun v => u (max τ 0) x v) w with hF
  have hFc : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun q : (ℝ × Space3) × Space3 => u (max q.1.1 0) q.1.2 q.2 :=
      huc.comp_continuous (by fun_prop : Continuous fun q : (ℝ × Space3) × Space3 =>
        (max q.1.1 0, q.1.2, q.2)) fun q => ⟨le_max_right q.1.1 0, mem_univ _⟩
    exact (continuous_gain lam h1 continuous_const).sub (continuous_const.mul
      (h1.comp (by fun_prop : Continuous fun q : ℝ × Space3 => (q, w))))
  set G : ℝ → ℝ → ℝ := fun s τ => F τ (y + (s - τ) • w) with hG
  have hGc : Continuous (Function.uncurry G) :=
    hFc.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.2, y + (q.1 - q.2) • w))
  have hGs : ∀ s, Continuous (G s) := fun s => hGc.comp (by fun_prop : Continuous
    fun τ : ℝ => (s, τ))
  -- the change along the free flight
  have hchar : ∀ s, 0 < s → u s y w - u t (y + (s - t) • w) w = ∫ τ in t..s, G s τ := by
    intro s hs
    set z := y + s • w with hz
    have e1 : y = z - s • w := by rw [hz, add_sub_cancel_right]
    have e2 : y + (s - t) • w = z - t • w := by
      rw [hz, sub_smul]
      abel
    have hpos : ∀ τ ∈ uIcc t s, 0 < τ := fun τ hτ => (lt_min ht hs).trans_le hτ.1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ => u τ (z - τ • w) w) (f' := G s) (a := t) (b := s) (fun τ hτ => by
        have := hsol.hasDerivAt_characteristic huc (hpos τ hτ) z w
        have e3 : y + (s - τ) • w = z - τ • w := by
          rw [hz, sub_smul]
          abel
        simpa only [hG, hF, max_eq_left (hpos τ hτ).le, e3] using this)
      ((hGs s).intervalIntegrable _ _)
    rw [h, e2]
    conv_lhs => rw [e1]
  have hfirst : HasDerivAt (fun s => ∫ τ in t..s, G s τ) (G t t) t := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, t), dist (Function.uncurry G q) (G t t) < ε :=
      (hGc.tendsto (t, t)).eventually (Metric.ball_mem_nhds _ hε)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
    filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    have hbound : ‖∫ τ in t..s, (G s τ - G t t)‖ ≤ ε * |s - t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
      have hτ' : |τ - t| ≤ |s - t| := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hτ)
      have hd : dist ((s, τ) : ℝ × ℝ) (t, t) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨hs, ?_⟩
        rw [Real.dist_eq]
        exact hτ'.trans_lt (by rwa [Metric.mem_ball, Real.dist_eq] at hs)
      rw [← dist_eq_norm]
      exact (hball hd).le
    rw [intervalIntegral.integral_sub ((hGs s).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const] at hbound
    simpa only [intervalIntegral.integral_same, sub_zero, Real.norm_eq_abs] using hbound
  have hsecond : HasDerivAt (fun s => u t (y + (s - t) • w) w)
      (fderiv ℝ (fun y => u t y w) y w) t := by
    have h1 : HasDerivAt (fun s : ℝ => y + (s - t) • w) w t := by
      have := (((hasDerivAt_id t).sub_const t).smul_const w).const_add y
      simpa using this
    have h2 : HasFDerivAt (fun y => u t y w) (fderiv ℝ (fun y => u t y w) y)
        (y + (t - t) • w) := by
      rw [sub_self, zero_smul, add_zero]
      exact (hasFDerivAt_flightExpectation hlam ht.le hf hfM hfM' y w).differentiableAt.hasFDerivAt
    exact h2.comp_hasDerivAt t h1
  have hGtt : G t t = collisionTerm' lam (fun v => u t y v) w := by
    simp only [hG, hF, sub_self, zero_smul, add_zero, max_eq_left ht.le]
  rw [← hGtt, add_comm]
  refine (hfirst.add hsecond).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  simp only [Pi.add_apply]
  rw [← hchar s hs, sub_add_cancel]

end PhysicsMath.StatisticalMechanics.LorentzGas

module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhysicsMath.Mathematics.FermiIntegrals

/-!
# Integrals of a function against the Fermi function

`fermiIntegral g μ T = ∫ g(ε) f((ε - μ)/T) dε` with `f(x) = 1/(eˣ + 1)`, for a function `g` of
polynomial growth that vanishes below a point, and the moments of `g` with the weight `-f'`, which
are its derivatives. Pure analysis; no physical assumption is used.

## Main definitions
- `IsCutoffGrowth g`: measurable, of polynomial growth, zero below some point
- `fermiIntegral g μ T`
- `thermalMoment g j μ T`: `∫ g(μ + Tx) xʲ w(x) dx` with `w = -f'`

## Main results
- `hasDerivAt_fermiIntegral_chemicalPotential`, `…_temperature`: the derivatives are moments
- `continuousAt_thermalMoment`, `tendsto_thermalMoment`: the moments at positive and at zero
  temperature
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real MeasureTheory Set Filter Asymptotics
open scoped Topology Nat

/-- `g` is measurable, grows at most like a polynomial and vanishes below some point. -/
structure IsCutoffGrowth (g : ℝ → ℝ) : Prop where
  /-- `g` is measurable. -/
  measurable : Measurable g
  /-- `g` grows at most like a polynomial. -/
  growth : ∃ (C : ℝ) (p : ℕ), ∀ x, |g x| ≤ C * (1 + |x|) ^ p
  /-- `g` vanishes below some point. -/
  cutoff : ∃ b, ∀ x < b, g x = 0

/-- `∫ g(ε) f((ε - μ)/T) dε`. -/
noncomputable def fermiIntegral (g : ℝ → ℝ) (μ T : ℝ) : ℝ := ∫ ε, g ε * fermi ((ε - μ) / T)

/-- The moment `∫ g(μ + Tx) xʲ w(x) dx`. -/
noncomputable def thermalMoment (g : ℝ → ℝ) (j : ℕ) (μ T : ℝ) : ℝ :=
  ∫ x, g (μ + T * x) * (x ^ j * fermiWeight x)

variable {g : ℝ → ℝ}

/-- Multiplication by the variable keeps the class. -/
theorem IsCutoffGrowth.id_mul (hg : IsCutoffGrowth g) : IsCutoffGrowth fun x => x * g x := by
  obtain ⟨C, p, h⟩ := hg.growth
  obtain ⟨b, hb⟩ := hg.cutoff
  refine ⟨measurable_id.mul hg.measurable, ⟨C, p + 1, fun x => ?_⟩,
    b, fun x hx => by rw [hb x hx, mul_zero]⟩
  rw [abs_mul, pow_succ', mul_left_comm]
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (h x) (abs_nonneg _) (by positivity)

theorem growth_const_nonneg {C : ℝ} {p : ℕ} (h : ∀ x, |g x| ≤ C * (1 + |x|) ^ p) :
    0 ≤ C := by
  have := (abs_nonneg _).trans (h 0)
  simpa using this

/-- The growth bound after the substitution `ε = μ + Tx`. -/
theorem abs_comp_le {C : ℝ} {p : ℕ} (h : ∀ x, |g x| ≤ C * (1 + |x|) ^ p) {μ T A B : ℝ}
    (hμ : |μ| ≤ A) (hT : |T| ≤ B) (x : ℝ) :
    |g (μ + T * x)| ≤ C * (1 + A + B) ^ p * (1 + |x|) ^ p := by
  have hA : 0 ≤ A := (abs_nonneg _).trans hμ
  have hB : 0 ≤ B := (abs_nonneg _).trans hT
  have hC := growth_const_nonneg h
  have le : 1 + |μ + T * x| ≤ (1 + A + B) * (1 + |x|) := by
    have h1 := abs_add_le μ (T * x)
    have h2 : |T * x| ≤ B * |x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hT (abs_nonneg x)
    have h3 : 0 ≤ A * |x| := mul_nonneg hA (abs_nonneg x)
    have h4 := abs_nonneg x
    linear_combination h1 + h2 + hμ + h3 + hB + h4
  rw [mul_assoc, ← mul_pow]
  exact (h _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le p) hC)

private theorem integrable_comp_mul_expWeight (hm : Measurable g) {C : ℝ} {p j : ℕ}
    (h : ∀ x, |g x| ≤ C * (1 + |x|) ^ p) (μ T : ℝ) {w : ℝ → ℝ} (hw : Measurable w)
    (hb : ∀ x, |g (μ + T * x) * w x| ≤ |g (μ + T * x)| * ((1 + |x|) ^ j * exp (-|x|))) :
    Integrable fun x => g (μ + T * x) * w x := by
  refine integrable_of_abs_le_expWeight (K := C * (1 + |μ| + |T|) ^ p) (n := p + j)
    ((hm.comp (by fun_prop)).mul hw).aestronglyMeasurable fun x => ?_
  refine (hb x).trans ((mul_le_mul_of_nonneg_right (abs_comp_le h le_rfl le_rfl x)
    (by positivity)).trans_eq ?_)
  rw [pow_add]
  ring

theorem integrable_thermalMoment (hm : Measurable g)
    (hg : ∃ (C : ℝ) (p : ℕ), ∀ x, |g x| ≤ C * (1 + |x|) ^ p) (j : ℕ) (μ T : ℝ) :
    Integrable fun x => g (μ + T * x) * (x ^ j * fermiWeight x) := by
  obtain ⟨C, p, h⟩ := hg
  refine integrable_comp_mul_expWeight hm (j := j) h μ T
    ((measurable_id.pow_const j).mul continuous_fermiWeight.measurable) fun x => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_pow_mul_fermiWeight_le j x) (abs_nonneg _)

theorem integrable_comp_mul_fermi (hg : IsCutoffGrowth g) (μ : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable fun x => g (μ + T * x) * fermi x := by
  obtain ⟨C, p, h⟩ := hg.growth
  obtain ⟨b, hb⟩ := hg.cutoff
  have hC := growth_const_nonneg h
  set R := |(b - μ) / T|
  refine integrable_of_abs_le_expWeight (K := C * (1 + |μ| + |T|) ^ p * exp R) (n := p)
    ((hg.measurable.comp (by fun_prop)).mul continuous_fermi.measurable).aestronglyMeasurable
    fun x => ?_
  by_cases hx : μ + T * x < b
  · rw [hb _ hx, zero_mul, abs_zero]
    positivity
  have low : -x ≤ R := by
    have : (b - μ) / T ≤ x := by
      rw [div_le_iff₀ hT]
      linarith
    exact (neg_le_neg this).trans (neg_le_abs _)
  have decay : fermi x ≤ exp R * exp (-|x|) := by
    rw [← exp_add]
    rcases abs_cases x with ⟨hx', -⟩ | ⟨hx', -⟩ <;> rw [hx']
    · exact (fermi_le_exp_neg x).trans
        (exp_le_exp.2 (le_add_of_nonneg_left (abs_nonneg _)))
    · exact (fermi_le_one x).trans (one_le_exp (by linarith))
  rw [abs_mul, abs_of_pos (fermi_pos x)]
  refine (mul_le_mul (abs_comp_le h le_rfl le_rfl x) decay (fermi_pos x).le
    (by positivity)).trans_eq ?_
  ring

private theorem integral_eq_mul_integral_comp (h : ℝ → ℝ) (μ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ ε, h ε = T * ∫ x, h (μ + T * x) := by
  have e := Measure.integral_comp_mul_left (fun y => h (μ + y)) T
  rw [integral_add_left_eq_self h μ, abs_of_pos (inv_pos.2 hT), smul_eq_mul] at e
  rw [e, mul_inv_cancel_left₀ hT.ne']

private theorem integrable_of_integrable_comp {h : ℝ → ℝ} (μ : ℝ) {T : ℝ} (hT : T ≠ 0)
    (hh : Integrable fun x => h (μ + T * x)) : Integrable h := by
  refine ((hh.comp_div hT).comp_sub_right μ).congr (ae_of_all _ fun ε => ?_)
  have e : μ + T * ((ε - μ) / T) = ε := by
    rw [mul_div_cancel₀ _ hT, add_sub_cancel]
  exact congrArg h e

theorem fermiIntegral_eq_mul (g : ℝ → ℝ) (μ : ℝ) {T : ℝ} (hT : 0 < T) :
    fermiIntegral g μ T = T * ∫ x, g (μ + T * x) * fermi x := by
  rw [fermiIntegral, integral_eq_mul_integral_comp _ μ hT]
  simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hT.ne']

theorem integrable_fermiIntegral (hg : IsCutoffGrowth g) (μ : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable fun ε => g ε * fermi ((ε - μ) / T) := by
  refine integrable_of_integrable_comp μ hT.ne' ?_
  simpa only [add_sub_cancel_left, mul_div_cancel_left₀ _ hT.ne'] using
    integrable_comp_mul_fermi hg μ hT

theorem thermalMoment_eq (g : ℝ → ℝ) (j : ℕ) (μ : ℝ) {T : ℝ} (hT : 0 < T) :
    thermalMoment g j μ T
      = T⁻¹ * ∫ ε, g ε * (((ε - μ) / T) ^ j * fermiWeight ((ε - μ) / T)) := by
  rw [integral_eq_mul_integral_comp _ μ hT, inv_mul_cancel_left₀ hT.ne', thermalMoment]
  simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hT.ne']

private theorem integrable_mul_exp_abs (hm : Measurable g)
    (hg : ∃ (C : ℝ) (p : ℕ), ∀ x, |g x| ≤ C * (1 + |x|) ^ p) (μ : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable fun ε => |g ε| * exp (-|(ε - μ) / T|) := by
  obtain ⟨C, p, h⟩ := hg
  refine integrable_of_integrable_comp μ hT.ne' ?_
  simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hT.ne']
  refine integrable_of_abs_le_expWeight (K := C * (1 + |μ| + |T|) ^ p) (n := p)
    (Measurable.aestronglyMeasurable (by fun_prop)) fun x => ?_
  rw [abs_mul, abs_abs, abs_of_pos (exp_pos _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_comp_le h le_rfl le_rfl x) (exp_pos _).le

/-- `tʲ e^{-t} ≤ 2ʲ j! e^{-t/2}`. -/
private theorem pow_mul_exp_neg_le {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    t ^ j * exp (-t) ≤ 2 ^ j * j ! * exp (-(t / 2)) := by
  have h := pow_div_factorial_le_exp (x := t / 2) (by positivity) j
  rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
  have e : exp (t / 2) * exp (-t) = exp (-(t / 2)) := by
    rw [← exp_add]
    ring_nf
  rw [← e]
  ring

/-- The bound of the kernels that is uniform near `(μ₀, T₀)`. -/
private theorem abs_pow_mul_fermiWeight_shift_le (j : ℕ) {μ₀ μ T₀ T ε : ℝ} (hT₀ : 0 < T₀)
    (hμ : |μ - μ₀| ≤ 1) (hT : T₀ / 2 < T) (hT' : T < 2 * T₀) :
    |((ε - μ) / T) ^ j * fermiWeight ((ε - μ) / T)|
      ≤ 2 ^ j * j ! * exp (1 / (4 * T₀)) * exp (-|(ε - μ₀) / (4 * T₀)|) := by
  have hTpos : 0 < T := lt_trans (by positivity) hT
  set u := (ε - μ) / T with hu
  have low : (|ε - μ₀| - 1) / (2 * T₀) ≤ |u| := by
    have h1 : |ε - μ₀| - 1 ≤ |ε - μ| := by
      have := abs_sub_abs_le_abs_sub (ε - μ₀) (ε - μ)
      rw [sub_sub_sub_cancel_left] at this
      linarith
    rw [hu, abs_div, abs_of_pos hTpos]
    calc (|ε - μ₀| - 1) / (2 * T₀) ≤ |ε - μ| / (2 * T₀) := by gcongr
      _ ≤ |ε - μ| / T := by gcongr
  have decay : exp (-(|u| / 2)) ≤ exp (1 / (4 * T₀)) * exp (-|(ε - μ₀) / (4 * T₀)|) := by
    rw [← exp_add, exp_le_exp, abs_div (ε - μ₀), abs_of_pos (by positivity : 0 < 4 * T₀)]
    have e : 1 / (4 * T₀) + -(|ε - μ₀| / (4 * T₀))
        = -((|ε - μ₀| - 1) / (2 * T₀) / 2) := by ring
    rw [e]
    exact neg_le_neg (div_le_div_of_nonneg_right low zero_le_two)
  rw [abs_mul, abs_pow, abs_of_pos (fermiWeight_pos u)]
  refine (mul_le_mul_of_nonneg_left (fermiWeight_le_exp_neg_abs u) (by positivity)).trans ?_
  refine (pow_mul_exp_neg_le (abs_nonneg u) j).trans ?_
  rw [mul_assoc (2 ^ j * (j ! : ℝ))]
  exact mul_le_mul_of_nonneg_left decay (by positivity)

/-- The moments are continuous in `(μ, T)` at positive temperature. -/
theorem continuousAt_thermalMoment (hm : Measurable g)
    (hg : ∃ (C : ℝ) (p : ℕ), ∀ x, |g x| ≤ C * (1 + |x|) ^ p) (j : ℕ) (μ₀ : ℝ) {T₀ : ℝ}
    (hT₀ : 0 < T₀) :
    ContinuousAt (fun p : ℝ × ℝ => thermalMoment g j p.1 p.2) (μ₀, T₀) := by
  have near : ∀ᶠ p : ℝ × ℝ in 𝓝 (μ₀, T₀),
      |p.1 - μ₀| ≤ 1 ∧ T₀ / 2 < p.2 ∧ p.2 < 2 * T₀ := by
    have h1 : ∀ᶠ μ in 𝓝 μ₀, |μ - μ₀| ≤ 1 :=
      eventually_of_mem (Metric.closedBall_mem_nhds μ₀ one_pos) fun μ h => by
        rwa [Metric.mem_closedBall, dist_eq] at h
    have h2 : ∀ᶠ T in 𝓝 T₀, T₀ / 2 < T ∧ T < 2 * T₀ :=
      Ioo_mem_nhds (by linarith) (by linarith)
    exact h1.prod_nhds h2
  have rep : (fun p : ℝ × ℝ => thermalMoment g j p.1 p.2) =ᶠ[𝓝 (μ₀, T₀)] fun p =>
      p.2⁻¹ * ∫ ε, g ε * (((ε - p.1) / p.2) ^ j * fermiWeight ((ε - p.1) / p.2)) :=
    near.mono fun p h => thermalMoment_eq g j p.1 (lt_trans (by positivity) h.2.1)
  refine (continuousAt_congr rep).2 (ContinuousAt.mul (continuousAt_snd.inv₀ hT₀.ne') ?_)
  refine continuousAt_of_dominated
    (bound := fun ε => 2 ^ j * j ! * exp (1 / (4 * T₀))
      * (|g ε| * exp (-|(ε - μ₀) / (4 * T₀)|)))
    (Eventually.of_forall fun p => ?_) (near.mono fun p h => ae_of_all _ fun ε => ?_)
    ((integrable_mul_exp_abs hm hg μ₀ (by positivity)).const_mul _) (ae_of_all _ fun ε => ?_)
  · have hw := continuous_fermiWeight.measurable
    exact (hm.mul (by fun_prop)).aestronglyMeasurable
  · rw [norm_mul, norm_eq_abs, norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (abs_pow_mul_fermiWeight_shift_le j hT₀ h.1 h.2.1 h.2.2) (abs_nonneg _)
  · have hu : ContinuousAt (fun p : ℝ × ℝ => (ε - p.1) / p.2) (μ₀, T₀) :=
      (continuousAt_const.sub continuousAt_fst).div continuousAt_snd hT₀.ne'
    exact continuousAt_const.mul ((hu.pow j).mul
      (continuous_fermiWeight.continuousAt.comp hu))

/-- **The derivative with respect to the chemical potential** is the moment of order zero. -/
theorem hasDerivAt_fermiIntegral_chemicalPotential (hg : IsCutoffGrowth g) (μ : ℝ) {T : ℝ}
    (hT : 0 < T) :
    HasDerivAt (fun μ => fermiIntegral g μ T) (thermalMoment g 0 μ T) μ := by
  have deriv : ∀ ε m : ℝ, HasDerivAt (fun m => g ε * fermi ((ε - m) / T))
      (g ε * (fermiWeight ((ε - m) / T) / T)) m := by
    intro ε m
    have inner : HasDerivAt (fun m => (ε - m) / T) (-1 / T) m :=
      ((hasDerivAt_id m).const_sub ε).div_const T
    exact (((hasDerivAt_fermi _).comp m inner).const_mul (g ε)).congr_deriv (by ring)
  have hw := continuous_fermiWeight.measurable
  have hf := continuous_fermi.measurable
  have hm := hg.measurable
  have main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun m ε => g ε * fermi ((ε - m) / T))
    (bound := fun ε => exp (1 / T) / T * (|g ε| * exp (-|(ε - μ) / T|)))
    (Metric.closedBall_mem_nhds μ one_pos)
    (Eventually.of_forall fun m => (hm.mul (by fun_prop)).aestronglyMeasurable)
    (integrable_fermiIntegral hg μ hT)
    (F' := fun m ε => g ε * (fermiWeight ((ε - m) / T) / T))
    (hm.mul (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun ε m hmem => ?_)
    ((integrable_mul_exp_abs hm hg.growth μ hT).const_mul _)
    (ae_of_all _ fun ε m _ => deriv ε m)).2
  · refine main.congr_deriv ?_
    rw [thermalMoment_eq g 0 μ hT, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ε => by simp only [pow_zero, one_mul]; ring)
  · have decay : fermiWeight ((ε - m) / T) ≤ exp (1 / T) * exp (-|(ε - μ) / T|) := by
      refine (fermiWeight_le_exp_neg_abs _).trans ?_
      rw [← exp_add, exp_le_exp, abs_div, abs_div, abs_of_pos hT]
      have h : |ε - μ| ≤ |ε - m| + 1 := by
        have h1 := abs_sub_le ε m μ
        have h2 : |m - μ| ≤ 1 := hmem
        linarith
      have e : 1 / T + -(|ε - μ| / T) = -((|ε - μ| - 1) / T) := by ring
      rw [e]
      exact neg_le_neg (div_le_div_of_nonneg_right (by linarith) hT.le)
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (div_pos (fermiWeight_pos _) hT)]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right decay hT.le)
      (abs_nonneg _)).trans_eq ?_
    ring

/-- **The derivative with respect to the temperature** is the moment of order one. -/
theorem hasDerivAt_fermiIntegral_temperature (hg : IsCutoffGrowth g) (μ : ℝ) {T : ℝ}
    (hT : 0 < T) :
    HasDerivAt (fun T => fermiIntegral g μ T) (thermalMoment g 1 μ T) T := by
  have deriv : ∀ ε t : ℝ, t ≠ 0 → HasDerivAt (fun t => g ε * fermi ((ε - μ) / t))
      (g ε * (((ε - μ) / t) * fermiWeight ((ε - μ) / t) / t)) t := by
    intro ε t ht
    have inner : HasDerivAt (fun t => (ε - μ) / t) (-((ε - μ) / t) / t) t := by
      refine ((hasDerivAt_const t (ε - μ)).div (hasDerivAt_id t) ht).congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    exact (((hasDerivAt_fermi _).comp t inner).const_mul (g ε)).congr_deriv (by ring)
  have hw := continuous_fermiWeight.measurable
  have hf := continuous_fermi.measurable
  have hm := hg.measurable
  have range : ∀ t ∈ Ioo (T / 2) (2 * T), 0 < t := fun t ht => lt_trans (by positivity) ht.1
  have main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t ε => g ε * fermi ((ε - μ) / t))
    (bound := fun ε => 2 * 1 ! * exp (1 / (4 * T)) * (2 / T)
      * (|g ε| * exp (-|(ε - μ) / (4 * T)|)))
    (Ioo_mem_nhds (by linarith : T / 2 < T) (by linarith : T < 2 * T))
    (Eventually.of_forall fun t => (hm.mul (by fun_prop)).aestronglyMeasurable)
    (integrable_fermiIntegral hg μ hT)
    (F' := fun t ε => g ε * (((ε - μ) / t) * fermiWeight ((ε - μ) / t) / t))
    (hm.mul (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun ε t ht => ?_)
    ((integrable_mul_exp_abs hm hg.growth μ (by positivity)).const_mul _)
    (ae_of_all _ fun ε t ht => deriv ε t (range t ht).ne')).2
  · refine main.congr_deriv ?_
    rw [thermalMoment_eq g 1 μ hT, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ε => by simp only [pow_one]; ring)
  · have htpos := range t ht
    have kernel := abs_pow_mul_fermiWeight_shift_le 1 (μ₀ := μ) (μ := μ) (ε := ε) hT
      (by simp) ht.1 ht.2
    rw [pow_one, pow_one] at kernel
    have inv : t⁻¹ ≤ 2 / T := by
      rw [inv_eq_one_div, div_le_div_iff₀ htpos hT]
      linarith [ht.1]
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_div, abs_of_pos htpos, div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul kernel inv (inv_nonneg.2 htpos.le)
      (by positivity)) (abs_nonneg _)).trans_eq ?_
    ring

/-- **The moments at zero temperature**, also if `μ` depends on `T`. -/
theorem tendsto_thermalMoment (hm : Measurable g)
    (hg : ∃ (C : ℝ) (p : ℕ), ∀ x, |g x| ≤ C * (1 + |x|) ^ p) {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated] {μ T : α → ℝ} {μ₀ : ℝ} (hμ : Tendsto μ l (𝓝 μ₀))
    (hT : Tendsto T l (𝓝 0)) (hc : ContinuousAt g μ₀) (j : ℕ) :
    Tendsto (fun a => thermalMoment g j (μ a) (T a)) l
      (𝓝 (g μ₀ * ∫ x, x ^ j * fermiWeight x)) := by
  obtain ⟨C, p, h⟩ := hg
  have hC := growth_const_nonneg h
  have near : ∀ᶠ a in l, |μ a| ≤ |μ₀| + 1 ∧ |T a| ≤ 1 := by
    refine (hμ.abs.eventually (eventually_le_nhds (lt_add_one _))).and
      ((hT.abs.eventually (eventually_le_nhds ?_)))
    rw [abs_zero]
    exact one_pos
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => C * (1 + (|μ₀| + 1) + 1) ^ p * ((1 + |x|) ^ (p + j) * exp (-|x|)))
    (Eventually.of_forall fun a =>
      (integrable_thermalMoment hm ⟨C, p, h⟩ j (μ a) (T a)).aestronglyMeasurable)
    (near.mono fun a ha => ae_of_all _ fun x => ?_)
    ((integrable_one_add_abs_pow_mul_exp _).const_mul _) (ae_of_all _ fun x => ?_)
  · rw [norm_mul, norm_eq_abs, norm_eq_abs, pow_add]
    refine (mul_le_mul (abs_comp_le h ha.1 ha.2 x) (abs_pow_mul_fermiWeight_le j x)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · have arg : Tendsto (fun a => μ a + T a * x) l (𝓝 μ₀) := by
      simpa using hμ.add (hT.mul_const x)
    exact (hc.tendsto.comp arg).mul_const _

end PhysicsMath.Mathematics

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import PhysicsMath.Mathematics.FermiIntegrals

/-!
# Sommerfeld's expansion

For a function `g` of polynomial growth that vanishes below a point, the integral
`∫ g(ε) f((ε - μ)/T) dε` with `f(x) = 1/(eˣ + 1)` is, at small `T`,

`∫_{-∞}^μ g + (π²/6) T² g'(μ) + o(T²)`.

Both `μ` may depend on `T`. Pure analysis; no physical assumption is used.

## Main definitions
- `IsCutoffGrowth g`: measurable, of polynomial growth, zero below some point
- `fermiIntegral g μ T`: `∫ g(ε) f((ε - μ)/T) dε`
- `thermalMoment g j μ T`: `∫ g(μ + Tx) xʲ w(x) dx` with `w = -f'`

## Main results
- `tendsto_fermiIntegral`: the limit of zero temperature
- `tendsto_sommerfeld`: **Sommerfeld's expansion** for fixed `μ`, if `g` is differentiable at `μ`
- `tendsto_sommerfeld_strict`: for `μ` depending on `T`, if `g` is strictly differentiable
- `hasDerivAt_fermiIntegral_chemicalPotential`, `…_temperature`: the derivatives are moments
- `tendsto_thermalMoment`: the moments at zero temperature

## References
- A. Sommerfeld, Z. Phys. **47**, 1 (1928)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 2 and appendix C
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

private theorem growth_const_nonneg {C : ℝ} {p : ℕ} (h : ∀ x, |g x| ≤ C * (1 + |x|) ^ p) :
    0 ≤ C := by
  have := (abs_nonneg _).trans (h 0)
  simpa using this

/-- The growth bound after the substitution `ε = μ + Tx`. -/
private theorem abs_comp_le {C : ℝ} {p : ℕ} (h : ∀ x, |g x| ≤ C * (1 + |x|) ^ p) {μ T A B : ℝ}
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

private theorem integrable_comp_mul_fermi (hg : IsCutoffGrowth g) (μ : ℝ) {T : ℝ} (hT : 0 < T) :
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

/-- `∫ g f - ∫_{-∞}^μ g = T ∫₀^∞ (g(μ + Tx) - g(μ - Tx)) f(x) dx`. -/
theorem fermiIntegral_sub_integral_Iic (hg : IsCutoffGrowth g) (μ : ℝ) {T : ℝ} (hT : 0 < T) :
    fermiIntegral g μ T - ∫ ε in Iic μ, g ε
      = T * ∫ x in Ioi (0 : ℝ), (g (μ + T * x) - g (μ - T * x)) * fermi x := by
  have all := integrable_comp_mul_fermi hg μ hT
  have right : IntegrableOn (fun x => g (μ + T * x) * fermi x) (Ioi 0) := all.integrableOn
  have left : IntegrableOn (fun x => g (μ - T * x) * fermi (-x)) (Ioi 0) := by
    refine all.comp_neg.integrableOn.congr (ae_of_all _ fun x => ?_)
    simp only [mul_neg, ← sub_eq_add_neg]
  have below : IntegrableOn (fun x => g (μ - T * x)) (Ioi 0) := by
    obtain ⟨C, p, h⟩ := hg.growth
    obtain ⟨b, hb⟩ := hg.cutoff
    have hC := growth_const_nonneg h
    have bounded : IntegrableOn (fun x => g (μ - T * x)) (Ioc 0 ((μ - b) / T)) := by
      refine IntegrableOn.of_bound measure_Ioc_lt_top
        (hg.measurable.comp (by fun_prop)).aestronglyMeasurable
        (C * (1 + |μ| + |T|) ^ p * (1 + |(μ - b) / T|) ^ p)
        ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => ?_))
      have e := abs_comp_le h (μ := μ) (T := -T) le_rfl (abs_neg T).le x
      rw [neg_mul, ← sub_eq_add_neg] at e
      refine e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ p)
        (by positivity))
      rw [abs_of_pos hx.1]
      linarith [hx.2.trans (le_abs_self _)]
    refine bounded.of_forall_sdiff_eq_zero measurableSet_Ioi fun x hx => hb _ ?_
    have : (μ - b) / T < x := lt_of_not_ge fun h => hx.2 ⟨hx.1, h⟩
    rw [div_lt_iff₀ hT] at this
    linarith
  have left' : IntegrableOn (fun x => g (μ - T * x) * fermi x) (Ioi 0) := by
    refine (below.sub left).congr_fun (fun x _ => ?_) measurableSet_Ioi
    rw [Pi.sub_apply, fermi_neg]
    ring
  have split : ∫ x, g (μ + T * x) * fermi x
      = (∫ x in Ioi 0, g (μ - T * x) * fermi (-x))
        + ∫ x in Ioi 0, g (μ + T * x) * fermi x := by
    rw [← intervalIntegral.integral_Iic_add_Ioi all.integrableOn right]
    congr 1
    have e := integral_comp_neg_Ioi (0 : ℝ) fun x => g (μ + T * x) * fermi x
    rw [neg_zero] at e
    rw [← e]
    simp only [mul_neg, ← sub_eq_add_neg]
  have reflected : ∫ x in Ioi 0, g (μ - T * x) * fermi (-x)
      = (∫ x in Ioi 0, g (μ - T * x)) - ∫ x in Ioi 0, g (μ - T * x) * fermi x := by
    rw [← integral_sub below left']
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by
      simp only [fermi_neg]
      ring
  have sharp : T * ∫ x in Ioi 0, g (μ - T * x) = ∫ ε in Iic μ, g ε := by
    have e := integral_comp_mul_left_Ioi (fun y => g (μ - y)) 0 hT
    rw [mul_zero, smul_eq_mul] at e
    rw [e, mul_inv_cancel_left₀ hT.ne']
    have r := integral_comp_neg_Ioi (0 : ℝ) fun y => g (μ + y)
    rw [neg_zero] at r
    simp only [← sub_eq_add_neg] at r
    rw [r]
    have s := (measurePreserving_add_left volume μ).setIntegral_preimage_emb
      (measurableEmbedding_addLeft μ) g (Iic μ)
    rwa [preimage_const_add_Iic, sub_self] at s
  have diff : ∫ x in Ioi 0, (g (μ + T * x) - g (μ - T * x)) * fermi x
      = (∫ x in Ioi 0, g (μ + T * x) * fermi x)
        - ∫ x in Ioi 0, g (μ - T * x) * fermi x := by
    rw [← integral_sub right left']
    simp only [sub_mul]
  rw [fermiIntegral_eq_mul g μ hT, split, reflected, diff, ← sharp]
  ring

/-- A bound for `g(μ + y) - g(μ - y)` for all `y > 0` from one for small `y`. -/
private theorem abs_oddDiff_le {C : ℝ} {p : ℕ} (h : ∀ x, |g x| ≤ C * (1 + |x|) ^ p)
    {μ A K δ y : ℝ} (hμ : |μ| ≤ A) (hδ : 0 < δ) (hy : 0 < y)
    (hK : y < δ → |g (μ + y) - g (μ - y)| ≤ K * y) :
    |g (μ + y) - g (μ - y)| ≤ (|K| + 2 * (C * (1 + A + 1) ^ p) / δ) * y * (1 + y) ^ p := by
  have hC := growth_const_nonneg h
  have hA : 0 ≤ A := (abs_nonneg _).trans hμ
  have one : 1 ≤ (1 + y) ^ p := one_le_pow₀ (le_add_of_nonneg_right hy.le)
  set D := 2 * (C * (1 + A + 1) ^ p)
  have hD : 0 ≤ D := by positivity
  rcases lt_or_ge y δ with hlt | hge
  · calc |g (μ + y) - g (μ - y)| ≤ |K| * y := (hK hlt).trans
          (mul_le_mul_of_nonneg_right (le_abs_self K) hy.le)
      _ ≤ (|K| + D / δ) * y :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hy.le
      _ ≤ (|K| + D / δ) * y * (1 + y) ^ p := le_mul_of_one_le_right (by positivity) one
  · have plus := abs_comp_le h (μ := μ) (T := 1) hμ abs_one.le y
    have minus := abs_comp_le h (μ := μ) (T := -1) hμ (by rw [abs_neg, abs_one]) y
    rw [one_mul, abs_of_pos hy] at plus
    rw [neg_one_mul, ← sub_eq_add_neg, abs_of_pos hy] at minus
    have far : D ≤ D / δ * y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      exact mul_le_mul_of_nonneg_left hge hD
    calc |g (μ + y) - g (μ - y)| ≤ D * (1 + y) ^ p := by
          refine (abs_sub _ _).trans ((add_le_add plus minus).trans_eq ?_)
          ring
      _ ≤ (|K| + D / δ) * y * (1 + y) ^ p := by
          refine mul_le_mul_of_nonneg_right (far.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg K)) hy.le

/-- The common core of the two forms of Sommerfeld's expansion. -/
private theorem tendsto_sommerfeld_core (hg : IsCutoffGrowth g) {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated] {μ T : α → ℝ} {μ₀ g' K δ : ℝ} (hμ : Tendsto μ l (𝓝 μ₀))
    (hT : Tendsto T l (𝓝 0)) (hTpos : ∀ᶠ a in l, 0 < T a) (hδ : 0 < δ)
    (hK : ∀ᶠ a in l, ∀ y, 0 < y → y < δ → |g (μ a + y) - g (μ a - y)| ≤ K * y)
    (hlim : ∀ x, 0 < x → Tendsto (fun a => (g (μ a + T a * x) - g (μ a - T a * x)) / T a) l
      (𝓝 (2 * g' * x))) :
    Tendsto (fun a => (fermiIntegral g (μ a) (T a) - ∫ ε in Iic (μ a), g ε) / T a ^ 2) l
      (𝓝 (π ^ 2 / 6 * g')) := by
  obtain ⟨C, p, h⟩ := hg.growth
  have hC := growth_const_nonneg h
  set K' := |K| + 2 * (C * (1 + (|μ₀| + 1) + 1) ^ p) / δ with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have near : ∀ᶠ a in l, |μ a| ≤ |μ₀| + 1 ∧ 0 < T a ∧ T a ≤ 1 :=
    (hμ.abs.eventually (eventually_le_nhds (lt_add_one _))).and
      (hTpos.and (hT.eventually (eventually_le_nhds one_pos)))
  have value : ∫ x in Ioi (0 : ℝ), 2 * g' * x * fermi x = π ^ 2 / 6 * g' := by
    simp only [mul_assoc (2 * g')]
    rw [integral_const_mul, integral_mul_fermi]
    ring
  have rep : (fun a => ∫ x in Ioi (0 : ℝ),
        (g (μ a + T a * x) - g (μ a - T a * x)) / T a * fermi x)
      =ᶠ[l] fun a => (fermiIntegral g (μ a) (T a) - ∫ ε in Iic (μ a), g ε) / T a ^ 2 := by
    refine near.mono fun a ha => ?_
    have e : ∀ x, (g (μ a + T a * x) - g (μ a - T a * x)) / T a * fermi x
        = (T a)⁻¹ * ((g (μ a + T a * x) - g (μ a - T a * x)) * fermi x) := fun x => by ring
    have h0 := ha.2.1.ne'
    simp only [e]
    rw [integral_const_mul, fermiIntegral_sub_integral_Iic hg (μ a) ha.2.1]
    field_simp
  refine Tendsto.congr' rep (value ▸ ?_)
  have hm := hg.measurable
  have hf := continuous_fermi.measurable
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => K' * ((1 + |x|) ^ (p + 1) * exp (-|x|)))
    (Eventually.of_forall fun a => Measurable.aestronglyMeasurable (by fun_prop))
    ((near.and hK).mono fun a ha =>
      (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : 0 < x) => ?_))
    ((integrable_one_add_abs_pow_mul_exp _).const_mul _).integrableOn
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => (hlim x hx).mul_const _))
  obtain ⟨⟨hμa, hT0, hT1⟩, hKa⟩ := ha
  have hy : 0 < T a * x := mul_pos hT0 hx
  have bound := abs_oddDiff_le h hμa hδ hy (hKa _ hy)
  rw [← hK'] at bound
  have le : (1 + T a * x) ^ p ≤ (1 + x) ^ p :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) p
  have quotient : |(g (μ a + T a * x) - g (μ a - T a * x)) / T a| ≤ K' * x * (1 + x) ^ p := by
    rw [abs_div, abs_of_pos hT0, div_le_iff₀ hT0]
    refine bound.trans ((mul_le_mul_of_nonneg_left le (by positivity)).trans_eq ?_)
    ring
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (fermi_pos x), abs_of_pos hx]
  refine (mul_le_mul quotient (fermi_le_exp_neg x) (fermi_pos x).le (by positivity)).trans ?_
  have e : K' * x * (1 + x) ^ p * exp (-x) = K' * (x * ((1 + x) ^ p * exp (-x))) := by ring
  have e' : (1 + x) ^ (p + 1) * exp (-x) = (1 + x) * ((1 + x) ^ p * exp (-x)) := by ring
  rw [e, e']
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)) hK'0

/-- **Sommerfeld's expansion**: if `g` is differentiable at `μ`, then
`∫ g f = ∫_{-∞}^μ g + (π²/6) T² g'(μ) + o(T²)`. -/
theorem tendsto_sommerfeld (hg : IsCutoffGrowth g) {μ g' : ℝ} (hd : HasDerivAt g g' μ) :
    Tendsto (fun T => (fermiIntegral g μ T - ∫ ε in Iic μ, g ε) / T ^ 2) (𝓝[>] 0)
      (𝓝 (π ^ 2 / 6 * g')) := by
  obtain ⟨δ, hδ, near⟩ := Metric.eventually_nhds_iff.1
    ((hasDerivAt_iff_isLittleO_nhds_zero.1 hd).def one_pos)
  have linear : ∀ y, |y| < δ → |g (μ + y) - g μ - y * g'| ≤ |y| := by
    intro y hy
    have := near (y := y) (by rwa [dist_zero_right, norm_eq_abs])
    simpa only [norm_eq_abs, smul_eq_mul, one_mul] using this
  refine tendsto_sommerfeld_core (K := 2 * |g'| + 2) (δ := δ) hg tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) self_mem_nhdsWithin hδ
    (Eventually.of_forall fun _ y hy hyδ => ?_) fun x hx => ?_
  · have hy' : |y| = y := abs_of_pos hy
    have plus := linear y (hy'.symm ▸ hyδ)
    have minus := linear (-y) (by rwa [abs_neg, hy'])
    rw [← sub_eq_add_neg, neg_mul, sub_neg_eq_add, abs_neg, hy'] at minus
    rw [hy'] at plus
    have e : g (μ + y) - g (μ - y)
        = (g (μ + y) - g μ - y * g') - (g (μ - y) - g μ + y * g') + 2 * (y * g') := by ring
    have h3 : |2 * (y * g')| = 2 * |g'| * y := by
      rw [abs_mul, abs_mul, abs_two, hy']
      ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    linarith
  · have slope : ∀ c : ℝ, c ≠ 0 →
        Tendsto (fun T => (g (μ + c * T) - g μ) / T) (𝓝[>] 0) (𝓝 (c * g')) := by
      intro c hc
      have h : HasDerivAt (fun T => g (μ + c * T)) (c * g') 0 := by
        have inner : HasDerivAt (fun T => μ + c * T) c 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_mul c |>.const_add μ).congr_deriv (mul_one c)
        have outer : HasDerivAt g g' (μ + c * 0) := by rwa [mul_zero, add_zero]
        exact (outer.comp (0 : ℝ) inner).congr_deriv (mul_comm _ _)
      refine (h.tendsto_slope_zero_right).congr' (Eventually.of_forall fun T => ?_)
      simp only [zero_add, mul_zero, add_zero, smul_eq_mul, inv_mul_eq_div]
    have h := (slope x hx.ne').sub (slope (-x) (neg_ne_zero.2 hx.ne'))
    have e : x * g' - -x * g' = 2 * g' * x := by ring
    rw [e] at h
    refine h.congr' (Eventually.of_forall fun T => ?_)
    simp only [neg_mul, ← sub_eq_add_neg, mul_comm x]
    ring

/-- **Sommerfeld's expansion with a chemical potential that depends on the temperature**, if `g`
is strictly differentiable at its limit. -/
theorem tendsto_sommerfeld_strict (hg : IsCutoffGrowth g) {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated] {μ T : α → ℝ} {μ₀ g' : ℝ} (hμ : Tendsto μ l (𝓝 μ₀))
    (hT : Tendsto T l (𝓝 0)) (hTpos : ∀ᶠ a in l, 0 < T a) (hd : HasStrictDerivAt g g' μ₀) :
    Tendsto (fun a => (fermiIntegral g (μ a) (T a) - ∫ ε in Iic (μ a), g ε) / T a ^ 2) l
      (𝓝 (π ^ 2 / 6 * g')) := by
  have little := hd.isLittleO
  obtain ⟨δ, hδ, near⟩ := Metric.eventually_nhds_iff.1 (little.def one_pos)
  have linear : ∀ u v : ℝ, |u - μ₀| < δ → |v - μ₀| < δ →
      |g u - g v - (u - v) * g'| ≤ |u - v| := by
    intro u v hu hv
    have := near (y := (u, v)) (max_lt hu hv)
    simpa only [norm_eq_abs, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      one_mul] using this
  refine tendsto_sommerfeld_core (K := 2 * |g'| + 2) (δ := δ / 2) hg hμ hT hTpos (half_pos hδ)
    ?_ fun x hx => ?_
  · have close : ∀ᶠ a in l, |μ a - μ₀| < δ / 2 :=
      (Metric.tendsto_nhds.1 hμ _ (half_pos hδ)).mono fun a h => h
    refine close.mono fun a ha y hy hyδ => ?_
    have side : ∀ z : ℝ, |z| = y → |μ a + z - μ₀| < δ := by
      intro z hz
      rw [add_sub_right_comm]
      exact (abs_add_le _ _).trans_lt (by linarith)
    have h := linear (μ a + y) (μ a - y) (side y (abs_of_pos hy))
      (by rw [sub_eq_add_neg]; exact side (-y) (by rw [abs_neg, abs_of_pos hy]))
    have e : μ a + y - (μ a - y) = 2 * y := by ring
    rw [e, abs_of_pos (by positivity : 0 < 2 * y)] at h
    have h3 : |2 * y * g'| = 2 * |g'| * y := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * y)]
      ring
    have t := abs_sub_abs_le_abs_sub (g (μ a + y) - g (μ a - y)) (2 * y * g')
    linarith
  · have pair : Tendsto (fun a => (μ a + T a * x, μ a - T a * x)) l (𝓝 (μ₀, μ₀)) := by
      have h1 := hμ.add (hT.mul_const x)
      have h2 := hμ.sub (hT.mul_const x)
      rw [zero_mul, add_zero] at h1
      rw [zero_mul, sub_zero] at h2
      exact h1.prodMk_nhds h2
    have small : (fun a => g (μ a + T a * x) - g (μ a - T a * x) - (2 * x * g') * T a)
        =o[l] T := by
      have h := little.comp_tendsto pair
      have big : (fun a => μ a + T a * x - (μ a - T a * x)) =O[l] T := by
        have e : (fun a => μ a + T a * x - (μ a - T a * x)) = fun a => (2 * x) * T a := by
          funext a
          ring
        rw [e]
        exact isBigO_const_mul_self _ _ _
      refine (h.trans_isBigO big).congr_left fun a => ?_
      simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring
    have lim := small.tendsto_div_nhds_zero.add_const (2 * x * g')
    rw [zero_add] at lim
    have e : 2 * x * g' = 2 * g' * x := by ring
    rw [e] at lim
    refine lim.congr' (hTpos.mono fun a ha => ?_)
    have h0 := ha.ne'
    field_simp
    ring

theorem IsCutoffGrowth.integrableOn_Iic (hg : IsCutoffGrowth g) (μ : ℝ) :
    IntegrableOn g (Iic μ) := by
  obtain ⟨C, p, h⟩ := hg.growth
  obtain ⟨b, hb⟩ := hg.cutoff
  have hC := growth_const_nonneg h
  have bounded : IntegrableOn g (Icc b μ) := by
    refine IntegrableOn.of_bound measure_Icc_lt_top hg.measurable.aestronglyMeasurable
      (C * (1 + max |b| |μ|) ^ p)
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx => ?_))
    refine (h x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ p) hC)
    exact add_le_add le_rfl (abs_le_max_abs_abs hx.1 hx.2)
  exact bounded.of_forall_sdiff_eq_zero measurableSet_Iic fun x hx =>
    hb x (lt_of_not_ge fun h => hx.2 ⟨h, hx.1⟩)

/-- The integral `∫_{-∞}^μ g` as an integral from a point below the support. -/
theorem IsCutoffGrowth.integral_Iic_sub (hg : IsCutoffGrowth g) (μ ν : ℝ) :
    (∫ ε in Iic ν, g ε) - ∫ ε in Iic μ, g ε = ∫ ε in μ..ν, g ε :=
  intervalIntegral.integral_Iic_sub_Iic (hg.integrableOn_Iic μ) (hg.integrableOn_Iic ν)

theorem IsCutoffGrowth.intervalIntegrable (hg : IsCutoffGrowth g) (μ ν : ℝ) :
    IntervalIntegrable g volume μ ν :=
  ⟨(hg.integrableOn_Iic ν).mono_set Ioc_subset_Iic_self,
    (hg.integrableOn_Iic μ).mono_set Ioc_subset_Iic_self⟩

theorem IsCutoffGrowth.continuous_integral_Iic (hg : IsCutoffGrowth g) :
    Continuous fun μ => ∫ ε in Iic μ, g ε := by
  have e : (fun μ => ∫ ε in Iic μ, g ε)
      = fun μ => (∫ ε in Iic 0, g ε) + ∫ ε in (0 : ℝ)..μ, g ε := by
    funext μ
    rw [← hg.integral_Iic_sub 0 μ]
    ring
  rw [e]
  exact continuous_const.add (intervalIntegral.continuous_primitive hg.intervalIntegrable 0)

/-- **The limit of zero temperature**: `∫ g f → ∫_{-∞}^μ g`, also if `μ` depends on `T`. -/
theorem tendsto_fermiIntegral (hg : IsCutoffGrowth g) {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated] {μ T : α → ℝ} {μ₀ : ℝ} (hμ : Tendsto μ l (𝓝 μ₀))
    (hT : Tendsto T l (𝓝 0)) (hTpos : ∀ᶠ a in l, 0 < T a) :
    Tendsto (fun a => fermiIntegral g (μ a) (T a)) l (𝓝 (∫ ε in Iic μ₀, g ε)) := by
  obtain ⟨C, p, h⟩ := hg.growth
  have hC := growth_const_nonneg h
  set D := C * (1 + (|μ₀| + 1) + 1) ^ p with hD
  have near : ∀ᶠ a in l, |μ a| ≤ |μ₀| + 1 ∧ 0 < T a ∧ T a ≤ 1 :=
    (hμ.abs.eventually (eventually_le_nhds (lt_add_one _))).and
      (hTpos.and (hT.eventually (eventually_le_nhds one_pos)))
  have rest : Tendsto (fun a => fermiIntegral g (μ a) (T a) - ∫ ε in Iic (μ a), g ε) l (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun a => T a * ∫ x, 2 * D * ((1 + |x|) ^ p * exp (-|x|)))
      (near.mono fun a ha => ?_) (by simpa using hT.mul_const _)
    obtain ⟨hμa, hT0, hT1⟩ := ha
    rw [fermiIntegral_sub_integral_Iic hg (μ a) hT0, norm_mul, norm_eq_abs, abs_of_pos hT0]
    refine mul_le_mul_of_nonneg_left ?_ hT0.le
    have integrable := (integrable_one_add_abs_pow_mul_exp p).const_mul (2 * D)
    refine (norm_integral_le_of_norm_le integrable.integrableOn
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : 0 < x) => ?_))).trans
      (setIntegral_le_integral integrable (ae_of_all _ fun x => by positivity))
    have plus := abs_comp_le h hμa (T := T a) (B := 1) (by rwa [abs_of_pos hT0]) x
    have minus := abs_comp_le h hμa (T := -T a) (B := 1)
      (by rwa [abs_neg, abs_of_pos hT0]) x
    rw [neg_mul, ← sub_eq_add_neg] at minus
    have decay : fermi x ≤ exp (-|x|) := by
      rw [abs_of_pos hx]
      exact fermi_le_exp_neg x
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (fermi_pos x), ← mul_assoc]
    refine mul_le_mul ((abs_sub _ _).trans ((add_le_add plus minus).trans_eq ?_)) decay
      (fermi_pos x).le (by positivity)
    rw [← hD]
    ring
  have h := rest.add ((hg.continuous_integral_Iic.tendsto μ₀).comp hμ)
  rw [zero_add] at h
  exact h.congr fun a => by simp only [Function.comp_apply, sub_add_cancel]

/-- If `F a` is continuous and `F a (μ₀ - δ) < n < F a (μ₀ + δ)` eventually for every `δ > 0`,
then `F a (μ a) = n` has solutions `μ a` that tend to `μ₀`. -/
theorem exists_tendsto_solution {α : Type*} {l : Filter α} {F : α → ℝ → ℝ} {μ₀ n : ℝ}
    (hF : ∀ᶠ a in l, Continuous (F a))
    (hb : ∀ δ > 0, ∀ᶠ a in l, F a (μ₀ - δ) < n ∧ n < F a (μ₀ + δ)) :
    ∃ μ : α → ℝ, Tendsto μ l (𝓝 μ₀) ∧ ∀ᶠ a in l, F a (μ a) = n := by
  have closest : ∀ a, ∃ m, (Continuous (F a) → (∃ m', F a m' = n) →
      F a m = n ∧ ∀ m', F a m' = n → dist μ₀ m ≤ dist μ₀ m') := by
    intro a
    by_cases h : Continuous (F a) ∧ ∃ m', F a m' = n
    · have closed : IsClosed {m | F a m = n} := isClosed_eq h.1 continuous_const
      obtain ⟨m, hm, hd⟩ := closed.exists_infDist_eq_dist h.2 μ₀
      exact ⟨m, fun _ _ => ⟨hm, fun m' hm' => hd ▸ Metric.infDist_le_dist_of_mem hm'⟩⟩
    · exact ⟨μ₀, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose μ hμ using closest
  have found : ∀ δ > 0, ∀ᶠ a in l, F a (μ a) = n ∧ dist μ₀ (μ a) ≤ δ := by
    intro δ hδ
    refine (hF.and (hb δ hδ)).mono fun a ha => ?_
    obtain ⟨cont, low, high⟩ := ha
    obtain ⟨m, hm, hFm⟩ := intermediate_value_Icc (by linarith) cont.continuousOn
      ⟨low.le, high.le⟩
    obtain ⟨eq, best⟩ := hμ a cont ⟨m, hFm⟩
    refine ⟨eq, (best m hFm).trans ?_⟩
    rw [dist_eq]
    exact abs_le.2 ⟨by linarith [hm.2], by linarith [hm.1]⟩
  refine ⟨μ, Metric.tendsto_nhds.2 fun ε hε => ?_, (found 1 one_pos).mono fun a h => h.1⟩
  refine (found (ε / 2) (half_pos hε)).mono fun a h => ?_
  rw [dist_comm]
  exact h.2.trans_lt (half_lt_self hε)

end PhysicsMath.Mathematics

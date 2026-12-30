module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Group.Convolution
public import PhysicsMath.Mathematics.KaramataTauberian
public import PhysicsMath.Mathematics.StieltjesIntegral
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.TrapDistribution

/-!
# The trap model with infinitely many traps: a renewal process

With infinitely many traps every trap that the system visits is new. The system starts at the time
`0` in a new trap (as after a quench from a very high temperature). The `n`-th trap that it visits
has `v_n = τ₀/τ` with the law `trapMeasure μ`, and the system stays there for the time
`h_n = τ₀ y_n / v_n`, where `y_n` is exponential with the mean `1`; all these are independent. The
jumps happen at the times `S_n = h_0 + ⋯ + h_{n-1}`. The probability that no jump happens in
`(t_w, t_w + t]` is

`Π(t_w, t) = ∫_{[0,t_w]} S(t_w + t - x) U(dx)`,

with the survival function `S` and the renewal measure `U = ∑_{n ≥ 0} law(S_n)`, whose Laplace
transform is `1/(1 - ψ(s))`, `ψ` the Laplace transform of the law of `h_n`.

## Physical assumptions (inputs that describe the system)
Those of `TrapDistribution`, and every trap visited is new. Time is real; the model is the limit of
`M → ∞` traps of the system of `FiniteSystem.lean` (this limit is not derived here).

## Main definitions
- `walkLaw μ`, `waitTime`, `jumpTime`: the sample paths
- `noJump`, `persistence μ τ₀ t_w t` = `Π(t_w, t)`
- `renewalMeasure μ τ₀` = `U`
- `oneSubLaplace μ τ₀ s` = `1 - ψ(s)`

## Main results
- `walkLaw_stayEvent`: the renewal formula, also for the depth of the trap that is occupied
- `persistence_eq_integral`: `Π(t_w, t) = ∫_{[0,t_w]} S(t_w + t - x) U(dx)`
- `integral_exp_renewalMeasure`: `∫ e^{-sx} U(dx) = 1/(1 - ψ(s))`
- `tendsto_oneSubLaplace_div_rpow`: `(1 - ψ(s))/(sτ₀)^μ → πμ/sin(πμ)` for `μ < 1`
- `tendsto_oneSubLaplace_div`: `(1 - ψ(s))/s → ⟨τ⟩` for `μ > 1`

## References
- J. P. Bouchaud, *Weak ergodicity breaking and aging in disordered systems*, J. Phys. I France
  **2**, 1705 (1992)
- E. W. Montroll, G. H. Weiss, *Random Walks on Lattices. II*, J. Math. Phys. **6**, 167 (1965)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

open Mathematics

variable {μ τ₀ s t tw : ℝ}

/-! ### Sample paths -/

/-- The law of one visit: `v = τ₀/τ` of the new trap and an independent exponential variable. -/
noncomputable def stepLaw (μ : ℝ) : Measure (ℝ × ℝ) := (trapMeasure μ).prod (expMeasure 1)

/-- The law of the sequence of visits: all are independent. -/
noncomputable def walkLaw (μ : ℝ) : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi fun _ => stepLaw μ

/-- The time `τ₀ y / v` of one visit. -/
noncomputable def stayTime (τ₀ : ℝ) (z : ℝ × ℝ) : ℝ := τ₀ * z.2 / z.1

/-- The time `h_n` spent in the `n`-th trap. -/
noncomputable def waitTime (τ₀ : ℝ) (n : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ := stayTime τ₀ (ω n)

/-- The time `S_n = h_0 + ⋯ + h_{n-1}` of the `n`-th jump. -/
noncomputable def jumpTime (τ₀ : ℝ) (n : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, waitTime τ₀ k ω

@[fun_prop]
theorem measurable_stayTime (τ₀ : ℝ) : Measurable (stayTime τ₀) := by
  unfold stayTime
  fun_prop

@[fun_prop]
theorem measurable_jumpTime (τ₀ : ℝ) (n : ℕ) : Measurable (jumpTime τ₀ n) := by
  unfold jumpTime waitTime
  fun_prop

theorem jumpTime_succ (τ₀ : ℝ) (n : ℕ) (ω : ℕ → ℝ × ℝ) :
    jumpTime τ₀ (n + 1) ω = jumpTime τ₀ n ω + stayTime τ₀ (ω n) := by
  rw [jumpTime, Finset.sum_range_succ]
  rfl

theorem isProbabilityMeasure_expMeasure_one : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

theorem isProbabilityMeasure_stepLaw (hμ : 0 < μ) : IsProbabilityMeasure (stepLaw μ) := by
  have := isProbabilityMeasure_trapMeasure hμ
  have := isProbabilityMeasure_expMeasure_one
  unfold stepLaw
  infer_instance

theorem isProbabilityMeasure_walkLaw (hμ : 0 < μ) : IsProbabilityMeasure (walkLaw μ) := by
  have := isProbabilityMeasure_stepLaw hμ
  unfold walkLaw
  infer_instance

/-- Integrals over the exponential distribution of mean `1`. -/
theorem lintegral_expMeasure_one (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y ∂expMeasure 1 = ∫⁻ y in Ioi 0, ENNReal.ofReal (exp (-y)) * f y := by
  have hm : Measurable (exponentialPDF 1) :=
    (measurable_exponentialPDFReal 1).ennreal_ofReal
  have h : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  rw [h, lintegral_withDensity_eq_lintegral_mul _ hm hf, ← setLIntegral_congr Ioi_ae_eq_Ici.symm,
    ← lintegral_indicator measurableSet_Ici]
  refine lintegral_congr fun y => ?_
  by_cases hy : 0 ≤ y
  · rw [indicator_of_mem (mem_Ici.mpr hy), Pi.mul_apply, exponentialPDF_of_nonneg hy, one_mul,
      one_mul]
  · rw [indicator_of_notMem (notMem_Ici.mpr (not_le.mp hy)), Pi.mul_apply,
      exponentialPDF_of_neg (not_le.mp hy), zero_mul]

/-- The exponential variable exceeds `a ≥ 0` with probability `e^{-a}`. -/
theorem expMeasure_one_Ioi {a : ℝ} (ha : 0 ≤ a) :
    expMeasure 1 (Ioi a) = ENNReal.ofReal (exp (-a)) := by
  have := isProbabilityMeasure_expMeasure_one
  have h : expMeasure 1 (Iic a) = ENNReal.ofReal (1 - exp (-a)) := by
    rw [← ofReal_cdf, cdf_expMeasure_eq one_pos, ite_eq_left ha, one_mul]
  have h1 : exp (-a) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, h, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (sub_nonneg.mpr h1), sub_sub_cancel]

/-- Almost surely the trap has `v ∈ (0, 1]` and the time spent there is positive. -/
theorem ae_stepLaw (μ : ℝ) : ∀ᵐ z ∂stepLaw μ, z.1 ∈ Ioc (0 : ℝ) 1 ∧ 0 < z.2 := by
  have := isProbabilityMeasure_expMeasure_one
  have h : ∀ᵐ y ∂expMeasure 1, 0 < y := by
    have h0 : expMeasure 1 (Iic 0) = 0 := by
      rw [← ofReal_cdf, cdf_expMeasure_eq one_pos, ite_eq_left le_rfl]
      simp
    rw [ae_iff]
    simpa only [not_lt, Iic_def] using h0
  unfold stepLaw
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_trapMeasure_mem μ)).and
    (Measure.quasiMeasurePreserving_snd.ae h)

/-- Almost surely every visit takes a positive time. -/
theorem ae_walkLaw (hμ : 0 < μ) :
    ∀ᵐ ω ∂walkLaw μ, ∀ n, (ω n).1 ∈ Ioc (0 : ℝ) 1 ∧ 0 < (ω n).2 := by
  have := isProbabilityMeasure_stepLaw hμ
  refine ae_all_iff.mpr fun n => ?_
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => stepLaw μ) n).quasiMeasurePreserving.ae
    (ae_stepLaw μ)

/-- Almost surely the times of the jumps increase. -/
theorem ae_monotone_jumpTime (hμ : 0 < μ) (hτ₀ : 0 < τ₀) :
    ∀ᵐ ω ∂walkLaw μ, Monotone fun n => jumpTime τ₀ n ω := by
  filter_upwards [ae_walkLaw hμ] with ω hω
  refine monotone_nat_of_le_succ fun n => ?_
  rw [jumpTime_succ]
  refine le_add_of_nonneg_right ?_
  exact div_nonneg (mul_nonneg hτ₀.le (hω n).2.le) (hω n).1.1.le

/-! ### Independence -/

/-- The time of the `n`-th jump and the `n`-th visit are independent. -/
theorem map_jumpTime_prod (hμ : 0 < μ) (τ₀ : ℝ) (n : ℕ) :
    (walkLaw μ).map (fun ω => (jumpTime τ₀ n ω, ω n))
      = ((walkLaw μ).map (jumpTime τ₀ n)).prod (stepLaw μ) := by
  have := isProbabilityMeasure_stepLaw hμ
  have := isProbabilityMeasure_walkLaw hμ
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ × ℝ) => ω i) (walkLaw μ) :=
    iIndepFun_infinitePi (X := fun _ z => z) fun _ => measurable_id
  have h := hind.indepFun_finset (Finset.range n) {n} (by simp) fun i => measurable_pi_apply i
  have h' : IndepFun (jumpTime τ₀ n) (fun ω => ω n) (walkLaw μ) := by
    have h1 := h.comp
      (φ := fun x : Finset.range n → ℝ × ℝ => ∑ i, stayTime τ₀ (x i))
      (ψ := fun x : ({n} : Finset ℕ) → ℝ × ℝ => x ⟨n, Finset.mem_singleton_self n⟩)
      (by fun_prop)
      (measurable_pi_apply (X := fun _ : ({n} : Finset ℕ) => ℝ × ℝ)
        ⟨n, Finset.mem_singleton_self n⟩)
    refine h1.congr (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => rfl)
    exact Finset.sum_coe_sort (Finset.range n) fun i => stayTime τ₀ (ω i)
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_jumpTime τ₀ n).aemeasurable
    (measurable_pi_apply n).aemeasurable).mp h']
  congr 1
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => stepLaw μ) n).map_eq

/-- Probabilities of events of the `n`-th jump time and the `n`-th visit. -/
theorem walkLaw_jumpTime_mem (hμ : 0 < μ) (τ₀ : ℝ) (n : ℕ) {B : Set (ℝ × ℝ × ℝ)}
    (hB : MeasurableSet B) :
    walkLaw μ {ω | (jumpTime τ₀ n ω, ω n) ∈ B}
      = ∫⁻ x, stepLaw μ (Prod.mk x ⁻¹' B) ∂(walkLaw μ).map (jumpTime τ₀ n) := by
  have := isProbabilityMeasure_stepLaw hμ
  rw [← Measure.prod_apply hB, ← map_jumpTime_prod hμ, Measure.map_apply (by fun_prop) hB]
  rfl

/-! ### The renewal measure and its Laplace transform -/

/-- **The renewal measure** `U = ∑_{n ≥ 0} law(S_n)`: `U(A)` is the mean number of the times of
jumps (with the start) in `A`. -/
noncomputable def renewalMeasure (μ τ₀ : ℝ) : Measure ℝ :=
  Measure.sum fun n => (walkLaw μ).map (jumpTime τ₀ n)

theorem ae_renewalMeasure_nonneg (hμ : 0 < μ) (hτ₀ : 0 < τ₀) :
    ∀ᵐ x ∂renewalMeasure μ τ₀, 0 ≤ x := by
  unfold renewalMeasure
  rw [Measure.ae_sum_iff' (show MeasurableSet {x : ℝ | 0 ≤ x} from measurableSet_Ici)]
  intro n
  rw [ae_map_iff (by fun_prop) (show MeasurableSet {x : ℝ | 0 ≤ x} from measurableSet_Ici)]
  filter_upwards [ae_monotone_jumpTime hμ hτ₀] with ω hω
  refine le_trans ?_ (hω (Nat.zero_le n))
  simp [jumpTime]

/-- `1 - ψ(s)`, one minus the Laplace transform of the law of the time spent in a new trap:
`∫ s/(s + 1/τ) dP`. -/
noncomputable def oneSubLaplace (μ τ₀ s : ℝ) : ℝ := ∫ v, s / (s + v / τ₀) ∂trapMeasure μ

theorem integrable_div_add_trapMeasure (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (hs : 0 < s) :
    Integrable (fun v => s / (s + v / τ₀)) (trapMeasure μ) := by
  have := isProbabilityMeasure_trapMeasure hμ
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
  filter_upwards [ae_trapMeasure_mem μ] with v hv
  have h : 0 < v / τ₀ := div_pos hv.1 hτ₀
  rw [norm_of_nonneg (div_nonneg hs.le (by positivity)), div_le_one (by positivity)]
  exact le_add_of_nonneg_right h.le

theorem oneSubLaplace_pos (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (hs : 0 < s) :
    0 < oneSubLaplace μ τ₀ s := by
  have := isProbabilityMeasure_trapMeasure hμ
  have h : ∀ᵐ v ∂trapMeasure μ, s / (s + 1 / τ₀) ≤ s / (s + v / τ₀) := by
    filter_upwards [ae_trapMeasure_mem μ] with v hv
    have := hv.1
    have := hv.2
    gcongr
  refine lt_of_lt_of_le ?_ (integral_mono_ae (integrable_const _)
    (integrable_div_add_trapMeasure hμ hτ₀ hs) h)
  simp only [integral_const, probReal_univ, one_smul]
  positivity

/-- The Laplace transform of the time spent in a new trap is `1 - oneSubLaplace`. -/
theorem lintegral_exp_stayTime (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (hs : 0 < s) :
    ∫⁻ z, ENNReal.ofReal (exp (-(s * stayTime τ₀ z))) ∂stepLaw μ
      = ENNReal.ofReal (1 - oneSubLaplace μ τ₀ s) := by
  have := isProbabilityMeasure_trapMeasure hμ
  have := isProbabilityMeasure_expMeasure_one
  have hinner : ∀ v ∈ Ioc (0 : ℝ) 1,
      ∫⁻ y, ENNReal.ofReal (exp (-(s * stayTime τ₀ (v, y)))) ∂expMeasure 1
        = ENNReal.ofReal (1 - s / (s + v / τ₀)) := by
    intro v hv
    have hv0 := hv.1
    set b : ℝ := 1 + s * τ₀ / v with hb
    have hb0 : 0 < b := by positivity
    rw [lintegral_expMeasure_one _ (by unfold stayTime; fun_prop)]
    have h1 : ∀ y : ℝ, ENNReal.ofReal (exp (-y))
          * ENNReal.ofReal (exp (-(s * stayTime τ₀ (v, y))))
        = ENNReal.ofReal (exp (-b * y)) := fun y => by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      congr 2
      rw [hb, stayTime]
      ring
    have hint : IntegrableOn (fun y : ℝ => exp (-b * y)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb0) 0
    simp only [h1]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => (exp_pos _).le),
      integral_exp_mul_Ioi (neg_lt_zero.mpr hb0), mul_zero, exp_zero]
    congr 1
    have h2 : s + v / τ₀ ≠ 0 := (add_pos hs (div_pos hv0 hτ₀)).ne'
    have h3 : v + s * τ₀ ≠ 0 := (add_pos hv0 (mul_pos hs hτ₀)).ne'
    rw [neg_div_neg_eq, hb]
    field_simp
    ring
  unfold stepLaw
  rw [lintegral_prod _ (Measurable.aemeasurable (by unfold stayTime; fun_prop))]
  have h : ∀ᵐ v ∂trapMeasure μ,
      ∫⁻ y, ENNReal.ofReal (exp (-(s * stayTime τ₀ (v, y)))) ∂expMeasure 1
        = ENNReal.ofReal (1 - s / (s + v / τ₀)) := by
    filter_upwards [ae_trapMeasure_mem μ] with v hv using hinner v hv
  have hint := integrable_div_add_trapMeasure hμ hτ₀ hs
  rw [lintegral_congr_ae h, ← ofReal_integral_eq_lintegral_ofReal
    (f := fun v => 1 - s / (s + v / τ₀)) ((integrable_const 1).sub hint),
    integral_sub (integrable_const 1) hint, oneSubLaplace]
  · simp
  · filter_upwards [ae_trapMeasure_mem μ] with v hv
    have h1 : 0 < v / τ₀ := div_pos hv.1 hτ₀
    refine sub_nonneg.mpr ?_
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_right h1.le

/-- The Laplace transform of the law of `S_n` is the `n`-th power of that of one visit. -/
theorem lintegral_exp_jumpTime (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (hs : 0 < s) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (exp (-(s * jumpTime τ₀ n ω))) ∂walkLaw μ
      = ENNReal.ofReal (1 - oneSubLaplace μ τ₀ s) ^ n := by
  have := isProbabilityMeasure_stepLaw hμ
  have := isProbabilityMeasure_walkLaw hμ
  induction n with
  | zero => simp [jumpTime]
  | succ n ih =>
    set e : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (exp (-(s * x))) with he
    have hem : Measurable e := by rw [he]; fun_prop
    have h : ∀ ω, e (jumpTime τ₀ (n + 1) ω) = e (jumpTime τ₀ n ω) * e (stayTime τ₀ (ω n)) := by
      intro ω
      rw [he]
      dsimp only
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, jumpTime_succ, mul_add, neg_add]
    have hF : Measurable fun p : ℝ × ℝ × ℝ => e p.1 * e (stayTime τ₀ p.2) := by fun_prop
    change ∫⁻ ω, e (jumpTime τ₀ (n + 1) ω) ∂walkLaw μ = _
    rw [lintegral_congr h, ← lintegral_map (g := fun ω => (jumpTime τ₀ n ω, ω n)) hF
      (by fun_prop), map_jumpTime_prod hμ, lintegral_prod_mul (f := e) (g := fun z => e (stayTime τ₀ z))
      hem.aemeasurable (hem.comp (measurable_stayTime τ₀)).aemeasurable, lintegral_map hem (by fun_prop), ih, pow_succ]
    congr 1
    exact lintegral_exp_stayTime hμ hτ₀ hs

theorem oneSubLaplace_le_one (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (hs : 0 < s) :
    oneSubLaplace μ τ₀ s ≤ 1 := by
  have := isProbabilityMeasure_trapMeasure hμ
  refine (integral_mono_ae (integrable_div_add_trapMeasure hμ hτ₀ hs) (integrable_const 1)
    ?_).trans (by simp)
  filter_upwards [ae_trapMeasure_mem μ] with v hv
  have h : 0 < v / τ₀ := div_pos hv.1 hτ₀
  rw [div_le_one (by positivity)]
  exact le_add_of_nonneg_right h.le

/-- **The Laplace transform of the renewal measure** is `1/(1 - ψ(s))`. -/
theorem lintegral_exp_renewalMeasure (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (hs : 0 < s) :
    ∫⁻ x, ENNReal.ofReal (exp (-(s * x))) ∂renewalMeasure μ τ₀
      = ENNReal.ofReal (oneSubLaplace μ τ₀ s)⁻¹ := by
  have hφ := oneSubLaplace_pos hμ hτ₀ hs
  have hφ1 := oneSubLaplace_le_one hμ hτ₀ hs
  rw [renewalMeasure, lintegral_sum_measure]
  have h : ∀ n, ∫⁻ x, ENNReal.ofReal (exp (-(s * x))) ∂(walkLaw μ).map (jumpTime τ₀ n)
      = ENNReal.ofReal (1 - oneSubLaplace μ τ₀ s) ^ n := fun n => by
    rw [lintegral_map (by fun_prop) (by fun_prop), lintegral_exp_jumpTime hμ hτ₀ hs]
  rw [tsum_congr h, ENNReal.tsum_geometric, ENNReal.ofReal_inv_of_pos hφ, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hφ1), sub_sub_cancel]

theorem integrable_exp_renewalMeasure (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (hs : 0 < s) :
    Integrable (fun x => exp (-(s * x))) (renewalMeasure μ τ₀) := by
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (exp_pos _).le)).mpr ?_⟩
  rw [lintegral_exp_renewalMeasure hμ hτ₀ hs]
  exact ENNReal.ofReal_lt_top

/-- **The Laplace transform of the renewal measure** is `1/(1 - ψ(s))`. -/
theorem integral_exp_renewalMeasure (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (hs : 0 < s) :
    ∫ x, exp (-(s * x)) ∂renewalMeasure μ τ₀ = (oneSubLaplace μ τ₀ s)⁻¹ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (exp_pos _).le) (by fun_prop),
    lintegral_exp_renewalMeasure hμ hτ₀ hs,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (oneSubLaplace_pos hμ hτ₀ hs).le)]

/-- The renewal measure is finite on bounded intervals. -/
theorem renewalMeasure_Icc_lt_top (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (t : ℝ) :
    renewalMeasure μ τ₀ (Icc 0 t) < ∞ :=
  measure_Icc_lt_top_of_integrable_exp (fun _ hs => integrable_exp_renewalMeasure hμ hτ₀ hs) t

/-- **The system makes finitely many jumps in a finite time.** -/
theorem ae_exists_lt_jumpTime (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (t : ℝ) :
    ∀ᵐ ω ∂walkLaw μ, ∃ n, t < jumpTime τ₀ n ω := by
  have hfin := renewalMeasure_Icc_lt_top hμ hτ₀ t
  have hsum : ∑' n, walkLaw μ {ω | jumpTime τ₀ n ω ∈ Icc 0 t} ≠ ∞ := by
    rw [renewalMeasure, Measure.sum_apply _ measurableSet_Icc] at hfin
    refine ne_of_eq_of_ne (tsum_congr fun n => ?_) hfin.ne
    exact (Measure.map_apply (measurable_jumpTime τ₀ n) measurableSet_Icc).symm
  filter_upwards [ae_eventually_notMem hsum, ae_monotone_jumpTime hμ hτ₀] with ω hω hmono
  obtain ⟨n, hn⟩ := hω.exists
  refine ⟨n, lt_of_not_ge fun h => hn ⟨?_, h⟩⟩
  refine le_trans ?_ (hmono (Nat.zero_le n))
  simp [jumpTime]

/-! ### The probability to stay -/

/-- The event that no jump happens in `(t_w, t_w + t]`. -/
def noJump (τ₀ tw t : ℝ) : Set (ℕ → ℝ × ℝ) := {ω | ∀ n, jumpTime τ₀ (n + 1) ω ∉ Ioc tw (tw + t)}

/-- **The persistence** `Π(t_w, t)`: the probability that no jump happens in `(t_w, t_w + t]`. -/
noncomputable def persistence (μ τ₀ tw t : ℝ) : ℝ := (walkLaw μ).real (noJump τ₀ tw t)

/-- The event that the system is at the time `t_w` in a trap with `v ∈ A`, and stays there until
after `t_w + t`. -/
def stayEvent (τ₀ tw t : ℝ) (A : Set ℝ) : Set (ℕ → ℝ × ℝ) :=
  {ω | ∃ n, jumpTime τ₀ n ω ≤ tw ∧ tw + t < jumpTime τ₀ (n + 1) ω ∧ (ω n).1 ∈ A}

/-- The probability that a new trap has `v ∈ A` and is not left within the time `t`. -/
noncomputable def survivalOn (μ τ₀ : ℝ) (A : Set ℝ) (t : ℝ) : ℝ :=
  ∫ v in A, exp (-(v * t / τ₀)) ∂trapMeasure μ

theorem survivalOn_univ (μ τ₀ t : ℝ) : survivalOn μ τ₀ univ t = survival μ τ₀ t := by
  rw [survivalOn, survival, Measure.restrict_univ]

theorem survivalOn_nonneg (μ τ₀ : ℝ) (A : Set ℝ) (t : ℝ) : 0 ≤ survivalOn μ τ₀ A t :=
  integral_nonneg fun _ => (exp_pos _).le

theorem survivalOn_le_survival (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (ht : 0 ≤ t) (A : Set ℝ) :
    survivalOn μ τ₀ A t ≤ survival μ τ₀ t :=
  setIntegral_le_integral (integrable_exp_trapMeasure hμ hτ₀ ht)
    (ae_of_all _ fun _ => (exp_pos _).le)

private theorem stepLaw_stay (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (ht : 0 ≤ t) {A : Set ℝ}
    (hA : MeasurableSet A) :
    stepLaw μ {z | z.1 ∈ A ∧ t < stayTime τ₀ z} = ENNReal.ofReal (survivalOn μ τ₀ A t) := by
  have := isProbabilityMeasure_trapMeasure hμ
  have := isProbabilityMeasure_expMeasure_one
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 ∈ A ∧ t < stayTime τ₀ z} :=
    (measurable_fst hA).inter (measurableSet_lt measurable_const (measurable_stayTime τ₀))
  have h : ∀ᵐ v ∂trapMeasure μ,
      expMeasure 1 (Prod.mk v ⁻¹' {z : ℝ × ℝ | z.1 ∈ A ∧ t < stayTime τ₀ z})
        = A.indicator (fun v => ENNReal.ofReal (exp (-(v * t / τ₀)))) v := by
    filter_upwards [ae_trapMeasure_mem μ] with v hv
    by_cases hvA : v ∈ A
    · have h1 : Prod.mk v ⁻¹' {z : ℝ × ℝ | z.1 ∈ A ∧ t < stayTime τ₀ z} = Ioi (v * t / τ₀) := by
        ext y
        simp only [mem_preimage, mem_ofPred_eq, hvA, true_and, stayTime, mem_Ioi]
        rw [lt_div_iff₀ hv.1, div_lt_iff₀ hτ₀, mul_comm t, mul_comm y]
      have := hv.1
      rw [h1, indicator_of_mem hvA, expMeasure_one_Ioi (by positivity)]
    · have h1 : Prod.mk v ⁻¹' {z : ℝ × ℝ | z.1 ∈ A ∧ t < stayTime τ₀ z} = ∅ :=
        eq_empty_of_forall_notMem fun y hy => hvA hy.1
      rw [h1, measure_empty, indicator_of_notMem hvA]
  rw [stepLaw, Measure.prod_apply hm, lintegral_congr_ae h, lintegral_indicator hA, survivalOn,
    ofReal_integral_eq_lintegral_ofReal (integrable_exp_trapMeasure hμ hτ₀ ht).integrableOn
      (ae_of_all _ fun _ => (exp_pos _).le)]

theorem measurableSet_stayEvent (τ₀ tw t : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet (stayEvent τ₀ tw t A) := by
  have h : stayEvent τ₀ tw t A = ⋃ n, ({ω | jumpTime τ₀ n ω ≤ tw}
      ∩ ({ω | tw + t < jumpTime τ₀ (n + 1) ω} ∩ (fun ω => (ω n).1) ⁻¹' A)) := by
    ext ω
    rw [mem_iUnion]
    rfl
  rw [h]
  refine MeasurableSet.iUnion fun n => ?_
  refine (measurableSet_le (measurable_jumpTime τ₀ n) measurable_const).inter
    ((measurableSet_lt measurable_const (measurable_jumpTime τ₀ (n + 1))).inter ?_)
  exact (measurable_fst.comp (measurable_pi_apply n)) hA

/-- **The renewal formula**: the system is at `t_w` in a trap with `v ∈ A` and stays until after
`t_w + t` with probability `∫_{[0,t_w]} S_A(t_w + t - x) U(dx)`. -/
theorem walkLaw_stayEvent (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (ht : 0 ≤ t) {A : Set ℝ}
    (hA : MeasurableSet A) :
    walkLaw μ (stayEvent τ₀ tw t A)
      = ∫⁻ x in Icc 0 tw, ENNReal.ofReal (survivalOn μ τ₀ A (tw + t - x))
          ∂renewalMeasure μ τ₀ := by
  set E : ℕ → Set (ℕ → ℝ × ℝ) := fun n => {ω | jumpTime τ₀ n ω ≤ tw ∧
    tw + t < jumpTime τ₀ (n + 1) ω ∧ (ω n).1 ∈ A} with hE
  set B : Set (ℝ × ℝ × ℝ) := {p | p.1 ≤ tw ∧ p.2.1 ∈ A ∧ tw + t - p.1 < stayTime τ₀ p.2} with hB
  have hBm : MeasurableSet B := by
    have h1 : Measurable fun p : ℝ × ℝ × ℝ => p.1 := measurable_fst
    have h2 : Measurable fun p : ℝ × ℝ × ℝ => p.2 := measurable_snd
    have h3 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 ∈ A} := (measurable_fst.comp h2) hA
    exact (measurableSet_le h1 measurable_const).inter (h3.inter
      (measurableSet_lt (measurable_const.sub h1) ((measurable_stayTime τ₀).comp h2)))
  have hEB : ∀ n, E n = {ω | (jumpTime τ₀ n ω, ω n) ∈ B} := fun n => by
    ext ω
    simp only [hE, hB, mem_ofPred_eq, jumpTime_succ, sub_lt_iff_lt_add']
    tauto
  have hEm : ∀ n, MeasurableSet (E n) := fun n => by
    rw [hEB n]
    exact ((measurable_jumpTime τ₀ n).prodMk (measurable_pi_apply n)) hBm
  have hdisj : Pairwise (Function.onFun (AEDisjoint (walkLaw μ)) E) := by
    have key : ∀ m n, m < n → AEDisjoint (walkLaw μ) (E m) (E n) := fun m n hmn => by
      refine measure_mono_null (t := {ω | ¬Monotone fun n => jumpTime τ₀ n ω})
        (fun ω hω hmono => ?_) (ae_iff.mp (ae_monotone_jumpTime hμ hτ₀))
      have h1 : jumpTime τ₀ (m + 1) ω ≤ jumpTime τ₀ n ω := hmono (Nat.succ_le_of_lt hmn)
      exact absurd (hω.1.2.1.trans_le (h1.trans hω.2.1))
        (not_lt.mpr (le_add_of_nonneg_right ht))
    intro m n hne
    rcases lt_or_gt_of_ne hne with h | h
    exacts [key m n h, (key n m h).symm]
  have hUn : stayEvent τ₀ tw t A = ⋃ n, E n := by
    ext ω
    rw [mem_iUnion]
    rfl
  have hterm : ∀ n, walkLaw μ (E n) = ∫⁻ x in Iic tw,
      ENNReal.ofReal (survivalOn μ τ₀ A (tw + t - x)) ∂(walkLaw μ).map (jumpTime τ₀ n) := by
    intro n
    rw [hEB n, walkLaw_jumpTime_mem hμ τ₀ n hBm, ← lintegral_indicator measurableSet_Iic]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ≤ tw
    · rw [indicator_of_mem (mem_Iic.mpr hx)]
      have h1 : Prod.mk x ⁻¹' B = {z | z.1 ∈ A ∧ tw + t - x < stayTime τ₀ z} := by
        ext z
        simp only [hB, mem_preimage, mem_ofPred_eq, hx, true_and]
      rw [h1, stepLaw_stay hμ hτ₀ (by linarith) hA]
    · rw [indicator_of_notMem (mt mem_Iic.mp hx)]
      have h1 : Prod.mk x ⁻¹' B = ∅ := eq_empty_of_forall_notMem fun z hz => hx hz.1
      rw [h1, measure_empty]
  have hIic : (renewalMeasure μ τ₀).restrict (Icc 0 tw)
      = (renewalMeasure μ τ₀).restrict (Iic tw) := by
    refine Measure.restrict_congr_set (eventuallyEqSet_iff.mpr ?_)
    filter_upwards [ae_renewalMeasure_nonneg hμ hτ₀] with x hx
    exact and_iff_right hx
  rw [hUn, measure_iUnion₀ hdisj fun n => (hEm n).nullMeasurableSet, tsum_congr hterm, hIic,
    renewalMeasure, Measure.restrict_sum _ measurableSet_Iic, lintegral_sum_measure]

/-- Almost surely, no jump in `(t_w, t_w + t]` means that the trap occupied at `t_w` is not left. -/
theorem noJump_ae_eq_stayEvent (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (htw : 0 ≤ tw) :
    noJump τ₀ tw t =ᵐ[walkLaw μ] stayEvent τ₀ tw t univ := by
  refine eventuallyEqSet_iff.mpr ?_
  filter_upwards [ae_monotone_jumpTime hμ hτ₀, ae_exists_lt_jumpTime hμ hτ₀ tw]
    with ω hmono hex
  constructor
  · intro h
    classical
    have hex' : ∃ n, tw < jumpTime τ₀ (n + 1) ω := by
      obtain ⟨n, hn⟩ := hex
      exact ⟨n, hn.trans_le (hmono (Nat.le_succ n))⟩
    refine ⟨Nat.find hex', ?_, ?_, mem_univ _⟩
    · rcases Nat.eq_zero_or_pos (Nat.find hex') with h0 | h0
      · rw [h0]
        simpa [jumpTime] using htw
      · have h1 := Nat.find_min hex' (Nat.sub_lt h0 one_pos)
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0.ne'), not_lt] at h1
        exact h1
    · exact lt_of_not_ge fun hle => h _ ⟨Nat.find_spec hex', hle⟩
  · rintro ⟨n, h1, h2, -⟩ m ⟨h3, h4⟩
    rcases le_or_gt (m + 1) n with hmn | hmn
    · exact not_le.mpr h3 ((hmono hmn).trans h1)
    · exact not_le.mpr h2 ((hmono (Nat.succ_le_of_lt hmn)).trans h4)

/-- **The persistence as an integral over the renewal measure**:
`Π(t_w, t) = ∫_{[0,t_w]} S(t_w + t - x) U(dx)`. -/
theorem persistence_eq_integral (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (htw : 0 ≤ tw) (ht : 0 ≤ t) :
    persistence μ τ₀ tw t
      = ∫ x in Icc 0 tw, survival μ τ₀ (tw + t - x) ∂renewalMeasure μ τ₀ := by
  rw [persistence, measureReal_def, measure_congr (noJump_ae_eq_stayEvent hμ hτ₀ htw),
    walkLaw_stayEvent hμ hτ₀ ht MeasurableSet.univ,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => survival_nonneg _ _ _)
      ((measurable_survival hμ τ₀).comp (by fun_prop)).aestronglyMeasurable]
  simp only [survivalOn_univ]

/-! ### The Laplace transform at small `s` -/

/-- `1 - ψ(s) = μ (sτ₀)^μ ∫₀^{1/(sτ₀)} w^{μ-1}/(1+w) dw`. -/
private theorem oneSubLaplace_eq (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (hs : 0 < s) :
    oneSubLaplace μ τ₀ s
      = μ * (s * τ₀) ^ μ * ∫ w in (0 : ℝ)..(s * τ₀)⁻¹, w ^ (μ - 1) / (1 + w) := by
  set a := s * τ₀ with ha
  have ha0 : 0 < a := mul_pos hs hτ₀
  have hsub := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun w : ℝ => w ^ (μ - 1) / (1 + w)) (inv_ne_zero ha0.ne')
  rw [mul_zero, mul_one, smul_eq_mul, inv_inv] at hsub
  have hpow : a ^ μ * a = a ^ (μ + 1) := by rw [rpow_add ha0, rpow_one]
  have h : ∫ w in (0 : ℝ)..a⁻¹, w ^ (μ - 1) / (1 + w)
      = a⁻¹ * ∫ v in (0 : ℝ)..1, (a⁻¹ * v) ^ (μ - 1) / (1 + a⁻¹ * v) := by
    rw [hsub, inv_mul_cancel_left₀ ha0.ne']
  rw [h, oneSubLaplace, integral_trapMeasure hμ.le, intervalIntegral.integral_of_le zero_le_one,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
  have hv0 : 0 < v := hv.1
  have h1 : (a⁻¹ * v) ^ (μ - 1) = v ^ (μ - 1) * a / a ^ μ := by
    rw [mul_rpow (inv_nonneg.mpr ha0.le) hv0.le, inv_rpow ha0.le, rpow_sub_one ha0.ne',
      inv_div]
    ring
  have h2 : s / (s + v / τ₀) = a / (a + v) := by
    have h3 : s + v / τ₀ ≠ 0 := (add_pos hs (div_pos hv0 hτ₀)).ne'
    have h4 : s * τ₀ + v ≠ 0 := (add_pos (mul_pos hs hτ₀) hv0).ne'
    rw [ha]
    field_simp
  have h5 := (rpow_pos_of_pos ha0 μ).ne'
  have h6 : a + v ≠ 0 := (add_pos ha0 hv0).ne'
  rw [h1, h2]
  field_simp

/-- **The Laplace transform at small `s` below the glass transition**:
`(1 - ψ(s))/(sτ₀)^μ → πμ/sin(πμ)`. -/
theorem tendsto_oneSubLaplace_div_rpow (hμ : 0 < μ) (hμ1 : μ < 1) (hτ₀ : 0 < τ₀) :
    Tendsto (fun s => oneSubLaplace μ τ₀ s / (s * τ₀) ^ μ) (𝓝[>] 0)
      (𝓝 (π * μ / sin (π * μ))) := by
  obtain ⟨hint, hval⟩ := integrableOn_and_integral_rpow_div_one_add hμ hμ1
  have hlim : Tendsto (fun s : ℝ => (s * τ₀)⁻¹) (𝓝[>] 0) atTop := by
    have h : Tendsto (fun s : ℝ => τ₀⁻¹ * s⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.mpr hτ₀)
    exact h.congr fun s => by rw [mul_inv, mul_comm]
  have h := (intervalIntegral_tendsto_integral_Ioi 0 hint hlim).const_mul μ
  rw [hval] at h
  rw [show π * μ / sin (π * μ) = μ * (π / sin (π * μ)) by ring]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have h0 := (rpow_pos_of_pos (mul_pos hs hτ₀) μ).ne'
  rw [oneSubLaplace_eq hμ hτ₀ hs]
  field_simp

/-- **The Laplace transform at small `s` above the glass transition**:
`(1 - ψ(s))/s → ⟨τ⟩`. -/
theorem tendsto_oneSubLaplace_div (hμ : 1 < μ) (hτ₀ : 0 < τ₀) :
    Tendsto (fun s => oneSubLaplace μ τ₀ s / s) (𝓝[>] 0) (𝓝 (meanWait μ τ₀)) := by
  have hμ0 : 0 < μ := zero_lt_one.trans hμ
  have hnn : 0 ≤ᵐ[trapMeasure μ] fun v => τ₀ / v := by
    filter_upwards [ae_trapMeasure_mem μ] with v hv using div_nonneg hτ₀.le hv.1.le
  have hm : AEStronglyMeasurable (fun v : ℝ => τ₀ / v) (trapMeasure μ) :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have hl := lintegral_div_trapMeasure hμ0 hτ₀
  rw [ite_eq_left hμ] at hl
  have hint : Integrable (fun v => τ₀ / v) (trapMeasure μ) :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal hnn).mpr (hl ▸ ENNReal.ofReal_lt_top)⟩
  have hval : ∫ v, τ₀ / v ∂trapMeasure μ = meanWait μ τ₀ := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hm, hl,
      ENNReal.toReal_ofReal (meanWait_pos hμ hτ₀).le]
  rw [← hval]
  have h : Tendsto (fun s => ∫ v, (s + v / τ₀)⁻¹ ∂trapMeasure μ) (𝓝[>] 0)
      (𝓝 (∫ v, τ₀ / v ∂trapMeasure μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun s => Measurable.aestronglyMeasurable (by fun_prop)) ?_ hint ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      filter_upwards [ae_trapMeasure_mem μ] with v hv
      have h1 : 0 < v / τ₀ := div_pos hv.1 hτ₀
      rw [norm_of_nonneg (inv_nonneg.mpr (add_pos hs h1).le), ← inv_div v τ₀]
      exact inv_anti₀ h1 (le_add_of_nonneg_left hs.le)
    · filter_upwards [ae_trapMeasure_mem μ] with v hv
      have h1 : 0 < v / τ₀ := div_pos hv.1 hτ₀
      have h2 : Tendsto (fun s : ℝ => (s + v / τ₀)⁻¹) (𝓝 0) (𝓝 (0 + v / τ₀)⁻¹) :=
        (tendsto_id.add_const _).inv₀ (by rw [zero_add]; exact h1.ne')
      rw [zero_add, inv_div] at h2
      exact h2.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [oneSubLaplace, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [div_right_comm, div_self hs.ne', one_div]

end PhysicsMath.StatisticalMechanics.GlassyDynamics

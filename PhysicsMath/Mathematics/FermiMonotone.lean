module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.Sommerfeld

/-!
# The Fermi integral of a nonnegative function, and Boltzmann's approximation to it

For a nonnegative `g ≠ 0` of polynomial growth that vanishes below a point, the integral
`∫ g(ε) f((ε - μ)/T) dε` increases strictly with `μ`, from `0` to `∫ g`, which may be infinite.
Since `f(x) ≤ e^{-x}`, it lies below `∫ g(ε) e^{-(ε - μ)/T} dε`. Pure analysis; no physical
assumption is used.

## Main definitions
- `boltzmannIntegral g μ T`: `∫ g(ε) e^{-(ε - μ)/T} dε`

## Main results
- `strictMono_fermiIntegral`, `continuous_fermiIntegral`
- `tendsto_fermiIntegral_atBot`, `tendsto_fermiIntegral_atTop_of_integrable`,
  `tendsto_fermiIntegral_atTop_of_not_integrable`
- `fermiIntegral_le_boltzmannIntegral`, `boltzmannIntegral_sub_fermiIntegral_le`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real MeasureTheory Set Filter
open scoped Topology

theorem strictAnti_fermi : StrictAnti fermi := fun x y h =>
  inv_strictAnti₀ (by positivity) (by gcongr)

/-- `e^{-x} - f(x) = e^{-x} f(x)`. -/
theorem exp_neg_sub_fermi (x : ℝ) : exp (-x) - fermi x = exp (-x) * fermi x := by
  have h : exp x + 1 ≠ 0 := by positivity
  rw [fermi, exp_neg]
  field_simp
  ring

/-- The Fermi function is below `1`. -/
theorem fermi_lt_one (x : ℝ) : fermi x < 1 :=
  inv_lt_one_of_one_lt₀ (lt_add_of_pos_left _ (exp_pos x))

/-- `f(x) (1 - f(y)) = e^{y - x} f(y) (1 - f(x))`. -/
theorem fermi_mul_one_sub_eq_exp_mul (x y : ℝ) :
    fermi x * (1 - fermi y) = exp (y - x) * (fermi y * (1 - fermi x)) := by
  have h1 : exp x + 1 ≠ 0 := by positivity
  have h2 : exp y + 1 ≠ 0 := by positivity
  unfold fermi
  rw [exp_sub]
  field_simp
  ring

/-- `∫ g(ε) e^{-(ε - μ)/T} dε`. -/
noncomputable def boltzmannIntegral (g : ℝ → ℝ) (μ T : ℝ) : ℝ :=
  ∫ ε, g ε * exp (-((ε - μ) / T))

variable {g : ℝ → ℝ} {μ T : ℝ}

theorem continuous_fermiIntegral (hg : IsCutoffGrowth g) (hT : 0 < T) :
    Continuous fun μ => fermiIntegral g μ T :=
  continuous_iff_continuousAt.2 fun μ =>
    (hasDerivAt_fermiIntegral_chemicalPotential hg μ hT).continuousAt

theorem fermiIntegral_nonneg (h0 : ∀ ε, 0 ≤ g ε) (μ T : ℝ) : 0 ≤ fermiIntegral g μ T :=
  integral_nonneg fun _ => mul_nonneg (h0 _) (fermi_pos _).le

theorem strictMono_fermiIntegral (hg : IsCutoffGrowth g) (h0 : ∀ ε, 0 ≤ g ε)
    (hne : ¬g =ᵐ[volume] 0) (hT : 0 < T) : StrictMono fun μ => fermiIntegral g μ T := by
  intro μ ν h
  have hf : ∀ ε, fermi ((ε - μ) / T) < fermi ((ε - ν) / T) := fun ε =>
    strictAnti_fermi (by gcongr)
  have nonneg : 0 ≤ fun ε => g ε * fermi ((ε - ν) / T) - g ε * fermi ((ε - μ) / T) := fun ε => by
    simp only [Pi.zero_apply, ← mul_sub]
    exact mul_nonneg (h0 ε) (sub_nonneg.2 (hf ε).le)
  have int := (integrable_fermiIntegral hg ν hT).sub (integrable_fermiIntegral hg μ hT)
  have pos : 0 < ∫ ε, (g ε * fermi ((ε - ν) / T) - g ε * fermi ((ε - μ) / T)) := by
    refine (integral_pos_iff_support_of_nonneg nonneg int).2 ?_
    have e : Function.support (fun ε => g ε * fermi ((ε - ν) / T) - g ε * fermi ((ε - μ) / T))
        = Function.support g := by
      ext ε
      simp only [Function.mem_support, ← mul_sub, ne_eq, mul_eq_zero,
        (sub_pos.2 (hf ε)).ne', or_false]
    rw [e, pos_iff_ne_zero]
    exact fun h => hne (ae_iff.2 h)
  rw [integral_sub (integrable_fermiIntegral hg ν hT) (integrable_fermiIntegral hg μ hT)] at pos
  exact sub_pos.1 pos

theorem fermiIntegral_pos (hg : IsCutoffGrowth g) (h0 : ∀ ε, 0 ≤ g ε)
    (hne : ¬g =ᵐ[volume] 0) (μ : ℝ) (hT : 0 < T) : 0 < fermiIntegral g μ T :=
  (fermiIntegral_nonneg h0 (μ - 1) T).trans_lt
    (strictMono_fermiIntegral hg h0 hne hT (sub_one_lt μ))

private theorem aestronglyMeasurable_mul_fermi (hg : IsCutoffGrowth g) (μ T : ℝ) :
    AEStronglyMeasurable (fun ε => g ε * fermi ((ε - μ) / T)) := by
  have := continuous_fermi.measurable
  have := hg.measurable
  exact (by fun_prop : Measurable fun ε => g ε * fermi ((ε - μ) / T)).aestronglyMeasurable

/-- **For `μ → -∞` the integral vanishes.** -/
theorem tendsto_fermiIntegral_atBot (hg : IsCutoffGrowth g) (h0 : ∀ ε, 0 ≤ g ε) (hT : 0 < T) :
    Tendsto (fun μ => fermiIntegral g μ T) atBot (𝓝 0) := by
  have h : Tendsto (fun μ => ∫ ε, g ε * fermi ((ε - μ) / T)) atBot (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ε => g ε * fermi ((ε - 0) / T))
      (Eventually.of_forall fun μ => aestronglyMeasurable_mul_fermi hg μ T)
      ((eventually_le_atBot 0).mono fun μ hμ => ae_of_all _ fun ε => ?_)
      (integrable_fermiIntegral hg 0 hT) (ae_of_all _ fun ε => ?_)
    · rw [norm_of_nonneg (mul_nonneg (h0 _) (fermi_pos _).le)]
      exact mul_le_mul_of_nonneg_left (strictAnti_fermi.antitone (by gcongr)) (h0 _)
    · have f : Tendsto fermi atTop (𝓝 0) :=
        squeeze_zero (fun x => (fermi_pos x).le) fermi_le_exp_neg tendsto_exp_neg_atTop_nhds_zero
      have arg : Tendsto (fun μ => (ε - μ) / T) atBot atTop := by
        simp only [sub_eq_add_neg]
        exact (tendsto_atTop_add_const_left _ _ tendsto_neg_atBot_atTop).atTop_div_const hT
      simpa using (f.comp arg).const_mul (g ε)
  rwa [integral_zero] at h

private theorem tendsto_fermi_sub_atTop (ε : ℝ) (hT : 0 < T) :
    Tendsto (fun μ => fermi ((ε - μ) / T)) atTop (𝓝 1) := by
  have f : Tendsto fermi atBot (𝓝 1) := by
    have h : Tendsto (fun x => (exp x + 1)⁻¹) atBot (𝓝 (0 + 1 : ℝ)⁻¹) :=
      (tendsto_exp_atBot.add_const 1).inv₀ (by norm_num)
    rw [zero_add, inv_one] at h
    exact h
  have arg : Tendsto (fun μ => (ε - μ) / T) atTop atBot := by
    simp only [sub_eq_add_neg]
    exact (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot).atBot_div_const hT
  exact f.comp arg

/-- **For `μ → ∞` all states are filled**, if there are finitely many. -/
theorem tendsto_fermiIntegral_atTop_of_integrable (hg : IsCutoffGrowth g) (hint : Integrable g)
    (hT : 0 < T) : Tendsto (fun μ => fermiIntegral g μ T) atTop (𝓝 (∫ ε, g ε)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun ε => ‖g ε‖)
    (Eventually.of_forall fun μ => aestronglyMeasurable_mul_fermi hg μ T)
    (Eventually.of_forall fun μ => ae_of_all _ fun ε => ?_) hint.norm (ae_of_all _ fun ε => ?_)
  · rw [norm_mul, norm_of_nonneg (fermi_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (fermi_le_one _)
  · simpa using (tendsto_fermi_sub_atTop ε hT).const_mul (g ε)

/-- For `μ → ∞` the integral grows beyond all bounds if `∫ g` is infinite. -/
theorem tendsto_fermiIntegral_atTop_of_not_integrable (hg : IsCutoffGrowth g)
    (h0 : ∀ ε, 0 ≤ g ε) (hint : ¬Integrable g) (hT : 0 < T) :
    Tendsto (fun μ => fermiIntegral g μ T) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have large : ∃ R, M < ∫ ε in Iic R, g ε := by
    by_contra h
    push Not at h
    exact hint ((aecover_Iic (μ := volume) (l := atTop) (b := id)
      tendsto_id).integrable_of_integral_bounded_of_nonneg_ae M
      (fun R => hg.integrableOn_Iic R) (ae_of_all _ h0) (Eventually.of_forall h))
  obtain ⟨R, hR⟩ := large
  have lim : Tendsto (fun μ => fermi ((R - μ) / T) * ∫ ε in Iic R, g ε) atTop
      (𝓝 (∫ ε in Iic R, g ε)) := by
    simpa using (tendsto_fermi_sub_atTop R hT).mul_const (∫ ε in Iic R, g ε)
  filter_upwards [lim.eventually_const_lt hR] with μ hμ
  refine hμ.le.trans ?_
  rw [← integral_const_mul]
  refine (setIntegral_mono_on ((hg.integrableOn_Iic R).const_mul _)
    (integrable_fermiIntegral hg μ hT).integrableOn measurableSet_Iic fun ε hε => ?_).trans
    (setIntegral_le_integral (integrable_fermiIntegral hg μ hT)
      (ae_of_all _ fun ε => mul_nonneg (h0 _) (fermi_pos _).le))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (strictAnti_fermi.antitone (div_le_div_of_nonneg_right (sub_le_sub_right hε μ) hT.le)) (h0 _)

theorem integrable_boltzmannIntegral (hg : IsCutoffGrowth g) (μ : ℝ) (hT : 0 < T) :
    Integrable fun ε => g ε * exp (-((ε - μ) / T)) := by
  obtain ⟨b, hb⟩ := hg.cutoff
  have hm := hg.measurable
  refine ((integrable_fermiIntegral hg μ hT).norm.const_mul (1 + exp (-((b - μ) / T)))).mono'
    (by fun_prop : Measurable fun ε => g ε * exp (-((ε - μ) / T))).aestronglyMeasurable
    (ae_of_all _ fun ε => ?_)
  rcases lt_or_ge ε b with h | h
  · simp [hb ε h]
  have e : exp (-((ε - μ) / T))
      = fermi ((ε - μ) / T) * (1 + exp (-((ε - μ) / T))) := by
    linear_combination exp_neg_sub_fermi ((ε - μ) / T)
  have le : exp (-((ε - μ) / T)) ≤ exp (-((b - μ) / T)) := by gcongr
  rw [norm_mul, norm_mul, norm_of_nonneg (exp_pos _).le, norm_of_nonneg (fermi_pos _).le,
    mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc exp (-((ε - μ) / T)) = fermi ((ε - μ) / T) * (1 + exp (-((ε - μ) / T))) := e
    _ ≤ (1 + exp (-((b - μ) / T))) * fermi ((ε - μ) / T) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (fermi_pos _).le

/-- The Boltzmann integral depends on `μ` through the factor `e^{μ/T}`. -/
theorem boltzmannIntegral_eq_exp_mul (g : ℝ → ℝ) (μ T : ℝ) :
    boltzmannIntegral g μ T = exp (μ / T) * boltzmannIntegral g 0 T := by
  rw [boltzmannIntegral, boltzmannIntegral, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ε => ?_)
  dsimp only
  rw [mul_left_comm, ← exp_add]
  congr 2
  ring

theorem boltzmannIntegral_pos (hg : IsCutoffGrowth g) (h0 : ∀ ε, 0 ≤ g ε)
    (hne : ¬g =ᵐ[volume] 0) (μ : ℝ) (hT : 0 < T) : 0 < boltzmannIntegral g μ T := by
  refine (integral_pos_iff_support_of_nonneg (fun ε => mul_nonneg (h0 ε) (exp_pos _).le)
    (integrable_boltzmannIntegral hg μ hT)).2 ?_
  have e : Function.support (fun ε => g ε * exp (-((ε - μ) / T))) = Function.support g := by
    ext ε
    simp [(exp_pos _).ne']
  rw [e, pos_iff_ne_zero]
  exact fun h => hne (ae_iff.2 h)

theorem fermiIntegral_le_boltzmannIntegral (hg : IsCutoffGrowth g) (h0 : ∀ ε, 0 ≤ g ε) (μ : ℝ)
    (hT : 0 < T) : fermiIntegral g μ T ≤ boltzmannIntegral g μ T :=
  integral_mono (integrable_fermiIntegral hg μ hT) (integrable_boltzmannIntegral hg μ hT)
    fun _ => mul_le_mul_of_nonneg_left (fermi_le_exp_neg _) (h0 _)

/-- **The error of Boltzmann's approximation** is relatively at most `e^{-(E - μ)/T}` if `g`
vanishes below `E`. -/
theorem boltzmannIntegral_sub_fermiIntegral_le (hg : IsCutoffGrowth g) (h0 : ∀ ε, 0 ≤ g ε)
    {E : ℝ} (hE : ∀ ε < E, g ε = 0) (μ : ℝ) (hT : 0 < T) :
    boltzmannIntegral g μ T - fermiIntegral g μ T
      ≤ exp (-((E - μ) / T)) * boltzmannIntegral g μ T := by
  have hb := integrable_boltzmannIntegral hg μ hT
  have hf := integrable_fermiIntegral hg μ hT
  rw [boltzmannIntegral, fermiIntegral, ← integral_sub hb hf, ← integral_const_mul]
  refine integral_mono (hb.sub hf) (hb.const_mul _) fun ε => ?_
  dsimp only
  rcases lt_or_ge ε E with h | h
  · simp [hE ε h]
  rw [← mul_sub, exp_neg_sub_fermi, mul_left_comm (exp (-((E - μ) / T)))]
  refine mul_le_mul_of_nonneg_left ?_ (h0 _)
  rw [mul_comm (exp (-((E - μ) / T)))]
  exact mul_le_mul_of_nonneg_left
    ((fermi_le_exp_neg _).trans (by gcongr)) (exp_pos _).le

end PhysicsMath.Mathematics

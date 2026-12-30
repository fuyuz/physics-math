module

public import PhysicsMath.ClassicalFieldTheory.Solitons.ScalarField
public import PhysicsMath.Mathematics.Tanhc

/-!
# The kink of the quartic potential

For the potential `U = (λ/4)(φ² - v²)²` with `λ, v > 0` the two vacua `φ = ±v` can be joined by a
**kink** `v tanh(√(λ/2) v x)`. Its energy `(2√2/3) √λ v³` is the smallest of all configurations
that go from `-v` to `v`, and its translates are the only minimizers. The number
`(φ(+∞) - φ(-∞))/(2v)` cannot change under a motion that is uniformly continuous in space and keeps
the energy finite.

## Physical assumptions
The field equation and the energy of `ScalarField.lean` with this potential are inputs that
describe the system.

## Main definitions
- `quarticPotential`, `quarticSuperpotential`, `quarticKink`, `quarticKinkMass`

## Main results
- `isStaticSolution_quarticKink`
- `quarticKinkMass_le_fieldEnergy`, `fieldEnergy_eq_quarticKinkMass_iff`
- `quarticKink_limits_eq_of_tendstoUniformly`: the topological number is conserved

## References
- R. F. Dashen, B. Hasslacher, A. Neveu, *Nonperturbative methods and extended-hadron models in
  field theory. II. Two-dimensional models and extended hadrons*, Phys. Rev. D **10**, 4130 (1974)
- E. B. Bogomolny, *The stability of classical solutions*, Sov. J. Nucl. Phys. **24**, 449 (1976)
-/

@[expose] public section

open Real Set Filter MeasureTheory PhysicsMath.Mathematics
open scoped Topology ContDiff

namespace PhysicsMath.ClassicalFieldTheory.Solitons

variable {lam v x₀ : ℝ} {φ π' : ℝ → ℝ}

/-- The quartic potential `(λ/4)(y² - v²)²` with the two vacua `±v`. -/
noncomputable def quarticPotential (lam v y : ℝ) : ℝ := lam / 4 * (y ^ 2 - v ^ 2) ^ 2

/-- A function `W` with `W'²/2 = U` for the quartic potential: `√(λ/2) (v² y - y³/3)`. -/
noncomputable def quarticSuperpotential (lam v y : ℝ) : ℝ :=
  √(lam / 2) * (v ^ 2 * y - y ^ 3 / 3)

/-- The inverse width `κ = √(λ/2) v` of the kink. -/
noncomputable def quarticKinkSlope (lam v : ℝ) : ℝ := √(lam / 2) * v

/-- **The kink** `v tanh(κ x)` with `κ = √(λ/2) v`. -/
noncomputable def quarticKink (lam v x : ℝ) : ℝ := v * Real.tanh (quarticKinkSlope lam v * x)

/-- **The mass of the kink** `(2√2/3) √λ v³`. -/
noncomputable def quarticKinkMass (lam v : ℝ) : ℝ := 2 * √2 / 3 * √lam * v ^ 3

theorem contDiff_quarticSuperpotential {n : ℕ∞ω} :
    ContDiff ℝ n (quarticSuperpotential lam v) := by
  unfold quarticSuperpotential
  fun_prop

theorem hasDerivAt_quarticSuperpotential (lam v y : ℝ) :
    HasDerivAt (quarticSuperpotential lam v) (√(lam / 2) * (v ^ 2 - y ^ 2)) y := by
  refine ((((hasDerivAt_id y).const_mul (v ^ 2)).sub
    ((hasDerivAt_pow 3 y).div_const 3)).const_mul √(lam / 2)).congr_deriv ?_
  push_cast
  ring

theorem deriv_quarticSuperpotential (lam v : ℝ) :
    deriv (quarticSuperpotential lam v) = fun y => √(lam / 2) * (v ^ 2 - y ^ 2) :=
  funext fun y => (hasDerivAt_quarticSuperpotential lam v y).deriv

/-- `W'²/2 = U`. -/
theorem quarticPotential_eq (hlam : 0 ≤ lam) :
    quarticPotential lam v = fun y => deriv (quarticSuperpotential lam v) y ^ 2 / 2 := by
  funext y
  have h : √(lam / 2) ^ 2 = lam / 2 := sq_sqrt (by positivity)
  rw [deriv_quarticSuperpotential, quarticPotential]
  linear_combination -((v ^ 2 - y ^ 2) ^ 2 / 2) * h

theorem hasDerivAt_quarticKink (lam v x : ℝ) :
    HasDerivAt (quarticKink lam v)
      (v * ((1 - Real.tanh (quarticKinkSlope lam v * x) ^ 2) * quarticKinkSlope lam v)) x := by
  have h : HasDerivAt (fun y => quarticKinkSlope lam v * y) (quarticKinkSlope lam v) x := by
    simpa using (hasDerivAt_id x).const_mul (quarticKinkSlope lam v)
  exact ((hasDerivAt_tanh_one_sub_sq _).comp x h).const_mul v

/-- The kink obeys the first-order equation `φ' = W'(φ)`. -/
theorem deriv_quarticKink (lam v x : ℝ) :
    deriv (quarticKink lam v) x
      = deriv (quarticSuperpotential lam v) (quarticKink lam v x) := by
  rw [(hasDerivAt_quarticKink lam v x).deriv, deriv_quarticSuperpotential]
  unfold quarticKink quarticKinkSlope
  ring

/-- **The kink is a static solution** of the field equation. -/
theorem isStaticSolution_quarticKink (hlam : 0 ≤ lam) :
    IsStaticSolution (quarticPotential lam v) (quarticKink lam v) := by
  rw [quarticPotential_eq hlam]
  refine isStaticSolution_of_firstOrder contDiff_quarticSuperpotential (one_pow 2)
    (fun x => (hasDerivAt_quarticKink lam v x).differentiableAt) fun x => ?_
  rw [one_mul, deriv_quarticKink]

theorem quarticKinkSlope_pos (hlam : 0 < lam) (hv : 0 < v) : 0 < quarticKinkSlope lam v :=
  mul_pos (sqrt_pos.2 (half_pos hlam)) hv

/-- The kink ends at the vacuum `v`. -/
theorem tendsto_quarticKink_atTop (hlam : 0 < lam) (hv : 0 < v) :
    Tendsto (quarticKink lam v) atTop (𝓝 v) := by
  have h := (tendsto_tanh_atTop.comp
    (tendsto_id.const_mul_atTop (quarticKinkSlope_pos hlam hv))).const_mul v
  rwa [mul_one] at h

/-- The kink starts at the vacuum `-v`. -/
theorem tendsto_quarticKink_atBot (hlam : 0 < lam) (hv : 0 < v) :
    Tendsto (quarticKink lam v) atBot (𝓝 (-v)) := by
  have h := ((tendsto_quarticKink_atTop hlam hv).comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun x => ?_
  simp [quarticKink, Real.tanh_neg]

/-- `W(v) - W(-v)` is the mass of the kink. -/
theorem quarticSuperpotential_sub (lam v : ℝ) :
    quarticSuperpotential lam v v - quarticSuperpotential lam v (-v)
      = quarticKinkMass lam v := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have h : √(lam / 2) = √lam * √2 / 2 := by
    rw [sqrt_div' _ zero_le_two]
    field_simp
    rw [h2]
  unfold quarticSuperpotential quarticKinkMass
  rw [h]
  ring

theorem quarticKinkMass_nonneg (hv : 0 ≤ v) : 0 ≤ quarticKinkMass lam v := by
  unfold quarticKinkMass
  positivity

private theorem integrable_energyDensity_quarticKink (hlam : 0 < lam) (hv : 0 < v) (x₀ : ℝ) :
    Integrable (energyDensity (quarticPotential lam v) (fun x => quarticKink lam v (x - x₀))
      fun _ => 0) := by
  set κ := quarticKinkSlope lam v with hκ
  have hκ0 : 0 < κ := quarticKinkSlope_pos hlam hv
  have h : ∀ x, energyDensity (quarticPotential lam v) (fun x => quarticKink lam v (x - x₀))
      (fun _ => 0) x
      = (v * κ) ^ 2 * (1 - Real.tanh (κ * (x - x₀)) ^ 2) ^ 2 := by
    intro x
    have h2 : √(lam / 2) ^ 2 = lam / 2 := sq_sqrt (by positivity)
    unfold energyDensity
    beta_reduce
    rw [deriv_comp_sub_const (quarticKink lam v) x₀ x, (hasDerivAt_quarticKink _ _ _).deriv,
      quarticPotential, quarticKink, ← hκ]
    have h3 : κ ^ 2 = lam / 2 * v ^ 2 := by
      rw [hκ, quarticKinkSlope, mul_pow, h2]
    linear_combination (-(v ^ 2 * (1 - Real.tanh (κ * (x - x₀)) ^ 2) ^ 2 / 2)) * h3
  have hi : Integrable fun x : ℝ => (cosh x ^ 2)⁻¹ := by
    refine integrable_inv_one_add_sq.mono' (by fun_prop (disch := intro x; positivity))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine inv_anti₀ (by positivity) ?_
    have h1 : |x| ≤ |sinh x| := by
      rw [abs_sinh]
      exact self_le_sinh_iff.2 (abs_nonneg _)
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, sq_abs] at h3
    rw [cosh_sq]
    linarith
  refine ((((hi.comp_mul_left' hκ0.ne').comp_sub_right x₀).const_mul ((v * κ) ^ 2)).mono'
    ?_ (Eventually.of_forall fun x => ?_))
  · simp only [funext h]
    exact (continuous_const.mul ((continuous_const.sub ((continuous_tanh.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).pow 2)).pow 2)
      ).aestronglyMeasurable
  · rw [h, Real.norm_of_nonneg (by positivity), one_sub_tanh_sq]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h1 : (1 : ℝ) ≤ cosh (κ * (x - x₀)) ^ 2 := one_le_pow₀ (one_le_cosh _)
    rw [one_div]
    refine pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ h1) two_ne_zero

/-- The translates of the kink, at rest, are configurations of finite energy from `-v` to `v`. -/
theorem isFieldConfiguration_quarticKink (hlam : 0 < lam) (hv : 0 < v) (x₀ : ℝ) :
    IsFieldConfiguration (quarticPotential lam v) (fun x => quarticKink lam v (x - x₀))
      (fun _ => 0) (-v) v := by
  have hc : ContDiff ℝ 1 (quarticKink lam v) :=
    (isStaticSolution_quarticKink hlam.le).contDiff.of_le one_le_two
  exact ⟨hc.comp (contDiff_id.sub contDiff_const), continuous_const,
    (tendsto_quarticKink_atBot hlam hv).comp (tendsto_atBot_add_const_right _ _ tendsto_id),
    (tendsto_quarticKink_atTop hlam hv).comp (tendsto_atTop_add_const_right _ _ tendsto_id),
    integrable_energyDensity_quarticKink hlam hv x₀⟩

/-- **The kink has the smallest energy** of all configurations from `-v` to `v`. -/
theorem quarticKinkMass_le_fieldEnergy (hlam : 0 < lam) (hv : 0 < v)
    (h : IsFieldConfiguration (quarticPotential lam v) φ π' (-v) v) :
    quarticKinkMass lam v ≤ fieldEnergy (quarticPotential lam v) φ π' := by
  rw [quarticPotential_eq hlam.le] at h ⊢
  have := abs_sub_le_fieldEnergy contDiff_quarticSuperpotential h
  rwa [quarticSuperpotential_sub, abs_of_nonneg (quarticKinkMass_nonneg hv.le)] at this

/-- **The minimizers are exactly the translates of the kink**, at rest. -/
theorem fieldEnergy_eq_quarticKinkMass_iff (hlam : 0 < lam) (hv : 0 < v)
    (h : IsFieldConfiguration (quarticPotential lam v) φ π' (-v) v) :
    fieldEnergy (quarticPotential lam v) φ π' = quarticKinkMass lam v
      ↔ π' = 0 ∧ ∃ x₀, φ = fun x => quarticKink lam v (x - x₀) := by
  have h' := h
  rw [quarticPotential_eq hlam.le] at h' ⊢
  have key := fieldEnergy_eq_mul_sub_iff contDiff_quarticSuperpotential h' (one_pow 2)
  simp only [one_mul, quarticSuperpotential_sub, deriv_quarticSuperpotential] at key
  simp only [deriv_quarticSuperpotential]
  rw [key]
  refine and_congr_right fun _ => ⟨fun hd => ?_, ?_⟩
  swap
  · rintro ⟨x₀, rfl⟩ x
    rw [deriv_comp_sub_const (quarticKink lam v) x₀ x, deriv_quarticKink,
      deriv_quarticSuperpotential]
  have hc : Continuous φ := h.contDiff.continuous
  -- the configuration passes through zero somewhere
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, φ x₀ = 0 := by
    have h1 : ∀ᶠ x in atBot, φ x < 0 := h.tendsto_atBot.eventually (gt_mem_nhds (neg_lt_zero.2 hv))
    have h2 : ∀ᶠ x in atTop, 0 < φ x := h.tendsto_atTop.eventually (lt_mem_nhds hv)
    obtain ⟨a, ha⟩ := h1.exists
    obtain ⟨c, hc1⟩ := h2.exists
    exact intermediate_value_univ a c hc ⟨ha.le, hc1.le⟩
  refine ⟨x₀, ?_⟩
  -- the difference from the translated kink obeys a linear equation
  set k : ℝ → ℝ := fun x => quarticKink lam v (x - x₀) with hk
  have hkc : Continuous k :=
    ((isStaticSolution_quarticKink (v := v) hlam.le).contDiff.continuous).comp
      (continuous_id.sub continuous_const)
  set c : ℝ → ℝ := fun x => √(lam / 2) * (φ x + k x) with hcdef
  have hcc : Continuous c := continuous_const.mul (hc.add hkc)
  set I : ℝ → ℝ := fun x => ∫ y in x₀..x, c y with hI
  have hψ : ∀ x, HasDerivAt (fun x => (φ x - k x) * exp (I x)) 0 x := by
    intro x
    have h1 : HasDerivAt φ (√(lam / 2) * (v ^ 2 - φ x ^ 2)) x := by
      rw [← hd x]
      exact (h.contDiff.differentiable one_ne_zero x).hasDerivAt
    have h2 : HasDerivAt k (√(lam / 2) * (v ^ 2 - k x ^ 2)) x := by
      have h3 := (hasDerivAt_quarticKink lam v (x - x₀)).comp_sub_const x x₀
      refine h3.congr_deriv ?_
      rw [← (hasDerivAt_quarticKink lam v (x - x₀)).deriv, deriv_quarticKink,
        deriv_quarticSuperpotential]
    have h4 : HasDerivAt I (c x) x := hcc.integral_hasStrictDerivAt x₀ x |>.hasDerivAt
    refine ((h1.sub h2).mul h4.exp).congr_deriv ?_
    simp only [hcdef, Pi.sub_apply]
    ring
  funext x
  have hconst := is_const_of_deriv_eq_zero (fun y => (hψ y).differentiableAt)
    (fun y => (hψ y).deriv) x x₀
  have h0 : φ x₀ - k x₀ = 0 := by
    simp [hk, hx₀, quarticKink, Real.tanh_zero]
  rw [h0, zero_mul] at hconst
  exact sub_eq_zero.1 ((mul_eq_zero.1 hconst).resolve_right (exp_pos _).ne')

/-- **The topological number is conserved**: in a family of configurations of finite energy that
depends continuously on `s`, uniformly in `x`, the limits at both ends do not change. So neither
does `(b - a)/(2v)`. -/
theorem quarticKink_limits_eq_of_tendstoUniformly (hlam : 0 < lam) (hv : 0 < v)
    {φ π' : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    (h : ∀ s, IsFieldConfiguration (quarticPotential lam v) (φ s) (π' s) (a s) (b s))
    (hφ : ∀ s₀, TendstoUniformly φ (φ s₀) (𝓝 s₀)) (s s' : ℝ) :
    a s = a s' ∧ b s = b s' := by
  have hcont : ∀ (l : Filter ℝ) [l.NeBot] (c : ℝ → ℝ), (∀ s, Tendsto (φ s) l (𝓝 (c s))) →
      Continuous c := by
    intro l _ c hc
    refine continuous_iff_continuousAt.2 fun s₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.1 (hφ s₀) (ε / 2) (half_pos hε)] with s hs
    have hle : dist (c s₀) (c s) ≤ ε / 2 :=
      le_of_tendsto ((hc s₀).dist (hc s)) (Eventually.of_forall fun x => (hs x).le)
    rw [dist_comm]
    linarith
  have hU : ∀ y, 0 ≤ quarticPotential lam v y := fun y => by
    unfold quarticPotential
    positivity
  have hUc : Continuous (quarticPotential lam v) := by
    unfold quarticPotential
    fun_prop
  have hzero : ∀ y, quarticPotential lam v y = 0 → y = v ∨ y = -v := by
    intro y hy
    unfold quarticPotential at hy
    have h1 : (y ^ 2 - v ^ 2) ^ 2 = 0 :=
      (mul_eq_zero.1 hy).resolve_left (by positivity)
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))
  have hconst : ∀ c : ℝ → ℝ, Continuous c → (∀ s, quarticPotential lam v (c s) = 0) →
      c s = c s' := by
    intro c hc h0
    have hne : ∀ t, c t ≠ 0 := by
      intro t ht
      rcases hzero _ (h0 t) with h1 | h1 <;> linarith
    have key : ∀ t t', c t < 0 → 0 < c t' → False := by
      intro t t' h1 h2
      obtain ⟨r, hr⟩ := intermediate_value_univ t t' hc ⟨h1.le, h2.le⟩
      exact hne r hr
    rcases hzero _ (h0 s) with h1 | h1 <;> rcases hzero _ (h0 s') with h2 | h2
    · rw [h1, h2]
    · exact (key s' s (by linarith) (by linarith)).elim
    · exact (key s s' (by linarith) (by linarith)).elim
    · rw [h1, h2]
  exact ⟨hconst a (hcont atBot a fun s => (h s).tendsto_atBot)
      fun s => ((h s).potential_eq_zero hU hUc).1,
    hconst b (hcont atTop b fun s => (h s).tendsto_atTop)
      fun s => ((h s).potential_eq_zero hU hUc).2⟩

end PhysicsMath.ClassicalFieldTheory.Solitons

module

public import PhysicsMath.ClassicalFieldTheory.Solitons.SineGordonSolutions
public import PhysicsMath.Mathematics.HyperbolicLimits
public import PhysicsMath.Mathematics.SechIntegrals

/-!
# The energies of the exact solutions of the sine-Gordon equation

The two kinks, the kink with the antikink and the breather of `SineGordonSolutions.lean` have the
energies `16γ`, `16γ` and `16√(1 - ω²)` at all times: the breather has less than the energy of a
kink and an antikink at rest.

## Physical assumptions
The sine-Gordon equation and its energy are inputs that describe the system.

## Main results
- `fieldEnergy_twoKinks`, `fieldEnergy_kinkAntikink`, `fieldEnergy_breather`

## References
- J. K. Perring, T. H. R. Skyrme, *A model unified field equation*, Nucl. Phys. **31**, 550 (1962)
- R. F. Dashen, B. Hasslacher, A. Neveu, *Nonperturbative methods and extended-hadron models in
  field theory. II. Two-dimensional models and extended hadrons*, Phys. Rev. D **10**, 4130 (1974)
-/

@[expose] public section

open Real Set Filter MeasureTheory PhysicsMath.Mathematics PhysicsMath.Elasticity.Dislocations
open scoped Topology

namespace PhysicsMath.ClassicalFieldTheory.Solitons

variable {u ω : ℝ}

/-! ### Energies -/

/-- If the flux of energy is bounded by a continuous function of time times a function of the
position that vanishes at infinity, the energy is that of the initial time. -/
private theorem energy_eq_initial {φ : ℝ → ℝ → ℝ} (h : IsSineGordon φ) {k w : ℝ → ℝ}
    (hk : Continuous k) (hflux : ∀ t x, |momentumFlux φ t x| ≤ k t * |w x|)
    (htop : Tendsto w atTop (𝓝 0)) (hbot : Tendsto w atBot (𝓝 0)) {E : ℝ}
    (h₀ : Integrable (chainDensity (φ 0) fun x => deriv (fun s => φ s x) 0))
    (hE : ∫ x, chainDensity (φ 0) (fun x => deriv (fun s => φ s x) 0) x = E) (t : ℝ) :
    Integrable (chainDensity (φ t) fun x => deriv (fun s => φ s x) t) ∧
      chainEnergy (φ t) (fun x => deriv (fun s => φ s x) t) = E := by
  have hunif : ∀ (l : Filter ℝ), Tendsto w l (𝓝 0) → ∀ a b : ℝ,
      TendstoUniformlyOn (fun x s => momentumFlux φ s x) 0 l (Icc a b) := by
    intro l hl a b
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      hk.continuousOn
    have h0 : Tendsto (fun x => C * |w x|) l (𝓝 0) := by
      simpa using hl.abs.const_mul C
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [h0.eventually (gt_mem_nhds hε)] with x hx s hs
    rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs]
    exact ((hflux s x).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hC s hs)) (abs_nonneg _))).trans_lt hx
  have hs := solvesScalarEquation_one_sub_cos_iff.2 h
  have := hs.integrable_and_fieldEnergy_eq (fun y => sub_nonneg.2 (cos_le_one y))
    (hunif atTop htop) (hunif atBot hbot) (t₀ := 0) h₀ t
  exact ⟨this.1, this.2.trans hE⟩

/-- The flux of a solution `4 arctan` of a quotient of a function of the time and a function of the
position. -/
private theorem abs_flux_le {a a' b b' F : ℝ}
    (hF : F = -(16 * (a * a') * (b * b') / (a ^ 2 + b ^ 2) ^ 2)) :
    |F| ≤ 16 * |a * a'| * |b' / b ^ 3| := by
  rcases eq_or_ne b 0 with hb | hb
  · rw [hF, hb]
    simp
  have h1 : (b ^ 2) ^ 2 ≤ (a ^ 2 + b ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left (sq_nonneg _)) 2
  have h2 : 16 * |a * a'| * |b' / b ^ 3| = |16 * (a * a') * (b * b')| / (b ^ 2) ^ 2 := by
    have h3 : (b ^ 2) ^ 2 = |b| ^ 4 := by
      rw [← pow_mul, pow_abs, abs_of_nonneg (Even.pow_nonneg (by decide) b)]
    have h4 : |b| ≠ 0 := abs_ne_zero.2 hb
    rw [h3, abs_div, abs_pow, abs_mul (16 * (a * a')), abs_mul 16, abs_mul b b',
      abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    field_simp
  rw [hF, abs_neg, abs_div, abs_of_nonneg (sq_nonneg (a ^ 2 + b ^ 2)), h2]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) h1

private theorem integrable_and_integral_const_div_cosh_sq {k : ℝ} (hk : 0 < k) (c : ℝ) :
    Integrable (fun x => c / cosh (k * x) ^ 2) ∧ ∫ x, c / cosh (k * x) ^ 2 = c * (2 / k) := by
  have h : (fun x => c / cosh (k * x) ^ 2) = fun x => c * (cosh ((x - 0) / k⁻¹) ^ 2)⁻¹ := by
    funext x
    rw [sub_zero, div_inv_eq_mul, mul_comm x, div_eq_mul_inv]
  rw [h]
  refine ⟨(integrable_inv_cosh_sq (inv_pos.2 hk) 0).const_mul c, ?_⟩
  rw [integral_const_mul, integral_inv_cosh_sq (inv_pos.2 hk), div_eq_mul_inv]

private theorem chainDensity_four_arctan {φ π' : ℝ → ℝ} {x h p q : ℝ} (hφ : φ x = 4 * arctan h)
    (hp : π' x = p) (hq : deriv φ x = q) :
    chainDensity φ π' x = p ^ 2 / 2 + q ^ 2 / 2 + 8 * h ^ 2 / (1 + h ^ 2) ^ 2 := by
  rw [chainDensity, hp, hq, hφ, one_sub_cos_four_arctan]

/-- **The energy of two kinks** is `16γ` at all times. -/
theorem fieldEnergy_twoKinks (hu : u ^ 2 < 1) (hu0 : u ≠ 0) (t : ℝ) :
    Integrable (chainDensity (sineGordonTwoKinks u t)
        fun x => deriv (fun s => sineGordonTwoKinks u s x) t) ∧
      chainEnergy (sineGordonTwoKinks u t) (fun x => deriv (fun s => sineGordonTwoKinks u s x) t)
        = 16 * (√(1 - u ^ 2))⁻¹ := by
  set γ := (√(1 - u ^ 2))⁻¹ with hγ
  have hγ0 : 0 < γ := lorentzFactor_pos hu
  have hγ2 : γ ^ 2 * (1 - u ^ 2) = 1 := lorentzFactor_sq hu
  have hu2 : 0 < u ^ 2 := by positivity
  set A : ℝ → ℝ := fun t => 1 * cosh (γ * u * t) with hA
  set B : ℝ → ℝ := fun x => u * sinh (γ * x) with hB
  have hA0 : ∀ t, A t ≠ 0 := fun t => by simp [hA, (cosh_pos _).ne']
  have hφ : ∀ t x, sineGordonTwoKinks u t x = 4 * arctan (B x / A t) := fun t x => by
    simp only [sineGordonTwoKinks, hA, hB, one_mul, ← hγ]
  have hdt : ∀ t x, deriv (fun s => sineGordonTwoKinks u s x) t
      = 4 * ((0 * A t - B x * (1 * (γ * u) * sinh (γ * u * t))) / (B x ^ 2 + A t ^ 2)) :=
    fun t x => by
      simp only [hφ]
      exact (hasDerivAt_four_arctan_div (hasDerivAt_const t (B x))
        (hasDerivAt_cosh_mul 1 (γ * u) t) (hA0 t)).deriv
  have hdx : ∀ t x, deriv (sineGordonTwoKinks u t) x
      = 4 * ((u * γ * cosh (γ * x) * A t - B x * 0) / (B x ^ 2 + A t ^ 2)) := fun t x => by
    rw [funext (hφ t)]
    exact (hasDerivAt_four_arctan_div (hasDerivAt_sinh_mul u γ x)
      (hasDerivAt_const x (A t)) (hA0 t)).deriv
  -- the energy at the time `0`
  have hdens : ∀ x, chainDensity (sineGordonTwoKinks u 0)
      (fun x => deriv (fun s => sineGordonTwoKinks u s x) 0) x
      = 8 * u ^ 2 * γ * (γ * (cosh (γ * x) ^ 2 + sinh (γ * x) ^ 2 * (1 - u ^ 2))
          / (1 + u ^ 2 * sinh (γ * x) ^ 2) ^ 2) := fun x => by
    have h1 : A 0 = 1 := by simp [hA]
    have h2 : (0 : ℝ) < 1 + B x ^ 2 := by positivity
    rw [chainDensity_four_arctan (h := B x / A 0) (hφ 0 x) (hdt 0 x) (hdx 0 x), h1]
    have h3 : (1 : ℝ) * (γ * u) * sinh (γ * u * 0) = 0 := by simp
    have key : γ ^ 2 * cosh (γ * x) ^ 2 + sinh (γ * x) ^ 2
        = γ * (γ * (cosh (γ * x) ^ 2 + sinh (γ * x) ^ 2 * (1 - u ^ 2))) := by
      linear_combination (-(sinh (γ * x) ^ 2)) * hγ2
    have h4 : 8 * u ^ 2 * γ * (γ * (cosh (γ * x) ^ 2 + sinh (γ * x) ^ 2 * (1 - u ^ 2))
          / (1 + u ^ 2 * sinh (γ * x) ^ 2) ^ 2)
        = 8 * u ^ 2 * (γ ^ 2 * cosh (γ * x) ^ 2 + sinh (γ * x) ^ 2)
          / (1 + u ^ 2 * sinh (γ * x) ^ 2) ^ 2 := by
      rw [key]
      ring
    have h5 : (0 : ℝ) < 1 + u ^ 2 * sinh (γ * x) ^ 2 := by positivity
    have h6 : 1 + (u * sinh (γ * x)) ^ 2 = 1 + u ^ 2 * sinh (γ * x) ^ 2 := by ring
    have h7 : (u * sinh (γ * x)) ^ 2 + 1 = 1 + u ^ 2 * sinh (γ * x) ^ 2 := by ring
    rw [h3, h4]
    simp only [hB, mul_zero, sub_zero, mul_one, div_one, zero_div,
      one_pow, h6, h7]
    field_simp
    ring
  set H : ℝ → ℝ := fun x => sinh (γ * x) * cosh (γ * x) / (1 + u ^ 2 * sinh (γ * x) ^ 2) with hH
  have hHd : ∀ x, HasDerivAt H (γ * (cosh (γ * x) ^ 2 + sinh (γ * x) ^ 2 * (1 - u ^ 2))
      / (1 + u ^ 2 * sinh (γ * x) ^ 2) ^ 2) x := fun x => by
    have h4 : (1 : ℝ) + u ^ 2 * sinh (γ * x) ^ 2 ≠ 0 := by positivity
    have hs := hasDerivAt_sinh_mul 1 γ x
    have hc := hasDerivAt_cosh_mul 1 γ x
    simp only [one_mul] at hs hc
    refine ((hs.mul hc).div (((hs.fun_pow 2).const_mul (u ^ 2)).const_add 1) h4).congr_deriv ?_
    simp only [Pi.mul_apply]
    push_cast
    field_simp
    linear_combination (-(u ^ 2 * sinh (γ * x) ^ 2)) * cosh_sq_sub_sinh_sq (γ * x)
  have hHlim : ∀ (l : Filter ℝ) (c : ℝ), c ^ 2 = 1 → Tendsto (fun x => tanh (γ * x)) l (𝓝 c) →
      Tendsto (fun x => (cosh (γ * x) ^ 2)⁻¹) l (𝓝 0) → Tendsto H l (𝓝 (c / u ^ 2)) := by
    intro l c hc ht hi
    have h := ht.div (hi.add ((ht.pow 2).const_mul (u ^ 2))) (by
      rw [hc, mul_one, zero_add]
      exact hu2.ne')
    rw [hc, mul_one, zero_add] at h
    refine h.congr fun x => ?_
    have h1 := (cosh_pos (γ * x)).ne'
    have h4 : (1 : ℝ) + u ^ 2 * sinh (γ * x) ^ 2 ≠ 0 := by positivity
    simp only [Pi.div_apply, hH, tanh_eq_sinh_div_cosh]
    field_simp
  have htop := tendsto_id.const_mul_atTop (r := γ) hγ0
  have hbot : Tendsto (fun x : ℝ => γ * x) atBot atBot := tendsto_id.const_mul_atBot hγ0
  have h1 := hHlim atTop 1 (one_pow 2) (tendsto_tanh_atTop.comp htop)
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_cosh_atTop.comp htop)).inv_tendsto_atTop
  have h2 := hHlim atBot (-1) neg_one_sq (tendsto_tanh_atBot.comp hbot)
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_cosh_atBot.comp hbot)).inv_tendsto_atTop
  have hc : Continuous fun x => γ * (cosh (γ * x) ^ 2 + sinh (γ * x) ^ 2 * (1 - u ^ 2))
      / (1 + u ^ 2 * sinh (γ * x) ^ 2) ^ 2 :=
    Continuous.div (by fun_prop) (by fun_prop) fun x => by positivity
  have h0 : ∀ x, 0 ≤ γ * (cosh (γ * x) ^ 2 + sinh (γ * x) ^ 2 * (1 - u ^ 2))
      / (1 + u ^ 2 * sinh (γ * x) ^ 2) ^ 2 := fun x => by
    have : 0 ≤ 1 - u ^ 2 := (sub_pos.2 hu).le
    positivity
  have hint := (integrable_of_hasDerivAt_of_nonneg_of_tendsto hHd hc h0 h2 h1).const_mul
    (8 * u ^ 2 * γ)
  have hval : ∫ x, chainDensity (sineGordonTwoKinks u 0)
      (fun x => deriv (fun s => sineGordonTwoKinks u s x) 0) x = 16 * γ := by
    simp only [hdens]
    rw [integral_const_mul, integral_eq_sub_of_hasDerivAt_of_nonneg_of_tendsto hHd hc h0 h2 h1]
    field_simp
    ring
  -- the flux
  have hflux : ∀ t x, |momentumFlux (sineGordonTwoKinks u) t x|
      ≤ 16 * |A t * (1 * (γ * u) * sinh (γ * u * t))|
        * |u * γ * cosh (γ * x) / B x ^ 3| := fun t x => by
    refine abs_flux_le ?_
    have h3 : B x ^ 2 + A t ^ 2 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero (hA0 t))).ne'
    have h4 : A t ^ 2 + B x ^ 2 ≠ 0 := by rwa [add_comm]
    rw [momentumFlux, hdt, hdx]
    field_simp
    ring
  have hw : ∀ (l : Filter ℝ), Tendsto (fun x => cosh (γ * x) / sinh (γ * x) ^ 3) l (𝓝 0) →
      Tendsto (fun x => u * γ * cosh (γ * x) / B x ^ 3) l (𝓝 0) := fun l hl => by
    have h := hl.const_mul (γ / u ^ 2)
    rw [mul_zero] at h
    refine h.congr fun x => ?_
    simp only [hB]
    field_simp
  have hw1 := hw atTop ((tendsto_cosh_div_sinh_cube tendsto_tanh_atTop one_ne_zero
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_sinh_atTop)).comp htop)
  have hw2 := hw atBot ((tendsto_cosh_div_sinh_cube tendsto_tanh_atBot (by norm_num)
    (((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_neg_atBot_atTop.comp tendsto_sinh_atBot)).congr fun x => neg_sq _)).comp hbot)
  exact energy_eq_initial (isSineGordon_twoKinks hu)
    (k := fun t => 16 * |A t * (1 * (γ * u) * sinh (γ * u * t))|)
    (by simp only [hA]; fun_prop) hflux hw1 hw2
    (hint.congr (Eventually.of_forall fun x => (hdens x).symm)) hval t

/-- **The energy of a kink and an antikink** is `16γ` at all times. -/
theorem fieldEnergy_kinkAntikink (hu : u ^ 2 < 1) (hu0 : u ≠ 0) (t : ℝ) :
    Integrable (chainDensity (sineGordonKinkAntikink u t)
        fun x => deriv (fun s => sineGordonKinkAntikink u s x) t) ∧
      chainEnergy (sineGordonKinkAntikink u t)
          (fun x => deriv (fun s => sineGordonKinkAntikink u s x) t)
        = 16 * (√(1 - u ^ 2))⁻¹ := by
  set γ := (√(1 - u ^ 2))⁻¹ with hγ
  have hγ0 : 0 < γ := lorentzFactor_pos hu
  set A : ℝ → ℝ := fun t => 1 * sinh (γ * u * t) with hA
  set B : ℝ → ℝ := fun x => u * cosh (γ * x) with hB
  have hB0 : ∀ x, B x ≠ 0 := fun x => mul_ne_zero hu0 (cosh_pos _).ne'
  have hφ : ∀ t x, sineGordonKinkAntikink u t x = 4 * arctan (A t / B x) := fun t x => by
    simp only [sineGordonKinkAntikink, hA, hB, one_mul, ← hγ]
  have hdt : ∀ t x, deriv (fun s => sineGordonKinkAntikink u s x) t
      = 4 * ((1 * (γ * u) * cosh (γ * u * t) * B x - A t * 0) / (A t ^ 2 + B x ^ 2)) :=
    fun t x => by
      simp only [hφ]
      exact (hasDerivAt_four_arctan_div (hasDerivAt_sinh_mul 1 (γ * u) t)
        (hasDerivAt_const t (B x)) (hB0 x)).deriv
  have hdx : ∀ t x, deriv (sineGordonKinkAntikink u t) x
      = 4 * ((0 * B x - A t * (u * γ * sinh (γ * x))) / (A t ^ 2 + B x ^ 2)) := fun t x => by
    rw [funext (hφ t)]
    exact (hasDerivAt_four_arctan_div (hasDerivAt_const x (A t))
      (hasDerivAt_cosh_mul u γ x) (hB0 x)).deriv
  have hdens : ∀ x, chainDensity (sineGordonKinkAntikink u 0)
      (fun x => deriv (fun s => sineGordonKinkAntikink u s x) 0) x
      = 8 * γ ^ 2 / cosh (γ * x) ^ 2 := fun x => by
    have h1 : A 0 = 0 := by simp [hA]
    have h2 := (cosh_pos (γ * x)).ne'
    rw [chainDensity_four_arctan (h := A 0 / B x) (hφ 0 x) (hdt 0 x) (hdx 0 x), h1, mul_zero,
      cosh_zero]
    simp only [hB]
    field_simp
    ring
  have hi := integrable_and_integral_const_div_cosh_sq hγ0 (8 * γ ^ 2)
  have hval : ∫ x, chainDensity (sineGordonKinkAntikink u 0)
      (fun x => deriv (fun s => sineGordonKinkAntikink u s x) 0) x = 16 * γ := by
    simp only [hdens]
    rw [hi.2]
    field_simp
    ring
  have hflux : ∀ t x, |momentumFlux (sineGordonKinkAntikink u) t x|
      ≤ 16 * |A t * (1 * (γ * u) * cosh (γ * u * t))|
        * |u * γ * sinh (γ * x) / B x ^ 3| := fun t x => by
    refine abs_flux_le ?_
    have h4 : A t ^ 2 + B x ^ 2 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero (hB0 x))).ne'
    rw [momentumFlux, hdt, hdx]
    field_simp
    ring
  have hw : ∀ (l : Filter ℝ), Tendsto (fun x => sinh (γ * x) / cosh (γ * x) ^ 3) l (𝓝 0) →
      Tendsto (fun x => u * γ * sinh (γ * x) / B x ^ 3) l (𝓝 0) := fun l hl => by
    have h := hl.const_mul (γ / u ^ 2)
    rw [mul_zero] at h
    refine h.congr fun x => ?_
    have := (cosh_pos (γ * x)).ne'
    simp only [hB]
    field_simp
  have htop := tendsto_id.const_mul_atTop (r := γ) hγ0
  have hbot : Tendsto (fun x : ℝ => γ * x) atBot atBot := tendsto_id.const_mul_atBot hγ0
  have hw1 := hw atTop ((tendsto_sinh_div_cosh_cube tendsto_tanh_atTop
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_cosh_atTop)).comp htop)
  have hw2 := hw atBot ((tendsto_sinh_div_cosh_cube tendsto_tanh_atBot
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_cosh_atBot)).comp hbot)
  exact energy_eq_initial (isSineGordon_kinkAntikink hu hu0)
    (k := fun t => 16 * |A t * (1 * (γ * u) * cosh (γ * u * t))|)
    (by simp only [hA]; fun_prop) hflux hw1 hw2
    (hi.1.congr (Eventually.of_forall fun x => (hdens x).symm)) hval t

/-- **The energy of the breather** is `16 √(1 - ω²)`, at all times: less than the energy `16` of a
kink and an antikink at rest. -/
theorem fieldEnergy_breather (hω : ω ^ 2 < 1) (hω0 : ω ≠ 0) (t : ℝ) :
    Integrable (chainDensity (sineGordonBreather ω t)
        fun x => deriv (fun s => sineGordonBreather ω s x) t) ∧
      chainEnergy (sineGordonBreather ω t) (fun x => deriv (fun s => sineGordonBreather ω s x) t)
        = 16 * √(1 - ω ^ 2) := by
  set η := √(1 - ω ^ 2) with hη
  have hη0 : 0 < η := sqrt_pos.2 (sub_pos.2 hω)
  set A : ℝ → ℝ := fun t => η * sin (ω * t) with hA
  set B : ℝ → ℝ := fun x => ω * cosh (η * x) with hB
  have hB0 : ∀ x, B x ≠ 0 := fun x => mul_ne_zero hω0 (cosh_pos _).ne'
  have hφ : ∀ t x, sineGordonBreather ω t x = 4 * arctan (A t / B x) := fun t x => by
    simp only [sineGordonBreather, hA, hB, ← hη]
  have hdt : ∀ t x, deriv (fun s => sineGordonBreather ω s x) t
      = 4 * ((η * ω * cos (ω * t) * B x - A t * 0) / (A t ^ 2 + B x ^ 2)) := fun t x => by
    simp only [hφ]
    exact (hasDerivAt_four_arctan_div (hasDerivAt_sin_mul η ω t)
      (hasDerivAt_const t (B x)) (hB0 x)).deriv
  have hdx : ∀ t x, deriv (sineGordonBreather ω t) x
      = 4 * ((0 * B x - A t * (ω * η * sinh (η * x))) / (A t ^ 2 + B x ^ 2)) := fun t x => by
    rw [funext (hφ t)]
    exact (hasDerivAt_four_arctan_div (hasDerivAt_const x (A t))
      (hasDerivAt_cosh_mul ω η x) (hB0 x)).deriv
  have hdens : ∀ x, chainDensity (sineGordonBreather ω 0)
      (fun x => deriv (fun s => sineGordonBreather ω s x) 0) x
      = 8 * η ^ 2 / cosh (η * x) ^ 2 := fun x => by
    have h1 : A 0 = 0 := by simp [hA]
    have h2 := (cosh_pos (η * x)).ne'
    rw [chainDensity_four_arctan (h := A 0 / B x) (hφ 0 x) (hdt 0 x) (hdx 0 x), h1, mul_zero,
      cos_zero]
    simp only [hB]
    field_simp
    ring
  have hi := integrable_and_integral_const_div_cosh_sq hη0 (8 * η ^ 2)
  have hval : ∫ x, chainDensity (sineGordonBreather ω 0)
      (fun x => deriv (fun s => sineGordonBreather ω s x) 0) x = 16 * η := by
    simp only [hdens]
    rw [hi.2]
    field_simp
    ring
  have hflux : ∀ t x, |momentumFlux (sineGordonBreather ω) t x|
      ≤ 16 * |A t * (η * ω * cos (ω * t))| * |ω * η * sinh (η * x) / B x ^ 3| := fun t x => by
    refine abs_flux_le ?_
    have h4 : A t ^ 2 + B x ^ 2 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero (hB0 x))).ne'
    rw [momentumFlux, hdt, hdx]
    field_simp
    ring
  have hw : ∀ (l : Filter ℝ), Tendsto (fun x => sinh (η * x) / cosh (η * x) ^ 3) l (𝓝 0) →
      Tendsto (fun x => ω * η * sinh (η * x) / B x ^ 3) l (𝓝 0) := fun l hl => by
    have h := hl.const_mul (η / ω ^ 2)
    rw [mul_zero] at h
    refine h.congr fun x => ?_
    have := (cosh_pos (η * x)).ne'
    simp only [hB]
    field_simp
  have htop := tendsto_id.const_mul_atTop (r := η) hη0
  have hbot : Tendsto (fun x : ℝ => η * x) atBot atBot := tendsto_id.const_mul_atBot hη0
  have hw1 := hw atTop ((tendsto_sinh_div_cosh_cube tendsto_tanh_atTop
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_cosh_atTop)).comp htop)
  have hw2 := hw atBot ((tendsto_sinh_div_cosh_cube tendsto_tanh_atBot
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_cosh_atBot)).comp hbot)
  exact energy_eq_initial (isSineGordon_breather hω hω0)
    (k := fun t => 16 * |A t * (η * ω * cos (ω * t))|) (by simp only [hA]; fun_prop) hflux hw1 hw2
    (hi.1.congr (Eventually.of_forall fun x => (hdens x).symm)) hval t

end PhysicsMath.ClassicalFieldTheory.Solitons

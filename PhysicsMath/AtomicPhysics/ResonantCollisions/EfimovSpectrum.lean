module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import PhysicsMath.AtomicPhysics.ResonantCollisions.EfimovExponent
public import PhysicsMath.Mathematics.InverseSquareForm
public import PhysicsMath.Mathematics.MacdonaldImaginary

/-!
# The Efimov effect: infinitely many bound states in a geometric series

The hyperradial function `f` of `EfimovExponent.lean` solves `f'' + f'/R + (s₀²/R²) f = -E f`, so
`g = √R f` obeys

`-g'' - ((s₀² + 1/4)/R²) g = E g`:

an attraction `-c/R²` with `c` above the critical value `1/4`.

* For every `N` and `R₀ > 0` the energy is negative on an `N`-dimensional space of functions that
  live beyond `R₀`. So whatever happens at short distances, the operator has infinitely many
  eigenvalues below `0` by the principle of minimum and maximum (this principle and the operator
  are not formalized here). For `c ≤ 1/4` the form is never negative.
* The solutions that decay are the multiples of `√R K_{is₀}(κR)`, `E = -κ²`. Near zero they
  oscillate in `ln R`, so a condition at short distances is needed:
  `g/√R - c cos(s₀ ln R + θ) → 0`. The angle `θ` is the three-body parameter. The energies with such
  a state are exactly `E₀ e^{2πn/s₀}`, `n ∈ ℤ`: with every state there is one whose energy is
  smaller by the factor `e^{2π/s₀}` and whose size is larger by `e^{π/s₀}` (Efimov). The energies
  accumulate at `0` and have no lower bound (Thomas's collapse): without the condition there is a
  decaying solution for every `E < 0`, so the contact interaction alone does not define the
  energies. In a real system the range of the forces cuts off the lowest states.

## Physical assumptions
- The hyperradial equation of `EfimovExponent.lean` (three identical bosons, `a = ±∞`, total angular
  momentum zero).
- Input: the condition at short distances with its angle `θ`; it summarizes the forces at distances
  of their range (an idealization of zero range).

## Not covered
The self-adjoint operator and the principle of minimum and maximum; finite scattering length;
short-range potentials (the first proof of the effect is Jafaev's); unequal masses; losses.

## Main definitions
- `IsRadialSolution`, `macdonaldWave`, `IsEfimovState`

## Main results
- `isRadialSolution_iff_hyperradial`, `isRadialSolution_zeroEnergy`
- `efimov_negative_directions`, `efimov_form_nonneg`
- `IsRadialSolution.eq_smul_macdonaldWave`: the decaying solutions
- `exists_efimov_energies`: **the geometric series**
- `IsEfimovState.rescale`, `efimov_energies_accumulate`, `efimov_energies_unbounded`

## References
- V. Efimov, *Energy levels arising from resonant two-body forces in a three-body system*,
  Phys. Lett. B **33**, 563 (1970)
- L. H. Thomas, *The Interaction Between a Neutron and a Proton and the Structure of H³*,
  Phys. Rev. **47**, 903 (1935)
- D. R. Jafaev, *On the theory of the discrete spectrum of the three-particle Schrödinger
  operator*, Math. USSR-Sb. **23**, 535 (1974) (not covered)
- T. Kraemer et al., *Evidence for Efimov quantum states in an ultracold gas of caesium atoms*,
  Nature **440**, 315 (2006)
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace PhysicsMath.AtomicPhysics.ResonantCollisions

open Mathematics

/-- `g` solves `-g'' - ((s² + 1/4)/R²) g = E g` on `R > 0`. -/
structure IsRadialSolution (s E : ℝ) (g : ℝ → ℝ) : Prop where
  /-- `g` is differentiable. -/
  hasDerivAt : ∀ R, 0 < R → HasDerivAt g (deriv g R) R
  /-- The equation. -/
  equation : ∀ R, 0 < R →
    HasDerivAt (deriv g) (-(E + (s ^ 2 + 1 / 4) / R ^ 2) * g R) R

variable {s E κ θ c R : ℝ} {g : ℝ → ℝ}

theorem isRadialSolution_of_hasDerivAt {g' : ℝ → ℝ} (h : ∀ R, 0 < R → HasDerivAt g (g' R) R)
    (h' : ∀ R, 0 < R → HasDerivAt g' (-(E + (s ^ 2 + 1 / 4) / R ^ 2) * g R) R) :
    IsRadialSolution s E g := by
  have e : ∀ R, 0 < R → deriv g =ᶠ[𝓝 R] g' := fun R hR => by
    filter_upwards [Ioi_mem_nhds hR] with x hx
    exact (h x hx).deriv
  exact ⟨fun R hR => (h R hR).differentiableAt.hasDerivAt,
    fun R hR => (h' R hR).congr_of_eventuallyEq (e R hR)⟩

theorem IsRadialSolution.const_mul (h : IsRadialSolution s E g) (μ : ℝ) :
    IsRadialSolution s E fun R => μ * g R :=
  isRadialSolution_of_hasDerivAt (g' := fun R => μ * deriv g R)
    (fun R hR => (h.hasDerivAt R hR).const_mul μ)
    fun R hR => ((h.equation R hR).const_mul μ).congr_deriv (by ring)

/-- **The hyperradial equation**: `g = √R f` solves the radial equation exactly if
`f'' + f'/R + (s²/R²) f = -E f`. -/
theorem isRadialSolution_iff_hyperradial {f f' f'' : ℝ → ℝ}
    (hf : ∀ R, 0 < R → HasDerivAt f (f' R) R) (hf' : ∀ R, 0 < R → HasDerivAt f' (f'' R) R) :
    IsRadialSolution s E (fun R => √R * f R)
      ↔ ∀ R, 0 < R → f'' R + f' R / R + s ^ 2 * f R / R ^ 2 = -E * f R := by
  set g' : ℝ → ℝ := fun R => 1 / (2 * √R) * f R + √R * f' R with hg'
  have d1 : ∀ R, 0 < R → HasDerivAt (fun R => √R * f R) (g' R) R := fun R hR =>
    (hasDerivAt_sqrt hR.ne').mul (hf R hR)
  have d2 : ∀ R, 0 < R → HasDerivAt g'
      (√R * (f'' R + f' R / R - f R / (4 * R ^ 2))) R := by
    intro R hR
    have h0 := (sqrt_pos.2 hR).ne'
    have h1 := (hasDerivAt_const R (1 : ℝ)).div ((hasDerivAt_sqrt hR.ne').const_mul 2)
      (mul_ne_zero two_ne_zero h0)
    refine ((h1.mul (hf R hR)).add ((hasDerivAt_sqrt hR.ne').mul (hf' R hR))).congr_deriv ?_
    have h2 : √R ^ 2 = R := sq_sqrt hR.le
    simp only [Pi.div_apply]
    have h3 := hR.ne'
    field_simp
    rw [show √R ^ 4 = R ^ 2 by rw [show √R ^ 4 = (√R ^ 2) ^ 2 by ring, h2], h2]
    ring
  have key : ∀ R, 0 < R → (√R * (f'' R + f' R / R - f R / (4 * R ^ 2))
      = -(E + (s ^ 2 + 1 / 4) / R ^ 2) * (√R * f R)
      ↔ f'' R + f' R / R + s ^ 2 * f R / R ^ 2 = -E * f R) := by
    intro R hR
    have h0 := (sqrt_pos.2 hR).ne'
    have e : √R * (f'' R + f' R / R - f R / (4 * R ^ 2))
        - -(E + (s ^ 2 + 1 / 4) / R ^ 2) * (√R * f R)
        = √R * ((f'' R + f' R / R + s ^ 2 * f R / R ^ 2) - -E * f R) := by
      ring
    rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right h0, sub_eq_zero]
  constructor
  · intro h R hR
    have e : deriv (fun R => √R * f R) =ᶠ[𝓝 R] g' := by
      filter_upwards [Ioi_mem_nhds hR] with x hx
      exact (d1 x hx).deriv
    have h1 := (h.equation R hR).congr_of_eventuallyEq e.symm
    exact (key R hR).1 ((d2 R hR).unique h1)
  · intro h
    exact isRadialSolution_of_hasDerivAt d1 fun R hR =>
      (d2 R hR).congr_deriv ((key R hR).2 (h R hR))

/-- At zero energy `√R cos(s ln R + θ)` is a solution: it oscillates infinitely often. -/
theorem isRadialSolution_zeroEnergy (s θ : ℝ) :
    IsRadialSolution s 0 fun R => √R * cos (s * log R + θ) := by
  have d : ∀ R, 0 < R → HasDerivAt (fun R => s * log R + θ) (s / R) R := fun R hR => by
    simpa [div_eq_mul_inv] using ((hasDerivAt_log hR.ne').const_mul s).add_const θ
  refine (isRadialSolution_iff_hyperradial (f := fun R => cos (s * log R + θ))
    (f' := fun R => -sin (s * log R + θ) * (s / R))
    (f'' := fun R => -(cos (s * log R + θ) * (s / R)) * (s / R)
      + -sin (s * log R + θ) * (-s / R ^ 2))
    (fun R hR => (d R hR).cos) fun R hR => ?_).2 fun R hR => ?_
  · have h1 := (hasDerivAt_const R s).div (hasDerivAt_id R) hR.ne'
    refine (((d R hR).sin).neg.mul h1).congr_deriv ?_
    simp only [id_eq, Pi.neg_apply, Pi.div_apply]
    ring
  · have := hR.ne'
    field_simp
    ring

/-! ### The quadratic form -/

/-- **Infinitely many negative directions**: the energy form of Efimov's attraction is negative on
spaces of any dimension, made of functions that vanish below any given distance. -/
theorem efimov_negative_directions (N : ℕ) {R₀ : ℝ} (hR : 0 < R₀) :
    ∃ g : Fin N → ℝ → ℝ, (∀ i, IsTestFunction R₀ (g i)) ∧
      Pairwise (fun i j => Disjoint (tsupport (g i)) (tsupport (g j))) ∧
      ∀ α : Fin N → ℝ, α ≠ 0 →
        inverseSquareForm (efimovNumber ^ 2 + 1 / 4) (fun x => ∑ i, α i * g i x) < 0 :=
  exists_inverseSquareForm_neg (by
    have := pow_pos efimovNumber_pos 2
    linarith) N hR

/-- Below the critical strength `1/4` the form is never negative (Hardy). -/
theorem efimov_form_nonneg (hc : c ≤ 1 / 4) (h : IsTestFunction 0 g) :
    0 ≤ inverseSquareForm c g :=
  inverseSquareForm_nonneg hc h

/-! ### The decaying solutions -/

/-- The solution `√R K_{is}(κR)` of energy `-κ²`. -/
noncomputable def macdonaldWave (s κ R : ℝ) : ℝ :=
  √R * macdonaldIm s (κ * R)

private theorem hasDerivAt_macdonald_scaled (s : ℝ) (hκ : 0 < κ) (hR : 0 < R) :
    HasDerivAt (fun R => macdonaldIm s (κ * R))
      (-macdonaldMoment s 1 (κ * R) * κ) R := by
  have h := (hasDerivAt_macdonaldIm s (mul_pos hκ hR)).comp R ((hasDerivAt_id R).const_mul κ)
  rwa [mul_one] at h

private theorem hasDerivAt_macdonaldWave (s : ℝ) (hκ : 0 < κ) (hR : 0 < R) :
    HasDerivAt (macdonaldWave s κ) (1 / (2 * √R) * macdonaldIm s (κ * R)
      + √R * (-macdonaldMoment s 1 (κ * R) * κ)) R :=
  (hasDerivAt_sqrt hR.ne').mul (hasDerivAt_macdonald_scaled s hκ hR)

theorem isRadialSolution_macdonaldWave (s : ℝ) (hκ : 0 < κ) :
    IsRadialSolution s (-κ ^ 2) (macdonaldWave s κ) := by
  refine (isRadialSolution_iff_hyperradial (f := fun R => macdonaldIm s (κ * R))
    (f' := fun R => -macdonaldMoment s 1 (κ * R) * κ)
    (f'' := fun R => macdonaldMoment s 2 (κ * R) * κ * κ)
    (fun R hR => hasDerivAt_macdonald_scaled s hκ hR) fun R hR => ?_).2 fun R hR => ?_
  · have h := (hasDerivAt_macdonaldMoment s 1 (mul_pos hκ hR)).comp R
      ((hasDerivAt_id R).const_mul κ)
    rw [mul_one] at h
    refine (h.neg.mul_const κ).congr_deriv ?_
    ring
  · have h := macdonaldIm_ode s (mul_pos hκ hR)
    have hR0 := hR.ne'
    have hκ0 := hκ.ne'
    have e : macdonaldMoment s 2 (κ * R) = macdonaldMoment s 1 (κ * R) / (κ * R)
        - (s ^ 2 / (κ * R) ^ 2 - 1) * macdonaldIm s (κ * R) := by
      rw [neg_div] at h
      linear_combination h
    rw [e]
    field_simp
    ring

private theorem exp_decay (s : ℝ) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x, 1 ≤ x → ‖macdonaldMoment s n x‖ ≤ C * exp (-(x - 1)) :=
  ⟨_, setIntegral_nonneg measurableSet_Ioi fun t _ =>
      mul_nonneg (pow_nonneg (cosh_pos t).le n) (exp_pos _).le,
    fun _ hx => norm_macdonaldMoment_le s n hx⟩

private theorem tendsto_sqrt_mul_moment (s : ℝ) (n : ℕ) (hκ : 0 < κ) :
    Tendsto (fun R => √R * macdonaldMoment s n (κ * R)) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exp_decay s n
  have hlim : Tendsto (fun R : ℝ => C * exp 1 * (R ^ (1 : ℝ) * exp (-κ * R))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 κ hκ).const_mul (C * exp 1)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (1 / κ)] with R h1 h2
  have hx : 1 ≤ κ * R := by
    have h := mul_le_mul_of_nonneg_left h2 hκ.le
    rwa [mul_one_div_cancel hκ.ne'] at h
  have hsq : √R ≤ R := by
    rw [sqrt_le_left (by linarith)]
    nlinarith
  rw [norm_mul, norm_of_nonneg (sqrt_nonneg R), rpow_one]
  refine (mul_le_mul hsq (hC _ hx) (norm_nonneg _) (by linarith)).trans_eq ?_
  rw [show -(κ * R - 1) = 1 + -κ * R by ring, exp_add]
  ring

theorem tendsto_macdonaldWave_atTop (s : ℝ) (hκ : 0 < κ) :
    Tendsto (macdonaldWave s κ) atTop (𝓝 0) :=
  tendsto_sqrt_mul_moment s 0 hκ

private theorem tendsto_deriv_macdonaldWave_atTop (s : ℝ) (hκ : 0 < κ) :
    Tendsto (deriv (macdonaldWave s κ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R => 1 / (2 * √R) * macdonaldIm s (κ * R)) atTop (𝓝 0) := by
    have a : Tendsto (fun R : ℝ => 1 / (2 * √R)) atTop (𝓝 0) := by
      have := tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.const_mul_atTop two_pos)
      refine this.congr fun R => ?_
      simp [one_div]
    have b := (tendsto_macdonaldIm_atTop s).comp (tendsto_id.const_mul_atTop hκ)
    simpa using a.mul b
  have h2 := (tendsto_sqrt_mul_moment s 1 hκ).const_mul (-κ)
  rw [mul_zero] at h2
  have h := h1.add h2
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [(hasDerivAt_macdonaldWave s hκ hR).deriv]
  ring

/-- A solution that decays at infinity has a derivative that decays too. -/
private theorem IsRadialSolution.tendsto_deriv (h : IsRadialSolution s E g)
    (h0 : Tendsto g atTop (𝓝 0)) : Tendsto (deriv g) atTop (𝓝 0) := by
  have h2 : Tendsto (fun R => -(E + (s ^ 2 + 1 / 4) / R ^ 2) * g R) atTop (𝓝 0) := by
    have a : Tendsto (fun R : ℝ => (s ^ 2 + 1 / 4) / R ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    simpa using ((a.const_add E).neg).mul h0
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.1 h0 (ε / 4) (by positivity)
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.1 h2 (ε / 4) (by positivity)
  refine ⟨max (max M₁ M₂) 1, fun R hR => ?_⟩
  have hR1 : M₁ ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hR2 : M₂ ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hR0 : 0 < R := one_pos.trans_le ((le_max_right _ _).trans hR)
  obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope g (deriv g) (lt_add_one R)
    (fun x hx => (h.hasDerivAt x (hR0.trans_le hx.1)).continuousAt.continuousWithinAt)
    fun x hx => h.hasDerivAt x (hR0.trans hx.1)
  rw [add_sub_cancel_left, div_one] at hξd
  obtain ⟨η, hη, hηd⟩ := exists_hasDerivAt_eq_slope (deriv g)
    (fun x => -(E + (s ^ 2 + 1 / 4) / x ^ 2) * g x) hξ.1
    (fun x hx => (h.equation x (hR0.trans_le hx.1)).continuousAt.continuousWithinAt)
    fun x hx => h.equation x (hR0.trans hx.1)
  have b1 := hM₁ R hR1
  have b2 := hM₁ (R + 1) (by linarith)
  have b3 := hM₂ η (hR2.trans hη.1.le)
  rw [Real.dist_eq, sub_zero] at b1 b2 b3 ⊢
  have hw : 0 < ξ - R := sub_pos.2 hξ.1
  have e : deriv g ξ - deriv g R = -(E + (s ^ 2 + 1 / 4) / η ^ 2) * g η * (ξ - R) := by
    rw [hηd, div_mul_cancel₀ _ hw.ne']
  have b4 : |deriv g ξ - deriv g R| ≤ ε / 4 := by
    rw [e, abs_mul, abs_of_pos hw]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [hξ.2])).trans b3.le
  have b5 : |deriv g ξ| < ε / 2 := by
    rw [hξd]
    exact (abs_sub _ _).trans_lt (by linarith)
  have b6 := abs_sub (deriv g ξ) (deriv g ξ - deriv g R)
  rw [sub_sub_cancel] at b6
  linarith

/-- A solution with `g = g' = 0` at one point vanishes on `R > 0`. -/
private theorem IsRadialSolution.eq_zero (h : IsRadialSolution s E g) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (h0 : g R₀ = 0) (h1 : deriv g R₀ = 0) (hR : 0 < R) : g R = 0 := by
  set a := min R R₀ / 2 with ha
  set b := max R R₀ + 1 with hb
  have ha0 : 0 < a := by
    have := lt_min hR hR₀
    positivity
  have haR : a < R := by
    have := min_le_left R R₀
    linarith
  have haR₀ : a < R₀ := by
    have := min_le_right R R₀
    linarith
  have hbR : R < b := by
    have := le_max_left R R₀
    linarith
  have hbR₀ : R₀ < b := by
    have := le_max_right R R₀
    linarith
  set q : ℝ → ℝ := fun x => -(E + (s ^ 2 + 1 / 4) / x ^ 2) with hq
  set M := |E| + (s ^ 2 + 1 / 4) / a ^ 2 with hM
  set v : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p => (p.2, q t * p.1) with hv
  have lip : ∀ t ∈ Ioo a b, LipschitzOnWith (max 1 M.toNNReal) (v t) univ := by
    intro t ht
    have ht0 : 0 < t := ha0.trans ht.1
    have hqt : |q t| ≤ M := by
      have h2 : (s ^ 2 + 1 / 4) / t ^ 2 ≤ (s ^ 2 + 1 / 4) / a ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos ha0 2)
          (pow_le_pow_left₀ ha0.le ht.1.le 2)
      simp only [hq, abs_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (show 0 ≤ (s ^ 2 + 1 / 4) / t ^ 2 by positivity)]
      exact add_le_add le_rfl h2
    refine (LipschitzWith.of_dist_le_mul fun p r => ?_).lipschitzOnWith
    rw [Prod.dist_eq, NNReal.coe_max, NNReal.coe_one]
    have first : dist p.1 r.1 ≤ dist p r := le_max_left _ _
    have second : dist p.2 r.2 ≤ dist p r := le_max_right _ _
    refine max_le (second.trans (le_mul_of_one_le_left dist_nonneg (le_max_left _ _))) ?_
    rw [dist_eq_norm, ← mul_sub, norm_mul, Real.norm_eq_abs, ← dist_eq_norm]
    exact mul_le_mul ((hqt.trans (Real.le_coe_toNNReal _)).trans (le_max_right _ _)) first
      dist_nonneg (le_trans zero_le_one (le_max_left _ _))
  have pair : ∀ t, 0 < t → HasDerivAt (fun x => (g x, deriv g x)) (v t (g t, deriv g t)) t :=
    fun t ht => (h.hasDerivAt t ht).prodMk (h.equation t ht)
  have zero : ∀ t, HasDerivAt (fun _ : ℝ => (0 : ℝ × ℝ)) (v t 0) t := fun t => by
    have e : v t 0 = 0 := by simp [hv, Prod.zero_eq_mk]
    rw [e]
    exact hasDerivAt_const t _
  have eq := ODE_solution_unique_of_mem_Icc (v := v) (s := fun _ => univ) (a := a) (b := b)
    (t₀ := R₀) (f := fun x => (g x, deriv g x)) (g := fun _ => 0) lip ⟨haR₀, hbR₀⟩
    (fun t ht => (pair t (ha0.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => pair t (ha0.trans ht.1)) (fun _ _ => mem_univ _) continuousOn_const
    (fun t _ => zero t) (fun _ _ => mem_univ _) (by simp [h0, h1, Prod.zero_eq_mk])
  exact congrArg Prod.fst (eq ⟨haR.le, hbR.le⟩)

/-- **The decaying solutions** of negative energy `-κ²` are the multiples of `√R K_{is}(κR)`. -/
theorem IsRadialSolution.eq_smul_macdonaldWave (hs : 0 < s) (hκ : 0 < κ)
    (h : IsRadialSolution s (-κ ^ 2) g) (h0 : Tendsto g atTop (𝓝 0)) :
    ∃ μ : ℝ, ∀ R, 0 < R → g R = μ * macdonaldWave s κ R := by
  have hw := isRadialSolution_macdonaldWave s hκ
  set w := macdonaldWave s κ with hwdef
  set W := fun R => g R * deriv w R - deriv g R * w R with hW
  have dW : ∀ R ∈ Ioi (0 : ℝ), HasDerivAt W 0 R := fun R hR =>
    (((h.hasDerivAt R hR).mul (hw.equation R hR)).sub
      ((h.equation R hR).mul (hw.hasDerivAt R hR))).congr_deriv (by ring)
  have const : ∀ x, 0 < x → ∀ y, 0 < y → W x = W y := fun x hx y hy =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun z hz => (dW z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (dW z hz).deriv) hx hy
  have W0 : ∀ x, 0 < x → W x = 0 := by
    intro x hx
    have lim : Tendsto W atTop (𝓝 0) := by
      have a := h0.mul (tendsto_deriv_macdonaldWave_atTop s hκ)
      have b := (h.tendsto_deriv h0).mul (tendsto_macdonaldWave_atTop s hκ)
      simpa using a.sub b
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) lim
    filter_upwards [eventually_gt_atTop 0] with y hy
    exact const x hx y hy
  obtain ⟨R₀, hpos, hR₀⟩ : ∃ R, 0 < w R ∧ 0 < R := by
    have := (tendsto_id.const_mul_atTop hκ).eventually (eventually_macdonaldIm_pos hs)
    obtain ⟨R, h1, h2⟩ := (this.and (eventually_gt_atTop 0)).exists
    exact ⟨R, mul_pos (sqrt_pos.2 h2) h1, h2⟩
  set μ := g R₀ / w R₀ with hμ
  refine ⟨μ, fun R hR => ?_⟩
  have diff : IsRadialSolution s (-κ ^ 2) fun R => g R - μ * w R :=
    isRadialSolution_of_hasDerivAt (g' := fun R => deriv g R - μ * deriv w R)
      (fun R hR => (h.hasDerivAt R hR).sub ((hw.hasDerivAt R hR).const_mul μ))
      fun R hR => ((h.equation R hR).sub ((hw.equation R hR).const_mul μ)).congr_deriv (by ring)
  have d0 : g R₀ - μ * w R₀ = 0 := by
    rw [hμ, div_mul_cancel₀ _ hpos.ne', sub_self]
  have d1 : deriv (fun R => g R - μ * w R) R₀ = 0 := by
    have e : deriv (fun R => g R - μ * w R) R₀ = deriv g R₀ - μ * deriv w R₀ :=
      ((h.hasDerivAt R₀ hR₀).sub ((hw.hasDerivAt R₀ hR₀).const_mul μ)).deriv
    have hW0 := W0 R₀ hR₀
    simp only [hW] at hW0
    rw [e, hμ]
    field_simp
    linear_combination -hW0
  exact sub_eq_zero.1 (diff.eq_zero (R := R) hR₀ d0 d1 hR)

/-- The decaying solutions are square integrable: they are normalizable states. -/
theorem integrableOn_sq_macdonaldWave (hs : 0 < s) (hκ : 0 < κ) :
    IntegrableOn (fun R => macdonaldWave s κ R ^ 2) (Ioi 0) := by
  obtain ⟨a, b, -, hab⟩ := exists_macdonaldIm_asymptotic hs
  have hcont : ContinuousOn (fun R => macdonaldWave s κ R ^ 2) (Ioi 0) := fun R hR =>
    ((hasDerivAt_macdonaldWave s hκ hR).continuousAt.pow 2).continuousWithinAt
  -- bounded near zero
  have near : ∀ᶠ x in 𝓝[>] (0 : ℝ), ‖macdonaldIm s x‖ ≤ 1 + |a| + |b| := by
    filter_upwards [Metric.tendsto_nhds.1 hab 1 one_pos] with x hx
    rw [dist_zero_right] at hx
    have h1 : ‖a * cos (s * log x) + b * sin (s * log x)‖ ≤ |a| + |b| := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul, Real.norm_eq_abs,
        Real.norm_eq_abs] <;> refine mul_le_of_le_one_right (abs_nonneg _) ?_
      · exact abs_cos_le_one _
      · exact abs_sin_le_one _
    have h2 := norm_add_le (macdonaldIm s x - (a * cos (s * log x) + b * sin (s * log x)))
      (a * cos (s * log x) + b * sin (s * log x))
    rw [sub_add_cancel] at h2
    linarith
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 near
  have hδ0 : (0 : ℝ) < δ := hδ
  set r := δ / κ with hr
  have hr0 : 0 < r := div_pos hδ0 hκ
  have small : IntegrableOn (fun R => macdonaldWave s κ R ^ 2) (Ioc 0 r) := by
    refine (integrableOn_const (C := r * (1 + |a| + |b|) ^ 2) (by simp)).mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun R hR => ?_)
    have hx : κ * R ∈ Ioc 0 δ := by
      refine ⟨mul_pos hκ hR.1, ?_⟩
      have h := mul_le_mul_of_nonneg_left hR.2 hκ.le
      rwa [hr, mul_div_cancel₀ _ hκ.ne'] at h
    have hb : ‖macdonaldIm s (κ * R)‖ ≤ 1 + |a| + |b| := hsub hx
    rw [macdonaldWave, mul_pow, sq_sqrt hR.1.le, norm_mul, norm_of_nonneg hR.1.le, norm_pow]
    exact mul_le_mul hR.2 (pow_le_pow_left₀ (norm_nonneg _) hb 2) (by positivity) hr0.le
  have far : IntegrableOn (fun R => macdonaldWave s κ R ^ 2) (Ioi r) := by
    refine integrable_of_isBigO_exp_neg (b := κ) hκ
      (hcont.mono fun R hR => hr0.trans_le hR) ?_
    obtain ⟨C, -, hC⟩ := exp_decay s 0
    refine Asymptotics.IsBigO.of_bound (C ^ 2 * exp 2) ?_
    have hlim : Tendsto (fun R : ℝ => R ^ (1 : ℝ) * exp (-κ * R)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 κ hκ
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (1 / κ),
      hlim.eventually_le_const one_pos] with R h0 h1 h2
    have hx : 1 ≤ κ * R := by
      have h := mul_le_mul_of_nonneg_left h1 hκ.le
      rwa [mul_one_div_cancel hκ.ne'] at h
    have hb : ‖macdonaldIm s (κ * R)‖ ≤ C * exp (-(κ * R - 1)) := hC _ hx
    rw [rpow_one] at h2
    rw [macdonaldWave, mul_pow, sq_sqrt h0.le, norm_mul, norm_of_nonneg h0.le, norm_pow,
      norm_of_nonneg (exp_pos _).le]
    have e : exp (-(κ * R - 1)) ^ 2 = exp 2 * (exp (-κ * R) * exp (-κ * R)) := by
      rw [sq, ← exp_add, ← exp_add, ← exp_add]
      ring_nf
    calc R * ‖macdonaldIm s (κ * R)‖ ^ 2 ≤ R * (C * exp (-(κ * R - 1))) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) h0.le
      _ = C ^ 2 * exp 2 * (R * exp (-κ * R)) * exp (-κ * R) := by
          rw [mul_pow, e]
          ring
      _ ≤ C ^ 2 * exp 2 * 1 * exp (-κ * R) := by gcongr
      _ = C ^ 2 * exp 2 * exp (-κ * R) := by rw [mul_one]
  rw [← Ioc_union_Ioi_eq_Ioi hr0.le]
  exact small.union far

/-! ### The geometric series -/

/-- **A bound state** with the condition at short distances: a solution of negative energy that
vanishes at infinity and behaves like `c √R cos(s ln R + θ)` near zero. -/
structure IsEfimovState (s θ c E : ℝ) (g : ℝ → ℝ) : Prop extends IsRadialSolution s E g where
  /-- The energy is negative. -/
  energy_neg : E < 0
  /-- The state is bound. -/
  decays : Tendsto g atTop (𝓝 0)
  /-- The condition at short distances. -/
  short : Tendsto (fun R => g R / √R - c * cos (s * log R + θ)) (𝓝[>] 0) (𝓝 0)

/-- A combination of `cos(st)` and `sin(st)` that vanishes at `-∞` vanishes. -/
private theorem eq_zero_of_tendsto_trig (hs : 0 < s) {P Q : ℝ}
    (h : Tendsto (fun R => P * cos (s * log R) + Q * sin (s * log R)) (𝓝[>] 0) (𝓝 0)) :
    P = 0 ∧ Q = 0 := by
  have at_seq : ∀ u : ℝ, P * cos u + Q * sin u = 0 := by
    intro u
    set R : ℕ → ℝ := fun n => exp ((u - n * (2 * π)) / s) with hR
    have hR0 : Tendsto R atTop (𝓝[>] 0) := by
      refine tendsto_exp_atBot_nhdsGT.comp (Tendsto.atBot_div_const hs ?_)
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (2 * π)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const two_pi_pos
      exact tendsto_atBot_add_const_left _ u (tendsto_neg_atTop_atBot.comp h1)
    have e : ∀ n, P * cos (s * log (R n)) + Q * sin (s * log (R n)) = P * cos u + Q * sin u := by
      intro n
      have h1 : s * log (R n) = u - n * (2 * π) := by
        rw [hR, log_exp, mul_div_cancel₀ _ hs.ne']
      rw [h1, cos_sub_nat_mul_two_pi, sin_sub_nat_mul_two_pi]
    have h2 := h.comp hR0
    simp only [Function.comp_def, e] at h2
    exact tendsto_nhds_unique tendsto_const_nhds h2
  have h1 := at_seq 0
  have h2 := at_seq (π / 2)
  simp only [cos_zero, sin_zero, cos_pi_div_two, sin_pi_div_two] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- For a fixed `s > 0`, the phase of the oscillation of `K_{is}` near zero. -/
private theorem exists_phase (hs : 0 < s) : ∃ r φ : ℝ, 0 < r ∧
    Tendsto (fun x => macdonaldIm s x - r * cos (s * log x - φ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a, b, hab, h⟩ := exists_macdonaldIm_asymptotic hs
  set z : ℂ := ⟨a, b⟩ with hz
  have hz0 : z ≠ 0 := by
    intro h0
    rcases hab with ha | hb
    · exact ha (congrArg Complex.re h0)
    · exact hb (congrArg Complex.im h0)
  refine ⟨‖z‖, z.arg, norm_pos_iff.2 hz0, h.congr fun x => ?_⟩
  have ha : ‖z‖ * cos z.arg = a := Complex.norm_mul_cos_arg z
  have hb : ‖z‖ * sin z.arg = b := Complex.norm_mul_sin_arg z
  rw [cos_sub, ← ha, ← hb]
  ring

/-- **A bound state of energy `-κ²` exists exactly if `sin(s ln κ - φ - θ) = 0`**, where `φ` is
the phase of `K_{is}`. -/
private theorem exists_state_iff (hs : 0 < s) (hc : c ≠ 0) {φ r : ℝ} (hr : 0 < r)
    (hφ : Tendsto (fun x => macdonaldIm s x - r * cos (s * log x - φ)) (𝓝[>] 0) (𝓝 0))
    (hκ : 0 < κ) :
    (∃ g, IsEfimovState s θ c (-κ ^ 2) g) ↔ sin (s * log κ - φ - θ) = 0 := by
  set ψ := s * log κ - φ with hψ
  have hmul : Tendsto (fun R => κ * R) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun R : ℝ => κ * R) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul κ
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with R hR using mul_pos hκ hR
  -- the behaviour of a multiple of the decaying solution near zero
  have short : ∀ μ : ℝ, ∀ g : ℝ → ℝ, (∀ R, 0 < R → g R = μ * macdonaldWave s κ R) →
      Tendsto (fun R => (g R / √R - c * cos (s * log R + θ))
        - ((μ * r * cos ψ - c * cos θ) * cos (s * log R)
          + (-(μ * r * sin ψ) + c * sin θ) * sin (s * log R))) (𝓝[>] 0) (𝓝 0) := by
    intro μ g hg
    have h := (hφ.comp hmul).const_mul μ
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with R hR
    have hR0 : (0 : ℝ) < R := hR
    have h1 : s * log (κ * R) - φ = s * log R + ψ := by
      rw [log_mul hκ.ne' hR0.ne', hψ]
      ring
    have h2 := (sqrt_pos.2 hR0).ne'
    simp only [Function.comp_apply]
    rw [hg R hR0, macdonaldWave, h1, cos_add, cos_add]
    field_simp
    ring
  have split : sin (ψ - θ) = sin ψ * cos θ - cos ψ * sin θ := sin_sub _ _
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨μ, hμ⟩ := hg.toIsRadialSolution.eq_smul_macdonaldWave hs hκ hg.decays
    have h := hg.short.sub (short μ g hμ)
    rw [sub_zero] at h
    have h' : Tendsto (fun R => (μ * r * cos ψ - c * cos θ) * cos (s * log R)
        + (-(μ * r * sin ψ) + c * sin θ) * sin (s * log R)) (𝓝[>] 0) (𝓝 0) :=
      h.congr fun R => by ring
    obtain ⟨p, q⟩ := eq_zero_of_tendsto_trig hs h'
    have : c * sin (ψ - θ) = 0 := by
      rw [split]
      linear_combination (-sin ψ) * p - cos ψ * q
    exact (mul_eq_zero.1 this).resolve_left hc
  · intro h
    rw [split] at h
    set μ := c * (cos ψ * cos θ + sin ψ * sin θ) / r with hμ
    have p : μ * r * cos ψ - c * cos θ = 0 := by
      rw [hμ, div_mul_cancel₀ _ hr.ne']
      linear_combination (-(c * sin ψ)) * h + (c * cos θ) * cos_sq_add_sin_sq ψ
    have q : -(μ * r * sin ψ) + c * sin θ = 0 := by
      rw [hμ, div_mul_cancel₀ _ hr.ne']
      linear_combination (-(c * cos ψ)) * h - (c * sin θ) * cos_sq_add_sin_sq ψ
    have sol := (isRadialSolution_macdonaldWave s hκ).const_mul μ
    have dec := (tendsto_macdonaldWave_atTop s hκ).const_mul μ
    rw [mul_zero] at dec
    refine ⟨fun R => μ * macdonaldWave s κ R, sol, neg_neg_of_pos (pow_pos hκ 2), dec, ?_⟩
    refine (short μ _ fun _ _ => rfl).congr fun R => ?_
    rw [p, q]
    ring

/-- **The energies of the bound states form a geometric series**: there is `E₀ < 0` such that a
bound state with the energy `E` exists exactly if `E = E₀ e^{2πn/s}` with an integer `n`. -/
theorem exists_efimov_energies (hs : 0 < s) (θ : ℝ) (hc : c ≠ 0) :
    ∃ E₀ < 0, ∀ E, (∃ g, IsEfimovState s θ c E g) ↔ ∃ n : ℤ, E = E₀ * exp (2 * π * n / s) := by
  obtain ⟨r, φ, hr, hφ⟩ := exists_phase hs
  refine ⟨-exp (2 * (φ + θ) / s), neg_neg_of_pos (exp_pos _), fun E => ?_⟩
  have value : ∀ n : ℤ, -exp (2 * (φ + θ) / s) * exp (2 * π * n / s)
      = -exp ((φ + θ + n * π) / s) ^ 2 := by
    intro n
    rw [neg_mul, ← exp_add, sq, ← exp_add]
    congr 2
    ring
  have phase : ∀ κ : ℝ, 0 < κ → (sin (s * log κ - φ - θ) = 0
      ↔ ∃ n : ℤ, κ = exp ((φ + θ + n * π) / s)) := by
    intro κ hκ
    rw [sin_eq_zero_iff]
    refine exists_congr fun n => ?_
    constructor
    · intro h
      have : log κ = (φ + θ + n * π) / s := by
        rw [eq_div_iff hs.ne']
        linarith
      rw [← this, exp_log hκ]
    · intro h
      rw [h, log_exp, mul_div_cancel₀ _ hs.ne']
      ring
  constructor
  · rintro ⟨g, hg⟩
    have hE := hg.energy_neg
    set κ := √(-E) with hκdef
    have hκ : 0 < κ := sqrt_pos.2 (neg_pos.2 hE)
    have hE' : E = -κ ^ 2 := by
      rw [hκdef, sq_sqrt (neg_pos.2 hE).le, neg_neg]
    obtain ⟨n, hn⟩ := (phase κ hκ).1 ((exists_state_iff hs hc hr hφ hκ).1 ⟨g, hE' ▸ hg⟩)
    exact ⟨n, by rw [value, ← hn, hE']⟩
  · rintro ⟨n, rfl⟩
    rw [value]
    exact (exists_state_iff hs hc hr hφ (exp_pos _)).2
      ((phase _ (exp_pos _)).2 ⟨n, rfl⟩)

/-- **The discrete scaling symmetry**: with a state of energy `E` there is one of energy
`E e^{-2π/s}`, larger in size by the factor `λ = e^{π/s}`. -/
theorem IsEfimovState.rescale (hs : 0 < s) (h : IsEfimovState s θ c E g) :
    IsEfimovState s θ c (E / exp (π / s) ^ 2)
      fun R => -√(exp (π / s)) * g (R / exp (π / s)) := by
  set l := exp (π / s) with hl
  have l0 : 0 < l := exp_pos _
  have d : ∀ R, 0 < R → HasDerivAt (fun R => -√l * g (R / l))
      (-√l * (deriv g (R / l) * (1 / l))) R := fun R hR =>
    (((h.hasDerivAt _ (div_pos hR l0)).comp R ((hasDerivAt_id R).div_const l))).const_mul _
  have sol : IsRadialSolution s (E / l ^ 2) fun R => -√l * g (R / l) := by
    refine isRadialSolution_of_hasDerivAt d fun R hR => ?_
    have h1 := ((((h.equation _ (div_pos hR l0)).comp R
      ((hasDerivAt_id R).div_const l))).mul_const (1 / l)).const_mul (-√l)
    refine h1.congr_deriv ?_
    have := l0.ne'
    have := hR.ne'
    field_simp
  refine ⟨sol, div_neg_of_neg_of_pos h.energy_neg (pow_pos l0 2), ?_, ?_⟩
  · have := (h.decays.comp (tendsto_id.atTop_div_const l0)).const_mul (-√l)
    rwa [mul_zero] at this
  · have hdiv : Tendsto (fun R => R / l) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun R : ℝ => R / l) (𝓝 0) (𝓝 0) := by
          simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).div_const l
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with R hR using div_pos hR l0
    have h1 := (h.short.comp hdiv).neg
    rw [neg_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with R hR
    have hR0 : (0 : ℝ) < R := hR
    have e : s * log (R / l) + θ = s * log R + θ - π := by
      rw [log_div hR0.ne' l0.ne', hl, log_exp, mul_sub, mul_div_cancel₀ _ hs.ne']
      ring
    have h2 := (sqrt_pos.2 hR0).ne'
    have h3 := (sqrt_pos.2 l0).ne'
    have h4 : √l ^ 2 = l := sq_sqrt l0.le
    simp only [Function.comp_apply]
    rw [e, cos_sub_pi, sqrt_div hR0.le]
    field_simp
    ring

/-- **The energies accumulate at zero** (Efimov). -/
theorem efimov_energies_accumulate (hs : 0 < s) (θ : ℝ) (hc : c ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ E g, IsEfimovState s θ c E g ∧ -ε < E := by
  obtain ⟨E₀, h0, h⟩ := exists_efimov_energies (c := c) hs θ hc
  have lim : Tendsto (fun n : ℕ => E₀ * exp (2 * π * ((-n : ℤ) : ℝ) / s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * -(2 * π / s)) atTop atBot :=
      tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg
        (neg_lt_zero.2 (div_pos two_pi_pos hs))
    have h2 := (tendsto_exp_atBot.comp h1).const_mul E₀
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply, Int.cast_neg, Int.cast_natCast]
    ring_nf
  obtain ⟨n, hn⟩ := (lim.eventually (Ioi_mem_nhds (neg_neg_of_pos hε))).exists
  obtain ⟨g, hg⟩ := (h _).2 ⟨-n, rfl⟩
  exact ⟨_, g, hg, hn⟩

/-- **The energies have no lower bound** (Thomas). -/
theorem efimov_energies_unbounded (hs : 0 < s) (θ : ℝ) (hc : c ≠ 0) (M : ℝ) :
    ∃ E g, IsEfimovState s θ c E g ∧ E < M := by
  obtain ⟨E₀, h0, h⟩ := exists_efimov_energies (c := c) hs θ hc
  have lim : Tendsto (fun n : ℕ => E₀ * exp (2 * π * ((n : ℤ) : ℝ) / s)) atTop atBot := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (2 * π / s)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos two_pi_pos hs)
    refine ((tendsto_exp_atTop.comp h1).const_mul_atTop_of_neg h0).congr fun n => ?_
    simp only [Function.comp_apply, Int.cast_natCast]
    ring_nf
  obtain ⟨n, hn⟩ := (lim.eventually_lt_atBot M).exists
  obtain ⟨g, hg⟩ := (h _).2 ⟨n, rfl⟩
  exact ⟨_, g, hg, hn⟩

/-- **Without a condition at short distances every negative energy has a normalizable state**: the
contact interaction alone does not determine the energies. -/
theorem exists_normalizable_solution (hs : 0 < s) (hE : E < 0) :
    ∃ g, IsRadialSolution s E g ∧ Tendsto g atTop (𝓝 0) ∧
      IntegrableOn (fun R => g R ^ 2) (Ioi 0) ∧ ∃ R, 0 < R ∧ g R ≠ 0 := by
  set κ := √(-E) with hκdef
  have hκ : 0 < κ := sqrt_pos.2 (neg_pos.2 hE)
  have hE' : E = -κ ^ 2 := by
    rw [hκdef, sq_sqrt (neg_pos.2 hE).le, neg_neg]
  refine ⟨macdonaldWave s κ, hE' ▸ isRadialSolution_macdonaldWave s hκ,
    tendsto_macdonaldWave_atTop s hκ, integrableOn_sq_macdonaldWave hs hκ, ?_⟩
  have := (tendsto_id.const_mul_atTop hκ).eventually (eventually_macdonaldIm_pos hs)
  obtain ⟨R, h1, h2⟩ := (this.and (eventually_gt_atTop 0)).exists
  exact ⟨R, h2, (mul_pos (sqrt_pos.2 h2) h1).ne'⟩

end PhysicsMath.AtomicPhysics.ResonantCollisions

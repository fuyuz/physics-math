module

public import PhysicsMath.Optics.NonlinearOptics.Schrodinger

/-!
# Instability of the constant wave, the Peregrine solution and dark solitons

For `σ = 1` the constant wave `√P e^{iPz}` is unstable: a modulation of frequency `Ω` grows as
`e^{gz}` with `g² = (Ω²/4)(4P - Ω²)`, the fastest at `Ω² = 2P` with `g = P`. The Peregrine
solution rises from the constant wave to three times its amplitude and vanishes again. For `σ = -1`
and `P ≥ 0` the linearized modes with `Ω ≠ 0` stay bounded, and there are dark solitons.

## Physical assumptions
Those of `Schrodinger.lean`. Stability is that of the **linearized** equation.

Not covered: the nonlinear stage of the instability, stability of the solitons.

## Main results
- `nls_perturbation`: what the linearized equation neglects
- `isLinearized_mode`, `growthRate_sq_le`: the instability for `σ = 1` and its largest rate
- `linearized_mode_invariant`: bounded modes for `σ = -1`
- `isNLS_peregrine`, `norm_peregrine_zero`, `tendsto_peregrine`
- `isNLS_darkSoliton`, `normSq_darkSoliton`

## References
- A. Hasegawa, F. Tappert, *Transmission of stationary nonlinear optical pulses in dispersive
  dielectric fibers. I. Anomalous dispersion*, Appl. Phys. Lett. **23**, 142 (1973)
- D. H. Peregrine, *Water waves, nonlinear Schrödinger equations and their solutions*, J. Aust.
  Math. Soc. B **25**, 16 (1983)
-/

@[expose] public section

open Complex Filter
open scoped Topology ContDiff ComplexConjugate

namespace PhysicsMath.Optics.NonlinearOptics

/-! ### Modulation of the constant wave -/

/-- **The linearization**: for `A = (√P + εw) e^{iPz}` the left side of the equation is
`e^{iPz}` times `ε (i w_z + (σ/2) w_tt + P (w + w̄))` plus terms of second and third order.
Here `wz`, `wtt` are the values of the derivatives of `w`. -/
theorem nls_perturbation (σ : ℝ) {P : ℝ} (hP : 0 ≤ P) (ε : ℝ) (w wz wtt e : ℂ) (he : normSq e = 1) :
    I * ((ε * wz) * e + (√P + ε * w) * (e * (I * P))) + σ / 2 * ((ε * wtt) * e)
        + normSq ((√P + ε * w) * e) * ((√P + ε * w) * e)
      = e * (ε * (I * wz + σ / 2 * wtt + P * (w + conj w))
          + ε ^ 2 * (√P * (2 * normSq w + w ^ 2)) + ε ^ 3 * (normSq w * w)) := by
  have hr : (√P : ℂ) ^ 2 = P := by rw [← ofReal_pow, Real.sq_sqrt hP]
  rw [map_mul, he, mul_one]
  simp only [normSq_eq_conj_mul_self, map_add, map_mul, conj_ofReal]
  linear_combination e * ((√P : ℂ) + ε * w) * P * I_sq + e * ((√P : ℂ) + 2 * ε * w + ε * conj w)
    * hr

/-- `u + iv` solves the equation **linearized** at the constant wave of intensity `P`:
`u_z = -(σ/2) v_tt`, `v_z = (σ/2) u_tt + 2Pu`. -/
structure IsLinearizedNLS (σ P : ℝ) (u v : ℝ → ℝ → ℝ) : Prop where
  /-- `u` is twice continuously differentiable in time. -/
  contDiff_u : ∀ z, ContDiff ℝ 2 (u z)
  /-- `v` is twice continuously differentiable in time. -/
  contDiff_v : ∀ z, ContDiff ℝ 2 (v z)
  /-- The equation of the real part. -/
  real : ∀ z t, HasDerivAt (fun z => u z t) (-(σ / 2) * deriv (deriv (v z)) t) z
  /-- The equation of the imaginary part. -/
  imag : ∀ z t, HasDerivAt (fun z => v z t) (σ / 2 * deriv (deriv (u z)) t + 2 * P * u z t) z

private theorem deriv_deriv_mul_cos (a Ω t : ℝ) :
    deriv (deriv fun t => a * Real.cos (Ω * t)) t = -(Ω ^ 2 * (a * Real.cos (Ω * t))) := by
  have u : ∀ t : ℝ, HasDerivAt (fun t => Ω * t) Ω t := fun t => by
    simpa using (hasDerivAt_id t).const_mul Ω
  have d1 : deriv (fun t => a * Real.cos (Ω * t)) = fun t => -(a * Ω) * Real.sin (Ω * t) := by
    funext s
    refine (((u s).cos).const_mul a).deriv.trans ?_
    ring
  rw [d1, (((u t).sin).const_mul (-(a * Ω))).deriv]
  ring

/-- **Modulations of the constant wave**: `u = a e^{gz} cos Ωt`, `v = b e^{gz} cos Ωt` solve the
linearized equation if `g a = (σΩ²/2) b` and `g b = (2P - σΩ²/2) a`. -/
theorem isLinearized_mode {σ P g Ω a b : ℝ} (h1 : g * a = σ * Ω ^ 2 / 2 * b)
    (h2 : g * b = (2 * P - σ * Ω ^ 2 / 2) * a) :
    IsLinearizedNLS σ P (fun z t => a * Real.exp (g * z) * Real.cos (Ω * t))
      (fun z t => b * Real.exp (g * z) * Real.cos (Ω * t)) := by
  have d : ∀ c z t : ℝ, HasDerivAt (fun z => c * Real.exp (g * z) * Real.cos (Ω * t))
      (c * (Real.exp (g * z) * g) * Real.cos (Ω * t)) z := by
    intro c z t
    have u : HasDerivAt (fun z => g * z) g z := by simpa using (hasDerivAt_id z).const_mul g
    exact ((u.exp).const_mul c).mul_const _
  refine ⟨fun z => by fun_prop, fun z => by fun_prop, fun z t => ?_, fun z t => ?_⟩
  · refine (d a z t).congr_deriv ?_
    rw [deriv_deriv_mul_cos]
    linear_combination Real.exp (g * z) * Real.cos (Ω * t) * h1
  · refine (d b z t).congr_deriv ?_
    rw [deriv_deriv_mul_cos]
    linear_combination Real.exp (g * z) * Real.cos (Ω * t) * h2

/-- **Instability for `σ = 1`**: for `0 < Ω² < 4P` there is a mode that grows as `e^{gz}` with
`g = (Ω/2)√(4P - Ω²) > 0`. -/
theorem exists_growing_mode {P Ω : ℝ} (hΩ : 0 < Ω) (h : Ω ^ 2 < 4 * P) :
    ∃ g b : ℝ, 0 < g ∧ g ^ 2 = Ω ^ 2 / 4 * (4 * P - Ω ^ 2) ∧
      IsLinearizedNLS 1 P (fun z t => 1 * Real.exp (g * z) * Real.cos (Ω * t))
        (fun z t => b * Real.exp (g * z) * Real.cos (Ω * t)) := by
  have h0 : 0 < 4 * P - Ω ^ 2 := by linarith
  set g := Ω / 2 * √(4 * P - Ω ^ 2) with hg
  have hg2 : g ^ 2 = Ω ^ 2 / 4 * (4 * P - Ω ^ 2) := by
    rw [hg, mul_pow, Real.sq_sqrt h0.le]
    ring
  refine ⟨g, 2 * g / Ω ^ 2, mul_pos (half_pos hΩ) (Real.sqrt_pos.2 h0), hg2,
    isLinearized_mode ?_ ?_⟩
  · field_simp
  · field_simp
    linear_combination 4 * hg2

/-- **The largest growth rate is `P`**, at `Ω² = 2P`. -/
theorem growthRate_sq_le (P Ω : ℝ) :
    Ω ^ 2 / 4 * (4 * P - Ω ^ 2) ≤ P ^ 2 ∧
      (Ω ^ 2 = 2 * P → Ω ^ 2 / 4 * (4 * P - Ω ^ 2) = P ^ 2) := by
  refine ⟨by nlinarith [sq_nonneg (Ω ^ 2 - 2 * P)], fun h => ?_⟩
  rw [h]
  ring

/-- **Stability for `σ = -1`**: the amplitudes of a solution `u = a(z) cos Ωt`,
`v = b(z) cos Ωt` satisfy `(Ω² + 4P) a² + Ω² b² = const`. For `P ≥ 0` and `Ω ≠ 0` this bounds
both. -/
theorem linearized_mode_invariant {P Ω : ℝ} {a b : ℝ → ℝ} (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b)
    (h : IsLinearizedNLS (-1) P (fun z t => a z * Real.cos (Ω * t))
      (fun z t => b z * Real.cos (Ω * t))) (z w : ℝ) :
    (Ω ^ 2 + 4 * P) * a z ^ 2 + Ω ^ 2 * b z ^ 2
      = (Ω ^ 2 + 4 * P) * a w ^ 2 + Ω ^ 2 * b w ^ 2 := by
  have da : ∀ z, deriv a z = -(Ω ^ 2 / 2) * b z := by
    intro z
    have e := h.real z 0
    rw [deriv_deriv_mul_cos] at e
    simp only [mul_zero, Real.cos_zero, mul_one] at e
    rw [e.deriv]
    ring
  have db : ∀ z, deriv b z = (Ω ^ 2 / 2 + 2 * P) * a z := by
    intro z
    have e := h.imag z 0
    rw [deriv_deriv_mul_cos] at e
    simp only [mul_zero, Real.cos_zero, mul_one] at e
    rw [e.deriv]
    ring
  have d : ∀ z, HasDerivAt (fun z => (Ω ^ 2 + 4 * P) * a z ^ 2 + Ω ^ 2 * b z ^ 2) 0 z := by
    intro z
    refine ((((ha z).hasDerivAt.pow 2).const_mul (Ω ^ 2 + 4 * P)).add
      (((hb z).hasDerivAt.pow 2).const_mul (Ω ^ 2))).congr_deriv ?_
    rw [da, db]
    push_cast
    ring
  exact is_const_of_deriv_eq_zero (fun z => (d z).differentiableAt) (fun z => (d z).deriv) z w

/-! ### The Peregrine solution -/

/-- The denominator `1 + 4t² + 4z²`. -/
private noncomputable def den (z t : ℝ) : ℝ := 1 + 4 * t ^ 2 + 4 * z ^ 2

private theorem den_pos (z t : ℝ) : 0 < den z t := by
  unfold den
  positivity

/-- **Peregrine's solution** `(1 - 4(1 + 2iz)/(1 + 4t² + 4z²)) e^{iz}`. -/
noncomputable def peregrine (z t : ℝ) : ℂ :=
  (1 - 4 * (1 + 2 * I * z) / ((1 + 4 * t ^ 2 + 4 * z ^ 2 : ℝ) : ℂ)) * exp (I * z)

/-- Peregrine's function solves the equation with `σ = 1`. -/
theorem isNLS_peregrine : IsNLS 1 peregrine := by
  have dc : ∀ z t : ℝ, ((den z t : ℝ) : ℂ) ≠ 0 := fun z t => ofReal_ne_zero.2 (den_pos z t).ne'
  have dz : ∀ z t : ℝ, HasDerivAt (fun z => ((den z t : ℝ) : ℂ)) (8 * z) z := by
    intro z t
    have : HasDerivAt (fun z => den z t) (8 * z) z := by
      refine (((hasDerivAt_pow 2 z).const_mul 4).const_add (1 + 4 * t ^ 2)).congr_deriv ?_
      push_cast
      ring
    simpa using this.ofReal_comp
  have dt : ∀ z t : ℝ, HasDerivAt (fun t => ((den z t : ℝ) : ℂ)) (8 * t) t := by
    intro z t
    have : HasDerivAt (fun t => den z t) (8 * t) t := by
      refine ((((hasDerivAt_pow 2 t).const_mul 4).const_add 1).add_const
        (4 * z ^ 2)).congr_deriv ?_
      push_cast
      ring
    simpa using this.ofReal_comp
  have ex : ∀ z : ℝ, HasDerivAt (fun z : ℝ => exp (I * z)) (exp (I * z) * I) z := by
    intro z
    simpa using ((hasDerivAt_id z).ofReal_comp.const_mul I).cexp
  refine isNLS_of_hasDerivAt
    (Az := fun z t => (-(8 * I * ((den z t : ℝ) : ℂ) - 4 * (1 + 2 * I * z) * (8 * z))
        / ((den z t : ℝ) : ℂ) ^ 2) * exp (I * z)
      + (1 - 4 * (1 + 2 * I * z) / ((den z t : ℝ) : ℂ)) * (exp (I * z) * I))
    (At := fun z t => 4 * (1 + 2 * I * z) * (8 * t) / ((den z t : ℝ) : ℂ) ^ 2 * exp (I * z))
    (Att := fun z t => (32 * (1 + 2 * I * z) / ((den z t : ℝ) : ℂ) ^ 2
      - 512 * (1 + 2 * I * z) * t ^ 2 / ((den z t : ℝ) : ℂ) ^ 3) * exp (I * z))
    (fun z t => ?_) (fun z => ?_) (fun z t => ?_) (fun z t => ?_) (fun z t => ?_)
  · have num : HasDerivAt (fun z : ℝ => 4 * (1 + 2 * I * z)) (8 * I) z := by
      refine ((((hasDerivAt_id z).ofReal_comp.const_mul (2 * I)).const_add 1).const_mul
        4).congr_deriv ?_
      simp only [ofReal_one]
      ring
    have q := (num.div (dz z t) (dc z t)).const_sub 1
    refine (q.mul (ex z)).congr_deriv ?_
    simp only [Pi.div_apply]
    ring
  · have r : ContDiff ℝ 2 fun t => den z t :=
      (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).add contDiff_const
    have h : ContDiff ℝ 2 fun t => ((den z t : ℝ) : ℂ) := ofRealCLM.contDiff.comp r
    exact (contDiff_const.sub (contDiff_const.mul (h.inv (dc z)))).mul contDiff_const
  · have q := (((dt z t).inv (dc z t)).const_mul (4 * (1 + 2 * I * z))).const_sub 1
    refine (q.mul_const (exp (I * z))).congr_deriv ?_
    ring
  · have num : HasDerivAt (fun t : ℝ => 4 * (1 + 2 * I * z) * (8 * t)) (32 * (1 + 2 * I * z))
        t := by
      refine (((hasDerivAt_id t).ofReal_comp.const_mul 8).const_mul
        (4 * (1 + 2 * I * z))).congr_deriv ?_
      simp only [ofReal_one]
      ring
    have q := num.div ((dt z t).pow 2) (pow_ne_zero 2 (dc z t))
    refine (q.mul_const (exp (I * z))).congr_deriv ?_
    have := dc z t
    simp only [Pi.pow_apply]
    field_simp
    ring
  · have n : normSq (exp (I * z)) = 1 := by
      rw [normSq_eq_norm_sq, norm_exp_I_mul_ofReal, one_pow]
    have f : peregrine z t = (1 - 4 * (1 + 2 * I * z) / ((den z t : ℝ) : ℂ)) * exp (I * z) := rfl
    have nd : (normSq (1 - 4 * (1 + 2 * I * z) / ((den z t : ℝ) : ℂ)) : ℂ)
        = (((den z t : ℝ) : ℂ) - 4 - 8 * I * z) * (((den z t : ℝ) : ℂ) - 4 + 8 * I * z)
          / ((den z t : ℝ) : ℂ) ^ 2 := by
      have := dc z t
      rw [normSq_eq_conj_mul_self]
      simp only [map_sub, map_one, map_div₀, map_mul, map_add, map_ofNat, conj_I, conj_ofReal]
      field_simp
      ring
    have d : ((den z t : ℝ) : ℂ) = 1 + 4 * t ^ 2 + 4 * z ^ 2 := by
      simp [den]
    have := dc z t
    rw [f, map_mul, n, mul_one, nd, ofReal_one]
    field_simp
    rw [d]
    ring_nf
    simp only [I_sq, I_pow_three]
    ring

/-- At the centre the amplitude is three times that of the constant wave. -/
theorem norm_peregrine_zero : ‖peregrine 0 0‖ = 3 := by
  have e : peregrine 0 0 = -3 := by
    simp [peregrine]
    norm_num
  rw [e, norm_neg]
  norm_num

/-- Far away, in `z` in either direction, the amplitude is that of the constant wave. -/
theorem tendsto_peregrine (t : ℝ) :
    Tendsto (fun z => ‖peregrine z t‖) (cocompact ℝ) (𝓝 1) := by
  have bound : ∀ z : ℝ, |z| ≥ 1 → ‖4 * (1 + 2 * I * z) / ((den z t : ℝ) : ℂ)‖ ≤ 3 / |z| := by
    intro z hz
    have hz0 : 0 < |z| := lt_of_lt_of_le one_pos hz
    have h1 : ‖4 * (1 + 2 * I * z)‖ ≤ 12 * |z| := by
      rw [norm_mul]
      have h2 : ‖1 + 2 * I * z‖ ≤ 1 + 2 * |z| := by
        refine (norm_add_le _ _).trans ?_
        simp
      have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
      rw [h4]
      linarith
    have h3 : 4 * |z| ^ 2 ≤ den z t := by
      rw [sq_abs, den]
      nlinarith [sq_nonneg t]
    rw [norm_div, norm_real, Real.norm_of_nonneg (den_pos z t).le,
      div_le_div_iff₀ (den_pos z t) hz0]
    have := mul_le_mul_of_nonneg_right h1 hz0.le
    nlinarith
  have abs : Tendsto (fun z : ℝ => |z|) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
  have small : Tendsto (fun z => 4 * (1 + 2 * I * z) / ((den z t : ℝ) : ℂ)) (cocompact ℝ)
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (abs.const_div_atTop 3)
    filter_upwards [abs.eventually_ge_atTop 1] with z hz using bound z hz
  have lim := (small.const_sub 1).norm
  rw [sub_zero, norm_one] at lim
  refine lim.congr fun z => ?_
  have f : peregrine z t = (1 - 4 * (1 + 2 * I * z) / ((den z t : ℝ) : ℂ)) * exp (I * z) := rfl
  rw [f, norm_mul, norm_exp_I_mul_ofReal, mul_one]

/-! ### Dark solitons -/

/-- The **dark soliton** `η (cos θ tanh(η cos θ (t - η sin θ z)) - i sin θ) e^{iη²z}`. -/
noncomputable def darkSoliton (η θ z t : ℝ) : ℂ :=
  η * (Real.cos θ * Real.tanh (η * Real.cos θ * (t - η * Real.sin θ * z)) - I * Real.sin θ)
    * exp (I * (η ^ 2 * z : ℝ))

/-- **The dark soliton** solves the equation with `σ = -1`. -/
theorem isNLS_darkSoliton (η θ : ℝ) : IsNLS (-1) (darkSoliton η θ) := by
  set k : ℝ := η * Real.cos θ with hk
  set v : ℝ := η * Real.sin θ with hv
  set T : ℝ → ℝ → ℝ := fun z t => Real.tanh (k * (t - v * z)) with hT
  set e : ℝ → ℂ := fun z => exp (I * (η ^ 2 * z : ℝ)) with he
  have ez : ∀ z, HasDerivAt e (e z * (I * η ^ 2)) z := by
    intro z
    have := (((hasDerivAt_id z).const_mul (η ^ 2)).ofReal_comp.const_mul I).cexp
    refine this.congr_deriv ?_
    simp only [he, id_eq, mul_one, ofReal_pow]
  have Tz : ∀ z t, HasDerivAt (fun z => T z t) ((1 - T z t ^ 2) * (k * -v)) z := by
    intro z t
    have u : HasDerivAt (fun z => k * (t - v * z)) (k * -v) z := by
      simpa using (((hasDerivAt_id z).const_mul v).const_sub t).const_mul k
    exact (PhysicsMath.Mathematics.hasDerivAt_tanh_one_sub_sq _).comp z u
  have Tt : ∀ z t, HasDerivAt (T z) ((1 - T z t ^ 2) * k) t := by
    intro z t
    have u : HasDerivAt (fun t => k * (t - v * z)) k t := by
      simpa using ((hasDerivAt_id t).sub_const (v * z)).const_mul k
    exact (PhysicsMath.Mathematics.hasDerivAt_tanh_one_sub_sq _).comp t u
  refine isNLS_of_hasDerivAt
    (Az := fun z t => η * (Real.cos θ * ((1 - T z t ^ 2) * (k * -v) : ℝ)) * e z
      + η * (Real.cos θ * T z t - I * Real.sin θ) * (e z * (I * η ^ 2)))
    (At := fun z t => η * (Real.cos θ * ((1 - T z t ^ 2) * k : ℝ)) * e z)
    (Att := fun z t => η * (Real.cos θ * ((-(2 * T z t * ((1 - T z t ^ 2) * k))) * k : ℝ)) * e z)
    (fun z t => ?_) (fun z => ?_) (fun z t => ?_) (fun z t => ?_) (fun z t => ?_)
  · exact (((((Tz z t).ofReal_comp).const_mul (Real.cos θ : ℂ)).sub_const _).const_mul
      (η : ℂ)).mul (ez z)
  · have h : ContDiff ℝ 2 (T z) := by
      have c : ContDiff ℝ 2 Real.tanh := by
        have : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
          funext Real.tanh_eq_sinh_div_cosh
        rw [this]
        exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'
      exact c.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    exact (contDiff_const.mul ((contDiff_const.mul (ofRealCLM.contDiff.comp h)).sub
      contDiff_const)).mul contDiff_const
  · exact (((((Tt z t).ofReal_comp).const_mul (Real.cos θ : ℂ)).sub_const _).const_mul
      (η : ℂ)).mul_const (e z)
  · have d : HasDerivAt (fun t => (1 - T z t ^ 2) * k) (-(2 * T z t * ((1 - T z t ^ 2) * k)) * k)
        t := by
      refine ((((Tt z t).pow 2).const_sub 1).mul_const k).congr_deriv ?_
      push_cast
      ring
    exact (((d.ofReal_comp).const_mul (Real.cos θ : ℂ)).const_mul (η : ℂ)).mul_const (e z)
  · have n : normSq (e z) = 1 := by
      rw [normSq_eq_norm_sq, he]
      simp only
      rw [norm_exp_I_mul_ofReal, one_pow]
    have f : darkSoliton η θ z t = η * (Real.cos θ * T z t - I * Real.sin θ) * e z := rfl
    have nd : normSq ((η : ℂ) * (Real.cos θ * T z t - I * Real.sin θ) * e z)
        = η ^ 2 * (Real.cos θ ^ 2 * T z t ^ 2 + Real.sin θ ^ 2) := by
      have h : (Real.cos θ : ℂ) * T z t - I * Real.sin θ
          = ((Real.cos θ * T z t : ℝ) : ℂ) + ((-Real.sin θ : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [map_mul, map_mul, n, normSq_ofReal, h, normSq_add_mul_I]
      ring
    have s : Complex.sin θ ^ 2 + Complex.cos θ ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
    rw [f, nd, hk, hv]
    push_cast
    linear_combination ((η : ℂ) ^ 3 * e z * (Complex.cos θ * T z t - I * Complex.sin θ)) * I_sq
      + ((η : ℂ) ^ 3 * e z * (Complex.cos θ * T z t - I * Complex.sin θ)) * s

/-- **The depth of the dark soliton**: `|A|² = η²(1 - cos²θ sech²(…))`. -/
theorem normSq_darkSoliton (η θ z t : ℝ) :
    normSq (darkSoliton η θ z t)
      = η ^ 2 * (1 - Real.cos θ ^ 2
        * (Real.cosh (η * Real.cos θ * (t - η * Real.sin θ * z)))⁻¹ ^ 2) := by
  set x := η * Real.cos θ * (t - η * Real.sin θ * z) with hx
  have h : (Real.cos θ : ℂ) * Real.tanh x - I * Real.sin θ
      = ((Real.cos θ * Real.tanh x : ℝ) : ℂ) + ((-Real.sin θ : ℝ) : ℂ) * I := by
    push_cast
    ring
  have n : normSq (exp (I * (η ^ 2 * z : ℝ))) = 1 := by
    rw [normSq_eq_norm_sq, norm_exp_I_mul_ofReal, one_pow]
  have t2 : Real.tanh x ^ 2 = 1 - (Real.cosh x)⁻¹ ^ 2 := by
    have c := (Real.cosh_pos x).ne'
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination -Real.cosh_sq_sub_sinh_sq x
  rw [darkSoliton, ← hx, map_mul, map_mul, n, mul_one, normSq_ofReal, h, normSq_add_mul_I]
  linear_combination η ^ 2 * Real.cos θ ^ 2 * t2 + η ^ 2 * Real.sin_sq_add_cos_sq θ

end PhysicsMath.Optics.NonlinearOptics

module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import PhysicsMath.Mathematics.AutonomousUniqueness
public import PhysicsMath.Mathematics.ConstantOfDerivZero
public import PhysicsMath.Mathematics.Tanhc
public import PhysicsMath.Optics.Beams.Paraxial

/-!
# The nonlinear Schrödinger equation and its solitons

The envelope of a light pulse in a fibre, or of a narrow beam in a Kerr medium, obeys
`i A_z + (σ/2) A_tt + |A|² A = 0` in dimensionless variables, `σ = ±1`. For `σ = 1` it has the
soliton `η sech(η(t - vz)) e^{i(vt + (η² - v²)z/2)}`.

## Physical assumptions
The **paraxial equation** (slowly varying envelope) is an input, an approximation of the wave
equation. For a beam, `U = A e^{ikz}` in `ΔU + k²U + γ|U|²U = 0` satisfies the equation up to
the single term `∂_z² A` (`helmholtz_defect_nonlinear`). For pulses in a fibre `z` is the length
along the fibre, `t` the time in the frame that moves with the group velocity, and `σ` the sign of
the anomalous (`+1`) or normal (`-1`) dispersion.

Not covered: existence and uniqueness for general initial data, several solitons.

## Main results
- `helmholtz_defect_nonlinear`: what the paraxial equation neglects
- `IsNLS.galilean`: a Galilean symmetry
- `isNLS_soliton`: the bright soliton
- `eq_soliton_of_stationary`: every stationary real profile that tends to zero with its derivative
  is `±η sech` or `0`

## References
- A. Hasegawa, F. Tappert, *Transmission of stationary nonlinear optical pulses in dispersive
  dielectric fibers. I. Anomalous dispersion*, Appl. Phys. Lett. **23**, 142 (1973)
- P. L. Kelley, *Self-Focusing of Optical Beams*, Phys. Rev. Lett. **15**, 1005 (1965)
-/

@[expose] public section

open Complex Filter PhysicsMath.Mathematics PhysicsMath.Optics.Beams
open PhysicsMath.Optics.Diffraction
open scoped Topology ContDiff ComplexConjugate

namespace PhysicsMath.Optics.NonlinearOptics

/-- **What the paraxial approximation neglects**: if `2ik ∂_z A + Δ_⊥ A + γ|A|²A = 0`, then
`U = A e^{ikz}` satisfies `ΔU + k²U + γ|U|²U = e^{ikz} ∂_z² A`. -/
theorem helmholtz_defect_nonlinear {k γ : ℝ} {A : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ}
    (hA : ContDiffAt ℝ 2 A x)
    (h : 2 * I * k * partialDeriv 2 A x + partialDeriv 0 (partialDeriv 0 A) x
      + partialDeriv 1 (partialDeriv 1 A) x + γ * normSq (A x) * A x = 0) :
    vecLaplacian (fun y => A y * planeWaveZ k y) x + (k : ℂ) ^ 2 * (A x * planeWaveZ k x)
        + γ * normSq (A x * planeWaveZ k x) * (A x * planeWaveZ k x)
      = planeWaveZ k x * partialDeriv 2 (partialDeriv 2 A) x := by
  have n : normSq (planeWaveZ k x) = 1 := by
    rw [normSq_eq_norm_sq, planeWaveZ, Complex.norm_exp]
    simp
  rw [vecLaplacian_mul_planeWaveZ k hA, vecLaplacian, Fin.sum_univ_three, map_mul, n, mul_one]
  linear_combination planeWaveZ k x * h

/-- `A(z, t)` solves the **nonlinear Schrödinger equation** `i A_z + (σ/2) A_tt + |A|² A = 0`. -/
structure IsNLS (σ : ℝ) (A : ℝ → ℝ → ℂ) : Prop where
  /-- `A` is differentiable along the propagation. -/
  differentiable_z : ∀ t, Differentiable ℝ fun z => A z t
  /-- `A` is twice continuously differentiable in time. -/
  contDiff_t : ∀ z, ContDiff ℝ 2 (A z)
  /-- The equation. -/
  equation : ∀ z t, I * deriv (fun z => A z t) z + σ / 2 * deriv (deriv (A z)) t
    + normSq (A z t) * A z t = 0

/-- To check the equation it suffices to give the derivatives. -/
theorem isNLS_of_hasDerivAt {σ : ℝ} {A Az At Att : ℝ → ℝ → ℂ}
    (hz : ∀ z t, HasDerivAt (fun z => A z t) (Az z t) z)
    (hc : ∀ z, ContDiff ℝ 2 (A z)) (ht : ∀ z t, HasDerivAt (A z) (At z t) t)
    (htt : ∀ z t, HasDerivAt (At z) (Att z t) t)
    (he : ∀ z t, I * Az z t + σ / 2 * Att z t + normSq (A z t) * A z t = 0) : IsNLS σ A := by
  refine ⟨fun t z => (hz z t).differentiableAt, hc, fun z t => ?_⟩
  have e : deriv (A z) = At z := funext fun t => (ht z t).deriv
  rw [(hz z t).deriv, e, (htt z t).deriv]
  exact he z t

/-- **Galilean symmetry**: with `σ² = 1`, `A(z, t - vz) e^{iσ(vt - v²z/2)}` is again a
solution. -/
theorem IsNLS.galilean {σ : ℝ} (hσ : σ ^ 2 = 1) {A : ℝ → ℝ → ℂ} (h : IsNLS σ A)
    (hA : ContDiff ℝ 2 fun p : ℝ × ℝ => A p.1 p.2) (v : ℝ) :
    IsNLS σ fun z t => A z (t - v * z) * exp (I * (σ * (v * t - v ^ 2 * z / 2) : ℝ)) := by
  set F : ℝ × ℝ → ℂ := fun p => A p.1 p.2 with hF
  have hFd : Differentiable ℝ F := hA.differentiable two_ne_zero
  set e : ℝ → ℝ → ℂ := fun z t => exp (I * (σ * (v * t - v ^ 2 * z / 2) : ℝ)) with he
  have hs : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have ez : ∀ z t, HasDerivAt (fun z => e z t) (e z t * (-(I * σ * v ^ 2 / 2))) z := by
    intro z t
    have := ((((((hasDerivAt_id z).const_mul (v ^ 2)).div_const 2).const_sub
      (v * t)).const_mul σ).ofReal_comp.const_mul I).cexp
    refine this.congr_deriv ?_
    simp only [he, id_eq]
    push_cast
    ring
  have et : ∀ z t, HasDerivAt (e z) (e z t * (I * σ * v)) t := by
    intro z t
    have := (((((hasDerivAt_id t).const_mul v).sub_const
      (v ^ 2 * z / 2)).const_mul σ).ofReal_comp.const_mul I).cexp
    refine this.congr_deriv ?_
    simp only [he, id_eq]
    push_cast
    ring
  -- the derivatives of `A` along the moving line
  have Az : ∀ z s, HasDerivAt (fun z => A z s) (fderiv ℝ F (z, s) (1, 0)) z := by
    intro z s
    have inner : HasDerivAt (fun x : ℝ => (x, s)) ((1 : ℝ), (0 : ℝ)) z :=
      (hasDerivAt_id z).prodMk (hasDerivAt_const z s)
    exact (hFd (z, s)).hasFDerivAt.comp_hasDerivAt z inner
  have At : ∀ z s, HasDerivAt (A z) (fderiv ℝ F (z, s) (0, 1)) s := by
    intro z s
    have inner : HasDerivAt (fun x : ℝ => (z, x)) ((0 : ℝ), (1 : ℝ)) s :=
      (hasDerivAt_const s z).prodMk (hasDerivAt_id s)
    exact (hFd (z, s)).hasFDerivAt.comp_hasDerivAt s inner
  have dAt : ∀ z s, HasDerivAt (deriv (A z)) (deriv (deriv (A z)) s) s := fun z s =>
    (((h.contDiff_t z).deriv' (n := 1)).differentiable one_ne_zero s).hasDerivAt
  have move : ∀ z t, HasDerivAt (fun z => A z (t - v * z))
      (deriv (fun z => A z (t - v * z)) z) z ∧ deriv (fun z => A z (t - v * z)) z
        = deriv (fun w => A w (t - v * z)) z - v * deriv (A z) (t - v * z) := by
    intro z t
    have inner : HasDerivAt (fun z => (z, t - v * z)) ((1 : ℝ), -v) z := by
      refine (hasDerivAt_id z).prodMk ?_
      simpa using ((hasDerivAt_id z).const_mul v).const_sub t
    have d := (hFd (z, t - v * z)).hasFDerivAt.comp_hasDerivAt z inner
    have split : ((1 : ℝ), -v) = (1, 0) + (-v) • ((0 : ℝ), (1 : ℝ)) := by simp
    refine ⟨d.differentiableAt.hasDerivAt, ?_⟩
    refine d.deriv.trans ?_
    rw [split, map_add, map_smul, (Az _ _).deriv, (At _ _).deriv, neg_smul, real_smul,
      ← sub_eq_add_neg]
  refine isNLS_of_hasDerivAt
    (Az := fun z t => (deriv (fun w => A w (t - v * z)) z - v * deriv (A z) (t - v * z)) * e z t
      + A z (t - v * z) * (e z t * (-(I * σ * v ^ 2 / 2))))
    (At := fun z t => deriv (A z) (t - v * z) * e z t + A z (t - v * z) * (e z t * (I * σ * v)))
    (Att := fun z t => deriv (deriv (A z)) (t - v * z) * e z t
      + deriv (A z) (t - v * z) * (e z t * (I * σ * v))
      + (deriv (A z) (t - v * z) * (e z t * (I * σ * v))
        + A z (t - v * z) * (e z t * (I * σ * v) * (I * σ * v))))
    (fun z t => ?_) (fun z => ?_) (fun z t => ?_) (fun z t => ?_) (fun z t => ?_)
  · have m := (move z t).1
    rw [(move z t).2] at m
    exact m.mul (ez z t)
  · have h1 : ContDiff ℝ 2 fun t => A z (t - v * z) :=
      (h.contDiff_t z).comp (contDiff_id.sub contDiff_const)
    have h2 : ContDiff ℝ 2 (e z) := by
      have r : ContDiff ℝ 2 fun t : ℝ => σ * (v * t - v ^ 2 * z / 2) :=
        contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const)
      exact (contDiff_const.mul (ofRealCLM.contDiff.comp r)).cexp
    exact h1.mul h2
  · exact ((At z _).differentiableAt.hasDerivAt.comp_sub_const t (v * z)).mul (et z t)
  · exact (((dAt z _).comp_sub_const t (v * z)).mul (et z t)).add
      (((At z _).differentiableAt.hasDerivAt.comp_sub_const t (v * z)).mul
        ((et z t).mul_const _))
  · have eq := h.equation z (t - v * z)
    have n : normSq (e z t) = 1 := by
      rw [normSq_eq_norm_sq, he]
      simp only
      rw [norm_exp_I_mul_ofReal, one_pow]
    rw [map_mul, n, mul_one]
    linear_combination e z t * eq + (e z t * I * v * deriv (A z) (t - v * z)
      + e z t * A z (t - v * z) * σ * v ^ 2 * I ^ 2 / 2) * hs

/-! ### Solitons -/

/-- The standing soliton `η sech(ηt) e^{iη²z/2}`. -/
noncomputable def standingSoliton (η z t : ℝ) : ℂ :=
  ((η * (Real.cosh (η * t))⁻¹ : ℝ) : ℂ) * exp (I * (η ^ 2 * z / 2 : ℝ))

private theorem hasDerivAt_sech_mul (η t : ℝ) :
    HasDerivAt (fun t => η * (Real.cosh (η * t))⁻¹)
      (-(η ^ 2 * Real.tanh (η * t) * (Real.cosh (η * t))⁻¹)) t := by
  have u : HasDerivAt (fun t => η * t) η t := by simpa using (hasDerivAt_id t).const_mul η
  refine (((hasDerivAt_inv_cosh _).comp t u).const_mul η).congr_deriv ?_
  ring

private theorem hasDerivAt_sech_mul' (η t : ℝ) :
    HasDerivAt (fun t => -(η ^ 2 * Real.tanh (η * t) * (Real.cosh (η * t))⁻¹))
      (η ^ 2 * (η * (Real.cosh (η * t))⁻¹) - 2 * (η * (Real.cosh (η * t))⁻¹) ^ 3) t := by
  have u : HasDerivAt (fun t => η * t) η t := by simpa using (hasDerivAt_id t).const_mul η
  have a := (hasDerivAt_tanh_one_sub_sq _).comp t u
  have b := (hasDerivAt_inv_cosh _).comp t u
  refine ((a.const_mul (η ^ 2)).mul b).neg.congr_deriv ?_
  have c := (Real.cosh_pos (η * t)).ne'
  have id : Real.tanh (η * t) ^ 2 = 1 - (Real.cosh (η * t))⁻¹ ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination -Real.cosh_sq_sub_sinh_sq (η * t)
  simp only [Function.comp_apply]
  linear_combination 2 * η ^ 3 * (Real.cosh (η * t))⁻¹ * id

/-- **The standing soliton** solves the equation with `σ = 1`. -/
theorem isNLS_standingSoliton (η : ℝ) : IsNLS 1 (standingSoliton η) := by
  set e : ℝ → ℂ := fun z => exp (I * (η ^ 2 * z / 2 : ℝ)) with he
  have ez : ∀ z, HasDerivAt e (e z * (I * η ^ 2 / 2)) z := by
    intro z
    have := ((((hasDerivAt_id z).const_mul (η ^ 2)).div_const 2).ofReal_comp.const_mul I).cexp
    refine this.congr_deriv ?_
    simp only [he, id_eq]
    push_cast
    ring
  refine isNLS_of_hasDerivAt
    (Az := fun z t => ((η * (Real.cosh (η * t))⁻¹ : ℝ) : ℂ) * (e z * (I * η ^ 2 / 2)))
    (At := fun z t => ((-(η ^ 2 * Real.tanh (η * t) * (Real.cosh (η * t))⁻¹) : ℝ) : ℂ) * e z)
    (Att := fun z t => ((η ^ 2 * (η * (Real.cosh (η * t))⁻¹)
      - 2 * (η * (Real.cosh (η * t))⁻¹) ^ 3 : ℝ) : ℂ) * e z)
    (fun z t => (ez z).const_mul _) (fun z => ?_)
    (fun z t => (hasDerivAt_sech_mul η t).ofReal_comp.mul_const _)
    (fun z t => (hasDerivAt_sech_mul' η t).ofReal_comp.mul_const _) (fun z t => ?_)
  · have h : ContDiff ℝ 2 fun t => η * (Real.cosh (η * t))⁻¹ :=
      contDiff_const.mul ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).inv
        fun t => (Real.cosh_pos _).ne')
    exact (ofRealCLM.contDiff.comp h).mul contDiff_const
  · have n : normSq (e z) = 1 := by
      rw [normSq_eq_norm_sq, he]
      simp only
      rw [norm_exp_I_mul_ofReal, one_pow]
    have f : standingSoliton η z t = ((η * (Real.cosh (η * t))⁻¹ : ℝ) : ℂ) * e z := rfl
    rw [f, map_mul, n, mul_one, normSq_ofReal]
    push_cast
    linear_combination ((η : ℂ) ^ 3 * (Complex.cosh (η * t))⁻¹ * e z / 2) * I_sq

/-- The **bright soliton** with the amplitude `η` and the velocity `v`. -/
noncomputable def soliton (η v z t : ℝ) : ℂ :=
  ((η * (Real.cosh (η * (t - v * z)))⁻¹ : ℝ) : ℂ)
    * exp (I * (v * t + (η ^ 2 - v ^ 2) * z / 2 : ℝ))

/-- **The bright soliton** solves the equation with `σ = 1`. -/
theorem isNLS_soliton (η v : ℝ) : IsNLS 1 (soliton η v) := by
  have hc : ContDiff ℝ 2 fun p : ℝ × ℝ => standingSoliton η p.1 p.2 := by
    have h : ContDiff ℝ 2 fun p : ℝ × ℝ => η * (Real.cosh (η * p.2))⁻¹ :=
      contDiff_const.mul ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_snd)).inv
        fun p => (Real.cosh_pos _).ne')
    have g : ContDiff ℝ 2 fun p : ℝ × ℝ => η ^ 2 * p.1 / 2 :=
      (contDiff_const.mul contDiff_fst).div_const 2
    exact (ofRealCLM.contDiff.comp h).mul (contDiff_const.mul (ofRealCLM.contDiff.comp g)).cexp
  have e : soliton η v = fun z t => standingSoliton η z (t - v * z)
      * exp (I * ((1 : ℝ) * (v * t - v ^ 2 * z / 2) : ℝ)) := by
    funext z t
    rw [soliton, standingSoliton, mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  rw [e]
  exact (isNLS_standingSoliton η).galilean (one_pow 2) hc v

/-! ### All stationary profiles -/

/-- The equation `f'' = 2κf - 2f³` of a stationary profile, as a system. -/
private noncomputable def profileField (κ : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.2, 2 * κ * w.1 - 2 * w.1 ^ 3)

private theorem contDiff_profileField (κ : ℝ) : ContDiff ℝ 1 (profileField κ) :=
  contDiff_snd.prodMk ((contDiff_const.mul contDiff_fst).sub
    (contDiff_const.mul (contDiff_fst.pow 3)))

/-- A stationary solution `f(t) e^{iκz}` with a real profile obeys `f'' = 2κf - 2f³`. -/
theorem IsNLS.profile_equation {κ : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (h : IsNLS 1 fun z t => (f t : ℂ) * exp (I * (κ * z : ℝ))) (t : ℝ) :
    deriv (deriv f) t = 2 * κ * f t - 2 * f t ^ 3 := by
  have eq := h.equation 0 t
  have hz : HasDerivAt (fun z : ℝ => (f t : ℂ) * exp (I * (κ * z : ℝ))) (f t * (I * κ)) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul κ).ofReal_comp.const_mul I).cexp).const_mul
      (f t : ℂ)
    simpa using this
  have d1 : ∀ s, HasDerivAt f (deriv f s) s := fun s =>
    (hf.differentiable two_ne_zero s).hasDerivAt
  have d2 : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
    ((hf.deriv' (n := 1)).differentiable one_ne_zero t).hasDerivAt
  have e0 : (fun t => (f t : ℂ) * exp (I * (κ * (0 : ℝ) : ℝ))) = fun t => (f t : ℂ) := by
    simp
  have e1 : deriv (fun t => (f t : ℂ)) = fun t => ((deriv f t : ℝ) : ℂ) :=
    funext fun s => (d1 s).ofReal_comp.deriv
  rw [hz.deriv, e0, e1, d2.ofReal_comp.deriv] at eq
  simp only [mul_zero, ofReal_zero, exp_zero, mul_one, normSq_ofReal, ofReal_one] at eq
  have : ((deriv (deriv f) t : ℝ) : ℂ) = ((2 * κ * f t - 2 * f t ^ 3 : ℝ) : ℂ) := by
    push_cast at eq ⊢
    linear_combination 2 * eq - 2 * (f t : ℂ) * κ * I_sq
  exact_mod_cast this

/-- **All stationary profiles**: a real profile `f` of a stationary solution that tends to zero
together with its derivative at one end is zero, or `κ > 0` and `f = ±η sech(η(t - t₀))` with
`η = √(2κ)`. -/
theorem eq_soliton_of_stationary {κ : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (h : IsNLS 1 fun z t => (f t : ℂ) * exp (I * (κ * z : ℝ))) {l : Filter ℝ}
    (hl : l = atTop ∨ l = atBot) (h0 : Tendsto f l (𝓝 0)) (h1 : Tendsto (deriv f) l (𝓝 0)) :
    f = 0 ∨ 0 < κ ∧ ∃ t₀ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      f = fun t => ε * (√(2 * κ) * (Real.cosh (√(2 * κ) * (t - t₀)))⁻¹) := by
  have eq := IsNLS.profile_equation hf h
  have d1 : ∀ s, HasDerivAt f (deriv f s) s := fun s =>
    (hf.differentiable two_ne_zero s).hasDerivAt
  have d2 : ∀ s, HasDerivAt (deriv f) (2 * κ * f s - 2 * f s ^ 3) s := fun s =>
    eq s ▸ ((hf.deriv' (n := 1)).differentiable one_ne_zero s).hasDerivAt
  have flow : ∀ s, HasDerivAt (fun s => (f s, deriv f s))
      (profileField κ (f s, deriv f s)) s := fun s => (d1 s).prodMk (d2 s)
  have first : ∀ s, deriv f s ^ 2 = 2 * κ * f s ^ 2 - f s ^ 4 := by
    have d : ∀ s, HasDerivAt (fun s => deriv f s ^ 2 - 2 * κ * f s ^ 2 + f s ^ 4) 0 s := by
      intro s
      refine ((((d2 s).pow 2).sub (((d1 s).pow 2).const_mul (2 * κ))).add
        ((d1 s).pow 4)).congr_deriv ?_
      push_cast
      ring
    intro s
    have c : ∀ u, deriv f u ^ 2 - 2 * κ * f u ^ 2 + f u ^ 4
        = deriv f s ^ 2 - 2 * κ * f s ^ 2 + f s ^ 4 := fun u =>
      is_const_of_deriv_eq_zero (fun z => (d z).differentiableAt) (fun z => (d z).deriv) u s
    have lim : Tendsto (fun u => deriv f u ^ 2 - 2 * κ * f u ^ 2 + f u ^ 4) l (𝓝 0) := by
      simpa using ((h1.pow 2).sub ((h0.pow 2).const_mul (2 * κ))).add (h0.pow 4)
    have : l.NeBot := by rcases hl with rfl | rfl <;> infer_instance
    have z := tendsto_nhds_unique (lim.congr c) tendsto_const_nhds
    linarith
  -- a zero of `f` makes it vanish everywhere
  by_cases hz : ∃ s, f s = 0
  · obtain ⟨s, hs⟩ := hz
    have hs' : deriv f s = 0 := by
      have := first s
      rw [hs] at this
      simpa using this
    have e := eq_of_hasDerivAt_contDiff (contDiff_profileField κ) flow
      (g := fun _ => (0, 0)) (fun t => by
        simpa [profileField, Prod.zero_eq_mk] using hasDerivAt_const t (0 : ℝ × ℝ))
      (t₀ := s) (by simp [hs, hs'])
    exact Or.inl (funext fun t => congrArg Prod.fst (congrFun e t))
  right
  rw [not_exists] at hz
  have hsq : ∀ s, f s ^ 2 ≤ 2 * κ := by
    intro s
    have h2 : 0 < f s ^ 2 := by
      have := hz s
      positivity
    have h3 := first s
    have h4 := sq_nonneg (deriv f s)
    nlinarith
  have hκ : 0 < κ := by
    have h2 : 0 < f 0 ^ 2 := by
      have := hz 0
      positivity
    linarith [hsq 0]
  set η := √(2 * κ) with hη
  have hη0 : 0 < η := Real.sqrt_pos.2 (by linarith)
  have hη2 : η ^ 2 = 2 * κ := Real.sq_sqrt (by linarith)
  set ε : ℝ := if 0 < f 0 then 1 else -1 with hε
  have hε1 : ε = 1 ∨ ε = -1 := by
    rw [hε]
    split <;> simp
  have hε2 : ε ^ 2 = 1 := by rcases hε1 with e | e <;> simp [e]
  have pos : 0 < ε * f 0 := by
    rw [hε]
    split
    · rwa [one_mul]
    · exact mul_pos_of_neg_of_neg (by norm_num) (lt_of_le_of_ne (not_lt.1 ‹_›) (hz 0))
  set u := ε * f 0 with hu
  have huη : u ≤ η := by
    refine (sq_le_sq₀ pos.le hη0.le).1 ?_
    rw [hu, mul_pow, hε2, one_mul, hη2]
    exact hsq 0
  -- choose the centre of the soliton from the value and the slope at `0`
  set x := Real.arcosh (η / u) with hx
  have h1x : 1 ≤ η / u := (one_le_div pos).2 huη
  have cx : Real.cosh x = η / u := Real.cosh_arcosh h1x
  have x0 : 0 ≤ x := Real.arcosh_nonneg h1x
  set x' : ℝ := if 0 ≤ ε * deriv f 0 then -x else x with hx'
  have cx' : Real.cosh x' = η / u := by
    rw [hx']
    split <;> simp [cx]
  refine ⟨hκ, -x' / η, ε, hε1, ?_⟩
  have arg : ∀ t, η * (t - -x' / η) = η * t + x' := by
    intro t
    field_simp
    ring
  have val : ε * (η * (Real.cosh x')⁻¹) = f 0 := by
    have : η * (Real.cosh x')⁻¹ = u := by
      rw [cx']
      field_simp
    rw [this, hu, ← mul_assoc, ← sq, hε2, one_mul]
  have slope : ε * -(η ^ 2 * Real.tanh x' * (Real.cosh x')⁻¹) = deriv f 0 := by
    have c := (Real.cosh_pos x').ne'
    have sqs : (ε * -(η ^ 2 * Real.tanh x' * (Real.cosh x')⁻¹)) ^ 2 = deriv f 0 ^ 2 := by
      have t2 : Real.tanh x' ^ 2 = 1 - (Real.cosh x')⁻¹ ^ 2 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp
        linear_combination -Real.cosh_sq_sub_sinh_sq x'
      have vsq : (η * (Real.cosh x')⁻¹) ^ 2 = f 0 ^ 2 := by
        rw [← val, mul_pow ε, hε2, one_mul]
      rw [first 0, ← hη2, ← vsq, show f 0 ^ 4 = (f 0 ^ 2) ^ 2 by ring, ← vsq, mul_pow ε, hε2,
        one_mul, neg_sq, mul_pow, mul_pow, t2]
      ring
    have sign : 0 ≤ (ε * -(η ^ 2 * Real.tanh x' * (Real.cosh x')⁻¹)) * deriv f 0 := by
      have e : (ε * -(η ^ 2 * Real.tanh x' * (Real.cosh x')⁻¹)) * deriv f 0
          = η ^ 2 * (Real.cosh x')⁻¹ * (-Real.tanh x' * (ε * deriv f 0)) := by ring
      rw [e]
      refine mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.2 (Real.cosh_pos _).le)) ?_
      have tx : 0 ≤ Real.tanh x := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_nonneg (Real.sinh_nonneg_iff.2 x0) (Real.cosh_pos _).le
      rw [hx']
      split
      · rename_i hd
        rw [Real.tanh_neg, neg_neg]
        exact mul_nonneg tx hd
      · rename_i hd
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 tx) (le_of_not_ge hd)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 sqs with e | e
    · exact e
    · rw [e, neg_mul] at sign
      have : deriv f 0 = 0 := by
        have h2 : deriv f 0 ^ 2 = 0 :=
          le_antisymm (by rw [sq]; linarith) (sq_nonneg _)
        exact pow_eq_zero_iff two_ne_zero |>.1 h2
      rw [e, this, neg_zero]
  set g : ℝ → ℝ := fun t => ε * (η * (Real.cosh (η * t + x'))⁻¹) with hg
  have gflow : ∀ t, HasDerivAt
      (fun t => (g t, ε * -(η ^ 2 * Real.tanh (η * t + x') * (Real.cosh (η * t + x'))⁻¹)))
      (profileField κ
        (g t, ε * -(η ^ 2 * Real.tanh (η * t + x') * (Real.cosh (η * t + x'))⁻¹))) t := by
    intro t
    have shift : ∀ s, η * (s + x' / η) = η * s + x' := fun s => by field_simp
    have a := ((hasDerivAt_sech_mul η (t + x' / η)).comp_add_const t (x' / η)).const_mul ε
    have b := ((hasDerivAt_sech_mul' η (t + x' / η)).comp_add_const t (x' / η)).const_mul ε
    simp only [shift] at a b
    refine a.prodMk (b.congr_deriv ?_)
    simp only [hg, ← hη2]
    linear_combination 2 * ε * (η * (Real.cosh (η * t + x'))⁻¹) ^ 3 * hε2
  have e := eq_of_hasDerivAt_contDiff (contDiff_profileField κ) flow gflow (t₀ := 0) (by
    simp only [hg, mul_zero, zero_add, val, slope])
  funext t
  rw [arg]
  exact congrArg Prod.fst (congrFun e t)

end PhysicsMath.Optics.NonlinearOptics

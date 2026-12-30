module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.ContinuumMechanics.Foundations.Basic
public import PhysicsMath.Mathematics.LinearOscillator
public import PhysicsMath.Mathematics.ProductRule

/-!
# Jeans' instability

A small perturbation `ρ₁`, `v`, `Φ` of a static medium of density `ρ₀` with sound speed `c_s` obeys
`∂_t ρ₁ + ρ₀ ∇·v = 0`, `∂_t v = -(c_s²/ρ₀) ∇ρ₁ - ∇Φ` and `ΔΦ = 4π G ρ₁`. For a plane wave with
the wave vector `q` the density amplitude obeys `f'' = -(c_s² q² - 4π G ρ₀) f`, so that
`ω² = c_s² q² - 4π G ρ₀`. Perturbations with a wavelength `2π/|q|` longer than
`λ_J = c_s √(π/(G ρ₀))` grow exponentially, shorter ones oscillate.

A uniform static medium with `ρ₀ ≠ 0` is not itself a solution: its own gravity cannot vanish
everywhere. This is the well-known gap in Jeans' argument ("Jeans' swindle"). In an expanding
universe the background is a solution (`NewtonianCosmology.lean`) and perturbations grow like a
power of the time instead (`Shell.lean`).

## Physical assumptions
- Conservation of mass and balance of momentum of a continuum, and Newton's law of gravity; their
  linearization is derived in `JeansDerivation.lean`.

## Inputs
The linearized system about a uniform medium at rest, `IsLinearizedPerturbation`, and a barotropic
medium: the pressure perturbation is `c_s² ρ₁`.

## Main definitions
- `IsLinearizedPerturbation`
- `waveDensity`, `waveVelocity`, `wavePotential`
- `jeansFrequencySq`, `jeansLength`

## Main results
- `isLinearizedPerturbation_wave_iff`
- `isLinearizedPerturbation_wave_of_amplitude`: every solution of `f'' = -ω² f` gives a wave
- `jeans_dispersion`: `ω² = c_s² q² - 4π G ρ₀`
- `jeansLength_lt_wavelength_iff`
- `exists_growing_of_jeansFrequencySq_neg`, `abs_le_of_jeansFrequencySq_pos`

## References
- J. H. Jeans, *The stability of a spherical nebula*, Phil. Trans. R. Soc. Lond. A 199, 1 (1902)
-/

@[expose] public section

open Real PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped ContDiff

namespace PhysicsMath.Astrophysics.StructureFormation

/-- The fields `ρ₁`, `v`, `Φ` solve the equations of a self-gravitating medium **linearized** about
the density `ρ₀` at rest, with the sound speed `c_s`. -/
structure IsLinearizedPerturbation (G ρ₀ cs : ℝ) (ρ₁ : ScalarField) (v : VectorField)
    (Φ : ScalarField) : Prop where
  contDiff_density : ContDiff ℝ 1 ρ₁
  contDiff_velocity : ContDiff ℝ 1 v
  contDiff_potential : ContDiff ℝ 2 Φ
  /-- `∂_t ρ₁ + ρ₀ ∇·v = 0`. -/
  continuity : ∀ x, partialDeriv 0 ρ₁ x + ρ₀ * spatialDiv v x = 0
  /-- `∂_t v_i = -(c_s²/ρ₀) ∂_i ρ₁ - ∂_i Φ`. -/
  euler : ∀ x i, partialDeriv 0 (fun y => v y i) x
    = -(cs ^ 2 / ρ₀) * partialDeriv i.succ ρ₁ x - partialDeriv i.succ Φ x
  /-- `ΔΦ = 4π G ρ₁`. -/
  poisson : ∀ x, spatialLaplacian Φ x = 4 * π * G * ρ₁ x

/-- The phase `q·x` of a plane wave. -/
def jeansPhase (q : Fin 3 → ℝ) (x : Event) : ℝ := ∑ i, q i * x i.succ

/-- The density `f(t) cos(q·x)` of a plane wave. -/
noncomputable def waveDensity (q : Fin 3 → ℝ) (f : ℝ → ℝ) : ScalarField :=
  fun x => f (x 0) * cos (jeansPhase q x)

/-- The velocity `g(t) q sin(q·x)` of a longitudinal plane wave. -/
noncomputable def waveVelocity (q : Fin 3 → ℝ) (g : ℝ → ℝ) : VectorField :=
  fun x i => g (x 0) * q i * sin (jeansPhase q x)

/-- The potential `h(t) cos(q·x)` of a plane wave. -/
noncomputable def wavePotential (q : Fin 3 → ℝ) (h : ℝ → ℝ) : ScalarField :=
  fun x => h (x 0) * cos (jeansPhase q x)

/-- `ω² = c_s² q² - 4π G ρ₀` for the squared wave number `q² = k2`. -/
noncomputable def jeansFrequencySq (G ρ₀ cs k2 : ℝ) : ℝ := cs ^ 2 * k2 - 4 * π * G * ρ₀

/-- The **Jeans length** `λ_J = c_s √(π/(G ρ₀))`. -/
noncomputable def jeansLength (G ρ₀ cs : ℝ) : ℝ := cs * √(π / (G * ρ₀))

variable {G ρ₀ cs : ℝ} {q : Fin 3 → ℝ} {f g h : ℝ → ℝ}

private theorem contDiff_jeansPhase (q : Fin 3 → ℝ) {n : ℕ∞ω} : ContDiff ℝ n (jeansPhase q) :=
  ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i.succ)

private theorem contDiff_time {n : ℕ∞ω} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n fun x : Event => f (x 0) :=
  hf.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0)

private theorem partialDeriv_jeansPhase (q : Fin 3 → ℝ) (c : Fin 4) (x : Event) :
    partialDeriv c (jeansPhase q) x = Fin.cons (α := fun _ => ℝ) 0 q c := by
  have hd : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : Event => q i * y i.succ) x := fun i =>
    (differentiableAt_apply i.succ x).const_mul _
  have h1 : ∀ i : Fin 3, partialDeriv c (fun y : Event => q i * y i.succ) x
      = if c = i.succ then q i else 0 := fun i => by
    rw [partialDeriv_const_mul _ (differentiableAt_apply i.succ x), partialDeriv,
      (hasFDerivAt_apply i.succ x).fderiv]
    simp [Pi.single_apply, eq_comm]
  unfold jeansPhase
  rw [partialDeriv_sum fun i _ => hd i]
  simp only [h1]
  refine Fin.cases ?_ (fun j => ?_) c
  · simp [(Fin.succ_ne_zero _).symm]
  · simp [Fin.succ_inj]

/-- The derivatives of `f(t) F(q·x)`. -/
private theorem partialDeriv_wave {F : ℝ → ℝ} {F' : ℝ} {x : Event} (hf : DifferentiableAt ℝ f (x 0))
    (hF : HasDerivAt F F' (jeansPhase q x)) (c : Fin 4) :
    partialDeriv c (fun y => f (y 0) * F (jeansPhase q y)) x
      = (if c = 0 then deriv f (x 0) else 0) * F (jeansPhase q x)
        + f (x 0) * (F' * Fin.cons (α := fun _ => ℝ) 0 q c) := by
  have h1 : DifferentiableAt ℝ (fun y : Event => f (y 0)) x :=
    hf.comp x (differentiableAt_apply 0 x)
  have hp : DifferentiableAt ℝ (jeansPhase q) x :=
    (contDiff_jeansPhase q (n := 1)).differentiable one_ne_zero x
  have h2 : HasFDerivAt (fun y => F (jeansPhase q y)) (F' • fderiv ℝ (jeansPhase q) x) x :=
    hF.comp_hasFDerivAt x hp.hasFDerivAt
  have h3 : partialDeriv c (fun y => f (y 0)) x = if c = 0 then deriv f (x 0) else 0 := by
    have h4 : HasFDerivAt (fun y : Event => f (y 0)) (deriv f (x 0)
        • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x :=
      hf.hasDerivAt.comp_hasFDerivAt (f := fun y : Event => y 0) x
        (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x)
    rw [partialDeriv, h4.fderiv]
    simp [Pi.single_apply, eq_comm]
  have h5 : partialDeriv c (fun y => F (jeansPhase q y)) x
      = F' * Fin.cons (α := fun _ => ℝ) 0 q c := by
    rw [← partialDeriv_jeansPhase q c x, partialDeriv, h2.fderiv]
    rfl
  rw [partialDeriv_mul h1 h2.differentiableAt, h3, h5]

/-- **A longitudinal plane wave** solves the linearized equations exactly if its amplitudes satisfy
`f' + ρ₀ q² g = 0`, `g' = c_s² f/ρ₀ + h` and `q² h = -4π G f`. -/
theorem isLinearizedPerturbation_wave_iff (hq : q ≠ 0) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 2 h) :
    IsLinearizedPerturbation G ρ₀ cs (waveDensity q f) (waveVelocity q g) (wavePotential q h)
      ↔ ∀ t, deriv f t + ρ₀ * (∑ i, q i ^ 2) * g t = 0
        ∧ deriv g t = cs ^ 2 * f t / ρ₀ + h t
        ∧ (∑ i, q i ^ 2) * h t = -(4 * π * G * f t) := by
  have hdf : ∀ t, DifferentiableAt ℝ f t := fun t => hf.differentiable two_ne_zero t
  have hdg : ∀ t, DifferentiableAt ℝ g t := fun t => hg.differentiable two_ne_zero t
  have hdh : ∀ t, DifferentiableAt ℝ h t := fun t => hh.differentiable two_ne_zero t
  have hρ : ∀ (x : Event) (c : Fin 4), partialDeriv c (waveDensity q f) x
      = (if c = 0 then deriv f (x 0) else 0) * cos (jeansPhase q x)
        + f (x 0) * (-sin (jeansPhase q x) * Fin.cons (α := fun _ => ℝ) 0 q c) := fun x c =>
    partialDeriv_wave (hdf _) (hasDerivAt_cos _) c
  have hΦ : ∀ (x : Event) (c : Fin 4), partialDeriv c (wavePotential q h) x
      = (if c = 0 then deriv h (x 0) else 0) * cos (jeansPhase q x)
        + h (x 0) * (-sin (jeansPhase q x) * Fin.cons (α := fun _ => ℝ) 0 q c) := fun x c =>
    partialDeriv_wave (hdh _) (hasDerivAt_cos _) c
  have hv : ∀ (x : Event) (i : Fin 3) (c : Fin 4),
      partialDeriv c (fun y => waveVelocity q g y i) x
        = (if c = 0 then deriv g (x 0) * q i else 0) * sin (jeansPhase q x)
          + g (x 0) * q i * (cos (jeansPhase q x) * Fin.cons (α := fun _ => ℝ) 0 q c) :=
    fun x i c => by
    have h1 := partialDeriv_wave (q := q) (f := fun t => g t * q i) (x := x)
      ((hdg _).mul_const _) (hasDerivAt_sin _) c
    rw [deriv_mul_const (hdg _)] at h1
    exact h1
  have hdiv : ∀ x, spatialDiv (waveVelocity q g) x
      = g (x 0) * (∑ i, q i ^ 2) * cos (jeansPhase q x) := fun x => by
    simp only [spatialDiv, hv, Fin.succ_ne_zero, ite_false, zero_mul, zero_add, Fin.cons_succ,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hlap : ∀ x, spatialLaplacian (wavePotential q h) x
      = -((∑ i, q i ^ 2) * h (x 0)) * cos (jeansPhase q x) := fun x => by
    have h1 : ∀ i : Fin 3, partialDeriv i.succ (wavePotential q h)
        = fun y => (fun t => -(h t * q i)) (y 0) * sin (jeansPhase q y) := fun i => by
      funext y
      rw [hΦ, ite_eq_right (Fin.succ_ne_zero i), Fin.cons_succ]
      ring
    have h2 : ∀ i : Fin 3, partialDeriv i.succ (partialDeriv i.succ (wavePotential q h)) x
        = -(q i ^ 2 * h (x 0)) * cos (jeansPhase q x) := fun i => by
      rw [h1, partialDeriv_wave (f := fun t => -(h t * q i)) ((hdh _).mul_const _).fun_neg
        (hasDerivAt_sin _), ite_eq_right (Fin.succ_ne_zero i), Fin.cons_succ]
      ring
    simp only [spatialLaplacian, h2, Finset.sum_mul, ← Finset.sum_neg_distrib]
  -- the three equations at an event
  have e1 : ∀ x, partialDeriv 0 (waveDensity q f) x + ρ₀ * spatialDiv (waveVelocity q g) x
      = (deriv f (x 0) + ρ₀ * (∑ i, q i ^ 2) * g (x 0)) * cos (jeansPhase q x) := fun x => by
    rw [hρ, hdiv, ite_eq_left rfl, Fin.cons_zero]
    ring
  have e2 : ∀ (x : Event) (i : Fin 3), partialDeriv 0 (fun y => waveVelocity q g y i) x
        - (-(cs ^ 2 / ρ₀) * partialDeriv i.succ (waveDensity q f) x
          - partialDeriv i.succ (wavePotential q h) x)
      = (deriv g (x 0) - (cs ^ 2 * f (x 0) / ρ₀ + h (x 0))) * (q i * sin (jeansPhase q x)) :=
    fun x i => by
    rw [hv, hρ, hΦ, ite_eq_left rfl, ite_eq_right (Fin.succ_ne_zero i),
      ite_eq_right (Fin.succ_ne_zero i), Fin.cons_zero, Fin.cons_succ]
    ring
  have e3 : ∀ x, spatialLaplacian (wavePotential q h) x - 4 * π * G * waveDensity q f x
      = -((∑ i, q i ^ 2) * h (x 0) + 4 * π * G * f (x 0)) * cos (jeansPhase q x) := fun x => by
    rw [hlap, waveDensity]
    ring
  constructor
  · intro H t
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
    -- events with phase `0` and `π/2`
    have key : ∀ θ : ℝ, ∃ x : Event, x 0 = t ∧ jeansPhase q x = θ := fun θ => by
      refine ⟨event t (Pi.single i (θ / q i)), rfl, ?_⟩
      simp only [jeansPhase, event_succ, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      exact mul_div_cancel₀ θ hi
    obtain ⟨x, hx, hx0⟩ := key 0
    obtain ⟨y, hy, hy0⟩ := key (π / 2)
    refine ⟨?_, ?_, ?_⟩
    · have h1 := e1 x
      rwa [H.continuity, hx, hx0, cos_zero, mul_one, eq_comm] at h1
    · have h2 := e2 y i
      rw [H.euler, sub_self, hy, hy0, sin_pi_div_two, mul_one, eq_comm, mul_eq_zero,
        sub_eq_zero] at h2
      exact h2.resolve_right hi
    · have h3 := e3 x
      rw [H.poisson, sub_self, hx, hx0, cos_zero, mul_one, eq_comm, neg_eq_zero] at h3
      exact eq_neg_of_add_eq_zero_left h3
  · intro H
    refine
      { contDiff_density := (contDiff_time (hf.of_le one_le_two)).mul (contDiff_jeansPhase q).cos
        contDiff_velocity := contDiff_pi.2 fun i =>
          ((contDiff_time (hg.of_le one_le_two)).mul contDiff_const).mul (contDiff_jeansPhase q).sin
        contDiff_potential := (contDiff_time hh).mul (contDiff_jeansPhase q).cos
        continuity := fun x => ?_
        euler := fun x i => ?_
        poisson := fun x => ?_ }
    · rw [e1, (H (x 0)).1, zero_mul]
    · rw [← sub_eq_zero, e2, (H (x 0)).2.1, sub_self, zero_mul]
    · rw [← sub_eq_zero, e3, (H (x 0)).2.2, neg_add_cancel, neg_zero, zero_mul]

private theorem sum_sq_pos (hq : q ≠ 0) : 0 < ∑ i, q i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_iff.2 hi⟩

/-- **Every solution of `f'' = -ω² f` with `ω² = c_s² q² - 4π G ρ₀` gives a wave** that solves the
linearized equations, with `g = -f'/(ρ₀ q²)` and `h = -4π G f/q²`. -/
theorem isLinearizedPerturbation_wave_of_amplitude (hq : q ≠ 0) (hρ : ρ₀ ≠ 0)
    (hf : ContDiff ℝ 3 f)
    (hosc : ∀ t, deriv (deriv f) t = -jeansFrequencySq G ρ₀ cs (∑ i, q i ^ 2) * f t) :
    IsLinearizedPerturbation G ρ₀ cs (waveDensity q f)
      (waveVelocity q fun t => -deriv f t / (ρ₀ * ∑ i, q i ^ 2))
      (wavePotential q fun t => -(4 * π * G * f t) / ∑ i, q i ^ 2) := by
  have hk := (sum_sq_pos hq).ne'
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hf' : ContDiff ℝ 2 (deriv f) := by
    have h : ContDiff ℝ (2 + 1) f := by
      rwa [show (2 : ℕ∞ω) + 1 = 3 by norm_num]
    exact (contDiff_succ_iff_deriv.1 h).2.2
  refine (isLinearizedPerturbation_wave_iff hq hf2 (hf'.neg.div_const _)
    ((contDiff_const.mul hf2).neg.div_const _)).2 fun t => ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · rw [deriv_div_const, deriv.fun_neg, hosc, jeansFrequencySq]
    field_simp
    ring
  · field_simp

/-- **Jeans' dispersion relation**: a wave with the density amplitude `cos(ω t)` solves the
linearized equations exactly if `ω² = c_s² q² - 4π G ρ₀`. -/
theorem jeans_dispersion (hq : q ≠ 0) (hρ : ρ₀ ≠ 0) (w : ℝ) :
    (∃ g h : ℝ → ℝ, ContDiff ℝ 2 g ∧ ContDiff ℝ 2 h ∧
        IsLinearizedPerturbation G ρ₀ cs (waveDensity q fun t => cos (w * t)) (waveVelocity q g)
          (wavePotential q h))
      ↔ w ^ 2 = jeansFrequencySq G ρ₀ cs (∑ i, q i ^ 2) := by
  have hk := (sum_sq_pos hq).ne'
  have hd : ∀ t, HasDerivAt (fun t => cos (w * t)) (-(w * sin (w * t))) t := fun t => by
    have h := ((hasDerivAt_id t).const_mul w).cos
    simp only [id_eq, mul_one] at h
    exact h.congr_deriv (by ring)
  have hd2 : ∀ t, HasDerivAt (fun t => -(w * sin (w * t))) (-(w ^ 2) * cos (w * t)) t := fun t => by
    have h := ((hasDerivAt_id t).const_mul w).sin
    simp only [id_eq, mul_one] at h
    exact ((h.const_mul w).fun_neg).congr_deriv (by ring)
  have hd' : deriv (fun t => cos (w * t)) = fun t => -(w * sin (w * t)) :=
    funext fun t => (hd t).deriv
  have hsm : ContDiff ℝ 3 fun t => cos (w * t) := (contDiff_const.mul contDiff_id).cos
  have hsm2 : ContDiff ℝ 2 fun t => cos (w * t) := (contDiff_const.mul contDiff_id).cos
  constructor
  · rintro ⟨g, h, hg, hh, H⟩
    have H' := (isLinearizedPerturbation_wave_iff hq hsm2 hg hh).1 H
    have h1 := (H' 0).2.1
    have h2 := (H' 0).2.2
    -- differentiate the continuity equation
    have h3 : (fun t => -(w * sin (w * t)) + ρ₀ * (∑ i, q i ^ 2) * g t) = fun _ => 0 :=
      funext fun t => by
        have := (H' t).1
        rwa [hd'] at this
    have h4 := (hd2 0).fun_add
      ((hg.differentiable two_ne_zero 0).hasDerivAt.const_mul (ρ₀ * ∑ i, q i ^ 2))
    rw [h3] at h4
    have h5 := h4.unique (hasDerivAt_const 0 0)
    simp only [mul_zero, cos_zero, mul_one] at h5 h1 h2
    have h6 : (∑ i, q i ^ 2) * deriv g 0 = cs ^ 2 * (∑ i, q i ^ 2) / ρ₀ - 4 * π * G := by
      rw [h1, mul_add, h2]
      ring
    have h7 : ρ₀ * (cs ^ 2 * (∑ i, q i ^ 2) / ρ₀ - 4 * π * G)
        = cs ^ 2 * (∑ i, q i ^ 2) - 4 * π * G * ρ₀ := by
      field_simp
    rw [jeansFrequencySq, ← h7, ← h6]
    linear_combination -h5
  · intro hw
    refine ⟨_, _, ?_, ?_, isLinearizedPerturbation_wave_of_amplitude hq hρ hsm fun t => ?_⟩
    · rw [hd']
      exact (contDiff_const.mul (contDiff_const.mul contDiff_id).sin).neg.neg.div_const _
    · exact (contDiff_const.mul hsm2).neg.div_const _
    · rw [hd', (hd2 t).deriv, hw]

/-! ### Stability and instability -/

/-- The wavelength `2π/|q|` is longer than the Jeans length exactly if `ω² < 0`. -/
theorem jeansLength_lt_wavelength_iff {k2 : ℝ} (hG : 0 < G) (hρ : 0 < ρ₀) (hcs : 0 ≤ cs)
    (hk : 0 < k2) : jeansLength G ρ₀ cs < 2 * π / √k2 ↔ jeansFrequencySq G ρ₀ cs k2 < 0 := by
  have hGρ : 0 < G * ρ₀ := mul_pos hG hρ
  have h0 : 0 ≤ jeansLength G ρ₀ cs := mul_nonneg hcs (sqrt_nonneg _)
  have h1 : 0 ≤ 2 * π / √k2 := div_nonneg (by positivity) (sqrt_nonneg _)
  rw [jeansFrequencySq, sub_neg, ← pow_lt_pow_iff_left₀ h0 h1 two_ne_zero, jeansLength, mul_pow,
    div_pow, sq_sqrt (div_nonneg pi_pos.le hGρ.le), sq_sqrt hk.le, ← mul_div_assoc,
    div_lt_div_iff₀ hGρ hk]
  have e1 : cs ^ 2 * π * k2 = π * (cs ^ 2 * k2) := by ring
  have e2 : (2 * π) ^ 2 * (G * ρ₀) = π * (4 * π * G * ρ₀) := by ring
  rw [e1, e2, mul_lt_mul_iff_right₀ pi_pos]

/-- **Long waves grow exponentially**: for `ω² < 0` the density amplitude `e^(γ t)` with
`γ = √(-ω²)` gives a solution of the linearized equations. -/
theorem exists_growing_of_jeansFrequencySq_neg (hq : q ≠ 0) (hρ : ρ₀ ≠ 0)
    (hneg : jeansFrequencySq G ρ₀ cs (∑ i, q i ^ 2) < 0) :
    ∃ g h : ℝ → ℝ, IsLinearizedPerturbation G ρ₀ cs
      (waveDensity q fun t => exp (√(-jeansFrequencySq G ρ₀ cs (∑ i, q i ^ 2)) * t))
      (waveVelocity q g) (wavePotential q h) := by
  set γ := √(-jeansFrequencySq G ρ₀ cs (∑ i, q i ^ 2)) with hγ
  have hγ2 : γ ^ 2 = -jeansFrequencySq G ρ₀ cs (∑ i, q i ^ 2) := sq_sqrt (neg_pos.2 hneg).le
  have hd : ∀ t, HasDerivAt (fun t => exp (γ * t)) (γ * exp (γ * t)) t := fun t => by
    have h := ((hasDerivAt_id t).const_mul γ).exp
    simp only [id_eq, mul_one] at h
    exact h.congr_deriv (mul_comm _ _)
  have hd' : deriv (fun t => exp (γ * t)) = fun t => γ * exp (γ * t) :=
    funext fun t => (hd t).deriv
  refine ⟨_, _, isLinearizedPerturbation_wave_of_amplitude hq hρ
    (contDiff_const.mul contDiff_id).exp fun t => ?_⟩
  rw [hd', ((hd t).const_mul γ).deriv, ← hγ2]
  ring

/-- **Short waves oscillate**: for `ω² > 0` every amplitude stays bounded. -/
theorem abs_le_of_jeansFrequencySq_pos {μ : ℝ} (hμ : 0 < μ) {f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (-μ * f t) t) (t : ℝ) :
    |f t| ≤ |f 0| + |f' 0| / √μ := by
  rw [eq_cosMode_add_sinMode hf hf' t, cosMode_of_pos hμ, sinMode_of_pos hμ]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  · rw [abs_mul, abs_div, abs_of_nonneg (sqrt_nonneg μ), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
      (sqrt_nonneg μ)

end PhysicsMath.Astrophysics.StructureFormation

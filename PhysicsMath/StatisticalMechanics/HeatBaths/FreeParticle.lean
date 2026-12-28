module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import PhysicsMath.StatisticalMechanics.HeatBaths.Basic

/-!
# The motion of a free particle in a bath as a rotation

Without external force the equations of the particle and of the bath are linear in
`u = (√M v, ω j y j, p j)`, with the displacements `y j = q j - c j x / ω j²`, and the generator is
antisymmetric: `u(t)` is a rotation of `u(0)`, and the energy `|u|²/2` is conserved. All solutions
are obtained in this way. The velocity of the solution that starts with the velocity `1` and a
bath at rest is the **response function** `R`. It is the unique solution of

`M R'(t) = -∫₀ᵗ Γ(t - s) R(s) ds`, `R(0) = 1`.

With finitely many oscillators `R` does not relax: it comes back to `1` again and again.

## Physical assumptions
The equations of motion `IsBathMotion` without external force.

## Main definitions
- `phase`: the vector `u`; `rotation`: the solution operator
- `response`: the response function `R`
- `freePosition`, `freeVelocity`, `freeQ`, `freeP`: the solution with given initial data

## Main results
- `IsBathMotion.phase_eq`: every solution is a rotation of its initial state
- `isBathMotion_free`: solutions exist
- `hasDerivAt_response`, `eq_response`: the equation of `R`, and uniqueness
- `response_eq_sub_integral`: the integrated form `M (R - 1) = -∫₀ᵗ G(t - s) R(s) ds`
-/

@[expose] public section

open Real intervalIntegral NormedSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace PhysicsMath.StatisticalMechanics.HeatBaths

variable {ι : Type*} [Fintype ι] (B : OscillatorBath ι) (M : ℝ)

/-- The phase space of the particle and the bath, in the coordinates `(√M v, ω j y j, p j)`, in
which twice the energy of a free particle is the square of the norm. -/
abbrev Phase (ι : Type*) := EuclideanSpace ℝ (Option (ι ⊕ ι))

/-- The generator of the free motion. -/
noncomputable def generator : Phase ι →L[ℝ] Phase ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun k => k.elim
        (∑ j, B.coupling j / (√M * B.freq j) * u (some (.inl j)))
        (Sum.elim
          (fun j => B.freq j * u (some (.inr j)) - B.coupling j / (√M * B.freq j) * u none)
          fun j => -B.freq j * u (some (.inl j)))
      map_add' := fun u w => by
        ext (_ | j | j)
        · simp [mul_add, Finset.sum_add_distrib]
        · simp
          ring
        · simp
          ring
      map_smul' := fun a u => by
        ext (_ | j | j)
        · simp [Finset.mul_sum, mul_left_comm]
        · simp
          ring
        · simp
          ring }

theorem generator_none (u : Phase ι) :
    generator B M u none = ∑ j, B.coupling j / (√M * B.freq j) * u (some (.inl j)) := rfl

theorem generator_inl (u : Phase ι) (j : ι) :
    generator B M u (some (.inl j))
      = B.freq j * u (some (.inr j)) - B.coupling j / (√M * B.freq j) * u none := rfl

theorem generator_inr (u : Phase ι) (j : ι) :
    generator B M u (some (.inr j)) = -B.freq j * u (some (.inl j)) := rfl

/-- The generator is antisymmetric. -/
theorem inner_generator_self (u : Phase ι) : ⟪u, generator B M u⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_option,
    Fintype.sum_sum_type, generator_none, generator_inl, generator_inr]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => by ring

/-- The solution operator `e^{tA}` of `u' = A u`, as a bounded operator. -/
noncomputable def rotationCLM (t : ℝ) : Phase ι →L[ℝ] Phase ι := exp (t • generator B M)

theorem hasDerivAt_rotationCLM (u : Phase ι) (t : ℝ) :
    HasDerivAt (fun s => rotationCLM B M s u) (generator B M (rotationCLM B M t u)) t := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (generator B M) t).clm_apply
    (hasDerivAt_const t u)
  simpa [rotationCLM] using h

theorem rotationCLM_add (s t : ℝ) (u : Phase ι) :
    rotationCLM B M (s + t) u = rotationCLM B M s (rotationCLM B M t u) := by
  have h : Commute (s • generator B M) (t • generator B M) :=
    ContinuousLinearMap.ext fun w => by
      simp only [mul_apply_eq_comp, _root_.smul_apply, map_smul]
      rw [smul_comm]
  have : NormedAlgebra ℚ (Phase ι →L[ℝ] Phase ι) := .restrictScalars ℚ ℝ _
  rw [rotationCLM, add_smul s t (generator B M), exp_add_of_commute h]
  rfl

theorem rotationCLM_zero (u : Phase ι) : rotationCLM B M 0 u = u := by
  rw [rotationCLM, zero_smul ℝ (generator B M), NormedSpace.exp_zero, one_apply_eq_self]

theorem norm_rotationCLM (t : ℝ) (u : Phase ι) : ‖rotationCLM B M t u‖ = ‖u‖ := by
  have hd : ∀ s, HasDerivAt (fun s => ‖rotationCLM B M s u‖ ^ 2) 0 s := fun s => by
    refine (hasDerivAt_rotationCLM B M u s).norm_sq.congr_deriv ?_
    rw [inner_generator_self, mul_zero]
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  rw [rotationCLM_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- **The solution operator** of the free motion, a rotation of the phase space. -/
noncomputable def rotation (t : ℝ) : Phase ι ≃ₗᵢ[ℝ] Phase ι where
  toFun := rotationCLM B M t
  invFun := rotationCLM B M (-t)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv u := by
    rw [← rotationCLM_add, neg_add_cancel, rotationCLM_zero]
  right_inv u := by
    rw [← rotationCLM_add, add_neg_cancel, rotationCLM_zero]
  norm_map' := norm_rotationCLM B M t

theorem hasDerivAt_rotation (u : Phase ι) (t : ℝ) :
    HasDerivAt (fun s => rotation B M s u) (generator B M (rotation B M t u)) t :=
  hasDerivAt_rotationCLM B M u t

theorem rotation_add (s t : ℝ) (u : Phase ι) :
    rotation B M (s + t) u = rotation B M s (rotation B M t u) :=
  rotationCLM_add B M s t u

@[simp]
theorem rotation_zero (u : Phase ι) : rotation B M 0 u = u :=
  rotationCLM_zero B M u

theorem continuous_rotation (u : Phase ι) : Continuous fun t => rotation B M t u :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_rotation B M u t).continuousAt

/-- The state `(√M v, ω j y j, p j)` at time `t`. -/
noncomputable def phase (x v : ℝ → ℝ) (q p : ι → ℝ → ℝ) (t : ℝ) : Phase ι :=
  WithLp.toLp 2 fun k => k.elim (√M * v t)
    (Sum.elim (fun j => B.freq j * displacement B j (q j t) (x t)) fun j => p j t)

variable {B M} {x v : ℝ → ℝ} {q p : ι → ℝ → ℝ}

/-- **Every solution is a rotation of its initial state.** -/
theorem IsBathMotion.phase_eq (h : IsBathMotion B M 0 x v q p) (hM : 0 < M) (t : ℝ) :
    phase B M x v q p t = rotation B M t (phase B M x v q p 0) := by
  have hsM : √M ≠ 0 := (sqrt_pos.2 hM).ne'
  have hd : ∀ s, HasDerivAt (phase B M x v q p) (generator B M (phase B M x v q p s)) s := by
    intro s
    have hpi : HasDerivAt (fun s => (phase B M x v q p s).ofLp)
        (generator B M (phase B M x v q p s)).ofLp s := by
      refine hasDerivAt_pi.2 ?_
      rintro (_ | j | j)
      · have hv := ((h.momentum s).const_mul M⁻¹).const_mul √M
        simp only [inv_mul_cancel_left₀ hM.ne'] at hv
        refine hv.congr_deriv ?_
        rw [generator_none, Pi.zero_apply, zero_add, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have := (B.freq_pos j).ne'
        simp only [phase, Option.elim, Sum.elim_inl]
        field_simp
        rw [sq_sqrt hM.le]
      · have hy := ((h.oscillator_position j s).sub
          (((h.position s).const_mul (B.coupling j)).div_const (B.freq j ^ 2))).const_mul
            (B.freq j)
        refine hy.congr_deriv ?_
        have := (B.freq_pos j).ne'
        rw [generator_inl]
        simp only [phase, Option.elim, Sum.elim_inr]
        field_simp
      · refine (h.oscillator_momentum j s).congr_deriv ?_
        have := (B.freq_pos j).ne'
        rw [generator_inr]
        simp only [phase, Option.elim, Sum.elim_inl, displacement]
        field_simp
        ring
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Option (ι ⊕ ι) => ℝ).symm.hasFDerivAt
      |>.comp_hasDerivAt s hpi
  have hsol : phase B M x v q p = fun s => rotation B M s (phase B M x v q p 0) := by
    refine ODE_solution_unique_univ (v := fun _ u => generator B M u) (s := fun _ => Set.univ)
      (t₀ := 0) (K := ‖generator B M‖₊) (fun _ => (generator B M).lipschitzWith.lipschitzOnWith)
      (fun s => ⟨hd s, trivial⟩) (fun s => ⟨hasDerivAt_rotation B M _ s, trivial⟩) ?_
    rw [rotation_zero]
  exact congrFun hsol t

/-- **Conservation of energy** of the free particle and the bath. -/
theorem IsBathMotion.energy_eq (h : IsBathMotion B M 0 x v q p) (hM : 0 < M) (t : ℝ) :
    ‖phase B M x v q p t‖ = ‖phase B M x v q p 0‖ := by
  rw [h.phase_eq hM, LinearIsometryEquiv.norm_map]

/-! ### Solutions with given initial data -/

variable (B M) (x₀ : ℝ) (u : Phase ι)

/-- The velocity of the solution with the initial state `u`. -/
noncomputable def freeVelocity (t : ℝ) : ℝ := rotation B M t u none / √M

/-- The position of the solution with the initial position `x₀` and the initial state `u`. -/
noncomputable def freePosition (t : ℝ) : ℝ := x₀ + ∫ s in 0..t, freeVelocity B M u s

/-- The positions of the oscillators in this solution. -/
noncomputable def freeQ (j : ι) (t : ℝ) : ℝ :=
  rotation B M t u (some (.inl j)) / B.freq j
    + B.coupling j * freePosition B M x₀ u t / B.freq j ^ 2

/-- The momenta of the oscillators in this solution. -/
noncomputable def freeP (j : ι) (t : ℝ) : ℝ := rotation B M t u (some (.inr j))

theorem continuous_freeVelocity : Continuous (freeVelocity B M u) :=
  ((PiLp.continuous_apply 2 _ none).comp (continuous_rotation B M u)).div_const _

private theorem hasDerivAt_rotation_apply (k : Option (ι ⊕ ι)) (t : ℝ) :
    HasDerivAt (fun s => rotation B M s u k) (generator B M (rotation B M t u) k) t :=
  (PiLp.proj 2 (fun _ : Option (ι ⊕ ι) => ℝ) k).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_rotation B M u t)

/-- **Solutions exist** for all initial data. -/
theorem isBathMotion_free (hM : 0 < M) :
    IsBathMotion B M 0 (freePosition B M x₀ u) (freeVelocity B M u) (freeQ B M x₀ u)
      (freeP B M u) := by
  have hsM : √M ≠ 0 := (sqrt_pos.2 hM).ne'
  have hx : ∀ t, HasDerivAt (freePosition B M x₀ u) (freeVelocity B M u t) t := fun t =>
    ((continuous_freeVelocity B M u).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x₀
  have hy : ∀ j t, displacement B j (freeQ B M x₀ u j t) (freePosition B M x₀ u t)
      = rotation B M t u (some (.inl j)) / B.freq j := fun j t => by
    rw [displacement, freeQ, add_sub_cancel_right]
  refine ⟨hx, fun t => ?_, fun j t => ?_, fun j t => ?_⟩
  · refine (((hasDerivAt_rotation_apply B M u none t).div_const √M).const_mul M).congr_deriv ?_
    simp only [Pi.zero_apply, zero_add, hy]
    rw [generator_none, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (B.freq_pos j).ne'
    field_simp
    rw [sq_sqrt hM.le]
    ring
  · refine (((hasDerivAt_rotation_apply B M u (some (.inl j)) t).div_const (B.freq j)).add
      (((hx t).const_mul (B.coupling j)).div_const (B.freq j ^ 2))).congr_deriv ?_
    have := (B.freq_pos j).ne'
    rw [generator_inl, freeP, freeVelocity]
    field_simp
    ring
  · refine (hasDerivAt_rotation_apply B M u (some (.inr j)) t).congr_deriv ?_
    have := (B.freq_pos j).ne'
    rw [generator_inr, freeQ]
    field_simp
    ring

theorem phase_free_zero (hM : 0 < M) :
    phase B M (freePosition B M x₀ u) (freeVelocity B M u) (freeQ B M x₀ u) (freeP B M u) 0
      = u := by
  have hsM : √M ≠ 0 := (sqrt_pos.2 hM).ne'
  ext (_ | j | j)
  · simp only [phase, Option.elim, freeVelocity, rotation_zero]
    field_simp
  · have := (B.freq_pos j).ne'
    simp only [phase, Option.elim, Sum.elim_inl, displacement, freeQ, rotation_zero,
      add_sub_cancel_right]
    field_simp
  · simp only [phase, Option.elim, Sum.elim_inr, freeP, rotation_zero]

/-! ### The response function -/

/-- The unit vector of the velocity. -/
noncomputable def velocityVector (ι : Type*) [Fintype ι] : Phase ι := by
  classical exact EuclideanSpace.single none 1

theorem norm_velocityVector : ‖velocityVector ι‖ = 1 := by
  classical simp [velocityVector]

theorem inner_velocityVector (w : Phase ι) : ⟪velocityVector ι, w⟫_ℝ = w none := by
  classical simp [velocityVector, EuclideanSpace.inner_single_left]

/-- **The response function** `R(t)`: the velocity at time `t` of a free particle that starts with
velocity `1` in a bath at rest. -/
noncomputable def response (t : ℝ) : ℝ := rotation B M t (velocityVector ι) none

theorem response_eq_inner (t : ℝ) :
    response B M t = ⟪velocityVector ι, rotation B M t (velocityVector ι)⟫_ℝ :=
  (inner_velocityVector _).symm

/-- The overlap of two rotated velocity vectors is the response at the time difference. -/
theorem inner_rotation_velocityVector (s t : ℝ) :
    ⟪rotation B M s (velocityVector ι), rotation B M t (velocityVector ι)⟫_ℝ
      = response B M (t - s) := by
  conv_lhs => rw [show t = s + (t - s) by ring, rotation_add]
  rw [LinearIsometryEquiv.inner_map_map, response_eq_inner]

@[simp]
theorem response_zero : response B M 0 = 1 := by
  rw [response_eq_inner, rotation_zero, real_inner_self_eq_norm_sq, norm_velocityVector, one_pow]

/-- The response function is even. -/
theorem response_neg (t : ℝ) : response B M (-t) = response B M t := by
  have h1 := inner_rotation_velocityVector B M t 0
  have h2 := inner_rotation_velocityVector B M 0 t
  rw [zero_sub] at h1
  rw [sub_zero, real_inner_comm, h1] at h2
  exact h2

theorem abs_response_le (t : ℝ) : |response B M t| ≤ 1 := by
  rw [response_eq_inner]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map, norm_velocityVector, one_mul]

theorem continuous_response : Continuous (response B M) :=
  (PiLp.continuous_apply 2 _ none).comp (continuous_rotation B M _)

/-- The solution of which `R/√M` is the velocity: the bath is at rest at time `0`. -/
private theorem rest_data (hM : 0 < M) (j : ι) :
    displacement B j (freeQ B M 0 (velocityVector ι) j 0)
        (freePosition B M 0 (velocityVector ι) 0) = 0 ∧
      freeP B M (velocityVector ι) j 0 = 0 := by
  classical
  have h := phase_free_zero B M 0 (velocityVector ι) hM
  have h1 := congrArg (fun w : Phase ι => w (some (.inl j))) h
  have h2 := congrArg (fun w : Phase ι => w (some (.inr j))) h
  simp only [phase, Option.elim, Sum.elim_inl, Sum.elim_inr, velocityVector] at h1 h2
  rw [PiLp.single_eq_of_ne 2 (Option.some_ne_none _)] at h1 h2
  exact ⟨(mul_eq_zero.1 h1).resolve_left (B.freq_pos j).ne', h2⟩

variable {M}

/-- **The equation of the response function**, `M R'(t) = -∫₀ᵗ Γ(t - s) R(s) ds`. -/
theorem hasDerivAt_response (hM : 0 < M) (t : ℝ) :
    HasDerivAt (fun s => M * response B M s)
      (-∫ s in 0..t, memory B (t - s) * response B M s) t := by
  have hsM : √M ≠ 0 := (sqrt_pos.2 hM).ne'
  have h := ((isBathMotion_free B M 0 (velocityVector ι) hM).hasDerivAt_momentum_memory
    hM.ne' t).const_mul √M
  have hR : ∀ s, √M * freeVelocity B M (velocityVector ι) s = response B M s := fun s => by
    rw [freeVelocity, response, mul_div_cancel₀ _ hsM]
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · have h0 : bathForce B
        (fun j => displacement B j (freeQ B M 0 (velocityVector ι) j 0)
          (freePosition B M 0 (velocityVector ι) 0))
        (fun j => freeP B M (velocityVector ι) j 0) t = 0 :=
      Finset.sum_eq_zero fun j _ => by
        dsimp only
        rw [(rest_data B M hM j).1, (rest_data B M hM j).2]
        simp
    rw [h0, Pi.zero_apply, zero_sub, add_zero, mul_neg, ← intervalIntegral.integral_const_mul]
    congr 1
    refine integral_congr fun s _ => ?_
    simp only [← hR]
    ring
  · simp only [← hR]
    ring

/-- **The integrated equation** `M (R(t) - 1) = -∫₀ᵗ G(t - s) R(s) ds` with `G = ∫₀ Γ`. -/
theorem response_eq_sub_integral (hM : 0 < M) (t : ℝ) :
    response B M t
      = 1 - M⁻¹ * ∫ s in 0..t, frictionIntegral B (t - s) * response B M s := by
  have hsM : √M ≠ 0 := (sqrt_pos.2 hM).ne'
  set w := freeVelocity B M (velocityVector ι) with hw
  have h := isBathMotion_free B M 0 (velocityVector ι) hM
  have hwc : Continuous w := continuous_freeVelocity B M _
  set p := freeP B M (velocityVector ι) with hp
  -- `M v + ∑ j, (c j / ω j²) p j` is conserved
  have hcons : ∀ s, HasDerivAt
      (fun s => M * w s + ∑ j, B.coupling j / B.freq j ^ 2 * p j s) 0 s := by
    intro s
    refine ((h.momentum s).add (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (h.oscillator_momentum j s).const_mul (B.coupling j / B.freq j ^ 2))).congr_deriv ?_
    rw [Pi.zero_apply, zero_add, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := (B.freq_pos j).ne'
    rw [displacement]
    field_simp
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s => (hcons s).differentiableAt)
    (fun s => (hcons s).deriv) t 0
  have hp0 : ∀ j, p j 0 = 0 := fun j => (rest_data B M hM j).2
  have hpt : ∀ j, p j t
      = B.coupling j / B.freq j * ∫ s in 0..t, sin (B.freq j * (t - s)) * w s := fun j => by
    have h1 := h.momentum_eq hwc j t
    rw [(rest_data B M hM j).1, hp0 j] at h1
    simpa using h1
  have hfric : ∑ j, B.coupling j / B.freq j ^ 2 * p j t
      = ∫ s in 0..t, frictionIntegral B (t - s) * w s := by
    simp only [frictionIntegral, Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpt, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact integral_congr fun s _ => by ring
  have hR : ∀ s, response B M s = √M * w s := fun s => by
    rw [hw, freeVelocity, response, mul_div_cancel₀ _ hsM]
  have hw0 : √M * w 0 = 1 := by rw [← hR, response_zero]
  simp only [hp0, mul_zero, Finset.sum_const_zero, add_zero, hfric] at hconst
  have hint : ∫ s in 0..t, frictionIntegral B (t - s) * response B M s
      = √M * ∫ s in 0..t, frictionIntegral B (t - s) * w s := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun s _ => ?_
    simp only [hR]
    ring
  rw [hint, hR, ← hw0]
  field_simp
  linear_combination hconst

/-- **The equation determines the response function**: every `S` with `S 0 = 1` and
`M S'(t) = -∫₀ᵗ Γ(t - s) S(s) ds` is `R`. -/
theorem eq_response (hM : 0 < M) {S : ℝ → ℝ} (h0 : S 0 = 1)
    (hS : ∀ t, HasDerivAt (fun s => M * S s) (-∫ s in 0..t, memory B (t - s) * S s) t) :
    S = response B M := by
  have hsM : √M ≠ 0 := (sqrt_pos.2 hM).ne'
  have hSc : Continuous S := by
    have hc : Continuous fun s => M * S s :=
      continuous_iff_continuousAt.2 fun t => (hS t).continuousAt
    simpa only [inv_mul_cancel_left₀ hM.ne'] using hc.const_mul M⁻¹
  -- the motion of the bath that belongs to the velocity `S`
  set I : ι → ℝ → ℝ := fun j t => ∫ s in 0..t, cos (B.freq j * s) * S s with hI
  set J : ι → ℝ → ℝ := fun j t => ∫ s in 0..t, sin (B.freq j * s) * S s with hJ
  set C : ι → ℝ → ℝ := fun j t => cos (B.freq j * t) * I j t + sin (B.freq j * t) * J j t with hC
  set D : ι → ℝ → ℝ := fun j t => sin (B.freq j * t) * I j t - cos (B.freq j * t) * J j t with hD
  have hCD : ∀ j t, HasDerivAt (C j) (S t - B.freq j * D j t) t
      ∧ HasDerivAt (D j) (B.freq j * C j t) t := by
    intro j t
    have hcos : HasDerivAt (fun s => cos (B.freq j * s))
        (-sin (B.freq j * t) * B.freq j) t := by
      simpa using ((hasDerivAt_id t).const_mul (B.freq j)).cos
    have hsin : HasDerivAt (fun s => sin (B.freq j * s))
        (cos (B.freq j * t) * B.freq j) t := by
      simpa using ((hasDerivAt_id t).const_mul (B.freq j)).sin
    have h1 : HasDerivAt (I j) (cos (B.freq j * t) * S t) t :=
      (Continuous.integral_hasStrictDerivAt (by fun_prop) 0 t).hasDerivAt
    have h2 : HasDerivAt (J j) (sin (B.freq j * t) * S t) t :=
      (Continuous.integral_hasStrictDerivAt (by fun_prop) 0 t).hasDerivAt
    constructor
    · refine ((hcos.mul h1).add (hsin.mul h2)).congr_deriv ?_
      simp only [hD]
      linear_combination (S t) * cos_sq_add_sin_sq (B.freq j * t)
    · refine ((hsin.mul h1).sub (hcos.mul h2)).congr_deriv ?_
      simp only [hC]
      ring
  set X : ℝ → ℝ := fun t => ∫ s in 0..t, S s with hX
  have hXd : ∀ t, HasDerivAt X (S t) t := fun t =>
    (hSc.integral_hasStrictDerivAt 0 t).hasDerivAt
  set Q : ι → ℝ → ℝ := fun j t =>
    -(B.coupling j / B.freq j ^ 2) * C j t + B.coupling j * X t / B.freq j ^ 2 with hQ
  have hy : ∀ j t, displacement B j (Q j t) (X t)
      = -(B.coupling j / B.freq j ^ 2) * C j t := fun j t => by
    rw [displacement, add_sub_cancel_right]
  have hmot : IsBathMotion B M 0 X S Q (fun j t => B.coupling j / B.freq j * D j t) := by
    refine ⟨hXd, fun t => ?_, fun j t => ?_, fun j t => ?_⟩
    · refine (hS t).congr_deriv ?_
      have hmem : ∫ s in 0..t, memory B (t - s) * S s
          = ∑ j, B.coupling j ^ 2 / B.freq j ^ 2 * C j t := by
        simp only [memory, Finset.sum_mul]
        rw [intervalIntegral.integral_finsetSum fun j _ =>
          Continuous.intervalIntegrable (by fun_prop) _ _]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hC, hI, hJ]
        rw [← intervalIntegral.integral_const_mul (cos (B.freq j * t)),
          ← intervalIntegral.integral_const_mul (sin (B.freq j * t)),
          ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _),
          ← intervalIntegral.integral_const_mul]
        refine integral_congr fun s _ => ?_
        simp only [mul_sub, cos_sub]
        ring
      rw [Pi.zero_apply, zero_add, hmem, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hy]
      ring
    · refine (((hCD j t).1.const_mul _).add
        (((hXd t).const_mul _).div_const _)).congr_deriv ?_
      have := (B.freq_pos j).ne'
      field_simp
      ring
    · refine ((hCD j t).2.const_mul _).congr_deriv ?_
      have := (B.freq_pos j).ne'
      simp only [hQ]
      field_simp
      ring
  have hinit : phase B M X S Q (fun j t => B.coupling j / B.freq j * D j t) 0
      = √M • velocityVector ι := by
    classical
    ext (_ | j | j)
    · simp [phase, velocityVector, h0]
    · simp [phase, velocityVector, hy, hC, hI, hJ]
    · simp [phase, velocityVector, hD, hI, hJ]
  funext t
  have h := hmot.phase_eq hM t
  rw [hinit, map_smul] at h
  have h2 := congrArg (fun w : Phase ι => w none) h
  simp only [PiLp.smul_apply, smul_eq_mul, phase, Option.elim] at h2
  exact mul_left_cancel₀ hsM h2

end PhysicsMath.StatisticalMechanics.HeatBaths

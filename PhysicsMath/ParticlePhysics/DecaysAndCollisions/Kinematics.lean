module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import PhysicsMath.Mathematics.RadialBallIntegrals
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Postulates
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.SpinSums
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Traces

/-!
# Momenta, spinors and the phase space of two and three particles

The four-momenta of particles of given mass, the pairs of spinors for every momentum, and the
evaluation of the golden rule for two particles whose energies add up to at most `E` exactly in a
ball of momenta; for three particles, the integral over the states by the energies.

## Physical assumptions
The golden rule (`Postulates.lean`), for the results about `IsGoldenRate`; the free Dirac
equation, for the spinors.

## Main definitions
- `fourMomentum m p = (√(|p|² + m²), p)`

## Main results
- `IsGoldenRate.iff_eq`: once one rate is known, the rule holds for no other
- `exists_spinorFamily`: a pair of spinors for every momentum
- `isGoldenRate_two_body`: the rule for two particles, if the states below the energy `E` form
  the ball of radius `R E`
- `isGoldenRate_of_integral_eq`: the rule, if the integral over the states below the energy `E`
  is the integral of a continuous function up to `E`
- `lintegral_three_body_states`: the integral over the states of three particles by their
  energies

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §4.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex MeasureTheory Filter Set Metric Real PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
open scoped Topology RealInnerProductSpace

theorem particleEnergy_nonneg (m : ℝ) (p : Momentum) : 0 ≤ particleEnergy m p :=
  shellEnergy_nonneg _ _

theorem norm_le_particleEnergy (m : ℝ) (p : Momentum) : ‖p‖ ≤ particleEnergy m p :=
  le_shellEnergy _ _

theorem mass_le_particleEnergy (m : ℝ) (p : Momentum) : m ≤ particleEnergy m p :=
  le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

/-- `E² = m² + |p|²`. -/
theorem particleEnergy_sq (m : ℝ) (p : Momentum) : particleEnergy m p ^ 2 = m ^ 2 + ‖p‖ ^ 2 := by
  rw [particleEnergy, shellEnergy_sq, add_comm]

theorem particleEnergy_neg (m : ℝ) (p : Momentum) : particleEnergy m (-p) = particleEnergy m p := by
  rw [particleEnergy, particleEnergy, norm_neg]

/-- The energy of a particle without mass is the length of its momentum. -/
theorem particleEnergy_massless (p : Momentum) : particleEnergy 0 p = ‖p‖ :=
  shellEnergy_zero_left (norm_nonneg _)

/-- The energy of a particle at rest is its mass. -/
theorem particleEnergy_at_rest {m : ℝ} (hm : 0 ≤ m) : particleEnergy m 0 = m := by
  rw [particleEnergy, norm_zero, shellEnergy, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hm]

@[fun_prop]
theorem continuous_particleEnergy (m : ℝ) : Continuous (particleEnergy m) := by
  unfold particleEnergy
  fun_prop

/-- Once the golden rule is known to hold for `Γ₀`, it holds exactly for `Γ₀`: a derivative is
unique. -/
theorem IsGoldenRate.iff_eq {X : Type*} [MeasureSpace X] {n : ℕ} {F E₀ Γ₀ Γ : ℝ}
    {total density : X → ℝ} (h : IsGoldenRate n F E₀ total density Γ₀) :
    IsGoldenRate n F E₀ total density Γ ↔ Γ = Γ₀ :=
  ⟨fun h' => h'.hasDerivAt.unique h.hasDerivAt, fun h' => h' ▸ h⟩

/-- **The rate from a cumulative integral**: if the integral of the density over the states below
the energy `E` is `c ∫_{E₁}^E h` for all `E > E₁`, with a continuous `h` and `E₁ < E₀`, then the
rate is `c h(E₀)/(F (2π)^{3n-4})`. -/
theorem isGoldenRate_of_integral_eq {X : Type*} [MeasureSpace X] {n : ℕ} {F E₀ E₁ c : ℝ}
    {total density : X → ℝ} {h : ℝ → ℝ} (hint : ∀ E, IntegrableOn density {x | total x ≤ E})
    (hE : E₁ < E₀) (hh : ContinuousOn h (Ici E₁))
    (heq : ∀ E, E₁ < E → ∫ x in {x | total x ≤ E}, density x = c * ∫ T in E₁..E, h T) :
    IsGoldenRate n F E₀ total density (F⁻¹ * ((2 * π) ^ (3 * n - 4))⁻¹ * (c * h E₀)) := by
  refine ⟨hint, ?_⟩
  have hd := intervalIntegral.integral_hasDerivAt_right (a := E₁) (b := E₀) (f := h)
    ((hh.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hE.le)
    ((hh.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi E₀ hE)
    (hh.continuousAt (Ici_mem_nhds hE))
  refine ((hd.const_mul c).const_mul (F⁻¹ * ((2 * π) ^ (3 * n - 4))⁻¹)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hE] with E hE'
  exact congrArg _ (heq E hE')

/-! ### Three particles -/

/-- The energies of three particles whose momenta add up to zero obey the triangle inequalities
for the lengths of the momenta. -/
theorem particleEnergy_mem_energyTriangle (m₁ m₂ m₃ : ℝ) (p q : Momentum) :
    (particleEnergy m₁ p, particleEnergy m₂ q, particleEnergy m₃ (-p - q))
      ∈ energyTriangle m₁ m₂ m₃ := by
  have hr : ∀ (m : ℝ) (k : Momentum), shellRadius m (particleEnergy m k) = ‖k‖ := fun m k =>
    shellRadius_shellEnergy m (norm_nonneg k)
  have h3 : ‖-p - q‖ = ‖p + q‖ := by rw [neg_sub_left, norm_neg, add_comm]
  refine ⟨mass_le_particleEnergy _ _, mass_le_particleEnergy _ _, mass_le_particleEnergy _ _,
    ?_, ?_⟩
  · dsimp only
    rw [hr, hr, hr, h3, ← norm_neg q, ← sub_neg_eq_add]
    exact abs_norm_sub_norm_le _ _
  · dsimp only
    rw [hr, hr, hr, h3]
    exact norm_add_le _ _

/-- **Three particles by their energies**: the integral over the states of total energy at most
`E` of a function `G` of the energies, with the normalization `1/(8 E₁ E₂ E₃)` of the states, is
`π²` times the integral of `G` over the triangle of the energies. -/
theorem lintegral_three_body_states {m₁ m₂ m₃ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hm₃ : 0 ≤ m₃)
    {G : ℝ × ℝ × ℝ → ℝ} (hG : Measurable G) (E : ℝ) :
    ∫⁻ x in {x : Momentum × Momentum | particleEnergy m₁ x.1 + particleEnergy m₂ x.2
          + particleEnergy m₃ (-x.1 - x.2) ≤ E},
        ENNReal.ofReal (G (particleEnergy m₁ x.1, particleEnergy m₂ x.2,
            particleEnergy m₃ (-x.1 - x.2))
          / (8 * particleEnergy m₁ x.1 * particleEnergy m₂ x.2
            * particleEnergy m₃ (-x.1 - x.2)))
      = ENNReal.ofReal (π ^ 2) * ∫⁻ e in energyTriangle m₁ m₂ m₃ ∩ {e | e.1 + e.2.1 + e.2.2 ≤ E},
          ENNReal.ofReal (G e) := by
  have hTm : MeasurableSet {e : ℝ × ℝ × ℝ | e.1 + e.2.1 + e.2.2 ≤ E} :=
    measurableSet_le (by fun_prop) measurable_const
  have htm : Measurable fun x : Momentum × Momentum => particleEnergy m₁ x.1
      + particleEnergy m₂ x.2 + particleEnergy m₃ (-x.1 - x.2) :=
    Continuous.measurable (by fun_prop)
  have h3 : ∀ x : Momentum × Momentum, ‖-x.1 - x.2‖ = ‖x.1 + x.2‖ := fun x => by
    rw [neg_sub_left, norm_neg, add_comm]
  rw [inter_comm, ← setLIntegral_indicator hTm,
    ← lintegral_three_shells hm₁ hm₂ hm₃ (hG.ennreal_ofReal.indicator hTm),
    ← lintegral_indicator (measurableSet_le htm measurable_const)]
  refine lintegral_congr fun x => ?_
  simp only [indicator_apply, mem_ofPred_eq, particleEnergy, h3]
  split_ifs
  · rw [div_eq_mul_inv, ENNReal.ofReal_mul' (inv_nonneg.2 (mul_nonneg (mul_nonneg (mul_nonneg
      (by norm_num) (shellEnergy_nonneg _ _)) (shellEnergy_nonneg _ _)) (shellEnergy_nonneg _ _)))]
  · rw [zero_mul]

/-- A particle without mass and one of mass `m`, with opposite momenta, have at most the total
energy `E` exactly in the ball of radius `(E² - m²)/(2E)`. -/
theorem setOf_massless_add_massive_le (m : ℝ) {E : ℝ} (hE : 0 < E) :
    {p : Momentum | particleEnergy 0 p + particleEnergy m (-p) ≤ E}
      = closedBall 0 ((E ^ 2 - m ^ 2) / (2 * E)) := by
  ext p
  rw [mem_ofPred_eq, mem_closedBall_zero_iff, particleEnergy_massless, particleEnergy_neg,
    particleEnergy, shellEnergy, ← le_sub_iff_add_le', le_div_iff₀ (mul_pos two_pos hE)]
  have hr := norm_nonneg p
  constructor
  · intro h
    have := (sqrt_le_iff.1 h).2
    nlinarith
  · intro h
    refine sqrt_le_iff.2 ⟨?_, by nlinarith⟩
    nlinarith [sq_nonneg m, sq_nonneg (E - ‖p‖)]

/-- The derivative of this radius with respect to the total energy. -/
theorem hasDerivAt_massless_add_massive_radius (m : ℝ) {E : ℝ} (hE : E ≠ 0) :
    HasDerivAt (fun x => (x ^ 2 - m ^ 2) / (2 * x)) ((E ^ 2 + m ^ 2) / (2 * E ^ 2)) E := by
  have h := ((hasDerivAt_pow 2 E).sub_const (m ^ 2)).div ((hasDerivAt_id E).const_mul 2)
    (by simpa using hE)
  refine h.congr_deriv ?_
  simp only [id_eq, Nat.cast_ofNat, mul_one]
  rw [show 2 - 1 = 1 from rfl]
  field_simp
  ring

/-- The four-momentum `(E, p)` of a particle of mass `m` and momentum `p`. -/
noncomputable def fourMomentum (m : ℝ) (p : Momentum) : FourVector :=
  ![particleEnergy m p, p 0, p 1, p 2]

/-- The scalar product `p · q = E_p E_q - p⃗ · q⃗`. -/
theorem minkowski_fourMomentum (m m' : ℝ) (p q : Momentum) :
    minkowski (fourMomentum m p) (fourMomentum m' q)
      = particleEnergy m p * particleEnergy m' q - inner ℝ p q := by
  rw [minkowski_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [fourMomentum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial]
  ring

/-- **The mass shell**: `p · p = m²`. -/
theorem minkowski_fourMomentum_self (m : ℝ) (p : Momentum) :
    minkowski (fourMomentum m p) (fourMomentum m p) = m ^ 2 := by
  rw [minkowski_fourMomentum, real_inner_self_eq_norm_sq, ← sq, particleEnergy, shellEnergy_sq,
    add_sub_cancel_left]

/-- The scalar product of the four-momenta of two particles is nonnegative. -/
theorem minkowski_fourMomentum_nonneg (m m' : ℝ) (p q : Momentum) :
    0 ≤ minkowski (fourMomentum m p) (fourMomentum m' q) := by
  rw [minkowski_fourMomentum]
  exact sub_nonneg.2 ((real_inner_le_norm _ _).trans (mul_le_mul (norm_le_particleEnergy _ _)
    (norm_le_particleEnergy _ _) (norm_nonneg _) (particleEnergy_nonneg _ _)))

/-- **The reversed inequality of Cauchy and Schwarz** on a mass shell: `m² ≤ p · p'`. -/
theorem sq_mass_le_minkowski_fourMomentum (m : ℝ) (p p' : Momentum) :
    m ^ 2 ≤ minkowski (fourMomentum m p) (fourMomentum m p') := by
  rw [minkowski_fourMomentum]
  have h1 := real_inner_le_norm p p'
  have h2 : m ^ 2 + ‖p‖ * ‖p'‖ ≤ particleEnergy m p * particleEnergy m p' := by
    refine (sq_le_sq₀ (by positivity)
      (mul_nonneg (particleEnergy_nonneg _ _) (particleEnergy_nonneg _ _))).1 ?_
    rw [mul_pow, particleEnergy_sq, particleEnergy_sq]
    nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg (‖p‖ - ‖p'‖))]
  linarith

/-- For a massive particle the inequality is strict, unless the momenta are equal. -/
theorem sq_mass_lt_minkowski_fourMomentum {m : ℝ} (hm : m ≠ 0) {p p' : Momentum} (hpp : p ≠ p') :
    m ^ 2 < minkowski (fourMomentum m p) (fourMomentum m p') := by
  rw [minkowski_fourMomentum]
  have hsub : 0 < ‖p - p'‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hpp)) 2
  have hgt : m ^ 2 + inner ℝ p p' < particleEnergy m p * particleEnergy m p' := by
    have h1 := real_inner_mul_inner_self_le p p'
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    rw [norm_sub_sq_real] at hsub
    have h2 : (m ^ 2 + inner ℝ p p') ^ 2 < (particleEnergy m p * particleEnergy m p') ^ 2 := by
      rw [mul_pow, particleEnergy_sq, particleEnergy_sq]
      nlinarith [mul_pos (pow_pos (abs_pos.2 hm) 2) hsub, sq_abs m]
    exact (le_abs_self _).trans_lt
      (abs_lt_of_sq_lt_sq h2 (mul_nonneg (particleEnergy_nonneg _ _) (particleEnergy_nonneg _ _)))
  linarith

/-- The square of the difference of two momenta on the same mass shell. -/
theorem minkowski_sub_fourMomentum_self (m : ℝ) (p p' : Momentum) :
    minkowski (fourMomentum m p' - fourMomentum m p) (fourMomentum m p' - fourMomentum m p)
      = 2 * m ^ 2 - 2 * minkowski (fourMomentum m p) (fourMomentum m p') := by
  simp only [map_sub, LinearMap.sub_apply, minkowski_fourMomentum_self,
    minkowski_comm (fourMomentum m p') (fourMomentum m p)]
  ring

/-- The energy is positive, unless mass and momentum vanish. -/
theorem fourMomentum_pos_or_eq_zero (m : ℝ) (p : Momentum) :
    0 < fourMomentum m p 0 ∨ fourMomentum m p = 0 := by
  rcases (particleEnergy_nonneg m p).lt_or_eq with h | h
  · exact Or.inl h
  · have hp : p = 0 :=
      norm_le_zero_iff.1 ((norm_le_particleEnergy m p).trans_eq h.symm)
    refine Or.inr ?_
    ext i
    have h0 : particleEnergy m 0 = 0 := by rw [← hp, ← h]
    fin_cases i <;> simp [fourMomentum, hp, h0]

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- **The spinors of all momenta**: for every momentum there is a pair of solutions of
`(p̸ - M) u = 0` with `p⁰ = √(|p|² + m²)` and `M = ±m`. -/
theorem exists_spinorFamily (h : IsClifford γ) (hcard : Fintype.card n = 4) {m M : ℝ}
    (hM : M ^ 2 = m ^ 2) :
    ∃ u : Momentum → Fin 2 → n → ℂ, ∀ p, IsSpinorPair γ M (fourMomentum m p) (u p) := by
  have h1 : ∀ p : Momentum, ∃ u, IsSpinorPair γ M (fourMomentum m p) u := fun p =>
    exists_isSpinorPair h hcard (by rw [minkowski_fourMomentum_self, hM])
      (fourMomentum_pos_or_eq_zero m p)
  exact ⟨fun p => (h1 p).choose, fun p => (h1 p).choose_spec⟩

/-- `∑ u ū = p̸ + M` for the spinors of a particle of momentum `p`. -/
theorem spinSum_fourMomentum (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) {m M : ℝ}
    (hM : M ^ 2 = m ^ 2) {p : Momentum} {u : Fin 2 → n → ℂ}
    (hu : IsSpinorPair γ M (fourMomentum m p) u) :
    spinSum γ u = slash γ (fourMomentum m p) + (M : ℂ) • 1 :=
  hu.spinSum_eq h hcard (by rw [minkowski_fourMomentum_self, hM])
    (fourMomentum_pos_or_eq_zero m p)

/-- `∑ u ū = p̸` for the spinors of a particle without mass. -/
theorem spinSum_massless (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) {p : Momentum}
    {u : Fin 2 → n → ℂ} (hu : IsSpinorPair γ 0 (fourMomentum 0 p) u) :
    spinSum γ u = slash γ (fourMomentum 0 p) := by
  rw [spinSum_fourMomentum h hcard (by rfl) hu, ofReal_zero, zero_smul, add_zero]

/-- The product of the four-momenta of two particles without mass. -/
theorem minkowski_massless (x y : Momentum) :
    minkowski (fourMomentum 0 x) (fourMomentum 0 y) = ‖x‖ * ‖y‖ - ⟪x, y⟫ := by
  rw [minkowski_fourMomentum, particleEnergy_massless, particleEnergy_massless]

/-- **The rule for two particles**: if the states of total energy at most `E` form the ball of
radius `R E`, and the integral of the density over a ball is that of the radial function `f`, then
the rate is `4π R² f(R) R' / (F (2π)²)`. -/
theorem isGoldenRate_two_body {F E₀ R' C : ℝ} {total density : Momentum → ℝ} {f R : ℝ → ℝ}
    (ht : ∀ p, ‖p‖ ≤ total p) (hd : Measurable density) (hC : ∀ p, ‖density p‖ ≤ C)
    (hf : Continuous fun r => r ^ 2 * f r) (hR : HasDerivAt R R' E₀) (hR0 : 0 < R E₀)
    (hstates : ∀ᶠ E in 𝓝 E₀, {p | total p ≤ E} = closedBall 0 (R E))
    (hball : ∀ r, 0 ≤ r → ∫ p in closedBall (0 : Momentum) r, density p
      = 4 * π * ∫ s in (0 : ℝ)..r, s ^ 2 * f s) :
    IsGoldenRate 2 F E₀ total density
      (F⁻¹ * ((2 * π) ^ 2)⁻¹ * (4 * π * (R E₀ ^ 2 * f (R E₀) * R'))) := by
  refine ⟨integrableOn_sublevel_of_bounded ht hd hC, ?_⟩
  rw [show 3 * 2 - 4 = 2 from rfl]
  refine ((hasDerivAt_integral_radius hf hR).const_mul
    (F⁻¹ * ((2 * π) ^ 2)⁻¹)).congr_of_eventuallyEq ?_
  have hpos : ∀ᶠ E in 𝓝 E₀, 0 < R E := hR.continuousAt.eventually_const_lt hR0
  filter_upwards [hstates, hpos] with E h1 h2
  rw [h1, hball _ h2.le]

end PhysicsMath.ParticlePhysics.DecaysAndCollisions

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.HalfLineODE

/-!
# The flow of Wilson and Fisher

For the `N`-component model in `4 - ε` dimensions, with the coupling `u` of the quartic term and
the coefficient `r` of the quadratic term (suitably scaled), the renormalization group to lowest
order is `dr/dl = 2r + (N+2)/6 · u (1 - r)`, `du/dl = ε u - (N+8)/6 · u²`, where `e^l` is the
factor by which the scale of length has grown. Besides the Gaussian fixed point `u = 0` there is
`u* = 6ε / (N+8)`. Below four dimensions (`ε > 0`) every positive coupling flows to `u*`; in four
and more dimensions it flows to `0`, where mean-field theory is right. A difference of `r`, that
is, of the temperature, grows like `e^{y_t l}` with `y_t = 2 - (N+2)/(N+8) ε` below four
dimensions and `y_t = 2` above, whatever the initial coupling. The critical exponent `ν = 1/y_t`
depends only on `N` and `ε`: this is universality.

## Physical assumptions
The two flow equations are inputs that describe the system. They are the approximation of the
lowest order in `ε` and `u`; they are not derived here, and higher orders change the exponents at
order `ε²`.

## Main definitions
- `IsWilsonFisherCoupling N ε u`, `IsWilsonFisherFlow N ε r u`
- `wilsonFisherCoupling N ε = 6ε / (N+8)`, `thermalEigenvalue N ε`

## Main results
- `wilsonFisher_fixedPoints`, `hasDerivAt_betaFunction`: the fixed points and their stability
- `IsWilsonFisherCoupling.eq_couplingSolution`, `isWilsonFisherCoupling_couplingSolution`
- `IsWilsonFisherCoupling.tendsto`: `u → u*` for `ε > 0`, `u → 0` for `ε ≤ 0`
- `tendsto_log_abs_sub_div`: the thermal eigenvalue along the flow
- `exists_isWilsonFisherFlow`

## Not covered
The derivation of the equations, the other exponents, the logarithms in four dimensions.

## References
- K. G. Wilson, M. E. Fisher, *Critical exponents in 3.99 dimensions*, Phys. Rev. Lett. 28, 240
  (1972)
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.RenormalizationGroup

variable {N : ℕ} {ε : ℝ} {r u v : ℝ → ℝ}

/-- The right-hand side `ε u - (N+8)/6 · u²` of the equation of the coupling. -/
noncomputable def betaFunction (N : ℕ) (ε u : ℝ) : ℝ := ε * u - (N + 8) / 6 * u ^ 2

/-- The right-hand side `2r + (N+2)/6 · u (1 - r)` of the equation of `r`. -/
noncomputable def massFunction (N : ℕ) (r u : ℝ) : ℝ := 2 * r + (N + 2) / 6 * u * (1 - r)

/-- The coupling `u` obeys `du/dl = ε u - (N+8)/6 · u²` for `l ≥ 0`. -/
def IsWilsonFisherCoupling (N : ℕ) (ε : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ l ∈ Ici (0 : ℝ), HasDerivWithinAt u (betaFunction N ε (u l)) (Ici 0) l

/-- The flow of the two couplings. -/
structure IsWilsonFisherFlow (N : ℕ) (ε : ℝ) (r u : ℝ → ℝ) : Prop where
  /-- The quartic coupling obeys its equation. -/
  coupling : IsWilsonFisherCoupling N ε u
  /-- `dr/dl = 2r + (N+2)/6 · u (1 - r)`. -/
  mass : ∀ l ∈ Ici (0 : ℝ), HasDerivWithinAt r (massFunction N (r l) (u l)) (Ici 0) l

/-! ### Fixed points -/

/-- The coupling `u* = 6ε / (N+8)` of the fixed point of Wilson and Fisher. -/
noncomputable def wilsonFisherCoupling (N : ℕ) (ε : ℝ) : ℝ := 6 * ε / (N + 8)

/-- The thermal eigenvalue `y_t = 2 - (N+2)/(N+8) ε` at that fixed point, so that
`1/ν = y_t`. -/
noncomputable def thermalEigenvalue (N : ℕ) (ε : ℝ) : ℝ := 2 - (N + 2) / (N + 8) * ε

/-- **The fixed points**: the Gaussian one and that of Wilson and Fisher. The condition says that
the thermal eigenvalue does not vanish. -/
theorem wilsonFisher_fixedPoints (h : thermalEigenvalue N ε ≠ 0) (r u : ℝ) :
    massFunction N r u = 0 ∧ betaFunction N ε u = 0 ↔
      (r = 0 ∧ u = 0) ∨ (r = -((N + 2) * ε) / (2 * (N + 8) - (N + 2) * ε)
        ∧ u = wilsonFisherCoupling N ε) := by
  have h8 : (N : ℝ) + 8 ≠ 0 := by positivity
  have hD : 2 * ((N : ℝ) + 8) - (N + 2) * ε ≠ 0 := fun h0 => h (by
    rw [thermalEigenvalue]
    field_simp
    linear_combination h0)
  have hu : betaFunction N ε u = 0 ↔ u = 0 ∨ u = wilsonFisherCoupling N ε := by
    have e : betaFunction N ε u = u * (wilsonFisherCoupling N ε - u) * ((N + 8) / 6) := by
      rw [betaFunction, wilsonFisherCoupling]
      field_simp
    rw [e, mul_eq_zero, mul_eq_zero, sub_eq_zero, eq_comm (a := wilsonFisherCoupling N ε),
      or_iff_left (by positivity)]
  have hm : massFunction N r (wilsonFisherCoupling N ε) = 0 ↔
      r = -((N + 2) * ε) / (2 * (N + 8) - (N + 2) * ε) := by
    have e : massFunction N r (wilsonFisherCoupling N ε)
        = (r * (2 * (N + 8) - (N + 2) * ε) - -((N + 2) * ε)) / (N + 8) := by
      rw [massFunction, wilsonFisherCoupling]
      field_simp
      ring
    rw [e, div_eq_zero_iff, or_iff_left h8, sub_eq_zero, eq_div_iff hD]
  have h0 : massFunction N r 0 = 0 ↔ r = 0 := by simp [massFunction]
  rw [hu]
  constructor
  · rintro ⟨hr, rfl | rfl⟩
    · exact Or.inl ⟨h0.1 hr, rfl⟩
    · exact Or.inr ⟨hm.1 hr, rfl⟩
  · rintro (⟨hr, rfl⟩ | ⟨hr, rfl⟩)
    · exact ⟨h0.2 hr, Or.inl rfl⟩
    · exact ⟨hm.2 hr, Or.inr rfl⟩

/-- **Stability**: the linearized flow of the coupling has the eigenvalue `ε` at the Gaussian
fixed point and `-ε` at that of Wilson and Fisher. -/
theorem hasDerivAt_betaFunction (N : ℕ) (ε : ℝ) :
    HasDerivAt (betaFunction N ε) ε 0
      ∧ HasDerivAt (betaFunction N ε) (-ε) (wilsonFisherCoupling N ε) := by
  have h : ∀ x, HasDerivAt (betaFunction N ε) (ε - (N + 8) / 6 * (2 * x)) x := fun x => by
    have := ((hasDerivAt_id x).const_mul ε).sub
      ((hasDerivAt_pow 2 x).const_mul (((N : ℝ) + 8) / 6))
    exact this.congr_deriv (by push_cast; ring)
  refine ⟨(h 0).congr_deriv (by ring), (h _).congr_deriv ?_⟩
  rw [wilsonFisherCoupling]
  field_simp
  ring

/-! ### The coupling -/

/-- The solution of the equation of the coupling with the initial value `u₀`. -/
noncomputable def couplingSolution (N : ℕ) (ε u₀ l : ℝ) : ℝ :=
  if ε = 0 then u₀ / (1 + (N + 8) / 6 * u₀ * l)
  else wilsonFisherCoupling N ε * u₀
    / (u₀ + (wilsonFisherCoupling N ε - u₀) * exp (-(ε * l)))

/-- For a positive initial coupling the denominator has the sign of `ε`. -/
private theorem mul_denom_pos (hε : ε ≠ 0) {u₀ l : ℝ} (hu : 0 < u₀) (hl : 0 ≤ l) :
    0 < ε * (u₀ + (wilsonFisherCoupling N ε - u₀) * exp (-(ε * l))) := by
  have h1 : 0 ≤ ε * (1 - exp (-(ε * l))) := by
    rcases le_total 0 ε with h | h
    · exact mul_nonneg h (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg h hl))))
    · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 (one_le_exp
        (neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg h hl))))
  have h2 : 0 < ε * wilsonFisherCoupling N ε := by
    rw [wilsonFisherCoupling, mul_div_assoc', mul_left_comm]
    have : 0 < ε * ε := mul_self_pos.2 hε
    positivity
  have h3 := mul_pos h2 (exp_pos (-(ε * l)))
  have h4 := mul_nonneg hu.le h1
  linarith

/-- The closed formula solves the equation, for every `ε` and `u₀ > 0`. -/
theorem isWilsonFisherCoupling_couplingSolution (N : ℕ) (ε : ℝ) {u₀ : ℝ} (hu : 0 < u₀) :
    IsWilsonFisherCoupling N ε (couplingSolution N ε u₀) := by
  intro l (hl : 0 ≤ l)
  refine HasDerivAt.hasDerivWithinAt ?_
  have h8 : (N : ℝ) + 8 ≠ 0 := by positivity
  rcases eq_or_ne ε 0 with hε | hε
  · have e : couplingSolution N ε u₀ = fun l => u₀ / (1 + (N + 8) / 6 * u₀ * l) := by
      funext l; rw [couplingSolution, ite_eq_left hε]
    have hD : 1 + (N + 8) / 6 * u₀ * l ≠ 0 := by
      have : 0 ≤ (N + 8) / 6 * u₀ * l := mul_nonneg (by positivity) hl
      positivity
    rw [e]
    have h := (hasDerivAt_const l u₀).div
      (((hasDerivAt_id l).const_mul ((N + 8) / 6 * u₀)).const_add 1) hD
    refine h.congr_deriv ?_
    rw [betaFunction, hε, id]
    field_simp
    ring
  · have e : couplingSolution N ε u₀ = fun l => wilsonFisherCoupling N ε * u₀
        / (u₀ + (wilsonFisherCoupling N ε - u₀) * exp (-(ε * l))) := by
      funext l; rw [couplingSolution, ite_eq_right hε]
    have hD : u₀ + (wilsonFisherCoupling N ε - u₀) * exp (-(ε * l)) ≠ 0 :=
      right_ne_zero_of_mul (mul_denom_pos hε hu hl).ne'
    rw [e]
    have h := (hasDerivAt_const l (wilsonFisherCoupling N ε * u₀)).div
      ((((hasDerivAt_id l).const_mul ε).neg.exp.const_mul
        (wilsonFisherCoupling N ε - u₀)).const_add u₀) hD
    refine h.congr_deriv ?_
    have hk : ε = (N + 8) / 6 * wilsonFisherCoupling N ε := by
      rw [wilsonFisherCoupling]
      field_simp
    simp only [betaFunction, id, Pi.neg_apply]
    set w := wilsonFisherCoupling N ε
    set E := exp (-(ε * l))
    field_simp
    linear_combination (-(6 * w * u₀ * u₀)) * hk

theorem couplingSolution_zero (u₀ : ℝ) : couplingSolution N ε u₀ 0 = u₀ := by
  rcases eq_or_ne ε 0 with hε | hε
  · rw [couplingSolution, ite_eq_left hε, mul_zero, add_zero, div_one]
  · have hw : wilsonFisherCoupling N ε ≠ 0 :=
      div_ne_zero (mul_ne_zero (by norm_num) hε) (by positivity)
    rw [couplingSolution, ite_eq_right hε, mul_zero, neg_zero, exp_zero, mul_one, add_sub_cancel,
      mul_div_cancel_left₀ _ hw]

theorem IsWilsonFisherCoupling.continuousOn (hu : IsWilsonFisherCoupling N ε u) :
    ContinuousOn u (Ici 0) := fun l hl => (hu l hl).continuousWithinAt

/-- **Uniqueness**: every solution with a positive initial value is given by the formula. -/
theorem IsWilsonFisherCoupling.eq_couplingSolution (hu : IsWilsonFisherCoupling N ε u)
    (h0 : 0 < u 0) {l : ℝ} (hl : 0 ≤ l) : u l = couplingSolution N ε (u 0) l := by
  have hv := isWilsonFisherCoupling_couplingSolution N ε h0
  set v := couplingSolution N ε (u 0) with hvd
  have h := eq_mul_exp_of_hasDerivWithinAt (w := fun s => u s - v s)
    (c := fun s => ε - (N + 8) / 6 * (u s + v s))
    (continuousOn_const.sub (continuousOn_const.mul (hu.continuousOn.add hv.continuousOn)))
    (fun s hs => ((hu s hs).sub (hv s hs)).congr_deriv (by simp only [betaFunction]; ring)) hl
  have h1 : v 0 = u 0 := couplingSolution_zero _
  rw [h1, sub_self, zero_mul, sub_eq_zero] at h
  exact h

/-- **The flow of the coupling**: below four dimensions to the fixed point of Wilson and Fisher,
in four and more dimensions to the Gaussian one, from every positive initial value. -/
theorem IsWilsonFisherCoupling.tendsto (hu : IsWilsonFisherCoupling N ε u) (h0 : 0 < u 0) :
    Tendsto u atTop (𝓝 (wilsonFisherCoupling N (max ε 0))) := by
  have h : Tendsto (couplingSolution N ε (u 0)) atTop
      (𝓝 (wilsonFisherCoupling N (max ε 0))) := by
    have hk : (0 : ℝ) < (N + 8) / 6 * u 0 := mul_pos (by positivity) h0
    rcases lt_trichotomy ε 0 with hε | hε | hε
    · have hinf : Tendsto (fun l => exp (-(ε * l))) atTop atTop := by
        simp only [← neg_mul]
        exact tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (neg_pos.2 hε))
      have hw : wilsonFisherCoupling N ε - u 0 < 0 := by
        have : wilsonFisherCoupling N ε < 0 :=
          div_neg_of_neg_of_pos (by linarith) (by positivity)
        linarith
      have hD := tendsto_atBot_add_const_left atTop (u 0) (hinf.const_mul_atTop_of_neg hw)
      rw [max_eq_right hε.le, show wilsonFisherCoupling N 0 = 0 by simp [wilsonFisherCoupling]]
      refine ((tendsto_const_nhds (x := wilsonFisherCoupling N ε * u 0)).div_atBot hD).congr
        fun l => ?_
      rw [couplingSolution, ite_eq_right hε.ne]
    · have hD := tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop hk)
      rw [hε, max_self, show wilsonFisherCoupling N 0 = 0 by simp [wilsonFisherCoupling]]
      refine ((tendsto_const_nhds (x := u 0)).div_atTop hD).congr fun l => ?_
      rw [couplingSolution, ite_eq_left rfl, id]
    · have h0' : Tendsto (fun l => exp (-(ε * l))) atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hε)
      have h := (tendsto_const_nhds (x := wilsonFisherCoupling N ε * u 0)).div
        ((h0'.const_mul (wilsonFisherCoupling N ε - u 0)).const_add (u 0))
        (by rw [mul_zero, add_zero]; exact h0.ne')
      rw [mul_zero, add_zero, mul_div_cancel_right₀ _ h0.ne'] at h
      rw [max_eq_left hε.le]
      refine h.congr fun l => ?_
      rw [couplingSolution, ite_eq_right hε.ne', Pi.div_apply]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with l hl using (hu.eq_couplingSolution h0 hl).symm

/-! ### The temperature -/

/-- **Universality of the thermal eigenvalue**: for two flows with the same positive initial
coupling and different `r`, the difference grows like `e^{y_t l}`, with `y_t` taken at the fixed
point that attracts the coupling. It does not depend on the initial values. -/
theorem tendsto_log_abs_sub_div {r₁ r₂ : ℝ → ℝ} (h₁ : IsWilsonFisherFlow N ε r₁ u)
    (h₂ : IsWilsonFisherFlow N ε r₂ u) (h0 : 0 < u 0) (hr : r₁ 0 ≠ r₂ 0) :
    Tendsto (fun l => log |r₁ l - r₂ l| / l) atTop (𝓝 (thermalEigenvalue N (max ε 0))) := by
  set c : ℝ → ℝ := fun l => 2 - (N + 2) / 6 * u l with hc
  have hcc : ContinuousOn c (Ici 0) :=
    continuousOn_const.sub (continuousOn_const.mul h₁.coupling.continuousOn)
  have hδ : ∀ l ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun l => r₁ l - r₂ l) (c l * (r₁ l - r₂ l)) (Ici 0) l := fun l hl =>
    ((h₁.mass l hl).sub (h₂.mass l hl)).congr_deriv (by simp only [massFunction, hc]; ring)
  have hne : ∀ l ∈ Ici (0 : ℝ), r₁ l - r₂ l ≠ 0 := fun l hl => by
    rw [eq_mul_exp_of_hasDerivWithinAt hcc hδ hl]
    exact mul_ne_zero (sub_ne_zero.2 hr) (exp_pos _).ne'
  refine tendsto_div_self_of_tendsto_deriv (f' := c) (fun l hl => ?_) ?_
  · simp only [log_abs]
    exact ((hδ l hl).log (hne l hl)).congr_deriv (mul_div_cancel_right₀ _ (hne l hl))
  have h := ((h₁.coupling.tendsto h0).const_mul (((N : ℝ) + 2) / 6)).const_sub 2
  have e : 2 - ((N : ℝ) + 2) / 6 * wilsonFisherCoupling N (max ε 0)
      = thermalEigenvalue N (max ε 0) := by
    rw [wilsonFisherCoupling, thermalEigenvalue]
    field_simp
  rwa [e] at h

/-- There is a flow with every initial `r` and every positive initial coupling. -/
theorem exists_isWilsonFisherFlow (N : ℕ) (ε r₀ : ℝ) {u₀ : ℝ} (hu : 0 < u₀) :
    ∃ r u, IsWilsonFisherFlow N ε r u ∧ r 0 = r₀ ∧ u 0 = u₀ := by
  set u := couplingSolution N ε u₀ with hud
  have hus := isWilsonFisherCoupling_couplingSolution N ε hu
  rw [← hud] at hus
  -- the coupling, continued constantly to negative `l`
  set q : ℝ → ℝ := fun l => (N + 2) / 6 * u (max l 0) with hq
  have hqc : Continuous q := continuous_const.mul
    (hus.continuousOn.comp_continuous (continuous_id.max continuous_const)
      fun t => le_max_right t 0)
  have hpc : Continuous fun l => 2 - q l := continuous_const.sub hqc
  set F : ℝ → ℝ := fun l => ∫ t in (0 : ℝ)..l, 2 - q t with hF
  have hFd : ∀ l, HasDerivAt F (2 - q l) l := fun l =>
    (hpc.integral_hasStrictDerivAt 0 l).hasDerivAt
  have hgc : Continuous fun l => exp (-F l) * q l :=
    ((continuous_iff_continuousAt.2 fun l => (hFd l).continuousAt).neg.rexp).mul hqc
  set G : ℝ → ℝ := fun l => ∫ t in (0 : ℝ)..l, exp (-F t) * q t with hG
  have hGd : ∀ l, HasDerivAt G (exp (-F l) * q l) l := fun l =>
    (hgc.integral_hasStrictDerivAt 0 l).hasDerivAt
  refine ⟨fun l => exp (F l) * (r₀ + G l), u, ⟨hus, fun l hl => ?_⟩, ?_,
    couplingSolution_zero _⟩
  · refine ((hFd l).exp.mul ((hGd l).const_add r₀)).hasDerivWithinAt.congr_deriv ?_
    have he : exp (F l) * exp (-F l) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have hql : q l = (N + 2) / 6 * u l := by simp only [hq, max_eq_left (mem_Ici.1 hl)]
    rw [massFunction, ← hql]
    linear_combination q l * he
  · simp [hF, hG]

end PhysicsMath.StatisticalMechanics.RenormalizationGroup

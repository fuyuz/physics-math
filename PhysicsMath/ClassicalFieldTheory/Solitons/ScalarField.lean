module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.Elasticity.Dislocations.Chain
public import PhysicsMath.Mathematics.MixedDerivative

/-!
# A scalar field on a line: conservation of energy and the bound of Bogomolny

A real field `φ(t, x)` with `c = 1` that obeys `φ_tt - φ_xx + U'(φ) = 0`, with the energy
`∫ (φ_t²/2 + φ_x²/2 + U(φ)) dx` and `U ≥ 0`. For `U = 1 - cos φ` this is the chain of
`Elasticity/Dislocations/Chain.lean`.

The energy density changes only by the flux `φ_t φ_x`, so the energy is constant if the flux
vanishes at both ends. For `U = W'²/2` the energy of every configuration from `a` to `b` is at
least `|W(b) - W(a)|`, and equality holds exactly for the configurations at rest that solve the
first-order equation `φ' = W'(φ)`, or `φ' = -W'(φ)`; these solve the field equation.

## Physical assumptions
The field equation and the energy are inputs that describe the system.

## Main definitions
- `SolvesScalarEquation U φ`, `IsStaticSolution U φ`
- `energyDensity`, `fieldEnergy`, `momentumFlux`
- `IsFieldConfiguration U φ π a b`: finite energy and the limits `a`, `b` at `∓∞`

## Main results
- `SolvesScalarEquation.hasDerivAt_energyDensity`: `∂_t ε = ∂_x (φ_t φ_x)`
- `SolvesScalarEquation.integrable_and_fieldEnergy_eq`: conservation of energy
- `IsFieldConfiguration.potential_eq_zero`: the limits are zeros of the potential
- `abs_sub_le_fieldEnergy`, `fieldEnergy_eq_abs_sub_iff`: the bound of Bogomolny
- `isStaticSolution_of_firstOrder`

## Not covered
Existence and uniqueness of solutions of the field equation, and quantum corrections.

## References
- E. B. Bogomolny, *The stability of classical solutions*, Sov. J. Nucl. Phys. **24**, 449 (1976)
-/

@[expose] public section

open Real Set Filter MeasureTheory PhysicsMath.Mathematics PhysicsMath.Elasticity.Dislocations
open scoped Topology ContDiff

namespace PhysicsMath.ClassicalFieldTheory.Solitons

/-- **The field equation** `φ_tt - φ_xx + U'(φ) = 0` of a scalar field on a line with the potential
`U`, for a field that is jointly twice continuously differentiable. -/
structure SolvesScalarEquation (U : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) : Prop where
  differentiable_potential : Differentiable ℝ U
  contDiff : ContDiff ℝ 2 (Function.uncurry φ)
  /-- Inertia, tension and the force of the potential balance. -/
  eq : ∀ t x, deriv (deriv fun s => φ s x) t - deriv (deriv (φ t)) x + deriv U (φ t x) = 0

/-- A **static solution** `φ'' = U'(φ)`. -/
structure IsStaticSolution (U φ : ℝ → ℝ) : Prop where
  differentiable_potential : Differentiable ℝ U
  contDiff : ContDiff ℝ 2 φ
  eq : ∀ x, deriv (deriv φ) x = deriv U (φ x)

/-- A static solution is a solution of the field equation that does not depend on the time. -/
theorem IsStaticSolution.solves {U φ : ℝ → ℝ} (h : IsStaticSolution U φ) :
    SolvesScalarEquation U fun _ => φ :=
  ⟨h.differentiable_potential, h.contDiff.comp contDiff_snd, fun t x => by
    have h0 : deriv (fun _ : ℝ => φ x) = fun _ => 0 := funext fun s => deriv_const s _
    rw [h0, deriv_const, h.eq]
    ring⟩

/-- The density of energy `π²/2 + φ'²/2 + U(φ)` of a configuration `φ` with the velocity `π`. -/
noncomputable def energyDensity (U φ π' : ℝ → ℝ) (x : ℝ) : ℝ :=
  π' x ^ 2 / 2 + deriv φ x ^ 2 / 2 + U (φ x)

/-- The energy of a configuration. It is meaningful if the density is integrable: the Lean integral
of a non-integrable function is zero. -/
noncomputable def fieldEnergy (U φ π' : ℝ → ℝ) : ℝ := ∫ x, energyDensity U φ π' x

/-- The flux of energy `φ_t φ_x`, towards negative `x`. Its negative integral is the momentum. -/
noncomputable def momentumFlux (φ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => φ s x) t * deriv (φ t) x

/-- For the potential `1 - cos φ` the field equation is that of the chain of Frenkel and
Kontorova. -/
theorem solvesScalarEquation_one_sub_cos_iff {φ : ℝ → ℝ → ℝ} :
    SolvesScalarEquation (fun y => 1 - cos y) φ ↔ IsSineGordon φ := by
  have h : ∀ y, deriv (fun y => 1 - cos y) y = sin y := fun y => by
    simp
  refine ⟨fun hs => ⟨hs.contDiff, fun t x => ?_⟩, fun hs => ⟨by fun_prop, hs.contDiff,
    fun t x => ?_⟩⟩
  · simpa only [h] using hs.eq t x
  · simpa only [h] using hs.eq t x

/-- The energy density of the chain is that of the potential `1 - cos φ`. -/
theorem chainDensity_eq_energyDensity (φ π' : ℝ → ℝ) :
    chainDensity φ π' = energyDensity (fun y => 1 - cos y) φ π' := rfl

theorem chainEnergy_eq_fieldEnergy (φ π' : ℝ → ℝ) :
    chainEnergy φ π' = fieldEnergy (fun y => 1 - cos y) φ π' := rfl

/-! ### Conservation of energy -/

section Conservation

variable {U : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

/-- The space derivative of a `C²` field is jointly `C¹`. -/
theorem contDiff_deriv_space (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    ContDiff ℝ 1 fun p : ℝ × ℝ => deriv (φ p.1) p.2 := by
  have h := contDiffOn_fderiv_point (E := ℝ) (F := φ) (W := univ) (n := 1) isOpen_univ
    hφ.contDiffOn 1
  rw [contDiffOn_univ] at h
  simp only [fderiv_apply_one_eq_deriv] at h
  exact h

/-- The time derivative of a `C²` field is jointly `C¹`. -/
theorem contDiff_deriv_time (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    ContDiff ℝ 1 fun p : ℝ × ℝ => deriv (fun s => φ s p.2) p.1 := by
  have h : ContDiff ℝ 2 (Function.uncurry fun x t => φ t x) :=
    hφ.comp (contDiff_snd.prodMk contDiff_fst)
  exact (contDiff_deriv_space h).comp (contDiff_snd.prodMk contDiff_fst)

theorem contDiff_momentumFlux (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    ContDiff ℝ 1 (Function.uncurry (momentumFlux φ)) :=
  (contDiff_deriv_time hφ).mul (contDiff_deriv_space hφ)

/-- **Local conservation of energy**: `∂_t ε = ∂_x (φ_t φ_x)`. -/
theorem SolvesScalarEquation.hasDerivAt_energyDensity (h : SolvesScalarEquation U φ) (t x : ℝ) :
    HasDerivAt (fun s => energyDensity U (φ s) (fun y => deriv (fun r => φ r y) s) x)
      (deriv (momentumFlux φ t) x) t := by
  have hφ := h.contDiff
  have hφt : Differentiable ℝ fun s => φ s x :=
    (hφ.comp (contDiff_id.prodMk contDiff_const)).differentiable two_ne_zero
  have hφx : Differentiable ℝ (φ t) :=
    (hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero
  have htt : DifferentiableAt ℝ (fun s => deriv (fun r => φ r x) s) t :=
    ((contDiff_deriv_time hφ).comp (contDiff_id.prodMk contDiff_const)).differentiable
      one_ne_zero t
  have htx : DifferentiableAt ℝ (fun y => deriv (fun r => φ r y) t) x :=
    ((contDiff_deriv_time hφ).comp (contDiff_const.prodMk contDiff_id)).differentiable
      one_ne_zero x
  have hxx : DifferentiableAt ℝ (deriv (φ t)) x :=
    ((contDiff_deriv_space hφ).comp (contDiff_const.prodMk contDiff_id)).differentiable
      one_ne_zero x
  have hxt : HasDerivAt (fun s => deriv (φ s) x) (deriv (fun y => deriv (fun r => φ r y) t) x)
      t := by
    have := hasDerivAt_fderiv_param (E := ℝ) (F := φ) (W := univ) (u := t) (x := x) isOpen_univ
      hφ.contDiffOn (mem_univ _) 1
    simpa only [fderiv_apply_one_eq_deriv] using this
  have hd := (((htt.hasDerivAt.fun_pow 2).div_const 2).add ((hxt.fun_pow 2).div_const 2)).add
    ((h.differentiable_potential (φ t x)).hasDerivAt.comp t (hφt t).hasDerivAt)
  have hflux : deriv (momentumFlux φ t) x
      = deriv (fun y => deriv (fun r => φ r y) t) x * deriv (φ t) x
        + deriv (fun r => φ r x) t * deriv (deriv (φ t)) x :=
    (htx.hasDerivAt.mul hxx.hasDerivAt).deriv
  refine hd.congr_deriv ?_
  rw [hflux]
  linear_combination (deriv (fun r => φ r x) t) * h.eq t x

/-- The change of the energy in `[-R, R]` is what flows in through its ends. -/
private theorem SolvesScalarEquation.intervalIntegral_energy_sub (h : SolvesScalarEquation U φ)
    (hcont : ∀ s, Continuous fun x =>
      energyDensity U (φ s) (fun y => deriv (fun r => φ r y) s) x) (t₀ t R : ℝ) :
    (∫ x in (-R)..R, energyDensity U (φ t) (fun y => deriv (fun r => φ r y) t) x)
        - ∫ x in (-R)..R, energyDensity U (φ t₀) (fun y => deriv (fun r => φ r y) t₀) x
      = ∫ s in t₀..t, (momentumFlux φ s R - momentumFlux φ s (-R)) := by
  set e : ℝ → ℝ → ℝ := fun s x => energyDensity U (φ s) (fun y => deriv (fun r => φ r y) s) x
    with he
  have hce : ∀ s, Continuous (e s) := hcont
  change (∫ x in (-R)..R, e t x) - ∫ x in (-R)..R, e t₀ x = _
  have hflux := contDiff_momentumFlux h.contDiff
  -- the derivative of the flux in space, jointly continuous
  have hd : Continuous fun p : ℝ × ℝ => deriv (momentumFlux φ p.1) p.2 := by
    have h1 := contDiffOn_fderiv_point (E := ℝ) (F := momentumFlux φ) (W := univ) (n := 0)
      isOpen_univ (by exact_mod_cast hflux.contDiffOn) 1
    rw [contDiffOn_univ] at h1
    simp only [fderiv_apply_one_eq_deriv, Nat.cast_zero, contDiff_zero] at h1
    exact h1
  have h1 : ∀ x, e t x - e t₀ x = ∫ s in t₀..t, deriv (momentumFlux φ s) x := fun x =>
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => h.hasDerivAt_energyDensity s x)
      ((hd.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)).symm
  have h2 : ∀ s, ∫ x in (-R)..R, deriv (momentumFlux φ s) x
      = momentumFlux φ s R - momentumFlux φ s (-R) := fun s =>
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => ((hflux.comp (contDiff_const.prodMk contDiff_id)).differentiable
        one_ne_zero x))
      ((hd.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  rw [← intervalIntegral.integral_sub ((hce t).intervalIntegrable _ _)
    ((hce t₀).intervalIntegrable _ _)]
  simp only [h1, ← h2]
  exact intervalIntegral_intervalIntegral_swap
    ((hd.comp (continuous_snd.prodMk continuous_fst)).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc) |>.mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))

/-- A flux that vanishes at infinity, uniformly on compact intervals of time, carries nothing
through the ends of `[-R, R]` as `R → ∞`. -/
private theorem tendsto_integral_flux_sub {F : ℝ → ℝ → ℝ}
    (htop : ∀ a b : ℝ, TendstoUniformlyOn (fun x s => F s x) 0 atTop (Icc a b))
    (hbot : ∀ a b : ℝ, TendstoUniformlyOn (fun x s => F s x) 0 atBot (Icc a b)) (t₀ t : ℝ) :
    Tendsto (fun R => ∫ s in t₀..t, (F s R - F s (-R))) atTop (𝓝 0) := by
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
  set δ := ε / (2 * |t - t₀| + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hs : uIoc t₀ t ⊆ Icc (min t₀ t) (max t₀ t) := uIoc_subset_uIcc
  have ht := Metric.tendstoUniformlyOn_iff.1 (htop (min t₀ t) (max t₀ t)) δ hδ0
  have hb := tendsto_neg_atTop_atBot.eventually
    (Metric.tendstoUniformlyOn_iff.1 (hbot (min t₀ t) (max t₀ t)) δ hδ0)
  filter_upwards [ht, hb] with R hR hR'
  have hle : ‖∫ s in t₀..t, (F s R - F s (-R))‖
      ≤ (2 * δ) * |t - t₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs' => ?_
    have a := hR s (hs hs')
    have b := hR' s (hs hs')
    rw [Pi.zero_apply, dist_zero_left] at a b
    exact (norm_sub_le _ _).trans (by linarith)
  refine hle.trans_lt ?_
  have : δ * (2 * |t - t₀| + 1) = ε := by
    rw [hδ]
    field_simp
  nlinarith

/-- **Conservation of energy**: if the flux `φ_t φ_x` vanishes at `±∞`, uniformly on bounded
intervals of time, and the energy density is integrable at one time, then it is integrable at all
times and the energy does not change. -/
theorem SolvesScalarEquation.integrable_and_fieldEnergy_eq (h : SolvesScalarEquation U φ)
    (hU : ∀ y, 0 ≤ U y)
    (htop : ∀ a b : ℝ, TendstoUniformlyOn (fun x s => momentumFlux φ s x) 0 atTop (Icc a b))
    (hbot : ∀ a b : ℝ, TendstoUniformlyOn (fun x s => momentumFlux φ s x) 0 atBot (Icc a b))
    {t₀ : ℝ}
    (h₀ : Integrable (energyDensity U (φ t₀) fun x => deriv (fun s => φ s x) t₀)) (t : ℝ) :
    Integrable (energyDensity U (φ t) fun x => deriv (fun s => φ s x) t) ∧
      fieldEnergy U (φ t) (fun x => deriv (fun s => φ s x) t)
        = fieldEnergy U (φ t₀) (fun x => deriv (fun s => φ s x) t₀) := by
  set e : ℝ → ℝ → ℝ := fun s x => energyDensity U (φ s) (fun y => deriv (fun r => φ r y) s) x
    with he
  have hcont : ∀ s, Continuous (e s) := fun s => by
    have h1 : Continuous fun x => deriv (fun r => φ r x) s :=
      (contDiff_deriv_time h.contDiff).continuous.comp (continuous_const.prodMk continuous_id)
    have h2 : Continuous (deriv (φ s)) :=
      (contDiff_deriv_space h.contDiff).continuous.comp (continuous_const.prodMk continuous_id)
    have h3 : Continuous (φ s) :=
      h.contDiff.continuous.comp (continuous_const.prodMk continuous_id)
    exact (((h1.pow 2).div_const 2).add ((h2.pow 2).div_const 2)).add
      (h.differentiable_potential.continuous.comp h3)
  have hnonneg : ∀ s x, 0 ≤ e s x := fun s x =>
    add_nonneg (by positivity) (hU _)
  have hbalance := fun R => h.intervalIntegral_energy_sub hcont t₀ t R
  have hlim : Tendsto (fun R => ∫ x in (-R)..R, e t x) atTop (𝓝 (∫ x, e t₀ x)) := by
    have h0 := intervalIntegral_tendsto_integral h₀ tendsto_neg_atTop_atBot tendsto_id
    have h1 := tendsto_integral_flux_sub htop hbot t₀ t
    have := h1.add h0
    rw [zero_add] at this
    refine this.congr fun R => ?_
    rw [← hbalance R]
    exact sub_add_cancel _ _
  have hint : Integrable (e t) := by
    refine integrable_of_intervalIntegral_norm_tendsto (∫ x, e t₀ x)
      (fun R => (hcont t).integrableOn_Ioc) tendsto_neg_atTop_atBot tendsto_id ?_
    refine hlim.congr fun R => intervalIntegral.integral_congr fun x _ => ?_
    exact (Real.norm_of_nonneg (hnonneg t x)).symm
  exact ⟨hint, tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id) hlim⟩

end Conservation

/-! ### The bound of Bogomolny -/

/-- A configuration of finite energy that goes from `a` at `-∞` to `b` at `+∞`. -/
structure IsFieldConfiguration (U φ π' : ℝ → ℝ) (a b : ℝ) : Prop where
  contDiff : ContDiff ℝ 1 φ
  continuous_velocity : Continuous π'
  tendsto_atBot : Tendsto φ atBot (𝓝 a)
  tendsto_atTop : Tendsto φ atTop (𝓝 b)
  integrable : Integrable (energyDensity U φ π')

/-- A configuration of the chain that carries one dislocation is a field configuration from `0`
to `2π`. -/
theorem isKinkConfiguration_iff (φ π' : ℝ → ℝ) :
    IsKinkConfiguration φ π'
      ↔ IsFieldConfiguration (fun y => 1 - cos y) φ π' 0 (2 * π) :=
  ⟨fun h => ⟨h.contDiff, h.continuous_velocity, h.tendsto_atBot, h.tendsto_atTop, h.integrable⟩,
    fun h => ⟨h.contDiff, h.continuous_velocity, h.tendsto_atBot, h.tendsto_atTop,
      h.integrable⟩⟩

/-- A configuration of finite energy cannot stay above a positive potential energy on a set of
infinite length. -/
private theorem not_forall_pos_le_potential {U φ π' : ℝ → ℝ} (hint : Integrable
    (energyDensity U φ π')) {s : Set ℝ} (hs : MeasurableSet s) (hv : volume s = ⊤) {c : ℝ}
    (hc : 0 < c) : ¬ ∀ x ∈ s, c ≤ U (φ x) := by
  intro h
  have hi : IntegrableOn (fun _ : ℝ => c) s := by
    refine hint.integrableOn.mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem hs fun x hx => ?_)
    rw [Real.norm_of_nonneg hc.le, energyDensity]
    have := h x hx
    nlinarith [sq_nonneg (π' x), sq_nonneg (deriv φ x)]
  rcases (integrableOn_const_iff eNorm_ne_top).1 hi with h1 | h1
  · exact hc.ne' (eNorm_eq_zero.1 h1)
  · exact h1.ne hv

/-- **The limits of a configuration of finite energy are zeros of the potential**. -/
theorem IsFieldConfiguration.potential_eq_zero {U φ π' : ℝ → ℝ} {a b : ℝ}
    (h : IsFieldConfiguration U φ π' a b) (hU : ∀ y, 0 ≤ U y) (hUc : Continuous U) :
    U a = 0 ∧ U b = 0 := by
  have key : ∀ (l : Filter ℝ) (c : ℝ), Tendsto φ l (𝓝 c) → U c ≠ 0 →
      ∀ᶠ x in l, U c / 2 ≤ U (φ x) := by
    intro l c hc h0
    have hpos : 0 < U c := lt_of_le_of_ne (hU c) (Ne.symm h0)
    exact (((hUc.tendsto c).comp hc).eventually (lt_mem_nhds (half_lt_self hpos))).mono
      fun x hx => le_of_lt hx
  constructor <;> by_contra h0
  · obtain ⟨R, hR⟩ := eventually_atBot.1 (key _ _ h.tendsto_atBot h0)
    exact not_forall_pos_le_potential h.integrable measurableSet_Iic (volume_Iic (a := R))
      (half_pos (lt_of_le_of_ne (hU a) (Ne.symm h0))) hR
  · obtain ⟨R, hR⟩ := eventually_atTop.1 (key _ _ h.tendsto_atTop h0)
    exact not_forall_pos_le_potential h.integrable measurableSet_Ici (volume_Ici (a := R))
      (half_pos (lt_of_le_of_ne (hU b) (Ne.symm h0))) hR

section Bound

variable {W φ π' : ℝ → ℝ} {a b σ : ℝ}

/-- The completion of the square, for a sign `σ`: the energy is `σ (W(b) - W(a))` plus the
integral of squares. -/
private theorem fieldEnergy_eq_add (hW : ContDiff ℝ 1 W)
    (h : IsFieldConfiguration (fun y => deriv W y ^ 2 / 2) φ π' a b) (hσ : σ ^ 2 = 1) :
    Integrable (fun x => π' x ^ 2 / 2 + (deriv φ x - σ * deriv W (φ x)) ^ 2 / 2) ∧
      fieldEnergy (fun y => deriv W y ^ 2 / 2) φ π'
        = (∫ x, (π' x ^ 2 / 2 + (deriv φ x - σ * deriv W (φ x)) ^ 2 / 2))
          + σ * (W b - W a) := by
  have hc : Continuous φ := h.contDiff.continuous
  have hc' : Continuous (deriv φ) := h.contDiff.continuous_deriv le_rfl
  have hWc : Continuous (deriv W) := hW.continuous_deriv le_rfl
  have hsplit : ∀ x, energyDensity (fun y => deriv W y ^ 2 / 2) φ π' x
      = (π' x ^ 2 / 2 + (deriv φ x - σ * deriv W (φ x)) ^ 2 / 2)
        + σ * (deriv W (φ x) * deriv φ x) := by
    intro x
    unfold energyDensity
    linear_combination -(deriv W (φ x) ^ 2 / 2) * hσ
  have hσ1 : |σ| = 1 := by
    rcases sq_eq_one_iff.1 hσ with h | h <;> simp [h]
  have hcross : Integrable fun x => deriv W (φ x) * deriv φ x := by
    refine h.integrable.mono'
      (((hWc.comp hc).mul hc').aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le, energyDensity]
    constructor
    · nlinarith [sq_nonneg (deriv φ x + deriv W (φ x)), sq_nonneg (π' x)]
    · nlinarith [sq_nonneg (deriv φ x - deriv W (φ x)), sq_nonneg (π' x)]
  have hsq : Integrable fun x => π' x ^ 2 / 2 + (deriv φ x - σ * deriv W (φ x)) ^ 2 / 2 :=
    (h.integrable.sub (hcross.const_mul σ)).congr (Eventually.of_forall fun x => by
      simp only [Pi.sub_apply, hsplit x, add_sub_cancel_right])
  have hI : ∫ x, deriv W (φ x) * deriv φ x = W b - W a := by
    have hd : ∀ x, HasDerivAt (fun x => W (φ x)) (deriv W (φ x) * deriv φ x) x := fun x =>
      (hW.differentiable one_ne_zero (φ x)).hasDerivAt.comp x
        (h.contDiff.differentiable one_ne_zero x).hasDerivAt
    exact integral_of_hasDerivAt_of_tendsto hd hcross
      ((hW.continuous.tendsto _).comp h.tendsto_atBot)
      ((hW.continuous.tendsto _).comp h.tendsto_atTop)
  refine ⟨hsq, ?_⟩
  unfold fieldEnergy
  simp only [hsplit]
  rw [integral_add hsq (hcross.const_mul σ), integral_const_mul, hI]

/-- **The bound of Bogomolny**: for the potential `W'²/2` every configuration of finite energy from
`a` to `b` has at least the energy `|W(b) - W(a)|`. -/
theorem abs_sub_le_fieldEnergy (hW : ContDiff ℝ 1 W)
    (h : IsFieldConfiguration (fun y => deriv W y ^ 2 / 2) φ π' a b) :
    |W b - W a| ≤ fieldEnergy (fun y => deriv W y ^ 2 / 2) φ π' := by
  have key : ∀ σ : ℝ, σ ^ 2 = 1 →
      σ * (W b - W a) ≤ fieldEnergy (fun y => deriv W y ^ 2 / 2) φ π' := fun σ hσ => by
    rw [(fieldEnergy_eq_add hW h hσ).2]
    exact le_add_of_nonneg_left (integral_nonneg fun x => by positivity)
  refine abs_le'.2 ⟨?_, ?_⟩
  · simpa using key 1 (one_pow 2)
  · simpa only [neg_one_mul] using key (-1) neg_one_sq

/-- The energy is `σ (W(b) - W(a))` exactly for the configurations at rest with
`φ' = σ W'(φ)`. -/
theorem fieldEnergy_eq_mul_sub_iff (hW : ContDiff ℝ 1 W)
    (h : IsFieldConfiguration (fun y => deriv W y ^ 2 / 2) φ π' a b) (hσ : σ ^ 2 = 1) :
    fieldEnergy (fun y => deriv W y ^ 2 / 2) φ π' = σ * (W b - W a)
      ↔ π' = 0 ∧ ∀ x, deriv φ x = σ * deriv W (φ x) := by
  have hc : Continuous φ := h.contDiff.continuous
  have hc' : Continuous (deriv φ) := h.contDiff.continuous_deriv le_rfl
  have hWc : Continuous (deriv W) := hW.continuous_deriv le_rfl
  have hv := h.continuous_velocity
  obtain ⟨hint, heq⟩ := fieldEnergy_eq_add hW h hσ
  have hcont : Continuous fun x => π' x ^ 2 / 2 + (deriv φ x - σ * deriv W (φ x)) ^ 2 / 2 := by
    fun_prop
  rw [heq, add_eq_right, integral_eq_zero_iff_of_nonneg (fun x => by positivity) hint,
    hcont.ae_eq_iff_eq volume continuous_zero, funext_iff, funext_iff, ← forall_and]
  refine forall_congr' fun x => ?_
  have h1 := sq_nonneg (π' x)
  have h2 := sq_nonneg (deriv φ x - σ * deriv W (φ x))
  constructor
  · intro h0
    simp only [Pi.zero_apply] at h0 ⊢
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith),
      sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))⟩
  · rintro ⟨h3, h4⟩
    rw [h3, h4]
    simp

/-- **Equality in the bound of Bogomolny** holds exactly for the configurations at rest that obey
`φ' = W'(φ)` everywhere, or `φ' = -W'(φ)` everywhere. -/
theorem fieldEnergy_eq_abs_sub_iff (hW : ContDiff ℝ 1 W)
    (h : IsFieldConfiguration (fun y => deriv W y ^ 2 / 2) φ π' a b) :
    fieldEnergy (fun y => deriv W y ^ 2 / 2) φ π' = |W b - W a|
      ↔ π' = 0 ∧ ((∀ x, deriv φ x = deriv W (φ x)) ∨ ∀ x, deriv φ x = -deriv W (φ x)) := by
  have h1 := fieldEnergy_eq_mul_sub_iff hW h (one_pow 2)
  have h2 := fieldEnergy_eq_mul_sub_iff hW h neg_one_sq
  simp only [one_mul] at h1
  simp only [neg_one_mul] at h2
  have hle := abs_sub_le_fieldEnergy hW h
  rw [and_or_left, ← h1, ← h2]
  constructor
  · intro he
    rcases abs_choice (W b - W a) with h3 | h3
    · exact Or.inl (he.trans h3)
    · exact Or.inr (he.trans h3)
  · rintro (he | he)
    · exact le_antisymm (he ▸ le_abs_self _) hle
    · exact le_antisymm (he ▸ neg_le_abs _) hle

/-- **The first-order equation implies the field equation**: a solution of `φ' = σ W'(φ)` with
`σ = ±1` is a static solution for the potential `W'²/2`. -/
theorem isStaticSolution_of_firstOrder (hW : ContDiff ℝ 2 W) (hσ : σ ^ 2 = 1)
    (hφ : Differentiable ℝ φ) (h : ∀ x, deriv φ x = σ * deriv W (φ x)) :
    IsStaticSolution (fun y => deriv W y ^ 2 / 2) φ := by
  have hW' : ContDiff ℝ 1 (deriv W) := hW.deriv'
  have hd : deriv φ = fun x => σ * deriv W (φ x) := funext h
  have hφ1 : ContDiff ℝ 1 φ := by
    refine contDiff_one_iff_deriv.2 ⟨hφ, ?_⟩
    rw [hd]
    exact continuous_const.mul (hW'.continuous.comp hφ.continuous)
  have hφ2 : ContDiff ℝ 2 φ := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hφ, by simp, ?_⟩
    rw [hd]
    exact contDiff_const.mul (hW'.comp hφ1)
  have hU : ∀ y, HasDerivAt (fun y => deriv W y ^ 2 / 2) (deriv W y * deriv (deriv W) y) y := by
    intro y
    refine (((hW'.differentiable one_ne_zero y).hasDerivAt.fun_pow 2).div_const 2).congr_deriv ?_
    ring
  refine ⟨fun y => (hU y).differentiableAt, hφ2, fun x => ?_⟩
  have h2 := (((hW'.differentiable one_ne_zero (φ x)).hasDerivAt.comp x
    (hφ x).hasDerivAt).const_mul σ).deriv
  simp only [Function.comp_def] at h2
  rw [hd, h2, (hU _).deriv, h]
  linear_combination (deriv W (φ x) * deriv (deriv W) (φ x)) * hσ

end Bound

end PhysicsMath.ClassicalFieldTheory.Solitons

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Phase separation by motility

Run-and-tumble particles whose speed `v(ρ)` depends on the local density `ρ = R + L`. Then `ρ` and
`Q = R - L` obey `∂ₜρ = -∂ₓ(v Q)` and `∂ₜQ = -∂ₓ(v ρ) - 2γ Q`. Dropping `∂ₜQ`, which relaxes at
the rate `2γ` while `ρ` varies slowly, gives a closed equation

`∂ₜρ = ∂ₓ(𝒟(ρ) ∂ₓρ)`, `𝒟(ρ) = v (v + ρ v')/(2γ)`.

The uniform state is linearly unstable exactly if `d(ρ v)/dρ < 0`, although no particle attracts
another. The functional `F = ∫ f(ρ)` with `f(ρ) = ρ log ρ - ρ + ∫^ρ log v` does not increase and
plays the part of a free energy. Two phases coexist when `f' = log (ρ v)` and `ρ f' - f` agree
(common tangent). For `v = v₀ (1 - ρ/ρ*)` the instability sets in at `ρ = ρ*/2`, but no two
densities coexist, since `ρ v` does not increase again. They do for a speed for which `ρ v`
increases, decreases and increases again.

## Physical assumptions
The equations of run and tumble with a speed that depends on the density (the description of the
system), and the neglect of `∂ₜ(R - L)`, which is an approximation and an input
(`IsAdiabatic`). The derivation of the equation from many particles is not given.

Not covered: interfaces between the phases, and the nonlinear growth of the instability.

## Main definitions
- `motilityDiffusivity`, `SolvesDensityEquation`
- `freeEnergyDensity`, `IsCoexistence`

## Main results
- `densityEquation_of_adiabatic`: the closed equation
- `hasDerivAt_linearized`: its linearization
- `exists_growing_mode_iff`: linear instability iff `d(ρ v)/dρ < 0`
- `hasDerivAt_motilityFreeEnergy`: `dF/dt = -∫ (ρ v²/2γ) (∂ₓ log (ρ v))²`
- `deriv_flux_linear_neg_iff`: instability for `ρ > ρ*/2`
- `not_isCoexistence_linear`, `isCoexistence_humpSpeed`, `flux_humpSpeed_monotone`

## References
- J. Tailleur, M. E. Cates, *Statistical Mechanics of Interacting Run-and-Tumble Bacteria*,
  Phys. Rev. Lett. **100**, 218103 (2008)
- M. E. Cates, J. Tailleur, *Motility-Induced Phase Separation*, Annu. Rev. Condens. Matter Phys.
  **6**, 219 (2015)
-/

@[expose] public section

open Real Set MeasureTheory intervalIntegral Function
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.ActiveMatter

variable {v : ℝ → ℝ} {γ : ℝ}

/-- The effective diffusion coefficient `𝒟(ρ) = v (v + ρ v')/(2γ)`. -/
noncomputable def motilityDiffusivity (v : ℝ → ℝ) (γ r : ℝ) : ℝ :=
  v r * (v r + r * deriv v r) / (2 * γ)

/-- **The closed equation** `∂ₜρ = ∂ₓ(𝒟(ρ) ∂ₓρ)` for the density. -/
structure SolvesDensityEquation (v : ℝ → ℝ) (γ : ℝ) (ρ : ℝ → ℝ → ℝ) : Prop where
  differentiable_density : ∀ t, Differentiable ℝ (ρ t)
  differentiable_flux : ∀ t,
    Differentiable ℝ fun x => motilityDiffusivity v γ (ρ t x) * deriv (ρ t) x
  equation : ∀ t x, HasDerivAt (fun s => ρ s x)
    (deriv (fun y => motilityDiffusivity v γ (ρ t y) * deriv (ρ t) y) x) t

/-! ### The adiabatic elimination -/

/-- The equations of run and tumble with a speed `v(R + L)`, in which `∂ₜ(R - L)` is dropped:
the densities `ρ = R + L` and `Q = R - L` obey `∂ₜρ = -∂ₓ(v(ρ) Q)` and
`0 = -∂ₓ(v(ρ) ρ) - 2γ Q`. -/
structure IsAdiabatic (v : ℝ → ℝ) (γ : ℝ) (ρ Q : ℝ → ℝ → ℝ) : Prop where
  differentiable_flux : ∀ t, Differentiable ℝ fun y => v (ρ t y) * Q t y
  density : ∀ t x, HasDerivAt (fun s => ρ s x) (-deriv (fun y => v (ρ t y) * Q t y) x) t
  polarization : ∀ t x, 0 = -deriv (fun y => v (ρ t y) * ρ t y) x - 2 * γ * Q t x

/-- **The closed equation is the exact consequence of dropping `∂ₜ(R - L)`.** -/
theorem densityEquation_of_adiabatic {ρ Q : ℝ → ℝ → ℝ} (h : IsAdiabatic v γ ρ Q) (hγ : γ ≠ 0)
    (hv : Differentiable ℝ v) (hρ : ∀ t, Differentiable ℝ (ρ t)) (t x : ℝ) :
    HasDerivAt (fun s => ρ s x)
      (deriv (fun y => motilityDiffusivity v γ (ρ t y) * deriv (ρ t) y) x) t := by
  have e : (fun y => motilityDiffusivity v γ (ρ t y) * deriv (ρ t) y)
      = fun y => -(v (ρ t y) * Q t y) := funext fun y => by
    have hd : HasDerivAt (fun y => v (ρ t y) * ρ t y)
        (deriv v (ρ t y) * deriv (ρ t) y * ρ t y + v (ρ t y) * deriv (ρ t) y) y :=
      ((hv _).hasDerivAt.comp y (hρ t y).hasDerivAt).mul (hρ t y).hasDerivAt
    have hQ := h.polarization t y
    rw [hd.deriv] at hQ
    have : Q t y = -(deriv v (ρ t y) * deriv (ρ t) y * ρ t y + v (ρ t y) * deriv (ρ t) y)
        / (2 * γ) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hγ)]
      linear_combination hQ
    rw [this, motilityDiffusivity]
    ring
  rw [e, deriv.fun_neg]
  exact h.density t x

/-! ### Linear stability -/

/-- **The linearization of the equation about the uniform density `ρ₀`** is the diffusion equation
with the coefficient `𝒟(ρ₀)`: the derivative of the right-hand side at `ρ₀ + ε δ` in `ε` at `0`
is `𝒟(ρ₀) δ''`. -/
theorem hasDerivAt_linearized {δ : ℝ → ℝ} {ρ₀ x : ℝ} (hv : ContDiff ℝ 2 v)
    (hδ : ContDiff ℝ 2 δ) :
    HasDerivAt (fun ε => deriv (fun y => motilityDiffusivity v γ (ρ₀ + ε * δ y)
        * deriv (fun z => ρ₀ + ε * δ z) y) x)
      (motilityDiffusivity v γ ρ₀ * deriv (deriv δ) x) 0 := by
  set D := motilityDiffusivity v γ with hD
  have hv' : ContDiff ℝ 1 (deriv v) := hv.deriv'
  have hDc : ContDiff ℝ 1 D := by
    rw [hD]
    unfold motilityDiffusivity
    exact ((hv.of_le one_le_two).mul ((hv.of_le one_le_two).add
      (contDiff_id.mul hv'))).div_const _
  have hD' : Continuous (deriv D) := hDc.continuous_deriv_one
  have hδd : ∀ y, HasDerivAt δ (deriv δ y) y := fun y =>
    (hδ.differentiable two_ne_zero y).hasDerivAt
  have hδdd : HasDerivAt (deriv δ) (deriv (deriv δ) x) x :=
    (hδ.differentiable_deriv_two x).hasDerivAt
  have e : ∀ ε, deriv (fun y => D (ρ₀ + ε * δ y) * deriv (fun z => ρ₀ + ε * δ z) y) x
      = ε * (deriv D (ρ₀ + ε * δ x) * (ε * deriv δ x) * deriv δ x
        + D (ρ₀ + ε * δ x) * deriv (deriv δ) x) := fun ε => by
    have h1 : (fun y => D (ρ₀ + ε * δ y) * deriv (fun z => ρ₀ + ε * δ z) y)
        = fun y => D (ρ₀ + ε * δ y) * (ε * deriv δ y) := funext fun y => by
      rw [(((hδd y).const_mul ε).const_add ρ₀).deriv]
    have h2 := ((hDc.differentiable one_ne_zero _).hasDerivAt.comp x
      (((hδd x).const_mul ε).const_add ρ₀)).mul (hδdd.const_mul ε)
    rw [h1]
    refine h2.deriv.trans ?_
    simp only [comp_apply]
    ring
  simp only [e]
  have hA : ContinuousAt (fun ε : ℝ => deriv D (ρ₀ + ε * δ x) * (ε * deriv δ x) * deriv δ x
      + D (ρ₀ + ε * δ x) * deriv (deriv δ) x) 0 := by
    have := hDc.continuous
    exact (by fun_prop : Continuous fun ε : ℝ => deriv D (ρ₀ + ε * δ x) * (ε * deriv δ x)
      * deriv δ x + D (ρ₀ + ε * δ x) * deriv (deriv δ) x).continuousAt
  -- the derivative of `ε A(ε)` at `0` is `A(0)`
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h0 := hA.tendsto
  simp only [zero_mul, mul_zero, add_zero, zero_add] at h0
  refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  simp only [zero_add, zero_mul, smul_eq_mul, sub_zero]
  rw [inv_mul_cancel_left₀ hε]

/-- **A growing mode.** The linearized equation `∂ₜδ = 𝒟 ∂ₓ²δ` has a solution `e^{λt} cos(qx)`
with `q ≠ 0` and `λ > 0` exactly if `𝒟 < 0`. -/
private theorem exists_growing_mode_iff_neg (D : ℝ) :
    (∃ q lam : ℝ, q ≠ 0 ∧ 0 < lam ∧ ∀ t x : ℝ,
      HasDerivAt (fun s => exp (lam * s) * cos (q * x))
        (D * deriv (deriv fun y => exp (lam * t) * cos (q * y)) x) t) ↔ D < 0 := by
  have hdd : ∀ q c x : ℝ,
      deriv (deriv fun y => c * cos (q * y)) x = -(q ^ 2) * (c * cos (q * x)) := fun q c x => by
    have h1 : (deriv fun y => c * cos (q * y)) = fun y => c * (-sin (q * y) * q) := by
      funext y
      exact ((((hasDerivAt_id y).const_mul q).cos).const_mul c).congr_deriv
        (by simp only [id, mul_one]) |>.deriv
    have h2 : HasDerivAt (fun y => c * (-sin (q * y) * q)) (c * (-(cos (q * x) * q) * q)) x := by
      have := ((((hasDerivAt_id x).const_mul q).sin).neg.mul_const q).const_mul c
      simpa only [id, mul_one, Pi.neg_apply] using this
    rw [h1, h2.deriv]
    ring
  have ht : ∀ lam c t : ℝ, HasDerivAt (fun s => exp (lam * s) * c)
      (exp (lam * t) * lam * c) t := fun lam c t => by
    simpa using (((hasDerivAt_id t).const_mul lam).exp).mul_const c
  constructor
  · rintro ⟨q, lam, hq, hlam, h⟩
    have := (h 0 0).unique (ht lam (cos (q * 0)) 0)
    rw [hdd] at this
    simp only [mul_zero, exp_zero, cos_zero, mul_one, one_mul] at this
    by_contra hD
    have := mul_nonneg (not_lt.1 hD) (sq_nonneg q)
    linarith
  · intro hD
    refine ⟨1, -D, one_ne_zero, neg_pos.2 hD, fun t x => ?_⟩
    refine (ht (-D) (cos (1 * x)) t).congr_deriv ?_
    rw [hdd]
    ring

/-- **The uniform density `ρ₀` is linearly unstable exactly if `ρ v(ρ)` decreases there.** -/
theorem exists_growing_mode_iff {ρ₀ : ℝ} (hγ : 0 < γ) (hv : 0 < v ρ₀)
    (hd : DifferentiableAt ℝ v ρ₀) :
    (∃ q lam : ℝ, q ≠ 0 ∧ 0 < lam ∧ ∀ t x : ℝ,
      HasDerivAt (fun s => exp (lam * s) * cos (q * x))
        (motilityDiffusivity v γ ρ₀
          * deriv (deriv fun y => exp (lam * t) * cos (q * y)) x) t)
      ↔ deriv (fun r => r * v r) ρ₀ < 0 := by
  have e : deriv (fun r => r * v r) ρ₀ = v ρ₀ + ρ₀ * deriv v ρ₀ := by
    rw [((hasDerivAt_id' ρ₀).fun_mul hd.hasDerivAt).deriv, one_mul]
  rw [exists_growing_mode_iff_neg, motilityDiffusivity, e,
    div_lt_iff₀ (mul_pos two_pos hγ), zero_mul]
  conv_lhs => rw [← mul_zero (v ρ₀)]
  exact mul_lt_mul_iff_right₀ hv

/-! ### The free energy -/

/-- The free energy density `ρ log ρ - ρ + ∫_{r₀}^ρ log v`; the reference density `r₀` only adds a
constant. -/
noncomputable def freeEnergyDensity (v : ℝ → ℝ) (r₀ r : ℝ) : ℝ :=
  r * log r - r + ∫ u in r₀..r, log (v u)

variable {M r₀ r : ℝ}

/-- `f'(ρ) = log (ρ v(ρ))`. -/
theorem hasDerivAt_freeEnergyDensity (hv : ContinuousOn v (Ioo 0 M))
    (hpos : ∀ u ∈ Ioo 0 M, 0 < v u) (hr₀ : r₀ ∈ Ioo 0 M) (hr : r ∈ Ioo 0 M) :
    HasDerivAt (freeEnergyDensity v r₀) (log (r * v r)) r := by
  have hlog : ContinuousOn (fun u => log (v u)) (Ioo 0 M) :=
    hv.log fun u hu => (hpos u hu).ne'
  have hint : HasDerivAt (fun r => ∫ u in r₀..r, log (v u)) (log (v r)) r :=
    integral_hasDerivAt_right (hlog.mono (ordConnected_Ioo.uIcc_subset hr₀ hr)).intervalIntegrable
      (hlog.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hlog.continuousAt (isOpen_Ioo.mem_nhds hr))
  have h1 := ((hasDerivAt_mul_log hr.1.ne').sub (hasDerivAt_id' r)).add hint
  refine h1.congr_deriv ?_
  rw [log_mul hr.1.ne' (hpos r hr).ne']
  ring

/-- **The free energy does not increase**: for a solution with the period `ℓ` and densities in
`(0, M)`, `dF/dt = -∫₀^ℓ (ρ v²/2γ) (∂ₓ log (ρ v))²`. -/
theorem hasDerivAt_motilityFreeEnergy {ρ : ℝ → ℝ → ℝ} {ℓ : ℝ} (h : SolvesDensityEquation v γ ρ)
    (hγ : γ ≠ 0) (hv : ContDiffOn ℝ 2 v (Ioo 0 M)) (hpos : ∀ u ∈ Ioo 0 M, 0 < v u)
    (hr₀ : r₀ ∈ Ioo 0 M) (hρ : ContDiff ℝ 2 (uncurry ρ)) (hmem : ∀ t x, ρ t x ∈ Ioo 0 M)
    (hper : ∀ t, Periodic (ρ t) ℓ) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in 0..ℓ, freeEnergyDensity v r₀ (ρ s x))
      (-∫ x in 0..ℓ, ρ t x * v (ρ t x) ^ 2 / (2 * γ)
        * deriv (fun y => log (ρ t y * v (ρ t y))) x ^ 2) t := by
  have hvc : ContinuousOn v (Ioo 0 M) := hv.continuousOn
  have hvat : ∀ u ∈ Ioo 0 M, ContDiffAt ℝ 2 v u := fun u hu =>
    hv.contDiffAt (isOpen_Ioo.mem_nhds hu)
  have hvd : ∀ u ∈ Ioo 0 M, HasDerivAt v (deriv v u) u := fun u hu =>
    ((hvat u hu).differentiableAt two_ne_zero).hasDerivAt
  have hρc : Continuous (uncurry ρ) := hρ.continuous
  -- the time derivative of the density
  set ρt : ℝ → ℝ → ℝ := fun s x => fderiv ℝ (uncurry ρ) (s, x) (1, 0) with hρt
  have hρtc : Continuous (uncurry ρt) :=
    (hρ.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have hdt : ∀ s x, HasDerivAt (fun s => ρ s x) (ρt s x) s := fun s x => by
    have h1 : HasFDerivAt (uncurry ρ) (fderiv ℝ (uncurry ρ) (s, x)) (s, x) :=
      (hρ.differentiable two_ne_zero _).hasFDerivAt
    exact h1.comp_hasDerivAt (f := fun s => (s, x)) s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  have hρx : ∀ s, ContDiff ℝ 2 (ρ s) := fun s => hρ.comp (contDiff_prodMk_right s)
  have hρd : ∀ s y, HasDerivAt (ρ s) (deriv (ρ s) y) y := fun s y =>
    ((hρx s).differentiable two_ne_zero y).hasDerivAt
  -- differentiate under the integral
  set μ : ℝ → ℝ → ℝ := fun s x => log (ρ s x * v (ρ s x)) with hμ
  have hμc : Continuous (uncurry μ) :=
    (hρc.mul (hvc.comp_continuous hρc fun p => hmem _ _)).log fun p =>
      (mul_pos (hmem _ _).1 (hpos _ (hmem _ _))).ne'
  have hF : Continuous fun p : ℝ × ℝ => freeEnergyDensity v r₀ (ρ p.1 p.2) := by
    have : ContinuousOn (freeEnergyDensity v r₀) (Ioo 0 M) := fun u hu =>
      (hasDerivAt_freeEnergyDensity hvc hpos hr₀ hu).continuousAt.continuousWithinAt
    exact this.comp_continuous hρc fun p => hmem _ _
  have hdF : ∀ s x, HasDerivAt (fun s => freeEnergyDensity v r₀ (ρ s x)) (μ s x * ρt s x) s :=
    fun s x => (hasDerivAt_freeEnergyDensity hvc hpos hr₀ (hmem s x)).comp (h := fun s => ρ s x) s
      (hdt s x)
  have hGc : Continuous (uncurry fun s x => μ s x * ρt s x) := hμc.mul hρtc
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
    (isCompact_uIcc (a := 0) (b := ℓ))).exists_bound_of_continuousOn hGc.continuousOn
  have hslice : ∀ s, Continuous fun x => freeEnergyDensity v r₀ (ρ s x) := fun s =>
    hF.comp (Continuous.prodMk_right s)
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun s x => freeEnergyDensity v r₀ (ρ s x))
    (F' := fun s x => μ s x * ρt s x) (x₀ := t) (a := 0) (b := ℓ) (bound := fun _ => C)
    (s := Icc (t - 1) (t + 1)) (Icc_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun s => (hslice s).aestronglyMeasurable)
    ((hslice t).intervalIntegrable _ _)
    (hGc.comp (Continuous.prodMk_right t)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x hx s hs => hC (s, x) ⟨hs, uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const (Filter.Eventually.of_forall fun x _ s _ => hdF s x)).2
  refine key.congr_deriv ?_
  -- integrate by parts
  set J : ℝ → ℝ := fun y => motilityDiffusivity v γ (ρ t y) * deriv (ρ t) y with hJ
  set μ' : ℝ → ℝ := fun y => (v (ρ t y) + ρ t y * deriv v (ρ t y)) * deriv (ρ t) y
    / (ρ t y * v (ρ t y)) with hμ'
  have hμd : ∀ y, HasDerivAt (μ t) (μ' y) y := fun y => by
    have hu := hmem t y
    refine (((hρd t y).mul ((hvd _ hu).comp y (hρd t y))).log
      (mul_pos hu.1 (hpos _ hu)).ne').congr_deriv ?_
    simp only [hμ', comp_apply, Pi.mul_apply]
    ring
  have hρtJ : ∀ x, ρt t x = deriv J x := fun x => (hdt t x).unique (h.equation t x)
  have hρ'c : Continuous (deriv (ρ t)) := (hρx t).continuous_deriv one_le_two
  have hρsc : Continuous (ρ t) := (hρx t).continuous
  have hvρc : Continuous fun y => v (ρ t y) := hvc.comp_continuous hρsc fun y => hmem _ _
  have hv'ρc : Continuous fun y => deriv v (ρ t y) := by
    have : ContinuousOn (deriv v) (Ioo 0 M) :=
      hv.continuousOn_deriv_of_isOpen isOpen_Ioo one_le_two
    exact this.comp_continuous hρsc fun y => hmem _ _
  have hμ'c : Continuous μ' :=
    ((hvρc.add (hρsc.mul hv'ρc)).mul hρ'c).div (hρsc.mul hvρc) fun y =>
      (mul_pos (hmem t y).1 (hpos _ (hmem t y))).ne'
  have hJ'c : Continuous (deriv J) := by
    have : deriv J = ρt t := funext fun x => (hρtJ x).symm
    rw [this]
    exact hρtc.comp (Continuous.prodMk_right t)
  have hparts := integral_mul_deriv_eq_deriv_mul (a := 0) (b := ℓ) (u := μ t) (v := J)
    (u' := μ') (v' := deriv J) (fun y _ => hμd y)
    (fun y _ => (h.differentiable_flux t y).hasDerivAt) (hμ'c.intervalIntegrable _ _)
    (hJ'c.intervalIntegrable _ _)
  have hper' : Periodic (deriv (ρ t)) ℓ := fun x => by
    rw [← deriv_comp_add_const, funext (hper t)]
  have hbd : μ t ℓ * J ℓ = μ t 0 * J 0 := by
    have h1 : ρ t ℓ = ρ t 0 := by simpa using hper t 0
    have h2 : deriv (ρ t) ℓ = deriv (ρ t) 0 := by simpa using hper' 0
    simp only [hμ, hJ, h1, h2]
  simp only [hρtJ]
  rw [hparts, hbd, sub_self, zero_sub, neg_inj]
  refine integral_congr fun x _ => ?_
  have hu := hmem t x
  have h1 := hu.1.ne'
  have h2 := (hpos _ hu).ne'
  change μ' x * J x = ρ t x * v (ρ t x) ^ 2 / (2 * γ) * deriv (μ t) x ^ 2
  rw [(hμd x).deriv]
  simp only [hμ', hJ, motilityDiffusivity]
  field_simp

/-- **The free energy does not increase.** -/
theorem antitone_motilityFreeEnergy {ρ : ℝ → ℝ → ℝ} {ℓ : ℝ} (h : SolvesDensityEquation v γ ρ)
    (hγ : 0 < γ) (hℓ : 0 ≤ ℓ) (hv : ContDiffOn ℝ 2 v (Ioo 0 M)) (hpos : ∀ u ∈ Ioo 0 M, 0 < v u)
    (hr₀ : r₀ ∈ Ioo 0 M) (hρ : ContDiff ℝ 2 (uncurry ρ)) (hmem : ∀ t x, ρ t x ∈ Ioo 0 M)
    (hper : ∀ t, Periodic (ρ t) ℓ) :
    Antitone fun s => ∫ x in 0..ℓ, freeEnergyDensity v r₀ (ρ s x) := by
  have hd := hasDerivAt_motilityFreeEnergy h hγ.ne' hv hpos hr₀ hρ hmem hper
  refine antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt) fun t => ?_
  rw [(hd t).deriv, neg_nonpos]
  exact integral_nonneg hℓ fun x _ => mul_nonneg
    (div_nonneg (mul_nonneg (hmem t x).1.le (sq_nonneg _)) (mul_pos two_pos hγ).le) (sq_nonneg _)

/-! ### Coexistence -/

/-- **Coexistence of the densities `ρ₁ < ρ₂`**: a common tangent of the free energy density, that
is equal "chemical potentials" `f' = log (ρ v)` and equal "pressures" `ρ f' - f`. -/
structure IsCoexistence (v : ℝ → ℝ) (r₀ ρ₁ ρ₂ : ℝ) : Prop where
  lt : ρ₁ < ρ₂
  potential : log (ρ₁ * v ρ₁) = log (ρ₂ * v ρ₂)
  pressure : ρ₁ * log (ρ₁ * v ρ₁) - freeEnergyDensity v r₀ ρ₁
    = ρ₂ * log (ρ₂ * v ρ₂) - freeEnergyDensity v r₀ ρ₂

/-- The speed `v₀ (1 - ρ/ρ*)`. -/
noncomputable def linearSpeed (v₀ ρs r : ℝ) : ℝ := v₀ * (1 - r / ρs)

/-- **For the speed `v₀ (1 - ρ/ρ*)` the uniform state is unstable exactly for `ρ > ρ*/2`.** -/
theorem deriv_flux_linear_neg_iff {v₀ ρs : ℝ} (hv₀ : 0 < v₀) (hρs : 0 < ρs) (r : ℝ) :
    deriv (fun r => r * linearSpeed v₀ ρs r) r < 0 ↔ ρs / 2 < r := by
  have h : HasDerivAt (fun r => r * linearSpeed v₀ ρs r) (v₀ * (1 - 2 * r / ρs)) r := by
    refine ((hasDerivAt_id' r).mul ((((hasDerivAt_id' r).div_const ρs).const_sub 1).const_mul
      v₀)).congr_deriv ?_
    ring
  have e : v₀ * (1 - 2 * r / ρs) < 0 ↔ 1 - 2 * r / ρs < 0 := by
    conv_lhs => rw [← mul_zero v₀]
    exact mul_lt_mul_iff_right₀ hv₀
  rw [h.deriv, e, sub_neg, one_lt_div hρs, div_lt_iff₀' two_pos]

/-- **No coexistence for the linear speed.** -/
theorem not_isCoexistence_linear {v₀ ρs r₀ ρ₁ ρ₂ : ℝ} (hv₀ : 0 < v₀) (hr₀ : r₀ ∈ Ioo 0 ρs)
    (h₁ : ρ₁ ∈ Ioo 0 ρs) (h₂ : ρ₂ ∈ Ioo 0 ρs) :
    ¬IsCoexistence (linearSpeed v₀ ρs) r₀ ρ₁ ρ₂ := by
  intro h
  have hρs : 0 < ρs := h₁.1.trans h₁.2
  have hpos : ∀ u ∈ Ioo 0 ρs, 0 < linearSpeed v₀ ρs u := fun u hu =>
    mul_pos hv₀ (sub_pos.2 ((div_lt_one hρs).2 hu.2))
  have hc : Continuous (linearSpeed v₀ ρs) := by
    unfold linearSpeed
    fun_prop
  have hsub : Icc ρ₁ ρ₂ ⊆ Ioo 0 ρs := Icc_subset_Ioo h₁.1 h₂.2
  have hd := fun u (hu : u ∈ Icc ρ₁ ρ₂) =>
    hasDerivAt_freeEnergyDensity (M := ρs) hc.continuousOn hpos hr₀ (hsub hu)
  set μ := log (ρ₁ * linearSpeed v₀ ρs ρ₁) with hμ
  -- the flux `ρ v` is concave, so it is larger in between
  have hflux : ρ₁ * linearSpeed v₀ ρs ρ₁ = ρ₂ * linearSpeed v₀ ρs ρ₂ :=
    log_injOn_pos (mul_pos h₁.1 (hpos _ h₁)) (mul_pos h₂.1 (hpos _ h₂)) h.potential
  have hsum : ρ₁ + ρ₂ = ρs := by
    have e : v₀ * (ρ₂ - ρ₁) * (ρs - (ρ₁ + ρ₂)) / ρs = 0 := by
      have : ρ₂ * linearSpeed v₀ ρs ρ₂ - ρ₁ * linearSpeed v₀ ρs ρ₁
          = v₀ * (ρ₂ - ρ₁) * (ρs - (ρ₁ + ρ₂)) / ρs := by
        have := hρs.ne'
        unfold linearSpeed
        field_simp
        ring
      rw [← this, hflux, sub_self]
    rw [div_eq_zero_iff, or_iff_left hρs.ne', mul_eq_zero,
      or_iff_right (mul_ne_zero hv₀.ne' (sub_pos.2 h.lt).ne')] at e
    linarith
  have hbetween : ∀ u ∈ Ioo ρ₁ ρ₂, μ < log (u * linearSpeed v₀ ρs u) := fun u hu => by
    refine log_lt_log (mul_pos h₁.1 (hpos _ h₁)) (sub_pos.1 ?_)
    have e : u * linearSpeed v₀ ρs u - ρ₁ * linearSpeed v₀ ρs ρ₁
        = v₀ * ((u - ρ₁) * (ρ₂ - u)) / ρs := by
      have := hρs.ne'
      rw [← hsum] at this ⊢
      unfold linearSpeed
      field_simp
      ring
    rw [e]
    exact div_pos (mul_pos hv₀ (mul_pos (sub_pos.2 hu.1) (sub_pos.2 hu.2))) hρs
  have hmono : StrictMonoOn (fun u => freeEnergyDensity (linearSpeed v₀ ρs) r₀ u - μ * u)
      (Icc ρ₁ ρ₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun u hu =>
      ((hd u hu).sub ((hasDerivAt_id' u).const_mul μ)).continuousAt.continuousWithinAt)
      fun u hu => ?_
    rw [interior_Icc] at hu
    have := (hd u (Ioo_subset_Icc_self hu)).fun_sub ((hasDerivAt_id' u).const_mul μ)
    rw [this.deriv, mul_one, sub_pos]
    exact hbetween u hu
  have hlt := hmono (left_mem_Icc.2 h.lt.le) (right_mem_Icc.2 h.lt.le) h.lt
  have hp := h.pressure
  rw [← h.potential, ← hμ] at hp
  simp only at hlt
  linarith

/-- A speed for which `ρ v(ρ) = e^{(ρ-2)³ - (ρ-2)}` increases, decreases and increases again. -/
noncomputable def humpSpeed (r : ℝ) : ℝ := exp ((r - 2) ^ 3 - (r - 2)) / r

/-- **Two densities coexist** for this speed: `ρ = 1` and `ρ = 3`. -/
theorem isCoexistence_humpSpeed : IsCoexistence humpSpeed 1 1 3 := by
  have hflux : ∀ u : ℝ, 0 < u → log (u * humpSpeed u) = (u - 2) ^ 3 - (u - 2) := fun u hu => by
    rw [humpSpeed, mul_div_cancel₀ _ hu.ne', log_exp]
  have hpos : ∀ u ∈ Ioo (0 : ℝ) 4, 0 < humpSpeed u := fun u hu => div_pos (exp_pos _) hu.1
  have hc : ContinuousOn humpSpeed (Ioo 0 4) :=
    ContinuousOn.div (by fun_prop) continuousOn_id fun u hu => hu.1.ne'
  have hsub : uIcc (1 : ℝ) 3 ⊆ Ioo 0 4 := by
    rw [uIcc_of_le (by norm_num)]
    exact Icc_subset_Ioo (by norm_num) (by norm_num)
  have h13 : freeEnergyDensity humpSpeed 1 3 - freeEnergyDensity humpSpeed 1 1 = 0 := by
    have hF : ∀ u ∈ uIcc (1 : ℝ) 3, HasDerivAt (freeEnergyDensity humpSpeed 1)
        ((u - 2) ^ 3 - (u - 2)) u := fun u hu => by
      rw [← hflux u (hsub hu).1]
      exact hasDerivAt_freeEnergyDensity hc hpos ⟨one_pos, by norm_num⟩ (hsub hu)
    have hG : ∀ u : ℝ, HasDerivAt (fun u => (u - 2) ^ 4 / 4 - (u - 2) ^ 2 / 2)
        ((u - 2) ^ 3 - (u - 2)) u := fun u => by
      have h := (hasDerivAt_id' u).sub_const 2
      refine ((h.fun_pow 4).div_const 4 |>.fun_sub ((h.fun_pow 2).div_const 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have hi : IntervalIntegrable (fun u : ℝ => (u - 2) ^ 3 - (u - 2)) volume 1 3 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [← integral_eq_sub_of_hasDerivAt hF hi, integral_eq_sub_of_hasDerivAt (fun u _ => hG u) hi]
    norm_num
  have h1 : log (1 * humpSpeed 1) = 0 := by
    rw [hflux 1 one_pos]
    norm_num
  have h3 : log (3 * humpSpeed 3) = 0 := by
    rw [hflux 3 three_pos]
    norm_num
  refine ⟨by norm_num, by rw [h1, h3], ?_⟩
  rw [h1, h3, mul_zero, mul_zero, zero_sub, zero_sub, neg_inj]
  exact (sub_eq_zero.1 h13).symm

/-- The flux `ρ v(ρ)` of `humpSpeed` increases, decreases and increases again. -/
theorem flux_humpSpeed_monotone :
    StrictMonoOn (fun r => r * humpSpeed r) (Ioc 0 (2 - √(1 / 3)))
      ∧ StrictAntiOn (fun r => r * humpSpeed r) (Icc (2 - √(1 / 3)) (2 + √(1 / 3)))
      ∧ StrictMonoOn (fun r => r * humpSpeed r) (Ici (2 + √(1 / 3))) := by
  set c := √(1 / 3) with hc
  have hc0 : 0 < c := sqrt_pos.2 (by norm_num)
  have hc2 : c ^ 2 = 1 / 3 := sq_sqrt (by norm_num)
  have hc1 : c < 2 := by nlinarith
  set g : ℝ → ℝ := fun r => exp ((r - 2) ^ 3 - (r - 2)) with hg
  have hd : ∀ r, HasDerivAt g (g r * (3 * (r - 2) ^ 2 - 1)) r := fun r => by
    have h := (hasDerivAt_id' r).sub_const 2
    refine ((h.fun_pow 3).fun_sub h).exp.congr_deriv ?_
    simp only [hg, Nat.cast_ofNat, Nat.add_one_sub_one, mul_one]
  have hcont : Continuous g := continuous_iff_continuousAt.2 fun r => (hd r).continuousAt
  have heq : ∀ r : ℝ, 0 < r → g r = r * humpSpeed r := fun r hr => by
    rw [humpSpeed, mul_div_cancel₀ _ hr.ne']
  have hsign : ∀ r, 0 < deriv g r ↔ c ^ 2 < (r - 2) ^ 2 := fun r => by
    rw [(hd r).deriv, mul_pos_iff_of_pos_left (exp_pos _), hc2]
    constructor <;> intro <;> linarith
  have hsign' : ∀ r, deriv g r < 0 ↔ (r - 2) ^ 2 < c ^ 2 := fun r => by
    have e : g r * (3 * (r - 2) ^ 2 - 1) < 0 ↔ 3 * (r - 2) ^ 2 - 1 < 0 := by
      conv_lhs => rw [← mul_zero (g r)]
      exact mul_lt_mul_iff_right₀ (exp_pos _)
    rw [(hd r).deriv, e, hc2]
    constructor <;> intro <;> linarith
  have h1 : StrictMonoOn g (Ioc 0 (2 - c)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) hcont.continuousOn fun r hr => ?_
    rw [interior_Ioc] at hr
    rw [hsign]
    nlinarith [hr.2]
  have h2 : StrictAntiOn g (Icc (2 - c) (2 + c)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun r hr => ?_
    rw [interior_Icc] at hr
    rw [hsign']
    nlinarith [hr.1, hr.2]
  have h3 : StrictMonoOn g (Ici (2 + c)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn fun r hr => ?_
    rw [interior_Ici] at hr
    rw [hsign]
    have : c < r - 2 := by linarith [mem_Ioi.1 hr]
    nlinarith
  exact ⟨h1.congr fun r hr => heq r hr.1,
    h2.congr fun r hr => heq r ((sub_pos.2 hc1).trans_le hr.1),
    h3.congr fun r hr => heq r ((add_pos two_pos hc0).trans_le (mem_Ici.1 hr))⟩

end PhysicsMath.StatisticalMechanics.ActiveMatter

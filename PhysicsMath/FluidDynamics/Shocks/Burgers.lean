module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.HeatKernelBounded
public import PhysicsMath.Mathematics.PlaneDerivativesAt

/-!
# Burgers' equation and the transformation of Cole and Hopf

Burgers' equation `∂ₜu + u ∂ₓu = ν ∂ₓ²u` for a velocity field on a line. With `u = ∂ₓh` it
follows from `∂ₜh + (∂ₓh)²/2 = ν ∂ₓ²h`, and `θ = e^{-h/(2ν)}` turns this into the diffusion
equation `∂ₜθ = ν ∂ₓ²θ`. So `u = -2ν ∂ₓθ/θ` solves Burgers' equation for every positive solution
`θ` of the diffusion equation, and with the heat kernel one obtains a solution for given initial
data.

## Physical assumptions
Burgers' equation, a model for a flow without pressure and with viscosity `ν`. It describes the
system and is not derived here, neither from the Navier–Stokes equations nor from particles.

## Main definitions
- `BurgersAt ν f u t x`: `∂ₜu + u ∂ₓu = ν ∂ₓ²u + f` at the point `(t, x)`
- `PotentialBurgersAt ν f h t x`: `∂ₜh + (∂ₓh)²/2 = ν ∂ₓ²h + f`
- `HeatAt D θ t x`: `∂ₜθ = D ∂ₓ²θ`
- `coleHopfPotential ν h₀`: the solution `h` with the initial value `h₀`

## Main results
- `burgersAt_of_potential`: `u = ∂ₓh` solves Burgers' equation with the source `∂ₓf`
- `heatAt_exp_iff`: `θ = e^{-h/(2ν)}` solves the diffusion equation iff `h` solves the potential
  equation
- `burgersAt_coleHopf`: **the transformation of Cole and Hopf**
- `potentialBurgersAt_coleHopfPotential`, `burgersAt_coleHopfPotential`,
  `tendsto_coleHopfPotential`: the solution for initial data `h₀` that are bounded from below

## Not covered
Uniqueness of the solution, initial data `h₀` that are unbounded from below, the Burgers equation
as a limit of the exclusion process.

## References
- J. M. Burgers, *A mathematical model illustrating the theory of turbulence*, Adv. Appl. Mech.
  **1**, 171 (1948)
- E. Hopf, *The partial differential equation uₜ + uuₓ = μuₓₓ*, Commun. Pure Appl. Math. **3**,
  201 (1950)
- J. D. Cole, *On a quasi-linear parabolic equation occurring in aerodynamics*, Q. Appl. Math.
  **9**, 225 (1951)
-/

@[expose] public section

open Real Filter MeasureTheory PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.FluidDynamics.Shocks

variable {ν D t x : ℝ} {f h θ u : ℝ → ℝ → ℝ}

/-- Burgers' equation with the source `f` at the point `(t, x)`:
`∂ₜu + u ∂ₓu = ν ∂ₓ²u + f`. -/
def BurgersAt (ν : ℝ) (f u : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  deriv (fun s => u s x) t + u t x * deriv (u t) x = ν * deriv (deriv (u t)) x + f t x

/-- The equation for the potential `h` of the velocity `u = ∂ₓh`:
`∂ₜh + (∂ₓh)²/2 = ν ∂ₓ²h + f`. -/
def PotentialBurgersAt (ν : ℝ) (f h : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  deriv (fun s => h s x) t + deriv (h t) x ^ 2 / 2 = ν * deriv (deriv (h t)) x + f t x

/-- The diffusion equation `∂ₜθ = D ∂ₓ²θ` at the point `(t, x)`. -/
def HeatAt (D : ℝ) (θ : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  deriv (fun s => θ s x) t = D * deriv (deriv (θ t)) x

/-! ### Dependence on the values near the point -/

private theorem time_eventuallyEq {g g' : ℝ → ℝ → ℝ} (hg : ↿g =ᶠ[𝓝 (t, x)] ↿g') :
    (fun s => g s x) =ᶠ[𝓝 t] fun s => g' s x :=
  (Continuous.prodMk_left x).continuousAt.eventually hg

private theorem space_eventuallyEq {g g' : ℝ → ℝ → ℝ} (hg : ↿g =ᶠ[𝓝 (t, x)] ↿g') :
    g t =ᶠ[𝓝 x] g' t :=
  (Continuous.prodMk_right t).continuousAt.eventually hg

theorem HeatAt.congr {θ' : ℝ → ℝ → ℝ} (h : HeatAt D θ t x) (hθ : ↿θ =ᶠ[𝓝 (t, x)] ↿θ') :
    HeatAt D θ' t x := by
  rwa [HeatAt, ← (time_eventuallyEq hθ).deriv_eq, ← (space_eventuallyEq hθ).deriv.deriv_eq]

theorem BurgersAt.congr {u' : ℝ → ℝ → ℝ} (h : BurgersAt ν f u t x)
    (hu : ↿u =ᶠ[𝓝 (t, x)] ↿u') : BurgersAt ν f u' t x := by
  rwa [BurgersAt, ← (time_eventuallyEq hu).deriv_eq, ← (space_eventuallyEq hu).deriv_eq,
    ← (space_eventuallyEq hu).deriv.deriv_eq, ← (space_eventuallyEq hu).eq_of_nhds]

/-! ### From the potential to the velocity -/

/-- **The velocity `u = ∂ₓh` solves Burgers' equation** with the source `∂ₓf`, if the potential
`h` solves its equation with the source `f` near `x`. -/
theorem burgersAt_of_potential (hh : ContDiffAt ℝ 3 ↿h (t, x))
    (heq : ∀ᶠ y in 𝓝 x, PotentialBurgersAt ν f h t y) :
    BurgersAt ν (fun t x => deriv (f t) x) (fun t x => deriv (h t) x) t x := by
  have h2 : ContDiffAt ℝ 2 ↿h (t, x) := hh.of_le (by norm_num)
  set w : ℝ → ℝ := deriv (h t) with hw
  have hw2 : ContDiffAt ℝ 2 w x :=
    contDiffAt_deriv (m := 2) ((contDiffAt_space hh).of_le (by norm_num))
  have hwd : DifferentiableAt ℝ w x := hw2.differentiableAt two_ne_zero
  have hw'd : DifferentiableAt ℝ (deriv w) x :=
    (contDiffAt_deriv (m := 1) (hw2.of_le (by norm_num))).differentiableAt (by simp)
  have htd := differentiableAt_space_deriv_time h2
  have hfd : DifferentiableAt ℝ (f t) x := by
    refine ((htd.add ((hwd.pow 2).div_const 2)).sub (hw'd.const_mul ν)).congr_of_eventuallyEq ?_
    filter_upwards [heq] with y hy
    simp only [PotentialBurgersAt, ← hw] at hy
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    linarith
  have heq' : (fun y => deriv (fun s => h s y) t)
      =ᶠ[𝓝 x] fun y => ν * deriv w y + f t y - w y ^ 2 / 2 := by
    filter_upwards [heq] with y hy
    simp only [PotentialBurgersAt, ← hw] at hy
    linarith
  have hr : HasDerivAt (fun y => ν * deriv w y + f t y - w y ^ 2 / 2)
      (ν * deriv (deriv w) x + deriv (f t) x - w x * deriv w x) x := by
    refine (((hw'd.hasDerivAt.const_mul ν).add hfd.hasDerivAt).sub
      ((hwd.hasDerivAt.fun_pow 2).div_const 2)).congr_deriv ?_
    norm_num
    ring
  have htime : deriv (fun s => deriv (h s) x) t
      = ν * deriv (deriv w) x + deriv (f t) x - w x * deriv w x := by
    rw [(hasDerivAt_time_deriv_space h2).deriv, heq'.deriv_eq, hr.deriv]
  simp only [BurgersAt, ← hw, htime]
  ring

/-! ### The diffusion equation -/

/-- `θ = e^{-h/(2ν)}` solves the diffusion equation exactly if `h` solves the potential
equation. -/
theorem heatAt_exp_iff (hν : ν ≠ 0) (hh : ContDiffAt ℝ 2 ↿h (t, x)) :
    HeatAt ν (fun t x => exp (-h t x / (2 * ν))) t x ↔ PotentialBurgersAt ν 0 h t x := by
  set w : ℝ → ℝ := deriv (h t) with hw
  have hsp : ContDiffAt ℝ 2 (h t) x := contDiffAt_space hh
  have hwd : DifferentiableAt ℝ w x :=
    (contDiffAt_deriv (m := 1) (hsp.of_le (by norm_num))).differentiableAt (by simp)
  have hhx : HasDerivAt (h t) (w x) x := (hsp.differentiableAt two_ne_zero).hasDerivAt
  have hht : HasDerivAt (fun s => h s x) (deriv (fun s => h s x) t) t :=
    (differentiableAt_time (hh.differentiableAt two_ne_zero)).hasDerivAt
  have htime := (hht.fun_neg.div_const (2 * ν)).exp
  have hfirst : deriv (fun y => exp (-h t y / (2 * ν)))
      =ᶠ[𝓝 x] fun y => exp (-h t y / (2 * ν)) * (-w y / (2 * ν)) := by
    filter_upwards [hsp.eventually (by simp)] with y hy
    exact ((hy.differentiableAt two_ne_zero).hasDerivAt.fun_neg.div_const (2 * ν)).exp.deriv
  have hsecond := ((hhx.fun_neg.div_const (2 * ν)).exp).fun_mul
    (hwd.hasDerivAt.fun_neg.div_const (2 * ν))
  rw [HeatAt, PotentialBurgersAt, htime.deriv, hfirst.deriv_eq, hsecond.deriv, ← hw,
    Pi.zero_apply, Pi.zero_apply, add_zero]
  have he := (exp_pos (-h t x / (2 * ν))).ne'
  constructor
  · intro H
    have h0 : exp (-h t x / (2 * ν)) / (2 * ν)
        * (deriv (fun s => h s x) t + w x ^ 2 / 2 - ν * deriv w x) = 0 := by
      have h1 := sub_eq_zero.2 H
      rw [← neg_eq_zero] at h1
      rw [← h1]
      field_simp
      ring
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left
      (div_ne_zero he (mul_ne_zero two_ne_zero hν)))
  · intro H
    rw [eq_sub_of_add_eq H]
    field_simp
    ring

/-- The potential `-2ν log θ` of a positive function, and `θ` again. -/
private theorem exp_log_eventuallyEq (hν : ν ≠ 0) (hθ : ContinuousAt ↿θ (t, x))
    (hpos : 0 < θ t x) :
    ↿(fun t x => exp (-(-2 * ν * log (θ t x)) / (2 * ν))) =ᶠ[𝓝 (t, x)] ↿θ := by
  filter_upwards [hθ.eventually_const_lt hpos] with p hp
  have h : -(-2 * ν * log (θ p.1 p.2)) / (2 * ν) = log (θ p.1 p.2) := by
    field_simp
  simp only [Function.HasUncurry.uncurry, id]
  rw [h]
  exact exp_log hp

/-- A positive solution `θ` of the diffusion equation gives the solution `-2ν log θ` of the
potential equation. -/
theorem potentialBurgersAt_of_heat (hν : ν ≠ 0) (hθ : ContDiffAt ℝ 2 ↿θ (t, x))
    (hpos : 0 < θ t x) (heat : HeatAt ν θ t x) :
    PotentialBurgersAt ν 0 (fun t x => -2 * ν * log (θ t x)) t x := by
  have hh : ContDiffAt ℝ 2 ↿(fun t x => -2 * ν * log (θ t x)) (t, x) :=
    contDiffAt_const.mul (hθ.log hpos.ne')
  exact (heatAt_exp_iff hν hh).1
    (heat.congr (exp_log_eventuallyEq hν hθ.continuousAt hpos).symm)

/-- **The transformation of Cole and Hopf**: if `θ > 0` solves the diffusion equation near `x`,
then `u = -2ν ∂ₓθ/θ` solves Burgers' equation. -/
theorem burgersAt_coleHopf (hν : ν ≠ 0) (hθ : ContDiffAt ℝ 3 ↿θ (t, x)) (hpos : 0 < θ t x)
    (heat : ∀ᶠ y in 𝓝 x, HeatAt ν θ t y) :
    BurgersAt ν 0 (fun t x => -2 * ν * deriv (θ t) x / θ t x) t x := by
  set h : ℝ → ℝ → ℝ := fun t x => -2 * ν * log (θ t x) with hh
  have hh3 : ContDiffAt ℝ 3 ↿h (t, x) := contDiffAt_const.mul (hθ.log hpos.ne')
  have hnear : ∀ᶠ p in 𝓝 (t, x), ContDiffAt ℝ 3 ↿θ p ∧ 0 < ↿θ p :=
    (hθ.eventually (by simp)).and (hθ.continuousAt.eventually_const_lt hpos)
  have hpot : ∀ᶠ y in 𝓝 x, PotentialBurgersAt ν 0 h t y := by
    filter_upwards [(Continuous.prodMk_right t).continuousAt.eventually hnear, heat]
      with y hy hy'
    exact potentialBurgersAt_of_heat hν (hy.1.of_le (by norm_num)) hy.2 hy'
  have hB := burgersAt_of_potential hh3 hpot
  have hsrc : (fun t x => deriv ((0 : ℝ → ℝ → ℝ) t) x) = 0 := by
    funext s y
    exact deriv_const y (0 : ℝ)
  rw [hsrc] at hB
  refine hB.congr ?_
  filter_upwards [hnear] with p hp
  have hd := ((differentiableAt_space (hp.1.differentiableAt (by simp))).hasDerivAt.log
    (show θ p.1 p.2 ≠ 0 from hp.2.ne')).const_mul (-2 * ν)
  simp only [Function.HasUncurry.uncurry, id, hh]
  rw [hd.deriv, mul_div_assoc]

/-! ### Initial data -/

/-- The solution `h = -2ν log θ` of the potential equation, where `θ` solves the diffusion
equation with the initial value `e^{-h₀/(2ν)}`. -/
noncomputable def coleHopfPotential (ν : ℝ) (h₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  -2 * ν * log (heatSolution ν (fun y => exp (-h₀ y / (2 * ν))) t x)

variable {h₀ : ℝ → ℝ} {m : ℝ}

private theorem abs_initial_le (hν : 0 < ν) (hm : ∀ y, m ≤ h₀ y) (y : ℝ) :
    |exp (-h₀ y / (2 * ν))| ≤ exp (-m / (2 * ν)) := by
  rw [abs_of_pos (exp_pos _), exp_le_exp]
  exact div_le_div_of_nonneg_right (neg_le_neg (hm y)) (by positivity)

private theorem coleHopf_data (hν : 0 < ν) (h₀c : Continuous h₀) (hm : ∀ y, m ≤ h₀ y)
    (ht : 0 < t) (x : ℝ) :
    ContDiffAt ℝ 3 ↿(heatSolution ν (fun y => exp (-h₀ y / (2 * ν)))) (t, x)
      ∧ 0 < heatSolution ν (fun y => exp (-h₀ y / (2 * ν))) t x
      ∧ HeatAt ν (heatSolution ν (fun y => exp (-h₀ y / (2 * ν)))) t x := by
  have hf : AEStronglyMeasurable (fun y => exp (-h₀ y / (2 * ν))) :=
    (by fun_prop : Continuous fun y => exp (-h₀ y / (2 * ν))).aestronglyMeasurable
  have hb := abs_initial_le hν hm
  exact ⟨contDiffAt_heatSolution hν ht hf hb 3 x,
    heatSolution_pos hν ht hf hb (fun _ => exp_pos _) x,
    deriv_heatSolution_time_eq hν ht hf hb x⟩

/-- The solution with initial data is smooth for `t > 0`. -/
theorem contDiffAt_coleHopfPotential (hν : 0 < ν) (h₀c : Continuous h₀) (hm : ∀ y, m ≤ h₀ y)
    (ht : 0 < t) (x : ℝ) : ContDiffAt ℝ 3 ↿(coleHopfPotential ν h₀) (t, x) := by
  obtain ⟨h1, h2, -⟩ := coleHopf_data hν h₀c hm ht x
  exact contDiffAt_const.mul (h1.log h2.ne')

/-- **The potential equation is solved for all `t > 0`**, for continuous initial data that are
bounded from below. -/
theorem potentialBurgersAt_coleHopfPotential (hν : 0 < ν) (h₀c : Continuous h₀)
    (hm : ∀ y, m ≤ h₀ y) (ht : 0 < t) (x : ℝ) :
    PotentialBurgersAt ν 0 (coleHopfPotential ν h₀) t x := by
  obtain ⟨h1, h2, h3⟩ := coleHopf_data hν h₀c hm ht x
  exact potentialBurgersAt_of_heat hν.ne' (h1.of_le (by norm_num)) h2 h3

/-- **The solution of Burgers' equation for given initial data**: the velocity
`u = ∂ₓh` of `coleHopfPotential` solves it for all `t > 0`. -/
theorem burgersAt_coleHopfPotential (hν : 0 < ν) (h₀c : Continuous h₀) (hm : ∀ y, m ≤ h₀ y)
    (ht : 0 < t) (x : ℝ) :
    BurgersAt ν 0 (fun t x => deriv (coleHopfPotential ν h₀ t) x) t x := by
  have hB := burgersAt_of_potential (contDiffAt_coleHopfPotential hν h₀c hm ht x)
    (Eventually.of_forall fun y => potentialBurgersAt_coleHopfPotential hν h₀c hm ht y)
  have hsrc : (fun t x => deriv ((0 : ℝ → ℝ → ℝ) t) x) = 0 := by
    funext s y
    exact deriv_const y (0 : ℝ)
  rwa [hsrc] at hB

/-- **The initial condition**: `h(t, x) → h₀(x)` as `t → 0`. -/
theorem tendsto_coleHopfPotential (hν : 0 < ν) (h₀c : Continuous h₀) (hm : ∀ y, m ≤ h₀ y)
    (x : ℝ) : Tendsto (fun t => coleHopfPotential ν h₀ t x) (𝓝[>] 0) (𝓝 (h₀ x)) := by
  have hc : Continuous fun y => exp (-h₀ y / (2 * ν)) := by fun_prop
  have h := ((tendsto_heatSolution hν hc.aestronglyMeasurable (abs_initial_le hν hm)
    hc.continuousAt (x := x)).log (exp_ne_zero _)).const_mul (-2 * ν)
  have hv : -2 * ν * log (exp (-h₀ x / (2 * ν))) = h₀ x := by
    rw [log_exp]
    field_simp
  rwa [hv] at h

end PhysicsMath.FluidDynamics.Shocks

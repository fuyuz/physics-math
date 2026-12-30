module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.StatisticalMechanics.BrownianMotion.Diffusion
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.MasterEquation

/-!
# Run and tumble in one dimension: the mean square displacement

The direction `σ = ±1` of a run-and-tumble particle is a two-state Markov chain that changes its
state at the rate `γ`. Its master equation gives the correlation `⟨σ(s) σ(u)⟩ = e^{-2γ|s-u|}`, and
with `x(t) - x(0) = v ∫₀ᵗ σ` the mean square displacement is

`v² ∫₀ᵗ∫₀ᵗ ⟨σ(s) σ(u)⟩ = (v²/γ) (t - (1 - e^{-2γt})/(2γ))`.

It is that of a Brownian particle of mass `1` with the friction coefficient `2γ` at the temperature
`v²`: ballistic for short times, diffusion with `D = v²/(2γ)` for long times.

## Physical assumptions
The direction is a Markov chain with the master equation of the library; the rate `γ` and the speed
`v` are inputs. The expression of the mean square displacement through the correlation (the
exchange of the mean value with the two time integrals) is the definition
`runAndTumbleMeanSquare`; trajectories are not constructed here.

## Main results
- `expectation_direction`: the mean of `σ` decays as `e^{-2γt}`
- `direction_correlation`: `⟨σ(0) σ(t)⟩ = e^{-2γt}`
- `runAndTumbleMeanSquare_eq`: the mean square displacement
- `tendsto_runAndTumbleMeanSquare_short`, `tendsto_runAndTumbleMeanSquare_long`

## References
- S. Goldstein, *On diffusion by discontinuous movements, and on the telegraph equation*,
  Q. J. Mech. Appl. Math. **4**, 129 (1951)
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.ActiveMatter

open StochasticThermodynamics BrownianMotion

/-- The rates of the two-state chain of the direction: `γ` in both senses. -/
def tumbleRates (γ : ℝ) : Bool → Bool → ℝ := fun _ _ => γ

/-- The direction `σ = ±1`. -/
def direction (i : Bool) : ℝ := if i then 1 else -1

/-- **The mean direction decays**: `⟨σ(t)⟩ = e^{-2γt} ⟨σ(0)⟩`, for every solution of the master
equation of the two-state chain. -/
theorem expectation_direction {γ : ℝ} {p : ℝ → Bool → ℝ}
    (hp : SolvesMasterEquation (fun _ => tumbleRates γ) p (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, direction i * p t i = exp (-(2 * γ) * t) * ∑ i, direction i * p 0 i := by
  set m : ℝ → ℝ := fun u => p u true - p u false with hm
  have hsum : ∀ u, ∑ i, direction i * p u i = m u := fun u => by
    simp [direction, hm, sub_eq_add_neg]
  have hd : ∀ u ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u => exp (2 * γ * u) * m u) 0 (Ici 0) u := fun u hu => by
    have h1 : HasDerivWithinAt m (-(2 * γ) * m u) (Ici 0) u := by
      refine ((hp u hu true).sub (hp u hu false)).congr_deriv ?_
      simp [masterRHS, flux, tumbleRates, hm]
      ring
    have h2 : HasDerivAt (fun u => exp (2 * γ * u)) (exp (2 * γ * u) * (2 * γ)) u := by
      simpa using ((hasDerivAt_id u).const_mul (2 * γ)).exp
    refine (h2.hasDerivWithinAt.fun_mul h1).congr_deriv ?_
    ring
  have hconst := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (f := fun u => exp (2 * γ * u) * m u)
    (fun u hu => ((hd u hu.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun u hu => (hd u hu.1).mono (Ici_subset_Ici.2 hu.1)) t ⟨ht, le_rfl⟩
  simp only [mul_zero, exp_zero, one_mul] at hconst
  rw [hsum, hsum, ← hconst, ← mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, one_mul]

/-- **The correlation of the direction**: if `q` is the distribution of the direction at some
time and `p i` the solution of the master equation that starts in the state `i`, then
`⟨σ(0) σ(t)⟩ = e^{-2γt}`. -/
theorem direction_correlation {γ : ℝ} {p : Bool → ℝ → Bool → ℝ} {q : Bool → ℝ}
    (hp : ∀ i, SolvesMasterEquation (fun _ => tumbleRates γ) (p i) (Ici 0))
    (h0 : ∀ i, p i 0 = Pi.single i 1) (hq : ∑ i, q i = 1) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, q i * direction i * ∑ j, direction j * p i t j = exp (-(2 * γ) * t) := by
  have h : ∀ i, q i * direction i * ∑ j, direction j * p i t j
      = q i * exp (-(2 * γ) * t) := fun i => by
    rw [expectation_direction (hp i) ht, h0]
    cases i <;> simp [direction, Pi.single_apply]
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.sum_mul, hq, one_mul]

/-- **The mean square displacement** of a run-and-tumble particle,
`v² ∫₀ᵗ∫₀ᵗ ⟨σ(s) σ(u)⟩ ds du` with the correlation `e^{-2γ|s-u|}` of the direction
(`direction_correlation`). -/
noncomputable def runAndTumbleMeanSquare (v γ t : ℝ) : ℝ :=
  v ^ 2 * ∫ s in 0..t, ∫ u in 0..t, exp (-(2 * γ) * |s - u|)

private theorem integral_exp_mul {κ a b : ℝ} (hκ : κ ≠ 0) (c : ℝ) :
    ∫ u in a..b, exp (κ * (u - c)) = (exp (κ * (b - c)) - exp (κ * (a - c))) / κ := by
  have h : ∀ u, HasDerivAt (fun u => exp (κ * (u - c)) / κ) (exp (κ * (u - c))) u := fun u => by
    refine ((((hasDerivAt_id u).sub_const c).const_mul κ).exp.div_const κ).congr_deriv ?_
    simp only [id]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
    (Continuous.intervalIntegrable (by fun_prop) _ _), sub_div]

/-- The mean square displacement is `(v²/γ) (t - (1 - e^{-2γt})/(2γ))`. -/
theorem runAndTumbleMeanSquare_eq (v : ℝ) {γ t : ℝ} (hγ : γ ≠ 0) (ht : 0 ≤ t) :
    runAndTumbleMeanSquare v γ t
      = v ^ 2 / γ * (t - (1 - exp (-(2 * γ) * t)) / (2 * γ)) := by
  have h2 : 2 * γ ≠ 0 := mul_ne_zero two_ne_zero hγ
  have hin : ∀ s ∈ uIcc 0 t, ∫ u in 0..t, exp (-(2 * γ) * |s - u|)
      = (2 - exp (-(2 * γ) * (s - 0)) - exp (2 * γ * (s - t))) / (2 * γ) := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    have hc : Continuous fun u => exp (-(2 * γ) * |s - u|) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
      (hc.intervalIntegrable s t)]
    have e1 : ∫ u in 0..s, exp (-(2 * γ) * |s - u|) = ∫ u in 0..s, exp (2 * γ * (u - s)) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hs.1] at hu
      rw [abs_of_nonneg (sub_nonneg.2 hu.2)]
      ring_nf
    have e2 : ∫ u in s..t, exp (-(2 * γ) * |s - u|)
        = ∫ u in s..t, exp (-(2 * γ) * (u - s)) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hs.2] at hu
      rw [abs_of_nonpos (sub_nonpos.2 hu.1), neg_sub]
    rw [e1, e2, integral_exp_mul h2, integral_exp_mul (neg_ne_zero.2 h2), sub_self, mul_zero,
      mul_zero, exp_zero, show -(2 * γ) * (t - s) = 2 * γ * (s - t) by ring,
      show -(2 * γ) * (s - 0) = 2 * γ * (0 - s) by ring]
    field_simp
    ring
  have hF : ∀ s, HasDerivAt (fun s => (2 * s + exp (-(2 * γ) * (s - 0)) / (2 * γ)
        - exp (2 * γ * (s - t)) / (2 * γ)) / (2 * γ))
      ((2 - exp (-(2 * γ) * (s - 0)) - exp (2 * γ * (s - t))) / (2 * γ)) s := fun s => by
    have a := (((hasDerivAt_id s).sub_const 0).const_mul (-(2 * γ))).exp.div_const (2 * γ)
    have b := (((hasDerivAt_id s).sub_const t).const_mul (2 * γ)).exp.div_const (2 * γ)
    refine ((((hasDerivAt_id s).const_mul 2).add a).sub b |>.div_const (2 * γ)).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  rw [runAndTumbleMeanSquare, intervalIntegral.integral_congr hin,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sub_self, sub_zero, zero_sub, mul_zero, exp_zero]
  rw [show 2 * γ * -t = -(2 * γ) * t by ring]
  field_simp
  ring

/-- The Brownian particle with the same velocity correlation: mass `1`, friction `2γ`. -/
private def twin (γ : ℝ) (hγ : 0 < γ) : Particle :=
  ⟨1, 2 * γ, 0, one_pos, mul_pos two_pos hγ⟩

private theorem eq_twin (v : ℝ) {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) :
    runAndTumbleMeanSquare v γ t = meanSquareDisplacement (twin γ hγ) (v ^ 2) t := by
  rw [runAndTumbleMeanSquare_eq v hγ.ne' ht]
  simp only [meanSquareDisplacement, Particle.rate, twin, div_one]
  field_simp

/-- **Ballistic motion** for short times: `⟨Δx²⟩ / t² → v²`. -/
theorem tendsto_runAndTumbleMeanSquare_short (v : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun t => runAndTumbleMeanSquare v γ t / t ^ 2) (𝓝[>] 0) (𝓝 (v ^ 2)) := by
  have h := tendsto_meanSquareDisplacement_short (twin γ hγ) (v ^ 2)
  rw [show (twin γ hγ).mass = 1 from rfl, div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [eq_twin v hγ ht.le]

/-- **Diffusion** for long times: `⟨Δx²⟩ / (2t) → v²/(2γ)`. -/
theorem tendsto_runAndTumbleMeanSquare_long (v : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun t => runAndTumbleMeanSquare v γ t / (2 * t)) atTop (𝓝 (v ^ 2 / (2 * γ))) := by
  have h := tendsto_meanSquareDisplacement_long (twin γ hγ) (v ^ 2)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [eq_twin v hγ ht]

end PhysicsMath.StatisticalMechanics.ActiveMatter

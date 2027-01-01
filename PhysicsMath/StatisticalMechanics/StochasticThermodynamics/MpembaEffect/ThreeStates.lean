module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PhysicsMath.StatisticalMechanics.Canonical.Distribution
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.MpembaEffect.SlowestMode

/-!
# The Mpemba effect in a system with three states

A system with the energies `0, ε, 2ε` is coupled to a bath of the temperature `T_b` with
`e^{-ε/T_b} = 1/2`, so its equilibrium distribution is `(4, 2, 1)/7`. The jumps `0 → 1`, `1 → 0`,
`0 → 2`, `2 → 0` have the rates `3, 6, 4, 16`, and there are no jumps between `1` and `2`. The two
modes of relaxation are `(1, -3, 2)` with the rate `8` and `(-5, 2, 16)` with the rate `21`.

Prepared in equilibrium at the temperature `T`, with `x = e^{-ε/T}`, the system has the overlap
`(1 - x)(1 - 2x)/(1 + x + x²)` with the slow mode. It vanishes at the temperature of the bath and
again at infinite temperature `x = 1`. So a system that starts infinitely hot relaxes with the
rate `21`, every other one only with the rate `8`; and of two warm systems the hot enough one
overtakes the other, although it starts farther away.

This is a theorem about a Markov process (the mechanism of Lu and Raz; an experiment with a
colloidal particle is that of Kumar and Bechhoefer). It does not explain the observation of Mpemba
and Osborne on water, which is disputed (Burridge and Linden).

## Physical assumptions
The master equation of a Markov jump process (`StochasticThermodynamics/Postulates.lean`). The
energies and rates are inputs.

## Main definitions
- `mpembaRates`, `mpembaGibbs`, `mpembaSolution`

## Main results
- `eq_mpembaSolution`: all solutions
- `sub_eq_of_infinite_temperature`, `tendsto_exp_mul_sub_of_finite_temperature`
- `eventually_infinite_temperature_overtakes`
- `exists_hotter_overtakes`, `exists_hotter_temperature_overtakes`
- `strictMonoOn_sqDistance_mpembaGibbs`, `exists_sqDistance_eq`: the two distances cross

## References
- Z. Lu, O. Raz, *Nonequilibrium thermodynamics of the Markovian Mpemba effect and its inverse*,
  Proc. Natl. Acad. Sci. USA **114**, 5083 (2017)
- A. Kumar, J. Bechhoefer, *Exponentially faster cooling in a colloidal system*, Nature **584**, 64
  (2020)
- E. B. Mpemba, D. G. Osborne, *Cool?*, Phys. Educ. **4**, 172 (1969)
- H. C. Burridge, P. F. Linden, *Questioning the Mpemba effect: hot water does not cool more
  quickly than cold*, Sci. Rep. **6**, 37665 (2016)
-/

@[expose] public section

open Set Filter
open Real (exp exp_pos exp_zero exp_add exp_neg log)
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

open Canonical Mathematics

/-- The rates of the example. -/
def mpembaRates : Fin 3 → Fin 3 → ℝ := ![![0, 3, 4], ![6, 0, 0], ![16, 0, 0]]

/-- The equilibrium distribution `(1, x, x²)/(1 + x + x²)` at the temperature with
`x = e^{-ε/T}`. -/
noncomputable def mpembaGibbs (x : ℝ) : Fin 3 → ℝ :=
  ![1 / (1 + x + x ^ 2), x / (1 + x + x ^ 2), x ^ 2 / (1 + x + x ^ 2)]

/-- The solution of the master equation with the initial distribution `a` of total probability
`1`: the equilibrium `(4, 2, 1)/7` and the two modes. -/
noncomputable def mpembaSolution (a : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) : ℝ :=
  ![4 / 7, 2 / 7, 1 / 7] i
    + exp (-(8 * t)) * (a 0 - 3 * a 1 + 2 * a 2) * ![2 / 13, -3 / 13, 1 / 13] i
    + exp (-(21 * t)) * (-5 * a 0 + 2 * a 1 + 16 * a 2) * ![-5 / 91, 1 / 91, 4 / 91] i

private theorem one_add_add_sq_pos (x : ℝ) : 0 < 1 + x + x ^ 2 := by
  nlinarith [sq_nonneg (2 * x + 1)]

/-- `mpembaGibbs` is the canonical distribution of the energies `0, ε, 2ε`. -/
theorem canonical_eq_mpembaGibbs (ε β : ℝ) :
    canonical ![0, ε, 2 * ε] β = mpembaGibbs (exp (-(β * ε))) := by
  have h2 : exp (-(β * (2 * ε))) = exp (-(β * ε)) ^ 2 := by
    rw [sq, ← exp_add]
    ring_nf
  have hZ : partitionFunction ![0, ε, 2 * ε] β
      = 1 + exp (-(β * ε)) + exp (-(β * ε)) ^ 2 := by
    simp [partitionFunction, Fin.sum_univ_three, h2]
  funext i
  fin_cases i <;> simp [canonical, mpembaGibbs, hZ, h2]

private theorem mpembaGibbs_half : mpembaGibbs (1 / 2) = ![4 / 7, 2 / 7, 1 / 7] := by
  funext i
  fin_cases i <;> norm_num [mpembaGibbs]

/-- The rates are in detailed balance with the equilibrium of the bath. -/
theorem mpembaGibbs_mul_mpembaRates (i j : Fin 3) :
    mpembaGibbs (1 / 2) i * mpembaRates i j = mpembaGibbs (1 / 2) j * mpembaRates j i := by
  rw [mpembaGibbs_half]
  fin_cases i <;> fin_cases j <;> norm_num [mpembaRates]

private theorem sum_mpembaGibbs (x : ℝ) : ∑ i, mpembaGibbs x i = 1 := by
  have := (one_add_add_sq_pos x).ne'
  simp [mpembaGibbs, Fin.sum_univ_three]
  field_simp

private theorem mpembaGibbs_half_pos (i : Fin 3) : 0 < mpembaGibbs (1 / 2) i := by
  rw [mpembaGibbs_half]
  fin_cases i <;> norm_num

/-- **The slow mode** `(1, -3, 2)` with the rate `8`; the other mode has the rate `21`. -/
theorem isSlowestMode_mpemba :
    IsSlowestMode mpembaRates (mpembaGibbs (1 / 2)) ![1, -3, 2] 8 where
  ne_zero h := one_ne_zero (congrFun h 0)
  eigen i := by
    fin_cases i <;> norm_num [chainGenerator, mpembaRates, Fin.sum_univ_three]
  rate_ne_zero := by norm_num
  gap := by
    refine ⟨21, by norm_num, fun g h0 h1 => ?_⟩
    simp only [mpembaGibbs_half, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1
    have e0 : g 0 = -(5 / 2) * g 1 := by linarith
    have e2 : g 2 = 8 * g 1 := by linarith
    refine le_of_eq ?_
    simp only [chainDirichletForm, mpembaGibbs_half, mpembaRates, Fin.sum_univ_three,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e0, e2]
    ring

private theorem solves_mpembaSolution {a : Fin 3 → ℝ} (s : Set ℝ) :
    SolvesMasterEquation (fun _ => mpembaRates) (mpembaSolution a) s := by
  intro t _ i
  refine HasDerivAt.hasDerivWithinAt ?_
  have h : ∀ l : ℝ, HasDerivAt (fun u => exp (-(l * u))) (exp (-(l * t)) * -l) t := fun l => by
    simpa using ((hasDerivAt_id t).const_mul l).neg.exp
  refine (((((h 8).mul_const _).mul_const _).const_add _).add
    (((h 21).mul_const _).mul_const _)).congr_deriv ?_
  fin_cases i <;> simp [masterRHS, flux, mpembaRates, mpembaSolution, Fin.sum_univ_three] <;> ring

private theorem mpembaSolution_zero {a : Fin 3 → ℝ} (ha : ∑ i, a i = 1) :
    mpembaSolution a 0 = a := by
  rw [Fin.sum_univ_three] at ha
  have ha2 : a 2 = 1 - a 0 - a 1 := by linarith
  funext i
  fin_cases i <;> simp [mpembaSolution, ha2] <;> ring

/-- **Every solution** with total probability `1` is `mpembaSolution`. -/
theorem eq_mpembaSolution {p : ℝ → Fin 3 → ℝ}
    (hp : SolvesMasterEquation (fun _ => mpembaRates) p (Ici 0)) (h1 : ∑ i, p 0 i = 1)
    {t : ℝ} (ht : 0 ≤ t) : p t = mpembaSolution (p 0) t :=
  eq_of_solves (r := fun _ => mpembaRates) (τ := t) (fun _ _ => continuousOn_const)
    (fun s hs i => (hp s hs.1 i).mono Icc_subset_Ici_self) (solves_mpembaSolution _)
    (mpembaSolution_zero h1).symm t ⟨ht, le_rfl⟩

/-- There is a solution for every initial distribution. -/
theorem exists_mpemba_solution {a : Fin 3 → ℝ} (ha : ∑ i, a i = 1) :
    ∃ p : ℝ → Fin 3 → ℝ, p 0 = a ∧ SolvesMasterEquation (fun _ => mpembaRates) p (Ici 0) :=
  ⟨mpembaSolution a, mpembaSolution_zero ha, solves_mpembaSolution _⟩

/-- **The overlap of a thermal state with the slow mode.** -/
theorem sum_mode_mul_mpembaGibbs (x : ℝ) :
    ∑ i, ![1, -3, 2] i * mpembaGibbs x i = (1 - x) * (1 - 2 * x) / (1 + x + x ^ 2) := by
  simp [mpembaGibbs, Fin.sum_univ_three]
  ring

private theorem overlap_ne_zero {x : ℝ} (h1 : x ≠ 1) (h2 : x ≠ 1 / 2) :
    (1 - x) * (1 - 2 * x) / (1 + x + x ^ 2) ≠ 0 :=
  div_ne_zero (mul_ne_zero (sub_ne_zero.2 h1.symm) fun h => h2 (by linarith))
    (one_add_add_sq_pos x).ne'

/-- **The infinitely hot system relaxes with the fast rate `21`.** -/
theorem sub_eq_of_infinite_temperature {p : ℝ → Fin 3 → ℝ}
    (hp : SolvesMasterEquation (fun _ => mpembaRates) p (Ici 0)) (h0 : p 0 = mpembaGibbs 1)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) :
    p t i - mpembaGibbs (1 / 2) i = exp (-(21 * t)) * ![-5 / 21, 1 / 21, 4 / 21] i := by
  rw [eq_mpembaSolution hp (by rw [h0, sum_mpembaGibbs]) ht, h0, mpembaGibbs_half]
  fin_cases i <;> norm_num [mpembaSolution, mpembaGibbs] <;> ring

/-- **Every other thermal state relaxes with the slow rate `8`**: `e^{8t} (p - π)` has a limit that
does not vanish. -/
theorem tendsto_exp_mul_sub_of_finite_temperature {p : ℝ → Fin 3 → ℝ}
    (hp : SolvesMasterEquation (fun _ => mpembaRates) p (Ici 0)) {x : ℝ} (h0 : p 0 = mpembaGibbs x)
    (h1 : x ≠ 1) (h2 : x ≠ 1 / 2) (i : Fin 3) :
    Tendsto (fun t => exp (8 * t) * (p t i - mpembaGibbs (1 / 2) i)) atTop
        (𝓝 ((1 - x) * (1 - 2 * x) / (1 + x + x ^ 2) * ![2 / 13, -3 / 13, 1 / 13] i)) ∧
      (1 - x) * (1 - 2 * x) / (1 + x + x ^ 2) * ![2 / 13, -3 / 13, 1 / 13] i ≠ 0 := by
  refine ⟨?_, mul_ne_zero (overlap_ne_zero h1 h2) (by fin_cases i <;> norm_num)⟩
  set c := (1 - x) * (1 - 2 * x) / (1 + x + x ^ 2) with hc
  set d := -5 * p 0 0 + 2 * p 0 1 + 16 * p 0 2 with hd
  have hc' : p 0 0 - 3 * p 0 1 + 2 * p 0 2 = c := by
    rw [hc, ← sum_mode_mul_mpembaGibbs, h0, Fin.sum_univ_three]
    simp
    ring
  have h13 : Tendsto (fun t : ℝ => exp (-(13 * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by norm_num))
  have hlim := ((h13.mul_const d).mul_const (![-5 / 91, 1 / 91, 4 / 91] i)).const_add
    (c * ![2 / 13, -3 / 13, 1 / 13] i)
  rw [zero_mul, zero_mul, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have e8 : exp (8 * t) * exp (-(8 * t)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have e13 : exp (-(13 * t)) = exp (8 * t) * exp (-(21 * t)) := by
    rw [← exp_add]
    ring_nf
  rw [eq_mpembaSolution hp (by rw [h0, sum_mpembaGibbs]) ht, mpembaGibbs_half, mpembaSolution,
    hc', ← hd, e13]
  linear_combination -(c * ![2 / 13, -3 / 13, 1 / 13] i) * e8

/-- If the overlap of the thermal state at `y` with the slow mode is smaller than that at `x`, the
system that starts at `y` is from some time on the closer one. -/
private theorem eventually_lt_of_overlap {p q : ℝ → Fin 3 → ℝ}
    (hp : SolvesMasterEquation (fun _ => mpembaRates) p (Ici 0))
    (hq : SolvesMasterEquation (fun _ => mpembaRates) q (Ici 0))
    {x y : ℝ} (hp0 : p 0 = mpembaGibbs y) (hq0 : q 0 = mpembaGibbs x)
    (h : |(1 - y) * (1 - 2 * y) / (1 + y + y ^ 2)|
      < |(1 - x) * (1 - 2 * x) / (1 + x + x ^ 2)|) :
    ∀ᶠ t in atTop, sqDistance (mpembaGibbs (1 / 2)) (p t)
      < sqDistance (mpembaGibbs (1 / 2)) (q t) :=
  eventually_sqDistance_lt mpembaGibbs_half_pos (sum_mpembaGibbs _) mpembaGibbs_mul_mpembaRates
    isSlowestMode_mpemba hp hq (by rw [hp0, sum_mpembaGibbs]) (by rw [hq0, sum_mpembaGibbs])
    (by rwa [hp0, hq0, sum_mode_mul_mpembaGibbs, sum_mode_mul_mpembaGibbs])

/-- **The hottest overtakes all others**: the system that starts at infinite temperature is from
some time on closer to equilibrium than one that starts at any finite temperature other than that
of the bath. -/
theorem eventually_infinite_temperature_overtakes {p q : ℝ → Fin 3 → ℝ}
    (hp : SolvesMasterEquation (fun _ => mpembaRates) p (Ici 0))
    (hq : SolvesMasterEquation (fun _ => mpembaRates) q (Ici 0))
    {x : ℝ} (hp0 : p 0 = mpembaGibbs 1) (hq0 : q 0 = mpembaGibbs x)
    (h1 : x ≠ 1) (h2 : x ≠ 1 / 2) :
    ∀ᶠ t in atTop, sqDistance (mpembaGibbs (1 / 2)) (p t)
      < sqDistance (mpembaGibbs (1 / 2)) (q t) := by
  refine eventually_lt_of_overlap hp hq hp0 hq0 ?_
  rw [sub_self, zero_mul, zero_div, abs_zero]
  exact abs_pos.2 (overlap_ne_zero h1 h2)

/-- **The Mpemba effect**: for every warm state there is a hotter one, at a finite temperature,
that is from some time on closer to equilibrium. -/
theorem exists_hotter_overtakes {x : ℝ} (hx : x ∈ Ioo (1 / 2 : ℝ) 1) :
    ∃ y ∈ Ioo x 1, ∀ p q : ℝ → Fin 3 → ℝ,
      SolvesMasterEquation (fun _ => mpembaRates) p (Ici 0) →
      SolvesMasterEquation (fun _ => mpembaRates) q (Ici 0) →
      p 0 = mpembaGibbs y → q 0 = mpembaGibbs x →
      ∀ᶠ t in atTop, sqDistance (mpembaGibbs (1 / 2)) (p t)
        < sqDistance (mpembaGibbs (1 / 2)) (q t) := by
  set c : ℝ → ℝ := fun y => (1 - y) * (1 - 2 * y) / (1 + y + y ^ 2) with hc
  have hcont : Continuous c :=
    (by fun_prop : Continuous fun y : ℝ => (1 - y) * (1 - 2 * y)).div (by fun_prop)
      fun y => (one_add_add_sq_pos y).ne'
  have hpos : 0 < |c x| := abs_pos.2 (overlap_ne_zero hx.2.ne hx.1.ne')
  have h1 : ∀ᶠ y in 𝓝[<] (1 : ℝ), |c y| < |c x| := by
    refine nhdsWithin_le_nhds (hcont.abs.continuousAt.eventually_lt continuousAt_const ?_)
    simpa [hc] using hpos
  obtain ⟨y, hy, hxy⟩ := (h1.and (Ioo_mem_nhdsLT hx.2)).exists
  exact ⟨y, hxy, fun p q hp hq hp0 hq0 => eventually_lt_of_overlap hp hq hp0 hq0 hy⟩

/-- The Mpemba effect in terms of temperatures: for the energies `0, ε, 2ε` and every `T` above the
temperature `ε / log 2` of the bath there is a higher temperature `T'` whose equilibrium state
relaxes sooner. -/
theorem exists_hotter_temperature_overtakes {ε T : ℝ} (hε : 0 < ε) (hT : ε / log 2 < T) :
    ∃ T' > T, ∀ p q : ℝ → Fin 3 → ℝ,
      SolvesMasterEquation (fun _ => mpembaRates) p (Ici 0) →
      SolvesMasterEquation (fun _ => mpembaRates) q (Ici 0) →
      p 0 = canonical ![0, ε, 2 * ε] (1 / T') → q 0 = canonical ![0, ε, 2 * ε] (1 / T) →
      ∀ᶠ t in atTop, sqDistance (mpembaGibbs (1 / 2)) (p t)
        < sqDistance (mpembaGibbs (1 / 2)) (q t) := by
  have hl : 0 < log 2 := Real.log_pos one_lt_two
  have hT0 : 0 < T := (div_pos hε hl).trans hT
  set x := exp (-(1 / T * ε)) with hx
  have hx2 : 1 / 2 < x := by
    have h : 1 / T * ε < log 2 := by
      rw [one_div_mul_eq_div, div_lt_iff₀ hT0, mul_comm]
      exact (div_lt_iff₀ hl).1 hT
    have := Real.exp_lt_exp.2 (neg_lt_neg h)
    rwa [exp_neg (log 2), Real.exp_log two_pos, ← one_div] at this
  have hx1 : x < 1 := by
    rw [hx, Real.exp_lt_one_iff, neg_neg_iff_pos]
    positivity
  obtain ⟨y, hy, h⟩ := exists_hotter_overtakes ⟨hx2, hx1⟩
  have hy0 : 0 < y := lt_trans (exp_pos _) hy.1
  have hly : 0 < -log y := neg_pos.2 (Real.log_neg hy0 hy.2)
  have hT' : exp (-(1 / (ε / -log y) * ε)) = y := by
    have e : 1 / (ε / -log y) * ε = -log y := by
      have := hε.ne'
      field_simp
    rw [e, neg_neg, Real.exp_log hy0]
  refine ⟨ε / -log y, ?_, fun p q hp hq hp0 hq0 => h p q hp hq ?_ ?_⟩
  · have h1 := Real.log_lt_log (exp_pos _) hy.1
    rw [Real.log_exp] at h1
    rw [gt_iff_lt, lt_div_iff₀ hly]
    have h2 : -log y < ε / T := by
      rw [one_div_mul_eq_div] at h1
      linarith
    rwa [lt_div_iff₀ hT0, mul_comm] at h2
  · rw [hp0, canonical_eq_mpembaGibbs, hT']
  · rw [hq0, canonical_eq_mpembaGibbs]

/-! ### At the start the hotter system is farther away -/

private theorem sqDistance_mpembaGibbs (x : ℝ) :
    sqDistance (mpembaGibbs (1 / 2)) (mpembaGibbs x)
      = 7 / 4 * ((1 + 2 * x ^ 2 + 4 * x ^ 4) / (1 + x + x ^ 2) ^ 2) - 1 := by
  have := (one_add_add_sq_pos x).ne'
  rw [mpembaGibbs_half]
  simp [sqDistance, mpembaGibbs, Fin.sum_univ_three]
  field_simp
  ring

/-- The squared distance of a thermal state from equilibrium increases with the temperature above
that of the bath. -/
theorem strictMonoOn_sqDistance_mpembaGibbs :
    StrictMonoOn (fun x => sqDistance (mpembaGibbs (1 / 2)) (mpembaGibbs x))
      (Ici (1 / 2)) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => sqDistance (mpembaGibbs (1 / 2)) (mpembaGibbs x))
      (7 / 4 * ((12 * x ^ 3 + 8 * x ^ 4 - 2) / (1 + x + x ^ 2) ^ 3)) x := fun x => by
    rw [funext sqDistance_mpembaGibbs]
    have hZ := (one_add_add_sq_pos x).ne'
    have hn : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 2 + 4 * x ^ 4) (4 * x + 16 * x ^ 3) x := by
      refine ((((hasDerivAt_pow 2 x).const_mul 2).const_add 1).add
        ((hasDerivAt_pow 4 x).const_mul 4)).congr_deriv ?_
      norm_num
      ring
    have hm : HasDerivAt (fun x : ℝ => (1 + x + x ^ 2) ^ 2)
        (2 * (1 + x + x ^ 2) * (1 + 2 * x)) x := by
      refine ((((hasDerivAt_id x).const_add 1).add (hasDerivAt_pow 2 x)).fun_pow 2).congr_deriv ?_
      norm_num
    refine (((hn.div hm (pow_ne_zero 2 hZ)).const_mul _).sub_const _).congr_deriv ?_
    field_simp
    ring
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
    fun x hx => ?_
  rw [interior_Ici] at hx
  have h1 : (1 / 2 : ℝ) ^ 3 < x ^ 3 := pow_lt_pow_left₀ hx (by norm_num) three_ne_zero
  have h2 : (1 / 2 : ℝ) ^ 4 < x ^ 4 := pow_lt_pow_left₀ hx (by norm_num) four_ne_zero
  have h3 : 0 < 12 * x ^ 3 + 8 * x ^ 4 - 2 := by linarith
  exact mul_pos (by norm_num) (div_pos h3 (pow_pos (one_add_add_sq_pos x) 3))

/-- **The distances cross**: the infinitely hot system starts farther from equilibrium than a warm
one and is later closer, so at some time both are equally far. -/
theorem exists_sqDistance_eq {p q : ℝ → Fin 3 → ℝ}
    (hp : SolvesMasterEquation (fun _ => mpembaRates) p (Ici 0))
    (hq : SolvesMasterEquation (fun _ => mpembaRates) q (Ici 0))
    {x : ℝ} (hp0 : p 0 = mpembaGibbs 1) (hq0 : q 0 = mpembaGibbs x) (hx : x ∈ Ioo (1 / 2 : ℝ) 1) :
    ∃ t > 0, sqDistance (mpembaGibbs (1 / 2)) (p t)
      = sqDistance (mpembaGibbs (1 / 2)) (q t) := by
  set d : ℝ → ℝ := fun t => sqDistance (mpembaGibbs (1 / 2)) (p t)
    - sqDistance (mpembaGibbs (1 / 2)) (q t) with hd
  have h0 : 0 < d 0 := by
    simp only [hd, hp0, hq0, sub_pos]
    exact strictMonoOn_sqDistance_mpembaGibbs hx.1.le (by norm_num : (1 / 2 : ℝ) ≤ 1) hx.2
  obtain ⟨T, hT, hTpos⟩ := ((eventually_infinite_temperature_overtakes hp hq hp0 hq0 hx.2.ne
    hx.1.ne').and (eventually_gt_atTop 0)).exists
  have hc : ∀ u : ℝ → Fin 3 → ℝ, SolvesMasterEquation (fun _ => mpembaRates) u (Ici 0) →
      ContinuousOn (fun t => sqDistance (mpembaGibbs (1 / 2)) (u t)) (Icc 0 T) := fun u hu => by
    refine continuousOn_finsetSum _ fun i _ => ?_
    have h : ContinuousOn (fun t => u t i) (Icc 0 T) := fun t ht =>
      (hu t ht.1 i).continuousWithinAt.mono Icc_subset_Ici_self
    exact ((h.sub continuousOn_const).pow 2).div_const _
  have hdT : d T < 0 := sub_neg.2 hT
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hTpos.le ((hc p hp).sub (hc q hq))
    ⟨hdT.le, h0.le⟩
  refine ⟨t, ht.1.lt_of_ne fun h => ?_, sub_eq_zero.1 ht0⟩
  rw [← h] at ht0
  exact h0.ne' ht0

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics

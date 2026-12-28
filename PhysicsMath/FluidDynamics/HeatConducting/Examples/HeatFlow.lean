module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.FluidDynamics.HeatConducting.ColemanNoll
public import PhysicsMath.FluidDynamics.HeatConducting.HeatEquation

/-!
# Example: heat conduction and the arrow of time

A medium without pressure and viscosity, with `e = c T`, `s = c log T` and a constant conductivity
`k`, is an admissible fluid. At rest with the density `ρ₀` its temperature obeys the heat equation.
Two solutions, with `κ = k / (ρ₀ c)`:

- the **decaying mode** `T = T₀ + A exp (-κ m² t) sin (m x₁)` with `|A| < T₀`. It balances mass,
  momentum and energy at all times. Its temperature is positive for `t ≥ 0`, and there it obeys the
  second law. Towards the past the amplitude grows without bound and the temperature becomes
  negative (if `A ≠ 0`, `m ≠ 0` and `κ > 0`), so it is **not** a process for all times: the second
  law is stated here for time intervals that begin at `t₀ ≥ 0`.
- the **exponential solution** `T = T₀ + A exp (κ m² t + m x₁)` with `A ≥ 0`, which is positive at
  all times and therefore satisfies all postulates everywhere.

The decaying mode reversed in time balances energy with `-k` in place of `k`, and violates the
second law.

## Physical assumptions
- Those of `HeatConducting/Postulates.lean`.

## Main results
- `conductor_satisfiesSecondLaw`
- `decayingMode_balances`, `decayingMode_pos`, `decayingMode_neg_in_past`,
  `decayingMode_secondLaw`
- `reversed_eq`, `reversed_balances`, `reversed_violates_secondLaw`: the arrow of time
- `growingSolution_isProcess`, `growingSolution_secondLaw`

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §50
-/

@[expose] public section

open MeasureTheory Set PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open PhysicsMath.ContinuumMechanics.Thermodynamics PhysicsMath.FluidDynamics.Viscous

namespace PhysicsMath.FluidDynamics.HeatConducting.HeatFlow

/-- A medium without pressure and viscosity that conducts heat: `e = c T`, `s = c log T`. -/
noncomputable def conductor (c k : ℝ) : Fluid where
  energy T _ := c * T
  entropy T _ := c * Real.log T
  pressure _ _ := 0
  lam _ _ := 0
  mu _ _ := 0
  conductivity _ _ := k

variable (c k : ℝ)

theorem conductor_isSmooth : (conductor c k).IsSmooth where
  energy := (contDiff_const.mul contDiff_fst).contDiffOn
  entropy := contDiffOn_const.mul (contDiff_fst.contDiffOn.log fun _ h => (Set.mem_Ioi.1 h.1).ne')
  pressure := contDiffOn_const
  lam := contDiffOn_const
  mu := contDiffOn_const
  conductivity := contDiffOn_const

theorem conductor_isAdmissible (hk : 0 ≤ k) : (conductor c k).IsAdmissible := by
  have key : ∀ T ρ : ℝ, 0 < T → 0 < ρ →
      (conductor c k).entropy T ρ = -deriv (fun τ => (conductor c k).freeEnergy τ ρ) T
        ∧ (conductor c k).pressure T ρ = ρ ^ 2 * deriv ((conductor c k).freeEnergy T) ρ := by
    intro T ρ hT hρ
    refine (Fluid.gibbs_iff (conductor_isSmooth c k) hT hρ).2 ⟨?_, ?_⟩
    · change T * deriv (fun τ => c * Real.log τ) T = deriv (fun τ => c * τ) T
      rw [((Real.hasDerivAt_log hT.ne').const_mul c).deriv, ((hasDerivAt_id' T).const_mul c).deriv]
      field_simp
    · change T * deriv (fun _ => c * Real.log T) ρ = deriv (fun _ => c * T) ρ - 0 / ρ ^ 2
      simp
  exact
    { entropy_eq := fun T ρ hT hρ => (key T ρ hT hρ).1
      pressure_eq := fun T ρ hT hρ => (key T ρ hT hρ).2
      mu_nonneg := fun _ _ _ _ => le_rfl
      bulk_nonneg := fun _ _ _ _ => by simp [conductor]
      conductivity_nonneg := fun _ _ _ _ => hk }

/-- The conductor obeys the second law in every process. -/
theorem conductor_satisfiesSecondLaw (hk : 0 ≤ k) : (conductor c k).SatisfiesSecondLaw :=
  (Fluid.satisfiesSecondLaw_iff (conductor_isSmooth c k)).2 (conductor_isAdmissible c k hk)

/-- The conductor at rest has no stress. -/
theorem conductor_stress (ρ T : ScalarField) : (conductor c k).stress ρ 0 T = 0 := by
  have hg : ∀ x : Event, gradient 0 x = 0 := fun x => by
    ext i j
    exact partialDeriv_const j.succ (0 : ℝ) x
  funext x
  simp [Fluid.stress, newtonianStress, Fluid.pressureField, conductor, hg, isotropicStress]

/-- A conductor at rest with the density `ρ₀`, whose temperature solves the heat equation, balances
mass, momentum and energy. -/
theorem balances_at_rest (ρ₀ : ℝ) {T : ScalarField} (hT : ContDiff ℝ 2 T)
    (heat : ∀ x, ρ₀ * c * partialDeriv 0 T x = k * spatialLaplacian T x) :
    IsMassConserved (fun _ => ρ₀) 0
      ∧ IsMomentumBalanced (fun _ => ρ₀) 0 ((conductor c k).stress (fun _ => ρ₀) 0 T) 0
      ∧ IsEnergyBalanced (fun _ => ρ₀) ((conductor c k).energyField (fun _ => ρ₀) T) 0
          ((conductor c k).stress (fun _ => ρ₀) 0 T)
          ((conductor c k).heatFlux (fun _ => ρ₀) T) 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (fun (x : Event) (j : Fin 3) => ρ₀ * (0 : VectorField) x j) = 0 := by
      funext x j
      simp
    rw [IsMassConserved, h]
    intro t₀ t₁ a b _ _
    simp [outflow, event]
  · rw [conductor_stress]
    intro i t₀ t₁ a b _ _
    simp [outflow]
  · exact (isEnergyBalanced_at_rest_iff (ρ₀ := ρ₀) (c := c) (k := k) hT
      (continuous_const (y := (0 : ℝ)))).2 fun x => by simpa using heat x

/-! ### The decaying mode -/

/-- The temperature `T₀ + A exp (-κ m² t) sin (m x₁)`. -/
noncomputable def decayingMode (T₀ A κ m : ℝ) : ScalarField := fun x =>
  T₀ + A * Real.exp (-κ * m ^ 2 * x 0) * Real.sin (m * x 1)

variable (T₀ A κ m ρ₀ : ℝ)

theorem contDiff_decayingMode : ContDiff ℝ 2 (decayingMode T₀ A κ m) := by
  have h : ∀ i : Fin 4, ContDiff ℝ 2 fun x : Event => x i := fun i =>
    contDiff_pi.1 contDiff_id i
  exact contDiff_const.add ((contDiff_const.mul (contDiff_const.mul (h 0)).exp).mul
    (contDiff_const.mul (h 1)).sin)

theorem partialDeriv_decayingMode (x : Event) (i : Fin 4) :
    partialDeriv i (decayingMode T₀ A κ m) x
      = -κ * m ^ 2 * (A * Real.exp (-κ * m ^ 2 * x 0) * Real.sin (m * x 1))
          * (Pi.single i 1 : Event) 0
        + m * (A * Real.exp (-κ * m ^ 2 * x 0) * Real.cos (m * x 1))
          * (Pi.single i 1 : Event) 1 := by
  have h := ((((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x).const_mul (-κ * m ^ 2)).exp.const_mul A)
    |>.mul ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) x).const_mul m).sin).const_add T₀
  unfold partialDeriv decayingMode
  erw [h.fderiv]
  simp
  ring

theorem laplacian_decayingMode (x : Event) :
    spatialLaplacian (decayingMode T₀ A κ m) x
      = -(m ^ 2 * (A * Real.exp (-κ * m ^ 2 * x 0) * Real.sin (m * x 1))) := by
  have h1 : partialDeriv (1 : Fin 4) (decayingMode T₀ A κ m)
      = fun y => m * (A * Real.exp (-κ * m ^ 2 * y 0) * Real.cos (m * y 1)) := by
    funext y
    simp [partialDeriv_decayingMode]
  have h0 : ∀ i : Fin 4, i = 2 ∨ i = 3 →
      partialDeriv i (decayingMode T₀ A κ m) = fun _ => 0 := by
    rintro i (rfl | rfl) <;> funext y <;> simp [partialDeriv_decayingMode]
  have h11 : partialDeriv (1 : Fin 4)
        (fun y : Event => m * (A * Real.exp (-κ * m ^ 2 * y 0) * Real.cos (m * y 1))) x
      = -(m ^ 2 * (A * Real.exp (-κ * m ^ 2 * x 0) * Real.sin (m * x 1))) := by
    have h := (((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x).const_mul (-κ * m ^ 2)).exp.const_mul A
      |>.mul ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) x).const_mul m).cos).const_mul m
    unfold partialDeriv
    erw [h.fderiv]
    simp
    ring
  have e1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have e2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have e3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp only [spatialLaplacian, Fin.sum_univ_three, e1, e2, e3]
  rw [h1, h0 2 (Or.inl rfl), h0 3 (Or.inr rfl), h11, partialDeriv_const, partialDeriv_const]
  ring

/-- The mode solves the heat equation if `k = κ ρ₀ c`. -/
theorem decayingMode_heat (hκ : k = κ * (ρ₀ * c)) (x : Event) :
    ρ₀ * c * partialDeriv 0 (decayingMode T₀ A κ m) x
      = k * spatialLaplacian (decayingMode T₀ A κ m) x := by
  rw [partialDeriv_decayingMode, laplacian_decayingMode, hκ]
  simp
  ring

/-- **The decaying mode** of a conductor at rest balances mass, momentum and energy, with no body
force and no heat supply. -/
theorem decayingMode_balances (hκ : k = κ * (ρ₀ * c)) :
    let T := decayingMode T₀ A κ m
    IsMassConserved (fun _ => ρ₀) 0
      ∧ IsMomentumBalanced (fun _ => ρ₀) 0 ((conductor c k).stress (fun _ => ρ₀) 0 T) 0
      ∧ IsEnergyBalanced (fun _ => ρ₀) ((conductor c k).energyField (fun _ => ρ₀) T) 0
          ((conductor c k).stress (fun _ => ρ₀) 0 T)
          ((conductor c k).heatFlux (fun _ => ρ₀) T) 0 0 :=
  balances_at_rest c k ρ₀ (contDiff_decayingMode T₀ A κ m)
    (decayingMode_heat c k T₀ A κ m ρ₀ hκ)

/-- The temperature of the mode is positive where its amplitude has not grown, `κ t ≥ 0`. -/
theorem decayingMode_pos (hA : |A| < T₀) {x : Event} (hx : 0 ≤ κ * x 0) :
    0 < decayingMode T₀ A κ m x := by
  have he : Real.exp (-κ * m ^ 2 * x 0) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg hx (sq_nonneg m)]
  have h : |A * Real.exp (-κ * m ^ 2 * x 0) * Real.sin (m * x 1)| ≤ |A| := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |A| * Real.exp (-κ * m ^ 2 * x 0) * |Real.sin (m * x 1)| ≤ |A| * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left he (abs_nonneg A)) (Real.abs_sin_le_one _)
            (abs_nonneg _) (by positivity)
      _ = |A| := by ring
  have := neg_abs_le (A * Real.exp (-κ * m ^ 2 * x 0) * Real.sin (m * x 1))
  unfold decayingMode
  linarith

/-- Far enough in the past the temperature of the mode is negative somewhere: the mode is not a
process for all times. -/
theorem decayingMode_neg_in_past (hA0 : A ≠ 0) (hm : m ≠ 0) (hκ : 0 < κ) (hT₀ : 0 ≤ T₀) :
    ∃ x : Event, x 0 ≤ 0 ∧ decayingMode T₀ A κ m x < 0 := by
  have hA' : 0 < |A| := abs_pos.2 hA0
  have hκm : 0 < κ * m ^ 2 := mul_pos hκ (by positivity)
  obtain ⟨y, hy⟩ : ∃ y : ℝ, A * Real.sin (m * y) = -|A| := by
    rcases lt_or_gt_of_ne hA0 with h | h
    · refine ⟨Real.pi / 2 / m, ?_⟩
      rw [mul_div_cancel₀ _ hm, Real.sin_pi_div_two, abs_of_neg h, neg_neg, mul_one]
    · refine ⟨-(Real.pi / 2) / m, ?_⟩
      rw [mul_div_cancel₀ _ hm, Real.sin_neg, Real.sin_pi_div_two, abs_of_pos h, mul_neg_one]
  set t : ℝ := -(T₀ / |A|) / (κ * m ^ 2) with ht
  refine ⟨event t ![y, 0, 0], ?_, ?_⟩
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (div_nonneg hT₀ hA'.le)) hκm.le
  · have hexp : -κ * m ^ 2 * t = T₀ / |A| := by
      rw [ht]
      field_simp
    have h1 : T₀ / |A| < Real.exp (T₀ / |A|) :=
      lt_of_lt_of_le (lt_add_one _) (Real.add_one_le_exp _)
    have h2 : T₀ < Real.exp (T₀ / |A|) * |A| := (div_lt_iff₀ hA').1 h1
    have h3 : decayingMode T₀ A κ m (event t ![y, 0, 0])
        = T₀ + Real.exp (-κ * m ^ 2 * t) * (A * Real.sin (m * y)) := by
      have e : event t ![y, 0, 0] 1 = y := rfl
      simp only [decayingMode, event_zero, e]
      ring
    rw [h3, hexp, hy, mul_neg]
    linarith

/-- The entropy and its flux are continuously differentiable where `T > 0`. -/
theorem contDiffAt_entropy {T : ScalarField} (hT : ContDiff ℝ 2 T) {y : Event} (hy : 0 < T y) :
    ContDiffAt ℝ 1
        (fun x => ρ₀ * (conductor c k).entropyField (fun _ => ρ₀) T x) y
      ∧ ContDiffAt ℝ 1 (fun x j => ρ₀ * (conductor c k).entropyField (fun _ => ρ₀) T x
          * (0 : VectorField) x j + (conductor c k).heatFlux (fun _ => ρ₀) T x j / T x) y := by
  have hT1 : ContDiff ℝ 1 T := hT.of_le one_le_two
  refine ⟨contDiffAt_const.mul (contDiffAt_const.mul (hT1.contDiffAt.log hy.ne')), ?_⟩
  refine contDiffAt_pi.2 fun j => ?_
  simp only [Pi.zero_apply, mul_zero, zero_add]
  exact (contDiffAt_pi.1 (contDiff_const_heatFlux k hT).contDiffAt j).div hT1.contDiffAt hy.ne'

/-- The rate of the entropy balance of a conductor at rest is `k |∇T|² / T²`. -/
theorem conductor_entropy_rate {T : ScalarField} (hT : ContDiff ℝ 2 T) {x : Event} (hx : 0 < T x)
    (heat : ρ₀ * c * partialDeriv 0 T x = k * spatialLaplacian T x) :
    partialDeriv 0 (fun y => ρ₀ * (conductor c k).entropyField (fun _ => ρ₀) T y) x
        + spatialDiv (fun y j => ρ₀ * (conductor c k).entropyField (fun _ => ρ₀) T y
          * (0 : VectorField) y j + (conductor c k).heatFlux (fun _ => ρ₀) T y j / T y) x
      = k * (∑ j, spatialGradient T x j ^ 2) / T x ^ 2 := by
  have h : (fun y j => ρ₀ * (conductor c k).entropyField (fun _ => ρ₀) T y
        * (0 : VectorField) y j + (conductor c k).heatFlux (fun _ => ρ₀) T y j / T y)
      = fun y j => (-(k • spatialGradient T y)) j / T y := by
    funext y j
    simp [Fluid.heatFlux, conductor]
  rw [h]
  exact entropy_rate_at_rest hT x hx heat

/-- **The decaying mode obeys the second law** in every box and during every time interval that
begins at `t₀ ≥ 0`. -/
theorem decayingMode_secondLaw (hA : |A| < T₀) (hk : 0 ≤ k) (hκ0 : 0 ≤ κ)
    (hκ : k = κ * (ρ₀ * c)) {t₀ t₁ : ℝ} {a b : Fin 3 → ℝ} (h0 : 0 ≤ t₀) (ht : t₀ ≤ t₁)
    (hab : a ≤ b) :
    let T := decayingMode T₀ A κ m
    let S : ScalarField := fun x => ρ₀ * (conductor c k).entropyField (fun _ => ρ₀) T x
    (∫ y in Icc (event t₀ a) (event t₁ b), ρ₀ * (0 : ScalarField) y / T y)
        - outflow (fun x j => S x * (0 : VectorField) x j
            + (conductor c k).heatFlux (fun _ => ρ₀) T x j / T x) t₀ t₁ a b
      ≤ (∫ x in Icc a b, S (event t₁ x)) - ∫ x in Icc a b, S (event t₀ x) := by
  intro T S
  have hT := contDiff_decayingMode T₀ A κ m
  have hpos : ∀ y ∈ Icc (event t₀ a) (event t₁ b), 0 < T y := fun y hy => by
    have h : t₀ ≤ y 0 := hy.1 0
    exact decayingMode_pos T₀ A κ m hA (mul_nonneg hκ0 (h0.trans h))
  have hs : (fun y => ρ₀ * (0 : ScalarField) y / T y) = fun _ => 0 := by
    funext y
    simp
  refine superbalance_of_le ht hab
    (fun y hy => (contDiffAt_entropy c k ρ₀ hT (hpos y hy)).1)
    (fun y hy => (contDiffAt_entropy c k ρ₀ hT (hpos y hy)).2)
    (hs ▸ continuousOn_const) fun y hy => ?_
  rw [congrFun hs y, conductor_entropy_rate c k ρ₀ hT (hpos y hy)
    (decayingMode_heat c k T₀ A κ m ρ₀ hκ y)]
  exact div_nonneg (mul_nonneg hk (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)

/-! ### The arrow of time -/

/-- The decaying mode reversed in time is the mode with `-κ` in place of `κ`. -/
theorem reversed_eq (x : Event) :
    decayingMode T₀ A κ m (Function.update x 0 (-x 0)) = decayingMode T₀ A (-κ) m x := by
  simp [decayingMode]

/-- The reversed mode balances mass, momentum and energy of a conductor with `-k` in place
of `k`. -/
theorem reversed_balances (hκ : k = κ * (ρ₀ * c)) :
    let T := decayingMode T₀ A (-κ) m
    IsMassConserved (fun _ => ρ₀) 0
      ∧ IsMomentumBalanced (fun _ => ρ₀) 0 ((conductor c (-k)).stress (fun _ => ρ₀) 0 T) 0
      ∧ IsEnergyBalanced (fun _ => ρ₀) ((conductor c (-k)).energyField (fun _ => ρ₀) T) 0
          ((conductor c (-k)).stress (fun _ => ρ₀) 0 T)
          ((conductor c (-k)).heatFlux (fun _ => ρ₀) T) 0 0 :=
  decayingMode_balances c (-k) T₀ A (-κ) m ρ₀ (by rw [hκ, neg_mul])

/-- **The arrow of time**: the reversed mode violates the second law. There are a box and a time
interval in the past, where its temperature is positive, in which the entropy grows by less than
what flows in. -/
theorem reversed_violates_secondLaw (hA : |A| < T₀) (hA0 : A ≠ 0) (hm : m ≠ 0) (hk : 0 < k)
    (hκ0 : 0 ≤ κ) (hκ : k = κ * (ρ₀ * c)) :
    let T := decayingMode T₀ A (-κ) m
    let S : ScalarField := fun x => ρ₀ * (conductor c (-k)).entropyField (fun _ => ρ₀) T x
    ∃ (t₀ t₁ : ℝ) (a b : Fin 3 → ℝ), t₀ ≤ t₁ ∧ t₁ ≤ 0 ∧ a ≤ b
      ∧ (∀ y ∈ Icc (event t₀ a) (event t₁ b), 0 < T y)
      ∧ (∫ x in Icc a b, S (event t₁ x)) - (∫ x in Icc a b, S (event t₀ x))
        < (∫ y in Icc (event t₀ a) (event t₁ b), ρ₀ * (0 : ScalarField) y / T y)
          - outflow (fun x j => S x * (0 : VectorField) x j
              + (conductor c (-k)).heatFlux (fun _ => ρ₀) T x j / T x) t₀ t₁ a b := by
  intro T S
  have hT : ContDiff ℝ 2 T := contDiff_decayingMode T₀ A (-κ) m
  have hm' : 0 < |m| := abs_pos.2 hm
  set a : Fin 3 → ℝ := 0
  set b : Fin 3 → ℝ := ![1 / |m|, 1, 1]
  have hab : ∀ i, a i < b i := fun i => by
    fin_cases i <;> simp [a, b, hm']
  have hpos : ∀ y ∈ Icc (event (-1) a) (event 0 b), 0 < T y := fun y hy => by
    have h : y 0 ≤ 0 := hy.2 0
    exact decayingMode_pos T₀ A (-κ) m hA (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hκ0) h)
  have ht : (-1 : ℝ) ≤ 0 := by norm_num
  obtain ⟨hcont, hbox⟩ := integral_balance_of_contDiffAt ht (fun i => (hab i).le)
    (fun y hy => (contDiffAt_entropy c (-k) ρ₀ hT (hpos y hy)).1)
    (fun y hy => (contDiffAt_entropy c (-k) ρ₀ hT (hpos y hy)).2)
  refine ⟨-1, 0, a, b, ht, le_rfl, fun i => (hab i).le, hpos, ?_⟩
  have hs : (fun y => ρ₀ * (0 : ScalarField) y / T y) = fun _ => 0 := by
    funext y
    simp
  have hneg := setIntegral_Icc_pos (d := 4) (a := event (-1) a) (b := event 0 b)
    (Fin.cases (by norm_num [event]) hab) hcont.neg fun y hy => by
      have heat := decayingMode_heat c (-k) T₀ A (-κ) m ρ₀ (by rw [hκ, neg_mul]) y
      rw [Pi.neg_apply, conductor_entropy_rate c (-k) ρ₀ hT (hpos y hy) heat, neg_mul, neg_div,
        neg_neg]
      -- the gradient does not vanish on the box
      have h1 : (0 : ℝ) ≤ y 1 := hy.1 1
      have h2 : y 1 ≤ 1 / |m| := hy.2 1
      have hmy : |m * y 1| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg h1]
        calc |m| * y 1 ≤ |m| * (1 / |m|) := mul_le_mul_of_nonneg_left h2 hm'.le
          _ = 1 := by field_simp
      have hcos : 0 < Real.cos (m * y 1) := Real.cos_pos_of_le_one hmy
      have hg : spatialGradient T y 0 ≠ 0 := by
        have e : (0 : Fin 3).succ = (1 : Fin 4) := rfl
        rw [spatialGradient, e, partialDeriv_decayingMode]
        simp [hm, hA0, hcos.ne']
      refine div_pos (mul_pos hk (Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨0, Finset.mem_univ _, by positivity⟩)) (pow_pos (hpos y hy) 2)
  simp only [Pi.neg_apply] at hneg
  rw [integral_neg] at hneg
  rw [hs, integral_zero, zero_sub]
  linarith

/-! ### A solution that is positive at all times -/

/-- The temperature `T₀ + A exp (κ m² t + m x₁)`. -/
noncomputable def growingSolution (T₀ A κ m : ℝ) : ScalarField := fun x =>
  T₀ + A * Real.exp (κ * m ^ 2 * x 0 + m * x 1)

theorem contDiff_growingSolution : ContDiff ℝ 2 (growingSolution T₀ A κ m) := by
  have h : ∀ i : Fin 4, ContDiff ℝ 2 fun x : Event => x i := fun i =>
    contDiff_pi.1 contDiff_id i
  exact contDiff_const.add
    (contDiff_const.mul ((contDiff_const.mul (h 0)).add (contDiff_const.mul (h 1))).exp)

theorem partialDeriv_growingSolution (x : Event) (i : Fin 4) :
    partialDeriv i (growingSolution T₀ A κ m) x
      = A * Real.exp (κ * m ^ 2 * x 0 + m * x 1)
        * (κ * m ^ 2 * (Pi.single i 1 : Event) 0 + m * (Pi.single i 1 : Event) 1) := by
  have h := ((((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x).const_mul (κ * m ^ 2)).add
    ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) x).const_mul m)).exp.const_mul A).const_add T₀
  unfold partialDeriv growingSolution
  erw [h.fderiv]
  simp
  ring

theorem growingSolution_heat (hκ : k = κ * (ρ₀ * c)) (x : Event) :
    ρ₀ * c * partialDeriv 0 (growingSolution T₀ A κ m) x
      = k * spatialLaplacian (growingSolution T₀ A κ m) x := by
  have h1 : partialDeriv (1 : Fin 4) (growingSolution T₀ A κ m)
      = fun y => m * (growingSolution T₀ A κ m y - T₀) := by
    funext y
    rw [partialDeriv_growingSolution]
    simp [growingSolution]
    ring
  have h0 : ∀ i : Fin 4, i = 2 ∨ i = 3 →
      partialDeriv i (growingSolution T₀ A κ m) = fun _ => 0 := by
    rintro i (rfl | rfl) <;> funext y <;> simp [partialDeriv_growingSolution]
  have h11 : partialDeriv (1 : Fin 4) (fun y => m * (growingSolution T₀ A κ m y - T₀)) x
      = m ^ 2 * (A * Real.exp (κ * m ^ 2 * x 0 + m * x 1)) := by
    have d : DifferentiableAt ℝ (growingSolution T₀ A κ m) x :=
      (contDiff_growingSolution T₀ A κ m).differentiable two_ne_zero x
    rw [partialDeriv_const_mul _ (d.fun_sub (differentiableAt_const _)),
      partialDeriv_sub d (differentiableAt_const _), partialDeriv_const, h1]
    simp [growingSolution]
    ring
  have e1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have e2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have e3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp only [spatialLaplacian, Fin.sum_univ_three, e1, e2, e3]
  rw [h1, h0 2 (Or.inl rfl), h0 3 (Or.inr rfl), h11, partialDeriv_const, partialDeriv_const,
    partialDeriv_growingSolution, hκ]
  simp
  ring

/-- The exponential solution is a process of the conductor at all times. -/
theorem growingSolution_isProcess (hT₀ : 0 < T₀) (hA : 0 ≤ A) (hρ₀ : 0 < ρ₀)
    (hκ : k = κ * (ρ₀ * c)) :
    (conductor c k).IsProcess (fun _ => ρ₀) 0 (growingSolution T₀ A κ m) 0 0 := by
  have hT := contDiff_growingSolution T₀ A κ m
  obtain ⟨hmass, hmom, hen⟩ := balances_at_rest c k ρ₀ hT
    (growingSolution_heat c k T₀ A κ m ρ₀ hκ)
  exact
    { contDiff_density := contDiff_const
      contDiff_velocity := contDiff_const
      contDiff_temperature := hT
      density_pos := fun _ => hρ₀
      temperature_pos := fun _ => add_pos_of_pos_of_nonneg hT₀ (mul_nonneg hA (Real.exp_pos _).le)
      continuous_bodyForce := continuous_const
      continuous_supply := continuous_const
      mass := hmass
      momentum := hmom
      energy := hen }

/-- The exponential solution obeys the second law in every box and during every time interval. -/
theorem growingSolution_secondLaw (hT₀ : 0 < T₀) (hA : 0 ≤ A) (hρ₀ : 0 < ρ₀) (hk : 0 ≤ k)
    (hκ : k = κ * (ρ₀ * c)) :
    let T := growingSolution T₀ A κ m
    IsSecondLaw (fun _ => ρ₀) ((conductor c k).entropyField (fun _ => ρ₀) T) 0
      ((conductor c k).heatFlux (fun _ => ρ₀) T) T 0 :=
  conductor_satisfiesSecondLaw c k hk _ _ _ _ _
    (growingSolution_isProcess c k T₀ A κ m ρ₀ hT₀ hA hρ₀ hκ)

end PhysicsMath.FluidDynamics.HeatConducting.HeatFlow

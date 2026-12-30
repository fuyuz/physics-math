module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.CycleSteps
public import PhysicsMath.Mathematics.LinearComparison
public import PhysicsMath.StatisticalMechanics.OrderingDynamics.Glauber

/-!
# Glauber's dynamics of the Ising chain

On a ring of `N` spins with the coupling `J` between neighbours and without field, Glauber's rates
are `½ (1 - (γ/2) σ_i (σ_{i-1} + σ_{i+1}))` with `γ = tanh(2βJ)`. The equations of the means and of
the correlations close. The value `γ = 1` is zero temperature.

The relaxation time `1/(1-γ)` of the magnetization diverges as the temperature tends to zero, and it
grows like the square of the correlation length: the dynamic exponent is `z = 2`.

## Physical assumptions
Those of `Glauber.lean`: a Markov jump process with Glauber's rates, which are inputs that describe
the system. `chainRate` allows every `γ ∈ [0, 1]`; `γ = 1` is defined as the limit of zero
temperature.

## Main definitions
- `chainRate γ i σ`, `chainRates γ`, `chainCouplings N J`
- `IsTranslationInvariant p`, `pairCorrelation p r`

## Main results
- `glauberRate_chainCouplings`: `chainRate` is Glauber's rate of the chain
- `hasDerivWithinAt_mean_chain`: `dm_i/dt = -m_i + (γ/2)(m_{i-1} + m_{i+1})`
- `magnetization_eq_exp`: `M(t) = M(0) e^{-(1-γ)t}`; `abs_mean_chain_le`
- `relaxationTime_eq`, `tendsto_relaxationTime_div_sq`: `τ = (e^{4βJ}+1)/2` and `τ/ξ² → 2`
- `isTranslationInvariant_of_solves`, `hasDerivWithinAt_pairCorrelation`:
  `dC_r/dt = -2C_r + γ (C_{r-1} + C_{r+1})` for `r ≠ 0`
- `pairCorrelation_canonical`: in equilibrium `C_r = (η^r + η^{N-r})/(1 + η^N)`, `η = tanh(βJ)`

## Not covered
A magnetic field, which couples the equations of the means to the correlations.

## References
- R. J. Glauber, *Time-Dependent Statistics of the Ising Model*, J. Math. Phys. **4**, 294 (1963)
-/

@[expose] public section

open Finset Filter Set Real
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.OrderingDynamics

open Mathematics Canonical StochasticThermodynamics ExclusionProcesses

variable {N : ℕ}

/-- **The rate of the reversal of the spin `i` in the chain**,
`½ (1 - (γ/2) σ_i (σ_{i-1} + σ_{i+1}))`. -/
noncomputable def chainRate (γ : ℝ) (i : ZMod N) (σ : ZMod N → ℤˣ) : ℝ :=
  (1 - γ / 2 * (spin σ i * (spin σ (i - 1) + spin σ (i + 1)))) / 2

/-- The rates between configurations of the ring: single spins are reversed. -/
noncomputable def chainRates [NeZero N] (γ : ℝ) : (ZMod N → ℤˣ) → (ZMod N → ℤˣ) → ℝ :=
  moveRates flipSpin (chainRate γ)

/-- The couplings of the ring: `J` between neighbours and `0` otherwise. -/
def chainCouplings (N : ℕ) (J : ℝ) (i j : ZMod N) : ℝ := if j = i + 1 ∨ j = i - 1 then J else 0

theorem chainCouplings_comm (J : ℝ) (i j : ZMod N) :
    chainCouplings N J i j = chainCouplings N J j i := by
  unfold chainCouplings
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, or_comm]
  exact or_congr eq_comm eq_comm

theorem chainRate_nonneg {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (i : ZMod N) (σ : ZMod N → ℤˣ) :
    0 ≤ chainRate γ i σ := by
  have h : |spin σ i * (spin σ (i - 1) + spin σ (i + 1))| ≤ 2 := by
    rw [abs_mul, abs_spin, one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_spin, abs_spin, one_add_one_eq_two]
  have h2 := (abs_le.1 h).2
  unfold chainRate
  nlinarith

theorem isRateMatrix_chainRates [NeZero N] {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    IsRateMatrix (chainRates (N := N) γ) :=
  isRateMatrix_moveRates fun i σ => chainRate_nonneg h0 h1 i σ

private theorem two_ne_zero_zmod (hN : 3 ≤ N) : (2 : ZMod N) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod N) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 N).1 h2)
  omega

/-- **`chainRate` is Glauber's rate of the ring** of `N ≥ 3` spins with coupling `J`, with
`γ = tanh(2βJ)`. -/
theorem glauberRate_chainCouplings [NeZero N] (hN : 3 ≤ N) (J β : ℝ) (i : ZMod N)
    (σ : ZMod N → ℤˣ) :
    glauberRate (chainCouplings N J) 0 β i σ = chainRate (tanh (2 * (β * J))) i σ := by
  have h1 : (1 : ZMod N) ≠ 0 := by
    have : Fact (1 < N) := ⟨by omega⟩
    exact one_ne_zero
  have hne : i - 1 ≠ i + 1 := fun h => two_ne_zero_zmod hN (by linear_combination -h)
  have hf : localField (chainCouplings N J) 0 σ i = J * (spin σ (i - 1) + spin σ (i + 1)) := by
    rw [localField, Pi.zero_apply, add_zero, sum_erase_eq_sub (mem_univ i)]
    have hii : chainCouplings N J i i = 0 := ite_eq_right (by
      rintro (h | h)
      · exact h1 (by linear_combination -h)
      · exact h1 (by linear_combination h))
    have hs : ∀ j, chainCouplings N J i j * spin σ j
        = (if j = i - 1 then J * spin σ j else 0) + (if j = i + 1 then J * spin σ j else 0) := by
      intro j
      unfold chainCouplings
      by_cases ha : j = i + 1
      · have hb : j ≠ i - 1 := fun hb => hne (hb.symm.trans ha)
        rw [ite_eq_left (Or.inl ha), ite_eq_right hb, ite_eq_left ha, zero_add]
      by_cases hb : j = i - 1
      · rw [ite_eq_left (Or.inr hb), ite_eq_left hb, ite_eq_right ha, add_zero]
      rw [ite_eq_right (not_or.2 ⟨ha, hb⟩), ite_eq_right ha, ite_eq_right hb, zero_mul, add_zero]
    rw [hii, zero_mul, sub_zero]
    simp only [hs, sum_add_distrib, sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have key : ∀ a b : ℝ, a = 1 ∨ a = -1 → b = 1 ∨ b = -1 →
      tanh (β * (J * (a + b))) = tanh (2 * (β * J)) / 2 * (a + b) := by
    have e2 : β * (J * 2) = 2 * (β * J) := by ring
    have em : β * (J * -2) = -(2 * (β * J)) := by ring
    rintro a b (rfl | rfl) (rfl | rfl)
    · rw [one_add_one_eq_two, e2, div_mul_cancel₀ _ (two_ne_zero' ℝ)]
    · rw [add_neg_cancel, mul_zero, mul_zero, mul_zero, tanh_zero]
    · rw [neg_add_cancel, mul_zero, mul_zero, mul_zero, tanh_zero]
    · have e : (-1 : ℝ) + -1 = -2 := by ring
      rw [e, em, tanh_neg]
      ring
  rw [glauberRate, chainRate, hf, key _ _ (spin_eq_or σ _) (spin_eq_or σ _)]
  ring

variable [NeZero N] {γ t : ℝ} {p : ℝ → (ZMod N → ℤˣ) → ℝ} {s : Set ℝ}

/-- The equation of the mean spin: `dm_i/dt = -m_i + (γ/2)(m_{i-1} + m_{i+1})`. -/
theorem hasDerivWithinAt_mean_chain (hp : SolvesMasterEquation (fun _ => chainRates γ) p s)
    (ht : t ∈ s) (i : ZMod N) :
    HasDerivWithinAt (fun u => meanOf (p u) fun σ => spin σ i)
      (-(meanOf (p t) fun σ => spin σ i)
        + γ / 2 * ((meanOf (p t) fun σ => spin σ (i - 1))
          + meanOf (p t) fun σ => spin σ (i + 1))) s t := by
  refine (hasDerivWithinAt_meanOf ht hp _).congr_deriv ?_
  simp only [meanOf, mul_add, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [generatorOn_spin, chainRate]
  linear_combination p t σ * (γ / 2) * (spin σ (i - 1) + spin σ (i + 1)) * spin_mul_self σ i

/-- The equation of the correlation of two spins at different sites. -/
theorem hasDerivWithinAt_mean_chain_mul (hp : SolvesMasterEquation (fun _ => chainRates γ) p s)
    (ht : t ∈ s) {i j : ZMod N} (hij : i ≠ j) :
    HasDerivWithinAt (fun u => meanOf (p u) fun σ => spin σ i * spin σ j)
      (-2 * (meanOf (p t) fun σ => spin σ i * spin σ j)
        + γ / 2 * ((meanOf (p t) fun σ => spin σ (i - 1) * spin σ j)
          + (meanOf (p t) fun σ => spin σ (i + 1) * spin σ j)
          + (meanOf (p t) fun σ => spin σ i * spin σ (j - 1))
          + meanOf (p t) fun σ => spin σ i * spin σ (j + 1))) s t := by
  refine (hasDerivWithinAt_meanOf ht hp _).congr_deriv ?_
  simp only [meanOf, mul_add, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [generatorOn_spin_mul _ hij, chainRate, chainRate]
  linear_combination
    p t σ * (γ / 2) * spin σ j * (spin σ (i - 1) + spin σ (i + 1)) * spin_mul_self σ i
      + p t σ * (γ / 2) * spin σ i * (spin σ (j - 1) + spin σ (j + 1)) * spin_mul_self σ j

/-! ### Magnetization and critical slowing down -/

/-- **The total magnetization** decays exponentially: `M(t) = M(0) e^{-(1-γ)t}`. -/
theorem magnetization_eq_exp (hp : SolvesMasterEquation (fun _ => chainRates γ) p (Ici 0))
    (ht : 0 ≤ t) :
    ∑ i, (meanOf (p t) fun σ => spin σ i)
      = (∑ i, meanOf (p 0) fun σ => spin σ i) * exp (-(1 - γ) * t) := by
  set M : ℝ → ℝ := fun u => ∑ i, meanOf (p u) fun σ => spin σ i with hM
  have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt M (-(1 - γ) * M u) (Ici 0) u := fun u hu => by
    refine (HasDerivWithinAt.fun_sum fun i _ =>
      hasDerivWithinAt_mean_chain hp hu i).congr_deriv ?_
    have h1 : ∑ i : ZMod N, (meanOf (p u) fun σ => spin σ (i - 1)) = M u :=
      Equiv.sum_comp (Equiv.subRight 1) fun i => meanOf (p u) fun σ => spin σ i
    have h2 : ∑ i : ZMod N, (meanOf (p u) fun σ => spin σ (i + 1)) = M u :=
      Equiv.sum_comp (Equiv.addRight 1) fun i => meanOf (p u) fun σ => spin σ i
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, h1, h2, sum_neg_distrib]
    simp only [hM]
    ring
  have hg : ∀ u ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u => M u * exp ((1 - γ) * u)) 0 (Ici 0) u := fun u hu => by
    have he : HasDerivAt (fun u => exp ((1 - γ) * u)) (exp ((1 - γ) * u) * (1 - γ)) u := by
      simpa using ((hasDerivAt_id u).const_mul (1 - γ)).exp
    exact ((hd u hu).mul he.hasDerivWithinAt).congr_deriv (by ring)
  have h := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (f := fun u => M u * exp ((1 - γ) * u))
    (fun u hu => (hg u hu.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun u hu => (hg u hu.1).mono (Ici_subset_Ici.2 hu.1)) t ⟨ht, le_rfl⟩
  simp only [mul_zero, exp_zero, mul_one] at h
  change M t = M 0 * exp (-(1 - γ) * t)
  rw [← h, mul_assoc, ← exp_add, neg_mul, add_neg_cancel, exp_zero, mul_one]

/-- **Every mean spin** decays at least like `e^{-(1-γ)t}`. -/
theorem abs_mean_chain_le (h0 : 0 ≤ γ) (hp : SolvesMasterEquation (fun _ => chainRates γ) p (Ici 0))
    {m : ℝ} (hm : ∀ i, |meanOf (p 0) fun σ => spin σ i| ≤ m) (ht : 0 ≤ t) (i : ZMod N) :
    |meanOf (p t) fun σ => spin σ i| ≤ m * exp (-(1 - γ) * t) := by
  refine abs_le_exp_of_linear (K := cycleMatrix 1 (γ / 2))
    (y := fun u i => meanOf (p u) fun σ => spin σ i)
    (fun i j hij => cycleMatrix_nonneg (by positivity) hij)
    (fun i => by rw [sum_cycleMatrix]; linarith) (fun u hu i => ?_)
    ((abs_nonneg _).trans (hm 0)) hm ht i
  refine (hasDerivWithinAt_mean_chain hp hu i).congr_deriv ?_
  rw [sum_cycleMatrix_mul]
  ring

/-- **The relaxation time** `1/(1-γ)` of the magnetization is `(e^{4βJ} + 1)/2`. -/
theorem relaxationTime_eq (K : ℝ) : 1 / (1 - tanh (2 * K)) = (exp (4 * K) + 1) / 2 := by
  have h : 1 - tanh (2 * K) = 2 / (exp (4 * K) + 1) := by
    have e4 : exp (4 * K) = exp (2 * K) * exp (2 * K) := by
      rw [← exp_add]; congr 1; ring
    have h1 : exp (2 * K) + exp (-(2 * K)) ≠ 0 := by positivity
    have h2 : exp (4 * K) + 1 ≠ 0 := by positivity
    rw [tanh_eq, eq_div_iff h2, sub_mul, one_mul, e4, exp_neg]
    have := (exp_pos (2 * K)).ne'
    field_simp
    ring
  rw [h, one_div_div]

/-- **The dynamic exponent is two**: with the correlation length `ξ = -1/log tanh(βJ)`, the
relaxation time `τ = 1/(1 - tanh 2βJ)` satisfies `τ/ξ² → 2` at zero temperature. -/
theorem tendsto_relaxationTime_div_sq :
    Tendsto (fun K : ℝ => 1 / (1 - tanh (2 * K)) / (-1 / log (tanh K)) ^ 2) atTop (𝓝 2) := by
  set f : ℝ → ℝ := fun u => log (1 - u) - log (1 + u) with hf
  have hd : HasDerivAt f (-2) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => log (1 - u)) (-1) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_sub 1).log (by norm_num)
      simpa using h
    have h2 : HasDerivAt (fun u : ℝ => log (1 + u)) 1 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
      simpa using h
    exact (h1.sub h2).congr_deriv (by norm_num)
  have hu : Tendsto (fun K : ℝ => exp (-(2 * K))) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun K => (exp_pos _).ne'⟩
    exact tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
  have h1 : Tendsto (fun K : ℝ => f (exp (-(2 * K))) / exp (-(2 * K))) atTop (𝓝 (-2)) := by
    have h := (hasDerivAt_iff_tendsto_slope.1 hd).comp hu
    refine h.congr fun K => ?_
    simp [slope_def_field, hf]
  have h2 : Tendsto (fun K : ℝ => (1 + exp (-(2 * K)) ^ 2) / 2
      * (f (exp (-(2 * K))) / exp (-(2 * K))) ^ 2) atTop (𝓝 ((1 + 0 ^ 2) / 2 * (-2) ^ 2)) :=
    ((((hu.mono_right nhdsWithin_le_nhds).pow 2).const_add 1).div_const 2).mul (h1.pow 2)
  have e : ((1 : ℝ) + 0 ^ 2) / 2 * (-2) ^ 2 = 2 := by norm_num
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  set u := exp (-(2 * K)) with hu'
  have hu0 : 0 < u := exp_pos _
  have hu1 : u < 1 := exp_lt_one_iff.2 (by linarith)
  have ht : tanh K = (1 - u) / (1 + u) := by
    have e1 : u = exp (-K) / exp K := by
      rw [hu', ← exp_sub]; congr 1; ring
    have := (exp_pos K).ne'
    have : exp K + exp (-K) ≠ 0 := by positivity
    rw [tanh_eq, e1]
    field_simp
  have hlog : log (tanh K) = f u := by
    rw [ht, log_div (sub_pos.2 hu1).ne' (by positivity)]
  have h4 : exp (4 * K) = (u ^ 2)⁻¹ := by
    rw [hu', ← exp_natCast_mul, ← exp_neg]
    congr 1
    push_cast
    ring
  rw [relaxationTime_eq, h4, hlog]
  field_simp

/-! ### The correlations of translation-invariant states -/

/-- A distribution that does not change if all spins are shifted around the ring. -/
def IsTranslationInvariant (p : (ZMod N → ℤˣ) → ℝ) : Prop :=
  ∀ (k : ZMod N) (σ : ZMod N → ℤˣ), p (fun i => σ (i + k)) = p σ

/-- The correlation `C_r = ⟨σ_0 σ_r⟩`. -/
def pairCorrelation (p : (ZMod N → ℤˣ) → ℝ) (r : ZMod N) : ℝ :=
  meanOf p fun σ => spin σ 0 * spin σ r

/-- The shift of configurations around the ring. -/
def shiftEquiv (k : ZMod N) : (ZMod N → ℤˣ) ≃ (ZMod N → ℤˣ) :=
  Equiv.arrowCongr (Equiv.subRight k) (Equiv.refl _)

omit [NeZero N] in
theorem shiftEquiv_apply (k : ZMod N) (σ : ZMod N → ℤˣ) : shiftEquiv k σ = fun i => σ (i + k) := by
  funext i
  simp [shiftEquiv]

/-- In a translation-invariant distribution the correlation of two sites depends only on their
difference. -/
theorem meanOf_spin_mul_of_invariant {p : (ZMod N → ℤˣ) → ℝ} (hp : IsTranslationInvariant p)
    (i j : ZMod N) : (meanOf p fun σ => spin σ i * spin σ j) = pairCorrelation p (j - i) := by
  unfold pairCorrelation meanOf
  symm
  rw [← Equiv.sum_comp (shiftEquiv i)]
  refine sum_congr rfl fun σ _ => ?_
  have h1 : spin (fun a => σ (a + i)) (j - i) = spin σ j := by
    simp only [spin, sub_add_cancel]
  have h2 : spin (fun a => σ (a + i)) 0 = spin σ i := by
    simp only [spin, zero_add]
  simp only [shiftEquiv_apply, hp i σ, h1, h2]

/-- The correlation is symmetric. -/
theorem pairCorrelation_neg {p : (ZMod N → ℤˣ) → ℝ} (hp : IsTranslationInvariant p)
    (r : ZMod N) : pairCorrelation p (-r) = pairCorrelation p r := by
  have h := meanOf_spin_mul_of_invariant hp r 0
  rw [zero_sub] at h
  rw [← h]
  exact sum_congr rfl fun σ _ => congrArg (p σ * ·) (mul_comm _ _)

/-- `C_0 = 1`. -/
theorem pairCorrelation_zero {p : (ZMod N → ℤˣ) → ℝ} (hp : ∑ σ, p σ = 1) :
    pairCorrelation p 0 = 1 := by
  simp only [pairCorrelation, meanOf, spin_mul_self, mul_one, hp]

omit [NeZero N] in
private theorem chainRate_shift (γ : ℝ) (k i : ZMod N) (σ : ZMod N → ℤˣ) :
    chainRate γ i (shiftEquiv k σ) = chainRate γ (i + k) σ := by
  simp only [chainRate, spin, shiftEquiv_apply, add_right_comm i, sub_add_eq_add_sub]

omit [NeZero N] in
private theorem flipSpin_shift (k i : ZMod N) (σ : ZMod N → ℤˣ) :
    flipSpin i (shiftEquiv k σ) = shiftEquiv k (flipSpin (i + k) σ) := by
  funext a
  simp only [flipSpin, shiftEquiv_apply, Function.update_apply, add_left_inj]

private theorem chainRates_shift (γ : ℝ) (k : ZMod N) (σ τ : ZMod N → ℤˣ) :
    chainRates γ (shiftEquiv k σ) (shiftEquiv k τ) = chainRates γ σ τ := by
  unfold chainRates moveRates
  rw [← Equiv.sum_comp (Equiv.addRight k) fun i => if flipSpin i σ = τ then chainRate γ i σ else 0]
  refine sum_congr rfl fun i _ => ?_
  rw [flipSpin_shift, chainRate_shift]
  simp only [(shiftEquiv k).injective.eq_iff, Equiv.coe_addRight]
  congr 1

private theorem solves_shift (hp : SolvesMasterEquation (fun _ => chainRates γ) p (Ici 0))
    (k : ZMod N) :
    SolvesMasterEquation (fun _ => chainRates γ) (fun u σ => p u (shiftEquiv k σ)) (Ici 0) := by
  intro u hu σ
  refine (hp u hu (shiftEquiv k σ)).congr_deriv ?_
  unfold masterRHS
  rw [← Equiv.sum_comp (shiftEquiv k)]
  refine sum_congr rfl fun τ _ => ?_
  simp only [flux, (shiftEquiv k).injective.eq_iff, chainRates_shift]

/-- **The dynamics preserves translation invariance.** -/
theorem isTranslationInvariant_of_solves
    (hp : SolvesMasterEquation (fun _ => chainRates γ) p (Ici 0))
    (h0 : IsTranslationInvariant (p 0)) (ht : 0 ≤ t) : IsTranslationInvariant (p t) := by
  intro k σ
  have h := eq_of_solves (r := fun _ => chainRates γ) (τ := t) (fun _ _ => continuousOn_const)
    (p := fun u σ => p u (shiftEquiv k σ)) (q := p)
    (fun u hu σ => (solves_shift hp k u hu.1 σ).mono Icc_subset_Ici_self)
    (fun u hu σ => (hp u hu.1 σ).mono Icc_subset_Ici_self)
    (funext fun σ => by rw [shiftEquiv_apply]; exact h0 k σ) t ⟨ht, le_rfl⟩
  have h' := congrFun h σ
  rwa [shiftEquiv_apply] at h'

/-- **The equation of the correlations** of a translation-invariant state:
`dC_r/dt = -2C_r + γ (C_{r-1} + C_{r+1})` for `r ≠ 0`. With `C_0 = 1` these equations are
closed. -/
theorem hasDerivWithinAt_pairCorrelation
    (hp : SolvesMasterEquation (fun _ => chainRates γ) p (Ici 0))
    (h0 : IsTranslationInvariant (p 0)) (ht : 0 ≤ t) {r : ZMod N} (hr : r ≠ 0) :
    HasDerivWithinAt (fun u => pairCorrelation (p u) r)
      (-2 * pairCorrelation (p t) r
        + γ * (pairCorrelation (p t) (r - 1) + pairCorrelation (p t) (r + 1))) (Ici 0) t := by
  have hinv := isTranslationInvariant_of_solves hp h0 ht
  refine (hasDerivWithinAt_mean_chain_mul hp ht hr.symm).congr_deriv ?_
  have e1 : r - (0 - 1) = r + 1 := by ring
  have e2 : r - (0 + 1) = r - 1 := by ring
  have e3 : r - 1 - 0 = r - 1 := by ring
  have e4 : r + 1 - 0 = r + 1 := by ring
  rw [meanOf_spin_mul_of_invariant hinv (0 - 1), meanOf_spin_mul_of_invariant hinv (0 + 1),
    meanOf_spin_mul_of_invariant hinv 0 (r - 1), meanOf_spin_mul_of_invariant hinv 0 (r + 1),
    e1, e2, e3, e4]
  unfold pairCorrelation
  ring

/-! ### Equilibrium -/

private theorem isingEnergy_chain_shift (J : ℝ) (k : ZMod N) (σ : ZMod N → ℤˣ) :
    isingEnergy (chainCouplings N J) 0 (shiftEquiv k σ)
      = isingEnergy (chainCouplings N J) 0 σ := by
  have hs : ∀ i, spin (shiftEquiv k σ) i = spin σ (i + k) := fun i => by
    rw [shiftEquiv_apply]; rfl
  have hc : ∀ i j, chainCouplings N J i j = chainCouplings N J (i + k) (j + k) := fun i j => by
    have e1 : j + k = i + k + 1 ↔ j = i + 1 := by rw [add_right_comm, add_left_inj]
    have e2 : j + k = i + k - 1 ↔ j = i - 1 := by rw [← sub_add_eq_add_sub, add_left_inj]
    simp only [chainCouplings, e1, e2]
  simp only [isingEnergy, Pi.zero_apply, zero_mul, sum_const_zero, sub_zero, hs]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight k)
    fun i => ∑ j ∈ univ.erase i, chainCouplings N J i j * (spin σ i * spin σ j)]
  refine sum_congr rfl fun i _ => ?_
  refine sum_equiv (Equiv.addRight k) (fun j => ?_) fun j _ => ?_
  · simp
  · change _ = chainCouplings N J (i + k) (j + k) * (spin σ (i + k) * spin σ (j + k))
    rw [← hc]

/-- The canonical distribution of the ring is translation-invariant. -/
theorem isTranslationInvariant_canonical_chain (J β : ℝ) :
    IsTranslationInvariant (canonical (isingEnergy (chainCouplings N J) 0) β) := by
  intro k σ
  rw [← shiftEquiv_apply]
  unfold canonical
  rw [isingEnergy_chain_shift]

private theorem tanh_two_mul_eq (x : ℝ) : tanh (2 * x) = 2 * tanh x / (1 + tanh x ^ 2) := by
  have hc := (cosh_pos x).ne'
  have : cosh x ^ 2 + sinh x ^ 2 ≠ 0 := by
    have := pow_pos (cosh_pos x) 2
    positivity
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, sinh_two_mul, cosh_two_mul]
  field_simp

/-- **The equilibrium correlations of the ring**: `C_r = (η^r + η^{N-r})/(1 + η^N)` with
`η = tanh(βJ)`. -/
theorem pairCorrelation_canonical (hN : 3 ≤ N) (J β : ℝ) {r : ℕ} (hr : r ≤ N) :
    pairCorrelation (canonical (isingEnergy (chainCouplings N J) 0) β) r
      = (tanh (β * J) ^ r + tanh (β * J) ^ (N - r)) / (1 + tanh (β * J) ^ N) := by
  set μ := canonical (isingEnergy (chainCouplings N J) 0) β with hμ
  set η := tanh (β * J) with hη
  set γ := tanh (2 * (β * J)) with hγ
  set g : ℕ → ℝ := fun n => (η ^ n + η ^ (N - n)) / (1 + η ^ N) with hg
  have hηN : |η ^ N| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) (abs_tanh_lt_one _) (NeZero.ne N)
  have hden : 1 + η ^ N ≠ 0 := by linarith [(abs_lt.1 hηN).1]
  have hg0 : g N = g 0 := by
    simp only [hg, Nat.sub_self, Nat.sub_zero, add_comm (η ^ N)]
  -- the canonical distribution is a solution
  have hsol : SolvesMasterEquation (fun _ => chainRates (N := N) γ) (fun _ => μ) (Ici 0) := by
    intro u _ σ
    have h := isStationary_canonical (chainCouplings N J) 0 β (chainCouplings_comm J) σ
    have e : glauberRates (chainCouplings N J) 0 β = chainRates γ := by
      unfold glauberRates chainRates
      congr 1
      funext i τ
      exact glauberRate_chainCouplings hN J β i τ
    rw [e] at h
    rw [h]
    exact hasDerivWithinAt_const _ _ _
  have heq : ∀ a : ZMod N, a ≠ 0 →
      -2 * pairCorrelation μ a + γ * (pairCorrelation μ (a - 1) + pairCorrelation μ (a + 1))
        = 0 := by
    intro a ha
    have h := hasDerivWithinAt_pairCorrelation hsol
      (isTranslationInvariant_canonical_chain J β) le_rfl ha
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h (hasDerivWithinAt_const _ _ _)
  have hgeq : ∀ a : ZMod N, a ≠ 0 →
      -2 * g a.val + γ * (g (a - 1).val + g (a + 1).val) = 0 := by
    intro a ha
    rw [val_sub_one ha, apply_val_add_one hg0]
    have h0 : a.val ≠ 0 := fun h => ha ((ZMod.val_eq_zero a).1 h)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    obtain ⟨n, hn⟩ : ∃ n, N = m + 1 + (n + 1) :=
      ⟨N - a.val - 1, by have := ZMod.val_lt a; omega⟩
    have e1 : N - (m + 1) = n + 1 := by omega
    have e2 : N - m = n + 2 := by omega
    have e3 : N - (m + 1 + 1) = n := by omega
    have h2 : (1 : ℝ) + η ^ 2 ≠ 0 := by positivity
    simp only [hg, hm, Nat.succ_eq_add_one, Nat.add_sub_cancel, e1, e2, e3]
    rw [hγ, tanh_two_mul_eq, ← hη]
    field_simp
    ring
  set e : ZMod N → ℝ := fun a => pairCorrelation μ a - g a.val with he
  have he0 : e 0 = 0 := by
    have h1 : pairCorrelation μ (0 : ZMod N) = 1 :=
      pairCorrelation_zero (sum_canonical _ _)
    have h2 : g 0 = 1 := by
      simp only [hg, pow_zero, Nat.sub_zero]
      exact div_self hden
    simp only [he, h1, ZMod.val_zero, h2, sub_self]
  obtain ⟨m, -, hmax⟩ := exists_max_image univ (fun a => |e a|) ⟨0, mem_univ _⟩
  have hM : |e m| = 0 := by
    by_cases hm : m = 0
    · rw [hm, he0, abs_zero]
    have h1 : e m = γ / 2 * (e (m - 1) + e (m + 1)) := by
      simp only [he]
      linear_combination -(heq m hm - hgeq m hm) / 2
    have h2 : |e m| ≤ |γ| * |e m| := by
      conv_lhs => rw [h1]
      rw [abs_mul, abs_div, abs_two]
      have h3 := (abs_add_le (e (m - 1)) (e (m + 1))).trans
        (add_le_add (hmax (m - 1) (mem_univ _)) (hmax (m + 1) (mem_univ _)))
      calc |γ| / 2 * |e (m - 1) + e (m + 1)| ≤ |γ| / 2 * (|e m| + |e m|) := by gcongr
        _ = |γ| * |e m| := by ring
    have h4 : |γ| < 1 := abs_tanh_lt_one _
    nlinarith [abs_nonneg (e m)]
  have h := (hmax (r : ZMod N) (mem_univ _)).trans_eq hM
  have h' := sub_eq_zero.1 (abs_nonpos_iff.1 h)
  rw [h']
  rcases hr.eq_or_lt with rfl | hr'
  · rw [ZMod.natCast_self, ZMod.val_zero, ← hg0]
  · rw [ZMod.val_cast_of_lt hr']

end PhysicsMath.StatisticalMechanics.OrderingDynamics

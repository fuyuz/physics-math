module

public import PhysicsMath.Mathematics.FiniteChainPoincare
public import PhysicsMath.Mathematics.FirstJumpSeries
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Uncertainty.Poisson

/-!
# A frequency that jumps: only the mean is seen when it jumps fast

The frequency of a spin takes the values `Ω i` and jumps between them as a Markov process with the
rates `r i j`. The mean phase factor `E[e^{i ∫₀ᵗ Ω}]` of the paths that start in `i` is defined by
the description of the process: the first jump happens at a time with the density
`e^{-λᵢ s}`, `λᵢ = ∑ j, r i j`, and leads to `j` with the weight `r i j`; the series over the number
of jumps converges and solves the linear equation `g' = (iΩ + W) g` (`hasDerivAt_meanPhase`).
When all rates grow, `λ r` with `λ → ∞`, the signal at a fixed time tends to `e^{i⟨Ω⟩t}`: only the
mean frequency is seen.

## Inputs
The frequencies and the rates are a model of the motion of the surroundings. That the trajectories
of a jump process with constant rates have these probabilities is the description used here; it is
not related formally to `counterExpectation` of `StochasticThermodynamics/Postulates.lean`, whose
counters count jumps and not times. No law of physics is used.

## Main definitions
- `meanPhase r Ω i t`, `jumpSignal r Ω p t`

## Main results
- `hasDerivAt_meanPhase`, `meanPhase_eq_of_solves`: the linear equation
- `norm_meanPhase_le_one`, `norm_jumpSignal_le_one`: `|G| ≤ 1`
- `tendsto_meanPhase_fast`, `tendsto_jumpSignal_fast`: **motional narrowing**

## References
- P. W. Anderson, *A Mathematical Model for the Narrowing of Spectral Lines by Exchange or Motion*,
  J. Phys. Soc. Jpn. **9**, 316 (1954)
- R. Kubo, *Note on the Stochastic Theory of Resonance Absorption*, J. Phys. Soc. Jpn. **9**, 935
  (1954)
-/

@[expose] public section

open Set Filter Complex PhysicsMath.Mathematics
open scoped Topology ComplexConjugate

namespace PhysicsMath.QuantumMechanics.MagneticResonance

open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
  PhysicsMath.StatisticalMechanics.FluctuationTheorems
  PhysicsMath.StatisticalMechanics.Canonical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ι → ℝ} {Ω p π : ι → ℝ}

/-- The rates of the jumps between different states. -/
def jumpRate (r : ι → ι → ℝ) (i j : ι) : ℝ := if i = j then 0 else r i j

/-- The total rate `λᵢ` of the jumps out of the state `i`. -/
def exitRate (r : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, jumpRate r i j

/-- The exponent `iΩᵢ - λᵢ` of the phase factor before the first jump. -/
noncomputable def phaseExponent (r : ι → ι → ℝ) (Ω : ι → ℝ) (i : ι) : ℂ :=
  -(exitRate r i : ℂ) + Ω i * I

/-- **The mean phase factor** of the paths that start in the state `i`: the sum over the number of
jumps. -/
noncomputable def meanPhase (r : ι → ι → ℝ) (Ω : ι → ℝ) (i : ι) (t : ℝ) : ℂ :=
  ∑' n, jumpTerm (phaseExponent r Ω) (fun i j => (jumpRate r i j : ℂ)) n i t

/-- **The mean signal** of spins whose initial states are distributed by `p`. -/
noncomputable def jumpSignal (r : ι → ι → ℝ) (Ω p : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i, p i * meanPhase r Ω i t

omit [Fintype ι] in
theorem jumpRate_nonneg (hr : IsRateMatrix r) (i j : ι) : 0 ≤ jumpRate r i j := by
  unfold jumpRate
  split_ifs with h
  exacts [le_rfl, hr i j h]

theorem exitRate_nonneg (hr : IsRateMatrix r) (i : ι) : 0 ≤ exitRate r i :=
  Finset.sum_nonneg fun j _ => jumpRate_nonneg hr i j

private theorem re_phaseExponent_nonpos (hr : IsRateMatrix r) (i : ι) :
    (phaseExponent r Ω i).re ≤ 0 := by
  simpa [phaseExponent] using exitRate_nonneg hr i

/-- Every solution of `g' = (iΩ + W) g` with `g = 1` at time `0` is the mean phase factor. -/
theorem meanPhase_eq_of_solves (hr : IsRateMatrix r) {g : ι → ℝ → ℂ} (h0 : ∀ i, g i 0 = 1)
    (hg : ∀ i t, HasDerivAt (g i)
      (phaseExponent r Ω i * g i t + ∑ j, (jumpRate r i j : ℂ) * g j t) t)
    (i : ι) {t : ℝ} (ht : 0 ≤ t) : meanPhase r Ω i t = g i t :=
  (hasSum_jumpTerm (re_phaseExponent_nonpos hr) h0 hg i ht).tsum_eq

/-- **The linear equation** `gᵢ' = (iΩᵢ - λᵢ) gᵢ + ∑ j, r i j g j` of the mean phase factors. -/
theorem hasDerivAt_meanPhase (hr : IsRateMatrix r) (Ω : ι → ℝ) : ∃ g : ι → ℝ → ℂ,
    (∀ i, g i 0 = 1) ∧ (∀ i t, HasDerivAt (g i)
      (phaseExponent r Ω i * g i t + ∑ j, (jumpRate r i j : ℂ) * g j t) t)
    ∧ ∀ i t, 0 ≤ t → meanPhase r Ω i t = g i t := by
  obtain ⟨g, h0, hg⟩ := exists_linearSystem (phaseExponent r Ω) fun i j => (jumpRate r i j : ℂ)
  exact ⟨g, h0, hg, fun i t ht => meanPhase_eq_of_solves hr h0 hg i ht⟩

/-- **The mean phase factor has at most the modulus `1`.** -/
theorem norm_meanPhase_le_one (hr : IsRateMatrix r) (Ω : ι → ℝ) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    ‖meanPhase r Ω i t‖ ≤ 1 := by
  -- the terms without frequencies are the probabilities of `n` jumps
  set c : ι → ℂ := phaseExponent r fun _ => 0 with hc
  set q : ι → ι → ℂ := fun i j => (jumpRate r i j : ℂ) with hq
  have hcomp : ∀ n i t, 0 ≤ t → ∃ a : ℝ, jumpTerm c q n i t = a ∧
      ‖jumpTerm (phaseExponent r Ω) q n i t‖ ≤ a := by
    intro n
    induction n with
    | zero =>
      intro i t _
      refine ⟨Real.exp (-exitRate r i * t), ?_, ?_⟩
      · rw [jumpTerm, ofReal_exp]
        simp [hc, phaseExponent]
      · rw [jumpTerm, Complex.norm_exp]
        simp [phaseExponent]
    | succ n ih =>
      intro i t ht
      set F : ℝ → ℂ := fun s => cexp (c i * s) * ∑ j, q i j * jumpTerm c q n j (t - s) with hF
      have hreal : ∀ s ∈ Icc 0 t, F s = (F s).re ∧
          ‖cexp (phaseExponent r Ω i * s)
            * ∑ j, q i j * jumpTerm (phaseExponent r Ω) q n j (t - s)‖ ≤ (F s).re := by
        intro s hs
        choose a ha hle using fun j => ih j (t - s) (sub_nonneg.2 hs.2)
        have e : F s = (Real.exp (-exitRate r i * s) * ∑ j, jumpRate r i j * a j : ℝ) := by
          simp only [hF, ha]
          simp only [hq]
          push_cast
          congr 2
          simp [hc, phaseExponent]
        refine ⟨by rw [e, ofReal_re], ?_⟩
        rw [e, ofReal_re, norm_mul]
        have he : ‖cexp (phaseExponent r Ω i * s)‖ = Real.exp (-exitRate r i * s) := by
          rw [Complex.norm_exp]
          simp [phaseExponent]
        rw [he]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) (Real.exp_pos _).le
        rw [norm_mul, hq, norm_real, Real.norm_of_nonneg (jumpRate_nonneg hr i j)]
        exact mul_le_mul_of_nonneg_left (hle j) (jumpRate_nonneg hr i j)
      have hFc : Continuous F := by
        refine Continuous.mul (by fun_prop) (continuous_finsetSum _ fun j _ => ?_)
        exact continuous_const.mul
          ((continuous_jumpTerm n j).comp (continuous_const.sub continuous_id))
      refine ⟨∫ s in 0..t, (F s).re, ?_, ?_⟩
      · rw [jumpTerm, ← intervalIntegral.integral_ofReal]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le ht] at hs
        exact (hreal s hs).1
      · rw [jumpTerm]
        refine intervalIntegral.norm_integral_le_of_norm_le ht
          (MeasureTheory.ae_of_all _ fun s hs => (hreal s (Ioc_subset_Icc_self hs)).2)
          ((continuous_re.comp hFc).intervalIntegrable _ _)
  -- they add up to `1`
  have hone : HasSum (fun n => jumpTerm c q n i t) 1 := by
    refine hasSum_jumpTerm (g := fun _ _ => 1) (re_phaseExponent_nonpos hr) (fun _ => rfl)
      (fun i t => ?_) i ht
    refine (hasDerivAt_const t (1 : ℂ)).congr_deriv ?_
    simp [phaseExponent, exitRate, hq]
  choose a ha hle using fun n => hcomp n i t ht
  have hsum : HasSum a 1 := by
    refine hasSum_ofReal.1 ?_
    rw [ofReal_one]
    simpa only [← ha] using hone
  exact tsum_of_norm_bounded hsum hle

/-- **The signal never exceeds its initial value.** -/
theorem norm_jumpSignal_le_one (hr : IsRateMatrix r) (Ω : ι → ℝ) (hp : IsDistribution p) {t : ℝ}
    (ht : 0 ≤ t) : ‖jumpSignal r Ω p t‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  rw [← hp.sum_eq_one]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, norm_real, Real.norm_of_nonneg (hp.nonneg i)]
  exact mul_le_of_le_one_right (hp.nonneg i) (norm_meanPhase_le_one hr Ω i ht)

/-! ### Fast jumps -/

/-- In the stationary state the jumps do not change the mean. -/
private theorem sum_stationary_generator (hπ : IsStationaryDistribution r π) (g : ι → ℝ) :
    ∑ i, π i * ∑ j, jumpRate r i j * (g j - g i) = 0 := by
  have h := sum_flux_mul_sub hπ g
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold flux jumpRate
  split_ifs <;> ring

private theorem sum_stationary_generator_self (hπ : IsStationaryDistribution r π) (g : ι → ℝ) :
    ∑ i, π i * (2 * g i * ∑ j, jumpRate r i j * (g j - g i))
      = -(2 * chainDirichletForm r π g) := by
  have h0 := sum_stationary_generator hπ fun i => g i ^ 2
  have h1 : 2 * chainDirichletForm r π g
      = ∑ i, π i * ∑ j, jumpRate r i j * (g j - g i) ^ 2 := by
    rw [chainDirichletForm, mul_div_cancel₀ _ two_ne_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold jumpRate
    split_ifs with h
    · rw [h]
      ring
    · ring
  have h2 : ∀ i, π i * (2 * g i * ∑ j, jumpRate r i j * (g j - g i))
      = π i * (∑ j, jumpRate r i j * (g j ^ 2 - g i ^ 2))
        - π i * ∑ j, jumpRate r i j * (g j - g i) ^ 2 := fun i => by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum (s := Finset.univ) (a := 2 * g i)]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
  simp only [h2]
  rw [Finset.sum_sub_distrib, h0, h1, zero_sub]

/-- **Motional narrowing**: if all rates of an irreducible chain are multiplied by `lam → ∞`, the
phase factor at a fixed time tends to `e^{i⟨Ω⟩t}`, whatever the initial state is: only the mean
frequency `⟨Ω⟩ = ∑ πᵢ Ωᵢ` is seen. -/
theorem tendsto_meanPhase_fast (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (hd : IsDistribution π) (hπ : IsStationaryDistribution r π) (Ω : ι → ℝ) (i : ι) {t : ℝ}
    (ht : 0 ≤ t) :
    Tendsto (fun lam : ℝ => meanPhase (fun i j => lam * r i j) Ω i t) atTop
      (𝓝 (cexp ((∑ k, π k * Ω k : ℝ) * t * I))) := by
  have hpos := pos_of_stationary hr hirr hd hπ
  set Ωb : ℝ := ∑ k, π k * Ω k with hΩb
  obtain ⟨γ, hγ, hP⟩ := exists_poincare_of_connected hpos hd.sum_eq_one hr hirr
  set M : ℝ := ∑ k, |Ω k| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hΩM : ∀ k, |Ω k| ≤ M := fun k =>
    Finset.single_le_sum (f := fun k => |Ω k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  have hΩbM : |Ωb| ≤ M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (hd.nonneg k)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((Finset.single_le_sum (f := π)
      (fun j _ => hd.nonneg j) (Finset.mem_univ k)).trans hd.sum_eq_one.le)
  -- the estimate for one large `lam`
  have key : ∀ lam : ℝ, 0 < lam →
      ‖meanPhase (fun i j => lam * r i j) Ω i t - cexp (Ωb * t * I)‖
        ≤ 2 * M * (M / (lam * γ)) * t + √((M / (lam * γ)) ^ 2 / π i) := by
    intro lam hlam
    have hr' : IsRateMatrix fun i j => lam * r i j := fun i j h => mul_nonneg hlam.le (hr i j h)
    obtain ⟨g, g0, gd, gm⟩ := hasDerivAt_meanPhase hr' Ω
    have hg1 : ∀ k, ∀ s, 0 ≤ s → ‖g k s‖ ≤ 1 := fun k s hs =>
      gm k s hs ▸ norm_meanPhase_le_one hr' Ω k hs
    set gb : ℝ → ℂ := fun s => ∑ k, (π k : ℂ) * g k s with hgb
    set h : ι → ℝ → ℂ := fun k s => g k s - gb s with hh
    have hsum : ∀ s, ∑ k, (π k : ℂ) * h k s = 0 := fun s => by
      simp only [hh, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← ofReal_sum,
        hd.sum_eq_one, ofReal_one, one_mul, hgb, sub_self]
    have hsum_re : ∀ s, ∑ k, π k * (h k s).re = 0 := fun s => by
      have := congrArg re (hsum s)
      simpa only [re_sum, re_ofReal_mul, zero_re] using this
    have hsum_im : ∀ s, ∑ k, π k * (h k s).im = 0 := fun s => by
      have := congrArg im (hsum s)
      simpa only [im_sum, im_ofReal_mul, zero_im] using this
    -- the generator acts on the deviations from the mean
    set L : ι → ℝ → ℂ := fun k s => ∑ j, (jumpRate r k j : ℂ) * (h j s - h k s) with hL
    have gd' : ∀ k s, HasDerivAt (g k) ((lam : ℂ) * L k s + Ω k * I * g k s) s := by
      intro k s
      refine (gd k s).congr_deriv ?_
      have e1 : ∀ j, (jumpRate (fun i j => lam * r i j) k j : ℂ) = lam * jumpRate r k j := by
        intro j
        simp only [jumpRate]
        split_ifs <;> push_cast <;> ring
      have e2 : (exitRate (fun i j => lam * r i j) k : ℂ) = ∑ j, (lam : ℂ) * jumpRate r k j := by
        simp only [exitRate, ofReal_sum, e1]
      simp only [phaseExponent, e1, e2, hL, hh, sub_sub_sub_cancel_right, mul_sub,
        Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hLsum : ∀ s, ∑ k, (π k : ℂ) * L k s = 0 := fun s => by
      refine Complex.ext ?_ ?_
      · simp only [re_sum, re_ofReal_mul, hL, sub_re, zero_re]
        exact sum_stationary_generator hπ fun k => (h k s).re
      · simp only [im_sum, im_ofReal_mul, hL, sub_im, zero_im]
        exact sum_stationary_generator hπ fun k => (h k s).im
    set e : ℝ → ℂ := fun s => I * ∑ k, (π k : ℂ) * ((Ω k - Ωb : ℝ) : ℂ) * h k s with he
    have gbd : ∀ s, HasDerivAt gb (Ωb * I * gb s + e s) s := by
      intro s
      have hd1 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (gd' k s).const_mul (π k : ℂ)
      refine hd1.congr_deriv ?_
      have h1 : ∀ k, (π k : ℂ) * ((lam : ℂ) * L k s + Ω k * I * g k s)
          = lam * ((π k : ℂ) * L k s) + I * (π k * ((Ω k - Ωb : ℝ) : ℂ) * h k s)
            + Ωb * I * (π k * h k s) + I * gb s * ((π k * Ω k : ℝ) : ℂ) := fun k => by
        simp only [hh]
        push_cast
        ring
      simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hLsum, hsum, ← ofReal_sum, ← hΩb,
        he]
      ring
    have hgbn : ∀ s, 0 ≤ s → ‖gb s‖ ≤ 1 := fun s hs => by
      refine (norm_sum_le _ _).trans ?_
      rw [← hd.sum_eq_one]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, norm_real, Real.norm_of_nonneg (hd.nonneg k)]
      exact mul_le_of_le_one_right (hd.nonneg k) (hg1 k s hs)
    -- the mean square deviation from the mean
    set E : ℝ → ℝ := fun s => ∑ k, π k * ((h k s).re ^ 2 + (h k s).im ^ 2) with hE
    have hE0 : ∀ s, 0 ≤ E s := fun s =>
      Finset.sum_nonneg fun k _ => mul_nonneg (hd.nonneg k) (by positivity)
    have hEn : ∀ s, E s = ∑ k, π k * ‖h k s‖ ^ 2 := fun s => by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.sq_norm, normSq_apply]
      ring
    have habs : ∀ s, ∑ k, π k * ‖h k s‖ ≤ √(E s) := fun s => by
      refine Real.le_sqrt_of_sq_le ?_
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => √(π k))
        (fun k => √(π k) * ‖h k s‖)
      have e1 : ∀ k, √(π k) * (√(π k) * ‖h k s‖) = π k * ‖h k s‖ := fun k => by
        rw [← mul_assoc, Real.mul_self_sqrt (hd.nonneg k)]
      simp only [e1, mul_pow, Real.sq_sqrt (hd.nonneg _), hd.sum_eq_one, one_mul] at h1
      rwa [hEn]
    set B : ℝ := (M / (lam * γ)) ^ 2 with hB
    have hEd : ∀ s, 0 ≤ s → ∃ E', E' + lam * γ * (E s - B) ≤ 0 ∧ HasDerivAt E E' s := by
      intro s hs
      set u : ι → ℂ := fun k => (lam : ℂ) * L k s + Ω k * I * g k s - (Ωb * I * gb s + e s) with hu
      have hhd : ∀ k, HasDerivAt (h k) (u k) s := fun k => (gd' k s).sub (gbd s)
      have hre : ∀ k, HasDerivAt (fun s => (h k s).re) (u k).re s := fun k =>
        reCLM.hasFDerivAt.comp_hasDerivAt s (hhd k)
      have him : ∀ k, HasDerivAt (fun s => (h k s).im) (u k).im s := fun k =>
        imCLM.hasFDerivAt.comp_hasDerivAt s (hhd k)
      have hEd := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        (((hre k).fun_pow 2).add ((him k).fun_pow 2)).const_mul (π k)
      refine ⟨_, ?_, hEd⟩
      -- split into jumps, frequencies and the motion of the mean
      set z : ℂ := Ωb * I * gb s + e s with hz
      have hsplit : ∀ k, π k * (((2 : ℕ) : ℝ) * (h k s).re ^ (2 - 1) * (u k).re
            + ((2 : ℕ) : ℝ) * (h k s).im ^ (2 - 1) * (u k).im)
          = lam * (π k * (2 * (h k s).re * ∑ j, jumpRate r k j * ((h j s).re - (h k s).re)))
            + lam * (π k * (2 * (h k s).im * ∑ j, jumpRate r k j * ((h j s).im - (h k s).im)))
            + π k * (2 * Ω k * ((h k s).im * (gb s).re - (h k s).re * (gb s).im))
            - (2 * z.re * (π k * (h k s).re) + 2 * z.im * (π k * (h k s).im)) := by
        intro k
        have hg : g k s = h k s + gb s := by simp only [hh, sub_add_cancel]
        have hLre : (L k s).re = ∑ j, jumpRate r k j * ((h j s).re - (h k s).re) := by
          simp only [hL, re_sum, re_ofReal_mul, sub_re]
        have hLim : (L k s).im = ∑ j, jumpRate r k j * ((h j s).im - (h k s).im) := by
          simp only [hL, im_sum, im_ofReal_mul, sub_im]
        simp only [hu, hg, ← hLre, ← hLim, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
          ofReal_re, ofReal_im, I_re, I_im]
        push_cast
        ring
      simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_re,
        hsum_im, sum_stationary_generator_self hπ, mul_zero, add_zero, sub_zero]
      have hD := add_le_add (hP _ (hsum_re s)) (hP _ (hsum_im s))
      have hEsplit : γ * ∑ k, π k * (h k s).re ^ 2 + γ * ∑ k, π k * (h k s).im ^ 2 = γ * E s := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        simp only [hE, mul_add]
      rw [hEsplit] at hD
      have hcross : ∑ k, π k * (2 * Ω k * ((h k s).im * (gb s).re - (h k s).re * (gb s).im))
          ≤ 2 * M * √(E s) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (habs s)
          (mul_nonneg zero_le_two hM0))
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : |(h k s).im * (gb s).re - (h k s).re * (gb s).im| ≤ ‖h k s‖ := by
          have h2 : (h k s).im * (gb s).re - (h k s).re * (gb s).im
              = (h k s * conj (gb s)).im := by
            rw [mul_im, conj_re, conj_im]
            ring
          rw [h2]
          refine (abs_im_le_norm _).trans ?_
          rw [norm_mul, norm_conj]
          exact mul_le_of_le_one_right (norm_nonneg _) (hgbn s hs)
        have h3 : 2 * Ω k * ((h k s).im * (gb s).re - (h k s).re * (gb s).im)
            ≤ 2 * M * ‖h k s‖ := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul, abs_two]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hΩM k) zero_le_two) h1 (abs_nonneg _)
            (mul_nonneg zero_le_two hM0)
        have h4 := mul_le_mul_of_nonneg_left h3 (hd.nonneg k)
        linarith
      have hc : 0 < lam * γ := mul_pos hlam hγ
      have hyoung : 2 * M * √(E s) ≤ lam * γ * E s + lam * γ * B := by
        have h1 := two_mul_le_add_sq (√(E s)) (M / (lam * γ))
        rw [Real.sq_sqrt (hE0 s), ← hB] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hc.le
        have e2 : lam * γ * (2 * √(E s) * (M / (lam * γ))) = 2 * M * √(E s) := by
          have := hlam.ne'
          have := hγ.ne'
          field_simp
        rw [e2, mul_add] at h2
        exact h2
      have h5 := mul_le_mul_of_nonneg_left hD hlam.le
      linarith
    have hEB : ∀ s, 0 ≤ s → E s ≤ B := by
      intro s hs
      set F : ℝ → ℝ := fun s => (E s - B) * Real.exp (lam * γ * s) with hF
      have hFd : ∀ s, 0 ≤ s → ∃ F' ≤ 0, HasDerivAt F F' s := fun s hs => by
        obtain ⟨E', hle, hd'⟩ := hEd s hs
        have hex : HasDerivAt (fun s => Real.exp (lam * γ * s))
            (Real.exp (lam * γ * s) * (lam * γ)) s := by
          simpa using ((hasDerivAt_id s).const_mul (lam * γ)).exp
        refine ⟨_, ?_, (hd'.sub_const B).mul hex⟩
        have h1 := mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos (lam * γ * s)).le
        linarith
      have hanti : AntitoneOn F (Ici 0) := by
        choose! F' hle hF' using hFd
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := F') (convex_Ici 0)
          (fun s hs => (hF' s hs).continuousAt.continuousWithinAt) (fun s hs => ?_) fun s hs => ?_
        · exact (hF' s (interior_subset (s := Ici (0 : ℝ)) hs)).hasDerivWithinAt
        · exact hle s (interior_subset (s := Ici (0 : ℝ)) hs)
      have h1 := hanti self_mem_Ici hs hs
      have h2 : E 0 = 0 := by
        have h3 : ∀ k, h k 0 = 0 := fun k => by
          simp only [hh, hgb, g0, mul_one, ← ofReal_sum, hd.sum_eq_one, ofReal_one, sub_self]
        simp [hE, h3]
      have h4 : F 0 ≤ 0 := by
        simp only [hF, h2, zero_sub, mul_zero, Real.exp_zero, mul_one, neg_nonpos]
        exact sq_nonneg _
      have h5 := nonpos_of_mul_nonpos_left (h1.trans h4) (Real.exp_pos _)
      linarith
    have hsqrt : ∀ s, 0 ≤ s → √(E s) ≤ M / (lam * γ) := fun s hs => by
      refine (Real.sqrt_le_sqrt (hEB s hs)).trans_eq (Real.sqrt_sq ?_)
      exact div_nonneg hM0 (mul_pos hlam hγ).le
    -- the mean follows the mean frequency
    have hen : ∀ s, 0 ≤ s → ‖e s‖ ≤ 2 * M * (M / (lam * γ)) := fun s hs => by
      rw [he]
      simp only [norm_mul, norm_I, one_mul]
      refine (norm_sum_le _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ((habs s).trans (hsqrt s hs))
        (mul_nonneg zero_le_two hM0))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (hd.nonneg k),
        Real.norm_eq_abs]
      have h1 : |Ω k - Ωb| ≤ 2 * M := by
        refine (abs_sub _ _).trans ?_
        linarith [hΩM k]
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (hd.nonneg k) (norm_nonneg (h k s)))
      linarith
    have hmean : ‖gb t - cexp (Ωb * t * I)‖ ≤ 2 * M * (M / (lam * γ)) * t := by
      set D : ℝ → ℂ := fun s => cexp (-(Ωb * s * I)) * gb s with hD
      have hDd : ∀ s : ℝ, HasDerivAt D (cexp (-(Ωb * s * I)) * e s) s := fun s => by
        have h1 : HasDerivAt (fun s : ℝ => cexp (-(Ωb * s * I)))
            (cexp (-(Ωb * s * I)) * -(Ωb * I)) s := by
          simpa using (((hasDerivAt_id (s : ℂ)).const_mul (Ωb : ℂ)).mul_const I).neg.cexp
            |>.comp_ofReal
        refine (h1.mul (gbd s)).congr_deriv ?_
        ring
      have hbound := norm_image_sub_le_of_norm_deriv_le_segment' (f := D) (a := 0) (b := t)
        (f' := fun s => cexp (-(Ωb * s * I)) * e s) (C := 2 * M * (M / (lam * γ)))
        (fun s _ => (hDd s).hasDerivWithinAt) (fun s hs => ?_) t ⟨ht, le_rfl⟩
      · have hD0 : D 0 = 1 := by
          simp only [hD, ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, hgb,
            g0, mul_one, ← ofReal_sum, hd.sum_eq_one, ofReal_one]
        have h1 : cexp (Ωb * t * I) * cexp (-(Ωb * t * I)) = 1 := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        have h2 : gb t - cexp (Ωb * t * I) = cexp (Ωb * t * I) * (D t - 1) := by
          simp only [hD]
          linear_combination (-gb t) * h1
        have h3 : ‖cexp (Ωb * t * I)‖ = 1 := by
          rw [← ofReal_mul, norm_exp_ofReal_mul_I]
        rw [h2, norm_mul, h3, one_mul, ← hD0]
        rwa [sub_zero] at hbound
      · have h1 : ‖cexp (-(Ωb * s * I))‖ = 1 := by
          rw [← ofReal_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]
        rw [norm_mul, h1, one_mul]
        exact hen s hs.1
    have hdev : ‖h i t‖ ≤ √(B / π i) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ (hpos i), mul_comm]
      refine le_trans ?_ (hEB t ht)
      rw [hEn]
      exact Finset.single_le_sum (f := fun k => π k * ‖h k t‖ ^ 2)
        (fun k _ => mul_nonneg (hd.nonneg k) (sq_nonneg _)) (Finset.mem_univ i)
    have hsplit : meanPhase (fun i j => lam * r i j) Ω i t - cexp (Ωb * t * I)
        = (gb t - cexp (Ωb * t * I)) + h i t := by
      rw [gm i t ht]
      simp only [hh]
      ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hmean hdev)
  have hsmall : Tendsto (fun lam : ℝ => M / (lam * γ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hγ)
  have hlim : Tendsto (fun lam : ℝ => 2 * M * (M / (lam * γ)) * t
      + √((M / (lam * γ)) ^ 2 / π i)) atTop (𝓝 0) := by
    have h := ((hsmall.const_mul (2 * M)).mul_const t).add ((hsmall.pow 2).div_const (π i)).sqrt
    simpa using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with lam hlam
  exact key lam hlam

/-- **The signal of fast jumps** is that of the mean frequency. -/
theorem tendsto_jumpSignal_fast (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (hd : IsDistribution π) (hπ : IsStationaryDistribution r π) (Ω : ι → ℝ)
    (hp : ∑ i, p i = 1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun lam : ℝ => jumpSignal (fun i j => lam * r i j) Ω p t) atTop
      (𝓝 (cexp ((∑ k, π k * Ω k : ℝ) * t * I))) := by
  have h := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    (tendsto_meanPhase_fast hr hirr hd hπ Ω i ht).const_mul (p i : ℂ)
  rwa [← Finset.sum_mul, ← ofReal_sum, hp, ofReal_one, one_mul] at h

end PhysicsMath.QuantumMechanics.MagneticResonance

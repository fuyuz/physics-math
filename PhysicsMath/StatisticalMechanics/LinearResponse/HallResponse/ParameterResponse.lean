module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhysicsMath.Mathematics.OperatorExponential
public import PhysicsMath.StatisticalMechanics.LinearResponse.Kubo

/-!
# The response to a Hamiltonian that depends on a parameter

For a Hamiltonian `H₀ + V(a, t)` that is differentiable in a parameter `a`, the difference of an
expectation value from that at `a = 0` has the derivative given by Kubo's formula.

## Physical assumptions
Those of `Kubo.lean`.

## Main results
- `hasDerivAt_expectation_evolve`, `hasDerivAt_expectation_evolve_sub`
-/

@[expose] public section

open Matrix Filter intervalIntegral MeasureTheory Set InnerProductSpace
open scoped Topology InnerProductSpace ComplexConjugate Real Interval

namespace PhysicsMath.StatisticalMechanics.LinearResponse

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.Mathematics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The response to a Hamiltonian that depends on a parameter -/

omit [DecidableEq n] in
private theorem expectation_zero (ρ : DensityOperator (EuclideanSpace ℂ n)) :
    ρ.expectation 0 = 0 := by simp [DensityOperator.expectation, tr]

omit [DecidableEq n] in
/-- The response function at the time `T - s` is continuous in `s`. -/
private theorem continuous_responseFunction_sub (ħ T : ℝ)
    (H₀ : Observable (EuclideanSpace ℂ n)) (ρ₀ : DensityOperator (EuclideanSpace ℂ n))
    (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
    {X : ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} (hX : Continuous X) :
    Continuous fun s => responseFunction ħ H₀ ρ₀ B (X s) (T - s) := by
  have h1 := continuous_freeEvolution_ofReal ħ H₀ (X := fun _ => B) continuous_const
  have h2 : Continuous fun s : ℝ => freeEvolution ħ H₀ (T - s : ℝ) B :=
    h1.comp (continuous_const.sub continuous_id)
  have htr : Continuous (tr : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) → ℂ) :=
    (LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ (EuclideanSpace ℂ n)).comp
      (ContinuousLinearMap.coeLM ℂ))).continuous
  unfold responseFunction
  simp only [Ring.lie_def]
  exact Complex.continuous_re.comp (continuous_const.mul
    (htr.comp (continuous_const.mul ((h2.mul hX).sub (hX.mul h2)))))

omit [DecidableEq n] in
/-- The size of the perturbation `h(𝓔 g(s)) - h(0)` for a small parameter `𝓔`: it is of first
order, and `𝓔 g(s) A` up to second order. -/
private theorem exists_perturbation_bounds {h : ℝ → Observable (EuclideanSpace ℂ n)}
    (hh : Continuous fun x => (h x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {A : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} {C M : ℝ} (hC0 : 0 ≤ C) (hM0 : 0 ≤ M)
    (htay : ∀ x : ℝ, |x| ≤ 1 →
      ‖(h x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0 - x • A‖ ≤ C * x ^ 2
      ∧ ‖(h x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0‖ ≤ M * |x|)
    {g : ℝ → ℝ} (hg : Continuous g) {T : ℝ} (hT : 0 ≤ T) :
    ∃ N R : ℝ, 0 ≤ N ∧ 0 ≤ R ∧ ∀ᶠ 𝓔 : ℝ in 𝓝 0,
      (∫ s in (0 : ℝ)..T,
          ‖(h (𝓔 * g s) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0‖ ≤ N * |𝓔|)
      ∧ ∀ s ∈ Icc 0 T,
          ‖(h (𝓔 * g s) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0 - (𝓔 * g s) • A‖
            ≤ R * 𝓔 ^ 2 := by
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hg.continuousOn
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 ⟨le_rfl, hT⟩)
  refine ⟨M * G * T, C * G ^ 2, by positivity, by positivity, ?_⟩
  have hsmall : ∀ᶠ 𝓔 : ℝ in 𝓝 0, |𝓔| * G ≤ 1 := by
    have : Tendsto (fun 𝓔 : ℝ => |𝓔| * G) (𝓝 0) (𝓝 0) := by
      have h : Tendsto (fun 𝓔 : ℝ => |𝓔| * G) (𝓝 0) (𝓝 (|0| * G)) :=
        (continuous_abs.tendsto 0).mul_const G
      rwa [abs_zero, zero_mul] at h
    exact this.eventually_le_const one_pos
  filter_upwards [hsmall] with 𝓔 h𝓔
  have hxs : ∀ s ∈ Icc 0 T, |𝓔 * g s| ≤ 1 ∧ |𝓔 * g s| ≤ |𝓔| * G := by
    intro s hs
    have h1 : |𝓔 * g s| ≤ |𝓔| * G := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa using hG s hs) (abs_nonneg _)
    exact ⟨h1.trans h𝓔, h1⟩
  refine ⟨?_, fun s hs => ?_⟩
  · have hc : Continuous fun s =>
        (h (𝓔 * g s) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0 :=
      (hh.comp (continuous_const.mul hg)).sub continuous_const
    have h1 := integral_mono_on hT (hc.norm.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := M * (|𝓔| * G))) fun s hs => by
        have h2 := hxs s hs
        exact ((htay _ h2.1).2).trans (mul_le_mul_of_nonneg_left h2.2 hM0)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    exact h1.trans_eq (by ring)
  · have h2 := hxs s hs
    refine ((htay _ h2.1).1).trans ?_
    have h4 : (𝓔 * g s) ^ 2 ≤ (|𝓔| * G) ^ 2 := sq_le_sq' (abs_le.1 h2.2).1 (abs_le.1 h2.2).2
    rw [mul_pow |𝓔|, sq_abs] at h4
    refine (mul_le_mul_of_nonneg_left h4 hC0).trans_eq ?_
    ring

omit [DecidableEq n] in
/-- The exact expectation value differs from that of the linear response by a term of second
order in the perturbation. -/
private theorem abs_expectation_evolve_sub_le {h : ℝ → Observable (EuclideanSpace ℂ n)}
    (hh : Continuous fun x => (h x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {ρ₀ : DensityOperator (EuclideanSpace ℂ n)}
    (hcomm : Commute ρ₀.op (h 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {g : ℝ → ℝ} (hg : Continuous g) {ħ T : ℝ} (hħ : 0 < ħ) (hT : 0 ≤ T) (𝓔 : ℝ)
    (B : Observable (EuclideanSpace ℂ n)) :
    |(tr (evolve ħ (fun s => h (𝓔 * g s)) ρ₀.op T
          * (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))).re
        - ρ₀.expectation (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
        - ∫ s in (0 : ℝ)..T, -responseFunction ħ (h 0) ρ₀
          (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
          ((h (𝓔 * g s) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0) (T - s)|
      ≤ 2 * ‖(B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)‖
        * (∫ s in (0 : ℝ)..T,
          ‖(h (𝓔 * g s) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0‖) ^ 2
        / ħ ^ 2 := by
  set V : ℝ → Observable (EuclideanSpace ℂ n) := fun s => h (𝓔 * g s) - h 0 with hV
  have hHV : (fun s => h (𝓔 * g s)) = fun s => h 0 + V s := by
    funext s
    exact (add_sub_cancel _ _).symm
  have hVc : Continuous fun s => (V s : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    (hh.comp (continuous_const.mul hg)).sub continuous_const
  have hsol : IsVonNeumannEvolution ħ (fun s => h 0 + V s)
      (evolve ħ (fun s => h (𝓔 * g s)) ρ₀.op) := by
    rw [hHV]
    refine isVonNeumannEvolution_evolve ?_ hħ _
    simp only [AddSubgroup.coe_add]
    exact continuous_const.add hVc
  exact abs_expectation_sub_le hVc hcomm hsol (evolve_zero _) B hT

omit [DecidableEq n] in
/-- **The derivative of an expectation value in the parameter** of the Hamiltonian
`h(𝓔 g(s))` is the linear response. -/
theorem hasDerivAt_expectation_evolve {h : ℝ → Observable (EuclideanSpace ℂ n)}
    (hh : Continuous fun x => (h x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {A : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} {C M : ℝ} (hC0 : 0 ≤ C) (hM0 : 0 ≤ M)
    (htay : ∀ x : ℝ, |x| ≤ 1 →
      ‖(h x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0 - x • A‖ ≤ C * x ^ 2
      ∧ ‖(h x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0‖ ≤ M * |x|)
    {ρ₀ : DensityOperator (EuclideanSpace ℂ n)}
    (hcomm : Commute ρ₀.op (h 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {g : ℝ → ℝ} (hg : Continuous g) {ħ T : ℝ} (hħ : 0 < ħ) (hT : 0 ≤ T)
    (B : Observable (EuclideanSpace ℂ n)) :
    HasDerivAt (fun 𝓔 => (tr (evolve ħ (fun s => h (𝓔 * g s)) ρ₀.op T
        * (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))).re)
      (∫ s in (0 : ℝ)..T, responseFunction ħ (h 0) ρ₀
        (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) A (T - s) * -g s) 0 := by
  obtain ⟨N, R, hN, hR, hbounds⟩ := exists_perturbation_bounds hh hC0 hM0 htay hg hT
  set b' := (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) with hb'
  set ρ := fun 𝓔 => evolve ħ (fun s => h (𝓔 * g s)) ρ₀.op with hρ
  set V : ℝ → ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := fun 𝓔 s =>
    (h (𝓔 * g s) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0 with hV
  set L := ∫ s in (0 : ℝ)..T, responseFunction ħ (h 0) ρ₀ b' A (T - s) * -g s with hL
  set K := 2 * ‖b'‖ * N ^ 2 / ħ ^ 2 + 2 * R * ‖b'‖ / ħ * T with hK
  have hest : ∀ᶠ 𝓔 : ℝ in 𝓝 0,
      |(tr (ρ 𝓔 T * b')).re - ρ₀.expectation b' - 𝓔 * L| ≤ K * 𝓔 ^ 2 := by
    filter_upwards [hbounds] with 𝓔 ⟨hVn, hQ⟩
    set Q := fun s => V 𝓔 s - (𝓔 * g s) • A with hQdef
    have hVc : Continuous (V 𝓔) := (hh.comp (continuous_const.mul hg)).sub continuous_const
    have hQc : Continuous Q := hVc.sub ((continuous_const.mul hg).smul continuous_const)
    have hsplit : ∫ s in (0 : ℝ)..T, -responseFunction ħ (h 0) ρ₀ b' (V 𝓔 s) (T - s)
        = 𝓔 * L - ∫ s in (0 : ℝ)..T, responseFunction ħ (h 0) ρ₀ b' (Q s) (T - s) := by
      have i1 : IntervalIntegrable
          (fun s => 𝓔 * (responseFunction ħ (h 0) ρ₀ b' A (T - s) * -g s)) volume 0 T :=
        (continuous_const.mul ((continuous_responseFunction_sub ħ T (h 0) ρ₀ b'
          continuous_const).mul hg.neg)).intervalIntegrable _ _
      have i2 : IntervalIntegrable
          (fun s => responseFunction ħ (h 0) ρ₀ b' (Q s) (T - s)) volume 0 T :=
        (continuous_responseFunction_sub ħ T (h 0) ρ₀ b' hQc).intervalIntegrable _ _
      rw [hL, ← intervalIntegral.integral_const_mul, ← integral_sub i1 i2]
      refine integral_congr fun s _ => ?_
      have h1 : V 𝓔 s = (𝓔 * g s) • A + Q s := (add_sub_cancel _ _).symm
      change -responseFunction ħ (h 0) ρ₀ b' _ (T - s) = _
      rw [h1, responseFunction_add_right, responseFunction_smul_right]
      ring
    have hQn : |∫ s in (0 : ℝ)..T, responseFunction ħ (h 0) ρ₀ b' (Q s) (T - s)|
        ≤ 2 * R * ‖b'‖ / ħ * T * 𝓔 ^ 2 := by
      have h1 : ∀ s ∈ Ι (0 : ℝ) T, ‖responseFunction ħ (h 0) ρ₀ b' (Q s) (T - s)‖
          ≤ 2 * (R * 𝓔 ^ 2) * ‖b'‖ / ħ := by
        intro s hs
        rw [uIoc_of_le hT] at hs
        have h2 := abs_responseFunction_le ħ (h 0) ρ₀ b' (Q s) (T - s)
        rw [abs_of_pos hħ] at h2
        refine h2.trans ?_
        gcongr
        exact hQ s (Ioc_subset_Icc_self hs)
      have h5 := norm_integral_le_of_norm_le_const h1
      rw [sub_zero, abs_of_nonneg hT, Real.norm_eq_abs] at h5
      refine h5.trans_eq ?_
      ring
    have h6 := abs_expectation_evolve_sub_le hh hcomm hg hħ hT 𝓔 B
    rw [← hb'] at h6
    change |(tr (ρ 𝓔 T * b')).re - ρ₀.expectation b'
        - ∫ s in (0 : ℝ)..T, -responseFunction ħ (h 0) ρ₀ b' (V 𝓔 s) (T - s)|
      ≤ 2 * ‖b'‖ * (∫ s in (0 : ℝ)..T, ‖V 𝓔 s‖) ^ 2 / ħ ^ 2 at h6
    rw [hsplit] at h6
    have h7 : 2 * ‖b'‖ * (∫ s in (0 : ℝ)..T, ‖V 𝓔 s‖) ^ 2 / ħ ^ 2
        ≤ 2 * ‖b'‖ * N ^ 2 / ħ ^ 2 * 𝓔 ^ 2 := by
      have h8 := pow_le_pow_left₀ (integral_nonneg hT fun _ _ => norm_nonneg _) hVn 2
      rw [mul_pow, sq_abs] at h8
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h8
        (mul_nonneg zero_le_two (norm_nonneg _))) (sq_nonneg _)).trans_eq ?_
      ring
    have h10 := abs_sub_le ((tr (ρ 𝓔 T * b')).re - ρ₀.expectation b' - 𝓔 * L)
      (-∫ s in (0 : ℝ)..T, responseFunction ħ (h 0) ρ₀ b' (Q s) (T - s)) 0
    rw [sub_zero, sub_zero, abs_neg] at h10
    have h11 : (tr (ρ 𝓔 T * b')).re - ρ₀.expectation b' - 𝓔 * L
          - -∫ s in (0 : ℝ)..T, responseFunction ħ (h 0) ρ₀ b' (Q s) (T - s)
        = (tr (ρ 𝓔 T * b')).re - ρ₀.expectation b'
          - (𝓔 * L - ∫ s in (0 : ℝ)..T, responseFunction ħ (h 0) ρ₀ b' (Q s) (T - s)) := by
      ring
    rw [h11] at h10
    refine h10.trans ((add_le_add (h6.trans h7) hQn).trans_eq ?_)
    rw [hK]
    ring
  have hzero : (tr (ρ 0 T * b')).re = ρ₀.expectation b' := by
    have := hest.self_of_nhds
    rw [zero_mul, sub_zero, zero_pow two_ne_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at this
    exact this
  refine hasDerivAt_of_eventually_abs_sub_le_sq (K := K) ?_
  simp only [hρ] at hzero hest
  simpa only [hzero] using hest

omit [DecidableEq n] in
/-- For an observable `X(𝓔)` that vanishes at `𝓔 = 0` the change of the expectation value due to
the perturbation is of second order. -/
theorem hasDerivAt_expectation_evolve_sub {h : ℝ → Observable (EuclideanSpace ℂ n)}
    (hh : Continuous fun x => (h x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {A : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} {C M : ℝ} (hC0 : 0 ≤ C) (hM0 : 0 ≤ M)
    (htay : ∀ x : ℝ, |x| ≤ 1 →
      ‖(h x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0 - x • A‖ ≤ C * x ^ 2
      ∧ ‖(h x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0‖ ≤ M * |x|)
    {ρ₀ : DensityOperator (EuclideanSpace ℂ n)}
    (hcomm : Commute ρ₀.op (h 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {g : ℝ → ℝ} (hg : Continuous g) {ħ T : ℝ} (hħ : 0 < ħ) (hT : 0 ≤ T)
    {X : ℝ → Observable (EuclideanSpace ℂ n)} {X' : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n}
    (hXd : HasDerivAt (fun 𝓔 => (X 𝓔 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)) X' 0)
    (hX0 : (X 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) = 0) :
    HasDerivAt (fun 𝓔 =>
      (tr (evolve ħ (fun s => h (𝓔 * g s)) ρ₀.op T
          * (X 𝓔 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))).re
        - ρ₀.expectation (X 𝓔 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)) 0 0 := by
  obtain ⟨N, _, hN, -, hbounds⟩ := exists_perturbation_bounds hh hC0 hM0 htay hg hT
  set ρ := fun 𝓔 => evolve ħ (fun s => h (𝓔 * g s)) ρ₀.op with hρ
  set V : ℝ → ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := fun 𝓔 s =>
    (h (𝓔 * g s) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0 with hV
  have hXO : (fun 𝓔 => (X 𝓔 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
      =O[𝓝 0] fun 𝓔 : ℝ => 𝓔 := by
    have := hXd.isBigO_sub
    simpa only [hX0, sub_zero] using this
  obtain ⟨c₁, hc₁, hXc⟩ := hXO.exists_pos
  set K := 2 * N ^ 2 / ħ ^ 2 + 2 * N / ħ with hK
  have hK0 : 0 ≤ K := by positivity
  refine hasDerivAt_of_eventually_abs_sub_le_sq (K := K * c₁) ?_
  have hsmall : ∀ᶠ 𝓔 : ℝ in 𝓝 0, |𝓔| ≤ 1 := by
    have : Tendsto (fun 𝓔 : ℝ => |𝓔|) (𝓝 0) (𝓝 0) := by
      simpa using continuous_abs.tendsto (0 : ℝ)
    exact this.eventually_le_const one_pos
  filter_upwards [hbounds, hsmall, hXc.bound] with 𝓔 ⟨h3, _⟩ h𝓔1 hXb
  have htr0 : (tr (0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)).re = 0 := by simp [tr]
  rw [hX0, mul_zero, htr0, expectation_zero, sub_self, sub_zero, mul_zero, sub_zero]
  set x := (X 𝓔 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) with hx
  have hVc : Continuous (V 𝓔) := (hh.comp (continuous_const.mul hg)).sub continuous_const
  have hV0 : 0 ≤ ∫ s in (0 : ℝ)..T, ‖V 𝓔 s‖ := integral_nonneg hT fun _ _ => norm_nonneg _
  have h1 := abs_expectation_evolve_sub_le hh hcomm hg hħ hT 𝓔 (X 𝓔)
  rw [← hx] at h1
  change |(tr (ρ 𝓔 T * x)).re - ρ₀.expectation x
      - ∫ s in (0 : ℝ)..T, -responseFunction ħ (h 0) ρ₀ x (V 𝓔 s) (T - s)|
    ≤ 2 * ‖x‖ * (∫ s in (0 : ℝ)..T, ‖V 𝓔 s‖) ^ 2 / ħ ^ 2 at h1
  have h2 : |∫ s in (0 : ℝ)..T, -responseFunction ħ (h 0) ρ₀ x (V 𝓔 s) (T - s)|
      ≤ 2 * ‖x‖ / ħ * ∫ s in (0 : ℝ)..T, ‖V 𝓔 s‖ := by
    rw [← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
    refine norm_integral_le_of_norm_le hT (Eventually.of_forall fun s _ => ?_)
      ((continuous_const.mul hVc.norm).intervalIntegrable _ _)
    rw [norm_neg, Real.norm_eq_abs]
    have h6 := abs_responseFunction_le ħ (h 0) ρ₀ x (V 𝓔 s) (T - s)
    rw [abs_of_pos hħ] at h6
    refine h6.trans_eq ?_
    ring
  have h4 := abs_sub_abs_le_abs_sub ((tr (ρ 𝓔 T * x)).re - ρ₀.expectation x)
    (∫ s in (0 : ℝ)..T, -responseFunction ħ (h 0) ρ₀ x (V 𝓔 s) (T - s))
  have h5 : |(tr (ρ 𝓔 T * x)).re - ρ₀.expectation x| ≤ ‖x‖ * (K * |𝓔|) := by
    have h6 := pow_le_pow_left₀ hV0 h3 2
    have h7 : 2 * ‖x‖ * (∫ s in (0 : ℝ)..T, ‖V 𝓔 s‖) ^ 2 / ħ ^ 2
        ≤ 2 * ‖x‖ * (N ^ 2 * |𝓔|) / ħ ^ 2 := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h6.trans ?_)
        (mul_nonneg zero_le_two (norm_nonneg _))) (sq_nonneg _)
      rw [mul_pow, pow_two |𝓔|]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) h𝓔1) (sq_nonneg _)
    have h8 : 2 * ‖x‖ / ħ * ∫ s in (0 : ℝ)..T, ‖V 𝓔 s‖ ≤ 2 * ‖x‖ / ħ * (N * |𝓔|) :=
      mul_le_mul_of_nonneg_left h3 (div_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) hħ.le)
    have h9 : ‖x‖ * (K * |𝓔|) = 2 * ‖x‖ * (N ^ 2 * |𝓔|) / ħ ^ 2
        + 2 * ‖x‖ / ħ * (N * |𝓔|) := by
      rw [hK]
      ring
    linarith
  refine h5.trans ?_
  rw [Real.norm_eq_abs] at hXb
  refine (mul_le_mul_of_nonneg_right hXb (mul_nonneg hK0 (abs_nonneg _))).trans_eq ?_
  rw [← sq_abs 𝓔]
  ring

end PhysicsMath.StatisticalMechanics.LinearResponse

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import PhysicsMath.Elasticity.Rods.Buckling
public import PhysicsMath.Mathematics.JacobiAmplitude
public import PhysicsMath.SoftMatter.LiquidCrystals.DistortedState

/-!
# The bent rod above Euler's load

Above `P_c = π² B / (4 L²)` the equation `B θ'' + P sin θ = 0` of the elastica with `θ(0) = 0`,
`θ'(L) = 0` has a solution that is not zero: `θ = 2 arcsin (k sn(ω s, k))` with `ω = √(P/B)`,
where `k` is the sine of half the angle at the free end and is fixed by `K(k) = ω L`. It is the
same pendulum equation as for the transition of Fréedericksz, whose profile is used here.

## Physical assumptions
Those of `Buckling.lean`: the energy of the elastica.

## Main results
- `exists_bent_solution`

## Not covered
That this shape minimizes the energy, and shapes with several waves.

## References
- L. Euler, *Methodus inveniendi lineas curvas*, Additamentum I, De curvis elasticis (1744)
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §19, §21
-/

@[expose] public section

open Real Set PhysicsMath.Mathematics PhysicsMath.SoftMatter.LiquidCrystals
open scoped ContDiff

namespace PhysicsMath.Elasticity.Rods

variable {B P L k q : ℝ}

/-- **The bent rod**: for `P > P_c` the equation of the elastica has a solution with `θ(0) = 0`
and `θ'(L) = 0` that is positive along the rod. -/
theorem exists_bent_solution (hB : 0 < B) (hL : 0 < L) (hP : eulerLoad B L < P) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ 2 θ ∧ θ 0 = 0 ∧ deriv θ L = 0
      ∧ (∀ s, B * deriv (deriv θ) s + P * sin (θ s) = 0) ∧ ∀ s ∈ Ioc 0 L, 0 < θ s := by
  have hP0 : 0 < P := lt_trans (by unfold eulerLoad; positivity) hP
  set q := √(P / B) with hq
  have hq0 : 0 < q := sqrt_pos.2 (div_pos hP0 hB)
  have hq2 : q ^ 2 = P / B := sq_sqrt (div_pos hP0 hB).le
  set M := q * L with hM
  have hMπ : π / 2 < M := by
    have h1 : (π / (2 * L)) ^ 2 < q ^ 2 := by
      have h2 : eulerLoad B L = B * (π / (2 * L)) ^ 2 := by
        unfold eulerLoad
        ring
      rw [hq2, lt_div_iff₀ hB, mul_comm, ← h2]
      exact hP
    have h3 := (lt_of_pow_lt_pow_left₀ 2 hq0.le h1)
    rw [div_lt_iff₀ (by positivity)] at h3
    rw [hM]
    linarith
  -- a modulus whose quarter period is `qL`
  obtain ⟨k, hk0, hk, hkM⟩ : ∃ k, 0 < k ∧ k ^ 2 < 1 ∧ ellipticF k (π / 2) = M := by
    set ε := π / 2 / exp M with hε
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      rw [hε, div_lt_one (exp_pos _)]
      linarith [add_one_le_exp M, pi_pos]
    set b := √(1 - ε ^ 2) with hb
    have hb2 : b ^ 2 = 1 - ε ^ 2 := sq_sqrt (sub_nonneg.2 (pow_le_one₀ hε0.le hε1.le))
    have hb1 : b ^ 2 < 1 := by rw [hb2]; linarith [pow_pos hε0 2]
    have hb0 : 0 ≤ b := sqrt_nonneg _
    have hbl : b < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rwa [one_pow])
    have hbig : M < ellipticF b (π / 2) := by
      refine lt_of_lt_of_le ?_ (log_le_ellipticF hb1)
      have h1 : √(1 - b ^ 2) = ε := by rw [hb2, sub_sub_cancel, sqrt_sq hε0.le]
      have h2 : π / 2 / ε = exp M := by
        rw [hε]
        field_simp
      rw [h1, h2, lt_log_iff_exp_lt (by positivity)]
      linarith
    have h1 : M ∈ Ioo (ellipticF 0 (π / 2)) (ellipticF b (π / 2)) := by
      rw [ellipticF_zero_modulus]
      exact ⟨hMπ, hbig⟩
    obtain ⟨k, hk, hkM⟩ := intermediate_value_Ioo hb0 (continuousOn_ellipticF_modulus hbl _) h1
    exact ⟨k, hk.1, (pow_lt_pow_left₀ hk.2 hk.1.le two_ne_zero).trans hb1, hkM⟩
  have hlt : ∀ u : ℝ, |k * sin u| < 1 := fun u => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one u)).trans_lt
      ((sq_lt_one_iff_abs_lt_one _).1 hk)
  have ha : ∀ x, HasDerivAt (fun y => jacobiAm k (q * y))
      (√(1 - k ^ 2 * sin (jacobiAm k (q * x)) ^ 2) * q) x := fun x => by
    have h := (hasDerivAt_jacobiAm hk (q * x)).comp x ((hasDerivAt_id' x).const_mul q)
    rwa [mul_one] at h
  have hd1 : ∀ x, HasDerivAt (distortedProfile k q) (k * q * cos (jacobiAm k (q * x))) x := by
    intro x
    have h1 := abs_lt.1 (hlt (jacobiAm k (q * x)))
    have h := (hasDerivAt_arcsin h1.1.ne' h1.2.ne).comp x ((ha x).sin.const_mul k)
    have h2 : 0 < 1 - (k * sin (jacobiAm k (q * x))) ^ 2 :=
      sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (hlt _))
    have h3 := (sqrt_pos.2 h2).ne'
    refine h.congr_deriv ?_
    have h4 : √(1 - k ^ 2 * sin (jacobiAm k (q * x)) ^ 2) ≠ 0 := by rwa [← mul_pow]
    rw [← mul_pow]
    field_simp
  have hd2 : ∀ x, HasDerivAt (fun x => k * q * cos (jacobiAm k (q * x)))
      (-(q ^ 2 * sin (distortedProfile k q x) * cos (distortedProfile k q x))) x := by
    intro x
    have h1 := abs_lt.1 (hlt (jacobiAm k (q * x)))
    refine ((ha x).cos.const_mul (k * q)).congr_deriv ?_
    rw [distortedProfile, sin_arcsin h1.1.le h1.2.le, cos_arcsin, mul_pow]
    ring
  have hder : deriv (distortedProfile k q) = fun x => k * q * cos (jacobiAm k (q * x)) :=
    funext fun x => (hd1 x).deriv
  have hθ' : deriv (fun s => 2 * distortedProfile k q s)
      = fun x => 2 * (k * q * cos (jacobiAm k (q * x))) :=
    funext fun x => ((hd1 x).const_mul 2).deriv
  have h0 : jacobiAm k 0 = 0 := by
    simpa [ellipticF_zero] using jacobiAm_ellipticF hk 0
  have hL' : jacobiAm k (q * L) = π / 2 := by rw [← hM, ← hkM, jacobiAm_ellipticF hk]
  have hc : ContDiff ℝ 2 (distortedProfile k q) := by
    have h1 : ContDiff ℝ 1 (deriv (distortedProfile k q)) := by
      rw [hder]
      refine contDiff_one_iff_deriv.2 ⟨fun x => (hd2 x).differentiableAt, ?_⟩
      rw [funext fun x => (hd2 x).deriv]
      have hφ : Continuous (distortedProfile k q) :=
        continuous_iff_continuousAt.2 fun x => (hd1 x).continuousAt
      fun_prop
    exact (contDiff_succ_iff_deriv (n := 1)).2
      ⟨fun x => (hd1 x).differentiableAt, by simp, h1⟩
  refine ⟨fun s => 2 * distortedProfile k q s, contDiff_const.mul hc, ?_, ?_, fun s => ?_,
    fun s hs => ?_⟩
  · simp [distortedProfile, h0]
  · rw [hθ']
    simp [hL']
  · rw [hθ']
    have h := (((hd2 s).const_mul 2).deriv)
    rw [h, sin_two_mul, hq2]
    field_simp
    ring
  · have h1 := strictMono_jacobiAm hk (mul_pos hq0 hs.1)
    have h2 := (strictMono_jacobiAm hk).monotone (mul_le_mul_of_nonneg_left hs.2 hq0.le)
    rw [h0] at h1
    rw [hL'] at h2
    refine mul_pos two_pos (arcsin_pos.2 (mul_pos hk0 (sin_pos_of_pos_of_lt_pi h1 ?_)))
    linarith [pi_pos]

end PhysicsMath.Elasticity.Rods

module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.MasterEquation

/-!
# Relaxation modes of a Markov process

A relaxation mode of the constant rates `r` is a complex vector `v ≠ 0` such that `e^{λt} v` solves
the master equation. Its real part is a real solution that relaxes with the rate `λ_R = -Re λ` and
oscillates with the angular frequency `λ_I = |Im λ|`. The correlations of the process decay with
the slowest mode at long times, so the number `𝒩 = λ_I / (2π λ_R)` of periods in one relaxation
time measures how long the process keeps the time.

## Physical assumptions
The system is a Markov jump process, described by the master equation of `Postulates.lean`.

## Main definitions
- `IsRelaxationMode r lam v`, `IsSlowestMode r lam v`
- `coherentPeriods lam`: the number `𝒩` of coherent periods

## Main results
- `IsRelaxationMode.solvesMasterEquation`: the real part of `c e^{λt} v` solves the master equation
- `isRelaxationMode_of_solves`: the converse
- `IsRelaxationMode.conj`, `IsSlowestMode.conj`
- `IsRelaxationMode.sum_eq_zero`: a mode with `λ ≠ 0` carries no probability

## References
- A. C. Barato, U. Seifert, *Coherence of biochemical oscillations is bounded by driving force and
  network topology*, Phys. Rev. E **95**, 062409 (2017)
-/

@[expose] public section

open Complex Finset
open scoped ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ι → ℝ} {lam : ℂ} {v : ι → ℂ}

/-- A **relaxation mode** with the exponent `λ`: the real and the imaginary part of `v ≠ 0` satisfy
`K (Re v) = Re (λ v)` and `K (Im v) = Im (λ v)`, where `K` is the right-hand side of the master
equation. Equivalently, `e^{λt} v` solves the master equation
(`IsRelaxationMode.solvesMasterEquation`, `isRelaxationMode_of_solves`). -/
structure IsRelaxationMode (r : ι → ι → ℝ) (lam : ℂ) (v : ι → ℂ) : Prop where
  ne_zero : v ≠ 0
  masterRHS_re : ∀ i, masterRHS r (fun k => (v k).re) i = (lam * v i).re
  masterRHS_im : ∀ i, masterRHS r (fun k => (v k).im) i = (lam * v i).im

/-- A **slowest mode**: no other mode with a nonzero exponent decays more slowly. -/
structure IsSlowestMode (r : ι → ι → ℝ) (lam : ℂ) (v : ι → ℂ) : Prop
    extends IsRelaxationMode r lam v where
  exponent_ne_zero : lam ≠ 0
  re_le : ∀ (mu : ℂ) (x : ι → ℂ), mu ≠ 0 → IsRelaxationMode r mu x → mu.re ≤ lam.re

/-- The **number of coherent periods** `𝒩 = λ_I / (2π λ_R)`: how often the mode oscillates in its
relaxation time. -/
noncomputable def coherentPeriods (lam : ℂ) : ℝ := |lam.im| / (2 * Real.pi * -lam.re)

/-- The master equation acts on `Re (c v)` as on the two real parts of `v`. -/
theorem masterRHS_re_mul (r : ι → ι → ℝ) (c : ℂ) (v : ι → ℂ) (i : ι) :
    masterRHS r (fun k => (c * v k).re) i
      = c.re * masterRHS r (fun k => (v k).re) i - c.im * masterRHS r (fun k => (v k).im) i := by
  simp only [masterRHS, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [flux, mul_re]
  split_ifs <;> ring

/-- The derivative of the real part of `c e^{λt}`. -/
private theorem hasDerivAt_re_exp (c lam : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (c * exp (lam * t)).re) (c * exp (lam * t) * lam).re t := by
  have h1 : HasDerivAt (fun z : ℂ => c * exp (lam * z)) (c * (exp (lam * t) * (lam * 1))) t :=
    (((hasDerivAt_id (t : ℂ)).const_mul lam).cexp).const_mul c
  refine h1.real_of_complex.congr_deriv ?_
  rw [mul_one, mul_assoc]

/-- **A mode is a solution of the master equation**: for every complex number `c` the real part of
`c e^{λt} v` solves it at all times. -/
theorem IsRelaxationMode.solvesMasterEquation (h : IsRelaxationMode r lam v) (c : ℂ) (s : Set ℝ) :
    SolvesMasterEquation (fun _ => r) (fun t i => (c * exp (lam * t) * v i).re) s :=
  fun t _ i => by
    rw [masterRHS_re_mul, h.masterRHS_re, h.masterRHS_im]
    have h1 := hasDerivAt_re_exp (c * v i) lam t
    have h2 : (fun t : ℝ => (c * v i * exp (lam * t)).re)
        = fun t : ℝ => (c * exp (lam * t) * v i).re := by
      funext t
      congr 1
      ring
    rw [h2] at h1
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    rw [← mul_re]
    congr 1
    ring

/-- **Conversely**, if the real part of `c e^{λt} v` solves the master equation for every complex
number `c`, then `v` is a mode. -/
theorem isRelaxationMode_of_solves (hv : v ≠ 0)
    (h : ∀ c : ℂ, SolvesMasterEquation (fun _ => r)
      (fun t i => (c * exp (lam * t) * v i).re) Set.univ) : IsRelaxationMode r lam v := by
  have key : ∀ (c : ℂ) (i : ι), masterRHS r (fun k => (c * v k).re) i = (c * v i * lam).re :=
    fun c i => by
      have h1 := hasDerivWithinAt_univ.1 (h c 0 (Set.mem_univ 0) i)
      have h2 := hasDerivAt_re_exp (c * v i) lam 0
      have h3 : (fun t : ℝ => (c * v i * exp (lam * t)).re)
          = fun t : ℝ => (c * exp (lam * t) * v i).re := by
        funext t
        congr 1
        ring
      rw [h3] at h2
      have h4 := h1.unique h2
      simpa only [ofReal_zero, mul_zero, exp_zero, mul_one] using h4
  refine ⟨hv, fun i => ?_, fun i => ?_⟩
  · have := key 1 i
    simpa only [one_mul, mul_comm lam] using this
  · have h1 := key (-I) i
    have e1 : ∀ z : ℂ, (-I * z).re = z.im := fun z => by simp
    have e2 : (-I * v i * lam).re = (lam * v i).im := by
      rw [mul_assoc, e1, mul_comm]
    rw [e2] at h1
    simpa only [e1] using h1

/-- The conjugate of a mode is a mode with the conjugate exponent. -/
theorem IsRelaxationMode.conj (h : IsRelaxationMode r lam v) :
    IsRelaxationMode r (conj lam) fun i => conj (v i) := by
  refine ⟨fun h0 => h.ne_zero (funext fun i => ?_), fun i => ?_, fun i => ?_⟩
  · simpa using congrFun h0 i
  · simp only [conj_re, ← map_mul]
    exact h.masterRHS_re i
  · have h1 := masterRHS_re_mul r I v i
    have e1 : ∀ z : ℂ, (I * z).re = -z.im := fun z => by simp
    simp only [e1, I_re, I_im, zero_mul, one_mul, zero_sub] at h1
    simp only [conj_im, ← map_mul, h1, h.masterRHS_im i]

theorem IsSlowestMode.conj (h : IsSlowestMode r lam v) :
    IsSlowestMode r (conj lam) fun i => conj (v i) where
  toIsRelaxationMode := h.toIsRelaxationMode.conj
  exponent_ne_zero := (map_ne_zero _).2 h.exponent_ne_zero
  re_le mu x h1 h2 := by
    rw [conj_re]
    exact h.re_le mu x h1 h2

/-- **A mode with a nonzero exponent carries no probability**: its components add up to zero. -/
theorem IsRelaxationMode.sum_eq_zero (h : IsRelaxationMode r lam v) (h0 : lam ≠ 0) :
    ∑ i, v i = 0 := by
  have h1 : lam * ∑ i, v i = 0 := by
    rw [mul_sum]
    apply Complex.ext
    · rw [re_sum, sum_congr rfl fun i _ => (h.masterRHS_re i).symm, sum_masterRHS, zero_re]
    · rw [im_sum, sum_congr rfl fun i _ => (h.masterRHS_im i).symm, sum_masterRHS, zero_im]
  exact (mul_eq_zero.1 h1).resolve_left h0

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations

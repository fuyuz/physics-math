module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.Mathematics.BesselZero
public import PhysicsMath.Mathematics.BilateralShift
public import PhysicsMath.QuantumMechanics.DrivenSystems.Floquet

/-!
# Dynamical localization

A particle hops on the chain `ℤ` while an oscillating electric field acts on it. In the gauge in
which the field enters as a phase of the hopping,

`H t = -τ (e^{iK sin ωt} S + e^{-iK sin ωt} S†)`,

with the shift `S`. All `H t` commute, so the propagator is the exponential of the time integral.
After whole periods the particle has moved as in a static chain with the hopping `τ J₀(K)`, where
`J₀` is Bessel's integral. At a zero of `J₀` the particle returns exactly to where it was after
each period, however strong the hopping is. The mean square displacement of a particle that starts
at one site is bounded in time exactly at these zeros and grows like `t²` otherwise.

## Physical assumptions
The von Neumann equation with a time-dependent Hamiltonian; its propagator solves
`iħ U' = H t U`, `U 0 = 1`.

## Inputs
The tight-binding chain with an oscillating field. `Gauge.lean` relates the phase of the hopping to
the potential `∝ n cos ωt` of the field.

## Main definitions
- `chainHamiltonian τ θ`: the hopping with the phase `θ`
- `drivenChain τ K ω`
- `phaseIntegral K ω t`: `∫₀ᵗ e^{iK sin ωs} ds`
- `meanSquareDisplacement ħ τ K ω t`

## Main results
- `propagator_drivenChain`: the propagator
- `propagator_drivenChain_periods`: after `n` periods it is that of the hopping `τ J₀(K)`
- `dynamical_localization`, `exists_perfect_localization`
- `hasSum_meanSquareDisplacement`, `meanSquareDisplacement_eq`,
  `tendsto_meanSquareDisplacement_div_sq`,
  `meanSquareDisplacement_bounded_iff`

## Not covered
More than one particle, interactions, disorder, higher dimensions, a constant field in addition.

## References
- D. H. Dunlap, V. M. Kenkre, *Dynamic localization of a charged particle moving under the
  influence of an electric field*, Phys. Rev. B **34**, 3625 (1986)
-/

@[expose] public section

open NormedSpace intervalIntegral Filter
open scoped Topology ComplexConjugate Nat

namespace PhysicsMath.QuantumMechanics.DrivenSystems

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.Mathematics

/-- **The hopping with the phase `θ`**: `-τ (e^{iθ} S + e^{-iθ} S†)`. -/
noncomputable def chainHamiltonian (τ θ : ℝ) : Observable SeqSpace :=
  ⟨(-(τ : ℂ)) • (Complex.exp (Complex.I * θ) • shiftOp
      + Complex.exp (-(Complex.I * θ)) • star shiftOp), by
    rw [selfAdjoint.mem_iff, star_smul, star_add, star_smul, star_smul, star_star]
    simp only [Complex.star_def, map_neg, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, neg_mul, neg_neg]
    rw [add_comm]⟩

/-- **The chain in an oscillating field**, with the phase `K sin ωt` of the hopping. -/
noncomputable def drivenChain (τ K ω : ℝ) : ℝ → Observable SeqSpace :=
  fun t => chainHamiltonian τ (K * Real.sin (ω * t))

/-- The Hamiltonian is continuous in time. -/
theorem continuous_drivenChain (τ K ω : ℝ) :
    Continuous fun t => (drivenChain τ K ω t : SeqSpace →L[ℂ] SeqSpace) := by
  change Continuous fun t => (-(τ : ℂ)) •
    (Complex.exp (Complex.I * (K * Real.sin (ω * t) : ℝ)) • shiftOp
      + Complex.exp (-(Complex.I * (K * Real.sin (ω * t) : ℝ))) • star shiftOp)
  fun_prop

/-- The phase integral `∫₀ᵗ e^{iK sin ωs} ds`. -/
noncomputable def phaseIntegral (K ω t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * (K * Real.sin (ω * s) : ℝ))

private theorem continuous_phase (K ω : ℝ) :
    Continuous fun s : ℝ => Complex.exp (Complex.I * (K * Real.sin (ω * s) : ℝ)) := by
  fun_prop

/-- The exponent `z S - z̄ S†` of the propagator. -/
private noncomputable def chainExponent (z : ℂ) : SeqSpace →L[ℂ] SeqSpace :=
  z • shiftOp + (-conj z) • star shiftOp

private theorem commute_shift : Commute shiftOp (star shiftOp) := by
  rw [commute_iff_eq, shiftOp_mul_star, star_shiftOp_mul]

private theorem star_chainExponent (z : ℂ) : star (chainExponent z) = -chainExponent z := by
  rw [chainExponent, star_add, star_smul, star_smul, star_star, star_neg, Complex.star_def,
    Complex.conj_conj]
  module

private theorem exp_chainExponent_mem_unitary (z : ℂ) :
    exp (chainExponent z) ∈ unitary (SeqSpace →L[ℂ] SeqSpace) := by
  let +nondep : NormedAlgebra ℚ (SeqSpace →L[ℂ] SeqSpace) :=
    .restrictScalars ℚ ℂ (SeqSpace →L[ℂ] SeqSpace)
  exact exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.2 (star_chainExponent z))

/-- **The propagator of the driven chain**: `exp (z S - z̄ S†)` with
`z = (iτ/ħ) ∫₀ᵗ e^{iK sin ωs} ds`. -/
theorem propagator_drivenChain (ħ τ K ω t : ℝ) :
    propagator ħ (drivenChain τ K ω) t
      = exp ((Complex.I * τ / ħ * phaseIntegral K ω t) • shiftOp
        + (-conj (Complex.I * τ / ħ * phaseIntegral K ω t)) • star shiftOp) := by
  let +nondep : NormedAlgebra ℚ (SeqSpace →L[ℂ] SeqSpace) :=
    .restrictScalars ℚ ℂ (SeqSpace →L[ℂ] SeqSpace)
  set z : ℝ → ℂ := fun t => Complex.I * τ / ħ * phaseIntegral K ω t with hz
  set w : ℝ → ℂ := fun t => -conj (z t) with hw
  change _ = exp (chainExponent (z t))
  have hsplit : ∀ s, exp (chainExponent (z s))
      = exp (z s • shiftOp) * exp (w s • star shiftOp) := fun s =>
    exp_add_of_commute ((commute_shift.smul_left _).smul_right _)
  refine (congrFun (eq_propagator (continuous_drivenChain τ K ω)
    (Y := fun t => exp (chainExponent (z t))) ?_ fun s => ?_) t).symm
  · have h0 : z 0 = 0 := by simp [hz, phaseIntegral]
    simp [h0, chainExponent]
  set p : ℂ := Complex.exp (Complex.I * (K * Real.sin (ω * s) : ℝ)) with hp
  have hdz : HasDerivAt z (Complex.I * τ / ħ * p) s :=
    ((continuous_phase K ω).integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul _
  have hpc : conj p = Complex.exp (-(Complex.I * (K * Real.sin (ω * s) : ℝ))) := by
    rw [hp, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hdw : HasDerivAt w (Complex.I * τ / ħ * conj p) s := by
    refine hdz.star.neg.congr_deriv ?_
    rw [Complex.star_def, map_mul, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal]
    ring
  have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) shiftOp (z s)).scomp s hdz
  have h2 := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) (star shiftOp) (w s)).scomp s hdw
  have e : (fun t => exp (chainExponent (z t)))
      = fun t => exp (z t • shiftOp) * exp (w t • star shiftOp) := funext hsplit
  rw [e]
  refine (h1.mul h2).congr_deriv ?_
  have hc : Commute (exp (z s • shiftOp)) (star shiftOp) :=
    (commute_shift.smul_left _).exp_left
  have hg : generator ħ (drivenChain τ K ω) s
      = (Complex.I * τ / ħ * p) • shiftOp + (Complex.I * τ / ħ * conj p) • star shiftOp := by
    change (-(Complex.I / ħ)) • ((-(τ : ℂ)) • (p • shiftOp
      + Complex.exp (-(Complex.I * (K * Real.sin (ω * s) : ℝ))) • star shiftOp)) = _
    rw [← hpc]
    module
  simp only [hg, hsplit, Function.comp_apply, add_mul, smul_mul_assoc, mul_assoc]
  rw [mul_smul_comm, ← mul_assoc (exp (z s • shiftOp)) (star shiftOp), hc.eq, mul_assoc]

/-! ### Whole periods -/

/-- The phase integral over `n` periods is `nT J₀(K)`. -/
theorem phaseIntegral_periods (K : ℝ) {ω : ℝ} (hω : ω ≠ 0) (n : ℕ) :
    phaseIntegral K ω (n * (2 * Real.pi / ω))
      = (n * (2 * Real.pi / ω) * besselIntegral K : ℝ) := by
  set T := 2 * Real.pi / ω with hT
  have hωT : ω * T = 2 * Real.pi := by rw [hT]; field_simp
  have hper : Function.Periodic
      (fun s : ℝ => Complex.exp (Complex.I * (K * Real.sin (ω * s) : ℝ))) T := fun s => by
    simp only [mul_add, hωT, Real.sin_add_two_pi]
  have h1 : (∫ s in (0 : ℝ)..T, Complex.exp (Complex.I * (K * Real.sin (ω * s) : ℝ)))
      = (T * besselIntegral K : ℝ) := by
    rw [intervalIntegral.integral_comp_mul_left
      (fun θ => Complex.exp (Complex.I * (K * Real.sin θ : ℝ))) hω, mul_zero, hωT,
      integral_exp_I_mul_sin, Complex.real_smul, ← Complex.ofReal_mul, hT]
    congr 1
    ring
  have h2 := hper.intervalIntegral_add_zsmul_eq n 0
    (fun _ _ => (continuous_phase K ω).intervalIntegrable _ _)
  simp only [zero_add, natCast_zsmul, nsmul_eq_mul] at h2
  rw [phaseIntegral, h2, h1]
  push_cast
  ring

/-- **After whole periods the driven chain has evolved like a static chain with the hopping
`τ J₀(K)`.** -/
theorem propagator_drivenChain_periods (ħ τ K : ℝ) {ω : ℝ} (hω : ω ≠ 0) (n : ℕ) :
    propagator ħ (drivenChain τ K ω) (n * (2 * Real.pi / ω))
      = propagator ħ (fun _ => chainHamiltonian (τ * besselIntegral K) 0)
          (n * (2 * Real.pi / ω)) := by
  have e : (fun _ : ℝ => chainHamiltonian (τ * besselIntegral K) 0)
      = drivenChain (τ * besselIntegral K) 0 ω := by
    funext s
    rw [drivenChain, zero_mul]
  have h0 : phaseIntegral 0 ω (n * (2 * Real.pi / ω)) = (n * (2 * Real.pi / ω) : ℝ) := by
    rw [phaseIntegral_periods 0 hω, besselIntegral_zero, mul_one]
  rw [e, propagator_drivenChain, propagator_drivenChain, phaseIntegral_periods K hω, h0]
  have h : Complex.I * τ / ħ * ((n * (2 * Real.pi / ω) * besselIntegral K : ℝ) : ℂ)
      = Complex.I * (τ * besselIntegral K : ℝ) / ħ * ((n * (2 * Real.pi / ω) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h]

/-- **Dynamical localization**: at a zero of `J₀` the particle returns to its initial state after
every period, `U (nT) = 1`. -/
theorem dynamical_localization (ħ τ : ℝ) {K ω : ℝ} (hω : ω ≠ 0) (hK : besselIntegral K = 0)
    (n : ℕ) : propagator ħ (drivenChain τ K ω) (n * (2 * Real.pi / ω)) = 1 := by
  rw [propagator_drivenChain, phaseIntegral_periods K hω, hK]
  simp

/-- There is a strength of the field, with `2 < K < 3`, at which every state returns after every
period, for every hopping and every frequency. -/
theorem exists_perfect_localization :
    ∃ K ∈ Set.Ioo (2 : ℝ) 3, ∀ (ħ τ ω : ℝ), ω ≠ 0 → ∀ n : ℕ,
      propagator ħ (drivenChain τ K ω) (n * (2 * Real.pi / ω)) = 1 := by
  obtain ⟨K, hK, h0⟩ := exists_besselIntegral_eq_zero
  exact ⟨K, hK, fun ħ τ ω hω n => dynamical_localization ħ τ hω h0 n⟩

/-! ### The mean square displacement -/

/-- The position `n` passes through `exp X` with the commutator `Y`: for the particle at the site
`0`, `n (exp X δ₀) n = (exp X (Y δ₀)) n` with `X = z S + w S†`, `Y = z S - w S†`. -/
private theorem coe_mul_exp_apply_single (z w : ℂ) (n : ℤ) :
    (n : ℂ) * exp (z • shiftOp + w • star shiftOp) (lp.single 2 0 1) n
      = exp (z • shiftOp + w • star shiftOp)
          ((z • shiftOp - w • star shiftOp) (lp.single 2 0 1)) n := by
  set X := z • shiftOp + w • star shiftOp with hX
  set Y := z • shiftOp - w • star shiftOp with hY
  set δ : SeqSpace := lp.single 2 0 1 with hδ
  have hXY : Commute Y X := by
    have h : Commute shiftOp (star shiftOp) := commute_shift
    rw [hX, hY]
    refine Commute.sub_left ?_ ?_
    · exact ((Commute.refl _).smul_left z |>.smul_right z).add_right
        ((h.smul_left z).smul_right w)
    · exact ((h.symm.smul_left w).smul_right z).add_right
        ((Commute.refl _).smul_left w |>.smul_right w)
  have happly : ∀ (v : SeqSpace) (m : ℤ),
      X v m = z * v (m - 1) + w * v (m + 1) ∧ Y v m = z * v (m - 1) - w * v (m + 1) := by
    intro v m
    constructor <;>
    · simp only [hX, hY, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
        shiftOp_apply, star_shiftOp_apply]
  have hsucc : ∀ (k : ℕ) (v : SeqSpace), (X ^ (k + 1)) v = X ((X ^ k) v) := fun k v => by
    rw [pow_succ', mul_apply_eq_comp]
  have hpow : ∀ (k : ℕ) (m : ℤ),
      (m : ℂ) * (X ^ k) δ m = (k : ℂ) * (X ^ (k - 1)) (Y δ) m := by
    intro k
    induction k with
    | zero =>
      intro m
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · simp [hδ, lp.single_apply_ne _ _ _ hm]
    | succ k ih =>
      intro m
      have h1 : Y ((X ^ k) δ) = (X ^ k) (Y δ) := by
        rw [← mul_apply_eq_comp, (hXY.pow_right k).eq, mul_apply_eq_comp]
      have h2 : (k : ℂ) * X ((X ^ (k - 1)) (Y δ)) m = (k : ℂ) * (X ^ k) (Y δ) m := by
        rcases k with _ | k
        · simp
        · rw [Nat.add_sub_cancel, ← hsucc]
      rw [Nat.add_sub_cancel, Nat.cast_succ, add_one_mul, ← h2]
      rw [← h1]
      rw [hsucc, (happly _ m).1, (happly _ m).2, (happly _ m).1]
      have e1 := ih (m - 1)
      have e2 := ih (m + 1)
      push_cast at e1 e2
      linear_combination z * e1 + w * e2
  have hsum : ∀ v : SeqSpace, HasSum (fun k : ℕ => ((k ! : ℂ)⁻¹) * (X ^ k) v n) (exp X v n) := by
    intro v
    exact (exp_series_hasSum_exp' (𝕂 := ℂ) X).mapL
      ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n).comp (ContinuousLinearMap.apply ℂ SeqSpace v))
  have h1 := (hsum δ).mul_left (n : ℂ)
  have h2 : HasSum (fun k : ℕ => (n : ℂ) * (((k + 1) ! : ℂ)⁻¹ * (X ^ (k + 1)) δ n))
      (exp X (Y δ) n) := by
    refine (hsum (Y δ)).congr_fun fun k => ?_
    have h3 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
    rw [mul_left_comm, hpow, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp
  have h3 := (hasSum_nat_add_iff (f := fun k : ℕ => (n : ℂ) * ((k ! : ℂ)⁻¹ * (X ^ k) δ n)) 1).1 h2
  have h4 : (n : ℂ) * (((0 ! : ℕ) : ℂ)⁻¹ * (X ^ 0) δ n) = 0 := by
    rw [mul_left_comm, hpow, Nat.cast_zero, zero_mul, mul_zero]
  rw [Finset.sum_range_one, h4, add_zero] at h3
  exact h1.unique h3

/-- **The mean square displacement** of a particle that starts at the site `0` is
`2 |τ ∫₀ᵗ e^{iK sin ωs} ds|² / ħ²`. -/
theorem hasSum_meanSquareDisplacement (ħ τ K ω t : ℝ) :
    HasSum (fun n : ℤ => (n : ℝ) ^ 2
        * ‖propagator ħ (drivenChain τ K ω) t (lp.single 2 0 1) n‖ ^ 2)
      (2 * ‖(τ : ℂ) * phaseIntegral K ω t‖ ^ 2 / ħ ^ 2) := by
  set z : ℂ := Complex.I * τ / ħ * phaseIntegral K ω t with hz
  set v : SeqSpace := (z • shiftOp - (-conj z) • star shiftOp) (lp.single 2 0 1) with hv
  set U := exp (chainExponent z) with hU
  have h2 : 0 < (2 : ENNReal).toReal := by norm_num
  have h := lp.hasSum_norm h2 (U v)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  have hnorm : ‖U v‖ ^ 2 = 2 * ‖z‖ ^ 2 := by
    have hUu : ‖U v‖ = ‖v‖ :=
      ContinuousLinearMap.norm_map_of_mem_unitary (exp_chainExponent_mem_unitary z) v
    have he : v = lp.single 2 1 z + lp.single 2 (-1) (conj z) := by
      rw [hv, _root_.sub_apply, _root_.smul_apply, _root_.smul_apply, shiftOp_single,
        star_shiftOp_single, neg_smul, sub_neg_eq_add, ← lp.single_smul, ← lp.single_smul,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, zero_add, zero_sub]
    have horth : inner ℂ (lp.single (E := fun _ : ℤ => ℂ) 2 1 z)
        (lp.single 2 (-1) (conj z)) = 0 := by
      rw [lp.inner_single_left, lp.single_apply_ne _ _ _ (by decide), inner_zero_right]
    rw [hUu, he, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
      lp.norm_single (by norm_num), lp.norm_single (by norm_num), Complex.norm_conj]
    ring
  have hval : 2 * ‖z‖ ^ 2 = 2 * ‖(τ : ℂ) * phaseIntegral K ω t‖ ^ 2 / ħ ^ 2 := by
    rw [hz, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real ħ, Real.norm_eq_abs, mul_pow, mul_pow, div_pow, sq_abs]
    ring
  rw [← hval, ← hnorm]
  refine h.congr_fun fun n => ?_
  have hn := coe_mul_exp_apply_single z (-conj z) n
  have hUt : propagator ħ (drivenChain τ K ω) t = U := propagator_drivenChain ħ τ K ω t
  rw [hUt]
  change _ = ‖exp (z • shiftOp + (-conj z) • star shiftOp) v n‖ ^ 2
  rw [← hn, norm_mul, mul_pow, Complex.norm_intCast, sq_abs]
  rfl

/-- **The mean square displacement** `∑ n² |⟨n|U t|0⟩|²` of a particle that starts at the site
`0`. The series converges, see `hasSum_meanSquareDisplacement`. -/
noncomputable def meanSquareDisplacement (ħ τ K ω t : ℝ) : ℝ :=
  ∑' n : ℤ, (n : ℝ) ^ 2 * ‖propagator ħ (drivenChain τ K ω) t (lp.single 2 0 1) n‖ ^ 2

/-- The mean square displacement is `2 |τ ∫₀ᵗ e^{iK sin ωs} ds|² / ħ²`. -/
theorem meanSquareDisplacement_eq (ħ τ K ω t : ℝ) :
    meanSquareDisplacement ħ τ K ω t = 2 * ‖(τ : ℂ) * phaseIntegral K ω t‖ ^ 2 / ħ ^ 2 :=
  (hasSum_meanSquareDisplacement ħ τ K ω t).tsum_eq

/-- The phase integral is `J₀(K) t` plus a bounded function. -/
theorem exists_norm_phaseIntegral_sub_le (K : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    ∃ M, ∀ t, ‖phaseIntegral K ω t - (besselIntegral K * t : ℝ)‖ ≤ M := by
  set T := 2 * Real.pi / ω with hT
  have hT0 : T ≠ 0 := div_ne_zero Real.two_pi_pos.ne' hω
  have hωT : ω * T = 2 * Real.pi := by rw [hT]; field_simp
  set f : ℝ → ℂ := fun t => phaseIntegral K ω t - (besselIntegral K * t : ℝ) with hf
  have hfc : Continuous f :=
    (continuous_primitive (fun _ _ => (continuous_phase K ω).intervalIntegrable _ _) 0).sub
      (by fun_prop)
  have hfp : Function.Periodic f T := fun t => by
    have hper : Function.Periodic
        (fun s : ℝ => Complex.exp (Complex.I * (K * Real.sin (ω * s) : ℝ))) T := fun s => by
      simp only [mul_add, hωT, Real.sin_add_two_pi]
    have h1 : phaseIntegral K ω T = (T * besselIntegral K : ℝ) := by
      have := phaseIntegral_periods K hω 1
      rwa [Nat.cast_one, one_mul, ← hT] at this
    have h2 : phaseIntegral K ω (t + T) = phaseIntegral K ω t + phaseIntegral K ω T := by
      have h := hper.intervalIntegral_add_eq_add 0 t
        (fun _ _ => (continuous_phase K ω).intervalIntegrable _ _)
      rwa [zero_add] at h
    simp only [hf]
    rw [h2, h1]
    push_cast
    ring
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (hfp.isBounded_of_continuous hT0 hfc)
  exact ⟨M, fun t => hM _ ⟨t, rfl⟩⟩

/-- **Ballistic spreading**: the mean square displacement divided by `t²` tends to
`2 (τ J₀(K) / ħ)²`. -/
theorem tendsto_meanSquareDisplacement_div_sq (ħ τ K : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    Tendsto (fun t => meanSquareDisplacement ħ τ K ω t / t ^ 2) atTop
      (𝓝 (2 * (τ * besselIntegral K / ħ) ^ 2)) := by
  simp only [meanSquareDisplacement_eq]
  obtain ⟨M, hM⟩ := exists_norm_phaseIntegral_sub_le K hω
  have h1 : Tendsto (fun t : ℝ => phaseIntegral K ω t / (t : ℂ)) atTop
      (𝓝 (besselIntegral K : ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ => M / t) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    have e : phaseIntegral K ω t / (t : ℂ) - besselIntegral K
        = (phaseIntegral K ω t - (besselIntegral K * t : ℝ)) / t := by
      push_cast
      field_simp
    rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact div_le_div_of_nonneg_right (hM t) ht.le
  have h2 := (((h1.norm.const_mul ‖(τ : ℂ)‖).pow 2).const_mul 2).div_const (ħ ^ 2)
  have e : 2 * (‖(τ : ℂ)‖ * ‖(besselIntegral K : ℂ)‖) ^ 2 / ħ ^ 2
      = 2 * (τ * besselIntegral K / ħ) ^ 2 := by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      sq_abs, sq_abs]
    ring
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [norm_div, Complex.norm_real t, Real.norm_of_nonneg ht.le, norm_mul]
  ring

/-- **The particle stays localized exactly at the zeros of `J₀`**: the mean square displacement
is bounded in time if and only if `J₀(K) = 0`. -/
theorem meanSquareDisplacement_bounded_iff {ħ τ : ℝ} (hħ : ħ ≠ 0) (hτ : τ ≠ 0) (K : ℝ)
    {ω : ℝ} (hω : ω ≠ 0) :
    (∃ C, ∀ t, meanSquareDisplacement ħ τ K ω t ≤ C) ↔ besselIntegral K = 0 := by
  have hlim := tendsto_meanSquareDisplacement_div_sq ħ τ K hω
  simp only [meanSquareDisplacement_eq] at hlim ⊢
  constructor
  · rintro ⟨C, hC⟩
    have h0 : Tendsto (fun t => 2 * ‖(τ : ℂ) * phaseIntegral K ω t‖ ^ 2 / ħ ^ 2 / t ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun t => by positivity) (fun t => ?_)
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero) :
          Tendsto (fun t : ℝ => C / t ^ 2) atTop (𝓝 0))
      exact div_le_div_of_nonneg_right (hC t) (sq_nonneg t)
    simpa [hħ, hτ] using tendsto_nhds_unique hlim h0
  · intro hK
    obtain ⟨M, hM⟩ := exists_norm_phaseIntegral_sub_le K hω
    refine ⟨2 * (‖(τ : ℂ)‖ * M) ^ 2 / ħ ^ 2, fun t => ?_⟩
    have h := hM t
    rw [hK, zero_mul, Complex.ofReal_zero, sub_zero] at h
    rw [norm_mul]
    gcongr

end PhysicsMath.QuantumMechanics.DrivenSystems

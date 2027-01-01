module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import PhysicsMath.CondensedMatter.ElectronPhonon.FranckCondon
public import PhysicsMath.Mathematics.GammaThresholdSum

/-!
# Bethe's formula for an electron bound in an oscillator

A fast heavy particle with the speed `v` passes atoms whose electron (mass `m`) is bound in an
isotropic oscillator of frequency `ω`, in its ground state. The particle transfers the momentum
`ħq` to the electron, and the oscillator is excited by `n` quanta. The momentum is taken along one
axis, so that only this axis is excited, with the probability `e^{-Q} Qⁿ/n!`, `Q = ħq²/(2mω)`.
On the average the electron gets the energy `ħ²q²/2m` of a free electron (**Bethe's sum rule**).
The stopping power, the energy lost per length to `N` electrons per volume, is

`S(v) = (4πNκ²/(mv²)) (log(2mv²/(ħω)) + o(1))` for `v → ∞`,

with no further constant: the mean excitation energy of the oscillator is `ħω`.

## Physical input
Born's approximation, which is not derived here: the cross-section for the excitation of `n` quanta
with a momentum transfer in `dq` is `(8πκ²/(ħ²v²)) |⟨n|e^{iqx}|0⟩|² dq/q³`, and the smallest
momentum transfer of a heavy particle is `q = nω/v`. Here `κ = |q qₑ|/4π` is the strength of the
Coulomb force. The electron is not relativistic. No postulate is added.

## Remark: Bohr and Bloch
Bohr's classical theory (`Bohr.lean` for distant and `CloseCollisions.lean` for close collisions,
joined at a distance in between, for `v ≪ 1`) has the logarithm `log(2e^{-γ_E} mv³/(κω))`. It
agrees with `log(2mv²/(ħω))` exactly where `κ/(ħv) = e^{-γ_E} ≈ 0.56`; the passage from one to the
other is Bloch's correction, which is not treated here.

## Main definitions
- `kickedGroundState o q`: `e^{iqx} φ₀`
- `excitationProbability o q n`: `|⟨n|e^{iqx}|0⟩|²`
- `bornCrossSection`, `bornStoppingPower`

## Main results
- `excitationProbability_eq`: Poisson's distribution
- `hasSum_excitation_energy`: **Bethe's sum rule**
- `bornStoppingPower_eq`: the stopping power as a series, which converges
- `tendsto_bornStoppingPower_sub_log`: **Bethe's formula with the constant**

## Not covered
The derivation of Born's approximation; real atoms, whose mean excitation energies come from
measurements; shell corrections; the density effect and other relativistic corrections; Barkas' and
Bloch's corrections; nuclear stopping; radiation.

## References
- H. Bethe, *Zur Theorie des Durchgangs schneller Korpuskularstrahlen durch Materie*, Ann. Phys.
  **397**, 325 (1930)
- M. Inokuti, *Inelastic collisions of fast charged particles with atoms and molecules – the Bethe
  theory revisited*, Rev. Mod. Phys. **43**, 297 (1971)
- P. Sigmund, U. Haagerup, *Bethe stopping theory for a harmonic oscillator and Bohr's oscillator
  model of atomic stopping*, Phys. Rev. A **34**, 892 (1986)
-/

@[expose] public section

open MeasureTheory Filter Real Set PhysicsMath.Mathematics
open PhysicsMath.QuantumMechanics.HarmonicOscillator PhysicsMath.Optics.QuantumOptics
open PhysicsMath.CondensedMatter.ElectronPhonon
open scoped Topology Nat InnerProductSpace

namespace PhysicsMath.AtomicPhysics.StoppingPower

variable (o : Oscillator) (q κ v N : ℝ)

/-- The state `e^{iqx} φ₀` of the electron just after it got the momentum `ħq`, as a coherent
state with the imaginary amplitude `iqℓ/√2`. -/
noncomputable def kickedGroundState : SchwartzMap ℝ ℂ :=
  coherentState o (Complex.I * (q * o.length / √2 : ℝ))

/-- The kicked ground state is `e^{iqx} φ₀`. -/
theorem kickedGroundState_apply (x : ℝ) :
    kickedGroundState o q x = Complex.exp (Complex.I * (q * x : ℝ)) * groundState o x := by
  have hl := ofReal_length_ne_zero o
  have hs : (√2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 zero_lt_two)
  have h0 : groundState o x = coherentState o 0 x := by
    have h := coherentState_displacement_apply o 0 x
    rw [sub_zero] at h
    rw [← h, displacement, zero_div, Complex.ofReal_zero]
  rw [h0, kickedGroundState, coherentState_apply, coherentState_apply]
  have e1 : (Complex.I * ((q * o.length / √2 : ℝ) : ℂ)).re = 0 := by
    rw [Complex.I_mul_re, Complex.ofReal_im, neg_zero]
  have e2 : (√2 : ℂ) * (Complex.I * ((q * o.length / √2 : ℝ) : ℂ)) / o.length
      = Complex.I * q := by
    push_cast
    field_simp
  simp only [e1, e2, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero,
    mul_one, zero_div, add_zero, Complex.zero_re]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- `Q = ħq²/(2mω)`: the energy `ħ²q²/2m` of a free electron in quanta `ħω`. -/
noncomputable def recoilQuanta : ℝ := o.hbar * q ^ 2 / (2 * o.mass * o.freq)

/-- The probability `|⟨n|e^{iqx}|0⟩|²` to find the oscillator in the level `n`. -/
noncomputable def excitationProbability (n : ℕ) : ℝ :=
  ‖⟪eigenbasis o n, toL2 (kickedGroundState o q)⟫_ℂ‖ ^ 2

/-- **The excitation probabilities are those of Poisson** with the mean `Q`. -/
theorem excitationProbability_eq (n : ℕ) :
    excitationProbability o q n
      = exp (-recoilQuanta o q) * recoilQuanta o q ^ n / n ! := by
  have h : ‖Complex.I * ((q * o.length / √2 : ℝ) : ℂ)‖ ^ 2 = recoilQuanta o q := by
    have h1 := o.mass_pos.ne'
    have h2 := o.freq_pos.ne'
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      mul_pow, sq_sqrt zero_le_two, o.length_sq, recoilQuanta]
    field_simp
  rw [excitationProbability, kickedGroundState, norm_sq_inner_eigenbasis_coherentState, h]

/-- **Bethe's sum rule**: on the average the bound electron gets the energy `ħ²q²/2m` of a free
electron. -/
theorem hasSum_excitation_energy :
    HasSum (fun n : ℕ => n * (o.hbar * o.freq) * excitationProbability o q n)
      (o.hbar ^ 2 * q ^ 2 / (2 * o.mass)) := by
  set Q := recoilQuanta o q with hQ
  have h := (hasSum_mul_pow_div_factorial Q).mul_left (exp (-Q) * (o.hbar * o.freq))
  have e : exp (-Q) * (o.hbar * o.freq) * (Q * exp Q) = o.hbar ^ 2 * q ^ 2 / (2 * o.mass) := by
    have h1 : exp (-Q) * exp Q = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have h2 : o.hbar * o.freq * Q = o.hbar ^ 2 * q ^ 2 / (2 * o.mass) := by
      have h3 := o.mass_pos.ne'
      have h4 := o.freq_pos.ne'
      rw [hQ, recoilQuanta]
      field_simp
    linear_combination (o.hbar * o.freq * Q) * h1 + h2
  rw [e] at h
  refine h.congr_fun fun n => ?_
  rw [excitationProbability_eq, ← hQ]
  ring

/-- **Born's approximation** (an input): the cross-section, per `dq`, for the excitation of `n`
quanta with the momentum transfer `ħq` by a particle of speed `v`. -/
noncomputable def bornCrossSection (n : ℕ) : ℝ :=
  8 * π * κ ^ 2 / (o.hbar ^ 2 * v ^ 2) * excitationProbability o q n / q ^ 3

/-- The stopping power of `N` electrons per volume: each excitation of `n` quanta takes the energy
`nħω`, and the momentum transfer is at least `ħnω/v`. The integrals and the series converge
(`integrableOn_bornCrossSection`, `summable_bornStoppingPower`). -/
noncomputable def bornStoppingPower : ℝ :=
  N * ∑' n : ℕ, n * (o.hbar * o.freq)
    * ∫ q in Ioi (n * o.freq / v), bornCrossSection o q κ v n

/-- `η = 2mv²/(ħω)`. -/
noncomputable def betheRatio : ℝ := 2 * o.mass * v ^ 2 / (o.hbar * o.freq)

variable {v}

private theorem integrableOn_and_integral_born (hv : 0 < v) (k : ℕ) :
    IntegrableOn (fun q => bornCrossSection o q κ v (k + 1))
        (Ioi ((k + 1 : ℕ) * o.freq / v)) ∧
      ((k + 1 : ℕ) : ℝ) * (o.hbar * o.freq)
          * ∫ q in Ioi ((k + 1 : ℕ) * o.freq / v), bornCrossSection o q κ v (k + 1)
        = 2 * π * κ ^ 2 / (o.mass * v ^ 2) * gammaThreshold (betheRatio o v) k := by
  have hm := o.mass_pos
  have hw := o.freq_pos
  have hh := o.hbar_pos
  set n := k + 1 with hn
  set a := o.hbar / (2 * o.mass * o.freq) with ha
  set q₀ := (n : ℝ) * o.freq / v with hq₀
  have ha0 : 0 < a := by positivity
  have hq0 : 0 < q₀ := by
    have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.succ_pos k)
    positivity
  have hstart : a * q₀ ^ 2 = ((k : ℝ) + 1) ^ 2 / betheRatio o v := by
    rw [ha, hq₀, betheRatio, hn]
    push_cast
    have := hm.ne'
    have := hw.ne'
    have := hh.ne'
    have := hv.ne'
    field_simp
  set f : ℝ → ℝ := fun q => a * q ^ 2 with hf
  set G : ℝ → ℝ := fun Q => exp (-Q) * Q ^ ((k : ℤ) - 1) with hG
  have hd : ∀ q ∈ Ioi q₀, HasDerivWithinAt f (2 * a * q) (Ioi q₀) q := fun q _ => by
    refine (((hasDerivAt_pow 2 q).const_mul a).congr_deriv ?_).hasDerivWithinAt
    push_cast
    ring
  have hmono : StrictMonoOn f (Ici q₀) := fun x hx y _ hxy =>
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy (hq0.le.trans hx) two_ne_zero) ha0
  have hinj : InjOn f (Ioi q₀) := (hmono.mono Ioi_subset_Ici_self).injOn
  have himg : f '' Ioi q₀ = Ioi (f q₀) := by
    refine Subset.antisymm ?_ fun Q (hQ : a * q₀ ^ 2 < Q) => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hmono self_mem_Ici (Ioi_subset_Ici_self hx) hx
    · have hQ0 : 0 < Q := (mul_pos ha0 (pow_pos hq0 2)).trans hQ
      refine ⟨√(Q / a), ?_, ?_⟩
      · rw [mem_Ioi, lt_sqrt hq0.le, lt_div_iff₀ ha0, mul_comm]
        exact hQ
      · simp only [hf]
        rw [sq_sqrt (div_pos hQ0 ha0).le, mul_div_cancel₀ _ ha0.ne']
  -- the integral over `Q` converges
  have hGi : IntegrableOn G (Ioi (f q₀)) := by
    have hf0 : 0 < f q₀ := mul_pos ha0 (pow_pos hq0 2)
    rcases k with _ | j
    · refine (integrableOn_exp_neg_div_Ioi hf0).congr_fun (fun Q _ => ?_) measurableSet_Ioi
      simp only [hG, Nat.cast_zero, zero_sub, zpow_neg_one, div_eq_mul_inv]
    · have h := (GammaIntegral_convergent (s := j + 1) (by positivity)).mono_set
        (Ioi_subset_Ioi hf0.le)
      refine h.congr_fun (fun Q _ => ?_) measurableSet_Ioi
      have e : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by omega
      simp only [hG, e, zpow_natCast, add_sub_cancel_right, rpow_natCast]
  set C := 8 * π * κ ^ 2 / (o.hbar ^ 2 * v ^ 2) / n ! * (a / 2) with hC
  have hpt : ∀ q ∈ Ioi q₀,
      bornCrossSection o q κ v n = C * (|2 * a * q| • G (f q)) := by
    intro q (hq : q₀ < q)
    have hq1 : 0 < q := hq0.trans hq
    have hQ : recoilQuanta o q = f q := by
      rw [recoilQuanta, hf, ha]
      ring
    have hf0 : f q ≠ 0 := (mul_pos ha0 (pow_pos hq1 2)).ne'
    have hpow : f q ^ n = f q ^ ((k : ℤ) - 1) * f q ^ 2 := by
      rw [← zpow_natCast, ← zpow_natCast (f q) 2, ← zpow_add₀ hf0]
      congr 1
      omega
    rw [bornCrossSection, excitationProbability_eq, hQ, hpow, abs_of_pos (by positivity),
      smul_eq_mul, hG, hC]
    simp only [hf]
    have := hq1.ne'
    field_simp
  have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj G
  rw [himg] at hiff
  have hint := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj G
  rw [himg] at hint
  refine ⟨IntegrableOn.congr_fun ((hiff.1 hGi).const_mul C) (fun q hq => (hpt q hq).symm)
    measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, ← hint, gammaThreshold,
    show f q₀ = ((k : ℝ) + 1) ^ 2 / betheRatio o v from hstart, hC, ha, hn, Nat.factorial_succ]
  have := hm.ne'
  have := hw.ne'
  have := hh.ne'
  have := hv.ne'
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [hG]
  push_cast
  field_simp
  ring

/-- The cross-section of each excitation can be integrated over the momentum transfers. -/
theorem integrableOn_bornCrossSection (hv : 0 < v) {n : ℕ} (hn : n ≠ 0) :
    IntegrableOn (fun q => bornCrossSection o q κ v n) (Ioi (n * o.freq / v)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact (integrableOn_and_integral_born o κ hv k).1

private theorem betheRatio_pos (hv : 0 < v) : 0 < betheRatio o v := by
  have := o.mass_pos
  have := o.freq_pos
  have := o.hbar_pos
  rw [betheRatio]
  positivity

private theorem hasSum_born (hv : 0 < v) :
    HasSum (fun n : ℕ => n * (o.hbar * o.freq)
        * ∫ q in Ioi (n * o.freq / v), bornCrossSection o q κ v n)
      (2 * π * κ ^ 2 / (o.mass * v ^ 2) * ∑' k, gammaThreshold (betheRatio o v) k) := by
  have h := ((summable_gammaThreshold (betheRatio_pos o hv)).hasSum).mul_left
    (2 * π * κ ^ 2 / (o.mass * v ^ 2))
  have h' := h.congr_fun fun k => (integrableOn_and_integral_born o κ hv k).2
  refine (hasSum_nat_add_iff' 1).1 ?_
  simpa only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] using h'

/-- The series of the stopping power converges. -/
theorem summable_bornStoppingPower (hv : 0 < v) :
    Summable fun n : ℕ => n * (o.hbar * o.freq)
      * ∫ q in Ioi (n * o.freq / v), bornCrossSection o q κ v n :=
  (hasSum_born o κ hv).summable

/-- **The stopping power as a series**:
`S = (2πNκ²/(mv²)) ∑_{n≥1} (1/(n-1)!) ∫_{n²/η}^∞ e^{-Q} Q^{n-2} dQ` with `η = 2mv²/(ħω)`. -/
theorem bornStoppingPower_eq (hv : 0 < v) :
    bornStoppingPower o κ v N
      = 2 * π * N * κ ^ 2 / (o.mass * v ^ 2) * ∑' k, gammaThreshold (betheRatio o v) k := by
  rw [bornStoppingPower, (hasSum_born o κ hv).tsum_eq]
  ring

/-- **Bethe's formula with the constant**:
`S(v) = (4πNκ²/(mv²)) (log(2mv²/(ħω)) + o(1))`, so the mean excitation energy is `ħω`. -/
theorem tendsto_bornStoppingPower_sub_log :
    Tendsto (fun v => v ^ 2 * (bornStoppingPower o κ v N
        - 4 * π * N * κ ^ 2 / (o.mass * v ^ 2) * log (2 * o.mass * v ^ 2 / (o.hbar * o.freq))))
      atTop (𝓝 0) := by
  have hη : Tendsto (betheRatio o) atTop atTop := by
    have := o.mass_pos
    have := o.freq_pos
    have := o.hbar_pos
    exact ((tendsto_pow_atTop two_ne_zero).const_mul_atTop
      (show 0 < 2 * o.mass by positivity)).atTop_div_const (by positivity)
  have h := (tendsto_tsum_gammaThreshold_sub_two_log.comp hη).const_mul
    (2 * π * N * κ ^ 2 / o.mass)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with v hv
  rw [bornStoppingPower_eq o κ N hv, Function.comp_apply, ← betheRatio]
  have := hv.ne'
  have := o.mass_pos.ne'
  field_simp
  ring

end PhysicsMath.AtomicPhysics.StoppingPower

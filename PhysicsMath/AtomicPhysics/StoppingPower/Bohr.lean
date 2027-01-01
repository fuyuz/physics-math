module

public import PhysicsMath.AtomicPhysics.StoppingPower.Pulse
public import PhysicsMath.Electromagnetism.EquivalentPhotons.Impulse
public import PhysicsMath.Mathematics.MacdonaldZeroOne

/-!
# Bohr's theory of the loss of energy: electrons bound as oscillators

A charge `q` passes with the speed `β` at the distance `b` from an atom, whose electron (charge
`qₑ`, mass `m`) is an oscillator of frequency `ω`. With `κ = |q qₑ|/4π`,
`γ = (1 - β²)^(-1/2)` and `ξ = ωb/(γβ)` the electron gets the energy

`E(b) = (2κ²/(mβ²b²)) ξ² (K₁(ξ)² + K₀(ξ)²/γ²)`.

For `ω → 0` this is the energy of a free electron; for large `ξ` it is exponentially smaller. So the
distant collisions, which are slow compared with the oscillation, drop out by themselves, and the
loss to all electrons of density `N` farther than `b₀` from the path is

`(4πNκ²/(mβ²)) [log(2e^{-γ_E} γβ/(ωb₀)) - β²/2] + o(1)` for `b₀ → 0`,

with Euler's constant `γ_E`: Bohr's logarithm, with the factor `2e^{-γ_E} = 1.123` and the
relativistic rise `log γ`.

## Physical assumptions
The field of a charge in uniform motion, a solution of Maxwell's equations
(`MovingCharge/UniformMotion.lean`), and Newton's law for the electron. The system is an input: an
electron bound by an isotropic harmonic force. Approximations that describe the collision: the path
of the charge is not changed; the electron moves little compared with `b`, so that the field is
taken at the place of the nucleus; the magnetic force is left out; the electron is not relativistic.
Heaviside–Lorentz units with `c = 1`. No postulate is added.

## Main definitions
- `coupling q qe`: `κ = |q qₑ|/4π`
- `boundElectronEnergy`: the energy of the electron after the passage
- `bohrLoss`: the energy lost per length to the electrons farther than `b₀` from the path

## Main results
- `tendsto_pulseEnergy_passing`: the energy of every motion of the bound electron
- `boundElectronEnergy_eq`
- `tendsto_boundElectronEnergy_zero_freq`: the free electron
- `boundElectronEnergy_le`: **distant electrons do not notice the slow pulse**
- `bohrLoss_eq`, `tendsto_bohrLoss_sub_log`: **Bohr's formula with the constant**

## Not covered
The close collisions, where the electron moves far compared with `b` (`CloseCollisions.lean`);
quantum mechanics (`BetheOscillator.lean`); real atoms, whose frequencies and strengths come from
measurements or quantum mechanics; the density effect at high energy; radiation.

## References
- N. Bohr, *On the theory of the decrease of velocity of moving electrified particles on passing
  through matter*, Philos. Mag. **25**, 10 (1913)
- N. Bohr, *On the decrease of velocity of swiftly moving electrified particles in passing through
  matter*, Philos. Mag. **30**, 581 (1915)
- P. Sigmund, U. Haagerup, *Bethe stopping theory for a harmonic oscillator and Bohr's oscillator
  model of atomic stopping*, Phys. Rev. A **34**, 892 (1986)
-/

@[expose] public section

open MeasureTheory Filter Matrix Real Set PhysicsMath.Mathematics
open PhysicsMath.Electromagnetism.Electrostatics PhysicsMath.Electromagnetism.EquivalentPhotons
open scoped Topology

namespace PhysicsMath.AtomicPhysics.StoppingPower

variable {q qe m ω N β b b₀ : ℝ} {n e : Space}

/-- The strength `κ = |q qₑ|/4π` of the Coulomb force between the particle and an electron. -/
noncomputable def coupling (q qe : ℝ) : ℝ := |q * qe| / (4 * π)

theorem coupling_sq (q qe : ℝ) : coupling q qe ^ 2 = q ^ 2 * qe ^ 2 / (16 * π ^ 2) := by
  rw [coupling, div_pow, sq_abs]
  ring

/-- The energy that the electron, bound with the frequency `ω` at the point `b e`, has long after
the passage: the transfer of the force `qₑ E(t)` of the passing charge. -/
noncomputable def boundElectronEnergy (q qe m ω β b : ℝ) (n e : Space) : ℝ :=
  pulseTransfer m ω fun t => qe • passingField q β b n e t

/-- The field of the passing charge is continuous in the time. -/
theorem continuous_passingField (h : IsPassage β b n e) :
    Continuous (passingField q β b n e) := by
  have e' : passingField q β b n e = fun t => (q * lorentzFactor β / (4 * π * b ^ 2)
      * algebraicWeight (lorentzFactor β * β / b * t)) • (e - (β * t / b) • n) :=
    funext (passingField_eq h)
  rw [e']
  fun_prop

private theorem integrable_force (h : IsPassage β b n e) (i : Fin 3) :
    Integrable fun t => (qe • passingField q β b n e t) i :=
  Integrable.eval ((integrable_passingField h).smul qe) i

/-- **The energy of every motion of the bound electron** that is at rest before the passage tends
to `boundElectronEnergy`. -/
theorem tendsto_pulseEnergy_passing (h : IsPassage β b n e) (hm : m ≠ 0) {x v : ℝ → Space}
    (hx : IsPulseMotion m ω (fun t => qe • passingField q β b n e t) x v) :
    Tendsto (pulseEnergy m ω x v) atTop (𝓝 (boundElectronEnergy q qe m ω β b n e)) :=
  hx.tendsto_pulseEnergy hm (integrable_force h)

/-- Such a motion exists. -/
theorem exists_isPulseMotion_passing (h : IsPassage β b n e) (m : ℝ) (hω : ω ≠ 0) :
    ∃ x v : ℝ → Space, IsPulseMotion m ω (fun t => qe • passingField q β b n e t) x v :=
  exists_isPulseMotion m hω
    (fun i => (continuous_apply i).comp ((continuous_passingField h).const_smul qe))
    (integrable_force h)

/-- The Fourier transform of the force: across the path `ξK₁`, along it `-iξK₀/γ`. -/
private theorem integral_cexp_force (h : IsPassage β b n e) (hω : 0 < ω) (i : Fin 3) :
    ∫ t : ℝ, Complex.exp (Complex.I * (ω * t : ℝ))
        * (((qe • passingField q β b n e t) i : ℝ) : ℂ)
      = ((qe * q / (2 * π * b * β) : ℝ) : ℂ)
        * (((ω * b / (lorentzFactor β * β)
              * macdonaldMoment 0 1 (ω * b / (lorentzFactor β * β)) * e i : ℝ) : ℂ)
          - Complex.I * ((ω * b / (lorentzFactor β * β)
              * macdonaldIm 0 (ω * b / (lorentzFactor β * β)) / lorentzFactor β * n i : ℝ)
                : ℂ)) := by
  have hγ := lorentzFactor_pos h.speed_pos h.speed_lt
  have hb := h.dist_pos
  have hβ := h.speed_pos
  set γ := lorentzFactor β with hγd
  set ξ := ω * b / (γ * β) with hξd
  have hξ : 0 < ξ := div_pos (mul_pos hω hb) (mul_pos hγ hβ)
  set c := γ * β / b with hcd
  have hc : 0 < c := div_pos (mul_pos hγ hβ) hb
  set A := qe * (q * γ / (4 * π * b ^ 2)) with hA
  set F : ℝ → ℂ := fun u => Complex.exp (Complex.I * (ξ * u : ℝ)) * (algebraicWeight u : ℂ)
    with hF
  set G : ℝ → ℂ := fun u =>
    Complex.exp (Complex.I * (ξ * u : ℝ)) * ((u * algebraicWeight u : ℝ) : ℂ) with hG
  have hphase : ∀ t, ξ * (c * t) = ω * t := by
    intro t
    rw [hξd, hcd]
    have := hγ.ne'
    have := hb.ne'
    have := hβ.ne'
    field_simp
  have hint : ∀ t : ℝ, Complex.exp (Complex.I * (ω * t : ℝ))
      * (((qe • passingField q β b n e t) i : ℝ) : ℂ)
        = ((A * e i : ℝ) : ℂ) * F (c * t) - ((A * (β / b) / c * n i : ℝ) : ℂ) * G (c * t) := by
    intro t
    have e1 : (qe • passingField q β b n e t) i
        = A * e i * algebraicWeight (c * t)
          - A * (β / b) / c * n i * (c * t * algebraicWeight (c * t)) := by
      rw [passingField_eq h, ← hγd, ← hcd]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hA]
      have := hc.ne'
      have := hb.ne'
      field_simp
    simp only [e1, hF, hG, hphase]
    push_cast
    ring
  have hF1 : Integrable F := by
    refine integrable_algebraicWeight.mono'
      (by rw [hF]; exact Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun u => ?_)
    rw [hF, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, norm_of_nonneg (algebraicWeight_nonneg u)]
  have hG1 : Integrable G := by
    refine integrable_mul_algebraicWeight.norm.mono'
      (by rw [hG]; exact Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun u => ?_)
    rw [hG, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real]
  simp only [hint]
  rw [integral_sub ((hF1.comp_mul_left' hc.ne').const_mul _)
      ((hG1.comp_mul_left' hc.ne').const_mul _), integral_const_mul, integral_const_mul,
    Measure.integral_comp_mul_left F, Measure.integral_comp_mul_left G,
    abs_of_pos (inv_pos.2 hc)]
  simp only [hF, hG]
  rw [integral_cexp_mul_algebraicWeight, integral_cexp_mul_mul_algebraicWeight hξ,
    algebraicCosine_eq_mul_macdonald hξ]
  have e2 : qe * q / (2 * π * b * β) = A * c⁻¹ * 2 := by
    rw [hA, hcd]
    have := hγ.ne'
    have := hb.ne'
    have := hβ.ne'
    have := pi_ne_zero
    field_simp
    ring
  have e3 : A * (β / b) / c = A * γ⁻¹ := by
    rw [hcd]
    have := hγ.ne'
    have := hb.ne'
    have := hβ.ne'
    field_simp
  rw [e2, e3, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- **The energy given to a bound electron**:
`E(b) = (2κ²/(mβ²b²)) ξ² (K₁(ξ)² + K₀(ξ)²/γ²)` with `ξ = ωb/(γβ)`. -/
theorem boundElectronEnergy_eq (h : IsPassage β b n e) (qe m : ℝ) (hω : 0 < ω) :
    boundElectronEnergy q qe m ω β b n e
      = 2 * coupling q qe ^ 2 / (m * β ^ 2 * b ^ 2)
        * ((ω * b / (lorentzFactor β * β)) ^ 2
          * (macdonaldMoment 0 1 (ω * b / (lorentzFactor β * β)) ^ 2
            + macdonaldIm 0 (ω * b / (lorentzFactor β * β)) ^ 2 / lorentzFactor β ^ 2)) := by
  set ξ := ω * b / (lorentzFactor β * β)
  set a := ξ * macdonaldMoment 0 1 ξ with ha
  set d := ξ * macdonaldIm 0 ξ / lorentzFactor β with hd
  set K := qe * q / (2 * π * b * β) with hK
  have h1 : ∀ i, Complex.normSq (∫ t : ℝ, Complex.exp (Complex.I * (ω * t : ℝ))
      * (((qe • passingField q β b n e t) i : ℝ) : ℂ))
        = K ^ 2 * (a ^ 2 * (e i * e i) + d ^ 2 * (n i * n i)) := by
    intro i
    have e1 : ((a * e i : ℝ) : ℂ) - Complex.I * ((d * n i : ℝ) : ℂ)
        = ((a * e i : ℝ) : ℂ) + ((-(d * n i) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [integral_cexp_force h hω, map_mul, Complex.normSq_ofReal, e1, Complex.normSq_add_mul_I]
    ring
  have h2 : ∑ i, (a ^ 2 * (e i * e i) + d ^ 2 * (n i * n i)) = a ^ 2 + d ^ 2 := by
    have he : ∑ i, e i * e i = 1 := h.unit_e
    have hn : ∑ i, n i * n i = 1 := h.unit_n
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, he, hn, mul_one, mul_one]
  rw [boundElectronEnergy, pulseTransfer]
  simp only [h1]
  rw [← Finset.mul_sum, h2, coupling_sq, ha, hd, hK]
  have := h.speed_pos.ne'
  have := h.dist_pos.ne'
  have := pi_ne_zero
  have := (lorentzFactor_pos h.speed_pos h.speed_lt).ne'
  field_simp
  ring

/-- The energy of a free electron, in terms of `κ`: `2κ²/(mβ²b²)`. -/
theorem collisionEnergy_eq_coupling (h : IsPassage β b n e) (qe m : ℝ) :
    collisionEnergy q qe m β b n e = 2 * coupling q qe ^ 2 / (m * β ^ 2 * b ^ 2) := by
  rw [collisionEnergy_eq h, coupling_sq]
  have := h.speed_pos.ne'
  have := h.dist_pos.ne'
  have := pi_ne_zero
  field_simp
  ring

/-- **The free electron**: for `ω → 0` the bound electron gets the energy of a free one. -/
theorem tendsto_boundElectronEnergy_zero_freq (h : IsPassage β b n e) (qe m : ℝ) :
    Tendsto (fun ω => boundElectronEnergy q qe m ω β b n e) (𝓝[>] 0)
      (𝓝 (collisionEnergy q qe m β b n e)) := by
  have hγ := lorentzFactor_pos h.speed_pos h.speed_lt
  have hc : 0 < b / (lorentzFactor β * β) := div_pos h.dist_pos (mul_pos hγ h.speed_pos)
  have hξ : Tendsto (fun ω => ω * b / (lorentzFactor β * β)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 := ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (b / (lorentzFactor β * β))).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rw [zero_mul] at h0
      exact h0.congr fun ω => by rw [id_eq, mul_div_assoc]
    · filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
      rw [mem_Ioi, mul_div_assoc]
      exact mul_pos hω hc
  have h1 := tendsto_mul_macdonaldMoment_one
  have h0 : Tendsto (fun x => x * macdonaldIm 0 x) (𝓝[>] 0) (𝓝 0) := by
    have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hl : Tendsto (fun x : ℝ => x * log x) (𝓝[>] 0) (𝓝 0) := by
      refine (tendsto_log_mul_rpow_nhdsGT_zero one_pos).congr fun x => ?_
      rw [rpow_one, mul_comm]
    have h2 := ((hx.mul tendsto_macdonaldIm_zero_add_log).sub hl).sub
      (hx.mul_const (eulerMascheroniConstant - log 2))
    rw [mul_zero, zero_mul, sub_zero, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [log_div hx.ne' two_ne_zero]
    ring
  have h2 := ((h1.pow 2).add ((h0.pow 2).div_const (lorentzFactor β ^ 2))).comp hξ
  rw [one_pow, zero_pow two_ne_zero, zero_div, add_zero] at h2
  have h3 := h2.const_mul (2 * coupling q qe ^ 2 / (m * β ^ 2 * b ^ 2))
  rw [mul_one, ← collisionEnergy_eq_coupling h] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
  rw [boundElectronEnergy_eq h qe m hω, Function.comp_apply, collisionEnergy_eq_coupling h]
  ring

private theorem one_le_lorentzFactor (h0 : 0 < β) (h1 : β < 1) : 1 ≤ lorentzFactor β := by
  have h := pow_lt_one₀ h0.le h1 two_ne_zero
  refine (one_le_inv₀ (sqrt_pos.2 (by linarith))).2 ?_
  rw [sqrt_le_one]
  exact sub_le_self _ (sq_nonneg β)

/-- **Distant electrons do not notice the slow pulse**: the bound electron gets at most the
fraction `2(1+ξ)² e^{-2ξ}` of the energy of a free one, `ξ = ωb/(γβ)`. Hence Bohr's upper
cut-off at `b ≈ γβ/ω`. -/
theorem boundElectronEnergy_le (h : IsPassage β b n e) (qe : ℝ) (hm : 0 < m) (hω : 0 < ω) :
    boundElectronEnergy q qe m ω β b n e
      ≤ 2 * (1 + ω * b / (lorentzFactor β * β)) ^ 2
        * exp (-(2 * (ω * b / (lorentzFactor β * β)))) * collisionEnergy q qe m β b n e := by
  have hγ := lorentzFactor_pos h.speed_pos h.speed_lt
  have hγ1 := one_le_lorentzFactor h.speed_pos h.speed_lt
  have hb := h.dist_pos
  have hβ := h.speed_pos
  rw [boundElectronEnergy_eq h qe m hω, collisionEnergy_eq_coupling h,
    mul_comm _ (2 * coupling q qe ^ 2 / (m * β ^ 2 * b ^ 2))]
  set ξ := ω * b / (lorentzFactor β * β)
  have hξ : 0 < ξ := div_pos (mul_pos hω hb) (mul_pos hγ hβ)
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
    (mul_nonneg (mul_nonneg hm.le (sq_nonneg _)) (sq_nonneg _)))
  set B := (1 + ξ) * exp (-ξ) with hB
  have e : 2 * (1 + ξ) ^ 2 * exp (-(2 * ξ)) = B ^ 2 + B ^ 2 := by
    rw [hB, mul_pow, ← exp_natCast_mul, Nat.cast_ofNat, mul_neg]
    ring
  have h1 : ξ * macdonaldMoment 0 1 ξ ≤ B := mul_macdonaldMoment_one_le_exp hξ
  have h10 : 0 ≤ ξ * macdonaldMoment 0 1 ξ := mul_nonneg hξ.le (macdonaldMoment_one_pos hξ).le
  have h00 : 0 ≤ ξ * macdonaldIm 0 ξ := mul_nonneg hξ.le (macdonaldIm_zero_pos hξ).le
  have h0 : ξ * macdonaldIm 0 ξ ≤ B :=
    (mul_le_mul_of_nonneg_left (macdonaldIm_zero_le_macdonaldMoment_one hξ) hξ.le).trans h1
  rw [e, mul_add, ← mul_div_assoc, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ h10 h1 2)
    ((div_le_self (sq_nonneg _) (one_le_pow₀ hγ1)).trans (pow_le_pow_left₀ h00 h0 2))

/-- The energy that the charge loses per length to bound electrons of density `N` at distances
larger than `b₀` from its path. The integral converges (`integrableOn_bohrLoss`). -/
noncomputable def bohrLoss (q qe m ω N β b₀ : ℝ) (n e : Space) : ℝ :=
  ∫ b in Ioi b₀, N * (2 * π * b) * boundElectronEnergy q qe m ω β b n e

private theorem integrableOn_and_bohrLoss_eq (qe m N : ℝ) (hω : 0 < ω) (h : IsPassage β b₀ n e) :
    IntegrableOn (fun b => N * (2 * π * b) * boundElectronEnergy q qe m ω β b n e) (Ioi b₀) ∧
      bohrLoss q qe m ω N β b₀ n e = 4 * π * N * coupling q qe ^ 2 / (m * β ^ 2)
        * (ω * b₀ / (lorentzFactor β * β) * macdonaldIm 0 (ω * b₀ / (lorentzFactor β * β))
              * macdonaldMoment 0 1 (ω * b₀ / (lorentzFactor β * β))
            - β ^ 2 * ((ω * b₀ / (lorentzFactor β * β)) ^ 2 / 2
              * (macdonaldMoment 0 1 (ω * b₀ / (lorentzFactor β * β)) ^ 2
                - macdonaldIm 0 (ω * b₀ / (lorentzFactor β * β)) ^ 2))) := by
  have hγ := lorentzFactor_pos h.speed_pos h.speed_lt
  have hb₀ := h.dist_pos
  have hβ := h.speed_pos
  obtain ⟨c, hcd⟩ : ∃ c, c = ω / (lorentzFactor β * β) := ⟨_, rfl⟩
  have hc : 0 < c := hcd ▸ div_pos hω (mul_pos hγ hβ)
  have hcb : ∀ b, ω * b / (lorentzFactor β * β) = c * b := fun b => by
    rw [hcd, div_mul_eq_mul_div]
  have hγ2 : (lorentzFactor β ^ 2)⁻¹ = 1 - β ^ 2 := by
    have hμ : 0 ≤ 1 - β ^ 2 := sub_nonneg.2 (pow_le_one₀ hβ.le h.speed_lt.le)
    rw [lorentzFactor, inv_pow, inv_inv, sq_sqrt hμ]
  have hx : 0 < c * b₀ := mul_pos hc hb₀
  set K := 4 * π * N * coupling q qe ^ 2 / (m * β ^ 2) with hK
  set f : ℝ → ℝ := fun y => y * (macdonaldIm 0 y ^ 2 + macdonaldMoment 0 1 y ^ 2)
    - β ^ 2 * (y * macdonaldIm 0 y ^ 2) with hf
  have hfi : IntegrableOn f (Ioi (c * b₀)) :=
    (integrableOn_mul_macdonald_sq_add_sq hx).sub
      ((integrableOn_mul_macdonaldIm_sq hx).const_mul _)
  have hfc : IntegrableOn (fun b => f (c * b)) (Ioi b₀) :=
    (integrableOn_Ioi_comp_mul_left_iff f b₀ hc).2 hfi
  have hpt : ∀ b ∈ Ioi b₀, N * (2 * π * b) * boundElectronEnergy q qe m ω β b n e
      = K * c * f (c * b) := by
    intro b (hb : b₀ < b)
    have hb0 : 0 < b := hb₀.trans hb
    rw [boundElectronEnergy_eq ⟨h.speed_pos, h.speed_lt, hb0, h.unit_n, h.unit_e, h.orth⟩ qe m
      hω, hcb, div_eq_mul_inv (macdonaldIm 0 (c * b) ^ 2), hγ2, hK, hf]
    have := hb0.ne'
    have := hβ.ne'
    field_simp
    ring
  refine ⟨IntegrableOn.congr_fun (hfc.const_mul (K * c)) (fun b hb => (hpt b hb).symm)
    measurableSet_Ioi, ?_⟩
  rw [bohrLoss, setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_comp_mul_left_Ioi f b₀ hc, smul_eq_mul, mul_assoc, mul_inv_cancel_left₀ hc.ne', hcb]
  congr 1
  rw [hf, integral_sub (integrableOn_mul_macdonald_sq_add_sq hx)
    ((integrableOn_mul_macdonaldIm_sq hx).const_mul _), integral_const_mul,
    integral_Ioi_mul_macdonald_sq_add_sq hx, integral_Ioi_mul_macdonaldIm_sq hx]

theorem integrableOn_bohrLoss (qe m N : ℝ) (hω : 0 < ω) (h : IsPassage β b₀ n e) :
    IntegrableOn (fun b => N * (2 * π * b) * boundElectronEnergy q qe m ω β b n e) (Ioi b₀) :=
  (integrableOn_and_bohrLoss_eq qe m N hω h).1

/-- **The loss to all electrons farther than `b₀`**:
`(4πNκ²/(mβ²)) [x K₀K₁ - (β²/2) x² (K₁² - K₀²)]` at `x = ωb₀/(γβ)`. -/
theorem bohrLoss_eq (qe m N : ℝ) (hω : 0 < ω) (h : IsPassage β b₀ n e) :
    bohrLoss q qe m ω N β b₀ n e = 4 * π * N * coupling q qe ^ 2 / (m * β ^ 2)
      * (ω * b₀ / (lorentzFactor β * β) * macdonaldIm 0 (ω * b₀ / (lorentzFactor β * β))
            * macdonaldMoment 0 1 (ω * b₀ / (lorentzFactor β * β))
          - β ^ 2 * ((ω * b₀ / (lorentzFactor β * β)) ^ 2 / 2
            * (macdonaldMoment 0 1 (ω * b₀ / (lorentzFactor β * β)) ^ 2
              - macdonaldIm 0 (ω * b₀ / (lorentzFactor β * β)) ^ 2))) :=
  (integrableOn_and_bohrLoss_eq qe m N hω h).2

private theorem tendsto_bracket (β : ℝ) :
    Tendsto (fun x => x * macdonaldIm 0 x * macdonaldMoment 0 1 x
        - β ^ 2 * (x ^ 2 / 2 * (macdonaldMoment 0 1 x ^ 2 - macdonaldIm 0 x ^ 2))
        - (log (2 * exp (-eulerMascheroniConstant) / x) - β ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun x : ℝ => x * log x) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_log_mul_rpow_nhdsGT_zero one_pos).congr fun x => ?_
    rw [rpow_one, mul_comm]
  have h1 := tendsto_mul_macdonaldMoment_one
  -- `x K₀ → 0` and `(x K₁ - 1) K₀ → 0`
  have h0 : Tendsto (fun x => x * macdonaldIm 0 x) (𝓝[>] 0) (𝓝 0) := by
    have h2 := ((hx.mul tendsto_macdonaldIm_zero_add_log).sub hl).sub
      (hx.mul_const (eulerMascheroniConstant - log 2))
    rw [mul_zero, zero_mul, sub_zero, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [log_div hx.ne' two_ne_zero]
    ring
  have hd : Tendsto (fun x => (x * macdonaldMoment 0 1 x - 1) * macdonaldIm 0 x) (𝓝[>] 0)
      (𝓝 0) := by
    have h2 := h0.norm
    rw [norm_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have h3 := one_sub_le_mul_macdonaldMoment_one hx
    have h4 := mul_macdonaldMoment_one_le hx
    have h5 : ‖x * macdonaldMoment 0 1 x - 1‖ ≤ x :=
      abs_le.2 ⟨by linarith, by linarith⟩
    rw [norm_mul, norm_mul, norm_of_nonneg hx.le]
    exact mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
  have h := ((hd.add tendsto_macdonaldIm_zero_add_log).sub
    ((((h1.pow 2).sub (h0.pow 2)).div_const 2).const_mul (β ^ 2))).add_const (β ^ 2 / 2)
  have e : 0 + 0 - β ^ 2 * ((1 ^ 2 - 0 ^ 2) / 2) + β ^ 2 / 2 = (0 : ℝ) := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [log_div (mul_pos two_pos (exp_pos _)).ne' hx.ne', log_mul two_ne_zero (exp_pos _).ne',
    log_exp, log_div hx.ne' two_ne_zero]
  ring

/-- **Bohr's formula with the constant**: for `b₀ → 0` the loss is
`(4πNκ²/(mβ²)) [log(2e^{-γ_E} γβ/(ωb₀)) - β²/2] + o(1)`. -/
theorem tendsto_bohrLoss_sub_log (qe m N : ℝ) (hω : 0 < ω) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hn : n ⬝ᵥ n = 1) (he : e ⬝ᵥ e = 1) (hne : n ⬝ᵥ e = 0) :
    Tendsto (fun b₀ => bohrLoss q qe m ω N β b₀ n e
        - 4 * π * N * coupling q qe ^ 2 / (m * β ^ 2)
          * (log (2 * exp (-eulerMascheroniConstant) * lorentzFactor β * β / (ω * b₀))
            - β ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
  have hγ := lorentzFactor_pos hβ0 hβ1
  have hc : 0 < ω / (lorentzFactor β * β) := div_pos hω (mul_pos hγ hβ0)
  have hξ : Tendsto (fun b => ω * b / (lorentzFactor β * β)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 := ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (ω / (lorentzFactor β * β))).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rw [mul_zero] at h0
      exact h0.congr fun b => by rw [id_eq, div_mul_eq_mul_div]
    · filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
      rw [mem_Ioi, mul_div_right_comm]
      exact mul_pos hc hb
  have h := ((tendsto_bracket β).comp hξ).const_mul
    (4 * π * N * coupling q qe ^ 2 / (m * β ^ 2))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
  have e1 : 2 * exp (-eulerMascheroniConstant) / (ω * b / (lorentzFactor β * β))
      = 2 * exp (-eulerMascheroniConstant) * lorentzFactor β * β / (ω * b) := by
    rw [div_div_eq_mul_div]
    ring
  rw [bohrLoss_eq qe m N hω ⟨hβ0, hβ1, hb, hn, he, hne⟩, Function.comp_apply, e1]
  ring

end PhysicsMath.AtomicPhysics.StoppingPower

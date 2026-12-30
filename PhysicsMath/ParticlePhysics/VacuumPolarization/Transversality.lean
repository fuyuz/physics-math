module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PhysicsMath.ParticlePhysics.VacuumPolarization.Renormalized

/-!
# The photon stays massless

In the limit `ε → 0⁺` the polarization tensor of `Tensor.lean` is exactly transverse,
`q_μ Π^{μν} = 0`, for every real four-vector `q`, also above the threshold of pair production:
gauge invariance survives the loop.

## Physical assumptions
Those of `Tensor.lean`: the amplitude of the loop and the regularization of Pauli and Villars are
inputs that describe the interaction; no postulate is added.

## Main results
- `tendsto_contraction_vacuumPolarizationTensor`: transversality for every `q`
- `tendsto_vacuumPolarizationTensor`: below the threshold the tensor itself tends to
  `(q² η^{μν} - q^μ q^ν) Π(q²)`

## References
- J. Schwinger, *Quantum Electrodynamics. II. Vacuum Polarization and Self-Energy*, Phys. Rev.
  75, 651 (1949)
- W. Pauli, F. Villars, *On the Invariant Regularization in Relativistic Quantum Theory*,
  Rev. Mod. Phys. 21, 434 (1949)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.VacuumPolarization

open Matrix Complex MeasureTheory Set Filter PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.RadiativeCorrections
open scoped Real Topology

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}
  {ι : Type*} [Fintype ι] (c m : ι → ℝ)

variable (h : IsClifford γ) (hcard : Fintype.card n = 4)

omit [Fintype ι] in
private theorem contraction_transverseTensor (q : FourVector) (ν : Fin 4) :
    ∑ μ, metricSign μ * q μ * transverseTensor q μ ν = 0 ∧
      ∑ μ, metricSign μ * q μ * metric μ ν = q ν := by
  have h2 : ∑ μ, metricSign μ * q μ * metric μ ν = q ν := by
    rw [Finset.sum_eq_single ν (fun μ _ hμ => by rw [metric, ite_eq_right hμ, mul_zero])
      (by simp), metric, ite_eq_left rfl, mul_comm (metricSign ν), mul_assoc,
      metricSign_mul_self, mul_one]
  refine ⟨?_, h2⟩
  have h1 : ∑ μ, metricSign μ * q μ * q μ = minkowski q q := by
    rw [minkowski_apply, Fin.sum_univ_four]
    simp [metricSign]
    ring
  simp only [transverseTensor, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (minkowski q q),
    ← Finset.mul_sum, h2, ← mul_assoc _ (q _) (q ν), ← Finset.sum_mul, h1, sub_self]

/-- `ε ∫₀¹ ∑ c_i log (Δ_i - iε) dx → 0` as `ε → 0⁺`. -/
private theorem tendsto_mul_integral_log (q2 : ℝ) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * ∫ x in (0 : ℝ)..1,
      ∑ i, (c i : ℂ) * log ((loopDelta (m i) q2 x : ℂ) - ε * I)) (𝓝[>] 0) (𝓝 0) := by
  set B : ℝ := ∑ i, (m i ^ 2 + |q2|) + 1 with hB
  set S : ℝ := ∑ i, |c i| with hS
  have hbound : Tendsto (fun ε : ℝ => S * (|ε * Real.log ε| + ε * (Real.log B + π)))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun ε : ℝ => S * (|ε * Real.log ε| + ε * (Real.log B + π)) := by
      have := Real.continuous_mul_log
      fun_prop
    have h2 := h1.tendsto 0
    simp only [zero_mul, abs_zero, add_zero, mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)]
    with ε (hε : 0 < ε) (hε1 : ε ≤ 1)
  have hB1 : 1 ≤ B := le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => by positivity)
  have hint : ‖∫ x in (0 : ℝ)..1,
      ∑ i, (c i : ℂ) * log ((loopDelta (m i) q2 x : ℂ) - ε * I)‖
        ≤ S * (|Real.log ε| + Real.log B + π) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    rw [hS, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    set z : ℂ := (loopDelta (m i) q2 x : ℂ) - ε * I with hz
    have hlow : ε ≤ ‖z‖ := by
      have := abs_im_le_norm z
      simpa [hz, abs_of_pos hε] using this
    have hup : ‖z‖ ≤ B := by
      have h1 : |loopDelta (m i) q2 x| ≤ m i ^ 2 + |q2| := by
        have h2 : |x * (1 - x) * q2| ≤ |q2| := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hx.1.le (sub_nonneg.2 hx.2))]
          exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [hx.1, hx.2])
        unfold loopDelta
        exact (abs_sub _ _).trans (add_le_add (abs_of_nonneg (sq_nonneg _)).le h2)
      have h3 := Finset.single_le_sum (f := fun j => m j ^ 2 + |q2|)
        (fun j _ => by positivity) (Finset.mem_univ i)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hε, hB]
      exact add_le_add (h1.trans h3) hε1
    have hz0 : 0 < ‖z‖ := hε.trans_le hlow
    have h1 : |Real.log ‖z‖| ≤ |Real.log ε| + Real.log B := by
      have hlo := Real.log_le_log hε hlow
      have hhi := Real.log_le_log hz0 hup
      have hB0 := Real.log_nonneg hB1
      exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log ε)],
        by linarith [abs_nonneg (Real.log ε)]⟩
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [log_re, log_im]
    exact add_le_add h1 (abs_arg_le_pi _)
  rw [sub_zero, abs_one, mul_one] at hint
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hε]
  refine (mul_le_mul_of_nonneg_left hint hε.le).trans_eq ?_
  rw [abs_mul, abs_of_pos hε]
  ring

include h hcard in
/-- **The tensor of the loop for `ε → 0⁺`**, below the threshold of every species:
`Π^{μν} → (q² η^{μν} - q^μ q^ν) Π(q²)`. -/
theorem tendsto_vacuumPolarizationTensor (hc : ∑ i, c i = 0) (hm : ∑ i, c i * m i ^ 2 = 0)
    (hm0 : ∀ i, m i ≠ 0) (e : ℝ) (q : FourVector) (hq : ∀ i, minkowski q q < 4 * m i ^ 2)
    (μ ν : Fin 4) :
    Tendsto (fun ε => vacuumPolarizationTensor γ c m e ε q μ ν) (𝓝[>] 0)
      (𝓝 ((transverseTensor q μ ν : ℂ)
        * (regulatedPolarization (e ^ 2 / (4 * π)) c m (minkowski q q) : ℂ))) := by
  have h1 := (tendsto_polarization_nhdsGT_zero c m (e ^ 2 / (4 * π)) hm0 hq).const_mul
    (transverseTensor q μ ν : ℂ)
  have h2 := (tendsto_mul_integral_log c m (minkowski q q)).const_mul
    (I * (e : ℂ) ^ 2 / (4 * π ^ 2) * metric μ ν)
  have hlim := h1.add h2
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [vacuumPolarizationTensor_eq c m h hcard hc hm e hε]
  ring

include h hcard in
/-- **The photon stays massless**: in the limit `ε → 0⁺` the tensor is exactly transverse,
`q_μ Π^{μν} → 0`. -/
theorem tendsto_contraction_vacuumPolarizationTensor (hc : ∑ i, c i = 0)
    (hm : ∑ i, c i * m i ^ 2 = 0) (e : ℝ) (q : FourVector) (ν : Fin 4) :
    Tendsto (fun ε => ∑ μ, ((metricSign μ * q μ : ℝ) : ℂ)
      * vacuumPolarizationTensor γ c m e ε q μ ν) (𝓝[>] 0) (𝓝 0) := by
  have h0 := (tendsto_mul_integral_log c m (minkowski q q)).const_mul
    (I * (e : ℂ) ^ 2 / (4 * π ^ 2) * q ν)
  rw [mul_zero] at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have h1 : ∑ μ, ((metricSign μ * q μ : ℝ) : ℂ) * (transverseTensor q μ ν : ℂ) = 0 := by
    simp only [← ofReal_mul, ← ofReal_sum, (contraction_transverseTensor q ν).1, ofReal_zero]
  have h2 : ∑ μ, ((metricSign μ * q μ : ℝ) : ℂ) * (metric μ ν : ℂ) = q ν := by
    simp only [← ofReal_mul, ← ofReal_sum, (contraction_transverseTensor q ν).2]
  set P := polarization (e ^ 2 / (4 * π)) c m ε (minkowski q q)
  set K := ∫ x in (0 : ℝ)..1,
    ∑ i, (c i : ℂ) * log ((loopDelta (m i) (minkowski q q) x : ℂ) - ε * I)
  have e1 : ∀ μ, ((metricSign μ * q μ : ℝ) : ℂ) * vacuumPolarizationTensor γ c m e ε q μ ν
      = ((metricSign μ * q μ : ℝ) : ℂ) * (transverseTensor q μ ν : ℂ) * P
        + ((metricSign μ * q μ : ℝ) : ℂ) * (metric μ ν : ℂ)
          * (I * (e : ℂ) ^ 2 * ε / (4 * π ^ 2) * K) := fun μ => by
    rw [vacuumPolarizationTensor_eq c m h hcard hc hm e hε]
    ring
  simp only [e1, Finset.sum_add_distrib, ← Finset.sum_mul, h1, h2, zero_mul, zero_add]
  ring

end PhysicsMath.ParticlePhysics.VacuumPolarization

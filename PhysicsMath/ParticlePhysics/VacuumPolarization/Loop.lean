module

public import PhysicsMath.Mathematics.TwoDenominators
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Traces
public import PhysicsMath.ParticlePhysics.RadiativeCorrections.LoopIntegral

/-!
# The loop of an electron and a positron: the integrand and the integral over the energy

A photon of momentum `q` turns into an electron and a positron, which join again. With Feynman's
rules the loop contributes

`Π^{μν}(q) = i e²/(2π)⁴ ∫d³k ∫dk⁰ ∑ c_i tr[γ^μ (k̸ + m_i) γ^ν (k̸ + q̸ + m_i)] / (D_i(k) D_i(k+q))`

with `D_i(k) = k² - m_i² + iε`. The sum runs over the species `i`: the electron, with the weight
`c = 1`, and the regulators of Pauli and Villars, with weights such that `∑ c_i = 0` and
`∑ c_i m_i² = 0`. The integral over `ℝ⁴` does not converge absolutely; it is defined as **first
over `k⁰`, then over the space part**, as for the vertex (`RadiativeCorrections/LoopIntegral.lean`).
Each of the two converges absolutely. This file does the integral over `k⁰`.

## Physical assumptions
The amplitude of the loop (Feynman's rules), the regularization of Pauli and Villars and the order
of the integrals are inputs that describe the interaction; no postulate is added.

## Conventions
`ħ = c = 1`, signature `(+, -, -, -)`, `α = e²/4π`.

## Main definitions
- `loopIntegrand γ c m ε q μ ν k`, `vacuumPolarizationTensor γ c m e ε q μ ν`
- `metric μ ν`: `η^{μν}`; `loopDelta m q² x = m² - x (1-x) q²`

## Main results
- `trace_loop`: `4 [k^μ (k+q)^ν + k^ν (k+q)^μ - η^{μν} (k·(k+q) - m²)]`
- `integrable_species_energy`, `integral_species_energy`: the integral over `k⁰`

## References
- R. P. Feynman, *Space-Time Approach to Quantum Electrodynamics*, Phys. Rev. 76, 769 (1949)
- W. Pauli, F. Villars, *On the Invariant Regularization in Relativistic Quantum Theory*,
  Rev. Mod. Phys. 21, 434 (1949)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.VacuumPolarization

open Matrix Complex MeasureTheory Set PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.RadiativeCorrections
open scoped Real

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}
  {ι : Type*} [Fintype ι]

/-- The components `η^{μν}` of the metric. -/
def metric (μ ν : Fin 4) : ℝ := if μ = ν then metricSign μ else 0

/-- `Δ = m² - x (1-x) q²`, the mass in the combined denominator. -/
def loopDelta (m q2 x : ℝ) : ℝ := m ^ 2 - x * (1 - x) * q2

/-- `tr[γ^μ (k̸ + m) γ^ν (k̸ + q̸ + m)]`. -/
noncomputable def loopTrace (γ : Fin 4 → Matrix n n ℂ) (m : ℝ) (q : FourVector) (μ ν : Fin 4)
    (k : FourVector) : ℂ :=
  (γ μ * (slash γ k + (m : ℂ) • 1) * γ ν * (slash γ (k + q) + (m : ℂ) • 1)).trace

/-- **The integrand of the loop**, summed over the species. -/
noncomputable def loopIntegrand (γ : Fin 4 → Matrix n n ℂ) (c m : ι → ℝ) (ε : ℝ) (q : FourVector)
    (μ ν : Fin 4) (k : FourVector) : ℂ :=
  ∑ i, (c i : ℂ) * (loopTrace γ (m i) q μ ν k
    / (propagatorDenom (m i) ε k * propagatorDenom (m i) ε (k + q)))

/-- **The polarization tensor of the vacuum** `Π^{μν}(q)`: the loop integral, first over the
energy `k⁰`, then over the space part of `k`. It converges absolutely under the conditions of
Pauli and Villars, see `integrable_species_energy` and `integrable_loop_space`. -/
noncomputable def vacuumPolarizationTensor (γ : Fin 4 → Matrix n n ℂ) (c m : ι → ℝ) (e ε : ℝ)
    (q : FourVector) (μ ν : Fin 4) : ℂ :=
  I * (e : ℂ) ^ 2 / (2 * π) ^ 4
    * ∫ k : Momentum, ∫ t : ℝ, loopIntegrand γ c m ε q μ ν (timeSpace t k)

/-- **The trace** of the loop: `4 [k^μ (k+q)^ν + k^ν (k+q)^μ - η^{μν} (k·(k+q) - m²)]`. -/
theorem trace_loop (h : IsClifford γ) (hcard : Fintype.card n = 4) (m : ℝ) (q : FourVector)
    (μ ν : Fin 4) (k : FourVector) :
    loopTrace γ m q μ ν k
      = ((4 * (k μ * (k + q) ν + k ν * (k + q) μ
          - metric μ ν * (minkowski k (k + q) - m ^ 2)) : ℝ) : ℂ) := by
  have hbasis : ∀ (α : Fin 4) (p : FourVector), minkowski (unitFour α) p = metricSign α * p α := by
    intro α p
    fin_cases α <;>
      simp [minkowski_apply, unitFour, metricSign]
  have h1 := trace_vector_current h hcard (unitFour μ) (unitFour ν) k (k + q) m m
  have hγ : ∀ α, γ α = (metricSign α : ℂ) • slash γ (unitFour α) := fun α =>
    gamma_eq_smul_slash α
  rw [loopTrace, hγ μ, hγ ν]
  simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
  rw [h1, minkowski_comm k (unitFour ν), hbasis, hbasis, hbasis, hbasis, hbasis]
  have hsign : ∀ α, metricSign α = 1 ∨ metricSign α = -1 := fun α =>
    mul_self_eq_one_iff.1 (metricSign_mul_self α)
  rcases eq_or_ne μ ν with rfl | hne
  · rcases hsign μ with h2 | h2 <;>
      simp only [metric, unitFour, Pi.single_eq_same, ite_true, h2] <;> push_cast <;> ring
  · rcases hsign μ with h2 | h2 <;> rcases hsign ν with h3 | h3 <;>
      simp only [metric, unitFour, Pi.single_eq_of_ne hne, h2, h3, hne,
        ite_false] <;> push_cast <;> ring

/-! ### The integral over the energy -/

/-- The space part of a four-vector. -/
def spaceOf (q : FourVector) : Momentum := !₂[q 1, q 2, q 3]

/-- `q^μ q^ν` subtracted from `q² η^{μν}`: the transverse tensor. -/
def transverseTensor (q : FourVector) (μ ν : Fin 4) : ℝ :=
  minkowski q q * metric μ ν - q μ * q ν

/-- The terms of the numerator that are linear in the space momentum `l`. -/
def linearTerm (q : FourVector) (μ ν : Fin 4) (l : Momentum) : ℝ :=
  timeSpace 0 l μ * q ν + q μ * timeSpace 0 l ν + metric μ ν * ∑ j : Fin 3, l j * q j.succ

/-- The result of the integral over `k⁰` for the mass `m` at the Feynman parameter `x`, as a
function of `l = 𝐤 + x 𝐪`. -/
noncomputable def speciesEnergy (m ε : ℝ) (q : FourVector) (x : ℝ) (μ ν : Fin 4)
    (l : Momentum) : ℂ :=
  2 * π * I
    * ((((2 * (x * (1 - x)) * transverseTensor q μ ν + (1 - 2 * x) * linearTerm q μ ν l
            + 2 * (timeSpace 0 l μ * timeSpace 0 l ν) : ℝ) : ℂ) + I * ε * metric μ ν)
        * shellShift (loopDelta m (minkowski q q) x) ε l ^ (-(3 / 2) : ℂ)
      + ((2 * (metric μ ν - unitFour 0 μ * unitFour 0 ν) : ℝ) : ℂ)
        * shellShift (loopDelta m (minkowski q q) x) ε l ^ (-(1 / 2) : ℂ))

private def coeffTwo (μ ν : Fin 4) : ℝ := 2 * (unitFour 0 μ * unitFour 0 ν) - metric μ ν

private def coeffOne (q : FourVector) (x : ℝ) (μ ν : Fin 4) (l : Momentum) : ℝ :=
  2 * (unitFour 0 μ * timeSpace 0 l ν + timeSpace 0 l μ * unitFour 0 ν)
    + (1 - 2 * x) * (unitFour 0 μ * q ν + q μ * unitFour 0 ν - metric μ ν * q 0)

private noncomputable def coeffZero (m : ℝ) (q : FourVector) (x : ℝ) (μ ν : Fin 4)
    (l : Momentum) : ℝ :=
  2 * (timeSpace 0 l μ * timeSpace 0 l ν)
    + metric μ ν * (‖l‖ ^ 2 + loopDelta m (minkowski q q) x)
    + 2 * (x * (1 - x)) * transverseTensor q μ ν + (1 - 2 * x) * linearTerm q μ ν l

private theorem timeSpace_apply (t : ℝ) (l : Momentum) (μ : Fin 4) :
    timeSpace t l μ = t * unitFour 0 μ + timeSpace 0 l μ := by
  fin_cases μ <;> simp [timeSpace, unitFour]

private theorem minkowski_timeSpace (t : ℝ) (l : Momentum) (q : FourVector) :
    minkowski (timeSpace t l) q = t * q 0 - ∑ j : Fin 3, l j * q j.succ := by
  rw [minkowski_apply, Fin.sum_univ_three]
  simp only [timeSpace, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show Fin.succ (2 : Fin 3) = 3 from rfl]
  ring

/-- The trace in terms of `ℓ = k + x q = (t, l)`: a quadratic polynomial in `t`. -/
private theorem loopTrace_shift (h : IsClifford γ) (hcard : Fintype.card n = 4) (m : ℝ)
    (q : FourVector) (x : ℝ) (μ ν : Fin 4) (t : ℝ) (l : Momentum) :
    loopTrace γ m q μ ν (timeSpace t l - x • q)
      = ((4 * (coeffZero m q x μ ν l + coeffOne q x μ ν l * t + coeffTwo μ ν * t ^ 2) : ℝ)
          : ℂ) := by
  rw [trace_loop h hcard]
  have e1 : timeSpace t l - x • q + q = timeSpace t l + (1 - x) • q := by
    rw [sub_smul, one_smul]
    abel
  have e2 : minkowski (timeSpace t l - x • q) (timeSpace t l + (1 - x) • q)
      = t ^ 2 - ‖l‖ ^ 2 + (1 - 2 * x) * (t * q 0 - ∑ j : Fin 3, l j * q j.succ)
        - x * (1 - x) * minkowski q q := by
    rw [← minkowski_timeSpace_self t l, ← minkowski_timeSpace t l q]
    have c := minkowski_comm q (timeSpace t l)
    simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      c]
    ring
  rw [e1, e2]
  congr 2
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, timeSpace_apply t l,
    coeffZero, coeffOne, coeffTwo, transverseTensor, linearTerm, loopDelta]
  ring

/-- Feynman's parameter for the two propagators of the loop. -/
private theorem combined_loop_denom (m ε : ℝ) (q : FourVector) (x t : ℝ) (k : Momentum) :
    (x : ℂ) * propagatorDenom m ε (timeSpace t k + q)
        + (1 - x) * propagatorDenom m ε (timeSpace t k)
      = (((t + x * q 0 : ℝ)) : ℂ) ^ 2
        - shellShift (loopDelta m (minkowski q q) x) ε (k + x • spaceOf q) := by
  have e : timeSpace t k + x • q = timeSpace (t + x * q 0) (k + x • spaceOf q) := by
    funext α
    fin_cases α <;> simp [timeSpace, spaceOf]
  have key : x * (minkowski (timeSpace t k + q) (timeSpace t k + q) - m ^ 2)
      + (1 - x) * (minkowski (timeSpace t k) (timeSpace t k) - m ^ 2)
      = (t + x * q 0) ^ 2 - (‖k + x • spaceOf q‖ ^ 2 + loopDelta m (minkowski q q) x) := by
    have h1 : (t + x * q 0) ^ 2 - ‖k + x • spaceOf q‖ ^ 2
        = minkowski (timeSpace t k + x • q) (timeSpace t k + x • q) := by
      rw [e, minkowski_timeSpace_self]
    have c := minkowski_comm q (timeSpace t k)
    rw [← sub_sub, h1]
    simp only [loopDelta, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, c]
    ring
  have keyC := congrArg (fun r : ℝ => (r : ℂ)) key
  simp only [propagatorDenom, shellShift]
  push_cast at keyC ⊢
  linear_combination keyC

section energy

variable (h : IsClifford γ) (hcard : Fintype.card n = 4) (m : ℝ) (q : FourVector) {ε : ℝ}
  (μ ν : Fin 4) (k : Momentum)

include h hcard in
/-- The numerator times the square of the combined denominator, over `k⁰` and the parameter. -/
private theorem integrable_combined (hε : 0 < ε) :
    Integrable (fun w : ℝ × ℝ => loopTrace γ m q μ ν (timeSpace w.1 k)
      * (((((w.1 + w.2 * q 0 : ℝ)) : ℂ) ^ 2
          - shellShift (loopDelta m (minkowski q q) w.2) ε (k + w.2 • spaceOf q))⁻¹) ^ 2)
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  set u : ℝ → ℝ := fun x => ‖k + x • spaceOf q‖ ^ 2 + loopDelta m (minkowski q q) x with hu
  have huc : Continuous u := by
    unfold u loopDelta
    fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    huc.continuousOn
  set K : ℝ := max ((2 * B + 2) / ε) 2 * (2 + 2 * |q 0| ^ 2) with hK
  set A : ℝ := 4 * (|coeffZero m q 0 μ ν k| + |coeffOne q 0 μ ν k| + |coeffTwo μ ν|) with hA
  have hN : ∀ t : ℝ, loopTrace γ m q μ ν (timeSpace t k)
      = ((4 * (coeffZero m q 0 μ ν k + coeffOne q 0 μ ν k * t + coeffTwo μ ν * t ^ 2) : ℝ)
          : ℂ) := by
    intro t
    have := loopTrace_shift h hcard m q 0 μ ν t k
    rwa [zero_smul, sub_zero] at this
  have hmeas : Continuous fun w : ℝ × ℝ => loopTrace γ m q μ ν (timeSpace w.1 k)
      * (((((w.1 + w.2 * q 0 : ℝ)) : ℂ) ^ 2 - ((u w.2 : ℂ) - ε * I))⁻¹) ^ 2 := by
    refine Continuous.mul ?_ (Continuous.pow (Continuous.inv₀ (by fun_prop) fun w h0 => ?_) 2)
    · simp only [hN]
      fun_prop
    · have := congrArg Complex.im h0
      simp only [sub_im, ← ofReal_pow, ofReal_im, mul_I_im, ofReal_re, zero_sub, zero_im] at this
      linarith
  have hbound : Integrable (fun w : ℝ × ℝ => A * K ^ 2 * (1 + w.1 ^ 2)⁻¹ * 1)
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    (integrable_inv_one_add_sq.const_mul _).mul_prod (integrable_const 1)
  refine hbound.mono' hmeas.aestronglyMeasurable ?_
  have hae : ∀ᵐ w : ℝ × ℝ ∂volume.prod (volume.restrict (Ioc (0 : ℝ) 1)),
      w.2 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hae] with w hw
  obtain ⟨t, x⟩ := w
  dsimp only at hw ⊢
  have hx : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hw
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hxq : ‖x * q 0‖ ≤ |q 0| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hx.2
  have hD : 1 + t ^ 2 ≤ K * ‖((t + x * q 0 : ℝ) : ℂ) ^ 2 - ((u x : ℂ) - ε * I)‖ := by
    have h2 := one_add_sq_norm_le_mul (v := t) hxq
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h2
    have h3 := one_add_sq_le_mul_norm_sq_sub (t := t + x * q 0) (u := u x)
      ((le_abs_self _).trans (hB x hx)) hε
    calc 1 + t ^ 2 ≤ (2 + 2 * |q 0| ^ 2) * (1 + (t + x * q 0) ^ 2) := by
          rw [sq_abs]
          rwa [sq_abs] at h2
      _ ≤ (2 + 2 * |q 0| ^ 2) * (max ((2 * B + 2) / ε) 2
            * ‖((t + x * q 0 : ℝ) : ℂ) ^ 2 - ((u x : ℂ) - ε * I)‖) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by rw [hK]; ring
  have hK0 : 0 < K := mul_pos (two_pos.trans_le (le_max_right _ _)) (by positivity)
  have hNb : ‖loopTrace γ m q μ ν (timeSpace t k)‖ ≤ A * (1 + t ^ 2) := by
    rw [hN, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), hA,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have ht : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t), add_mul, add_mul]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · exact le_mul_of_one_le_right (abs_nonneg _) (by nlinarith)
    · exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hz : ‖(((t + x * q 0 : ℝ) : ℂ) ^ 2 - ((u x : ℂ) - ε * I))⁻¹‖ ≤ K * (1 + t ^ 2)⁻¹ := by
    have h2 : 0 < ‖((t + x * q 0 : ℝ) : ℂ) ^ 2 - ((u x : ℂ) - ε * I)‖ :=
      pos_of_mul_pos_right (h1.trans_le hD) hK0.le
    rw [norm_inv, ← div_eq_mul_inv, le_div_iff₀ h1, inv_mul_le_iff₀ h2, mul_comm]
    exact hD
  have hA0 : 0 ≤ A := by positivity
  change ‖loopTrace γ m q μ ν (timeSpace t k)
    * (((((t + x * q 0 : ℝ)) : ℂ) ^ 2 - ((u x : ℂ) - ε * I))⁻¹) ^ 2‖ ≤ _
  rw [norm_mul, norm_pow, mul_one]
  calc _ ≤ A * (1 + t ^ 2) * (K * (1 + t ^ 2)⁻¹) ^ 2 :=
        mul_le_mul hNb (pow_le_pow_left₀ (norm_nonneg _) hz 2) (by positivity)
          (mul_nonneg hA0 h1.le)
    _ = A * K ^ 2 * (1 + t ^ 2)⁻¹ := by field_simp

private theorem species_integrand_eq (hε : 0 < ε) (t : ℝ) :
    loopTrace γ m q μ ν (timeSpace t k)
        / (propagatorDenom m ε (timeSpace t k) * propagatorDenom m ε (timeSpace t k + q))
      = ∫ x in Ioc (0 : ℝ) 1, loopTrace γ m q μ ν (timeSpace t k)
        * (((((t + x * q 0 : ℝ)) : ℂ) ^ 2
            - shellShift (loopDelta m (minkowski q q) x) ε (k + x • spaceOf q))⁻¹) ^ 2 := by
  have h0 : ∀ p : FourVector, propagatorDenom m ε p ≠ 0 := fun p h => by
    have := congrArg Complex.im h
    rw [propagatorDenom_im, zero_im] at this
    exact hε.ne' this
  have hne : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) * propagatorDenom m ε (timeSpace t k + q)
      + (1 - x) * propagatorDenom m ε (timeSpace t k) ≠ 0 := by
    intro x _ h
    have := congrArg Complex.im h
    simp only [add_im, mul_im, sub_re, one_re, ofReal_re, sub_im, one_im, ofReal_im,
      propagatorDenom_im, zero_im, sub_zero, zero_mul, add_zero] at this
    exact hε.ne' (by linear_combination this)
  have hF := integral_inv_sq_combination (h0 (timeSpace t k)) hne
  rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one, div_eq_mul_inv,
    mul_comm (propagatorDenom m ε (timeSpace t k)), ← hF]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [combined_loop_denom]

include h hcard in
/-- **The integral over the energy converges absolutely**, for each mass. -/
theorem integrable_species_energy (hε : 0 < ε) :
    Integrable fun t : ℝ => loopTrace γ m q μ ν (timeSpace t k)
      / (propagatorDenom m ε (timeSpace t k) * propagatorDenom m ε (timeSpace t k + q)) := by
  refine (integrable_combined h hcard m q μ ν k hε).integral_prod_left.congr
    (ae_of_all _ fun t => ?_)
  exact (species_integrand_eq m q μ ν k hε t).symm

include h hcard in
/-- **The integral over the energy**: an integral over Feynman's parameter of powers of
`s = |l|² + Δ - iε` with `l = 𝐤 + x 𝐪`. -/
theorem integral_species_energy (hε : 0 < ε) :
    ∫ t : ℝ, loopTrace γ m q μ ν (timeSpace t k)
        / (propagatorDenom m ε (timeSpace t k) * propagatorDenom m ε (timeSpace t k + q))
      = ∫ x in (0 : ℝ)..1, speciesEnergy m ε q x μ ν (k + x • spaceOf q) := by
  rw [integral_congr_ae (ae_of_all _ fun t => species_integrand_eq m q μ ν k hε t),
    integral_integral_swap (integrable_combined h hcard m q μ ν k hε),
    intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  set l : Momentum := k + x • spaceOf q with hl
  set Δ : ℝ := loopDelta m (minkowski q q) x with hΔ
  have him : (shellShift Δ ε l).im < 0 := by
    rw [shellShift, sub_im, ofReal_im, mul_I_im, ofReal_re, zero_sub]
    exact neg_neg_of_pos hε
  have hshift : ∫ t : ℝ, loopTrace γ m q μ ν (timeSpace t k)
        * (((((t + x * q 0 : ℝ)) : ℂ) ^ 2 - shellShift Δ ε l)⁻¹) ^ 2
      = ∫ t : ℝ, loopTrace γ m q μ ν (timeSpace t l - x • q)
        * ((((t : ℂ)) ^ 2 - shellShift Δ ε l)⁻¹) ^ 2 := by
    rw [← integral_add_right_eq_self (fun t : ℝ => loopTrace γ m q μ ν (timeSpace t l - x • q)
      * ((((t : ℂ)) ^ 2 - shellShift Δ ε l)⁻¹) ^ 2) (x * q 0)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have e : timeSpace t k = timeSpace (t + x * q 0) l - x • q := by
      rw [eq_sub_iff_add_eq]
      funext α
      fin_cases α <;> simp [timeSpace, spaceOf, hl]
    simp only [e]
  have e : ∀ t : ℝ, loopTrace γ m q μ ν (timeSpace t l - x • q)
        * ((((t : ℂ)) ^ 2 - shellShift Δ ε l)⁻¹) ^ 2
      = (((4 * coeffZero m q x μ ν l : ℝ) : ℂ) + ((4 * coeffOne q x μ ν l : ℝ) : ℂ) * t
          + ((4 * coeffTwo μ ν : ℝ) : ℂ) * t ^ 2)
        * ((((t : ℂ)) ^ 2 - shellShift Δ ε l)⁻¹) ^ 2 := by
    intro t
    rw [loopTrace_shift h hcard]
    push_cast
    ring
  rw [hshift, integral_congr_ae (ae_of_all _ e),
    integral_quadratic_mul_inv_sq_sub_pow_two him, speciesEnergy, ← hΔ]
  have hs0 : shellShift Δ ε l ≠ 0 := fun h0 => by
    rw [h0, zero_im] at him
    exact lt_irrefl _ him
  have e32 : shellShift Δ ε l ^ (-(1 / 2) : ℂ)
      = shellShift Δ ε l ^ (-(3 / 2) : ℂ) * shellShift Δ ε l := by
    nth_rewrite 3 [← cpow_one (shellShift Δ ε l)]
    rw [← cpow_add _ _ hs0]
    norm_num
  have es : ((‖l‖ : ℂ)) ^ 2 + (Δ : ℂ) = shellShift Δ ε l + ε * I := by
    rw [shellShift]
    push_cast
    ring
  rw [e32]
  simp only [coeffZero, coeffTwo, ← hΔ]
  push_cast
  linear_combination (2 * π * I * (metric μ ν : ℂ) * shellShift Δ ε l ^ (-(3 / 2) : ℂ)) * es

end energy

end PhysicsMath.ParticlePhysics.VacuumPolarization

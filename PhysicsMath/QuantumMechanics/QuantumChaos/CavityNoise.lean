module

public import PhysicsMath.Mathematics.TracePower
public import PhysicsMath.QuantumMechanics.QuantumChaos.ChaoticCavity
public import PhysicsMath.StatisticalMechanics.QuantumTransport.Conductor
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

/-!
# The shot noise of a chaotic cavity

The transmission from the lead `1` into the lead `2` of a scattering matrix `S` is the block `t`,
and the eigenvalues `τ_n ∈ [0, 1]` of `t† t` are the transmission probabilities of the
**channels** of the conductor. With them the total transmission is `T = ∑ τ_n`, the current of
`QuantumTransport/Conductor` is `T V/(2π)`, and the noise at zero temperature is
`|V| ∑ τ_n (1 - τ_n)/(2π)`. For a chaotic cavity without time reversal symmetry
`E ∑ τ_n (1 - τ_n) = N₁² N₂²/(N (N² - 1))`: the noise is the fraction `N₁ N₂/(N² - 1)` of the
noise `|V| E T/(2π)` of independent electrons, **a quarter** for large cavities with equal leads
(Jalabert, Pichard, Beenakker).

## Physical assumptions
Those of `ChaoticCavity` (the scattering matrix is a random unitary matrix, a **statistical
assumption**) and of `QuantumTransport/Conductor` (non-interacting electrons, reservoirs in
equilibrium, a transmission that does not depend on the energy).

## Main definitions
- `transmissionBlock S`, `transmissionEigenvalues S`, `shotNoiseFactor S`

## Main results
- `transmissionEigenvalues_mem_Icc`, `sum_transmissionEigenvalues`,
  `sum_transmissionEigenvalues_mul_one_sub`
- `tendsto_contactNoise_transmissionEigenvalues`, `landauerCurrent_totalTransmission`
- `integral_shotNoiseFactor`, `integral_shotNoiseFactor_div`, `tendsto_fano`

## Not covered
The noise with time reversal symmetry; finite temperature averages; the distribution of the
transmission eigenvalues.

## References
- R. A. Jalabert, J.-L. Pichard, C. W. J. Beenakker, *Universal Quantum Signatures of Chaos in
  Ballistic Transport*, Europhys. Lett. **27**, 255 (1994)
- C. W. J. Beenakker, *Random-matrix theory of quantum transport*, Rev. Mod. Phys. **69**, 731
  (1997)
-/

@[expose] public section

open MeasureTheory Matrix Finset Filter Real PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.QuantumTransport
open scoped Topology ComplexConjugate ComplexOrder

namespace PhysicsMath.QuantumMechanics.QuantumChaos

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The block `t` of the scattering matrix from the lead `α` into the lead `β`. -/
def transmissionBlock (S : Matrix (α ⊕ β) (α ⊕ β) ℂ) : Matrix β α ℂ :=
  S.submatrix .inr .inl

/-- The **transmission probabilities of the channels**: the eigenvalues of `t† t`. -/
noncomputable def transmissionEigenvalues (S : Matrix (α ⊕ β) (α ⊕ β) ℂ) : α → ℝ :=
  (isHermitian_conjTranspose_mul_self (transmissionBlock S)).eigenvalues

/-- `tr (t t† (1 - t t†))`, the noise at zero temperature in units of `|V|/(2π)`. -/
noncomputable def shotNoiseFactor (S : Matrix (α ⊕ β) (α ⊕ β) ℂ) : ℝ :=
  (transmissionBlock S * (transmissionBlock S)ᴴ
    * (1 - transmissionBlock S * (transmissionBlock S)ᴴ)).trace.re

omit [DecidableEq α] [DecidableEq β] in
private theorem trace_mul_conjTranspose_re (S : Matrix (α ⊕ β) (α ⊕ β) ℂ) :
    (transmissionBlock S * (transmissionBlock S)ᴴ).trace.re = totalTransmission S := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
    totalTransmission, transmissionBlock, submatrix_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

omit [DecidableEq β] in
/-- **The total transmission is the sum of the transmission probabilities of the channels.** -/
theorem sum_transmissionEigenvalues (S : Matrix (α ⊕ β) (α ⊕ β) ℂ) :
    ∑ n, transmissionEigenvalues S n = totalTransmission S := by
  have h := (isHermitian_conjTranspose_mul_self (transmissionBlock S)).trace_eq_sum_eigenvalues
  rw [← trace_mul_conjTranspose_re, trace_mul_comm, h, Complex.re_sum]
  exact sum_congr rfl fun n _ => rfl

/-- `∑ τ_n (1 - τ_n) = tr (t t† (1 - t t†))`. -/
theorem sum_transmissionEigenvalues_mul_one_sub (S : Matrix (α ⊕ β) (α ⊕ β) ℂ) :
    ∑ n, transmissionEigenvalues S n * (1 - transmissionEigenvalues S n)
      = shotNoiseFactor S := by
  set t := transmissionBlock S with ht
  have hA := isHermitian_conjTranspose_mul_self t
  have h4 : (t * tᴴ * (t * tᴴ)).trace = (tᴴ * t * (tᴴ * t)).trace := by
    rw [Matrix.mul_assoc t, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h2 : (tᴴ * t * (tᴴ * t)).trace.re = ∑ n, transmissionEigenvalues S n ^ 2 := by
    rw [← sq (tᴴ * t), trace_pow_eq_sum_eigenvalues hA, Complex.re_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rfl
  rw [shotNoiseFactor, ← ht, Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re, h4, h2,
    ht, trace_mul_conjTranspose_re, ← sum_transmissionEigenvalues, ← sum_sub_distrib]
  exact sum_congr rfl fun n _ => by ring

/-- For a unitary scattering matrix the transmission probabilities of the channels lie between
`0` and `1`. -/
theorem transmissionEigenvalues_mem_Icc {S : Matrix (α ⊕ β) (α ⊕ β) ℂ} (hS : Sᴴ * S = 1)
    (n : α) : transmissionEigenvalues S n ∈ Set.Icc 0 1 := by
  set t := transmissionBlock S with ht
  have hA := isHermitian_conjTranspose_mul_self t
  refine ⟨(posSemidef_conjTranspose_mul_self t).eigenvalues_nonneg n, ?_⟩
  set r : Matrix α α ℂ := S.submatrix .inl .inl with hr
  have h1 : 1 - tᴴ * t = rᴴ * r := by
    rw [sub_eq_iff_eq_add]
    ext a b
    have h := congrFun (congrFun hS (.inl a)) (.inl b)
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at h
    simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, ht, hr,
      transmissionBlock, submatrix_apply, Matrix.one_apply, Sum.inl.injEq] at h ⊢
    exact h.symm
  set v : α → ℂ := WithLp.ofLp (hA.eigenvectorBasis n) with hv
  have hvv : star v ⬝ᵥ v = 1 := by
    have h := hA.eigenvectorBasis.inner_eq_one n
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    exact h
  have h0 := (posSemidef_conjTranspose_mul_self r).dotProduct_mulVec_nonneg v
  have hev : (tᴴ * t) *ᵥ v = hA.eigenvalues n • v := hA.mulVec_eigenvectorBasis n
  rw [← h1, sub_mulVec, one_mulVec, dotProduct_sub, hev, dotProduct_smul, hvv,
    Complex.real_smul, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.zero_le_real, sub_nonneg] at h0
  exact h0

omit [DecidableEq β] in
/-- The current of `QuantumTransport/Conductor` through the cavity: `I = T (μ_L - μ_R)/(2π)`. -/
theorem landauerCurrent_totalTransmission (S : Matrix (α ⊕ β) (α ⊕ β) ℂ) (μL μR : ℝ)
    {TL TR : ℝ} (hL : 0 < TL) (hR : 0 < TR) :
    landauerCurrent (fun _ => ∑ n, transmissionEigenvalues S n) μL TL μR TR
      = totalTransmission S * (μL - μR) / (2 * π) := by
  rw [landauerCurrent_const _ _ _ hL hR, sum_transmissionEigenvalues]

/-- **The noise of the cavity at zero temperature** is `|V| tr (t t† (1 - t t†))/(2π)`. -/
theorem tendsto_contactNoise_transmissionEigenvalues (S : Matrix (α ⊕ β) (α ⊕ β) ℂ)
    (μL μR : ℝ) :
    Tendsto (fun T => contactNoise (transmissionEigenvalues S) μL μR T) (𝓝[>] 0)
      (𝓝 (|μL - μR| * shotNoiseFactor S / (2 * π))) := by
  rw [← sum_transmissionEigenvalues_mul_one_sub]
  exact tendsto_contactNoise_zero_temperature _ μL μR

omit [DecidableEq α] [DecidableEq β] in
/-- `tr (t t† t t†)` written with the entries of the scattering matrix. -/
private theorem trace_sq_transmissionBlock (S : Matrix (α ⊕ β) (α ⊕ β) ℂ) :
    (transmissionBlock S * (transmissionBlock S)ᴴ
        * (transmissionBlock S * (transmissionBlock S)ᴴ)).trace
      = ∑ i : β, ∑ k : β, ∑ j : α, ∑ l : α, S (.inr i) (.inl j) * conj (S (.inr k) (.inl j))
          * S (.inr k) (.inl l) * conj (S (.inr i) (.inl l)) := by
  set t := transmissionBlock S with ht
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply (M := t * tᴴ)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  simp only [ht, transmissionBlock, conjTranspose_apply, submatrix_apply, Complex.star_def]
  ring

variable {μ : Measure (unitaryGroup (α ⊕ β) ℂ)}

/-- The mean value of `tr (t t† t t†)`, from the fourth moments of the entries. -/
private theorem integral_trace_sq_transmissionBlock (hμ : IsInvariantUnitaryMeasure μ) :
    ∫ U, (transmissionBlock (U : Matrix (α ⊕ β) (α ⊕ β) ℂ)
          * (transmissionBlock (U : Matrix (α ⊕ β) (α ⊕ β) ℂ))ᴴ
        * (transmissionBlock (U : Matrix (α ⊕ β) (α ⊕ β) ℂ)
          * (transmissionBlock (U : Matrix (α ⊕ β) (α ⊕ β) ℂ))ᴴ)).trace ∂μ
      = ((∑ i : β, ∑ k : β, ∑ j : α, ∑ l : α,
          (let N : ℝ := (Fintype.card (α ⊕ β) : ℝ)
          if i = k then (if j = l then 2 / (N * (N + 1)) else 1 / (N * (N + 1)))
          else (if j = l then 1 / (N * (N + 1)) else -1 / (N * (N ^ 2 - 1)))) : ℝ) : ℂ) := by
  simp only [trace_sq_transmissionBlock, ← Fintype.sum_prod_type', Complex.ofReal_sum]
  rw [integral_finsetSum _ fun p _ => hμ.integrable (by fun_prop)]
  refine sum_congr rfl fun p _ => ?_
  rw [hμ.integral_entry_mul_conj]
  simp only [Sum.inr.injEq, Sum.inl.injEq]
  split_ifs <;> rfl

/-- **The mean noise of a chaotic cavity**: `E tr (t t† (1 - t t†)) = N₁²N₂²/(N (N² - 1))`. -/
theorem integral_shotNoiseFactor (hμ : IsInvariantUnitaryMeasure μ) :
    ∫ U, shotNoiseFactor (U : Matrix (α ⊕ β) (α ⊕ β) ℂ) ∂μ
      = (Fintype.card α : ℝ) ^ 2 * (Fintype.card β : ℝ) ^ 2
        / ((Fintype.card (α ⊕ β) : ℝ) * ((Fintype.card (α ⊕ β) : ℝ) ^ 2 - 1)) := by
  have hpt : ∀ S : Matrix (α ⊕ β) (α ⊕ β) ℂ, shotNoiseFactor S = totalTransmission S
      - (transmissionBlock S * (transmissionBlock S)ᴴ
        * (transmissionBlock S * (transmissionBlock S)ᴴ)).trace.re := fun S => by
    rw [shotNoiseFactor, Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re,
      trace_mul_conjTranspose_re]
  have hI : Integrable (fun U : unitaryGroup (α ⊕ β) ℂ =>
      (transmissionBlock (U : Matrix (α ⊕ β) (α ⊕ β) ℂ)
          * (transmissionBlock (U : Matrix (α ⊕ β) (α ⊕ β) ℂ))ᴴ
        * (transmissionBlock (U : Matrix (α ⊕ β) (α ⊕ β) ℂ)
          * (transmissionBlock (U : Matrix (α ⊕ β) (α ⊕ β) ℂ))ᴴ)).trace) μ := by
    simp only [trace_sq_transmissionBlock]
    exact hμ.integrable (by fun_prop)
  have hI1 : Integrable
      (fun U : unitaryGroup (α ⊕ β) ℂ => totalTransmission (U : Matrix (α ⊕ β) (α ⊕ β) ℂ)) μ :=
    hμ.integrable (by fun_prop)
  have hI2 := integral_re hI
  simp only [RCLike.re_to_complex] at hI2
  simp only [hpt]
  rw [integral_sub hI1 (by exact hI.re), integral_totalTransmission hμ, hI2,
    integral_trace_sq_transmissionBlock hμ, Complex.ofReal_re, sum_sum_sum_sum_ite_eq]
  rcases isEmpty_or_nonempty α with _ | _
  · simp
  rcases isEmpty_or_nonempty β with _ | _
  · simp
  have hα : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hβ : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos
  rw [Fintype.card_sum, Nat.cast_add]
  have h1 : (Fintype.card α : ℝ) + Fintype.card β ≠ 0 := by positivity
  have h2 : (Fintype.card α : ℝ) + Fintype.card β + 1 ≠ 0 := by positivity
  have h3 : (Fintype.card α : ℝ) + Fintype.card β - 1 ≠ 0 := by linarith
  have h4 : ((Fintype.card α : ℝ) + Fintype.card β) ^ 2 - 1
      = (Fintype.card α + Fintype.card β - 1) * (Fintype.card α + Fintype.card β + 1) := by ring
  rw [h4]
  field_simp
  ring

/-- **The Fano factor of a chaotic cavity**: the mean noise is the fraction `N₁N₂/(N² - 1)` of
the noise `|V| E T/(2π)` of independent electrons. -/
theorem integral_shotNoiseFactor_div [Nonempty α] [Nonempty β]
    (hμ : IsInvariantUnitaryMeasure μ) :
    (∫ U, shotNoiseFactor (U : Matrix (α ⊕ β) (α ⊕ β) ℂ) ∂μ)
        / ∫ U, totalTransmission (U : Matrix (α ⊕ β) (α ⊕ β) ℂ) ∂μ
      = Fintype.card α * Fintype.card β / ((Fintype.card (α ⊕ β) : ℝ) ^ 2 - 1) := by
  have hα : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hβ : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos
  rw [integral_shotNoiseFactor hμ, integral_totalTransmission hμ]
  set N : ℝ := ((Fintype.card (α ⊕ β) : ℕ) : ℝ) with hN
  have hNab : N = Fintype.card α + Fintype.card β := by
    rw [hN, Fintype.card_sum, Nat.cast_add]
  have h1 : N ≠ 0 := by positivity
  have h3 : N ^ 2 - 1 ≠ 0 := by nlinarith
  have ha : (Fintype.card α : ℝ) ≠ 0 := by positivity
  have hb : (Fintype.card β : ℝ) ≠ 0 := by positivity
  field_simp

/-- **A quarter of the noise of independent electrons**: with `n` channels in each lead the Fano
factor tends to `1/4`. -/
theorem tendsto_fano {ν : ∀ n, Measure (unitaryGroup (Fin n ⊕ Fin n) ℂ)}
    (hν : ∀ n, IsInvariantUnitaryMeasure (ν n)) :
    Tendsto (fun n =>
        (∫ U, shotNoiseFactor (U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ∂(ν n))
          / ∫ U, totalTransmission (U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ∂(ν n))
      atTop (𝓝 (1 / 4)) := by
  have h : Tendsto (fun n : ℕ => 1 / (4 - ((n : ℝ) ^ 2)⁻¹)) atTop (𝓝 (1 / (4 - 0))) := by
    refine tendsto_const_nhds.div (tendsto_const_nhds.sub ?_) (by norm_num)
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by positivity
  have h2 : ((n : ℝ) + n) ^ 2 - 1 ≠ 0 := by nlinarith
  have h3 : 4 - ((n : ℝ) ^ 2)⁻¹ = (((n : ℝ) + n) ^ 2 - 1) / (n : ℝ) ^ 2 := by
    field_simp
    ring
  rw [integral_shotNoiseFactor_div (hν n), Fintype.card_sum, Fintype.card_fin, Nat.cast_add, h3]
  field_simp

end PhysicsMath.QuantumMechanics.QuantumChaos

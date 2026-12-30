module

public import PhysicsMath.Mathematics.UnitaryMoments
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Topology.Algebra.Order.Field

/-!
# The conductance of a chaotic cavity

A cavity is connected to two leads with `N₁` and `N₂` channels, `N = N₁ + N₂`. Its scattering
matrix `S` is a random unitary `N × N` matrix (Dyson's circular ensembles): without time reversal
symmetry `S = U`, and with it `S = U Uᵀ`, where `U` has a distribution on the unitary group that
is invariant under multiplication from both sides. The total transmission
`T = ∑_{i ∈ 2, j ∈ 1} |S_ij|²` is the conductance in units of `e²/h` per spin (`CavityNoise`).

* Without time reversal symmetry `E T = N₁N₂/N` and `Var T = N₁²N₂²/(N²(N² - 1))`, which tends
  to `1/16` for large cavities with `N₁ = N₂`: **universal conductance fluctuations**.
* With it `E |S_ij|² = (1 + δ_ij)/(N + 1)`, and `E T = N₁N₂/(N + 1)` is smaller: **weak
  localization**. A magnetic field, which breaks the symmetry, increases the mean conductance.

## Physical assumptions
Coherent elastic scattering of non-interacting electrons, and that the scattering matrix of a
chaotic cavity behaves like a random matrix of one of the circular ensembles. The latter is a
**statistical assumption**, an input (conjectured for cavities whose classical motion is chaotic,
with ideal leads, not proved). Everything that follows from it is exact.

## Main definitions
- `totalTransmission S`

## Main results
- `integral_totalTransmission`, `integral_sq_totalTransmission_sub`,
  `tendsto_variance_totalTransmission`
- `circularOrthogonal_symmetric`, `integral_sq_norm_circularOrthogonal`,
  `integral_totalTransmission_circularOrthogonal`, `tendsto_weakLocalization`

## Not covered
The variance with time reversal symmetry; the distribution of the conductance; the symplectic
ensemble; tunnel barriers and dephasing; the crossover in a magnetic field.

## References
- F. J. Dyson, *Statistical Theory of the Energy Levels of Complex Systems. I*, J. Math. Phys.
  **3**, 140 (1962)
- H. U. Baranger, P. A. Mello, *Mesoscopic transport through chaotic cavities: A random S-matrix
  theory approach*, Phys. Rev. Lett. **73**, 142 (1994)
- R. A. Jalabert, J.-L. Pichard, C. W. J. Beenakker, *Universal Quantum Signatures of Chaos in
  Ballistic Transport*, Europhys. Lett. **27**, 255 (1994)
- C. W. J. Beenakker, *Random-matrix theory of quantum transport*, Rev. Mod. Phys. **69**, 731
  (1997)
-/

@[expose] public section

open MeasureTheory Matrix Finset Filter PhysicsMath.Mathematics
open scoped Topology ComplexConjugate

namespace PhysicsMath.QuantumMechanics.QuantumChaos

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The **total transmission** `∑_{i ∈ 2, j ∈ 1} |S_ij|²` from the lead `α` into the lead `β`. -/
noncomputable def totalTransmission (S : Matrix (α ⊕ β) (α ⊕ β) ℂ) : ℝ :=
  ∑ i : β, ∑ j : α, ‖S (.inr i) (.inl j)‖ ^ 2

/-- A sum over two indices of a function that only depends on whether they are equal. -/
theorem sum_sum_ite_eq {γ : Type*} [Fintype γ] [DecidableEq γ] (a b : ℝ) :
    ∑ i : γ, ∑ k : γ, (if i = k then a else b)
      = Fintype.card γ * (a + (Fintype.card γ - 1) * b) := by
  have h : ∀ i : γ, ∑ k : γ, (if i = k then a else b) = a + (Fintype.card γ - 1) * b := by
    intro i
    have e : ∀ k : γ, (if i = k then a else b) = b + if i = k then a - b else 0 := fun k => by
      split_ifs <;> ring
    simp only [e, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq, mem_univ,
      ite_true]
    ring
  simp only [h, sum_const, card_univ, nsmul_eq_mul]

variable {μ : Measure (unitaryGroup (α ⊕ β) ℂ)}

@[fun_prop]
theorem continuous_totalTransmission_coe :
    Continuous fun U : unitaryGroup (α ⊕ β) ℂ =>
      totalTransmission (U : Matrix (α ⊕ β) (α ⊕ β) ℂ) := by
  unfold totalTransmission
  fun_prop

/-! ### Without time reversal symmetry -/

/-- **The mean conductance** without time reversal symmetry: `E T = N₁N₂/N`. -/
theorem integral_totalTransmission (hμ : IsInvariantUnitaryMeasure μ) :
    ∫ U, totalTransmission (U : Matrix (α ⊕ β) (α ⊕ β) ℂ) ∂μ
      = Fintype.card α * Fintype.card β / Fintype.card (α ⊕ β) := by
  unfold totalTransmission
  rw [integral_finsetSum _ fun i _ => hμ.integrable (by fun_prop)]
  have h : ∀ i : β, ∫ U, ∑ j : α, ‖(U : Matrix (α ⊕ β) (α ⊕ β) ℂ) (.inr i) (.inl j)‖ ^ 2 ∂μ
      = ∑ _j : α, (Fintype.card (α ⊕ β) : ℝ)⁻¹ := fun i => by
    rw [integral_finsetSum _ fun j _ => hμ.integrable (by fun_prop)]
    exact sum_congr rfl fun j _ => hμ.integral_sq_norm_entry _ _
  simp only [h, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- `E T² = N₁²N₂²/(N² - 1)`. -/
theorem integral_sq_totalTransmission (hμ : IsInvariantUnitaryMeasure μ) :
    ∫ U, totalTransmission (U : Matrix (α ⊕ β) (α ⊕ β) ℂ) ^ 2 ∂μ
      = (Fintype.card α : ℝ) ^ 2 * (Fintype.card β : ℝ) ^ 2
        / ((Fintype.card (α ⊕ β) : ℝ) ^ 2 - 1) := by
  have h : ∀ U : unitaryGroup (α ⊕ β) ℂ,
      totalTransmission (U : Matrix (α ⊕ β) (α ⊕ β) ℂ) ^ 2
        = ∑ i : β, ∑ k : β, ∑ j : α, ∑ l : α,
          ‖(U : Matrix (α ⊕ β) (α ⊕ β) ℂ) (.inr i) (.inl j)‖ ^ 2
            * ‖(U : Matrix (α ⊕ β) (α ⊕ β) ℂ) (.inr k) (.inl l)‖ ^ 2 := fun U => by
    rw [totalTransmission, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => sum_mul_sum _ _ _ _
  have hint : ∀ (i k : β) (j l : α), Integrable (fun U : unitaryGroup (α ⊕ β) ℂ =>
      ‖(U : Matrix (α ⊕ β) (α ⊕ β) ℂ) (.inr i) (.inl j)‖ ^ 2
        * ‖(U : Matrix (α ⊕ β) (α ⊕ β) ℂ) (.inr k) (.inl l)‖ ^ 2) μ :=
    fun i k j l => hμ.integrable (by fun_prop)
  have hsum : ∫ U, totalTransmission (U : Matrix (α ⊕ β) (α ⊕ β) ℂ) ^ 2 ∂μ
      = ∑ i : β, ∑ k : β, ∑ j : α, ∑ l : α,
        ∫ U, ‖(U : Matrix (α ⊕ β) (α ⊕ β) ℂ) (.inr i) (.inl j)‖ ^ 2
          * ‖(U : Matrix (α ⊕ β) (α ⊕ β) ℂ) (.inr k) (.inl l)‖ ^ 2 ∂μ := by
    simp only [h]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hint i k j l]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hint i k j l]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hint i k j l]
    exact sum_congr rfl fun j _ => integral_finsetSum _ fun l _ => hint i k j l
  rw [hsum]
  set N : ℝ := ((Fintype.card (α ⊕ β) : ℕ) : ℝ) with hN
  have hentry : ∀ (i k : β) (j l : α),
      ∫ U, ‖(U : Matrix (α ⊕ β) (α ⊕ β) ℂ) (.inr i) (.inl j)‖ ^ 2
          * ‖(U : Matrix (α ⊕ β) (α ⊕ β) ℂ) (.inr k) (.inl l)‖ ^ 2 ∂μ
        = if i = k then (if j = l then 2 / (N * (N + 1)) else 1 / (N * (N + 1)))
          else (if j = l then 1 / (N * (N + 1)) else 1 / (N ^ 2 - 1)) := fun i k j l => by
    rw [hμ.integral_sq_norm_entry_mul]
    simp only [Sum.inr.injEq, Sum.inl.injEq, ← hN]
    split_ifs <;> rfl
  have hinner : ∀ i k : β, ∑ j : α, ∑ l : α,
      ∫ U, ‖(U : Matrix (α ⊕ β) (α ⊕ β) ℂ) (.inr i) (.inl j)‖ ^ 2
          * ‖(U : Matrix (α ⊕ β) (α ⊕ β) ℂ) (.inr k) (.inl l)‖ ^ 2 ∂μ
      = if i = k then Fintype.card α * (2 / (N * (N + 1))
          + (Fintype.card α - 1) * (1 / (N * (N + 1))))
        else Fintype.card α * (1 / (N * (N + 1))
          + (Fintype.card α - 1) * (1 / (N ^ 2 - 1))) := fun i k => by
    simp only [hentry]
    split_ifs <;> exact sum_sum_ite_eq _ _
  simp only [hinner]
  rw [sum_sum_ite_eq]
  rcases isEmpty_or_nonempty α with _ | _
  · simp
  rcases isEmpty_or_nonempty β with _ | _
  · simp
  have hα : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hβ : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hNab : N = Fintype.card α + Fintype.card β := by
    rw [hN, Fintype.card_sum, Nat.cast_add]
  have h1 : N ≠ 0 := by positivity
  have h2 : N + 1 ≠ 0 := by positivity
  have h3 : N ^ 2 - 1 ≠ 0 := by nlinarith
  have h4 : N - 1 ≠ 0 := by linarith
  have h5 : N ^ 2 - 1 = (N - 1) * (N + 1) := by ring
  rw [h5]
  field_simp
  rw [hNab]
  ring

/-- **Universal conductance fluctuations**: without time reversal symmetry
`Var T = N₁²N₂²/(N²(N² - 1))`. -/
theorem integral_sq_totalTransmission_sub (hμ : IsInvariantUnitaryMeasure μ) :
    ∫ U, (totalTransmission (U : Matrix (α ⊕ β) (α ⊕ β) ℂ)
        - ∫ V, totalTransmission (V : Matrix (α ⊕ β) (α ⊕ β) ℂ) ∂μ) ^ 2 ∂μ
      = (Fintype.card α : ℝ) ^ 2 * (Fintype.card β : ℝ) ^ 2
        / ((Fintype.card (α ⊕ β) : ℝ) ^ 2 * ((Fintype.card (α ⊕ β) : ℝ) ^ 2 - 1)) := by
  have := hμ.isProbabilityMeasure
  set t := ∫ V, totalTransmission (V : Matrix (α ⊕ β) (α ⊕ β) ℂ) ∂μ with ht
  have i1 : Integrable
      (fun U : unitaryGroup (α ⊕ β) ℂ => totalTransmission (U : Matrix (α ⊕ β) (α ⊕ β) ℂ)) μ :=
    hμ.integrable (by fun_prop)
  have i2 : Integrable (fun U : unitaryGroup (α ⊕ β) ℂ =>
      totalTransmission (U : Matrix (α ⊕ β) (α ⊕ β) ℂ) ^ 2) μ :=
    hμ.integrable (by fun_prop)
  have e : ∀ x : ℝ, (x - t) ^ 2 = x ^ 2 - 2 * t * x + t ^ 2 := fun x => by ring
  simp only [e]
  have i3 : Integrable (fun U : unitaryGroup (α ⊕ β) ℂ =>
      totalTransmission (U : Matrix (α ⊕ β) (α ⊕ β) ℂ) ^ 2
        - 2 * t * totalTransmission (U : Matrix (α ⊕ β) (α ⊕ β) ℂ)) μ :=
    i2.sub (i1.const_mul _)
  rw [integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _), integral_const_mul,
    integral_const, probReal_univ, one_smul, ← ht, integral_sq_totalTransmission hμ, ht,
    integral_totalTransmission hμ]
  rcases isEmpty_or_nonempty α with _ | _
  · simp
  rcases isEmpty_or_nonempty β with _ | _
  · simp
  have hα : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hβ : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos
  set N : ℝ := ((Fintype.card (α ⊕ β) : ℕ) : ℝ) with hN
  have hNab : N = Fintype.card α + Fintype.card β := by
    rw [hN, Fintype.card_sum, Nat.cast_add]
  have h1 : N ≠ 0 := by positivity
  have h3 : N ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

/-- **The fluctuations of the conductance do not depend on the size of the cavity**: with `n`
channels in each lead the variance of `T` tends to `1/16`. -/
theorem tendsto_variance_totalTransmission
    {ν : ∀ n, Measure (unitaryGroup (Fin n ⊕ Fin n) ℂ)}
    (hν : ∀ n, IsInvariantUnitaryMeasure (ν n)) :
    Tendsto (fun n => ∫ U, (totalTransmission (U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
        - ∫ V, totalTransmission (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ∂(ν n)) ^ 2
          ∂(ν n)) atTop (𝓝 (1 / 16)) := by
  have h : Tendsto (fun n : ℕ => 1 / (16 - 4 * ((n : ℝ) ^ 2)⁻¹)) atTop (𝓝 (1 / (16 - 4 * 0))) := by
    refine tendsto_const_nhds.div (tendsto_const_nhds.sub (Tendsto.const_mul 4 ?_)) (by norm_num)
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by positivity
  have h2 : ((n : ℝ) + n) ^ 2 - 1 ≠ 0 := by nlinarith
  have h3 : 16 - 4 * ((n : ℝ) ^ 2)⁻¹ = 4 * (((n : ℝ) + n) ^ 2 - 1) / (n : ℝ) ^ 2 := by
    field_simp
    ring
  rw [integral_sq_totalTransmission_sub (hν n), Fintype.card_sum, Fintype.card_fin, Nat.cast_add,
    h3]
  field_simp
  ring

/-! ### With time reversal symmetry -/

/-- The matrix `S = U Uᵀ` is symmetric and unitary: a scattering matrix with time reversal
symmetry (`scattering_symmetric_iff`). -/
theorem circularOrthogonal_symmetric {γ : Type*} [Fintype γ] [DecidableEq γ]
    (U : unitaryGroup γ ℂ) :
    ((U : Matrix γ γ ℂ) * (U : Matrix γ γ ℂ)ᵀ)ᵀ = (U : Matrix γ γ ℂ) * (U : Matrix γ γ ℂ)ᵀ
      ∧ (U : Matrix γ γ ℂ) * (U : Matrix γ γ ℂ)ᵀ ∈ unitaryGroup γ ℂ :=
  ⟨by rw [transpose_mul, transpose_transpose],
    mul_mem U.2 (transpose_mem_unitaryGroup_iff.2 U.2)⟩

omit [Fintype α] [Fintype β] in
/-- **Coherent backscattering**: with time reversal symmetry `E |S_ij|² = (1 + δ_ij)/(N + 1)`,
so the reflection into the channel of arrival is twice as probable as into any other one. -/
theorem integral_sq_norm_circularOrthogonal {γ : Type*} [Fintype γ] [DecidableEq γ]
    {μ : Measure (unitaryGroup γ ℂ)} (hμ : IsInvariantUnitaryMeasure μ) (i j : γ) :
    ∫ U, ‖((U : Matrix γ γ ℂ) * (U : Matrix γ γ ℂ)ᵀ) i j‖ ^ 2 ∂μ
      = (1 + if i = j then 1 else 0) / (Fintype.card γ + 1) := by
  have hN : (Fintype.card γ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨i⟩).ne'
  set A : γ → γ → ℂ := fun k l => ∫ U, (U : Matrix γ γ ℂ) i k * (U : Matrix γ γ ℂ) j k
    * conj ((U : Matrix γ γ ℂ) i l * (U : Matrix γ γ ℂ) j l) ∂μ with hA
  have hint : ∀ k l, Integrable (fun U : unitaryGroup γ ℂ =>
      (U : Matrix γ γ ℂ) i k * (U : Matrix γ γ ℂ) j k
        * conj ((U : Matrix γ γ ℂ) i l * (U : Matrix γ γ ℂ) j l)) μ :=
    fun k l => hμ.integrable (by fun_prop)
  have hexp : ∀ U : unitaryGroup γ ℂ,
      ((‖((U : Matrix γ γ ℂ) * (U : Matrix γ γ ℂ)ᵀ) i j‖ ^ 2 : ℝ) : ℂ)
        = ∑ k, ∑ l, (U : Matrix γ γ ℂ) i k * (U : Matrix γ γ ℂ) j k
          * conj ((U : Matrix γ γ ℂ) i l * (U : Matrix γ γ ℂ) j l) := fun U => by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', Matrix.mul_apply, map_sum, sum_mul_sum]
    rfl
  have hdiag : ∀ k, A k k
      = (((1 + if i = j then 1 else 0)
        / (Fintype.card γ * (Fintype.card γ + 1)) : ℝ) : ℂ) := fun k => by
    rw [← hμ.integral_sq_norm_column_mul i j k, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun U => ?_)
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_mul]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [hexp]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
  have h : ∀ k, ∫ U, ∑ l, (U : Matrix γ γ ℂ) i k * (U : Matrix γ γ ℂ) j k
      * conj ((U : Matrix γ γ ℂ) i l * (U : Matrix γ γ ℂ) j l) ∂μ = A k k := fun k => by
    rw [integral_finsetSum _ fun l _ => hint k l]
    exact Fintype.sum_eq_single k fun l hl =>
      hμ.integral_entry_mul_conj_of_ne_column i j hl.symm
  simp only [h, hdiag, sum_const, card_univ, nsmul_eq_mul]
  have hN' : (Fintype.card γ : ℂ) ≠ 0 := by exact_mod_cast hN
  push_cast
  field_simp

/-- **Weak localization**: with time reversal symmetry `E T = N₁N₂/(N + 1)`. -/
theorem integral_totalTransmission_circularOrthogonal (hμ : IsInvariantUnitaryMeasure μ) :
    ∫ U, totalTransmission ((U : Matrix (α ⊕ β) (α ⊕ β) ℂ)
        * (U : Matrix (α ⊕ β) (α ⊕ β) ℂ)ᵀ) ∂μ
      = Fintype.card α * Fintype.card β / (Fintype.card (α ⊕ β) + 1) := by
  have hint : ∀ (i : β) (j : α), Integrable (fun U : unitaryGroup (α ⊕ β) ℂ =>
      ‖((U : Matrix (α ⊕ β) (α ⊕ β) ℂ) * (U : Matrix (α ⊕ β) (α ⊕ β) ℂ)ᵀ) (.inr i) (.inl j)‖
        ^ 2) μ := fun i j => by
    refine hμ.integrable ?_
    simp only [Matrix.mul_apply, transpose_apply]
    fun_prop
  unfold totalTransmission
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp only [integral_finsetSum _ fun j _ => hint _ j, integral_sq_norm_circularOrthogonal hμ,
    reduceCtorEq, ite_false, add_zero, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **A magnetic field increases the mean conductance**, by `N₁N₂/(N (N + 1))`, which tends to
`1/4` for large cavities with `n` channels in each lead. -/
theorem tendsto_weakLocalization
    {ν : ∀ n, Measure (unitaryGroup (Fin n ⊕ Fin n) ℂ)}
    (hν : ∀ n, IsInvariantUnitaryMeasure (ν n)) :
    Tendsto (fun n =>
        (∫ U, totalTransmission (U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ∂(ν n))
          - ∫ U, totalTransmission ((U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
            * (U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ᵀ) ∂(ν n))
      atTop (𝓝 (1 / 4)) := by
  have h : Tendsto (fun n : ℕ => 1 / (4 + 2 * (n : ℝ)⁻¹)) atTop (𝓝 (1 / (4 + 2 * 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add
      (Tendsto.const_mul 2 (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)))
      (by norm_num)
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : (n : ℝ) + n ≠ 0 := by positivity
  have h2 : (n : ℝ) + n + 1 ≠ 0 := by positivity
  have h3 : 4 * (n : ℝ) + 2 ≠ 0 := by positivity
  rw [integral_totalTransmission (hν n), integral_totalTransmission_circularOrthogonal (hν n),
    Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  field_simp
  ring

end PhysicsMath.QuantumMechanics.QuantumChaos

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PhysicsMath.Mathematics.OrthogonalFamilyBound
public import PhysicsMath.StatisticalMechanics.ClosedQuantumSystems.EquilibriumState

/-!
# Equilibration on average (Reimann)

The expectation value `Tr (ρ t A)` of an isolated system with many occupied energies is close to
its equilibrium value `Tr (ω A)` at almost all times: the time average of
`|Tr (ρ t A) - Tr (ω A)|²` is at most `D ‖A‖² / d_eff`, where `D` is the largest number of pairs of
energies with the same difference (`D = 1` for nondegenerate gaps) and `d_eff = 1/∑_E p_E²`.

## Physical assumptions
The von Neumann equation with a time-independent Hamiltonian. That few pairs of energies have the
same difference is a property of the Hamiltonian, not a postulate.

## Main definitions
- `HasNondegenerateGaps Ham`: `E - E' = F - F' ≠ 0` only if `E = F` and `E' = F'`
- `GapMultiplicityLE Ham D`: no nonzero gap occurs more than `D` times

## Main results
- `tendsto_meanSquare_deviation`: the mean square deviation has a limit
- `meanSquare_deviation_le`: it is at most `D ‖A‖² / d_eff` (Short and Farrelly)
- `reimann`: for nondegenerate gaps it is at most `‖A‖² / d_eff`
- `reimann_purity`, `reimann_purity_ofState`: and at most `‖A‖² Tr ω²` for energies without
  degeneracy and for pure states
- `meanSquare_deviation_eq_sum`: for energies without degeneracy and nondegenerate gaps the limit
  is `∑_{m≠n} |ρ_mn|² |A_nm|²`
- `limsup_fraction_deviation_le`: **most times**: the fraction of the times with a deviation of at
  least `ε` is at most `D ‖A‖² / (ε² d_eff)`
- `timeAverage_sq_deviation_le`: a bound for finite times

The observable `A` may be any operator.

## Not covered
How long equilibration takes in a concrete system (the bound for finite times uses the smallest
difference of gaps, which is tiny for a large system); systems of infinite size; whether the value
`Tr (ω A)` is the thermal one (see `Thermalization`); exponential concentration.

## References
- P. Reimann, *Foundation of statistical mechanics under experimentally realistic conditions*,
  Phys. Rev. Lett. **101**, 190403 (2008)
- N. Linden, S. Popescu, A. J. Short, A. Winter, *Quantum mechanical evolution towards thermal
  equilibrium*, Phys. Rev. E **79**, 061103 (2009)
- A. J. Short, *Equilibration of quantum systems and subsystems*, New J. Phys. **13**, 053009
  (2011)
- A. J. Short, T. C. Farrelly, *Quantum equilibration in finite time*, New J. Phys. **14**, 013063
  (2012)
-/

@[expose] public section

open Filter MeasureTheory Set InnerProductSpace
open scoped InnerProductSpace Topology

namespace PhysicsMath.StatisticalMechanics.ClosedQuantumSystems

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.QuantumMechanics.MixedStates.DensityOperator
open PhysicsMath.QuantumMechanics.Entropy
open PhysicsMath.StatisticalMechanics.LinearResponse PhysicsMath.Mathematics
open PhysicsMath.QuantumMechanics.Entropy (energyBasis apply_energyBasis)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable (ħ : ℝ) (Ham : Observable H)

/-- **Nondegenerate gaps**: two different pairs of energies never have the same difference. The
energies themselves may be degenerate. -/
def HasNondegenerateGaps : Prop :=
  ∀ E ∈ energies Ham, ∀ E' ∈ energies Ham, ∀ F ∈ energies Ham, ∀ F' ∈ energies Ham,
    E ≠ E' → E - E' = F - F' → E = F ∧ E' = F'

/-- No nonzero gap `g = E - E'` occurs for more than `D` pairs of energies. -/
def GapMultiplicityLE (D : ℕ) : Prop :=
  ∀ g : ℝ, ((energies Ham).offDiag.filter fun p => p.1 - p.2 = g).card ≤ D

theorem HasNondegenerateGaps.gapMultiplicityLE (h : HasNondegenerateGaps Ham) :
    GapMultiplicityLE Ham 1 := by
  intro g
  refine Finset.card_le_one.mpr fun p hp q hq => ?_
  rw [Finset.mem_filter, Finset.mem_offDiag] at hp hq
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hp
  obtain ⟨⟨h5, h6, _⟩, h7⟩ := hq
  obtain ⟨ha, hb⟩ := h _ h1 _ h2 _ h5 _ h6 h3 (h4.trans h7.symm)
  exact Prod.ext ha hb

/-- The gaps are not degenerate if neither the energies nor their differences are, as a list
with one entry for each eigenvector. This holds for almost all lists of energies, see
`Mathematics.ae_injective_and_sub_ne_sub`. -/
theorem hasNondegenerateGaps_of_energy
    (h : ∀ a b c e, a ≠ b → energy Ham a - energy Ham b = energy Ham c - energy Ham e →
      a = c ∧ b = e) : HasNondegenerateGaps Ham := by
  intro E hE E' hE' F hF F' hF' hne hgap
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hE
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hE'
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hF
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hF'
  obtain ⟨h1, h2⟩ := h a b c e (fun hab => hne (by rw [hab])) hgap
  exact ⟨by rw [h1], by rw [h2]⟩

/-! ### The matrix elements between different energies -/

section
variable {ι : Type*} [Fintype ι]

/-- An operator acting on every component of a family of vectors. -/
noncomputable def componentwise (A : H →L[ℂ] H) :
    PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ fun _ : ι => H).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i => A ∘L PiLp.proj 2 (fun _ : ι => H) i

omit [Fintype ι] [FiniteDimensional ℂ H] [CompleteSpace H] in
theorem componentwise_apply (A : H →L[ℂ] H) (x : PiLp 2 (fun _ : ι => H)) (i : ι) :
    componentwise A x i = A (x i) := rfl

omit [FiniteDimensional ℂ H] in
theorem adjoint_componentwise (A : H →L[ℂ] H) :
    (componentwise (ι := ι) A).adjoint = componentwise A.adjoint := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_).symm
  simp only [PiLp.inner_apply, componentwise_apply, ContinuousLinearMap.adjoint_inner_left]

end

/-- **The matrix elements between the energies are small**: for operators `A k` with
`∑ k ‖A k x‖² ≤ M ‖x‖²` and the same for the adjoints,
`∑_{k,E,F} |Tr (P_E ρ P_F A k)|² ≤ M ∑_E p_E²`. -/
theorem sum_sq_norm_tr_block_le (ρ : DensityOperator H) {κ : Type*} [Fintype κ]
    (A : κ → H →L[ℂ] H) {M : ℝ} (hA : ∀ x, ∑ k, ‖A k x‖ ^ 2 ≤ M * ‖x‖ ^ 2)
    (hA' : ∀ x, ∑ k, ‖(A k).adjoint x‖ ^ 2 ≤ M * ‖x‖ ^ 2) :
    ∑ k, ∑ E ∈ energies Ham, ∑ F ∈ energies Ham,
        ‖tr (eigenProj Ham E * ρ.op * eigenProj Ham F * A k)‖ ^ 2
      ≤ M * ∑ E ∈ energies Ham, population Ham ρ E ^ 2 := by
  set v := ρ.eigenvectorBasis with hv
  set l := ρ.eigenvalues with hl
  have hl0 : ∀ i, 0 ≤ l i := ρ.eigenvalues_nonneg
  set X : ℝ → PiLp 2 (fun _ : Fin (Module.finrank ℂ H) => H) :=
    fun E => WithLp.toLp 2 fun i => (Real.sqrt (l i) : ℂ) • eigenProj Ham E (v i) with hX
  have hsq : ∀ i, (Real.sqrt (l i) : ℂ) * Real.sqrt (l i) = l i := fun i => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hl0 i)]
  have hinner : ∀ (B : H →L[ℂ] H) (E F : ℝ), ⟪X F, componentwise B (X E)⟫_ℂ
      = tr (eigenProj Ham E * ρ.op * eigenProj Ham F * B) := by
    intro B E F
    have h1 : tr (eigenProj Ham E * ρ.op * eigenProj Ham F * B)
        = tr (ρ.op * (eigenProj Ham F * B * eigenProj Ham E)) := by
      rw [mul_assoc, mul_assoc, tr_mul_comm]
      simp only [mul_assoc]
    rw [h1, tr_mul_comm, tr_eq_sum_inner v, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ρ.op (v i) = (l i : ℂ) • v i := ρ.op_apply_eigenvectorBasis i
    simp only [hX, componentwise_apply, map_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, mul_apply_eq_comp, h2, inner_eigenProj_left, ← hsq i, mul_assoc]
  have horth : (energies Ham : Set ℝ).Pairwise fun E F => ⟪X E, X F⟫_ℂ = 0 := by
    intro E _ F _ hEF
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : eigenProj Ham E (eigenProj Ham F (v i)) = 0 := by
      rw [← mul_apply_eq_comp, eigenProj_mul_eigenProj, ite_eq_right hEF, zero_apply]
    simp only [hX, inner_smul_left, inner_smul_right, inner_eigenProj_left, h0, inner_zero_right,
      mul_zero]
  have hnorm : ∀ E, ‖X E‖ ^ 2 = population Ham ρ E := by
    intro E
    have h := hinner 1 E E
    have h1 : componentwise (ι := Fin (Module.finrank ℂ H)) (1 : H →L[ℂ] H) (X E) = X E := by
      ext i
      rfl
    have h2 : tr (eigenProj Ham E * ρ.op * eigenProj Ham E) = population Ham ρ E := by
      rw [← tr_mul_eigenProj, tr_mul_comm, ← mul_assoc, eigenProj_mul_self, tr_mul_comm]
    rw [h1, mul_one, h2, inner_self_eq_norm_sq_to_K] at h
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_pow]
    exact h
  have hbound : ∀ (B : κ → H →L[ℂ] H), (∀ x, ∑ k, ‖B k x‖ ^ 2 ≤ M * ‖x‖ ^ 2) →
      ∀ x : PiLp 2 (fun _ : Fin (Module.finrank ℂ H) => H),
        ∑ k, ‖componentwise (B k) x‖ ^ 2 ≤ M * ‖x‖ ^ 2 := by
    intro B hB x
    simp only [PiLp.norm_sq_eq_of_L2, componentwise_apply]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hB _
  have h := sum_sq_norm_inner_orthogonal_le (energies Ham) X horth
    (fun k => componentwise (A k)) (M := M) (hbound A hA) (fun x => by
      simp only [adjoint_componentwise]
      exact hbound (fun k => (A k).adjoint) hA' x)
  simpa only [hinner, hnorm] using h

/-- For one operator: `∑_{E,F} |Tr (P_E ρ P_F A)|² ≤ ‖A‖² ∑_E p_E²`. -/
theorem sum_sq_norm_tr_block_le_opNorm (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    ∑ p ∈ (energies Ham).offDiag, ‖tr (eigenProj Ham p.1 * ρ.op * eigenProj Ham p.2 * A)‖ ^ 2
      ≤ ‖A‖ ^ 2 * ∑ E ∈ energies Ham, population Ham ρ E ^ 2 := by
  have hA : ∀ B : H →L[ℂ] H, ‖B‖ = ‖A‖ → ∀ x : H,
      ∑ _k : Unit, ‖B x‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := fun B hB x => by
    rw [Fintype.sum_unique, ← mul_pow, ← hB]
    exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm x) 2
  have h := sum_sq_norm_tr_block_le Ham ρ (fun _ : Unit => A) (M := ‖A‖ ^ 2) (hA A rfl)
    (hA A.adjoint (ContinuousLinearMap.adjoint.norm_map A))
  rw [Fintype.sum_unique] at h
  refine le_trans ?_ h
  rw [← Finset.sum_product']
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => sq_nonneg _
  rw [Finset.mem_offDiag] at hp
  exact Finset.mem_product.mpr ⟨hp.1, hp.2.1⟩

/-! ### The deviation from equilibrium -/

/-- The deviation from equilibrium is the sum of the oscillating terms:
`Tr (ρ t A) - Tr (ω A) = ∑_{E≠F} e^{-i(E-F)t/ħ} Tr (P_E ρ P_F A)`. -/
theorem tr_evolve_sub_equilibrium (ρ : DensityOperator H) (A : H →L[ℂ] H) (t : ℝ) :
    tr (evolve ħ (fun _ => Ham) ρ.op t * A) - tr ((equilibriumState Ham ρ).op * A)
      = ∑ p ∈ (energies Ham).offDiag, oscillation (gapFreq ħ p) t
          * tr (eigenProj Ham p.1 * ρ.op * eigenProj Ham p.2 * A) := by
  rw [sub_eq_iff_eq_add, evolve_eq_sum, Finset.sum_mul, tr_sum]
  simp only [smul_mul_assoc, tr_smul]
  rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _), add_comm,
    Finset.sum_diag]
  congr 1
  change _ = tr (dephase Ham ρ.op * A)
  rw [dephase, Finset.sum_mul, tr_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [gapFreq, sub_self, zero_div, oscillation_zero_left, one_mul]

/-- **The mean square deviation from equilibrium has a limit.** -/
theorem tendsto_meanSquare_deviation (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    Tendsto (timeAverage fun t => ‖tr (evolve ħ (fun _ => Ham) ρ.op t * A)
        - tr ((equilibriumState Ham ρ).op * A)‖ ^ 2) atTop
      (𝓝 (meanSquare (energies Ham).offDiag (gapFreq ħ)
        fun p => tr (eigenProj Ham p.1 * ρ.op * eigenProj Ham p.2 * A))) := by
  simp only [tr_evolve_sub_equilibrium]
  exact tendsto_timeAverage_sq_norm_sum _ _ _

/-- If no gap occurs more than `D` times, the mean square of `∑_{E≠F} e^{-i(E-F)t/ħ} c_EF` has a
limit of at most `D ∑ |c_EF|²`. -/
theorem meanSquare_gapFreq_le (hħ : ħ ≠ 0) {D : ℕ} (hD : GapMultiplicityLE Ham D)
    (c : ℝ × ℝ → ℂ) :
    meanSquare (energies Ham).offDiag (gapFreq ħ) c
      ≤ D * ∑ p ∈ (energies Ham).offDiag, ‖c p‖ ^ 2 := by
  refine meanSquare_le _ _ _ fun p _ => ?_
  have h : ∀ q : ℝ × ℝ, gapFreq ħ q = gapFreq ħ p ↔ q.1 - q.2 = p.1 - p.2 := fun q => by
    rw [gapFreq, gapFreq, div_left_inj₀ hħ]
    constructor <;> intro h <;> linarith
  simp only [h]
  exact hD _

/-- The limit is at most `D ‖A‖² / d_eff` if no gap occurs more than `D` times. -/
theorem meanSquare_le_of_gapMultiplicity (hħ : ħ ≠ 0) {D : ℕ} (hD : GapMultiplicityLE Ham D)
    (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    meanSquare (energies Ham).offDiag (gapFreq ħ)
        (fun p => tr (eigenProj Ham p.1 * ρ.op * eigenProj Ham p.2 * A))
      ≤ D * ‖A‖ ^ 2 / effectiveDim Ham ρ := by
  rw [effectiveDim, div_inv_eq_mul, mul_assoc]
  exact (meanSquare_gapFreq_le ħ Ham hħ hD _).trans
    (mul_le_mul_of_nonneg_left (sum_sq_norm_tr_block_le_opNorm Ham ρ A) (Nat.cast_nonneg D))

/-- **Equilibration on average** (Short and Farrelly): if no gap occurs more than `D` times, the
time average of `|Tr (ρ t A) - Tr (ω A)|²` tends to a limit of at most `D ‖A‖² / d_eff`. -/
theorem meanSquare_deviation_le (hħ : ħ ≠ 0) {D : ℕ} (hD : GapMultiplicityLE Ham D)
    (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    ∃ L ≤ D * ‖A‖ ^ 2 / effectiveDim Ham ρ,
      Tendsto (timeAverage fun t => ‖tr (evolve ħ (fun _ => Ham) ρ.op t * A)
        - tr ((equilibriumState Ham ρ).op * A)‖ ^ 2) atTop (𝓝 L) :=
  ⟨_, meanSquare_le_of_gapMultiplicity ħ Ham hħ hD ρ A, tendsto_meanSquare_deviation ħ Ham ρ A⟩

/-- **Reimann's theorem**: for nondegenerate gaps the mean square deviation is at most
`‖A‖² / d_eff`. -/
theorem reimann (hħ : ħ ≠ 0) (hgap : HasNondegenerateGaps Ham) (ρ : DensityOperator H)
    (A : H →L[ℂ] H) :
    ∃ L ≤ ‖A‖ ^ 2 / effectiveDim Ham ρ,
      Tendsto (timeAverage fun t => ‖tr (evolve ħ (fun _ => Ham) ρ.op t * A)
        - tr ((equilibriumState Ham ρ).op * A)‖ ^ 2) atTop (𝓝 L) := by
  have h := meanSquare_deviation_le ħ Ham hħ hgap.gapMultiplicityLE ρ A
  rwa [Nat.cast_one, one_mul] at h

/-- **Reimann's theorem** for energies without degeneracy: the mean square deviation is at most
`‖A‖² Tr ω²`. -/
theorem reimann_purity (hħ : ħ ≠ 0) (hgap : HasNondegenerateGaps Ham)
    (hinj : Function.Injective (energy Ham)) (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    ∃ L ≤ ‖A‖ ^ 2 * (equilibriumState Ham ρ).purity,
      Tendsto (timeAverage fun t => ‖tr (evolve ħ (fun _ => Ham) ρ.op t * A)
        - tr ((equilibriumState Ham ρ).op * A)‖ ^ 2) atTop (𝓝 L) := by
  have h := reimann ħ Ham hħ hgap ρ A
  rwa [effectiveDim, div_inv_eq_mul, ← purity_equilibriumState_of_injective Ham ρ hinj] at h

/-- **Reimann's theorem** for a pure state, with degenerate energies allowed: the mean square
deviation is at most `‖A‖² Tr ω²`. -/
theorem reimann_purity_ofState (hħ : ħ ≠ 0) (hgap : HasNondegenerateGaps Ham) (ψ : State H)
    (A : H →L[ℂ] H) :
    ∃ L ≤ ‖A‖ ^ 2 * (equilibriumState Ham (ofState ψ)).purity,
      Tendsto (timeAverage fun t => ‖tr (evolve ħ (fun _ => Ham) (ofState ψ).op t * A)
        - tr ((equilibriumState Ham (ofState ψ)).op * A)‖ ^ 2) atTop (𝓝 L) := by
  have h := reimann ħ Ham hħ hgap (ofState ψ) A
  rwa [effectiveDim, div_inv_eq_mul, ← purity_equilibriumState_ofState] at h

/-- For energies without degeneracy and nondegenerate gaps the limit of the mean square deviation
is exactly `∑_{m≠n} |ρ_mn|² |A_nm|²`. -/
theorem meanSquare_deviation_eq_sum (hħ : ħ ≠ 0) (hgap : HasNondegenerateGaps Ham)
    (hinj : Function.Injective (energy Ham)) (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    Tendsto (timeAverage fun t => ‖tr (evolve ħ (fun _ => Ham) ρ.op t * A)
        - tr ((equilibriumState Ham ρ).op * A)‖ ^ 2) atTop
      (𝓝 (∑ p ∈ Finset.univ.offDiag,
        ‖⟪energyBasis Ham p.1, ρ.op (energyBasis Ham p.2)⟫_ℂ‖ ^ 2
          * ‖⟪energyBasis Ham p.2, A (energyBasis Ham p.1)⟫_ℂ‖ ^ 2)) := by
  have h := tendsto_meanSquare_deviation ħ Ham ρ A
  have hinjOn : Set.InjOn (gapFreq ħ) ((energies Ham).offDiag : Set (ℝ × ℝ)) := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_offDiag] at hp hq
    rw [gapFreq, gapFreq, div_left_inj₀ hħ] at hpq
    obtain ⟨ha, hb⟩ := hgap _ hp.1 _ hp.2.1 _ hq.1 _ hq.2.1 hp.2.2 (by linarith)
    exact Prod.ext ha hb
  rw [meanSquare_of_injOn _ _ _ hinjOn] at h
  have hP : ∀ n, eigenProj Ham (energy Ham n)
      = rankOne ℂ (energyBasis Ham n) (energyBasis Ham n) := fun n => by
    have h : Finset.univ.filter (fun m => energy Ham m = energy Ham n) = {n} := by
      ext m
      simp [hinj.eq_iff]
    rw [eigenProj, h, Finset.sum_singleton]
  have himg : (energies Ham).offDiag
      = Finset.univ.offDiag.image (Prod.map (energy Ham) (energy Ham)) := by
    ext ⟨E, F⟩
    simp only [energies, Finset.mem_offDiag, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.exists, Prod.map, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨m, rfl⟩, ⟨n, rfl⟩, hmn⟩
      exact ⟨m, n, fun h => hmn (by rw [h]), rfl, rfl⟩
    · rintro ⟨m, n, hmn, rfl, rfl⟩
      exact ⟨⟨m, rfl⟩, ⟨n, rfl⟩, fun h => hmn (hinj h)⟩
  rw [himg, Finset.sum_image (hinj.prodMap hinj).injOn] at h
  refine h.trans_eq (congrArg 𝓝 ?_)
  refine Finset.sum_congr rfl fun p _ => ?_
  have htr : tr (eigenProj Ham (energy Ham p.1) * ρ.op * eigenProj Ham (energy Ham p.2) * A)
      = ⟪energyBasis Ham p.1, ρ.op (energyBasis Ham p.2)⟫_ℂ
        * ⟪energyBasis Ham p.2, A (energyBasis Ham p.1)⟫_ℂ := by
    have h1 : rankOne ℂ (energyBasis Ham p.1) (energyBasis Ham p.1) * ρ.op
          * rankOne ℂ (energyBasis Ham p.2) (energyBasis Ham p.2)
        = ⟪energyBasis Ham p.1, ρ.op (energyBasis Ham p.2)⟫_ℂ
          • rankOne ℂ (energyBasis Ham p.1) (energyBasis Ham p.2) := by
      refine ContinuousLinearMap.ext fun x => ?_
      simp only [mul_apply_eq_comp, rankOne_apply, smul_apply, map_smul,
        smul_smul, mul_comm]
    rw [hP, hP, h1, smul_mul_assoc, tr_smul, tr_mul_comm, tr_mul_rankOne]
  rw [Prod.map_fst, Prod.map_snd, htr, norm_mul, mul_pow]

/-! ### Most times -/

/-- The deviation is a continuous function of the time. -/
theorem continuous_deviation (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    Continuous fun t => ‖tr (evolve ħ (fun _ => Ham) ρ.op t * A)
      - tr ((equilibriumState Ham ρ).op * A)‖ := by
  simp only [tr_evolve_sub_equilibrium]
  fun_prop

/-- **At almost all times the system is close to equilibrium**: the fraction of the times in
`[0, T]` with `|Tr (ρ t A) - Tr (ω A)| ≥ ε` has an upper limit of at most
`D ‖A‖² / (ε² d_eff)`. -/
theorem limsup_fraction_deviation_le (hħ : ħ ≠ 0) {D : ℕ} (hD : GapMultiplicityLE Ham D)
    (ρ : DensityOperator H) (A : H →L[ℂ] H) {ε : ℝ} (hε : 0 < ε) :
    limsup (fun T => volume.real {t ∈ Icc 0 T | ε ≤ ‖tr (evolve ħ (fun _ => Ham) ρ.op t * A)
        - tr ((equilibriumState Ham ρ).op * A)‖} / T) atTop
      ≤ D * ‖A‖ ^ 2 / effectiveDim Ham ρ / ε ^ 2 :=
  limsup_fraction_le (continuous_deviation ħ Ham ρ A) hε (tendsto_meanSquare_deviation ħ Ham ρ A)
    (meanSquare_le_of_gapMultiplicity ħ Ham hħ hD ρ A)

/-! ### Finite times -/

/-- **A bound for finite times**: if two different gaps differ by at least `g`, then over `[0, T]`
the mean square deviation is at most `(1 + 2 N ħ / (g T)) ‖A‖² / d_eff`, where `N` is the number
of gaps. -/
theorem timeAverage_sq_deviation_le (hħ : 0 < ħ) {g T : ℝ} (hg : 0 < g) (hT : 0 < T)
    (hsep : ∀ p ∈ (energies Ham).offDiag, ∀ q ∈ (energies Ham).offDiag, p ≠ q →
      g ≤ |(p.1 - p.2) - (q.1 - q.2)|)
    (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    timeAverage (fun t => ‖tr (evolve ħ (fun _ => Ham) ρ.op t * A)
        - tr ((equilibriumState Ham ρ).op * A)‖ ^ 2) T
      ≤ (1 + 2 * (energies Ham).offDiag.card * ħ / (g * T))
          * (‖A‖ ^ 2 / effectiveDim Ham ρ) := by
  have h : ∀ p ∈ (energies Ham).offDiag, ∀ q ∈ (energies Ham).offDiag, p ≠ q →
      g / ħ ≤ |gapFreq ħ p - gapFreq ħ q| := fun p hp q hq hpq => by
    have h1 : gapFreq ħ p - gapFreq ħ q = -((p.1 - p.2) - (q.1 - q.2)) / ħ := by
      rw [gapFreq, gapFreq]
      ring
    rw [h1, abs_div, abs_neg, abs_of_pos hħ]
    gcongr
    exact hsep p hp q hq hpq
  simp only [tr_evolve_sub_equilibrium]
  refine (timeAverage_sq_norm_sum_le _ _ _ (div_pos hg hħ) hT h).trans ?_
  have h2 : 2 * ((energies Ham).offDiag.card : ℝ) / (g / ħ * T)
      = 2 * (energies Ham).offDiag.card * ħ / (g * T) := by
    field_simp
  rw [h2, effectiveDim, div_inv_eq_mul]
  exact mul_le_mul_of_nonneg_left (sum_sq_norm_tr_block_le_opNorm Ham ρ A) (by positivity)

end PhysicsMath.StatisticalMechanics.ClosedQuantumSystems

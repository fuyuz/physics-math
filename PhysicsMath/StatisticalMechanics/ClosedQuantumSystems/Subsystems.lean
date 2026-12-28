module

public import Mathlib.Algebra.Order.Chebyshev
public import PhysicsMath.QuantumMechanics.Channels.TraceDistance
public import PhysicsMath.QuantumMechanics.MixedStates.PartialTrace
public import PhysicsMath.StatisticalMechanics.ClosedQuantumSystems.Equilibration

/-!
# Subsystems come to equilibrium (Linden, Popescu, Short and Winter)

A small part `S` of a large isolated system `S ⊗ B` is close to a stationary state at almost all
times, for **any** Hamiltonian whose gaps are not degenerate and every state that occupies many
energies: the time average of the trace distance of the reduced states `ρ_S t` and `ω_S` has an
upper limit of at most `½ √(d_S² / d_eff)`. Nothing is assumed about the strength of the
interaction of `S` and `B`, or about `ω_S`.

## Physical assumptions
The von Neumann equation with a time-independent Hamiltonian.

## Main definitions
- `matrixUnit B (a, c)`: the operator `|e_c⟩⟨e_a| ⊗ 1` on `S ⊗ B`

## Main results
- `traceDistance_le_sqrt`: `D(ρ, σ) ≤ ½ √(d Tr (ρ - σ)²)`
- `limsup_traceDistance_reducedState_le`: the bound, `½ √(D d_S² / d_eff)` if no gap occurs more
  than `D` times
- `linden_popescu_short_winter`: `½ √(d_S² / d_eff)` for nondegenerate gaps

## Not covered
Which state `ω_S` is (that it is thermal needs further properties of `H`); how long equilibration
takes; infinite systems; the sharper bound with the effective dimension of the bath alone.

## References
- N. Linden, S. Popescu, A. J. Short, A. Winter, *Quantum mechanical evolution towards thermal
  equilibrium*, Phys. Rev. E **79**, 061103 (2009)
- A. J. Short, *Equilibration of quantum systems and subsystems*, New J. Phys. **13**, 053009
  (2011)
-/

@[expose] public section

open Filter MeasureTheory InnerProductSpace
open scoped InnerProductSpace TensorProduct Topology

namespace PhysicsMath.StatisticalMechanics.ClosedQuantumSystems

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.QuantumMechanics.MixedStates.DensityOperator
open PhysicsMath.QuantumMechanics.Channels PhysicsMath.QuantumMechanics.Entropy
open PhysicsMath.StatisticalMechanics.LinearResponse PhysicsMath.Mathematics

/-! ### The trace distance and the Hilbert–Schmidt norm -/

section TraceDistance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

omit [FiniteDimensional ℂ H] in
/-- `Tr (X†X) = ∑ |⟨e_a, X e_c⟩|²` for a self-adjoint `X`: the square of the Hilbert–Schmidt
norm. -/
theorem re_tr_mul_self_eq_sum [CompleteSpace H] {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H) {X : H →L[ℂ] H} (hX : IsSelfAdjoint X) :
    (tr (X * X)).re = ∑ q : ι × ι, ‖⟪e q.1, X (e q.2)⟫_ℂ‖ ^ 2 := by
  rw [tr_eq_sum_inner e, Complex.re_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : ⟪e c, (X * X) (e c)⟫_ℂ = ⟪X (e c), X (e c)⟫_ℂ := (hX.isSymmetric _ _).symm
  rw [h, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  exact (e.sum_sq_norm_inner_right _).symm

/-- **`D(ρ, σ) ≤ ½ √(d Tr (ρ - σ)²)`**: the trace norm is at most `√d` times the
Hilbert–Schmidt norm. -/
theorem traceDistance_le_sqrt (ρ σ : DensityOperator H) :
    traceDistance ρ σ
      ≤ Real.sqrt (Module.finrank ℂ H * (tr ((ρ.op - σ.op) * (ρ.op - σ.op))).re) / 2 := by
  have h := isGreatest_traceDistance ρ σ rfl
  rw [traceDistance, h.csSup_eq]
  gcongr
  set l := (isSymmetric_op_sub ρ σ).eigenvalues rfl with hl
  set u := (isSymmetric_op_sub ρ σ).eigenvectorBasis rfl with hu
  have htr : (tr ((ρ.op - σ.op) * (ρ.op - σ.op))).re = ∑ i, l i ^ 2 := by
    have hΔ : ∀ i, (ρ.op - σ.op) (u i) = (l i : ℂ) • u i := fun i =>
      (isSymmetric_op_sub ρ σ).apply_eigenvectorBasis rfl i
    rw [tr_eq_sum_inner u, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply_eq_comp, hΔ, map_smul, hΔ, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, u.norm_eq_one]
    simp [sq]
  refine Real.le_sqrt_of_sq_le ?_
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |l i|)
  simp only [sq_abs, Finset.card_univ, Fintype.card_fin] at h2
  rwa [htr]

/-- The triangle inequality. -/
theorem traceDistance_triangle (ρ σ τ : DensityOperator H) :
    traceDistance ρ σ ≤ traceDistance ρ τ + traceDistance τ σ := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have h1 := isGreatest_traceDistance ρ σ rfl
  have h2 := isGreatest_traceDistance ρ τ rfl
  have h3 := isGreatest_traceDistance τ σ rfl
  obtain ⟨Q, hQ, hval⟩ := h1.1
  have e : traceDistance ρ σ = probDiff ρ σ Q := h1.csSup_eq.trans hval.symm
  have e' : probDiff ρ σ Q = probDiff ρ τ Q + probDiff τ σ Q := by
    simp only [probDiff]
    ring
  rw [e, e']
  exact add_le_add (le_csSup h2.bddAbove ⟨Q, hQ, rfl⟩) (le_csSup h3.bddAbove ⟨Q, hQ, rfl⟩)

/-- The trace is continuous. -/
theorem continuous_tr : Continuous fun T : H →L[ℂ] H => tr T := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have b := stdOrthonormalBasis ℂ H
  simp only [tr_eq_sum_inner b]
  fun_prop

/-- The trace distance to a fixed state depends continuously on the state. -/
theorem continuous_traceDistance {X : Type*} [TopologicalSpace X]
    {ρ : X → DensityOperator H} (hρ : Continuous fun x => (ρ x).op) (σ : DensityOperator H) :
    Continuous fun x => traceDistance (ρ x) σ := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  refine continuous_iff_continuousAt.mpr fun x => ?_
  set g : X → ℝ := fun y => Real.sqrt (Module.finrank ℂ H *
    (tr (((ρ y).op - (ρ x).op) * ((ρ y).op - (ρ x).op))).re) / 2 with hg
  have hcont : Continuous g := by
    exact (((Complex.continuous_re.comp (continuous_tr.comp ((hρ.sub continuous_const).mul
      (hρ.sub continuous_const)))).const_mul _).sqrt).div_const _
  have hg0 : Tendsto g (𝓝 x) (𝓝 0) := by
    have h := hcont.tendsto x
    have hx : g x = 0 := by simp [hg, tr]
    rwa [hx] at h
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun y => ?_) hg0)
  have h1 := traceDistance_triangle (ρ y) σ (ρ x)
  have h2 := traceDistance_triangle (ρ x) σ (ρ y)
  have h3 := traceDistance_le_sqrt (ρ y) (ρ x)
  have h4 : traceDistance (ρ x) (ρ y) ≤ traceDistance (ρ y) (ρ x) := by
    have h := isGreatest_traceDistance (ρ x) (ρ y) rfl
    obtain ⟨Q, hQ, hval⟩ := h.1
    rw [traceDistance, h.csSup_eq, ← hval]
    have h' : probDiff (ρ x) (ρ y) Q = probDiff (ρ y) (ρ x) (1 - Q) := by
      simp only [probDiff, expectation_sub, expectation_one]
      ring
    rw [h']
    refine le_csSup (isGreatest_traceDistance (ρ y) (ρ x) rfl).bddAbove ⟨1 - Q, ?_, rfl⟩
    exact ⟨hQ.isPositive_one_sub, by rw [sub_sub_cancel]; exact hQ.isPositive⟩
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨by simp only [hg]; linarith, by simp only [hg]; linarith⟩

end TraceDistance

/-! ### Matrix units of the subsystem -/

variable {S B : Type*}
variable [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] [CompleteSpace S]
variable [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B] [CompleteSpace B]

variable (B) in
/-- The operator `|e_c⟩⟨e_a| ⊗ 1` for an orthonormal basis `e` of `S`. -/
noncomputable def matrixUnit (q : Fin (Module.finrank ℂ S) × Fin (Module.finrank ℂ S)) :
    (S ⊗[ℂ] B) →L[ℂ] (S ⊗[ℂ] B) :=
  (rankOne ℂ (stdOrthonormalBasis ℂ S q.2) (stdOrthonormalBasis ℂ S q.1)).rTensor B

omit [CompleteSpace S] in
theorem norm_matrixUnit_apply (q : Fin (Module.finrank ℂ S) × Fin (Module.finrank ℂ S))
    [CompleteSpace (S ⊗[ℂ] B)] (x : S ⊗[ℂ] B) :
    ‖matrixUnit B q x‖
      = ‖(tmulLeft (H₂ := B) (stdOrthonormalBasis ℂ S q.1)).adjoint x‖ := by
  have : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  have h : matrixUnit B q = tmulLeft (stdOrthonormalBasis ℂ S q.2)
      ∘L (tmulLeft (H₂ := B) (stdOrthonormalBasis ℂ S q.1)).adjoint := by
    refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun s b => ?_)
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, matrixUnit,
      ContinuousLinearMap.rTensor_tmul, ContinuousLinearMap.comp_apply, adjoint_tmulLeft_tmul,
      map_smul, rankOne_apply, ← TensorProduct.smul_tmul']
    rfl
  rw [h, ContinuousLinearMap.comp_apply]
  exact (TensorProduct.norm_tmul _ _).trans (by
    rw [(stdOrthonormalBasis ℂ S).norm_eq_one, one_mul])

omit [CompleteSpace S] in
/-- `∑_{a,c} ‖(|e_c⟩⟨e_a| ⊗ 1) x‖² = d_S ‖x‖²`. -/
theorem sum_sq_norm_matrixUnit [CompleteSpace (S ⊗[ℂ] B)] (x : S ⊗[ℂ] B) :
    ∑ q, ‖matrixUnit (S := S) B q x‖ ^ 2 = Module.finrank ℂ S * ‖x‖ ^ 2 := by
  have h : ∑ a, ‖(tmulLeft (H₂ := B) (stdOrthonormalBasis ℂ S a)).adjoint x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 := sum_tmulLeft_conj (stdOrthonormalBasis ℂ S) (1 : B →L[ℂ] B)
    rw [ContinuousLinearMap.lTensor_one] at h1
    have h2 := congrArg (fun T : (S ⊗[ℂ] B) →L[ℂ] (S ⊗[ℂ] B) => (⟪x, T x⟫_ℂ).re) h1
    simp only [_root_.sum_apply, inner_sum, Complex.re_sum, one_apply_eq_self] at h2
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x, RCLike.re_to_complex, ← h2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
      ← ContinuousLinearMap.adjoint_inner_left, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  simp only [norm_matrixUnit_apply]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, h]

omit [CompleteSpace S] [FiniteDimensional ℂ B] in
theorem adjoint_matrixUnit [CompleteSpace (S ⊗[ℂ] B)]
    (q : Fin (Module.finrank ℂ S) × Fin (Module.finrank ℂ S)) :
    (matrixUnit B q).adjoint = matrixUnit B q.swap := by
  have : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  rw [matrixUnit, matrixUnit, ContinuousLinearMap.adjoint_rTensor, adjoint_rankOne]
  rfl

omit [CompleteSpace S] in
theorem sum_sq_norm_adjoint_matrixUnit [CompleteSpace (S ⊗[ℂ] B)] (x : S ⊗[ℂ] B) :
    ∑ q, ‖(matrixUnit (S := S) B q).adjoint x‖ ^ 2 = Module.finrank ℂ S * ‖x‖ ^ 2 := by
  rw [← sum_sq_norm_matrixUnit]
  simp only [adjoint_matrixUnit]
  exact Equiv.sum_comp (Equiv.prodComm _ _) fun q => ‖matrixUnit (S := S) B q x‖ ^ 2

omit [CompleteSpace B] in
/-- The Hilbert–Schmidt norm of an operator of the subsystem is computed by the traces against the
matrix units. -/
theorem re_tr_sq_reducedFst_sub
    (ρ σ : DensityOperator (S ⊗[ℂ] B)) :
    (tr ((ρ.reducedFst.op - σ.reducedFst.op) * (ρ.reducedFst.op - σ.reducedFst.op))).re
      = ∑ q, ‖tr (ρ.op * matrixUnit B q) - tr (σ.op * matrixUnit B q)‖ ^ 2 := by
  have hX : IsSelfAdjoint (ρ.reducedFst.op - σ.reducedFst.op) :=
    ρ.reducedFst.isPositive.isSelfAdjoint.sub σ.reducedFst.isPositive.isSelfAdjoint
  rw [re_tr_mul_self_eq_sum (stdOrthonormalBasis ℂ S) hX]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h : ∀ τ : DensityOperator (S ⊗[ℂ] B),
      tr (τ.op * matrixUnit B q) = ⟪stdOrthonormalBasis ℂ S q.1,
        τ.reducedFst.op (stdOrthonormalBasis ℂ S q.2)⟫_ℂ := fun τ => by
    rw [matrixUnit, ← tr_reducedFst_mul, tr_mul_rankOne]
  rw [h, h, _root_.sub_apply, inner_sub_right]

/-! ### Equilibration of the subsystem -/

variable [CompleteSpace (S ⊗[ℂ] B)]
variable (ħ : ℝ) (Ham : Observable (S ⊗[ℂ] B))

omit [CompleteSpace B] in
/-- The reduced state depends continuously on the time. -/
theorem continuous_reducedFst_closedState (ρ : DensityOperator (S ⊗[ℂ] B)) :
    Continuous fun t => (closedState ħ Ham ρ t).reducedFst.op := by
  have h : Continuous fun t => (closedState ħ Ham ρ t).op := by
    change Continuous fun t => evolve ħ (fun _ => Ham) ρ.op t
    simp only [evolve_eq_sum]
    fun_prop
  change Continuous fun t => ∑ k, (tmulRight (stdOrthonormalBasis ℂ B k)).adjoint
    ∘L (closedState ħ Ham ρ t).op ∘L tmulRight (stdOrthonormalBasis ℂ B k)
  exact continuous_finsetSum _ fun k _ =>
    continuous_const.clm_comp (h.clm_comp continuous_const)

omit [CompleteSpace B] in
/-- **Subsystems come to equilibrium**: if no gap occurs more than `D` times, the time average of
the trace distance between `ρ_S t` and `ω_S` has an upper limit of at most
`½ √(D d_S² / d_eff)`. -/
theorem limsup_traceDistance_reducedState_le (hħ : ħ ≠ 0) {D : ℕ} (hD : GapMultiplicityLE Ham D)
    (ρ : DensityOperator (S ⊗[ℂ] B)) :
    limsup (timeAverage fun t => traceDistance (closedState ħ Ham ρ t).reducedFst
        (equilibriumState Ham ρ).reducedFst) atTop
      ≤ Real.sqrt (D * (Module.finrank ℂ S : ℝ) ^ 2 / effectiveDim Ham ρ) / 2 := by
  have : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  set d : ℝ := (Module.finrank ℂ S : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set ω := equilibriumState Ham ρ with hω
  set g : ℝ → ℝ := fun t => ∑ q : Fin (Module.finrank ℂ S) × Fin (Module.finrank ℂ S),
    ‖tr (evolve ħ (fun _ => Ham) ρ.op t * matrixUnit B q) - tr (ω.op * matrixUnit B q)‖ ^ 2
    with hg
  have hgc : ∀ q : Fin (Module.finrank ℂ S) × Fin (Module.finrank ℂ S), Continuous fun t =>
      ‖tr (evolve ħ (fun _ => Ham) ρ.op t * matrixUnit B q) - tr (ω.op * matrixUnit B q)‖ ^ 2 :=
    fun q => (continuous_deviation ħ Ham ρ _).pow 2
  have hgcont : Continuous g := continuous_finsetSum _ fun q _ => hgc q
  have hg0 : ∀ t, 0 ≤ g t := fun t => Finset.sum_nonneg fun q _ => sq_nonneg _
  have hlim : Tendsto (timeAverage g) atTop (𝓝 (∑ q : Fin (Module.finrank ℂ S)
      × Fin (Module.finrank ℂ S), meanSquare (energies Ham).offDiag (gapFreq ħ)
      fun p => tr (eigenProj Ham p.1 * ρ.op * eigenProj Ham p.2 * matrixUnit B q))) := by
    have h : timeAverage g = fun T => ∑ q, timeAverage (fun t =>
        ‖tr (evolve ħ (fun _ => Ham) ρ.op t * matrixUnit B q)
          - tr (ω.op * matrixUnit B q)‖ ^ 2) T :=
      funext fun T => timeAverage_sum _ (fun q _ => hgc q) T
    rw [h]
    exact tendsto_finsetSum _ fun q _ => tendsto_meanSquare_deviation ħ Ham ρ _
  set L := ∑ q : Fin (Module.finrank ℂ S) × Fin (Module.finrank ℂ S),
    meanSquare (energies Ham).offDiag (gapFreq ħ)
      fun p => tr (eigenProj Ham p.1 * ρ.op * eigenProj Ham p.2 * matrixUnit B q) with hL
  have hLle : L ≤ D * (d * ∑ E ∈ energies Ham, population Ham ρ E ^ 2) := by
    refine (Finset.sum_le_sum fun q _ => meanSquare_gapFreq_le ħ Ham hħ hD _).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg D)
    refine le_trans (Finset.sum_le_sum fun q _ => ?_)
      (sum_sq_norm_tr_block_le Ham ρ (matrixUnit (S := S) B) (M := d)
        (fun x => (sum_sq_norm_matrixUnit x).le)
        (fun x => (sum_sq_norm_adjoint_matrixUnit x).le))
    rw [← Finset.sum_product']
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => sq_nonneg _
    rw [Finset.mem_offDiag] at hp
    exact Finset.mem_product.mpr ⟨hp.1, hp.2.1⟩
  set f : ℝ → ℝ := fun t => traceDistance (closedState ħ Ham ρ t).reducedFst ω.reducedFst
    with hf
  have hfc : Continuous f :=
    continuous_traceDistance (continuous_reducedFst_closedState ħ Ham ρ) _
  have hfg : ∀ t, f t ≤ Real.sqrt (d * g t) / 2 := fun t => by
    have h := traceDistance_le_sqrt (closedState ħ Ham ρ t).reducedFst ω.reducedFst
    rwa [re_tr_sq_reducedFst_sub] at h
  have hf0 : ∀ t, 0 ≤ f t := fun t => by
    have h := isGreatest_traceDistance (closedState ħ Ham ρ t).reducedFst ω.reducedFst rfl
    simp only [hf]
    rw [traceDistance, h.csSup_eq]
    positivity
  have hle : timeAverage f ≤ᶠ[atTop] fun T => Real.sqrt (d * timeAverage g T) / 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have h1 : timeAverage f T ≤ timeAverage (fun t => 1 / 2 * Real.sqrt (d * g t)) T :=
      timeAverage_mono hfc ((hgcont.const_mul d).sqrt.const_mul _)
        (fun t => (hfg t).trans_eq (by ring)) hT.le
    rw [timeAverage_const_mul] at h1
    have h2 := timeAverage_sqrt_le (hgcont.const_mul d) (fun t => mul_nonneg hd0 (hg0 t)) hT
    rw [timeAverage_const_mul] at h2
    linarith
  have hlim' : Tendsto (fun T => Real.sqrt (d * timeAverage g T) / 2) atTop
      (𝓝 (Real.sqrt (d * L) / 2)) := ((hlim.const_mul d).sqrt).div_const 2
  have hco : IsCoboundedUnder (· ≤ ·) atTop (timeAverage f) := by
    refine isCoboundedUnder_le_of_eventually_le atTop (x := 0) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact timeAverage_nonneg hf0 hT
  refine (limsup_le_limsup hle hco hlim'.isBoundedUnder_le).trans ?_
  rw [hlim'.limsup_eq]
  gcongr
  refine (mul_le_mul_of_nonneg_left hLle hd0).trans_eq ?_
  rw [effectiveDim, div_inv_eq_mul]
  ring

omit [CompleteSpace B] in
/-- **The theorem of Linden, Popescu, Short and Winter**: for nondegenerate gaps
`limsup ⟨D(ρ_S t, ω_S)⟩_T ≤ ½ √(d_S² / d_eff)`. -/
theorem linden_popescu_short_winter (hħ : ħ ≠ 0) (hgap : HasNondegenerateGaps Ham)
    (ρ : DensityOperator (S ⊗[ℂ] B)) :
    limsup (timeAverage fun t => traceDistance (closedState ħ Ham ρ t).reducedFst
        (equilibriumState Ham ρ).reducedFst) atTop
      ≤ Real.sqrt ((Module.finrank ℂ S : ℝ) ^ 2 / effectiveDim Ham ρ) / 2 := by
  have h := limsup_traceDistance_reducedState_le ħ Ham hħ hgap.gapMultiplicityLE ρ
  rwa [Nat.cast_one, one_mul] at h

end PhysicsMath.StatisticalMechanics.ClosedQuantumSystems

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PhysicsMath.QuantumMechanics.DrivenSystems.Prethermalization.EffectiveHamiltonian
public import PhysicsMath.QuantumMechanics.ManyBody.Evolution
public import PhysicsMath.StatisticalMechanics.LinearResponse.Evolution

/-!
# A fast driven many-body system heats up only after an exponentially long time

The lattice system has the Hamiltonian `H t = D + V t`, where the drive `V` has the period `T` and
mean zero, so that `H̄ = D` is the time average of `H`; `‖D‖_κ₀ ≤ J`, `‖V t‖_κ₀ ≤ J`. Let
`N = ⌊κ₀ ħ / (256 T J)⌋ ≥ 1`. Then there is a time-independent effective Hamiltonian `D*` near
`H̄` which is conserved up to an error of order `2^(-N)` per unit of time, and therefore the energy
per site `⟨H̄⟩ / |Λ|` changes by at most

  `(J / κ₀) (256 T J / ħ + 3 ε)`  for all times `t = m T ≤ ε 2^N ħ / J`.

Here `2^N ≥ ½ e^(c / (T J))` with `c = (log 2) κ₀ ħ / 256`: **the time is exponentially long in the
frequency**, and for `T → 0` the change per site tends to zero for all times with
`t e^(-c/(TJ)) → 0`. Every bound holds for all states, and **all constants are independent of the
number of sites**.

Compare `AveragedHamiltonian.lean`: the distance between the propagator and that of the average is
bounded there with the norm of the whole Hamiltonian, which grows with the size of the system, so
that nothing follows for a large system. Here only the strength of the potentials enters.

This is a **lower bound for the heating time**. It does not show that the system does heat up in
the end: nothing is said about later times.

## Physical assumptions
The von Neumann equation with a time-dependent Hamiltonian; its propagator solves
`iħ U' = H t U`, `U 0 = 1` (`LinearResponse.propagator`). The potentials `D`, `V`, the period and
their strength are inputs that describe the system.

## Main definitions
- `IsDrive.observable`: the Hamiltonian `D + V t`
- `effectiveHamiltonian ħ T D V N`: `D*`

## Main results
- `IsDrive.norm_effective_change_le_of_solution`: the statement for any solution with `ħ = 1`
- `IsDrive.norm_effectiveEnergy_change_le`: `D*` is nearly conserved
- `norm_effectiveHamiltonian_sub_le`: `D*` is near `H̄`
- `IsDrive.abs_energy_change_le`: **the energy changes only slowly**
- `IsDrive.abs_energy_change_le_of_le_two_pow`: **up to exponentially long times**
- `IsDrive.norm_energy_change_le_exp`, `tendsto_energy_change_per_site`: the fast-drive limit

## Not covered
Times that are not multiples of the period; an upper bound of the heating time; unbounded
Hamiltonians.

## References
- D. A. Abanin, W. De Roeck, W. W. Ho, F. Huveneers, *Effective Hamiltonians, prethermalization,
  and slow energy absorption in periodically driven many-body systems*, Phys. Rev. B 95, 014112
  (2017)
- T. Mori, T. Kuwahara, K. Saito, *Rigorous Bound on Energy Absorption and Generic Relaxation in
  Periodically Driven Quantum Systems*, Phys. Rev. Lett. 116, 120401 (2016)
-/

@[expose] public section

open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator Topology
open Complex (I)

namespace PhysicsMath.QuantumMechanics.DrivenSystems

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.Mathematics LocalPotential
open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.StatisticalMechanics.LinearResponse

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {Q : Λ → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)]

/-- The effective Hamiltonian `D*` after `N + 1` changes of frame, for the propagator with `ħ`:
`ħ` times the static potential that belongs to `D / ħ` and `V / ħ`. -/
noncomputable def effectiveHamiltonian (ħ T : ℝ) (D : LocalPotential Q)
    (V : ℝ → LocalPotential Q) (N : ℕ) : Op Q :=
  ħ • total (rotationStage false T (ħ⁻¹ • D) (fun t => ħ⁻¹ • V t) (N + 1)).1

namespace IsDrive

variable {T : ℝ} {D : LocalPotential Q} {V : ℝ → LocalPotential Q} (h : IsDrive T D V)

include h

/-- A multiple of a drive is a drive. -/
theorem smul (r : ℝ) : IsDrive T (r • D) fun t => r • V t :=
  ⟨h.static_hermitian.smul r, fun t => (h.drive_hermitian t).smul r, h.continuous.const_smul r,
    fun t => by rw [h.periodic t],
    by rw [intervalIntegral.integral_smul, h.mean_zero, smul_zero]⟩

/-- **The Hamiltonian** `D + V t` of the lattice system. -/
noncomputable def hamiltonian (t : ℝ) : selfAdjoint (Op Q) :=
  ⟨total (D + V t), (h.static_hermitian.add (h.drive_hermitian t)).isSelfAdjoint_total⟩

/-- The Hamiltonian as an observable of the Hilbert space `ℂ^(configurations)`. -/
noncomputable def observable (t : ℝ) : Observable (EuclideanSpace ℂ (Config Q)) :=
  toObservable (h.hamiltonian t)

theorem coe_observable (t : ℝ) :
    (h.observable t : EuclideanSpace ℂ (Config Q) →L[ℂ] EuclideanSpace ℂ (Config Q))
      = toEuclideanCLM (𝕜 := ℂ) (total (D + V t)) := rfl

theorem continuous_observable : Continuous fun t =>
    (h.observable t : EuclideanSpace ℂ (Config Q) →L[ℂ] EuclideanSpace ℂ (Config Q)) := by
  have hc : Continuous (toEuclideanCLM (𝕜 := ℂ) (n := Config Q)) :=
    LinearMap.continuous_of_finiteDimensional
      (toEuclideanCLM (𝕜 := ℂ) (n := Config Q)).toAlgEquiv.toLinearMap
  exact hc.comp (total.continuous.comp (continuous_const.add h.continuous))

/-! ### Any solution, `ħ = 1` -/

section Solution

variable (hT : 0 < T) {J κ₀ : ℝ} (hJ : 0 ≤ J) (hκ : 0 < κ₀) {N : ℕ} (hN : 1 ≤ N)
  (hfast : 256 * N * T * J ≤ κ₀) (hD : D.HasStrength κ₀ J) (hV : ∀ t, (V t).HasStrength κ₀ J)

include hT hJ hκ hN hfast hD hV

/-- The effective Hamiltonian is near the average: `‖D* - D‖ ≤ |Λ| · 128 T J² / κ₀`. -/
theorem norm_stage_sub_le :
    ‖total (rotationStage false T D V (N + 1)).1 - total D‖
      ≤ Fintype.card Λ * (128 * T * J ^ 2 / κ₀) := by
  rw [← map_sub]
  exact (h.hasStrength_rotationStage false hT hJ hκ hN hfast hD hV).1.norm_total_le
    (by positivity)

/-- The commutator of the remaining drive with `D*`. -/
private theorem norm_commutator_stage_le (t : ℝ) :
    ‖adOp (total ((rotationStage false T D V (N + 1)).2 t))
        (total (rotationStage false T D V (N + 1)).1)‖
      ≤ Fintype.card Λ * (3 * (J ^ 2 / κ₀) * (1 / 2) ^ N) := by
  obtain ⟨h1, h2⟩ := h.hasStrength_rotationStage false hT hJ hκ hN hfast hD hV
  set Dn := (rotationStage false T D V (N + 1)).1 with hDn
  have hfast1 : 256 * (T * J) ≤ κ₀ := by
    refine le_trans ?_ hfast
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ N by exact_mod_cast hN)
      (mul_nonneg hT.le hJ)
    nlinarith
  set u : ℝ := 128 * T * J ^ 2 / κ₀ with hu
  have hu0 : 0 ≤ u := by positivity
  have huJ : 2 * u ≤ J := by
    rw [hu, ← mul_div_assoc, div_le_iff₀ hκ]
    nlinarith [mul_le_mul_of_nonneg_left hfast1 hJ]
  have hDs : Dn.HasStrength (κ₀ / 2) (J + u) := by
    have h3 := (hD.mono (κ' := κ₀ / 2) (by linarith) le_rfl).add h1
    rwa [add_sub_cancel] at h3
  have h4 := ((h2 t).ad hDs le_rfl (by positivity : (0 : ℝ) < κ₀ / 2)).norm_total_le le_rfl
  rw [total_ad] at h4
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  set p : ℝ := (1 / 2) ^ N with hp
  have hp0 : 0 ≤ p := by positivity
  have he : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have h5 : 4 / (Real.exp 1 * (κ₀ / 2 - 0)) ≤ 4 / κ₀ := by
    refine div_le_div_of_nonneg_left (by norm_num) hκ ?_
    rw [sub_zero]
    nlinarith
  calc 4 / (Real.exp 1 * (κ₀ / 2 - 0)) * (p * u) * (J + u)
      ≤ 4 / κ₀ * (p * (J / 2)) * (J + J / 2) := by
        gcongr <;> linarith
    _ = 3 * (J ^ 2 / κ₀) * p := by ring

/-- **The effective Hamiltonian is nearly conserved**, for every solution of `U' = -i H U`,
`U 0 = 1`: at the times `m T`, `‖U† D* U - D*‖ ≤ |Λ| · 3 (J²/κ₀) 2^(-N) m T`. The evolution is
unitary at these times. -/
theorem norm_effective_change_le_of_solution {U : ℝ → Op Q} (hU0 : U 0 = 1)
    (hU : ∀ t, HasDerivAt U ((-I) • (total (D + V t) * U t)) t) (m : ℕ) :
    U (m * T) ∈ unitary (Op Q) ∧
      ‖star (U (m * T)) * total (rotationStage false T D V (N + 1)).1 * U (m * T)
          - total (rotationStage false T D V (N + 1)).1‖
        ≤ Fintype.card Λ * (3 * (J ^ 2 / κ₀) * (1 / 2) ^ N * (m * T)) := by
  set Dn := (rotationStage false T D V (N + 1)).1 with hDn
  set Vn := (rotationStage false T D V (N + 1)).2 with hVn
  set Y := rotationFrame false T D V (N + 1) with hY
  have hstage := h.isDrive_rotationStage false hT.ne' (N + 1)
  set H' : ℝ → Op Q := fun t => total (Dn + Vn t) with hH'
  set W : ℝ → Op Q := fun t => star (Y t) * U t with hW
  have hWd : ∀ t, HasDerivAt W ((-I) • (H' t * W t)) t := fun t =>
    (h.isFrame_rotationStage false hT.ne' (N + 1)).hasDerivAt_mul hU t
  have hH : ∀ t, star (H' t) = H' t := fun t =>
    (hstage.static_hermitian.add (hstage.drive_hermitian t)).isSelfAdjoint_total.star_eq
  have hY0 : Y 0 = 1 := rotationFrame_zero _
  have hW0 : W 0 = 1 := by simp [hW, hY0, hU0]
  -- the derivative of `W† E W`
  have hder : ∀ (E : Op Q) t, HasDerivAt (fun s => star (W s) * E * W s)
      (I • (star (W t) * adOp (H' t) E * W t)) t := by
    intro E t
    refine (((hWd t).star.mul_const E).mul (hWd t)).congr_deriv ?_
    rw [star_smul, star_mul, hH, star_neg, Complex.star_def, Complex.conj_I, neg_neg, adOp_apply]
    simp only [smul_mul_assoc, mul_smul_comm, neg_smul, mul_neg, mul_assoc, sub_eq_add_neg,
      add_mul, mul_add, smul_add, neg_mul, smul_neg]
  have hunit : ∀ t, star (W t) * W t = 1 := by
    intro t
    have hd : ∀ s, HasDerivAt (fun s => star (W s) * W s) 0 s := fun s => by
      simpa using hder 1 s
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
      t 0
    simpa [hW0] using this
  have hWu : ∀ t, W t ∈ unitary (Op Q) := fun t =>
    Unitary.mem_iff.2 ⟨hunit t, mul_eq_one_comm.1 (hunit t)⟩
  have hbound : ∀ t, ‖I • (star (W t) * adOp (H' t) Dn.total * W t)‖
      ≤ Fintype.card Λ * (3 * (J ^ 2 / κ₀) * (1 / 2) ^ N) := by
    intro t
    have hu : W t ∈ unitary (Op Q) := hWu t
    rw [norm_smul, Complex.norm_I, one_mul,
      CStarRing.norm_mul_mem_unitary _ hu,
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu)]
    have e : adOp (H' t) (total Dn) = adOp (total (Vn t)) (total Dn) := by
      simp only [hH', map_add, _root_.add_apply, adOp_apply, sub_self, zero_add]
    rw [e]
    exact h.norm_commutator_stage_le hT hJ hκ hN hfast hD hV t
  have hmv : ∀ t : ℝ, 0 ≤ t → ‖star (W t) * total Dn * W t - total Dn‖
      ≤ Fintype.card Λ * (3 * (J ^ 2 / κ₀) * (1 / 2) ^ N) * t := by
    intro t ht
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun s => star (W s) * total Dn * W s) (a := 0) (b := t)
      (fun s _ => (hder (total Dn) s).hasDerivWithinAt) (fun s _ => hbound s) t
      (Set.right_mem_Icc.2 ht)
    simpa [hW0] using h1
  have hYm : Y (m * T) = 1 := by
    have h1 := (h.periodic_rotationFrame false hT.ne' (N + 1)).nat_mul m 0
    rw [zero_add] at h1
    rw [hY, h1, ← hY, hY0]
  have hUW : U (m * T) = W (m * T) := by
    simp only [hW, hYm, star_one, one_mul]
  refine ⟨hUW ▸ hWu _, ?_⟩
  rw [hUW]
  refine (hmv _ (mul_nonneg m.cast_nonneg hT.le)).trans_eq ?_
  ring

/-- **The average energy changes slowly**, for every solution of `U' = -i H U`, `U 0 = 1`:
`‖U† H̄ U - H̄‖ ≤ |Λ| (256 T J²/κ₀ + 3 (J²/κ₀) 2^(-N) m T)` at the times `m T`. -/
theorem norm_average_change_le_of_solution {U : ℝ → Op Q} (hU0 : U 0 = 1)
    (hU : ∀ t, HasDerivAt U ((-I) • (total (D + V t) * U t)) t) (m : ℕ) :
    ‖star (U (m * T)) * total D * U (m * T) - total D‖
      ≤ Fintype.card Λ
        * (256 * T * J ^ 2 / κ₀ + 3 * (J ^ 2 / κ₀) * (1 / 2) ^ N * (m * T)) := by
  obtain ⟨hu, h1⟩ := h.norm_effective_change_le_of_solution hT hJ hκ hN hfast hD hV hU0 hU m
  have h2 := h.norm_stage_sub_le hT hJ hκ hN hfast hD hV
  set Dn := total (rotationStage false T D V (N + 1)).1 with hDn
  set W := U (m * T) with hW
  have h3 : ‖star W * (total D - Dn) * W‖ = ‖Dn - total D‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ hu,
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu), norm_sub_rev]
  have e : star W * total D * W - total D
      = star W * (total D - Dn) * W + (star W * Dn * W - Dn) + (Dn - total D) := by
    rw [mul_sub, sub_mul]
    abel
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [h3]
  refine (add_le_add (add_le_add h2 h1) h2).trans_eq ?_
  ring

end Solution

/-! ### The propagator of the driven system -/

section Propagator

variable {ħ : ℝ} (hħ : 0 < ħ)

include hħ

omit hħ in
/-- The propagator, as a matrix over the configurations, solves `U' = -i (H/ħ) U`, `U 0 = 1`. -/
private theorem exists_solution :
    ∃ U : ℝ → Op Q, U 0 = 1 ∧
      (∀ t, toEuclideanCLM (𝕜 := ℂ) (U t) = propagator ħ h.observable t) ∧
      ∀ t, HasDerivAt U ((-I) • (total (ħ⁻¹ • D + ħ⁻¹ • V t) * U t)) t := by
  set e := toEuclideanCLM (𝕜 := ℂ) (n := Config Q) with he
  set f : (EuclideanSpace ℂ (Config Q) →L[ℂ] EuclideanSpace ℂ (Config Q)) →L[ℂ] Op Q :=
    LinearMap.toContinuousLinearMap e.symm.toAlgEquiv.toLinearMap with hf
  have hfe : ∀ X, f X = e.symm X := fun X => rfl
  refine ⟨fun t => e.symm (propagator ħ h.observable t), ?_, fun t => e.apply_symm_apply _,
    fun t => ?_⟩
  · simp only [PhysicsMath.StatisticalMechanics.LinearResponse.propagator_zero, map_one]
  have h1 := (f.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_propagator (ħ := ħ) h.continuous_observable t)
  refine h1.congr_deriv ?_
  change e.symm (generator ħ h.observable t * propagator ħ h.observable t) = _
  have e1 : e.symm (generator ħ h.observable t)
      = (-I) • total (ħ⁻¹ • D + ħ⁻¹ • V t) := by
    rw [generator, coe_observable, map_smul, ← he, e.symm_apply_apply, ← smul_add,
      total.map_smul_of_tower, ← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring
  rw [map_mul, e1, smul_mul_assoc]

variable (hT : 0 < T) {J κ₀ : ℝ} (hJ : 0 ≤ J) (hκ : 0 < κ₀) {N : ℕ} (hN : 1 ≤ N)
  (hfast : 256 * N * T * J ≤ κ₀ * ħ) (hD : D.HasStrength κ₀ J)
  (hV : ∀ t, (V t).HasStrength κ₀ J)

include hT hJ hκ hN hfast hD hV

omit h hT hJ hκ hN in
private theorem scaled : 256 * N * T * (J / ħ) ≤ κ₀ ∧ (ħ⁻¹ • D).HasStrength κ₀ (J / ħ) ∧
    ∀ t, (ħ⁻¹ • V t).HasStrength κ₀ (J / ħ) := by
  have e : |ħ⁻¹| * J = J / ħ := by
    rw [abs_of_pos (inv_pos.2 hħ), inv_mul_eq_div]
  refine ⟨?_, e ▸ hD.rsmul _, fun t => e ▸ (hV t).rsmul _⟩
  rw [← mul_div_assoc, div_le_iff₀ hħ]
  exact hfast

/-- **The effective Hamiltonian is nearly conserved**: at the times `m T`,
`‖U† D* U - D*‖ ≤ |Λ| · 3 (J² / (ħ κ₀)) 2^(-N) m T`. -/
theorem norm_effectiveEnergy_change_le (m : ℕ) :
    ‖star (propagator ħ h.observable (m * T))
          * toEuclideanCLM (𝕜 := ℂ) (effectiveHamiltonian ħ T D V N)
          * propagator ħ h.observable (m * T)
        - toEuclideanCLM (𝕜 := ℂ) (effectiveHamiltonian ħ T D V N)‖
      ≤ Fintype.card Λ * (3 * (J ^ 2 / (ħ * κ₀)) * (1 / 2) ^ N * (m * T)) := by
  obtain ⟨U, hU0, hUP, hU⟩ := h.exists_solution (ħ := ħ)
  obtain ⟨hf, hD', hV'⟩ := scaled hħ hfast hD hV
  have h1 := ((h.smul ħ⁻¹).norm_effective_change_le_of_solution hT (div_nonneg hJ hħ.le) hκ hN hf
    hD' hV' hU0 hU m).2
  rw [← hUP, ← map_star, ← map_mul, ← map_mul, ← map_sub, ← cstar_norm_def, effectiveHamiltonian,
    mul_smul_comm, smul_mul_assoc, ← smul_sub, norm_smul, Real.norm_of_nonneg hħ.le]
  refine (mul_le_mul_of_nonneg_left h1 hħ.le).trans_eq ?_
  field_simp

/-- **The average energy changes slowly**: at the times `m T`,
`‖U† H̄ U - H̄‖ ≤ |Λ| (256 T J² / (ħ κ₀) + 3 (J² / (ħ κ₀)) 2^(-N) m T)`. -/
theorem norm_energy_change_le (m : ℕ) :
    ‖star (propagator ħ h.observable (m * T)) * toEuclideanCLM (𝕜 := ℂ) (total D)
          * propagator ħ h.observable (m * T) - toEuclideanCLM (𝕜 := ℂ) (total D)‖
      ≤ Fintype.card Λ * (256 * T * J ^ 2 / (ħ * κ₀)
          + 3 * (J ^ 2 / (ħ * κ₀)) * (1 / 2) ^ N * (m * T)) := by
  obtain ⟨U, hU0, hUP, hU⟩ := h.exists_solution (ħ := ħ)
  obtain ⟨hf, hD', hV'⟩ := scaled hħ hfast hD hV
  have h1 := (h.smul ħ⁻¹).norm_average_change_le_of_solution hT (div_nonneg hJ hħ.le) hκ hN hf
    hD' hV' hU0 hU m
  have e : total D = ħ • total (ħ⁻¹ • D) := by
    rw [total.map_smul_of_tower, smul_smul, mul_inv_cancel₀ hħ.ne', one_smul]
  rw [← hUP, ← map_star, ← map_mul, ← map_mul, ← map_sub, ← cstar_norm_def, e, mul_smul_comm,
    smul_mul_assoc, ← smul_sub, norm_smul, Real.norm_of_nonneg hħ.le]
  refine (mul_le_mul_of_nonneg_left h1 hħ.le).trans_eq ?_
  field_simp

/-- **The energy changes only slowly**: in every state the expectation value of `H̄` changes up to
the time `m T` by at most `|Λ| (256 T J² / (ħ κ₀) + 3 (J² / (ħ κ₀)) 2^(-N) m T)`. -/
theorem abs_energy_change_le (m : ℕ) {ψ : EuclideanSpace ℂ (Config Q)} (hψ : ‖ψ‖ = 1) :
    |expectation (toEuclideanCLM (𝕜 := ℂ) (total D)) (propagator ħ h.observable (m * T) ψ)
        - expectation (toEuclideanCLM (𝕜 := ℂ) (total D)) ψ|
      ≤ Fintype.card Λ * (256 * T * J ^ 2 / (ħ * κ₀)
          + 3 * (J ^ 2 / (ħ * κ₀)) * (1 / 2) ^ N * (m * T)) := by
  refine le_trans ?_ (h.norm_energy_change_le hħ hT hJ hκ hN hfast hD hV m)
  set P := propagator ħ h.observable (m * T) with hP
  set E := toEuclideanCLM (𝕜 := ℂ) (total D) with hE
  have e : expectation E (P ψ) - expectation E ψ = expectation (star P * E * P - E) ψ := by
    unfold expectation
    rw [_root_.sub_apply, inner_sub_right, Complex.sub_re, mul_apply_eq_comp, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [e]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [hψ, one_mul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
  rw [hψ, mul_one]

end Propagator

/-! ### Exponentially long times -/

section Exponential

variable {ħ : ℝ} (hħ : 0 < ħ) (hT : 0 < T) {J κ₀ : ℝ} (hJ : 0 < J) (hκ : 0 < κ₀)
  (hfast : 256 * T * J ≤ κ₀ * ħ) (hD : D.HasStrength κ₀ J) (hV : ∀ t, (V t).HasStrength κ₀ J)

include hħ hT hJ hκ hfast

omit h in
/-- The number of steps `N = ⌊κ₀ ħ / (256 T J)⌋` is at least one and allowed. -/
private theorem floor_spec :
    1 ≤ ⌊κ₀ * ħ / (256 * T * J)⌋₊ ∧ 256 * ⌊κ₀ * ħ / (256 * T * J)⌋₊ * T * J ≤ κ₀ * ħ := by
  have h0 : 0 < 256 * T * J := by positivity
  refine ⟨(Nat.one_le_floor_iff _).2 ((one_le_div h0).2 hfast), ?_⟩
  have h1 := Nat.floor_le (show 0 ≤ κ₀ * ħ / (256 * T * J) from by positivity)
  rw [le_div_iff₀ h0] at h1
  linarith

omit h hfast in
/-- `2^(-⌊κ₀ ħ / (256 T J)⌋) ≤ 2 e^(-c / (T J))` with `c = (log 2) κ₀ ħ / 256`. -/
private theorem half_pow_floor_le :
    (1 / 2 : ℝ) ^ ⌊κ₀ * ħ / (256 * T * J)⌋₊
      ≤ 2 * Real.exp (-(Real.log 2 * κ₀ * ħ / 256 / (T * J))) := by
  set x := κ₀ * ħ / (256 * T * J) with hx
  have h1 : x - 1 ≤ ⌊x⌋₊ := (sub_lt_iff_lt_add.2 (Nat.lt_floor_add_one x)).le
  have e : Real.log 2 * κ₀ * ħ / 256 / (T * J) = x * Real.log 2 := by
    rw [hx]
    field_simp
  have e2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
  have e3 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, ← e2, one_div]
  rw [e, e3, ← Real.exp_natCast_mul]
  conv_rhs => arg 1; rw [e2]
  rw [← Real.exp_add, Real.exp_le_exp]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.log_nonneg one_le_two)
  linarith

include hD hV

/-- **The energy per site changes little up to exponentially long times**: with
`N = ⌊κ₀ ħ / (256 T J)⌋`, for all `m T ≤ ε 2^N ħ / J` and in every state the expectation value of
`H̄` changes by at most `|Λ| (J / κ₀) (256 T J / ħ + 3 ε)`. -/
theorem abs_energy_change_le_of_le_two_pow {ε : ℝ} (m : ℕ)
    (hm : m * T ≤ ε * 2 ^ ⌊κ₀ * ħ / (256 * T * J)⌋₊ * ħ / J)
    {ψ : EuclideanSpace ℂ (Config Q)} (hψ : ‖ψ‖ = 1) :
    |expectation (toEuclideanCLM (𝕜 := ℂ) (total D)) (propagator ħ h.observable (m * T) ψ)
        - expectation (toEuclideanCLM (𝕜 := ℂ) (total D)) ψ|
      ≤ Fintype.card Λ * (J / κ₀ * (256 * T * J / ħ + 3 * ε)) := by
  obtain ⟨hN, hf⟩ := floor_spec hħ hT hJ hκ hfast
  set N := ⌊κ₀ * ħ / (256 * T * J)⌋₊ with hNdef
  refine (h.abs_energy_change_le hħ hT hJ.le hκ hN hf hD hV m hψ).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have h1 := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 3 * (J ^ 2 / (ħ * κ₀)) * (1 / 2) ^ N by positivity)
  have e : 3 * (J ^ 2 / (ħ * κ₀)) * (1 / 2) ^ N * (ε * 2 ^ N * ħ / J) = J / κ₀ * (3 * ε) := by
    rw [div_pow, one_pow]
    field_simp
  rw [e] at h1
  refine (add_le_add le_rfl h1).trans_eq ?_
  field_simp

/-- **The bound with the exponential**:
`‖U† H̄ U - H̄‖ ≤ |Λ| (J² / (ħ κ₀)) (256 T + 6 m T e^(-c/(TJ)))`, `c = (log 2) κ₀ ħ / 256`. -/
theorem norm_energy_change_le_exp (m : ℕ) :
    ‖star (propagator ħ h.observable (m * T)) * toEuclideanCLM (𝕜 := ℂ) (total D)
          * propagator ħ h.observable (m * T) - toEuclideanCLM (𝕜 := ℂ) (total D)‖
      ≤ Fintype.card Λ * (J ^ 2 / (ħ * κ₀)
          * (256 * T + 6 * (m * T * Real.exp (-(Real.log 2 * κ₀ * ħ / 256 / (T * J)))))) := by
  obtain ⟨hN, hf⟩ := floor_spec hħ hT hJ hκ hfast
  refine (h.norm_energy_change_le hħ hT hJ.le hκ hN hf hD hV m).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have h1 := mul_le_mul_of_nonneg_left (half_pow_floor_le hħ hT hJ hκ)
    (show 0 ≤ 3 * (J ^ 2 / (ħ * κ₀)) * (m * T) by positivity)
  calc _ = 256 * T * J ^ 2 / (ħ * κ₀) + 3 * (J ^ 2 / (ħ * κ₀)) * (m * T)
          * (1 / 2) ^ ⌊κ₀ * ħ / (256 * T * J)⌋₊ := by ring
    _ ≤ 256 * T * J ^ 2 / (ħ * κ₀) + 3 * (J ^ 2 / (ħ * κ₀)) * (m * T)
          * (2 * Real.exp (-(Real.log 2 * κ₀ * ħ / 256 / (T * J)))) := add_le_add le_rfl h1
    _ = _ := by ring

end Exponential

end IsDrive

/-- `D*` is near the average of the Hamiltonian: `‖D* - H̄‖ ≤ |Λ| · 128 T J² / (ħ κ₀)`. -/
theorem norm_effectiveHamiltonian_sub_le {T ħ J κ₀ : ℝ} {D : LocalPotential Q}
    {V : ℝ → LocalPotential Q} (h : IsDrive T D V) (hħ : 0 < ħ) (hT : 0 < T) (hJ : 0 ≤ J)
    (hκ : 0 < κ₀) {N : ℕ} (hN : 1 ≤ N) (hfast : 256 * N * T * J ≤ κ₀ * ħ)
    (hD : D.HasStrength κ₀ J) (hV : ∀ t, (V t).HasStrength κ₀ J) :
    ‖effectiveHamiltonian ħ T D V N - total D‖
      ≤ Fintype.card Λ * (128 * T * J ^ 2 / (ħ * κ₀)) := by
  have e : |ħ⁻¹| * J = J / ħ := by
    rw [abs_of_pos (inv_pos.2 hħ), inv_mul_eq_div]
  have h1 := (h.smul ħ⁻¹).norm_stage_sub_le hT (div_nonneg hJ hħ.le) hκ hN
    (by rw [← mul_div_assoc, div_le_iff₀ hħ]; exact hfast) (e ▸ hD.rsmul _)
    (fun t => e ▸ (hV t).rsmul _)
  have e2 : total D = ħ • total (ħ⁻¹ • D) := by
    rw [total.map_smul_of_tower, smul_smul, mul_inv_cancel₀ hħ.ne', one_smul]
  rw [effectiveHamiltonian, e2, ← smul_sub, norm_smul, Real.norm_of_nonneg hħ.le]
  refine (mul_le_mul_of_nonneg_left h1 hħ.le).trans_eq ?_
  field_simp

/-- **The fast-drive limit**: for drives of periods `T k → 0` with the same static part and the
same strength, and for times `m k T k` with `m k T k e^(-c/(T k J)) → 0`, the change of the average
energy per site tends to zero. -/
theorem tendsto_energy_change_per_site {ħ J κ₀ : ℝ} (hħ : 0 < ħ) (hJ : 0 < J) (hκ : 0 < κ₀)
    {D : LocalPotential Q} {V : ℕ → ℝ → LocalPotential Q} {T : ℕ → ℝ} {m : ℕ → ℕ}
    (h : ∀ k, IsDrive (T k) D (V k)) (hT : ∀ k, 0 < T k) (hT0 : Tendsto T atTop (𝓝 0))
    (hD : D.HasStrength κ₀ J) (hV : ∀ k t, (V k t).HasStrength κ₀ J)
    (hm : Tendsto (fun k => m k * T k
      * Real.exp (-(Real.log 2 * κ₀ * ħ / 256 / (T k * J)))) atTop (𝓝 0)) :
    Tendsto (fun k =>
      ‖star (propagator ħ (h k).observable (m k * T k)) * toEuclideanCLM (𝕜 := ℂ) (total D)
          * propagator ħ (h k).observable (m k * T k) - toEuclideanCLM (𝕜 := ℂ) (total D)‖
        / Fintype.card Λ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k => J ^ 2 / (ħ * κ₀) * (256 * T k
      + 6 * (m k * T k * Real.exp (-(Real.log 2 * κ₀ * ħ / 256 / (T k * J)))))) atTop (𝓝 0) := by
    simpa using ((hT0.const_mul 256).add (hm.const_mul 6)).const_mul (J ^ 2 / (ħ * κ₀))
  have hev : ∀ᶠ k in atTop, 256 * T k * J ≤ κ₀ * ħ := by
    have h0 : Tendsto (fun k => 256 * T k * J) atTop (𝓝 0) := by
      simpa using (hT0.const_mul 256).mul_const J
    exact h0.eventually_le_const (mul_pos hκ hħ)
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hlim
  filter_upwards [hev] with k hk
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) (add_nonneg ?_ ?_)) ?_
  · exact mul_nonneg (by norm_num) (hT k).le
  · exact mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hT k).le) (Real.exp_pos _).le)
  rw [mul_comm _ (Fintype.card Λ : ℝ)]
  exact (h k).norm_energy_change_le_exp hħ (hT k) hJ hκ hk hD (hV k) (m k)

end PhysicsMath.QuantumMechanics.DrivenSystems

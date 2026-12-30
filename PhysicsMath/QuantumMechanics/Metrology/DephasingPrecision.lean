module

public import PhysicsMath.QuantumMechanics.Metrology.Dephasing

/-!
# Dephasing removes the advantage of entanglement

For the frequency `ω` of `Metrology/Dephasing` as the parameter the product state
`(|↑⟩ + |↓⟩)^{⊗N}` has `F = N t² e^{-2γt}`, the entangled state `(|↑…↑⟩ + |↓…↓⟩)/√2` has
`F = N² t² e^{-2Nγt}`. If a total time `T` is divided into `T/t` runs, both have the same largest
information `F T/t = N T/(2eγ)`, at `t = 1/(2γ)` and `t = 1/(2Nγ)` (Huelga and others).

## Physical assumptions
The dephasing equation of `Metrology/Dephasing` with `γ > 0`. The preparation and the measurement
take no time. The probabilities of generalized measurements as in `Metrology/Measurement`.

## Main results
- `quantumFisher_frequency_plusProbes`, `quantumFisher_frequency_ghzProbes`
- `isGreatest_rate_plusProbes`, `isGreatest_rate_ghzProbes`: the same optimum

## Not covered
Other noise, error correction, states other than these two (the optimal state under dephasing is
neither), dead time between the runs.

## References
- S. F. Huelga, C. Macchiavello, T. Pellizzari, A. K. Ekert, M. B. Plenio, J. I. Cirac,
  *Improvement of Frequency Standards with Quantum Entanglement*, Phys. Rev. Lett. 79, 3865 (1997)
-/

@[expose] public section

open Finset Matrix InnerProductSpace Set
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace PhysicsMath.QuantumMechanics.Metrology

open Foundations Mathematics ManyBody MixedStates MixedStates.DensityOperator Channels
  CondensedMatter.QuantumSpins

variable {N : ℕ}

/-! ### The information about the frequency -/

/-- The derivative of the state with respect to the frequency is `-it [J_z, ρ]`. -/
theorem hasDerivAt_frequencyState (ψ : State (SpinProbes N)) (ω γ t : ℝ) (h : 0 ≤ γ * t) :
    HasDerivAt (fun w => (frequencyState ψ w γ t h).op)
      ((t : ℂ) • rotationDeriv (frequencyState ψ ω γ t h)
        (collectiveSpin N 2 : Op (SpinProbes N))) ω := by
  have h1 := (hasDerivAt_rotatedState (dephasedState ψ _ (exp_neg_mul_mem_Icc h))
    (collectiveSpin N 2) (ω * t)).scomp ω ((hasDerivAt_id ω).mul_const t)
  rw [one_mul, Complex.coe_smul] at *
  exact h1

private theorem quantumFisher_frequency (ψ : State (SpinProbes N)) (ω γ t : ℝ) (h : 0 ≤ γ * t) :
    quantumFisher (frequencyState ψ ω γ t h)
        ((t : ℂ) • rotationDeriv (frequencyState ψ ω γ t h)
          (collectiveSpin N 2 : Op (SpinProbes N)))
      = t ^ 2 * quantumFisher (dephasedState ψ _ (exp_neg_mul_mem_Icc h))
        (rotationDeriv (dephasedState ψ _ (exp_neg_mul_mem_Icc h))
          (collectiveSpin N 2 : Op (SpinProbes N))) := by
  have hsmul : ∀ (ρ : DensityOperator (SpinProbes N)) (D : Op (SpinProbes N)),
      quantumFisher ρ ((t : ℂ) • D) = t ^ 2 * quantumFisher ρ D := by
    intro ρ D
    simp only [quantumFisher, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [_root_.smul_apply, inner_smul_right, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    ring
  rw [hsmul, frequencyState, quantumFisher_rotatedState]

/-! #### The product state -/

private theorem plusProbes_apply (s : Fin N → Fin 2) :
    (plusProbes N).vec s = (((√2 : ℝ) : ℂ)⁻¹) ^ N := by
  change ∏ i : Fin N, (((√2 : ℝ) : ℂ)⁻¹ • (spinKet 0 + spinKet 1)) (s i) = _
  have h : ∀ q : Fin 2, (((√2 : ℝ) : ℂ)⁻¹ • (spinKet 0 + spinKet 1)) q = ((√2 : ℝ) : ℂ)⁻¹ := by
    intro q
    fin_cases q <;> simp [spinKet]
  simp only [h, prod_const, card_univ, Fintype.card_fin]

private theorem densityMatrix_dephased_plus {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1)
    (s s' : Fin N → Fin 2) :
    spinDensityMatrix (dephasedState (plusProbes N) η hη) s s'
      = (η : ℂ) ^ differingSpins s s' * (2⁻¹ : ℂ) ^ N := by
  have h : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  rw [densityMatrix_dephasedState, plusProbes_apply, plusProbes_apply, map_pow, map_inv₀,
    Complex.conj_ofReal, ← mul_pow, h]

/-- The other state of a spin. -/
private def other (q : Fin 2) : Fin 2 := if q = 0 then 1 else 0

private theorem spinMatrix_one_mulSum (q : Fin 2) (f : Fin 2 → ℂ) :
    ∑ r, spinMatrix 1 1 q r * f r
      = -Complex.I * ((1 / 2 - (q : ℕ) : ℝ) : ℂ) * f (other q) := by
  rw [spinMatrix_one_eq_pauli, Fin.sum_univ_two]
  fin_cases q <;> simp [pauliSigma, other] <;> ring_nf; simp

private theorem differingSpins_update (s s' : Fin N → Fin 2) (i : Fin N) :
    differingSpins (Function.update s i (other (s i))) s'
        + (if s i = s' i then 0 else 1)
      = differingSpins s s' + (if s i = s' i then 1 else 0) := by
  have h : ∀ u : Fin N → Fin 2, differingSpins u s'
      = (if u i ≠ s' i then 1 else 0) + ∑ j ∈ univ.erase i, if u j ≠ s' j then 1 else 0 := by
    intro u
    rw [differingSpins, card_filter]
    exact (add_sum_erase univ (fun j => if u j ≠ s' j then 1 else 0) (mem_univ i)).symm
  have h2 : ∑ j ∈ univ.erase i,
        (if Function.update s i (other (s i)) j ≠ s' j then 1 else 0)
      = ∑ j ∈ univ.erase i, if s j ≠ s' j then 1 else 0 :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  have h3 : ∀ q q' : Fin 2, (if other q ≠ q' then 1 else 0) = if q = q' then 1 else 0 := by
    decide
  rw [h, h s, h2, Function.update_self, h3]
  split_ifs <;> omega

/-- `J_y` applied to the density matrix of the dephased product state. -/
private theorem totalSpin_one_mul_densityMatrix {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) (hη0 : η ≠ 0)
    (s s' : Fin N → Fin 2) :
    ((totalSpin 1 univ 1 : SpinOp (Fin N) 1)
        * spinDensityMatrix (dephasedState (plusProbes N) η hη)) s s'
      = -Complex.I * spinDensityMatrix (dephasedState (plusProbes N) η hη) s s'
        * ∑ i, ((1 / 2 - (s i : ℕ) : ℝ) : ℂ) * (if s i = s' i then (η : ℂ) else (η : ℂ)⁻¹) := by
  have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη0
  rw [totalSpin, sum_mul, Matrix.sum_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [spin, Matrix.mul_apply]
  change (onSite (Q := fun _ : Fin N => Fin 2) i (spinMatrix 1 1)
    *ᵥ fun t => spinDensityMatrix (dephasedState (plusProbes N) η hη) t s') s = _
  rw [onSite_mulVec_apply, spinMatrix_one_mulSum]
  have h : (η : ℂ) ^ differingSpins (Function.update s i (other (s i))) s'
      = (η : ℂ) ^ differingSpins s s' * (if s i = s' i then (η : ℂ) else (η : ℂ)⁻¹) := by
    have h1 := differingSpins_update s s' i
    split_ifs at h1 ⊢
    · rw [← pow_succ, ← h1, add_zero]
    · rw [add_zero] at h1
      rw [← h1, pow_succ, mul_inv_cancel_right₀ hηC]
  rw [densityMatrix_dephased_plus, densityMatrix_dephased_plus, h]
  ring

/-- `L = 2η J_y` is a symmetric logarithmic derivative of the dephased product state. -/
private theorem isSLD_dephased_plus {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) (hη0 : η ≠ 0) :
    IsSLD (dephasedState (plusProbes N) η hη)
      (rotationDeriv (dephasedState (plusProbes N) η hη)
        (collectiveSpin N 2 : Op (SpinProbes N)))
      (((2 * η : ℝ) : ℂ) • (collectiveSpin N 1 : Op (SpinProbes N))) := by
  set ρ := dephasedState (plusProbes N) η hη with hρ
  refine ⟨IsSelfAdjoint.smul (Complex.conj_ofReal _) (collectiveSpin N 1).2, ?_⟩
  apply (toEuclideanCLM (𝕜 := ℂ)).symm.injective
  have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη0
  have hJ : ∀ a, (toEuclideanCLM (𝕜 := ℂ)).symm.toAlgEquiv
      (collectiveSpin N a : Op (SpinProbes N)) = (totalSpin 1 univ a : SpinOp (Fin N) 1) :=
    fun a => toEuclideanCLM_symm_collectiveSpin a
  simp only [rotationDeriv, map_smul, map_sub, map_add, map_mul, smul_mul_assoc, mul_smul_comm,
    hJ]
  change (-Complex.I) • ((totalSpin 1 univ 2 : SpinOp (Fin N) 1) * spinDensityMatrix ρ
      - spinDensityMatrix ρ * totalSpin 1 univ 2)
    = (2 : ℂ)⁻¹ • (((2 * η : ℝ) : ℂ)
        • ((totalSpin 1 univ 1 : SpinOp (Fin N) 1) * spinDensityMatrix ρ)
      + ((2 * η : ℝ) : ℂ) • (spinDensityMatrix ρ * totalSpin 1 univ 1))
  have hM : (spinDensityMatrix ρ).IsHermitian := by
    have h : IsSelfAdjoint ρ.op := ρ.isPositive.isSelfAdjoint
    exact h.map (toEuclideanCLM (𝕜 := ℂ)).symm
  have hright : ∀ s s', (spinDensityMatrix ρ * (totalSpin 1 univ 1 : SpinOp (Fin N) 1)) s s'
      = conj (((totalSpin 1 univ 1 : SpinOp (Fin N) 1) * spinDensityMatrix ρ) s' s) := by
    intro s s'
    have h := conjTranspose_mul (totalSpin 1 univ 1 : SpinOp (Fin N) 1) (spinDensityMatrix ρ)
    rw [hM.eq, (isHermitian_totalSpin 1 univ 1).eq] at h
    rw [← h]
    rfl
  ext s s'
  have hsymm : differingSpins s' s = differingSpins s s' := by
    simp only [differingSpins, ne_comm]
  have hconj : conj (spinDensityMatrix ρ s' s) = spinDensityMatrix ρ s s' := hM.apply s s'
  rw [totalSpin_two_eq, Matrix.smul_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal,
    Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hright,
    totalSpin_one_mul_densityMatrix hη hη0, totalSpin_one_mul_densityMatrix hη hη0, ← hρ]
  have hsum : conj (∑ i, ((1 / 2 - (s' i : ℕ) : ℝ) : ℂ)
        * (if s' i = s i then (η : ℂ) else (η : ℂ)⁻¹))
      = ∑ i, ((1 / 2 - (s' i : ℕ) : ℝ) : ℂ) * (if s i = s' i then (η : ℂ) else (η : ℂ)⁻¹) := by
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, Complex.conj_ofReal, apply_ite conj, map_inv₀, Complex.conj_ofReal]
    simp only [eq_comm]
  have hdiff : (η : ℂ) * ((∑ i, ((1 / 2 - (s i : ℕ) : ℝ) : ℂ)
          * (if s i = s' i then (η : ℂ) else (η : ℂ)⁻¹))
        - ∑ i, ((1 / 2 - (s' i : ℕ) : ℝ) : ℂ) * (if s i = s' i then (η : ℂ) else (η : ℂ)⁻¹))
      = (magnetization s : ℂ) - (magnetization s' : ℂ) := by
    rw [magnetization, magnetization, Complex.ofReal_sum, Complex.ofReal_sum,
      ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [h]
      ring
    · field_simp
  rw [map_mul, map_mul, hsum, hconj, map_neg, Complex.conj_I]
  simp only [smul_eq_mul]
  push_cast at hdiff ⊢
  linear_combination Complex.I * spinDensityMatrix ρ s s' * hdiff

private theorem expectation_dephased_plus_sq {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    (dephasedState (plusProbes N) η hη).expectation
        ((collectiveSpin N 1 : Op (SpinProbes N)) * (collectiveSpin N 1 : Op (SpinProbes N)))
      = N / 4 := by
  rw [expectation_dephasedState]
  have h : ∀ b : Fin N → Fin 2, (ofState (phaseFlip b (plusProbes N))).expectation
      ((collectiveSpin N 1 : Op (SpinProbes N)) * (collectiveSpin N 1 : Op (SpinProbes N)))
      = N / 4 := by
    intro b
    set v : Fin 2 → State (EuclideanSpace ℂ (Fin 2)) := fun c =>
      ⟨((√2 : ℝ) : ℂ)⁻¹ • (spinKet 0 + flipSign c 1 • spinKet 1), by
        have h : ‖spinKet 0 + flipSign c 1 • spinKet 1‖ ^ 2 = 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          fin_cases c <;> simp [spinKet, flipSign] <;> norm_num
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [norm_smul, mul_pow, h, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt zero_le_two, one_pow,
          inv_mul_cancel₀ two_ne_zero]⟩ with hv
    have hflip : (phaseFlip b (plusProbes N)).vec = (prodState fun i => v (b i)).vec := by
      refine PiLp.ext fun s => ?_
      change (∏ i, flipSign (b i) (s i)) * (plusProbes N).vec s = ∏ i, (v (b i)).vec (s i)
      have h : ∀ c q : Fin 2, (v c).vec q = flipSign c q * ((√2 : ℝ) : ℂ)⁻¹ := by
        intro c q
        fin_cases c <;> fin_cases q <;> simp [hv, spinKet, flipSign]
      simp only [h, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, plusProbes_apply]
    have hexp : ∀ c, Foundations.expectation (spinHalf 1 : Op (EuclideanSpace ℂ (Fin 2)))
        (v c).vec = 0 := by
      intro c
      have h := sq_add_sq_spinHalf_eq_variance (v c)
      have hz : Foundations.expectation (spinHalf 2 : Op (EuclideanSpace ℂ (Fin 2))) (v c).vec
          = 0 := by
        have h2 : (spinHalf 2 : Op (EuclideanSpace ℂ (Fin 2))) (v c).vec
            = ((√2 : ℝ) : ℂ)⁻¹ • ((2⁻¹ : ℂ) • (spinKet 0 - flipSign c 1 • spinKet 1)) := by
          change (spinHalf 2 : Op (EuclideanSpace ℂ (Fin 2)))
            (((√2 : ℝ) : ℂ)⁻¹ • (spinKet 0 + flipSign c 1 • spinKet 1)) = _
          rw [map_smul, map_add, map_smul, spinHalf_two_spinKet, spinHalf_two_spinKet]
          congr 1
          norm_num
          module
        rw [Foundations.expectation, h2]
        change (⟪((√2 : ℝ) : ℂ)⁻¹ • (spinKet 0 + flipSign c 1 • spinKet 1), _⟫_ℂ).re = 0
        fin_cases c <;> simp [PiLp.inner_apply, Fin.sum_univ_two, spinKet, flipSign]
      have hvar : variance (spinHalf 2 : Op (EuclideanSpace ℂ (Fin 2))) (v c).vec = 1 / 4 := by
        rw [variance, hz, Complex.ofReal_zero, zero_smul, sub_zero, norm_spinHalf_apply,
          (v c).norm_vec]
        norm_num
      have hx : Foundations.expectation (spinHalf 0 : Op (EuclideanSpace ℂ (Fin 2))) (v c).vec ^ 2
          = 1 / 4 := by
        have hr : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        have h3 : Foundations.expectation (spinHalf 0 : Op (EuclideanSpace ℂ (Fin 2))) (v c).vec
            = if c = 0 then 1 / 2 else -(1 / 2) := by
          rw [Foundations.expectation, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
            RCLike.inner_apply, (spinHalf_apply_zero 0 _).1, (spinHalf_apply_zero 0 _).2]
          have h4 : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
            rw [← mul_inv, ← Complex.ofReal_mul, hr, Complex.ofReal_ofNat]
          fin_cases c <;> simp [hv, spinKet, flipSign, pauliSigma] <;> ring_nf <;>
            norm_num [sq, h4, hr]
        rw [h3]
        split <;> norm_num
      rw [hx, hvar] at h
      exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have hmean : Foundations.expectation (collectiveSpin N 1 : Op (SpinProbes N))
        (prodState fun i => v (b i)).vec = 0 := by
      rw [collectiveSpin, (variance_generator_prodState _ _).1]
      exact sum_eq_zero fun i _ => hexp _
    have hvar : variance (collectiveSpin N 1 : Op (SpinProbes N))
        (prodState fun i => v (b i)).vec = N / 4 := by
      rw [collectiveSpin, (variance_generator_prodState _ _).2]
      have h : ∀ i, variance (spinHalf 1 : Op (EuclideanSpace ℂ (Fin 2))) (v (b i)).vec
          = 1 / 4 := fun i => by
        rw [variance, hexp, Complex.ofReal_zero, zero_smul, sub_zero, norm_spinHalf_apply,
          (v (b i)).norm_vec]
        norm_num
      simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have h1 := variance_eq (collectiveSpin N 1) (prodState fun i => v (b i))
    rw [hmean, hvar, zero_pow two_ne_zero, sub_zero] at h1
    rw [expectation_ofState, hflip, ← h1]
  simp only [h, ← sum_mul, sum_flipWeight, one_mul]

/-- **The product state under dephasing**: `F = N t² e^{-2γt}` for the frequency. -/
theorem quantumFisher_frequency_plusProbes (ω γ t : ℝ) (h : 0 ≤ γ * t) :
    quantumFisher (frequencyState (plusProbes N) ω γ t h)
        ((t : ℂ) • rotationDeriv (frequencyState (plusProbes N) ω γ t h)
          (collectiveSpin N 2 : Op (SpinProbes N)))
      = N * t ^ 2 * Real.exp (-(2 * γ * t)) := by
  set η := Real.exp (-(γ * t)) with hη
  have hsld := isSLD_dephased_plus (N := N) (exp_neg_mul_mem_Icc h) (Real.exp_pos _).ne'
  have h2 : Real.exp (-(2 * γ * t)) = η ^ 2 := by
    rw [hη, sq, ← Real.exp_add]
    congr 1
    ring
  have h3 : (((2 * η : ℝ) : ℂ) • (collectiveSpin N 1 : Op (SpinProbes N)))
        * (((2 * η : ℝ) : ℂ) • (collectiveSpin N 1 : Op (SpinProbes N)))
      = (((2 * η) ^ 2 : ℝ) : ℂ) • ((collectiveSpin N 1 : Op (SpinProbes N))
        * (collectiveSpin N 1 : Op (SpinProbes N))) := by
    rw [smul_mul_smul_comm, ← Complex.ofReal_mul, sq]
  rw [quantumFisher_frequency, ← hsld.expectation_mul_self, h3, expectation_smul,
    expectation_dephased_plus_sq, h2]
  ring

/-! #### The entangled state -/

/-- **The entangled state under dephasing**: `F = N² t² e^{-2Nγt}` for the frequency. -/
theorem quantumFisher_frequency_ghzProbes (hN : 0 < N) (ω γ t : ℝ) (h : 0 ≤ γ * t) :
    quantumFisher (frequencyState (ghzProbes N hN) ω γ t h)
        ((t : ℂ) • rotationDeriv (frequencyState (ghzProbes N hN) ω γ t h)
          (collectiveSpin N 2 : Op (SpinProbes N)))
      = N ^ 2 * t ^ 2 * Real.exp (-(2 * N * γ * t)) := by
  set η := Real.exp (-(γ * t)) with hη
  have hηI := exp_neg_mul_mem_Icc h
  set ρ := dephasedState (ghzProbes N hN) η hηI with hρ
  set e : Fin 2 → SpinProbes N := fun q => EuclideanSpace.single (fun _ => q) 1 with he
  set P : Fin 2 → Fin 2 → Op (SpinProbes N) := fun p q => rankOne ℂ (e p) (e q) with hP
  have hne : (fun _ : Fin N => (0 : Fin 2)) ≠ fun _ => 1 := fun h =>
    zero_ne_one (congrFun h ⟨0, hN⟩)
  have hee : ∀ p q, ⟪e p, e q⟫_ℂ = if p = q then 1 else 0 := by
    intro p q
    have h1 : (fun _ : Fin N => p) = (fun _ => q) ↔ p = q :=
      ⟨fun h => congrFun h ⟨0, hN⟩, fun h => h ▸ rfl⟩
    simp only [he, EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply, h1]
  have hPP : ∀ p q r u, P p q * P r u = if q = r then P p u else 0 := by
    intro p q r u
    simp only [hP, ContinuousLinearMap.mul_def, rankOne_comp_rankOne, hee]
    split_ifs
    exacts [one_smul _ _, zero_smul _ _]
  -- the basis states of all spins up and all spins down
  have hket : ∀ q, prodVec (fun _ : Fin N => spinKet q) = e q := by
    intro q
    refine PiLp.ext fun s => ?_
    change ∏ i : Fin N, spinKet q (s i) = e q s
    simp only [spinKet, he, PiLp.single_apply]
    split_ifs with hs
    · subst hs
      simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have hψ : (ghzProbes N hN).vec = ((√2 : ℝ) : ℂ)⁻¹ • (e 0 + e 1) := by
    change ghzProbesVec N = _
    rw [ghzProbesVec, hket, hket]
  have hroot : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  have hop : ρ.op = (2⁻¹ : ℂ) • (P 0 0 + P 1 1 + ((η ^ N : ℝ) : ℂ) • (P 0 1 + P 1 0)) := by
    apply (toEuclideanCLM (𝕜 := ℂ)).symm.injective
    change spinDensityMatrix ρ = _
    ext s s'
    have hPm : ∀ p q, (toEuclideanCLM (𝕜 := ℂ)).symm (P p q) s s'
        = e p s * conj (e q s') := by
      intro p q
      have h1 : P p q = toEuclideanCLM (𝕜 := ℂ)
          (Matrix.of fun a b => e p a * conj (e q b)) := by
        refine ContinuousLinearMap.ext fun x => PiLp.ext fun a => ?_
        rw [ofLp_toEuclideanCLM]
        change (⟪e q, x⟫_ℂ • e p) a = _
        rw [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, sum_mul]
        refine sum_congr rfl fun b _ => ?_
        rw [RCLike.inner_apply]
        change x b * conj (e q b) * e p a = e p a * conj (e q b) * x b
        ring
      rw [h1, StarAlgEquiv.symm_apply_apply, of_apply]
    have hdiff : ∀ p q : Fin 2, differingSpins (fun _ : Fin N => p) (fun _ => q)
        = if p = q then 0 else N := by
      intro p q
      unfold differingSpins
      split_ifs with h
      · simp [h]
      · simp [h]
    have hPm' : ∀ p q, (toEuclideanCLM (𝕜 := ℂ)).symm.toAlgEquiv (P p q) s s'
        = e p s * conj (e q s') := hPm
    rw [hρ, densityMatrix_dephasedState, hψ]
    simp only [map_smul, map_add, Matrix.smul_apply, Matrix.add_apply, hPm', PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul, map_mul, map_inv₀, Complex.conj_ofReal]
    have hcase : ∀ u : Fin N → Fin 2, (e 0 u = 1 ∧ e 1 u = 0 ∧ u = fun _ => 0)
        ∨ (e 0 u = 0 ∧ e 1 u = 1 ∧ u = fun _ => 1) ∨ (e 0 u = 0 ∧ e 1 u = 0) := by
      intro u
      simp only [he, PiLp.single_apply]
      by_cases h0 : u = fun _ => 0
      · refine Or.inl ⟨ite_eq_left h0, ite_eq_right fun h1 => hne (h0.symm.trans h1), h0⟩
      by_cases h1 : u = fun _ => 1
      · exact Or.inr (Or.inl ⟨ite_eq_right h0, ite_eq_left h1, h1⟩)
      · exact Or.inr (Or.inr ⟨ite_eq_right h0, ite_eq_right h1⟩)
    have h10 : (1 : Fin 2) ≠ 0 := one_ne_zero
    have h01 : (0 : Fin 2) ≠ 1 := zero_ne_one
    rcases hcase s with ⟨a0, a1, rfl⟩ | ⟨a0, a1, rfl⟩ | ⟨a0, a1⟩ <;>
      rcases hcase s' with ⟨b0, b1, rfl⟩ | ⟨b0, b1, rfl⟩ | ⟨b0, b1⟩ <;>
      simp only [a0, a1, b0, b1, hdiff, ite_true, ite_eq_right h10, ite_eq_right h01, map_one,
        map_zero, mul_zero, mul_one, zero_mul, add_zero, zero_add, pow_zero, one_mul,
        Complex.ofReal_pow] <;>
      rw [← hroot] <;> ring
  set D := rotationDeriv ρ (collectiveSpin N 2 : Op (SpinProbes N)) with hD
  set c : ℂ := -Complex.I * ((N * η ^ N / 2 : ℝ) : ℂ) with hc
  have hDP : D = c • (P 0 1 - P 1 0) := by
    have hJe : ∀ q : Fin 2, (collectiveSpin N 2 : Op (SpinProbes N)) (e q)
        = ((N * (1 / 2 - (q : ℕ)) : ℝ) : ℂ) • e q := by
      intro q
      have h1 : magnetization (fun _ : Fin N => q) = N * (1 / 2 - (q : ℕ)) := by
        rw [magnetization, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [he, collectiveSpin_two_single, h1]
    have hJP : ∀ p q, (collectiveSpin N 2 : Op (SpinProbes N)) * P p q
        = ((N * (1 / 2 - (p : ℕ)) : ℝ) : ℂ) • P p q := by
      intro p q
      refine ContinuousLinearMap.ext fun x => ?_
      simp only [hP, mul_apply_eq_comp, _root_.smul_apply, rankOne_apply, map_smul, hJe]
      rw [smul_comm]
    have hPJ : ∀ p q, P p q * (collectiveSpin N 2 : Op (SpinProbes N))
        = ((N * (1 / 2 - (q : ℕ)) : ℝ) : ℂ) • P p q := by
      intro p q
      refine ContinuousLinearMap.ext fun x => ?_
      have h1 : ⟪e q, (collectiveSpin N 2 : Op (SpinProbes N)) x⟫_ℂ
          = ((N * (1 / 2 - (q : ℕ)) : ℝ) : ℂ) * ⟪e q, x⟫_ℂ := by
        have h2 : ⟪(collectiveSpin N 2 : Op (SpinProbes N)) (e q), x⟫_ℂ
            = ⟪e q, (collectiveSpin N 2 : Op (SpinProbes N)) x⟫_ℂ :=
          (collectiveSpin N 2).2.isSymmetric _ _
        rw [← h2, hJe, inner_smul_left, Complex.conj_ofReal]
      simp only [hP, mul_apply_eq_comp, _root_.smul_apply, rankOne_apply, h1, smul_smul]
    rw [hD, rotationDeriv, hop, hc]
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hJP, hPJ, Fin.val_zero,
      Fin.val_one]
    push_cast
    module
  have hanti : D * ρ.op + ρ.op * D = D := by
    have h10 : (1 : Fin 2) ≠ 0 := one_ne_zero
    have h01 : (0 : Fin 2) ≠ 1 := zero_ne_one
    rw [hDP, hop]
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul, hPP,
      ite_true, ite_eq_right h10, ite_eq_right h01]
    module
  have hsld : IsSLD ρ D ((2 : ℂ) • D) := by
    have hDsa : IsSelfAdjoint D := by
      obtain ⟨L, hL⟩ := (isTangent_rotationDeriv ρ (collectiveSpin N 2)).exists_isSLD
      exact hL.isSelfAdjoint_deriv
    refine ⟨IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) hDsa, ?_⟩
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, hanti, inv_smul_smul₀ two_ne_zero]
  have hsq : ((2 : ℂ) • D) * ((2 : ℂ) • D)
      = (((N * η ^ N) ^ 2 : ℝ) : ℂ) • (P 0 0 + P 1 1) := by
    have h10 : (1 : Fin 2) ≠ 0 := one_ne_zero
    have h01 : (0 : Fin 2) ≠ 1 := zero_ne_one
    have hc2 : c * c = -(((N * η ^ N) ^ 2 : ℝ) : ℂ) / 4 := by
      rw [hc]
      push_cast
      linear_combination ((N : ℂ) * (η : ℂ) ^ N) ^ 2 / 4 * Complex.I_mul_I
    have h1 : (P 0 1 - P 1 0) * (P 0 1 - P 1 0) = -(P 0 0 + P 1 1) := by
      simp only [mul_sub, sub_mul, hPP, ite_true, ite_eq_right h10, ite_eq_right h01]
      abel
    rw [hDP, smul_mul_smul_comm, smul_mul_smul_comm, h1, hc2]
    module
  have htr : ρ.expectation (P 0 0 + P 1 1) = 1 := by
    have htrP : ∀ p q, tr (P p q) = if q = p then 1 else 0 := fun p q => by
      simp only [hP, tr_rankOne, hee]
    have h10 : (1 : Fin 2) ≠ 0 := one_ne_zero
    have h01 : (0 : Fin 2) ≠ 1 := zero_ne_one
    have hadd : ∀ X Y : Op (SpinProbes N), tr (X + Y) = tr X + tr Y := fun X Y => by simp [tr]
    rw [DensityOperator.expectation, hop]
    simp only [mul_add, add_mul, smul_mul_assoc, hPP, ite_true,
      ite_eq_right h10, ite_eq_right h01, add_zero, zero_add, hadd, tr_smul, htrP,
      mul_zero, mul_one]
    norm_num
  have h2 : Real.exp (-(2 * N * γ * t)) = (η ^ N) ^ 2 := by
    rw [hη, ← pow_mul, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [quantumFisher_frequency, ← hρ, ← hD, ← hsld.expectation_mul_self, hsq, expectation_smul,
    htr, h2]
  ring

/-! ### The best duration of a run -/

/-- `t e^{-at}` is largest at `t = 1/a`, where it is `1/(e a)`. -/
private theorem isGreatest_mul_exp {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) {f : ℝ → ℝ}
    (hf : ∀ t, 0 < t → f t = C * (t * Real.exp (-(a * t)))) :
    IsGreatest (f '' Ioi 0) (C / (Real.exp 1 * a)) ∧ f (1 / a) = C / (Real.exp 1 * a) := by
  have hval : f (1 / a) = C / (Real.exp 1 * a) := by
    rw [hf _ (one_div_pos.mpr ha), mul_one_div_cancel ha.ne', Real.exp_neg]
    field_simp
  refine ⟨⟨⟨1 / a, one_div_pos.mpr ha, hval⟩, ?_⟩, hval⟩
  rintro _ ⟨t, ht, rfl⟩
  have h1 := Real.mul_exp_neg_le_exp_neg_one (a * t)
  rw [hf t ht]
  have h2 : C / (Real.exp 1 * a) = C * (Real.exp (-1) / a) := by
    rw [Real.exp_neg]
    field_simp
  rw [h2]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [le_div_iff₀ ha]
  linear_combination h1

/-- **Runs with the product state**: a total time `T` divided into runs of the length `t` gives at
most the information `F T/t = N T/(2eγ)`, reached for `t = 1/(2γ)`. -/
theorem isGreatest_rate_plusProbes (ω : ℝ) {γ T : ℝ} (hγ : 0 < γ) (hT : 0 ≤ T)
    {F : ℝ → ℝ} (hF : ∀ t (ht : 0 < t), F t
      = quantumFisher (frequencyState (plusProbes N) ω γ t (mul_pos hγ ht).le)
          ((t : ℂ) • rotationDeriv (frequencyState (plusProbes N) ω γ t (mul_pos hγ ht).le)
            (collectiveSpin N 2 : Op (SpinProbes N)))) :
    IsGreatest ((fun t => F t * (T / t)) '' Ioi 0) (N * T / (2 * Real.exp 1 * γ)) ∧
      F (1 / (2 * γ)) * (T / (1 / (2 * γ))) = N * T / (2 * Real.exp 1 * γ) := by
  have h := isGreatest_mul_exp (a := 2 * γ) (C := N * T) (mul_pos two_pos hγ)
    (mul_nonneg (Nat.cast_nonneg _) hT) (f := fun t => F t * (T / t)) fun t ht => by
      rw [hF t ht, quantumFisher_frequency_plusProbes]
      have := ht.ne'
      field_simp
  have e : Real.exp 1 * (2 * γ) = 2 * Real.exp 1 * γ := by ring
  rwa [e] at h

/-- **Runs with the entangled state** give at most the same information `N T/(2eγ)`, reached for
the `N` times shorter runs `t = 1/(2Nγ)`: the entanglement of this state is of no use. -/
theorem isGreatest_rate_ghzProbes (hN : 0 < N) (ω : ℝ) {γ T : ℝ} (hγ : 0 < γ) (hT : 0 ≤ T)
    {F : ℝ → ℝ} (hF : ∀ t (ht : 0 < t), F t
      = quantumFisher (frequencyState (ghzProbes N hN) ω γ t (mul_pos hγ ht).le)
          ((t : ℂ) • rotationDeriv (frequencyState (ghzProbes N hN) ω γ t (mul_pos hγ ht).le)
            (collectiveSpin N 2 : Op (SpinProbes N)))) :
    IsGreatest ((fun t => F t * (T / t)) '' Ioi 0) (N * T / (2 * Real.exp 1 * γ)) ∧
      F (1 / (2 * N * γ)) * (T / (1 / (2 * N * γ))) = N * T / (2 * Real.exp 1 * γ) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h := isGreatest_mul_exp (a := 2 * N * γ) (C := N ^ 2 * T)
    (mul_pos (mul_pos two_pos hN') hγ) (mul_nonneg (sq_nonneg _) hT)
    (f := fun t => F t * (T / t)) fun t ht => by
      rw [hF t ht, quantumFisher_frequency_ghzProbes]
      have := ht.ne'
      field_simp
  have e : (N : ℝ) ^ 2 * T / (Real.exp 1 * (2 * N * γ)) = N * T / (2 * Real.exp 1 * γ) := by
    have := hN'.ne'
    field_simp
  rwa [e] at h

end PhysicsMath.QuantumMechanics.Metrology

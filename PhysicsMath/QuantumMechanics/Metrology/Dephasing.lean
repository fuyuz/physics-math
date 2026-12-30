module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.QuantumMechanics.Metrology.SpinProbes

/-!
# Precession of `N` spins with dephasing

`N` spins one half accumulate the phase `ω t` about the `z` axis, and each of them loses its
coherence like `e^{-γt}`. In the basis of the eigenstates `s` of all `S^z` the density matrix obeys
`dρ_{ss'}/dt = (-iω (m_s - m_{s'}) - γ h(s,s')) ρ_{ss'}`, where `m_s` is the eigenvalue of `J_z`
and `h(s,s')` the number of spins in which `s` and `s'` differ. The equation has one solution: each
spin independently is flipped in phase with the probability `(1 - e^{-γt})/2` and all spins are
rotated by `ω t`.

## Physical assumptions
The dephasing equation above, with the rate `γ ≥ 0` for each spin independently, is an input that
describes the noise; `IsDephasingEvolution` states it.

## Main definitions
- `IsDephasingEvolution ω γ ρ`
- `dephasedState ψ η`, `frequencyState ψ ω γ t`

## Main results
- `IsDephasingEvolution.apply_eq`: the solution is unique
- `isDephasingEvolution_frequencyState`: it exists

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

/-- The density matrix of a state of `N` spins in the basis of the eigenstates of all `S^z`. -/
noncomputable def spinDensityMatrix (ρ : DensityOperator (SpinProbes N)) :
    SpinOp (Fin N) 1 :=
  (toEuclideanCLM (𝕜 := ℂ)).symm ρ.op

/-- The eigenvalue `m_s` of `J_z` in the basis state `s`. -/
noncomputable def magnetization (s : Fin N → Fin 2) : ℝ := ∑ i, (1 / 2 - (s i : ℕ) : ℝ)

/-- The number of spins in which two basis states differ. -/
def differingSpins (s s' : Fin N → Fin 2) : ℕ := #{i | s i ≠ s' i}

/-- **Precession with dephasing**: `dρ_{ss'}/dt = (-iω (m_s - m_{s'}) - γ h(s,s')) ρ_{ss'}` for
`t ≥ 0`. -/
def IsDephasingEvolution (ω γ : ℝ) (ρ : ℝ → DensityOperator (SpinProbes N)) : Prop :=
  ∀ s s', ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt (fun u => spinDensityMatrix (ρ u) s s')
      ((-Complex.I * ω * (magnetization s - magnetization s') - γ * differingSpins s s')
        * spinDensityMatrix (ρ t) s s') (Ici 0) t

/-- **The solution of the dephasing equation is unique**:
`ρ_{ss'}(t) = e^{(-iω (m_s - m_{s'}) - γ h) t} ρ_{ss'}(0)`. -/
theorem IsDephasingEvolution.apply_eq {ω γ : ℝ} {ρ : ℝ → DensityOperator (SpinProbes N)}
    (h : IsDephasingEvolution ω γ ρ) (s s' : Fin N → Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    spinDensityMatrix (ρ t) s s'
      = Complex.exp ((-Complex.I * ω * (magnetization s - magnetization s')
          - γ * differingSpins s s') * t) * spinDensityMatrix (ρ 0) s s' := by
  set c : ℂ := -Complex.I * ω * (magnetization s - magnetization s') - γ * differingSpins s s'
    with hc
  set f : ℝ → ℂ := fun u => Complex.exp (-c * u) * spinDensityMatrix (ρ u) s s' with hf
  have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt f 0 (Ici 0) u := by
    intro u hu
    have h1 : HasDerivAt (fun x : ℝ => Complex.exp (-c * x)) (Complex.exp (-c * u) * -c) u := by
      simpa using ((hasDerivAt_id u).ofReal_comp.const_mul (-c)).cexp
    refine (h1.hasDerivWithinAt.mul (h s s' u hu)).congr_deriv ?_
    rw [← hc]
    ring
  have hconst : f t = f 0 := by
    refine constant_of_has_deriv_right_zero (a := 0) (b := t)
      (fun u hu => ((hd u hu.1).continuousWithinAt).mono Icc_subset_Ici_self)
      (fun u hu => (hd u hu.1).mono (Ici_subset_Ici.mpr hu.1)) t ⟨ht, le_rfl⟩
  simp only [hf, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hconst
  rw [← hconst, ← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero,
    one_mul]

/-! ### The solution -/

/-- The sign that a flip of the phase of one spin gives a basis state. -/
def flipSign (b q : Fin 2) : ℂ := if b = 1 ∧ q = 1 then -1 else 1

/-- The vector after flipping the phases of the spins with `b i = 1`. -/
noncomputable def phaseFlip (b : Fin N → Fin 2) (ψ : State (SpinProbes N)) :
    State (SpinProbes N) :=
  ⟨WithLp.toLp 2 fun s => (∏ i, flipSign (b i) (s i)) * ψ.vec s, by
    have h : ∀ s : Fin N → Fin 2, ‖∏ i, flipSign (b i) (s i)‖ = 1 := fun s => by
      rw [norm_prod]
      refine prod_eq_one fun i _ => ?_
      rw [flipSign]
      split <;> simp
    rw [← ψ.norm_vec, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact congrArg _ (sum_congr rfl fun s _ => by
      rw [PiLp.toLp_apply, norm_mul, h, one_mul])⟩

/-- The probability `(1 ± η)/2` that the phase of one spin is not or is flipped. -/
noncomputable def flipWeight (η : ℝ) (b : Fin 2) : ℝ := if b = 0 then (1 + η) / 2 else (1 - η) / 2

/-- The weights are probabilities for `η ∈ [0, 1]`. -/
theorem flipWeight_nonneg {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) (b : Fin 2) :
    0 ≤ flipWeight η b := by
  unfold flipWeight
  split <;> linarith [hη.1, hη.2]

/-- The probabilities of all flip patterns add up to one. -/
theorem sum_flipWeight (η : ℝ) : ∑ b : Fin N → Fin 2, ∏ i, flipWeight η (b i) = 1 := by
  rw [← Fintype.prod_sum fun (_ : Fin N) c => flipWeight η c]
  refine prod_eq_one fun i _ => ?_
  rw [Fin.sum_univ_two, flipWeight, flipWeight, ite_eq_left rfl, ite_eq_right one_ne_zero]
  ring

/-- The state after every spin has independently lost the factor `η ∈ [0, 1]` of its coherence:
the phase of each spin is flipped with the probability `(1 - η)/2`. -/
noncomputable def dephasedState (ψ : State (SpinProbes N)) (η : ℝ) (hη : η ∈ Icc (0 : ℝ) 1) :
    DensityOperator (SpinProbes N) :=
  DensityOperator.mix
    (fun k : Fin (Fintype.card (Fin N → Fin 2)) =>
      ∏ i, flipWeight η ((Fintype.equivFin (Fin N → Fin 2)).symm k i))
    (fun _ => prod_nonneg fun _ _ => flipWeight_nonneg hη _)
    (((Fintype.equivFin (Fin N → Fin 2)).symm.sum_comp
      fun b : Fin N → Fin 2 => ∏ i, flipWeight η (b i)).trans
      (sum_flipWeight η))
    fun k => ofState (phaseFlip ((Fintype.equivFin (Fin N → Fin 2)).symm k) ψ)

private theorem dephasedState_op (ψ : State (SpinProbes N)) {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    (dephasedState ψ η hη).op
      = ∑ b : Fin N → Fin 2, ((∏ i, flipWeight η (b i) : ℝ) : ℂ)
        • (ofState (phaseFlip b ψ)).op :=
  by
  exact (Fintype.equivFin (Fin N → Fin 2)).symm.sum_comp
    (fun b : Fin N → Fin 2 => ((∏ i, flipWeight η (b i) : ℝ) : ℂ) • (ofState (phaseFlip b ψ)).op)

/-- Expectation values in the dephased state average over the flip patterns. -/
theorem expectation_dephasedState (ψ : State (SpinProbes N)) {η : ℝ}
    (hη : η ∈ Icc (0 : ℝ) 1) (A : Op (SpinProbes N)) :
    (dephasedState ψ η hη).expectation A
      = ∑ b : Fin N → Fin 2, (∏ i, flipWeight η (b i))
        * (ofState (phaseFlip b ψ)).expectation A := by
  rw [dephasedState, expectation_mix]
  exact (Fintype.equivFin (Fin N → Fin 2)).symm.sum_comp fun b =>
    (∏ i, flipWeight η (b i)) * (ofState (phaseFlip b ψ)).expectation A

/-- The density matrix of a pure state. -/
theorem densityMatrix_ofState (φ : State (SpinProbes N)) :
    spinDensityMatrix (ofState φ)
      = Matrix.of fun s s' => φ.vec s * conj (φ.vec s') := by
  rw [spinDensityMatrix, StarAlgEquiv.symm_apply_eq]
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun s => ?_
  rw [ofLp_toEuclideanCLM]
  change (⟪φ.vec, x⟫_ℂ • φ.vec) s = _
  rw [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [RCLike.inner_apply]
  change x t * conj (φ.vec t) * φ.vec s = φ.vec s * conj (φ.vec t) * x t
  ring

/-- **The density matrix after dephasing**: the element `ss'` is multiplied by `η^h`. -/
theorem densityMatrix_dephasedState (ψ : State (SpinProbes N)) {η : ℝ}
    (hη : η ∈ Icc (0 : ℝ) 1) (s s' : Fin N → Fin 2) :
    spinDensityMatrix (dephasedState ψ η hη) s s'
      = (η : ℂ) ^ differingSpins s s' * (ψ.vec s * conj (ψ.vec s')) := by
  have h1 : spinDensityMatrix (dephasedState ψ η hη)
      = ∑ b : Fin N → Fin 2, ((∏ i, flipWeight η (b i) : ℝ) : ℂ)
        • spinDensityMatrix (ofState (phaseFlip b ψ)) := by
    simp only [spinDensityMatrix, dephasedState_op, map_sum, map_smul]
  have hsum : ∑ b : Fin N → Fin 2, ∏ i, ((flipWeight η (b i) : ℂ)
      * (flipSign (b i) (s i) * conj (flipSign (b i) (s' i))))
      = (η : ℂ) ^ differingSpins s s' := by
    rw [← Fintype.prod_sum fun i c => (flipWeight η c : ℂ)
      * (flipSign c (s i) * conj (flipSign c (s' i)))]
    have h : ∀ q q' : Fin 2, ∑ c, (flipWeight η c : ℂ) * (flipSign c q * conj (flipSign c q'))
        = if q ≠ q' then (η : ℂ) else 1 := by
      intro q q'
      fin_cases q <;> fin_cases q' <;> simp [Fin.sum_univ_two, flipSign, flipWeight] <;> ring
    simp only [h]
    rw [prod_ite, prod_const_one, mul_one, prod_const]
    rfl
  rw [h1, Matrix.sum_apply, ← hsum, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_apply, densityMatrix_ofState, of_apply, smul_eq_mul]
  simp only [phaseFlip, PiLp.toLp_apply, map_mul, map_prod, prod_mul_distrib,
    Complex.ofReal_prod]
  ring

/-! ### Precession -/

/-- The matrix of the collective spin. -/
theorem toEuclideanCLM_symm_collectiveSpin (a : Fin 3) :
    (toEuclideanCLM (𝕜 := ℂ)).symm (collectiveSpin N a : Op (SpinProbes N))
      = (totalSpin 1 univ a : SpinOp (Fin N) 1) := by
  rw [coe_collectiveSpin, StarAlgEquiv.symm_apply_apply]

/-- `J_z` is diagonal with the entries `m_s`. -/
theorem totalSpin_two_eq :
    (totalSpin 1 univ 2 : SpinOp (Fin N) 1)
      = diagonal fun s => ((magnetization s : ℝ) : ℂ) := by
  have h : ∀ i : Fin N, spin (Λ := Fin N) 1 i 2
      = diagonal fun s => (((1 / 2 - (s i : ℕ) : ℝ)) : ℂ) := by
    intro i
    ext s t
    rw [spin, onSite_apply, spinMatrix_two, diagonal_apply, diagonal_apply]
    rcases eq_or_ne s t with rfl | hst
    · simp
    rw [ite_eq_right hst]
    split_ifs with h1 h2
    · refine absurd (funext fun y => ?_) hst
      rcases eq_or_ne y i with rfl | hy
      exacts [h2, h1 y hy]
    · rfl
    · rfl
  ext s t
  simp only [totalSpin, h, Matrix.sum_apply, diagonal_apply]
  split_ifs
  · rw [magnetization, Complex.ofReal_sum]
  · rw [sum_const_zero]

private theorem collectiveSpin_two_apply (v : SpinProbes N) (s : Fin N → Fin 2) :
    (collectiveSpin N 2 : Op (SpinProbes N)) v s = (magnetization s : ℂ) * v s := by
  rw [coe_collectiveSpin, ofLp_toEuclideanCLM, totalSpin_two_eq, mulVec_diagonal]

/-- The basis state `s` is an eigenvector of `J_z` with the eigenvalue `m_s`. -/
theorem collectiveSpin_two_single (s : Fin N → Fin 2) :
    (collectiveSpin N 2 : Op (SpinProbes N)) (EuclideanSpace.single s 1)
      = (magnetization s : ℂ) • EuclideanSpace.single s 1 := by
  refine PiLp.ext fun t => ?_
  rw [collectiveSpin_two_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

/-- The rotation about `z` multiplies the basis state `s` by the phase `e^{-iθ m_s}`. -/
private theorem rotation_single (θ : ℝ) (s : Fin N → Fin 2) :
    (rotation (collectiveSpin N 2) θ : Op (SpinProbes N)) (EuclideanSpace.single s 1)
      = Complex.exp (-Complex.I * θ * magnetization s) • EuclideanSpace.single s 1 := by
  set J : Op (SpinProbes N) := (collectiveSpin N 2 : Op (SpinProbes N)) with hJ
  set v : SpinProbes N := EuclideanSpace.single s 1 with hv
  set c : ℂ := -Complex.I * magnetization s with hc
  set f : ℝ → SpinProbes N := fun u =>
    Complex.exp (-c * u) • NormedSpace.exp (u • ((-Complex.I) • J)) v with hf
  have hd : ∀ u, HasDerivAt f 0 u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => Complex.exp (-c * x)) (Complex.exp (-c * u) * -c) u := by
      simpa using ((hasDerivAt_id u).ofReal_comp.const_mul (-c)).cexp
    have h2 := ((ContinuousLinearMap.apply ℂ (SpinProbes N) v).restrictScalars ℝ).hasFDerivAt
      |>.comp_hasDerivAt u (hasDerivAt_exp_smul_const (𝕂 := ℝ) ((-Complex.I) • J) u)
    refine (h1.smul h2).congr_deriv ?_
    have h3 : (NormedSpace.exp (u • ((-Complex.I) • J)) * ((-Complex.I) • J)) v
        = c • NormedSpace.exp (u • ((-Complex.I) • J)) v := by
      rw [mul_apply_eq_comp, _root_.smul_apply, hJ, hv, collectiveSpin_two_single, smul_smul,
        ← hc, map_smul]
    change Complex.exp (-c * u) • (NormedSpace.exp (u • ((-Complex.I) • J))
        * ((-Complex.I) • J)) v
      + (Complex.exp (-c * u) * -c) • NormedSpace.exp (u • ((-Complex.I) • J)) v = 0
    rw [h3, smul_smul, ← add_smul, ← mul_add, add_neg_cancel, mul_zero, zero_smul]
  have h := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) θ 0
  simp only [hf, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, zero_smul,
    NormedSpace.exp_zero, one_apply_eq_self] at h
  rw [coe_rotation, ← hJ]
  have h4 := congrArg (fun w => Complex.exp (c * θ) • w) h
  simp only [smul_smul, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero,
    one_smul] at h4
  rw [h4, hc]
  congr 2
  ring

private theorem densityMatrix_apply (ρ : DensityOperator (SpinProbes N)) (s s' : Fin N → Fin 2) :
    spinDensityMatrix ρ s s'
      = ⟪EuclideanSpace.single s (1 : ℂ), ρ.op (EuclideanSpace.single s' 1)⟫_ℂ := by
  have h : ρ.op = toEuclideanCLM (𝕜 := ℂ) (spinDensityMatrix ρ) :=
    ((toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply _).symm
  rw [h, EuclideanSpace.inner_single_left, map_one, one_mul, ofLp_toEuclideanCLM,
    PiLp.ofLp_single, mulVec_single_one]
  rfl

private theorem densityMatrix_rotatedState (ρ : DensityOperator (SpinProbes N)) (θ : ℝ)
    (s s' : Fin N → Fin 2) :
    spinDensityMatrix (rotatedState ρ (collectiveSpin N 2) θ) s s'
      = Complex.exp (-Complex.I * θ * (magnetization s - magnetization s'))
        * spinDensityMatrix ρ s s' := by
  set U : Op (SpinProbes N) := (rotation (collectiveSpin N 2) θ : Op (SpinProbes N)) with hU
  have hstar : ∀ t : Fin N → Fin 2, (star U) (EuclideanSpace.single t 1)
      = Complex.exp (Complex.I * θ * magnetization t) • EuclideanSpace.single t 1 := by
    intro t
    have h1 := congrArg (fun v => (star U) v) (rotation_single θ t)
    rw [← mul_apply_eq_comp, hU, Unitary.coe_star_mul_self, one_apply_eq_self, ← hU,
      map_smul] at h1
    conv_rhs => rw [h1]
    rw [smul_smul, ← Complex.exp_add]
    have h2 : Complex.I * θ * magnetization t + -Complex.I * θ * magnetization t = 0 := by ring
    rw [h2, Complex.exp_zero, one_smul]
  have h : (rotatedState ρ (collectiveSpin N 2) θ).op = U * ρ.op * star U := rfl
  have hadj : ∀ x y, ⟪x, U y⟫_ℂ = ⟪(star U) x, y⟫_ℂ := fun x y => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [densityMatrix_apply, densityMatrix_apply, h, mul_apply_eq_comp, mul_apply_eq_comp, hadj,
    hstar, hstar, map_smul, inner_smul_left, inner_smul_right, ← Complex.exp_conj, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- The dephasing factor `e^{-γt}` lies in `[0, 1]`. -/
theorem exp_neg_mul_mem_Icc {γ t : ℝ} (h : 0 ≤ γ * t) : Real.exp (-(γ * t)) ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)⟩

/-- The state at the time `t ≥ 0` that was `ψ` at `t = 0`: dephased, and rotated about `z` by
`ω t`. -/
noncomputable def frequencyState (ψ : State (SpinProbes N)) (ω γ t : ℝ) (h : 0 ≤ γ * t) :
    DensityOperator (SpinProbes N) :=
  rotatedState (dephasedState ψ _ (exp_neg_mul_mem_Icc h)) (collectiveSpin N 2) (ω * t)

/-- The density matrix of `frequencyState`. -/
theorem densityMatrix_frequencyState (ψ : State (SpinProbes N)) (ω γ t : ℝ) (h : 0 ≤ γ * t)
    (s s' : Fin N → Fin 2) :
    spinDensityMatrix (frequencyState ψ ω γ t h) s s'
      = Complex.exp ((-Complex.I * ω * (magnetization s - magnetization s')
          - γ * differingSpins s s') * t) * (ψ.vec s * conj (ψ.vec s')) := by
  rw [frequencyState, densityMatrix_rotatedState, densityMatrix_dephasedState, ← mul_assoc,
    Complex.ofReal_exp, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **The states `frequencyState` solve the dephasing equation** with the initial state `ψ`. -/
theorem isDephasingEvolution_frequencyState (ψ : State (SpinProbes N)) (ω : ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    ∃ ρ : ℝ → DensityOperator (SpinProbes N), IsDephasingEvolution ω γ ρ ∧ ρ 0 = ofState ψ ∧
      ∀ t (ht : 0 ≤ t), ρ t = frequencyState ψ ω γ t (mul_nonneg hγ ht) := by
  set ρ : ℝ → DensityOperator (SpinProbes N) := fun t =>
    frequencyState ψ ω γ (max t 0) (mul_nonneg hγ (le_max_right _ _)) with hρ
  have hρt : ∀ t (ht : 0 ≤ t), ρ t = frequencyState ψ ω γ t (mul_nonneg hγ ht) := fun t ht => by
    simp only [hρ, max_eq_left ht]
  have hentry : ∀ t, 0 ≤ t → ∀ s s', spinDensityMatrix (ρ t) s s'
      = Complex.exp ((-Complex.I * ω * (magnetization s - magnetization s')
          - γ * differingSpins s s') * t) * (ψ.vec s * conj (ψ.vec s')) := fun t ht s s' => by
    rw [hρt t ht, densityMatrix_frequencyState]
  have h0 : ρ 0 = ofState ψ := by
    have h1 : spinDensityMatrix (ρ 0) = spinDensityMatrix (ofState ψ) := by
      ext s s'
      rw [hentry 0 le_rfl, densityMatrix_ofState, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, one_mul, of_apply]
    exact DensityOperator.ext ((toEuclideanCLM (𝕜 := ℂ)).symm.injective h1)
  refine ⟨ρ, fun s s' t ht => ?_, h0, hρt⟩
  set c : ℂ := -Complex.I * ω * (magnetization s - magnetization s') - γ * differingSpins s s'
  have h1 : HasDerivAt (fun x : ℝ => Complex.exp (c * x) * (ψ.vec s * conj (ψ.vec s')))
      (Complex.exp (c * t) * c * (ψ.vec s * conj (ψ.vec s'))) t := by
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (c * x)) (Complex.exp (c * t) * c) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul c).cexp
    exact h2.mul_const _
  refine (h1.hasDerivWithinAt.congr (fun x hx => hentry x hx s s')
    (hentry t ht s s')).congr_deriv ?_
  rw [hentry t ht]
  ring

end PhysicsMath.QuantumMechanics.Metrology

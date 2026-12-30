module

public import PhysicsMath.ParticlePhysics.DiracEquation.Equation
public import PhysicsMath.QuantumFieldTheory.ParticleCreation.ElectricCrossing

/-!
# A Dirac particle in a constant electric field

In the gauge in which the potential depends on the time, `A = (0, 0, -E t)`, a wave with the
momentum `(k₁, k₂, k)` of the Dirac field obeys `i χ' = h(t) χ` with
`h = (k + e E t) α₃ + M`, `M = α₁ k₁ + α₂ k₂ + β m`: the momentum along the field is `k + e E t`,
`M` anticommutes with `α₃`, and `M² = m² + k_⊥²`. Hence `h` decomposes into two crossings of
Landau and Zener. A state that starts with negative energy at `t → -∞` has for `t → ∞` positive
energy with the probability `e^(-π (m² + k_⊥²)/(e E))`: with the negative energies filled, or
in the vacuum of particles and antiparticles (`FermionMode.lean`), that is the probability of a
pair in this mode.

## Physical assumptions
The Dirac equation in a given external field (`DiracEquation`), which the pairs do not change (an
input), and the Born rule. Units `ħ = c = 1`; `e E > 0`.

## Main definitions
- `constantFieldPotential E`: `A_μ = (0, 0, 0, E t)`
- `IsFieldMode α β m k₁ k₂ k F χ`: `i χ' = h(t) χ` with `F = e E`
- `transverseMass m k₁ k₂`: `√(m² + k₁² + k₂²)`
- `modePositivePart`: the part with positive energy at the time `t`

## Main results
- `electricField_constantFieldPotential`
- `solvesDirac_fieldWave_iff`: the reduction of the Dirac equation
- `tendsto_norm_modePositivePart`: **the probability of a pair** `e^(-π m_⊥²/(e E))`
- `exists_isFieldMode_start_negative`: such solutions exist

## Not covered
Fields that oscillate; the reaction of the pairs on the field; the effective Lagrangian of
W. Heisenberg and H. Euler, Z. Phys. 98, 714 (1936).

## References
- F. Sauter, *Über das Verhalten eines Elektrons im homogenen elektrischen Feld nach der
  relativistischen Theorie Diracs*, Z. Phys. 69, 742 (1931)
- J. Schwinger, *On Gauge Invariance and Vacuum Polarization*, Phys. Rev. 82, 664 (1951)
-/

@[expose] public section

open Complex Filter Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.ParticlePhysics.DiracEquation PhysicsMath.Electromagnetism.Maxwell
open scoped Topology

namespace PhysicsMath.QuantumFieldTheory.ParticleCreation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The reduction of the Dirac equation -/

/-- The potential `A_μ = (0, 0, 0, E t)` of the constant electric field `E` along the third axis. -/
def constantFieldPotential (E : ℝ) : Potential := fun x => ![0, 0, 0, E * x 0]

/-- The electric field of this potential is `(0, 0, E)`. -/
theorem electricField_constantFieldPotential (E : ℝ) (x : FourVector) :
    electricField (constantFieldPotential E) x = ![0, 0, E] := by
  have h0 : ∀ μ : Fin 4, (fun y => constantFieldPotential E y μ)
      = if μ = 3 then (fun y : FourVector => E * y 0) else fun _ => 0 := fun μ => by
    funext y
    fin_cases μ <;> simp [constantFieldPotential]
  have hd : ∀ j : Fin 4, partialDeriv j (fun y : FourVector => E * y 0) x
      = if j = 0 then E else 0 := fun j => by
    have h : HasFDerivAt (fun y : FourVector => E * y 0)
        (E • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt).const_mul E
    rw [partialDeriv, h.fderiv, _root_.smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply]
    by_cases hj : j = 0
    · subst hj
      simp
    · simp [hj, Ne.symm hj]
  funext i
  simp only [electricField, fieldStrength, h0]
  fin_cases i <;> simp [hd, Fin.ext_iff]

/-- The wave `e^(i (k₁ x¹ + k₂ x² + k x³)) χ(t)`. -/
noncomputable def fieldWave (k₁ k₂ k : ℝ) (χ : ℝ → n → ℂ) : SpinorField n := fun x =>
  cexp (I * (k₁ * x 1 + k₂ * x 2 + k * x 3 : ℝ)) • χ (x 0)

omit [DecidableEq n] in
private theorem partialDeriv_fieldWave {k₁ k₂ k : ℝ} {χ : ℝ → n → ℂ} (hχ : Differentiable ℝ χ)
    (x : FourVector) (μ : Fin 4) :
    partialDeriv μ (fieldWave k₁ k₂ k χ) x
      = cexp (I * (k₁ * x 1 + k₂ * x 2 + k * x 3 : ℝ))
        • (![deriv χ (x 0), (I * k₁) • χ (x 0), (I * k₂) • χ (x 0), (I * k) • χ (x 0)] μ) := by
  set pr : Fin 4 → FourVector →L[ℝ] ℝ := fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i with hpr
  have hph : HasFDerivAt (fun y : FourVector => k₁ * y 1 + k₂ * y 2 + k * y 3)
      (k₁ • pr 1 + k₂ • pr 2 + k • pr 3) x :=
    (((pr 1).hasFDerivAt.const_mul k₁).add ((pr 2).hasFDerivAt.const_mul k₂)).add
      ((pr 3).hasFDerivAt.const_mul k)
  have hS := ((ofRealCLM.hasFDerivAt.comp x hph).const_mul I).cexp
  have hc : HasFDerivAt (fun y : FourVector => χ (y 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv χ (x 0))).comp (pr 0)) x :=
    (hχ (x 0)).hasDerivAt.hasFDerivAt.comp x (pr 0).hasFDerivAt
  have h := hS.smul hc
  have e : fieldWave k₁ k₂ k χ
      = (fun y => cexp (I * (ofRealCLM ∘ fun y : FourVector => k₁ * y 1 + k₂ * y 2 + k * y 3) y))
        • fun y : FourVector => χ (y 0) := rfl
  rw [partialDeriv, e, h.fderiv]
  simp only [Function.comp_apply, ofRealCLM_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, hpr, ContinuousLinearMap.proj_apply]
  fin_cases μ <;> simp [smul_smul, mul_comm]

/-- **The Dirac equation for a wave in the constant field**: it holds exactly if
`i χ' = (α·p(t) + β m) χ` with the momentum `p(t) = (k₁, k₂, k + q E t)`. -/
theorem solvesDirac_fieldWave_iff {α : Fin 3 → Matrix n n ℂ} {β : Matrix n n ℂ}
    (hα : IsDiracFamily α β) (mass q E k₁ k₂ k : ℝ) {χ : ℝ → n → ℂ} (hχ : Differentiable ℝ χ) :
    SolvesDirac (gammaOf α β) mass q (constantFieldPotential E) (fieldWave k₁ k₂ k χ)
      ↔ ∀ t, HasDerivAt χ (-I • diracMatrix α β mass ![k₁, k₂, k + q * E * t] *ᵥ χ t) t := by
  have hd : Differentiable ℝ (fieldWave k₁ k₂ k χ) := fun x => by
    have h1 : DifferentiableAt ℝ (fun y : FourVector =>
        cexp (I * (k₁ * y 1 + k₂ * y 2 + k * y 3 : ℝ))) x := by
      have : Differentiable ℝ fun y : FourVector => k₁ * y 1 + k₂ * y 2 + k * y 3 := by
        fun_prop
      exact ((ofRealCLM.differentiable.comp this).const_mul I).cexp x
    exact h1.smul ((hχ (x 0)).comp x (differentiableAt_apply (𝕜 := ℝ) 0 x))
  -- the residual is the phase times `β (i χ' - h χ)`
  have hres : ∀ x, diracResidual (gammaOf α β) mass q (constantFieldPotential E)
      (fieldWave k₁ k₂ k χ) x
      = cexp (I * (k₁ * x 1 + k₂ * x 2 + k * x 3 : ℝ))
        • (β *ᵥ (I • deriv χ (x 0)
          - diracMatrix α β mass ![k₁, k₂, k + q * E * x 0] *ᵥ χ (x 0))) := by
    intro x
    have hbb : ∀ v : n → ℂ, β *ᵥ (β *ᵥ v) = v := fun v => by
      rw [mulVec_mulVec, hα.beta_mul_self, one_mulVec]
    have hba : ∀ i (v : n → ℂ), β *ᵥ (α i *ᵥ v) = (β * α i) *ᵥ v := fun i v => mulVec_mulVec ..
    have h1 : gammaOf α β 1 = β * α 0 := rfl
    have h2 : gammaOf α β 2 = β * α 1 := rfl
    have h3 : gammaOf α β 3 = β * α 2 := rfl
    have h0 : gammaOf α β 0 = β := rfl
    simp only [diracResidual, covD, partialDeriv_fieldWave hχ, Fin.sum_univ_four, h0, h1, h2, h3,
      constantFieldPotential, fieldWave, diracMatrix, Fin.sum_univ_three, cons_val_zero,
      cons_val_one, cons_val, mulVec_add, mulVec_smul, mulVec_sub, add_mulVec, smul_mulVec,
      hbb, hba, mul_zero, ofReal_zero, zero_smul, add_zero]
    push_cast
    simp only [smul_add, smul_sub, smul_smul]
    match_scalars <;> ring_nf <;> simp [I_sq, ← sub_eq_add_neg]
  have hzero : ∀ (z : ℂ) (v : n → ℂ), z ≠ 0 → (z • (β *ᵥ v) = 0 ↔ v = 0) := by
    intro z v hz
    rw [smul_eq_zero_iff_right hz]
    refine ⟨fun h => ?_, fun h => by rw [h, mulVec_zero]⟩
    have := congrArg (β *ᵥ ·) h
    simpa only [mulVec_mulVec, hα.beta_mul_self, one_mulVec, mulVec_zero] using this
  have heq : ∀ (v w : n → ℂ), I • v - w = 0 ↔ v = -I • w := by
    intro v w
    rw [sub_eq_zero]
    constructor
    · rintro rfl
      rw [smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
    · rintro rfl
      rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
  constructor
  · intro h t
    have h' := h.equation ![t, 0, 0, 0]
    rw [hres, hzero _ _ (Complex.exp_ne_zero _), heq] at h'
    have e : (![t, 0, 0, 0] : Fin 4 → ℝ) 0 = t := rfl
    rw [e] at h'
    rw [← h']
    exact (hχ t).hasDerivAt
  · intro h
    refine ⟨hd, fun x => ?_⟩
    rw [hres, hzero _ _ (Complex.exp_ne_zero _), heq]
    exact (h (x 0)).deriv

/-! ### The probability of a pair -/

/-- The transverse mass `m_⊥ = √(m² + k₁² + k₂²)`. -/
noncomputable def transverseMass (mass k₁ k₂ : ℝ) : ℝ := √(mass ^ 2 + k₁ ^ 2 + k₂ ^ 2)

/-- The wave equation of one mode in the force `F = e E`: `i χ' = h(t) χ` with
`h = α₁ k₁ + α₂ k₂ + α₃ (k + F t) + β m`. -/
def IsFieldMode (α : Fin 3 → Matrix n n ℂ) (β : Matrix n n ℂ) (mass k₁ k₂ k F : ℝ)
    (χ : ℝ → EuclideanSpace ℂ n) : Prop :=
  ∀ t, HasDerivAt χ
    (-I • toEuclideanCLM (𝕜 := ℂ) (diracMatrix α β mass ![k₁, k₂, k + F * t]) (χ t)) t

/-- The part `(χ + h χ/ε)/2` of `χ` with positive energy at the time `t`. -/
noncomputable def modePositivePart (α : Fin 3 → Matrix n n ℂ) (β : Matrix n n ℂ)
    (mass k₁ k₂ k F t : ℝ) (χ : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  positiveEnergyPart (toEuclideanCLM (𝕜 := ℂ) (α 2))
    (toEuclideanCLM (𝕜 := ℂ) (diracMatrix α β mass ![k₁, k₂, 0])) F k
    (transverseMass mass k₁ k₂) t χ

variable {α : Fin 3 → Matrix n n ℂ} {β : Matrix n n ℂ} {mass k₁ k₂ k F : ℝ}

private theorem diracMatrix_split (t : ℝ) :
    toEuclideanCLM (𝕜 := ℂ) (diracMatrix α β mass ![k₁, k₂, k + F * t])
      = crossingHamiltonian (toEuclideanCLM (𝕜 := ℂ) (α 2))
        (toEuclideanCLM (𝕜 := ℂ) (diracMatrix α β mass ![k₁, k₂, 0])) F k t := by
  have h : diracMatrix α β mass ![k₁, k₂, k + F * t]
      = ((k + F * t : ℝ) : ℂ) • α 2 + diracMatrix α β mass ![k₁, k₂, 0] := by
    simp only [diracMatrix, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val,
      ofReal_zero, zero_smul, add_zero]
    abel
  rw [h, map_add, map_smul, crossingHamiltonian]

/-- The properties of `α₃` and of `M = α₁ k₁ + α₂ k₂ + β m`. -/
private theorem crossing_data (h : IsDiracFamily α β) (hα : ∀ i, (α i).IsHermitian)
    (hβ : β.IsHermitian) (mass k₁ k₂ : ℝ) :
    let P := toEuclideanCLM (𝕜 := ℂ) (α 2)
    let K := toEuclideanCLM (𝕜 := ℂ) (diracMatrix α β mass ![k₁, k₂, 0])
    IsSelfAdjoint P ∧ P * P = 1 ∧ IsSelfAdjoint K ∧ P * K = -(K * P)
      ∧ K * K = ((transverseMass mass k₁ k₂ : ℂ) ^ 2) • 1 := by
  intro P K
  have hK : (diracMatrix α β mass ![k₁, k₂, 0]).IsHermitian := by
    have hs : ∀ (c : ℝ) (A : Matrix n n ℂ), A.IsHermitian → ((c : ℂ) • A).IsHermitian :=
      fun c A hA => by rw [IsHermitian, conjTranspose_smul, star_def, conj_ofReal, hA.eq]
    simp only [diracMatrix, Fin.sum_univ_three]
    exact (((hs _ _ (hα 0)).add (hs _ _ (hα 1))).add (hs _ _ (hα 2))).add (hs _ _ hβ)
  have hanti : α 2 * diracMatrix α β mass ![k₁, k₂, 0]
      = -(diracMatrix α β mass ![k₁, k₂, 0] * α 2) := by
    have h20 : α 2 * α 0 = -(α 0 * α 2) :=
      eq_neg_of_add_eq_zero_left (h.alpha_anticomm 2 0 (by decide))
    have h21 : α 2 * α 1 = -(α 1 * α 2) :=
      eq_neg_of_add_eq_zero_left (h.alpha_anticomm 2 1 (by decide))
    have hb : α 2 * β = -(β * α 2) := eq_neg_of_add_eq_zero_left (h.alpha_beta_anticomm 2)
    simp only [diracMatrix, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val,
      ofReal_zero, zero_smul, add_zero, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h20, h21,
      hb, smul_neg, neg_add]
  have hsq : diracMatrix α β mass ![k₁, k₂, 0] * diracMatrix α β mass ![k₁, k₂, 0]
      = ((transverseMass mass k₁ k₂ : ℂ) ^ 2) • 1 := by
    rw [h.sq_diracMatrix, transverseMass, ← ofReal_pow, Real.sq_sqrt (by positivity)]
    congr 2
    simp only [Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (show IsSelfAdjoint (α 2) from hα 2).map (toEuclideanCLM (n := n) (𝕜 := ℂ))
  · rw [← map_mul, h.alpha_mul_self, map_one]
  · exact (show IsSelfAdjoint _ from hK).map (toEuclideanCLM (n := n) (𝕜 := ℂ))
  · rw [← map_mul, hanti, map_neg, map_mul]
  · rw [← map_mul, hsq, map_smul, map_one]

/-- **The probability of a pair in a constant field** (Sauter, Schwinger): a normalized solution
that has no part with positive energy for `t → -∞` has for `t → ∞` positive energy with the
probability `e^(-π (m² + k_⊥²)/(e E))`. -/
theorem tendsto_norm_modePositivePart (h : IsDiracFamily α β) (hα : ∀ i, (α i).IsHermitian)
    (hβ : β.IsHermitian) (hF : 0 < F) {χ : ℝ → EuclideanSpace ℂ n}
    (hχ : IsFieldMode α β mass k₁ k₂ k F χ) (h0 : ‖χ 0‖ = 1)
    (hstart : Tendsto (fun t => ‖modePositivePart α β mass k₁ k₂ k F t (χ t)‖) atBot (𝓝 0)) :
    Tendsto (fun t => ‖modePositivePart α β mass k₁ k₂ k F t (χ t)‖ ^ 2) atTop
      (𝓝 (pairProbability F (transverseMass mass k₁ k₂))) := by
  obtain ⟨hP, hP2, hK, hPK, hK2⟩ := crossing_data h hα hβ mass k₁ k₂
  exact tendsto_norm_positiveEnergyPart hP hP2 hK hPK (Real.sqrt_nonneg _) hK2 hF
    (fun t => by rw [← diracMatrix_split]; exact hχ t) h0 hstart

/-- **Solutions that start with negative energy exist.** -/
theorem exists_isFieldMode_start_negative [Nonempty n] (h : IsDiracFamily α β)
    (hα : ∀ i, (α i).IsHermitian) (hβ : β.IsHermitian) (mass k₁ k₂ k : ℝ) (hF : 0 < F) :
    ∃ χ : ℝ → EuclideanSpace ℂ n, IsFieldMode α β mass k₁ k₂ k F χ ∧ ‖χ 0‖ = 1 ∧
      Tendsto (fun t => ‖modePositivePart α β mass k₁ k₂ k F t (χ t)‖) atBot (𝓝 0) := by
  obtain ⟨hP, hP2, hK, hPK, hK2⟩ := crossing_data h hα hβ mass k₁ k₂
  set P := toEuclideanCLM (𝕜 := ℂ) (α 2) with hPdef
  -- `α₃` is not `-1`, as its trace vanishes
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℂ n, v + P v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hneg : α 2 = -1 := by
      have h1 : P = -1 := by
        ext1 v
        rw [_root_.neg_apply, one_apply_eq_self]
        exact eq_neg_of_add_eq_zero_right (hcon v)
      refine (toEuclideanCLM (n := n) (𝕜 := ℂ)).injective (h1.trans ?_)
      rw [map_neg, map_one]
    have ht := h.trace_alpha 2
    rw [hneg, trace_neg, trace_one, neg_eq_zero, Nat.cast_eq_zero] at ht
    exact Fintype.card_ne_zero ht
  have hPP : P (P v) = v := by
    rw [← mul_apply_eq_comp, hP2, one_apply_eq_self]
  set e : EuclideanSpace ℂ n := ((‖v + P v‖⁻¹ : ℝ) : ℂ) • (v + P v) with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  have hPe : P e = e := by
    rw [he, map_smul, map_add, hPP, add_comm]
  obtain ⟨χ, hχ, h0, hstart⟩ := exists_fieldMode_start_negative (k := k) hP2 hP hK hPK
    (Real.sqrt_nonneg _) hK2 hF hen hPe
  exact ⟨χ, fun t => by rw [diracMatrix_split]; exact hχ t, h0, hstart⟩

end PhysicsMath.QuantumFieldTheory.ParticleCreation

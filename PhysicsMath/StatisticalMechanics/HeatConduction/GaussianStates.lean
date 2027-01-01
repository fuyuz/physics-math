module

public import Mathlib.Analysis.Matrix.Order
public import PhysicsMath.Mathematics.GaussianStationary
public import PhysicsMath.StatisticalMechanics.HeatConduction.MaximumPrinciple

/-!
# Stationary Gaussian states of the harmonic chain

The equations of the second moments are solved by a covariance matrix; here are the states that
have these moments.

* Without reversals (`λ = 0`) the centred Gaussian measure with covariance `C` is stationary.
* **Equilibrium**: if all baths have the temperature `T`, the centred Gaussian measure with
  covariance `T C_eq` is stationary, also with reversals. `C_eq` is the inverse of the matrix of
  the quadratic form `2H`, so this is the Gibbs measure of the energy `H` at temperature `T`.
* **Self-consistent baths** (Bolsterli, Rich, Visscher): give every particle an additional bath of
  friction `2λ` whose temperature is `⟨pᵢ²⟩` (together with its own bath, at the ends), and remove
  the reversals. The equations of the second moments are the same, so they have the same solutions,
  and for the self-consistent chain the Gaussian measure is stationary.

## Physical assumptions
As in `Basic.lean`.

## Main definitions
- `Chain.selfConsistent`, `gaussianState`

## Main results
- `Chain.IsStationaryMoments.isStationaryMeasure_gaussianState`
- `Chain.isStationaryMeasure_equilibrium`, `Chain.energy_eq`
- `Chain.isStationaryMoments_selfConsistent_iff`, `Chain.exists_selfConsistent_state`

## Not covered
With reversals and unequal temperatures the existence of a stationary measure of `𝓛` is **not**
proved: the stationary state of this chain is not Gaussian, and only its second moments are
constructed. Nor are the density `∝ e^{-H/T}` of the equilibrium measure, uniqueness of
stationary measures, and convergence to them.

## References
- M. Bolsterli, M. Rich, W. M. Visscher, *Simulation of nonharmonic interactions in a crystal by
  self-consistent reservoirs*, Phys. Rev. A **1**, 1086 (1970)
- F. Bonetto, J. L. Lebowitz, J. Lukkarinen, *Fourier's law for a harmonic crystal with
  self-consistent stochastic reservoirs*, J. Stat. Phys. **116**, 783 (2004)
-/

@[expose] public section

open Matrix Finset MeasureTheory ProbabilityTheory PhysicsMath.Mathematics
open scoped MatrixOrder

namespace PhysicsMath.StatisticalMechanics.HeatConduction

variable {N : ℕ}

/-- The centred Gaussian measure with covariance `C`, a positive semidefinite matrix. -/
noncomputable def gaussianState (C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :
    Measure (PhaseSpace N) :=
  gaussianLinearLaw (CFC.sqrt C)

private theorem sqrt_mul_transpose_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.PosSemidef) : CFC.sqrt C * (CFC.sqrt C)ᵀ = C := by
  have h : (CFC.sqrt C)ᵀ = CFC.sqrt C := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg C)).isHermitian.eq
  rw [h]
  exact CFC.sqrt_mul_sqrt_self C hC.nonneg

instance (C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :
    IsProbabilityMeasure (gaussianState C) :=
  inferInstanceAs (IsProbabilityMeasure (gaussianLinearLaw _))

theorem secondMoments_gaussianLinearLaw (B : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :
    Chain.secondMoments (gaussianLinearLaw B) = B * Bᵀ := by
  ext a b
  exact integral_mul_gaussianLinearLaw B a b

theorem secondMoments_gaussianState {C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (hC : C.PosSemidef) : Chain.secondMoments (gaussianState C) = C := by
  rw [gaussianState, secondMoments_gaussianLinearLaw, sqrt_mul_transpose_sqrt hC]

namespace Chain

variable (S : Chain N) {C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}

private theorem momentMatrix_eq_driftMatrix (hl : S.rate = 0) : S.momentMatrix = S.driftMatrix := by
  simp only [momentMatrix, driftMatrix, hl, mul_zero, add_zero]

/-- A Gaussian measure whose covariance solves the equation of the drift and the diffusion is
stationary, if there are no reversals or they preserve it. -/
private theorem isStationaryMeasure_gaussianLinearLaw
    (B : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (hA : S.driftMatrix * (B * Bᵀ) + B * Bᵀ * S.driftMatrixᵀ
      + diagonal (fun a => 2 * Sum.elim (0 : Fin N → ℝ)
          (fun i => S.friction i * S.temperature i) a) = 0)
    (hR : S.rate = 0 ∨
      ∀ i, (gaussianLinearLaw B).map (flipMatrix i *ᵥ ·) = gaussianLinearLaw B) :
    S.IsStationaryMeasure (gaussianLinearLaw B) := by
  refine ⟨inferInstance, integrable_norm_sq_gaussianLinearLaw B, fun φ hφ hφc => ?_⟩
  set d : Fin N ⊕ Fin N → ℝ := Sum.elim 0 fun i => S.friction i * S.temperature i with hd
  have hflip : ∀ i : Fin N, Continuous (flipMatrix i *ᵥ · : PhaseSpace N → PhaseSpace N) :=
    fun i => continuous_const.matrix_mulVec continuous_id
  set F : PhaseSpace N → ℝ := fun x => fderiv ℝ φ x (S.driftMatrix *ᵥ x)
    + ∑ a, d a * fderiv ℝ (fderiv ℝ φ) x (Pi.single a 1) (Pi.single a 1) with hF
  set G : Fin N → PhaseSpace N → ℝ := fun i x => S.rate * (φ (flipMatrix i *ᵥ x) - φ x) with hG
  have hgen : ∀ x, S.generator φ x = F x + ∑ i, G i x := by
    intro x
    rw [generator, linearDiffusionGenerator, hF]
    simp only [matrixCLM_apply, Fintype.sum_sum_type, hd, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, zero_mul, sum_const_zero, zero_add, hG]
  have hφ' : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right le_rfl
  have hFi : Integrable F (gaussianLinearLaw B) := by
    refine Integrable.add ?_ (integrable_finsetSum _ fun a _ => ?_)
    · refine Continuous.integrable_of_hasCompactSupport
        (hφ'.continuous.clm_apply (continuous_const.matrix_mulVec continuous_id)) ?_
      refine (hφc.fderiv ℝ).mono fun x hx h0 => hx ?_
      simp [h0]
    · refine Continuous.integrable_of_hasCompactSupport (continuous_const.mul
        (((hφ'.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply
          continuous_const)) ?_
      refine ((hφc.fderiv ℝ).fderiv ℝ).mono fun x hx h0 => hx ?_
      simp [h0]
  have hφi : Integrable φ (gaussianLinearLaw B) :=
    hφ.continuous.integrable_of_hasCompactSupport hφc
  have hφR : ∀ i, Integrable (fun x => φ (flipMatrix i *ᵥ x)) (gaussianLinearLaw B) := by
    intro i
    obtain ⟨c, hc⟩ := hφc.exists_bound_of_continuous hφ.continuous
    exact Integrable.of_bound (hφ.continuous.comp (hflip i)).aestronglyMeasurable c
      (.of_forall fun x => hc _)
  have hGi : ∀ i, Integrable (G i) (gaussianLinearLaw B) := fun i =>
    ((hφR i).sub hφi).const_mul _
  have hjump : ∀ i, ∫ x, G i x ∂gaussianLinearLaw B = 0 := by
    intro i
    rcases hR with h0 | h
    · simp [hG, h0]
    have e : ∫ x, φ (flipMatrix i *ᵥ x) ∂gaussianLinearLaw B = ∫ x, φ x ∂gaussianLinearLaw B := by
      conv_rhs => rw [← h i]
      exact (integral_map (hflip i).aemeasurable hφ.continuous.aestronglyMeasurable).symm
    rw [hG, integral_const_mul, integral_sub (hφR i) hφi, e, sub_self, mul_zero]
  rw [integral_congr_ae (.of_forall hgen),
    integral_add hFi (integrable_finsetSum _ fun i _ => hGi i),
    integral_finsetSum _ fun i _ => hGi i, sum_eq_zero fun i _ => hjump i, add_zero]
  exact integral_drift_add_diffusion_gaussianLinearLaw _ B d hA hφ hφc

private theorem drift_equation (hl : S.rate = 0) (h : S.IsStationaryMoments C) :
    S.driftMatrix * C + C * S.driftMatrixᵀ + diagonal (fun a => 2 * Sum.elim (0 : Fin N → ℝ)
      (fun i => S.friction i * S.temperature i) a) = 0 := by
  have e : S.momentSource C = diagonal (fun a => 2 * Sum.elim (0 : Fin N → ℝ)
      (fun i => S.friction i * S.temperature i) a) := by
    refine congrArg diagonal (funext fun a => ?_)
    rcases a with i | i
    · simp
    · simp only [Sum.elim_inr, hl, mul_zero, zero_mul, add_zero, mul_assoc]
  rw [← S.momentMatrix_eq_driftMatrix hl, ← e]
  exact h.balance

/-- **Without reversals the Gaussian measure is stationary**: its covariance solves the equations
of the second moments. -/
theorem IsStationaryMoments.isStationaryMeasure_gaussianState (h : S.IsStationaryMoments C)
    (hC : C.PosSemidef) (hl : S.rate = 0) : S.IsStationaryMeasure (gaussianState C) := by
  refine S.isStationaryMeasure_gaussianLinearLaw _ ?_ (.inl hl)
  rw [sqrt_mul_transpose_sqrt hC]
  exact S.drift_equation hl h

/-- The energy is the quadratic form of the inverse of the equilibrium covariance:
`H(z) = z · C_eq⁻¹ z / 2`, with `H = ∑ pᵢ²/2 + (k/2) ∑ₓ (q_{x+1} - qₓ)²`. -/
theorem energy_eq (z : PhaseSpace N) :
    z ⬝ᵥ (fromBlocks (springMatrix N S.stiffness) 0 0 1 *ᵥ z) / 2
        = ∑ i, z (.inr i) ^ 2 / 2 + S.stiffness / 2 * ∑ x ∈ range (N + 1),
          (wall (z ∘ .inl) (x + 1) - wall (z ∘ .inl) x) ^ 2
      ∧ equilibriumMoments N S.stiffness * fromBlocks (springMatrix N S.stiffness) 0 0 1 = 1 := by
  constructor
  · conv_lhs => rw [← Sum.elim_comp_inl_inr z]
    rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, one_mulVec]
    rw [dotProduct_springMatrix_mulVec, ← sum_div]
    simp only [dotProduct, Function.comp_apply, ← sq]
    ring
  · have h : greenMatrix N S.stiffness * springMatrix N S.stiffness = 1 :=
      mul_eq_one_comm.1 (springMatrix_mul_greenMatrix S.stiffness_pos.ne')
    rw [equilibriumMoments, fromBlocks_multiply]
    simp [h, fromBlocks_one]

/-- **Equilibrium**: if all baths have the temperature `T ≥ 0`, the Gaussian measure with
covariance `T C_eq` is stationary, with or without reversals. -/
theorem isStationaryMeasure_equilibrium {T : ℝ} (hT0 : 0 ≤ T)
    (hT : ∀ i, 0 < S.friction i → S.temperature i = T) :
    ∃ μ, S.IsStationaryMeasure μ
      ∧ Chain.secondMoments μ = T • equilibriumMoments N S.stiffness := by
  have hG : (greenMatrix N S.stiffness).PosSemidef := by
    have h := (posDef_equilibriumMoments (N := N) S.stiffness_pos).posSemidef.submatrix
      (Sum.inl : Fin N → Fin N ⊕ Fin N)
    exact h
  have hTG := hG.smul hT0
  set B : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
    fromBlocks (CFC.sqrt (T • greenMatrix N S.stiffness)) 0 0 (√T • 1) with hB
  have hBB : B * Bᵀ = T • equilibriumMoments N S.stiffness := by
    rw [hB, fromBlocks_transpose, fromBlocks_multiply, equilibriumMoments, fromBlocks_smul]
    simp only [transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      sqrt_mul_transpose_sqrt hTG, transpose_smul, transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, Real.mul_self_sqrt hT0, smul_zero]
  refine ⟨gaussianLinearLaw B, ?_, by rw [secondMoments_gaussianLinearLaw, hBB]⟩
  refine S.isStationaryMeasure_gaussianLinearLaw B ?_ (.inr fun i => ?_)
  · rw [hBB]
    exact drift_equation { S with rate := 0, rate_nonneg := le_rfl } rfl
      (isStationaryMoments_equilibrium hT)
  · -- the reversal commutes with `B`, and the standard Gaussian variables are symmetric
    have hcomm : flipMatrix i * B = B * flipMatrix i := by
      have hf : flipMatrix i
          = fromBlocks 1 0 0 (diagonal (Function.update (1 : Fin N → ℝ) i (-1))) := by
        rw [flipMatrix, ← diagonal_one, fromBlocks_diagonal]
        congr 1
        funext a
        rcases a with j | j <;> simp [Function.update_apply]
      rw [hf, hB, fromBlocks_multiply, fromBlocks_multiply]
      simp
    have hstd : (stdGaussianPi (Fin N ⊕ Fin N)).map (flipMatrix i *ᵥ ·)
        = stdGaussianPi (Fin N ⊕ Fin N) := by
      have e : (flipMatrix i *ᵥ · : PhaseSpace N → PhaseSpace N)
          = fun g a => (if a = .inr i then Neg.neg else id) (g a) := by
        funext g a
        rw [flipMatrix_mulVec, Function.update_apply]
        split_ifs with h
        · rw [h]
        · rfl
      rw [e]
      refine (measurePreserving_pi _ _ fun a => ?_).map_eq
      split_ifs
      · exact ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
      · exact MeasurePreserving.id _
    have hm : ∀ M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ,
        Measurable (M *ᵥ · : PhaseSpace N → PhaseSpace N) := measurable_mulVec_const
    have hcomp : ∀ M M' : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ,
        ((stdGaussianPi (Fin N ⊕ Fin N)).map (M' *ᵥ ·)).map (M *ᵥ ·)
          = (stdGaussianPi (Fin N ⊕ Fin N)).map ((M * M') *ᵥ ·) := fun M M' => by
      rw [Measure.map_map (hm M) (hm M')]
      congr 1
      funext g
      exact mulVec_mulVec _ _ _
    rw [gaussianLinearLaw, hcomp, hcomm, ← hcomp, hstd]

/-- The chain with **self-consistent baths**: every particle gets an additional bath of friction
`2λ` at the temperature `C_{pᵢpᵢ}`, combined with its own bath, and there are no reversals. -/
noncomputable def selfConsistent (C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) : Chain N where
  stiffness := S.stiffness
  friction i := S.friction i + 2 * S.rate
  temperature i := (S.friction i * S.temperature i + 2 * S.rate * C (.inr i) (.inr i))
    / (S.friction i + 2 * S.rate)
  rate := 0
  stiffness_pos := S.stiffness_pos
  friction_nonneg i := add_nonneg (S.friction_nonneg i) (mul_nonneg zero_le_two S.rate_nonneg)
  rate_nonneg := le_rfl

/-- A particle without a bath of its own gets a bath at its own temperature `⟨pᵢ²⟩`. -/
theorem selfConsistent_temperature {i : Fin N} (hi : S.friction i = 0) (hl : S.rate ≠ 0) :
    (S.selfConsistent C).temperature i = C (.inr i) (.inr i) := by
  change (S.friction i * S.temperature i + 2 * S.rate * C (.inr i) (.inr i))
    / (S.friction i + 2 * S.rate) = _
  rw [hi, zero_mul, zero_add, zero_add,
    mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hl)]

/-- The reversals and the self-consistent baths give **the same equations** of the second
moments. -/
theorem isStationaryMoments_selfConsistent_iff :
    (S.selfConsistent C).IsStationaryMoments C ↔ S.IsStationaryMoments C := by
  have hA : (S.selfConsistent C).momentMatrix = S.momentMatrix := by
    simp only [momentMatrix, selfConsistent, mul_zero, add_zero]
  have hD : (S.selfConsistent C).momentSource C = S.momentSource C := by
    refine congrArg diagonal (funext fun a => ?_)
    rcases a with i | i
    · rfl
    change 2 * (S.friction i + 2 * S.rate)
        * ((S.friction i * S.temperature i + 2 * S.rate * C (.inr i) (.inr i))
          / (S.friction i + 2 * S.rate)) + 4 * 0 * C (.inr i) (.inr i)
      = 2 * S.friction i * S.temperature i + 4 * S.rate * C (.inr i) (.inr i)
    rw [mul_zero, zero_mul, add_zero, mul_assoc 2 (S.friction i + 2 * S.rate)]
    rcases eq_or_ne (S.friction i + 2 * S.rate) 0 with h | h
    · have h1 := S.friction_nonneg i
      have h2 := S.rate_nonneg
      have hf : S.friction i = 0 := by linarith
      have hr : S.rate = 0 := by linarith
      simp [hf, hr]
    · rw [mul_div_cancel₀ _ h]
      ring
  constructor
  · exact fun h => ⟨h.isSymm, by rw [← hA, ← hD]; exact h.balance⟩
  · exact fun h => ⟨h.isSymm, by rw [hA, hD]; exact h.balance⟩

/-- **A stationary state of the self-consistent chain exists**: with a bath at the first particle
and temperatures `≥ 0`, there are baths with self-consistent temperatures and a Gaussian
stationary measure for them whose second moments solve the equations of the chain with
reversals. -/
theorem exists_selfConsistent_state (h1 : S.HasFirstBath)
    (hθ : ∀ i, 0 < S.friction i → 0 ≤ S.temperature i) :
    ∃ C, S.IsStationaryMoments C ∧ (S.selfConsistent C).IsStationaryMeasure (gaussianState C) ∧
      Chain.secondMoments (gaussianState C) = C := by
  obtain ⟨C, hC⟩ := S.exists_isStationaryMoments h1
  have hp := hC.posSemidef h1 hθ
  exact ⟨C, hC, (S.isStationaryMoments_selfConsistent_iff.2 hC).isStationaryMeasure_gaussianState
    _ hp rfl, secondMoments_gaussianState hp⟩

end Chain

end PhysicsMath.StatisticalMechanics.HeatConduction

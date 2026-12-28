module

public import PhysicsMath.Optics.QuantumOptics.BeamSplitter
public import PhysicsMath.Optics.QuantumOptics.CoherentStates

/-!
# Coherent light at a beam splitter makes no entanglement

A state of several modes is described by the function `F(z) = ∑ ⟨n|ψ⟩ ∏ zₖ^{nₖ}/√(nₖ!)` of one
complex variable for each mode. A linear splitter `U` replaces the creation operator of the mode
`k` by `∑ⱼ U j k a†ⱼ`, so it acts as `F(z) ↦ F(Uᵀ z)`. A product of coherent states with the
amplitudes `α` becomes the product with the amplitudes `U α`. One photon in each port of a
balanced splitter does not stay a product.

## Physical input
The action `F(z) ↦ F(Uᵀ z)` of a lossless splitter on the states of several modes is an input that
describes the splitter. For one and two photons it is the action of `BeamSplitter.lean`
(`splitWave_onePhoton`, `splitWave_twoPhotons`). No new postulate.

## Main definitions
- `coherentWave α`: the function of the product of coherent states
- `splitWave U F`, `IsProductWave F`

## Main results
- `hasSum_coherentWave_single`: its coefficients are the amplitudes `⟨n|α⟩`
- `splitWave_onePhoton`, `splitWave_twoPhotons`: each photon is transformed by `U`
- `splitWave_coherentWave`: coherent states stay coherent states, with the amplitudes `U α`
- `isProductWave_splitWave_coherentWave`: and hence products
- `not_isProductWave_splitWave_onePhotonEach`: `|1,1⟩` becomes entangled

## Not covered
The correspondence between these functions and vectors of a Hilbert space of several modes, for
states other than those used here.

## References
- R. J. Glauber, *Coherent and incoherent states of the radiation field*,
  Phys. Rev. 131, 2766 (1963)
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.Optics.QuantumOptics

open QuantumMechanics.HarmonicOscillator

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The function of one mode in the coherent state `α`: `e^{-|α|²/2 + α z}`. -/
noncomputable def coherentModeWave (α z : ℂ) : ℂ :=
  Complex.exp (-(‖α‖ ^ 2 / 2 : ℝ) + α * z)

/-- The function of the modes `κ` in the product of the coherent states `α k`. -/
noncomputable def coherentWave (α z : κ → ℂ) : ℂ := ∏ k, coherentModeWave (α k) (z k)

/-- The coefficients of `coherentModeWave α` in `zⁿ/√n!` are the amplitudes `⟨n|α⟩` of the
coherent state. -/
theorem hasSum_coherentWave_single (o : Oscillator) (α z : ℂ) :
    HasSum (fun n : ℕ => ⟪eigenbasis o n, toL2 (coherentState o α)⟫_ℂ
        * (z ^ n / Real.sqrt n.factorial)) (coherentModeWave α z) := by
  have h : HasSum (fun n : ℕ => (α * z) ^ n / n.factorial) (Complex.exp (α * z)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  rw [coherentModeWave, Complex.exp_add]
  refine (h.mul_left _).congr_fun fun n => ?_
  have hs : (Real.sqrt n.factorial : ℂ) * Real.sqrt n.factorial = n.factorial := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [inner_eigenbasis_coherentState, ← hs, mul_pow]
  ring

/-- The action of a linear splitter `U` on a state of several modes. -/
def splitWave (U : Matrix.unitaryGroup κ ℂ) (F : (κ → ℂ) → ℂ) (z : κ → ℂ) : ℂ :=
  F (U.1ᵀ *ᵥ z)

/-- One photon with the amplitudes `v` of the modes leaves with the amplitudes `U v`. -/
theorem splitWave_onePhoton (U : Matrix.unitaryGroup κ ℂ) (v : κ → ℂ) :
    splitWave U (fun z => v ⬝ᵥ z) = fun z => (U.1 *ᵥ v) ⬝ᵥ z := by
  funext z
  rw [splitWave, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Two photons with the amplitudes `A k l` of the modes: the splitter acts on each of them, as
`splitPair` does. -/
theorem splitWave_twoPhotons (U : Matrix.unitaryGroup κ ℂ) (A : Matrix κ κ ℂ) :
    splitWave U (fun z => ∑ k, ∑ l, A k l * (z k * z l))
      = fun z => ∑ x, ∑ y, (∑ k, ∑ l, U.1 x k * U.1 y l * A k l) * (z x * z y) := by
  funext z
  have h : ∀ (M : Matrix κ κ ℂ) (w : κ → ℂ),
      ∑ k, ∑ l, M k l * (w k * w l) = w ⬝ᵥ (M *ᵥ w) := fun M w => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h' : ∀ x y, ∑ k, ∑ l, U.1 x k * U.1 y l * A k l
      = (U.1 * A * U.1ᵀ) x y := fun x y => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [h']
  rw [h, splitWave, h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec z, Matrix.mulVec_transpose]

private theorem sum_norm_sq_mulVec (U : Matrix.unitaryGroup κ ℂ) (α : κ → ℂ) :
    ∑ k, ‖(U.1 *ᵥ α) k‖ ^ 2 = ∑ k, ‖α k‖ ^ 2 := by
  have h : ∀ v : κ → ℂ, ((∑ k, ‖v k‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
    intro v
    rw [dotProduct, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  apply Complex.ofReal_injective
  rw [h, h, star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff'.mp U.2, vecMul_one]

/-- **Coherent states stay coherent states** at a linear splitter, with the amplitudes `U α`. -/
theorem splitWave_coherentWave (U : Matrix.unitaryGroup κ ℂ) (α : κ → ℂ) :
    splitWave U (coherentWave α) = coherentWave (U.1 *ᵥ α) := by
  funext z
  simp only [splitWave, coherentWave, coherentModeWave, ← Complex.exp_sum,
    Finset.sum_add_distrib]
  have hn : ∑ k, (-(‖(U.1 *ᵥ α) k‖ ^ 2 / 2 : ℝ) : ℂ) = ∑ k, (-(‖α k‖ ^ 2 / 2 : ℝ) : ℂ) := by
    rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Complex.ofReal_sum,
      ← Complex.ofReal_sum, ← Finset.sum_div, ← Finset.sum_div, sum_norm_sq_mulVec]
  have hz : α ⬝ᵥ (U.1ᵀ *ᵥ z) = (U.1 *ᵥ α) ⬝ᵥ z := by
    rw [dotProduct_mulVec, vecMul_transpose]
  rw [hn]
  congr 2

/-- A state of two modes is a product if its function is a product of functions of one
variable. -/
def IsProductWave (F : (Fin 2 → ℂ) → ℂ) : Prop :=
  ∃ f g : ℂ → ℂ, ∀ z, F z = f (z 0) * g (z 1)

/-- **A splitter never entangles coherent light.** -/
theorem isProductWave_splitWave_coherentWave (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (α : Fin 2 → ℂ) : IsProductWave (splitWave U (coherentWave α)) := by
  refine ⟨coherentModeWave ((U.1 *ᵥ α) 0), coherentModeWave ((U.1 *ᵥ α) 1), fun z => ?_⟩
  rw [splitWave_coherentWave, coherentWave, Fin.prod_univ_two]

/-- **One photon in each port of a balanced splitter gives an entangled state**: `z₀ z₁` becomes
`i (z₀² + z₁²)/2`, both photons in one port or both in the other. -/
theorem not_isProductWave_splitWave_onePhotonEach :
    ¬IsProductWave (splitWave balancedSplitter fun z => z 0 * z 1) := by
  have hs : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat, one_div]
  have hF : ∀ z : Fin 2 → ℂ, splitWave balancedSplitter (fun z => z 0 * z 1) z
      = Complex.I / 2 * (z 0 ^ 2 + z 1 ^ 2) := by
    intro z
    simp [splitWave, balancedSplitter, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (Complex.I * (z 0 ^ 2 + z 1 ^ 2) + z 0 * z 1 * (1 + Complex.I ^ 2)) * hs
      + (z 0 * z 1 / 2) * Complex.I_sq
  rintro ⟨f, g, h⟩
  have h00 := (h ![0, 0]).symm.trans (hF _)
  have h10 := (h ![1, 0]).symm.trans (hF _)
  have h01 := (h ![0, 1]).symm.trans (hF _)
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, one_pow, add_zero, zero_add, mul_zero, mul_one] at h00 h10 h01
  have hI : Complex.I / 2 ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
  rcases mul_eq_zero.mp h00 with h0 | h0
  · exact hI (by rw [← h01, h0, zero_mul])
  · exact hI (by rw [← h10, h0, mul_zero])

end PhysicsMath.Optics.QuantumOptics

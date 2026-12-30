module

public import PhysicsMath.ParticlePhysics.DiracEquation.Representations
public import PhysicsMath.ParticlePhysics.RadiativeCorrections.Schwinger

/-!
# Why `F₂` is the anomalous magnetic moment: `g = 2 (1 + α/2π)`

In the frame `p = (E, -𝐪/2)`, `p' = (E, 𝐪/2)` with the standard representation and the spinors
`u = (√(E+m) ξ, (σ·𝐩/√(E+m)) ξ)`, one has **exactly**

`ū' [F₁ γ^i + F₂ i σ^iν q_ν/2m] u = (F₁ + F₂) ξ'† i (σ × 𝐪)^i ξ`,
`ū' [F₁ γ⁰ + F₂ i σ^0ν q_ν/2m] u = 2m (F₁ + (q²/4m²) F₂) ξ'† ξ`,

with the sign `+i (σ × 𝐪)^i` for the upper index `i`. A static vector potential `𝐚 e^(i𝐪·x)`
couples with the energy `-e 𝐚 · ū' Γ 𝐮 / 2m` (the normalization of nonrelativistic states is
`ū u = 2m`), and `𝐚 · i (σ × 𝐪) = σ · 𝐁` with `𝐁 = i 𝐪 × 𝐚`. So the coupling of the spin is
`-g (e/2m) 𝐒 · 𝐁` with `𝐒 = σ/2` and

`g = 2 (F₁ + F₂)`.

With the lowest order `F₁ = 1`, `F₂ = 0` this is `g = 2`, the value of Pauli's equation
(`DiracEquation/Pauli.lean`). With the vertex of one loop, `F₂(0) = α/2π`, and with the
condition `F₁(0) = 1` that `e` is the measured charge, `(g - 2)/2 = α/2π`.

## Physical assumptions
* Those of `Vertex.lean` and the free Dirac equation for the spinors.
* The coupling to an external static potential by the vertex, `-e 𝐚 · ū' Γ u / 2m`.
* **Renormalization of the charge**: the total form factor of the charge is `F₁(0) = 1`, that is,
  `e` is the measured charge. It is an input and is not derived here: the form factor `F₁` of
  `Vertex.lean` grows with `Λ`, and for a photon without mass it has no limit `ε → 0` for
  `q ≠ 0` (neither statement is proven here). It drops out of the spin coupling only through
  this condition.

## Main definitions
- `sigmaDot v = σ · v`, `boostedSpinor m 𝐩 ξ`
- `gFactor F₁ F₂ = 2 (F₁ + F₂)`

## Main results
- `slash_mulVec_boostedSpinor`: the spinor solves the Dirac equation
- `diracBar_spatial`, `diracBar_time`: the two identities above
- `spin_coupling`: the coupling is `-g (e/2m) 𝐒 · 𝐁` with `g = 2 (F₁ + F₂)`
- `electron_magnetic_moment`: **`g = 2 (1 + α/2π)`**

## Not covered
The self-energy diagrams and the renormalization that lead to `F₁(0) = 1`; terms of order `α²`.

## References
- J. Schwinger, *On Quantum-Electrodynamics and the Magnetic Moment of the Electron*,
  Phys. Rev. 73, 416 (1948)
- P. Kusch, H. M. Foley, *The Magnetic Moment of the Electron*, Phys. Rev. 74, 250 (1948)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §6.2
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.RadiativeCorrections

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped Real

/-- `σ · v = ∑ vᵢ σᵢ`. -/
def sigmaDot (v : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := ∑ i, v i • pauliSigma i

theorem conjTranspose_sigmaDot (p : Momentum) :
    (sigmaDot fun i => (p i : ℂ))ᴴ = sigmaDot fun i => (p i : ℂ) := by
  simp only [sigmaDot, conjTranspose_sum, conjTranspose_smul, conjTranspose_pauliSigma,
    Complex.star_def, conj_ofReal]

/-- `(σ · p)² = |p|²`. -/
theorem sigmaDot_mul_self (p : Momentum) :
    (sigmaDot fun i => (p i : ℂ)) * (sigmaDot fun i => (p i : ℂ))
      = ((‖p‖ ^ 2 : ℝ) : ℂ) • 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [sigmaDot, Fin.sum_univ_three, add_mul, mul_add, smul_mul_smul_comm,
    pauliSigma_mul_self, pauliSigma_zero_mul_one, pauliSigma_one_mul_zero,
    pauliSigma_one_mul_two, pauliSigma_two_mul_one, pauliSigma_two_mul_zero,
    pauliSigma_zero_mul_two]
  push_cast
  module

/-- `[σ · v, σᵢ] = 2i (σ × v)ᵢ`, with the indices taken cyclically. -/
theorem sigmaDot_mul_sub (v : Fin 3 → ℂ) (i : Fin 3) :
    sigmaDot v * pauliSigma i - pauliSigma i * sigmaDot v
      = (2 * I) • (v (i + 2) • pauliSigma (i + 1) - v (i + 1) • pauliSigma (i + 2)) := by
  have h10 : (1 + 2 : Fin 3) = 0 := by decide
  have h11 : (1 + 1 : Fin 3) = 2 := by decide
  have h20 : (2 + 1 : Fin 3) = 0 := by decide
  have h21 : (2 + 2 : Fin 3) = 1 := by decide
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_add, h10, h11, h20, h21,
      sigmaDot, Fin.sum_univ_three, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      pauliSigma_mul_self, pauliSigma_zero_mul_one, pauliSigma_one_mul_zero,
      pauliSigma_one_mul_two, pauliSigma_two_mul_one, pauliSigma_two_mul_zero,
      pauliSigma_zero_mul_two]
    module

/-- **The magnetic field in the coupling**: `𝐚 · i (σ × 𝐪) = σ · (i 𝐪 × 𝐚)`. -/
theorem sum_smul_cross (a q : Fin 3 → ℂ) :
    ∑ i, a i • (I • (q (i + 2) • pauliSigma (i + 1) - q (i + 1) • pauliSigma (i + 2)))
      = sigmaDot fun j => I * (q (j + 1) * a (j + 2) - q (j + 2) * a (j + 1)) := by
  have h10 : (1 + 2 : Fin 3) = 0 := by decide
  have h11 : (1 + 1 : Fin 3) = 2 := by decide
  have h20 : (2 + 1 : Fin 3) = 0 := by decide
  have h21 : (2 + 2 : Fin 3) = 1 := by decide
  simp only [sigmaDot, Fin.sum_univ_three, zero_add, h10, h11, h20, h21]
  module

/-- The spinor `(√(E+m) ξ, (σ·p/√(E+m)) ξ)` of an electron of momentum `p`, in the standard
representation. -/
noncomputable def boostedSpinor (m : ℝ) (p : Momentum) (ξ : Fin 2 → ℂ) : SpinorIndex → ℂ :=
  Sum.elim ((√(particleEnergy m p + m) : ℂ) • ξ)
    ((√(particleEnergy m p + m) : ℂ)⁻¹ • (sigmaDot (fun i => (p i : ℂ)) *ᵥ ξ))

private theorem slash_diracGamma (E : ℝ) (p : Momentum) :
    slash diracGamma (timeSpace E p)
      = fromBlocks ((E : ℂ) • 1) (-sigmaDot fun i => (p i : ℂ))
        (sigmaDot fun i => (p i : ℂ)) (-((E : ℂ) • 1)) := by
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  have e0 : metricSign 0 = 1 := by simp [metricSign]
  have e : ∀ i : Fin 3, metricSign i.succ = -1 := fun i => by
    fin_cases i <;> simp [metricSign]
  have t : ∀ i : Fin 3, timeSpace E p i.succ = p i := fun i => by
    fin_cases i <;> simp [timeSpace]
  have t0 : timeSpace E p 0 = E := by simp [timeSpace]
  rw [slash, Fin.sum_univ_succ, diracGamma_zero, e0, t0]
  simp only [diracGamma_succ, e, t, spatialGamma, sigmaDot, Fin.sum_univ_three,
    fromBlocks_smul, fromBlocks_add, smul_zero, add_zero, zero_add]
  congr 1 <;> push_cast <;> module

private theorem sqrt_sq_energy_add {m : ℝ} (hm : 0 < m) (p : Momentum) :
    (√(particleEnergy m p + m) : ℂ) ^ 2 = particleEnergy m p + m ∧
      (√(particleEnergy m p + m) : ℂ) ≠ 0 := by
  have h : 0 < particleEnergy m p + m :=
    add_pos_of_nonneg_of_pos (particleEnergy_nonneg _ _) hm
  constructor
  · rw [← ofReal_pow, Real.sq_sqrt h.le, ofReal_add]
  · exact ofReal_ne_zero.2 (Real.sqrt_pos.2 h).ne'

private theorem energy_sq (m : ℝ) (p : Momentum) :
    (particleEnergy m p : ℂ) ^ 2 = ((‖p‖ ^ 2 : ℝ) : ℂ) + (m : ℂ) ^ 2 := by
  rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add, particleEnergy, shellEnergy_sq]

/-- **The spinor solves the Dirac equation** `(p̸ - m) u = 0`. -/
theorem slash_mulVec_boostedSpinor {m : ℝ} (hm : 0 < m) (p : Momentum) (ξ : Fin 2 → ℂ) :
    slash diracGamma (fourMomentum m p) *ᵥ boostedSpinor m p ξ
      = (m : ℂ) • boostedSpinor m p ξ := by
  obtain ⟨hs, hs0⟩ := sqrt_sq_energy_add hm p
  have hE := energy_sq m p
  rw [fourMomentum_eq_timeSpace, slash_diracGamma, boostedSpinor, fromBlocks_mulVec]
  set s : ℂ := (√(particleEnergy m p + m) : ℂ) with hsdef
  set E : ℂ := (particleEnergy m p : ℂ) with hEdef
  have hsq : sigmaDot (fun i => (p i : ℂ)) *ᵥ (sigmaDot (fun i => (p i : ℂ)) *ᵥ ξ)
      = ((‖p‖ ^ 2 : ℝ) : ℂ) • ξ := by
    rw [mulVec_mulVec, sigmaDot_mul_self, smul_mulVec, one_mulVec]
  have c1 : E * s - s⁻¹ * ((‖p‖ ^ 2 : ℝ) : ℂ) = m * s := by
    field_simp
    linear_combination (E - m) * hs + hE
  have c2 : s - E * s⁻¹ = m * s⁻¹ := by
    field_simp
    linear_combination hs
  funext j
  rcases j with j | j
  · have := congrArg (fun c : ℂ => c * ξ j) c1
    simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply,
      Pi.smul_apply, smul_mulVec, one_mulVec, neg_mulVec, mulVec_smul, hsq, Pi.neg_apply,
      smul_eq_mul]
    linear_combination this
  · have := congrArg (fun c : ℂ => c * (sigmaDot (fun i => (p i : ℂ)) *ᵥ ξ) j) c2
    simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply,
      Pi.smul_apply, smul_mulVec, one_mulVec, neg_mulVec, mulVec_smul, Pi.neg_apply,
      smul_eq_mul]
    linear_combination this

/-- `ū' Γ u` for a matrix `Γ` with `γ⁰ Γ = [[A, B], [C, D]]`, written with the two-component
parts of the spinors. -/
private theorem diracBar_blocks {Γ : Matrix SpinorIndex SpinorIndex ℂ}
    {A B C D : Matrix (Fin 2) (Fin 2) ℂ} (h : diracGamma 0 * Γ = fromBlocks A B C D)
    (a b c d : Fin 2 → ℂ) :
    diracBar diracGamma (Sum.elim a b) Γ (Sum.elim c d)
      = star a ⬝ᵥ (A *ᵥ c + B *ᵥ d) + star b ⬝ᵥ (C *ᵥ c + D *ᵥ d) := by
  have hs : star (Sum.elim a b : SpinorIndex → ℂ) = Sum.elim (star a) (star b) := by
    funext j
    rcases j with j | j <;> rfl
  rw [diracBar, h, fromBlocks_mulVec, hs, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim]

private theorem particleEnergy_frame (m : ℝ) (q : Momentum) :
    particleEnergy m ((2 : ℝ)⁻¹ • q) = particleEnergy m (-((2 : ℝ)⁻¹ • q)) :=
  (particleEnergy_neg _ _).symm

/-- In the frame, `q² = -|𝐪|²`. -/
theorem momentumTransfer_frame (m : ℝ) (q : Momentum) :
    momentumTransfer m (-((2 : ℝ)⁻¹ • q)) ((2 : ℝ)⁻¹ • q) = -‖q‖ ^ 2 := by
  have h : fourMomentum m ((2 : ℝ)⁻¹ • q) - fourMomentum m (-((2 : ℝ)⁻¹ • q))
      = timeSpace 0 q := by
    rw [fourMomentum_eq_timeSpace, fourMomentum_eq_timeSpace, ← particleEnergy_frame]
    funext α
    fin_cases α <;> simp [timeSpace] <;> ring
  rw [momentumTransfer, h, minkowski_timeSpace_self]
  ring

section frame

variable {m : ℝ} (hm : 0 < m) (q : Momentum) (ξ ξ' : Fin 2 → ℂ)

include hm

/-- `ū' γ^i u = ξ'† i (σ × 𝐪)^i ξ`. -/
private theorem diracBar_gamma_succ (i : Fin 3) :
    diracBar diracGamma (boostedSpinor m ((2 : ℝ)⁻¹ • q) ξ') (diracGamma i.succ)
        (boostedSpinor m (-((2 : ℝ)⁻¹ • q)) ξ)
      = star ξ' ⬝ᵥ (I • ((q (i + 2) : ℂ) • pauliSigma (i + 1)
          - (q (i + 1) : ℂ) • pauliSigma (i + 2))) *ᵥ ξ := by
  have h : diracGamma 0 * diracGamma i.succ
      = fromBlocks 0 (pauliSigma i) (pauliSigma i) 0 := by
    rw [diracGamma_zero, diracGamma_succ, spatialGamma, fromBlocks_multiply]
    simp
  obtain ⟨_, hs0⟩ := sqrt_sq_energy_add hm (-((2 : ℝ)⁻¹ • q))
  rw [boostedSpinor, boostedSpinor, particleEnergy_frame, diracBar_blocks h]
  set s : ℂ := (√(particleEnergy m (-((2 : ℝ)⁻¹ • q)) + m) : ℂ) with hs
  have hstar : star s = s := conj_ofReal _
  set Q : Matrix (Fin 2) (Fin 2) ℂ := sigmaDot fun i => (q i : ℂ) with hQ
  have hp : (sigmaDot fun i => ((((2 : ℝ)⁻¹ • q) i : ℝ) : ℂ)) = (2 : ℂ)⁻¹ • Q := by
    simp only [hQ, sigmaDot, Finset.smul_sum, smul_smul, PiLp.smul_apply, smul_eq_mul,
      ofReal_mul, ofReal_inv, ofReal_ofNat]
  have hp' : (sigmaDot fun i => (((-((2 : ℝ)⁻¹ • q)) i : ℝ) : ℂ)) = -((2 : ℂ)⁻¹ • Q) := by
    rw [← hp]
    simp only [sigmaDot, PiLp.neg_apply, ofReal_neg, neg_smul, Finset.sum_neg_distrib]
  have hQH : Qᴴ = Q := conjTranspose_sigmaDot q
  have hl : star (s⁻¹ • ((((2 : ℂ)⁻¹ • Q)) *ᵥ ξ')) = s⁻¹ • (star ξ' ᵥ* ((2 : ℂ)⁻¹ • Q)) := by
    rw [star_smul, star_inv₀, hstar, star_mulVec, conjTranspose_smul, hQH, star_inv₀,
      star_ofNat]
  have hcomm := sigmaDot_mul_sub (fun i => (q i : ℂ)) i
  rw [← hQ] at hcomm
  rw [hp, hp', hl, star_smul, hstar]
  have key : I • ((q (i + 2) : ℂ) • pauliSigma (i + 1) - (q (i + 1) : ℂ) • pauliSigma (i + 2))
      = (2 : ℂ)⁻¹ • (Q * pauliSigma i - pauliSigma i * Q) := by
    rw [hcomm, smul_smul, inv_mul_cancel_left₀ two_ne_zero]
  rw [key]
  simp only [zero_mulVec, zero_add, add_zero]
  simp only [neg_mulVec, mulVec_neg, mulVec_smul, smul_mulVec, smul_dotProduct,
    dotProduct_smul, dotProduct_neg, ← dotProduct_mulVec, sub_mulVec, dotProduct_sub,
    ← mulVec_mulVec, smul_eq_mul]
  field_simp
  ring

/-- `ū' γ⁰ u = 2m ξ'† ξ` and `ū' u = 2E ξ'† ξ`. -/
private theorem diracBar_time_parts :
    diracBar diracGamma (boostedSpinor m ((2 : ℝ)⁻¹ • q) ξ') (diracGamma 0)
        (boostedSpinor m (-((2 : ℝ)⁻¹ • q)) ξ) = 2 * m * (star ξ' ⬝ᵥ ξ) ∧
    diracBar diracGamma (boostedSpinor m ((2 : ℝ)⁻¹ • q) ξ') 1
        (boostedSpinor m (-((2 : ℝ)⁻¹ • q)) ξ)
      = 2 * particleEnergy m (-((2 : ℝ)⁻¹ • q)) * (star ξ' ⬝ᵥ ξ) := by
  have h0 : diracGamma 0 * diracGamma 0 = fromBlocks 1 0 0 1 := by
    rw [diracGamma_zero, fromBlocks_multiply]
    simp
  have h1 : diracGamma 0 * (1 : Matrix SpinorIndex SpinorIndex ℂ) = fromBlocks 1 0 0 (-1) := by
    rw [Matrix.mul_one, diracGamma_zero]
  obtain ⟨hs2, hs0⟩ := sqrt_sq_energy_add hm (-((2 : ℝ)⁻¹ • q))
  have hE := energy_sq m (-((2 : ℝ)⁻¹ • q))
  set p : Momentum := -((2 : ℝ)⁻¹ • q) with hpdef
  have hp' : (2 : ℝ)⁻¹ • q = -p := by rw [hpdef, neg_neg]
  set s : ℂ := (√(particleEnergy m p + m) : ℂ) with hs
  set E : ℂ := (particleEnergy m p : ℂ) with hEdef
  have hstar : star s = s := conj_ofReal _
  set S : Matrix (Fin 2) (Fin 2) ℂ := sigmaDot fun i => (p i : ℂ) with hS
  have hSS : S * S = ((‖p‖ ^ 2 : ℝ) : ℂ) • 1 := sigmaDot_mul_self p
  have hn : (sigmaDot fun i => (((-p) i : ℝ) : ℂ)) = -S := by
    simp only [hS, sigmaDot, PiLp.neg_apply, ofReal_neg, neg_smul, Finset.sum_neg_distrib]
  have hl : star (s⁻¹ • ((-S) *ᵥ ξ')) = -(s⁻¹ • (star ξ' ᵥ* S)) := by
    rw [star_smul, star_inv₀, hstar, star_mulVec, conjTranspose_neg, hS,
      conjTranspose_sigmaDot, vecMul_neg, smul_neg]
  have hq' : particleEnergy m (-p) = particleEnergy m p := particleEnergy_neg _ _
  have lower : (s⁻¹ • (star ξ' ᵥ* S)) ⬝ᵥ (s⁻¹ • (S *ᵥ ξ))
      = (E - m) * (star ξ' ⬝ᵥ ξ) := by
    rw [smul_dotProduct, dotProduct_smul, ← dotProduct_mulVec, mulVec_mulVec, hSS, smul_mulVec,
      one_mulVec, dotProduct_smul]
    simp only [smul_eq_mul]
    have c : s⁻¹ * (s⁻¹ * ((‖p‖ ^ 2 : ℝ) : ℂ)) = E - m := by
      field_simp
      linear_combination -(E - m) * hs2 - hE
    rw [← c]
    ring
  have upper : (s • star ξ') ⬝ᵥ (s • ξ) = (E + m) * (star ξ' ⬝ᵥ ξ) := by
    rw [smul_dotProduct, dotProduct_smul, smul_smul, ← sq, hs2, smul_eq_mul]
  rw [hp', boostedSpinor, boostedSpinor, hq', ← hs, hn, diracBar_blocks h0, diracBar_blocks h1,
    hl, star_smul, hstar]
  simp only [one_mulVec, zero_mulVec, add_zero, zero_add, neg_mulVec, neg_dotProduct,
    dotProduct_neg, neg_neg, ← hS, upper, lower]
  constructor <;> ring

private theorem solves_frame :
    slash diracGamma (fourMomentum m (-((2 : ℝ)⁻¹ • q)))
        *ᵥ boostedSpinor m (-((2 : ℝ)⁻¹ • q)) ξ
      = (m : ℂ) • boostedSpinor m (-((2 : ℝ)⁻¹ • q)) ξ ∧
    slash diracGamma (fourMomentum m ((2 : ℝ)⁻¹ • q)) *ᵥ boostedSpinor m ((2 : ℝ)⁻¹ • q) ξ'
      = (m : ℂ) • boostedSpinor m ((2 : ℝ)⁻¹ • q) ξ' :=
  ⟨slash_mulVec_boostedSpinor hm _ _, slash_mulVec_boostedSpinor hm _ _⟩

/-- **The space components**:
`ū' [F₁ γ^i + F₂ i σ^iν q_ν/2m] u = (F₁ + F₂) ξ'† i (σ × 𝐪)^i ξ`. -/
theorem diracBar_spatial (F₁ F₂ : ℂ) (i : Fin 3) :
    let p := -((2 : ℝ)⁻¹ • q)
    let p' := (2 : ℝ)⁻¹ • q
    F₁ * diracBar diracGamma (boostedSpinor m p' ξ') (diracGamma i.succ) (boostedSpinor m p ξ)
        + F₂ * diracBar diracGamma (boostedSpinor m p' ξ') ((2 * (m : ℂ))⁻¹
            • pauliMatrixOf diracGamma (fourMomentum m p' - fourMomentum m p) i.succ)
          (boostedSpinor m p ξ)
      = (F₁ + F₂) * (star ξ' ⬝ᵥ (I • ((q (i + 2) : ℂ) • pauliSigma (i + 1)
          - (q (i + 1) : ℂ) • pauliSigma (i + 2))) *ᵥ ξ) := by
  intro p p'
  have g := two_mul_diracBar_gamma isGammaFamily_diracGamma (solves_frame hm q ξ ξ').1
    (solves_frame hm q ξ ξ').2 i.succ
  have hP : fourMomentum m p i.succ + fourMomentum m p' i.succ = 0 := by
    have t : ∀ r : Momentum, fourMomentum m r i.succ = r i := fun r => by
      fin_cases i <;> simp [fourMomentum]
    rw [t, t, show p = -p' from rfl, PiLp.neg_apply, neg_add_cancel]
  have hm' : (2 * (m : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 hm.ne')
  rw [hP, ofReal_zero, zero_mul, zero_add] at g
  rw [diracBar_smul, ← g, inv_mul_cancel_left₀ hm', diracBar_gamma_succ hm]
  ring

/-- **The time component**:
`ū' [F₁ γ⁰ + F₂ i σ^0ν q_ν/2m] u = 2m (F₁ + (q²/4m²) F₂) ξ'† ξ`. -/
theorem diracBar_time (F₁ F₂ : ℂ) :
    let p := -((2 : ℝ)⁻¹ • q)
    let p' := (2 : ℝ)⁻¹ • q
    F₁ * diracBar diracGamma (boostedSpinor m p' ξ') (diracGamma 0) (boostedSpinor m p ξ)
        + F₂ * diracBar diracGamma (boostedSpinor m p' ξ') ((2 * (m : ℂ))⁻¹
            • pauliMatrixOf diracGamma (fourMomentum m p' - fourMomentum m p) 0)
          (boostedSpinor m p ξ)
      = 2 * m * (F₁ + (momentumTransfer m p p' : ℂ) / (4 * m ^ 2) * F₂) * (star ξ' ⬝ᵥ ξ) := by
  intro p p'
  have g := two_mul_diracBar_gamma isGammaFamily_diracGamma (solves_frame hm q ξ ξ').1
    (solves_frame hm q ξ ξ').2 0
  obtain ⟨h0, h1⟩ := diracBar_time_parts hm q ξ ξ'
  have hP : ∀ r : Momentum, fourMomentum m r 0 = particleEnergy m r := fun r => by
    simp [fourMomentum]
  have hE : particleEnergy m p' = particleEnergy m p := particleEnergy_frame m q
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm.ne'
  have hsq : (particleEnergy m p : ℂ) ^ 2 = (‖q‖ : ℂ) ^ 2 / 4 + (m : ℂ) ^ 2 := by
    rw [energy_sq]
    have : ‖p‖ ^ 2 = ‖q‖ ^ 2 / 4 := by
      rw [show p = -((2 : ℝ)⁻¹ • q) from rfl, norm_neg, norm_smul,
        Real.norm_of_nonneg (by norm_num)]
      ring
    rw [this]
    push_cast
    ring
  have hG : diracBar diracGamma (boostedSpinor m p' ξ')
        (pauliMatrixOf diracGamma (fourMomentum m p' - fourMomentum m p) 0)
        (boostedSpinor m p ξ)
      = -((‖q‖ : ℂ) ^ 2) * (star ξ' ⬝ᵥ ξ) := by
    rw [h0, h1, hP, hP, hE] at g
    push_cast at g
    linear_combination -g - 4 * (star ξ' ⬝ᵥ ξ) * hsq
  rw [diracBar_smul, hG, h0, momentumTransfer_frame]
  push_cast
  field_simp
  ring

end frame

/-- The gyromagnetic ratio of a vertex with the form factors `F₁`, `F₂` at `q = 0`. -/
def gFactor (F₁ F₂ : ℂ) : ℂ := 2 * (F₁ + F₂)

/-- **The coupling of the spin to a magnetic field.** For the vector potential `𝐚 e^(i𝐪·x)`, with
`𝐁 = i 𝐪 × 𝐚`, the energy `-e 𝐚 · ū' Γ u / 2m` of the vertex
`Γ^i = F₁ γ^i + F₂ i σ^iν q_ν/2m` is `-g (e/2m) ξ'† (𝐒 · 𝐁) ξ` with `𝐒 = σ/2` and
`g = 2 (F₁ + F₂)`. -/
theorem spin_coupling {m : ℝ} (hm : 0 < m) (e : ℝ) (q : Momentum) (a : Fin 3 → ℂ)
    (ξ ξ' : Fin 2 → ℂ) (F₁ F₂ : ℂ) :
    let p := -((2 : ℝ)⁻¹ • q)
    let p' := (2 : ℝ)⁻¹ • q
    let B : Fin 3 → ℂ := fun j => I * (q (j + 1) * a (j + 2) - q (j + 2) * a (j + 1));
    -(e : ℂ) * (∑ i : Fin 3, a i
        * (F₁ * diracBar diracGamma (boostedSpinor m p' ξ') (diracGamma i.succ)
              (boostedSpinor m p ξ)
          + F₂ * diracBar diracGamma (boostedSpinor m p' ξ') ((2 * (m : ℂ))⁻¹
              • pauliMatrixOf diracGamma (fourMomentum m p' - fourMomentum m p) i.succ)
            (boostedSpinor m p ξ))) / (2 * m)
      = -(gFactor F₁ F₂ * (e / (2 * m))) * (star ξ' ⬝ᵥ ((2 : ℂ)⁻¹ • sigmaDot B) *ᵥ ξ) := by
  intro p p' B
  have h : ∑ i : Fin 3, a i * (star ξ' ⬝ᵥ (I • ((q (i + 2) : ℂ) • pauliSigma (i + 1)
        - (q (i + 1) : ℂ) • pauliSigma (i + 2))) *ᵥ ξ)
      = star ξ' ⬝ᵥ sigmaDot B *ᵥ ξ := by
    have := sum_smul_cross a fun i => (q i : ℂ)
    rw [show B = fun j => I * ((q (j + 1) : ℂ) * a (j + 2) - (q (j + 2) : ℂ) * a (j + 1))
      from rfl, ← this, sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mulVec (a i), dotProduct_smul, smul_eq_mul]
  have hs := fun i => diracBar_spatial hm q ξ ξ' F₁ F₂ i
  simp only [p, p'] at hs ⊢
  rw [Finset.sum_congr rfl fun i _ => by rw [hs i, mul_left_comm], ← Finset.mul_sum, h]
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, gFactor]
  ring

/-- **The magnetic moment of the electron**: with the charge renormalized, `F₁(0) = 1`, and the
form factor `F₂(0)` of the vertex of one loop, `g = 2 (1 + α/2π)`, that is,
`(g - 2)/2 = α/2π`. -/
theorem electron_magnetic_moment (α : ℝ) {m : ℝ} (hm : m ≠ 0) :
    gFactor 1 (pauliFormFactor α m 0 0) = 2 * (1 + (α : ℂ) / (2 * π)) ∧
      (gFactor 1 (pauliFormFactor α m 0 0) - 2) / 2 = (α : ℂ) / (2 * π) := by
  rw [pauliFormFactor_zero α hm, gFactor]
  push_cast
  constructor <;> ring

end PhysicsMath.ParticlePhysics.RadiativeCorrections

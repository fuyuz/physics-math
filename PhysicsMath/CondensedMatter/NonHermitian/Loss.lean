module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PhysicsMath.Mathematics.MomentEquations
public import PhysicsMath.Mathematics.PositiveOperators
public import PhysicsMath.QuantumMechanics.OpenSystems.LindbladForm

/-!
# Non-Hermitian Hamiltonians from particle loss

A particle on finitely many sites can be lost. The state space `𝓗` consists of the states of the
particle and of one normalized state `o`, the empty system. The Hamiltonian `H` does not act on `o`,
and the jump operator `L μ = |o⟩⟨ℓ μ|` removes the particle from the state `ℓ μ ⊥ o`. The block of
the master equation that belongs to the particle is closed:

`ρ̇ = -i (K ρ - ρ K†)`,  `K = H - (i/2) ∑ μ, |ℓ μ⟩⟨ℓ μ|`.

This holds for the average over all histories, not only between two jumps. Here `ħ = 1`.

## Physical assumptions
The evolution of an open system without memory is that of `QuantumMechanics/OpenSystems`. The
Hamiltonian `H` and the loss vectors `ℓ μ` are inputs that describe the system.

## Main definitions
- `lossHamiltonian H ℓ`: the effective Hamiltonian `K`
- `lossJump o ℓ`: the jump operators
- `siteProjection o`: the projection onto the states of the particle
- `ringHopping n t`, `bondLoss n γ`: a ring of `n` sites with loss on the bonds

## Main results
- `siteProjection_lindbladian`: the block of the generator is `X ↦ -i (K X - X K†)`
- `siteProjection_lindbladEvolution`: **the block of the state at the time `t` is
  `exp (-i t K) ρ exp (i t K†)`**
- `hasDerivAt_norm_sq_of_lossEquation`: the norm of a solution of `i ψ' = K ψ` decreases at the
  rate `∑ μ, |⟨ℓ μ, ψ⟩|²`
- `im_le_zero_of_lossHamiltonian`: all eigenvalues of `K` have `Im ≤ 0`
- `lossHamiltonian_bondLoss`: **loss on the bonds makes the hopping asymmetric**, `t ± γ/2`, with
  the loss rate `γ` of the amplitude on every site of the ring

On an open chain the two end sites belong to one bond only and lose half as much.

## What is known in general and not proved in this directory
For a hopping of finite range on a long open chain, all eigenstates of all bands pile up at the ends
(the skin effect) exactly if the spectrum of the ring winds around some energy (N. Okuma,
K. Kawabata, K. Shiozaki, M. Sato, Phys. Rev. Lett. **124**, 086801 (2020); K. Zhang, Z. Yang,
C. Fang, Phys. Rev. Lett. **125**, 126402 (2020)). Here only single chains are treated.

## References
- A. Metelmann, A. A. Clerk, *Nonreciprocal photon transmission and amplification via reservoir
  engineering*, Phys. Rev. X **5**, 021025 (2015)
- Y. Ashida, Z. Gong, M. Ueda, *Non-Hermitian physics*, Adv. Phys. **69**, 249 (2020)
-/

@[expose] public section

open NormedSpace Filter Set ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate NNReal

namespace PhysicsMath.CondensedMatter.NonHermitian

open PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.MixedStates
  PhysicsMath.QuantumMechanics.MixedStates.DensityOperator
  PhysicsMath.QuantumMechanics.OpenSystems PhysicsMath.QuantumMechanics.Channels

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {ι : Type*} [Fintype ι]

/-- The **effective Hamiltonian** `K = h - (i/2) ∑ |ℓ μ⟩⟨ℓ μ|` of a particle that is lost from the
states `ℓ μ`. -/
noncomputable def lossHamiltonian (h : Op H) (ℓ : ι → H) : Op H :=
  h - (Complex.I / 2) • ∑ μ, rankOne ℂ (ℓ μ) (ℓ μ)

/-- The jump operator `|o⟩⟨ℓ μ|`: it takes the particle out of the state `ℓ μ` and leaves the
empty system `o`. -/
noncomputable def lossJump (o : H) (ℓ : ι → H) (μ : ι) : Op H := rankOne ℂ o (ℓ μ)

/-- The projection onto the states of the particle, orthogonal to the empty state `o`. -/
noncomputable def siteProjection (o : H) : Op H := complementProjection o

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
theorem siteProjection_apply {o : H} (ho : ‖o‖ = 1) (x : H) :
    siteProjection o x = x - ⟪o, x⟫_ℂ • o := by
  simp [siteProjection, complementProjection, ho, rankOne_apply]

omit [FiniteDimensional ℂ H] in
theorem star_lossHamiltonian {h : Op H} (hh : IsSelfAdjoint h) (ℓ : ι → H) :
    star (lossHamiltonian h ℓ) = h + (Complex.I / 2) • ∑ μ, rankOne ℂ (ℓ μ) (ℓ μ) := by
  have hr : ∀ μ, star (rankOne ℂ (ℓ μ) (ℓ μ)) = rankOne ℂ (ℓ μ) (ℓ μ) := fun μ => by
    rw [star_eq_adjoint, adjoint_rankOne]
  rw [lossHamiltonian, star_sub, star_smul, star_sum, hh.star_eq]
  simp only [hr, star_div₀, Complex.star_def, Complex.conj_I, map_ofNat]
  rw [neg_div, neg_smul, sub_neg_eq_add]

omit [FiniteDimensional ℂ H] in
/-- **The block of the particle is closed**: `P 𝓛(X) P = -i (K Y - Y K†)` with `Y = P X P`. -/
theorem siteProjection_lindbladian {h : Op H} (hh : IsSelfAdjoint h) {o : H} (ho : ‖o‖ = 1)
    (hho : h o = 0) {ℓ : ι → H} (hℓ : ∀ μ, ⟪o, ℓ μ⟫_ℂ = 0) (X : Op H) :
    siteProjection o * lindbladian h (lossJump o ℓ) X * siteProjection o
      = -Complex.I • (lossHamiltonian h ℓ
          * (siteProjection o * X * siteProjection o)
        - siteProjection o * X * siteProjection o * star (lossHamiltonian h ℓ)) := by
  set P := siteProjection o with hP
  set W := ∑ μ, rankOne ℂ (ℓ μ) (ℓ μ) with hW
  have hPo : P o = 0 := by
    rw [hP, siteProjection_apply ho, inner_self_eq_norm_sq_to_K, ho]
    simp
  have hPsa : star P = P := (isSelfAdjoint_complementProjection o).star_eq
  have hPh : P * h = h * P := by
    have h1 : h * P = h := ContinuousLinearMap.ext fun x => by
      rw [mul_apply_eq_comp, hP, siteProjection_apply ho, map_sub, map_smul, hho, smul_zero,
        sub_zero]
    have h2 : P * h = h := by
      simpa only [star_mul, hPsa, hh.star_eq] using congrArg star h1
    rw [h1, h2]
  have hPW : P * W = W := ContinuousLinearMap.ext fun x => by
    have : ⟪o, W x⟫_ℂ = 0 := by
      simp only [hW, _root_.sum_apply, rankOne_apply, inner_sum, inner_smul_right, hℓ, mul_zero,
        Finset.sum_const_zero]
    rw [mul_apply_eq_comp, hP, siteProjection_apply ho, this, zero_smul, sub_zero]
  have hWP : W * P = W := by
    have hWs : star W = W := by
      simp only [hW, star_sum, star_eq_adjoint, adjoint_rankOne]
    simpa only [star_mul, hPsa, hWs] using congrArg star hPW
  have hLL : ∀ μ, star (lossJump o ℓ μ) * lossJump o ℓ μ = rankOne ℂ (ℓ μ) (ℓ μ) := fun μ => by
    rw [lossJump, star_eq_adjoint, adjoint_rankOne, mul_def, rankOne_comp_rankOne,
      inner_self_eq_norm_sq_to_K, ho]
    simp
  have hjump : ∀ μ, P * (lossJump o ℓ μ * X * star (lossJump o ℓ μ)) * P = 0 := fun μ => by
    have : P * lossJump o ℓ μ = 0 := by
      rw [lossJump, mul_def, comp_rankOne, hPo, map_zero, zero_apply]
    simp only [← mul_assoc, this, zero_mul]
  have hsum : ∑ μ, (lossJump o ℓ μ * X * star (lossJump o ℓ μ)
        - (1 / 2 : ℂ) • (star (lossJump o ℓ μ) * lossJump o ℓ μ * X
          + X * (star (lossJump o ℓ μ) * lossJump o ℓ μ)))
      = (∑ μ, lossJump o ℓ μ * X * star (lossJump o ℓ μ)) - (1 / 2 : ℂ) • (W * X + X * W) := by
    simp only [hLL, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← hW]
  have hj : P * (∑ μ, lossJump o ℓ μ * X * star (lossJump o ℓ μ)) * P = 0 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_eq_zero fun μ _ => hjump μ
  have h1 : P * (h * X) * P = h * (P * X * P) := by
    rw [← mul_assoc P h X, hPh]
    simp only [mul_assoc]
  have h2 : P * (X * h) * P = P * X * P * h := by
    simp only [mul_assoc, hPh]
  have h3 : P * (W * X) * P = W * (P * X * P) := by
    rw [← mul_assoc P W X, hPW]
    conv_lhs => rw [← hWP]
    simp only [mul_assoc]
  have h4 : P * (X * W) * P = P * X * P * W := by
    rw [mul_assoc P X P, mul_assoc P (X * P) W, mul_assoc X P W, hPW, mul_assoc P (X * W) P,
      mul_assoc X W P, hWP]
  rw [lindbladian_apply, hsum, star_lossHamiltonian hh, lossHamiltonian, ← hW]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub,
    hj, h1, h2, h3, h4, smul_smul]
  match_scalars <;> ring_nf
  all_goals
    rw [Complex.I_sq]
    ring

/-- `exp (-i t K)`, the evolution of the amplitudes of a particle that has not been lost. -/
noncomputable def nonHermitianPropagator (K : Op H) (t : ℝ) : Op H :=
  exp (t • (-Complex.I • K))

omit [FiniteDimensional ℂ H] in
/-- **A uniform loss factors out**: `K - iκ` evolves like `K`, damped with `e^{-κt}`. -/
theorem nonHermitianPropagator_sub_loss (K : Op H) (κ t : ℝ) :
    nonHermitianPropagator (K - (Complex.I * κ) • 1) t
      = Real.exp (-κ * t) • nonHermitianPropagator K t := by
  have e : t • (-Complex.I • (K - (Complex.I * κ) • 1))
      = t • (-Complex.I • K) + algebraMap ℝ (Op H) (-κ * t) := by
    have e2 : -Complex.I • (Complex.I * (κ : ℂ)) • (1 : Op H) = (κ : ℂ) • 1 := by
      rw [smul_smul, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    rw [smul_sub, e2, smul_sub, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
    module
  let : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [nonHermitianPropagator, nonHermitianPropagator, e,
    exp_add_of_commute (Algebra.commutes _ _).symm, ← algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ,
    ← Algebra.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

omit [FiniteDimensional ℂ H] in
theorem hasDerivAt_nonHermitianPropagator_mul (K X : Op H) (t : ℝ) :
    HasDerivAt (fun s => nonHermitianPropagator K s * X * star (nonHermitianPropagator K s))
      (-Complex.I • (K * (nonHermitianPropagator K t * X * star (nonHermitianPropagator K t))
        - nonHermitianPropagator K t * X * star (nonHermitianPropagator K t) * star K)) t := by
  have h1 : HasDerivAt (nonHermitianPropagator K)
      (-Complex.I • K * nonHermitianPropagator K t) t :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-Complex.I • K) t
  refine ((h1.mul_const X).mul h1.star).congr_deriv ?_
  rw [star_mul, star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  simp only [smul_mul_assoc, mul_smul_comm, smul_sub, neg_smul, neg_mul, mul_assoc,
    sub_neg_eq_add]

/-- **The block of the particle at the time `t`** is `exp (-i t K) (P ρ P) exp (-i t K)†`: the
master equation of the lossy system is solved on the states of the particle by the non-Hermitian
Hamiltonian `K`. -/
theorem siteProjection_lindbladEvolution {h : Op H} (hh : IsSelfAdjoint h) {o : H}
    (ho : ‖o‖ = 1) (hho : h o = 0) {ℓ : ι → H} (hℓ : ∀ μ, ⟪o, ℓ μ⟫_ℂ = 0)
    (ρ : DensityOperator H) (t : ℝ≥0) :
    siteProjection o * (lindbladEvolution h hh (lossJump o ℓ) t ρ).op * siteProjection o
      = nonHermitianPropagator (lossHamiltonian h ℓ) t
        * (siteProjection o * ρ.op * siteProjection o)
        * star (nonHermitianPropagator (lossHamiltonian h ℓ) t) := by
  set P := siteProjection o with hP
  set K := lossHamiltonian h ℓ with hK
  set f := lindbladEvolution h hh (lossJump o ℓ) with hf
  -- the linear equation of the block
  set A : Op H →L[ℝ] Op H := (toCLM
    { toFun := fun Y => -Complex.I • (K * Y - Y * star K)
      map_add' := fun Y Z => by
        rw [mul_add, add_mul, add_sub_add_comm, smul_add]
      map_smul' := fun c Y => by
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm, RingHom.id_apply] }
    ).restrictScalars ℝ with hA
  have hAapp : ∀ Y : Op H, A Y = -Complex.I • (K * Y - Y * star K) := fun _ => rfl
  have hgen := isGenerator_lindbladEvolution hh (lossJump o ℓ)
  have h1 : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun u : ℝ => P * (f u.toNNReal ρ).op * P)
      (A (P * (f s.toNNReal ρ).op * P)) (Ici 0) s := fun s hs => by
    refine (((hgen.hasDerivWithinAt ρ hs).const_mul P).mul_const P).congr_deriv ?_
    rw [hAapp]
    exact siteProjection_lindbladian hh ho hho hℓ _
  have h2 : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt
      (fun u : ℝ => nonHermitianPropagator K u * (P * ρ.op * P)
        * star (nonHermitianPropagator K u))
      (A (nonHermitianPropagator K s * (P * ρ.op * P) * star (nonHermitianPropagator K s)))
      (Ici 0) s := fun s _ =>
    (hasDerivAt_nonHermitianPropagator_mul K _ s).hasDerivWithinAt
  have e1 : P * (f (t : ℝ).toNNReal ρ).op * P
      = exp ((t : ℝ) • A) (P * (f (0 : ℝ).toNNReal ρ).op * P) :=
    eq_exp_smul_of_hasDerivWithinAt A h1 t.2
  have e2 : nonHermitianPropagator K t * (P * ρ.op * P) * star (nonHermitianPropagator K t)
      = exp ((t : ℝ) • A) (nonHermitianPropagator K 0 * (P * ρ.op * P)
        * star (nonHermitianPropagator K 0)) :=
    eq_exp_smul_of_hasDerivWithinAt A h2 t.2
  have h0 : (f (0 : ℝ).toNNReal ρ).op = ρ.op := by
    rw [hgen, Real.toNNReal_zero, NNReal.coe_zero, expMap_zero]
  have h0' : nonHermitianPropagator K 0 = 1 := by
    let : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ _
    rw [nonHermitianPropagator, zero_smul, exp_zero]
  rw [Real.toNNReal_coe, h0] at e1
  rw [h0', one_mul, star_one, mul_one] at e2
  exact e1.trans e2.symm

omit [FiniteDimensional ℂ H] in
/-- **The norm decreases by the loss**: for a solution of `i ψ' = K ψ`,
`d‖ψ‖²/dt = -∑ μ, |⟨ℓ μ, ψ⟩|²`. -/
theorem hasDerivAt_norm_sq_of_lossEquation {h : Op H} (hh : IsSelfAdjoint h) (ℓ : ι → H)
    {ψ : ℝ → H} {t : ℝ}
    (hψ : HasDerivAt ψ (-Complex.I • lossHamiltonian h ℓ (ψ t)) t) :
    HasDerivAt (fun s => ‖ψ s‖ ^ 2) (-∑ μ, ‖⟪ℓ μ, ψ t⟫_ℂ‖ ^ 2) t := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  refine hψ.norm_sq.congr_deriv ?_
  change 2 * RCLike.re ⟪ψ t, -Complex.I • lossHamiltonian h ℓ (ψ t)⟫_ℂ = _
  have him : (⟪ψ t, h (ψ t)⟫_ℂ).im = 0 :=
    (show IsSelfAdjoint h from hh).isSymmetric.im_inner_self_apply (ψ t)
  have hW : ⟪ψ t, (∑ μ, rankOne ℂ (ℓ μ) (ℓ μ)) (ψ t)⟫_ℂ
      = ((∑ μ, ‖⟪ℓ μ, ψ t⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [_root_.sum_apply, inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [rankOne_apply, inner_smul_right, ← inner_conj_symm (ψ t), Complex.mul_conj']
    push_cast
    rfl
  rw [lossHamiltonian, _root_.sub_apply, _root_.smul_apply, inner_smul_right, inner_sub_right,
    inner_smul_right, hW]
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, him]
  ring

omit [FiniteDimensional ℂ H] in
/-- **All eigenvalues of `K` lie in the closed lower half-plane.** -/
theorem im_le_zero_of_lossHamiltonian {h : Op H} (hh : IsSelfAdjoint h) (ℓ : ι → H) {ψ : H}
    (hψ : ψ ≠ 0) {E : ℂ} (hE : lossHamiltonian h ℓ ψ = E • ψ) : E.im ≤ 0 := by
  have him : (⟪ψ, h ψ⟫_ℂ).im = 0 :=
    (show IsSelfAdjoint h from hh).isSymmetric.im_inner_self_apply ψ
  have hW : ⟪ψ, (∑ μ, rankOne ℂ (ℓ μ) (ℓ μ)) ψ⟫_ℂ
      = ((∑ μ, ‖⟪ℓ μ, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [_root_.sum_apply, inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [rankOne_apply, inner_smul_right, ← inner_conj_symm ψ, Complex.mul_conj']
    push_cast
    rfl
  have h1 := congrArg (fun x => (⟪ψ, x⟫_ℂ).im) hE
  simp only [lossHamiltonian, _root_.sub_apply, _root_.smul_apply, inner_sub_right,
    inner_smul_right, hW, inner_self_eq_norm_sq_to_K] at h1
  have h2 : -(∑ μ, ‖⟪ℓ μ, ψ⟫_ℂ‖ ^ 2) / 2 = E.im * ‖ψ‖ ^ 2 := by
    have e : ((‖ψ‖ : ℂ)) ^ 2 = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [show (RCLike.ofReal ‖ψ‖ : ℂ) = (‖ψ‖ : ℂ) from rfl, e] at h1
    simp only [Complex.sub_im, Complex.mul_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      him] at h1
    linear_combination h1
  have h3 : 0 ≤ ∑ μ, ‖⟪ℓ μ, ψ⟫_ℂ‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : 0 < ‖ψ‖ ^ 2 := by
    have := norm_pos_iff.mpr hψ
    positivity
  exact nonpos_of_mul_nonpos_left (by linarith) h4

/-! ### Loss on the bonds of a ring -/

section Ring

variable (n : ℕ) [NeZero n]

/-- The states of one particle on a ring of `n` sites, and the empty state `none`. -/
abbrev RingSpace := EuclideanSpace ℂ (Option (ZMod n))

/-- The empty state. -/
noncomputable def emptyState : RingSpace n := EuclideanSpace.single none 1

/-- The symmetric hopping `t` between neighbouring sites of the ring. It does not act on the empty
state. -/
noncomputable def ringHopping (t : ℝ) : Op (RingSpace n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun x =>
        x.elim 0 fun j => (t : ℂ) * (v (some (j - 1)) + v (some (j + 1)))
      map_add' := fun u v => by
        ext x
        cases x <;> simp [mul_add, add_add_add_comm]
      map_smul' := fun c v => by
        ext x
        cases x <;> simp [mul_add, mul_left_comm] }

theorem ringHopping_apply_some (t : ℝ) (v : RingSpace n) (j : ZMod n) :
    ringHopping n t v (some j) = (t : ℂ) * (v (some (j - 1)) + v (some (j + 1))) := rfl

theorem ringHopping_apply_none (t : ℝ) (v : RingSpace n) : ringHopping n t v none = 0 := rfl

/-- The loss vector `√γ (e_j + i e_{j+1})` of the bond from the site `j` to the site `j + 1`. -/
noncomputable def bondLoss (γ : ℝ) (j : ZMod n) : RingSpace n :=
  (√γ : ℂ) • (EuclideanSpace.single (some j) 1
    + Complex.I • EuclideanSpace.single (some (j + 1)) 1)

theorem isSelfAdjoint_ringHopping (t : ℝ) : IsSelfAdjoint (ringHopping n t) := by
  refine isSelfAdjoint_iff_isSymmetric.mpr fun u v => ?_
  simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, Fintype.sum_option, RCLike.inner_apply,
    ringHopping_apply_none, ringHopping_apply_some, map_zero, mul_zero, zero_mul, zero_add,
    map_mul, map_add, Complex.conj_ofReal, mul_add, add_mul, Finset.sum_add_distrib]
  rw [add_comm]
  refine congr_arg₂ (· + ·) ?_ ?_
  · refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun j => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    ring
  · refine Fintype.sum_equiv (Equiv.subRight 1) _ _ fun j => ?_
    simp only [Equiv.subRight_apply, sub_add_cancel]
    ring

theorem ringHopping_emptyState (t : ℝ) : ringHopping n t (emptyState n) = 0 := by
  ext x
  cases x
  · rfl
  · simp [ringHopping_apply_some, emptyState]

theorem norm_emptyState : ‖emptyState n‖ = 1 := by simp [emptyState]

theorem inner_emptyState_bondLoss (γ : ℝ) (j : ZMod n) :
    ⟪emptyState n, bondLoss n γ j⟫_ℂ = 0 := by
  simp [emptyState, bondLoss, EuclideanSpace.inner_single_left]

theorem inner_bondLoss (γ : ℝ) (j : ZMod n) (v : RingSpace n) :
    ⟪bondLoss n γ j, v⟫_ℂ = (√γ : ℂ) * (v (some j) - Complex.I * v (some (j + 1))) := by
  rw [bondLoss, inner_smul_left, inner_add_left, inner_smul_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul, sub_eq_add_neg]

/-- **Loss on the bonds makes the hopping asymmetric**: with the symmetric hopping `t` and the
loss vectors `√γ (e_j + i e_{j+1})`, the effective Hamiltonian hops with `t + γ/2` from `j - 1` to
`j` and with `t - γ/2` from `j + 1` to `j`, and every amplitude is damped at the rate `γ`. -/
theorem lossHamiltonian_bondLoss (t : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (v : RingSpace n) (j : ZMod n) :
    lossHamiltonian (ringHopping n t) (bondLoss n γ) v (some j)
      = ((t + γ / 2 : ℝ) : ℂ) * v (some (j - 1)) + ((t - γ / 2 : ℝ) : ℂ) * v (some (j + 1))
        - Complex.I * γ * v (some j) := by
  have hs : (√γ : ℂ) * (√γ : ℂ) = γ := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ]
  have hW : (∑ k, rankOne ℂ (bondLoss n γ k) (bondLoss n γ k)) v (some j)
      = γ * (2 * v (some j) - Complex.I * v (some (j + 1)) + Complex.I * v (some (j - 1))) := by
    have hk : ∀ k, (rankOne ℂ (bondLoss n γ k) (bondLoss n γ k)) v (some j)
        = (if k = j then (γ : ℂ) * (v (some j) - Complex.I * v (some (j + 1))) else 0)
          + if k = j - 1 then (γ : ℂ) * (v (some j) + Complex.I * v (some (j - 1))) else 0 := by
      intro k
      have hb : bondLoss n γ k (some j)
          = (√γ : ℂ) * ((if k = j then 1 else 0) + if k = j - 1 then Complex.I else 0) := by
        have e1 : (j = k) = (k = j) := propext eq_comm
        have e2 : (j = k + 1) = (k = j - 1) := propext (by rw [eq_sub_iff_add_eq, eq_comm])
        simp only [bondLoss, PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply,
          Option.some_inj, e1, e2, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [rankOne_apply, PiLp.smul_apply, inner_bondLoss, hb, smul_eq_mul]
      have h1 : k = j → (√γ : ℂ) * (v (some k) - Complex.I * v (some (k + 1))) * (√γ : ℂ)
          = (γ : ℂ) * (v (some j) - Complex.I * v (some (j + 1))) := fun h => by
        rw [h, mul_right_comm, hs]
      have h2 : k = j - 1 → (√γ : ℂ) * (v (some k) - Complex.I * v (some (k + 1))) * (√γ : ℂ)
          * Complex.I = (γ : ℂ) * (v (some j) + Complex.I * v (some (j - 1))) := fun h => by
        rw [h, sub_add_cancel, mul_right_comm (√γ : ℂ), hs]
        linear_combination (-(γ : ℂ) * v (some j)) * Complex.I_sq
      rw [← mul_assoc, mul_add]
      refine congr_arg₂ (· + ·) ?_ ?_
      · split_ifs with h
        · rw [mul_one, h1 h]
        · rw [mul_zero]
      · split_ifs with h
        · exact h2 h
        · rw [mul_zero]
    rw [_root_.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [hk, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [lossHamiltonian, _root_.sub_apply, _root_.smul_apply, PiLp.sub_apply, PiLp.smul_apply, hW,
    ringHopping_apply_some, smul_eq_mul]
  push_cast
  linear_combination (γ : ℂ) / 2 * (v (some (j + 1)) - v (some (j - 1))) * Complex.I_sq

end Ring

end PhysicsMath.CondensedMatter.NonHermitian

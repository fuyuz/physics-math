module

public import Mathlib.Algebra.Order.Chebyshev
public import PhysicsMath.CondensedMatter.QuantumSpins.Basic
public import PhysicsMath.QuantumMechanics.Metrology.Probes

/-!
# `N` spins one half: the shot noise limit, the Heisenberg limit and spin squeezing

The collective spin `J_a = ∑ S_a` of `N` spins one half generates rotations. Every state has
`F ≤ N²` for `J_z`, every separable one `F ≤ N`. The entangled state `(|↑…↑⟩ + |↓…↓⟩)/√2` has
`F = N²`, the product of the states `(|↑⟩ + |↓⟩)/√2` has `F = N`. The squeezing parameter
`ξ² = N Var J_z/(⟨J_x⟩² + ⟨J_y⟩²)` of Wineland and others is at least one for every separable state
(Sørensen and others), and by measuring `J_z` a rotation about `y` is found with the error `ξ/√N`.

## Physical assumptions
Those of `Metrology/QuantumFisher`; the phase is encoded by the rotation `e^{-iθJ}` of all spins,
which do not interact while it is encoded.

## Main definitions
- `collectiveSpin N a`: `J_a`, the total spin of `CondensedMatter/QuantumSpins`
- `ghzProbes N`, `plusProbes N`
- `spinSqueezing ρ`: `ξ²`

## Main results
- `IsSeparable.quantumFisher_spin_le`, `quantumFisher_spin_le_sq`,
  `not_isSeparable_of_quantumFisher_gt`
- `quantumFisher_ghzProbes`, `quantumFisher_plusProbes`
- `IsSeparable.one_le_spinSqueezing`
- `div_spinSqueezing_le_quantumFisher`, `hasDerivAt_expectation_rotatedSpin`

## References
- D. J. Wineland, J. J. Bollinger, W. M. Itano, F. L. Moore, D. J. Heinzen, *Spin squeezing and
  reduced quantum noise in spectroscopy*, Phys. Rev. A 46, R6797 (1992)
- A. Sørensen, L.-M. Duan, J. I. Cirac, P. Zoller, *Many-particle entanglement with
  Bose–Einstein condensates*, Nature 409, 63 (2001)
- L. Pezzé, A. Smerzi, *Entanglement, Nonlinear Dynamics, and the Heisenberg Limit*,
  Phys. Rev. Lett. 102, 100401 (2009)
-/

@[expose] public section

open Finset Matrix InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace PhysicsMath.QuantumMechanics.Metrology

open Foundations Mathematics ManyBody MixedStates MixedStates.DensityOperator Channels
  CondensedMatter.QuantumSpins

/-- The component `a = 0, 1, 2` of one spin one half. -/
noncomputable def spinHalf (a : Fin 3) : Observable (EuclideanSpace ℂ (Fin 2)) :=
  ⟨toEuclideanCLM (𝕜 := ℂ) (spinMatrix 1 a),
    (show IsSelfAdjoint (spinMatrix 1 a) from isHermitian_spinMatrix 1 a).map
      (toEuclideanCLM (𝕜 := ℂ))⟩

/-- The Hilbert space of `N` spins one half. -/
abbrev SpinProbes (N : ℕ) := ProbeSpace fun _ : Fin N => Fin 2

/-- The component `J_a` of the collective spin. -/
noncomputable def collectiveSpin (N : ℕ) (a : Fin 3) : Observable (SpinProbes N) :=
  generator fun _ => spinHalf a

/-- `J_a` is the total spin of the spins on the sites. -/
theorem coe_collectiveSpin (N : ℕ) (a : Fin 3) :
    (collectiveSpin N a : Op (SpinProbes N))
      = toEuclideanCLM (𝕜 := ℂ) (totalSpin 1 univ a : SpinOp (Fin N) 1) := by
  rw [collectiveSpin, coe_generator, totalSpin, map_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [siteOp, spinHalf, spin]

/-! ### One spin -/

/-- The components of a spin one half have the norm one half. -/
theorem norm_spinHalf_apply (a : Fin 3) (v : EuclideanSpace ℂ (Fin 2)) :
    ‖(spinHalf a : Op (EuclideanSpace ℂ (Fin 2))) v‖ = 1 / 2 * ‖v‖ := by
  set S : Op (EuclideanSpace ℂ (Fin 2)) := (spinHalf a : Op (EuclideanSpace ℂ (Fin 2))) with hS
  have hsq : S * S = ((1 / 4 : ℝ) : ℂ) • 1 := by
    have h : spinMatrix 1 a * spinMatrix 1 a = ((1 / 4 : ℝ) : ℂ) • 1 := by
      rw [spinMatrix_one_eq_pauli, smul_mul_smul_comm, pauliSigma_mul_self]
      norm_num
    change toEuclideanCLM (𝕜 := ℂ) (spinMatrix 1 a) * toEuclideanCLM (𝕜 := ℂ) (spinMatrix 1 a) = _
    rw [← map_mul, h, map_smul, map_one]
  have hsymm : ⟪S v, S v⟫_ℂ = ⟪v, (S * S) v⟫_ℂ := (spinHalf a).2.isSymmetric _ _
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hsymm, hsq, _root_.smul_apply, one_apply_eq_self,
    inner_smul_right, mul_pow, norm_sq_eq_re_inner (𝕜 := ℂ) v]
  norm_num

private theorem spinHalf_bound (a : Fin 3) (v : EuclideanSpace ℂ (Fin 2)) :
    ‖(spinHalf a : Op (EuclideanSpace ℂ (Fin 2))) v - ((0 : ℝ) : ℂ) • v‖ ≤ 1 / 2 * ‖v‖ := by
  rw [Complex.ofReal_zero, zero_smul, sub_zero, norm_spinHalf_apply]

/-- The components of `S_a v`. -/
theorem spinHalf_apply_zero (a : Fin 3) (v : EuclideanSpace ℂ (Fin 2)) :
    (spinHalf a : Op (EuclideanSpace ℂ (Fin 2))) v 0
      = 2⁻¹ * (pauliSigma a 0 0 * v 0 + pauliSigma a 0 1 * v 1)
    ∧ (spinHalf a : Op (EuclideanSpace ℂ (Fin 2))) v 1
      = 2⁻¹ * (pauliSigma a 1 0 * v 0 + pauliSigma a 1 1 * v 1) := by
  have h : ∀ i, (spinHalf a : Op (EuclideanSpace ℂ (Fin 2))) v i
      = (spinMatrix 1 a *ᵥ WithLp.ofLp v) i := fun i =>
    congrFun (ofLp_toEuclideanCLM (spinMatrix 1 a) v) i
  constructor <;>
  · rw [h, spinMatrix_one_eq_pauli, smul_mulVec, Pi.smul_apply, smul_eq_mul]
    simp only [mulVec, dotProduct]
    rw [Fin.sum_univ_two]

/-- The Bloch vector of a pure state of one spin: `⟨S_x⟩² + ⟨S_y⟩² = Var S_z`. -/
theorem sq_add_sq_spinHalf_eq_variance (ψ : State (EuclideanSpace ℂ (Fin 2))) :
    Foundations.expectation (spinHalf 0 : Op (EuclideanSpace ℂ (Fin 2))) ψ.vec ^ 2
        + Foundations.expectation (spinHalf 1 : Op (EuclideanSpace ℂ (Fin 2))) ψ.vec ^ 2
      = variance (spinHalf 2 : Op (EuclideanSpace ℂ (Fin 2))) ψ.vec := by
  set a := ψ.vec 0 with ha
  set b := ψ.vec 1 with hb
  have hnorm : Complex.normSq a + Complex.normSq b = 1 := by
    have h := congrArg (fun x => x ^ 2) ψ.norm_vec
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow, ← Complex.normSq_eq_norm_sq]
      at h
    exact h
  have hinner : ∀ k, Foundations.expectation (spinHalf k : Op (EuclideanSpace ℂ (Fin 2))) ψ.vec
      = (2⁻¹ * (pauliSigma k 0 0 * a + pauliSigma k 0 1 * b) * conj a
        + 2⁻¹ * (pauliSigma k 1 0 * a + pauliSigma k 1 1 * b) * conj b).re := by
    intro k
    rw [Foundations.expectation, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      RCLike.inner_apply, (spinHalf_apply_zero k ψ.vec).1, (spinHalf_apply_zero k ψ.vec).2]
  have hz : Foundations.expectation (spinHalf 2 : Op (EuclideanSpace ℂ (Fin 2))) ψ.vec
      = (Complex.normSq a - Complex.normSq b) / 2 := by
    rw [hinner]
    simp [pauliSigma, Complex.normSq_apply]
    ring
  have hvar : variance (spinHalf 2 : Op (EuclideanSpace ℂ (Fin 2))) ψ.vec
      = 1 / 4 - ((Complex.normSq a - Complex.normSq b) / 2) ^ 2 := by
    have h := norm_sq_sub_smul_eq (spinHalf 2) ψ 0
    rw [Complex.ofReal_zero, zero_smul, sub_zero, sub_zero, norm_spinHalf_apply, ψ.norm_vec,
      hz] at h
    linear_combination -h
  rw [hvar, hinner, hinner]
  have hb2 : Complex.normSq b = 1 - Complex.normSq a := by linarith
  simp only [Complex.normSq_apply] at hb2 ⊢
  simp [pauliSigma]
  linear_combination ((a.re * a.re + a.im * a.im) + (b.re * b.re + b.im * b.im) + 1) / 4 * hb2

/-! ### The limits -/

variable {N : ℕ}

/-- **The shot noise limit**: separable states have `F ≤ N`. -/
theorem IsSeparable.quantumFisher_spin_le {ρ : DensityOperator (SpinProbes N)} (h : IsSeparable ρ)
    (a : Fin 3) :
    quantumFisher ρ (rotationDeriv ρ (collectiveSpin N a : Op (SpinProbes N))) ≤ N := by
  refine (h.quantumFisher_le (fun _ => spinHalf a) (c := fun _ => 0) (r := fun _ => 1 / 2)
    fun _ => spinHalf_bound a).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The Heisenberg limit**: every state of `N` spins has `F ≤ N²`. -/
theorem quantumFisher_spin_le_sq (ρ : DensityOperator (SpinProbes N)) (a : Fin 3) :
    quantumFisher ρ (rotationDeriv ρ (collectiveSpin N a : Op (SpinProbes N))) ≤ N ^ 2 := by
  refine (quantumFisher_le_sq_sum ρ (fun _ => spinHalf a) (c := fun _ => 0) (r := fun _ => 1 / 2)
    fun _ => spinHalf_bound a).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **A criterion of entanglement**: `F > N` is only possible for an entangled state. -/
theorem not_isSeparable_of_quantumFisher_gt {ρ : DensityOperator (SpinProbes N)} {a : Fin 3}
    (h : (N : ℝ) < quantumFisher ρ (rotationDeriv ρ (collectiveSpin N a : Op (SpinProbes N)))) :
    ¬ IsSeparable ρ :=
  fun hs => h.not_ge (hs.quantumFisher_spin_le a)

/-! ### The two states -/

/-- The basis state `↑` (`q = 0`) or `↓` (`q = 1`) of one spin. -/
noncomputable def spinKet (q : Fin 2) : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single q 1

/-- `S_z` on the basis states of one spin. -/
theorem spinHalf_two_spinKet (q : Fin 2) :
    (spinHalf 2 : Op (EuclideanSpace ℂ (Fin 2))) (spinKet q)
      = ((1 / 2 - (q : ℕ) : ℝ) : ℂ) • spinKet q := by
  refine PiLp.ext fun i => ?_
  change (toEuclideanCLM (𝕜 := ℂ) (spinMatrix 1 2) (spinKet q)) i = _
  rw [ofLp_toEuclideanCLM, spinMatrix_two, mulVec_diagonal]
  simp only [spinKet, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Nat.cast_one]
  split_ifs with h
  · rw [h]
  · simp

/-- A basis state of all spins is an eigenvector of `J_z`. -/
private theorem collectiveSpin_two_basis (s : Fin N → Fin 2) :
    (collectiveSpin N 2 : Op (SpinProbes N)) (prodVec fun i => spinKet (s i))
      = ((∑ i, (1 / 2 - (s i : ℕ) : ℝ) : ℝ) : ℂ) • prodVec (fun i => spinKet (s i)) := by
  rw [collectiveSpin, coe_generator, _root_.sum_apply, Complex.ofReal_sum, sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [siteOp_prodVec, spinHalf_two_spinKet, prodVec_update_smul]
  congr 2
  exact Function.update_eq_self i (fun i => spinKet (s i))

/-- The product of the basis states `s i` of the single spins is a basis state of all spins. -/
theorem prodVec_spinKet (s : Fin N → Fin 2) :
    prodVec (fun i => spinKet (s i)) = EuclideanSpace.single s 1 := by
  refine PiLp.ext fun t => ?_
  change ∏ i : Fin N, spinKet (s i) (t i) = EuclideanSpace.single s (1 : ℂ) t
  simp only [spinKet, PiLp.single_apply]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private theorem inner_basis (s t : Fin N → Fin 2) :
    ⟪prodVec fun i => spinKet (s i), prodVec fun i => spinKet (t i)⟫_ℂ
      = if s = t then 1 else 0 := by
  rw [prodVec_spinKet, prodVec_spinKet, EuclideanSpace.inner_single_left, map_one, one_mul,
    PiLp.single_apply]

/-- The vector `(|↑…↑⟩ + |↓…↓⟩)/√2`. -/
noncomputable def ghzProbesVec (N : ℕ) : SpinProbes N :=
  ((√2 : ℝ) : ℂ)⁻¹ • (prodVec (fun _ : Fin N => spinKet 0) + prodVec fun _ => spinKet 1)

/-- The vector is normalized for `N > 0`. -/
theorem norm_ghzProbesVec (hN : 0 < N) : ‖ghzProbesVec N‖ = 1 := by
  have hne : (fun _ : Fin N => (0 : Fin 2)) ≠ fun _ => 1 := fun h =>
    zero_ne_one (congrFun h ⟨0, hN⟩)
  have h : ‖prodVec (fun _ : Fin N => spinKet 0) + prodVec fun _ => spinKet 1‖ ^ 2 = 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_add_left, inner_add_right, inner_add_right,
      inner_basis, inner_basis, inner_basis, inner_basis, ite_eq_left rfl, ite_eq_left rfl,
      ite_eq_right hne, ite_eq_right hne.symm]
    norm_num
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [ghzProbesVec, norm_smul, mul_pow, h, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt zero_le_two, one_pow,
    inv_mul_cancel₀ two_ne_zero]

/-- The entangled state `(|↑…↑⟩ + |↓…↓⟩)/√2` of `N > 0` spins. -/
noncomputable def ghzProbes (N : ℕ) (hN : 0 < N) : State (SpinProbes N) :=
  ⟨ghzProbesVec N, norm_ghzProbesVec hN⟩

/-- **The state `(|↑…↑⟩ + |↓…↓⟩)/√2` reaches the Heisenberg limit**, `F = N²`. -/
theorem quantumFisher_ghzProbes (hN : 0 < N) :
    quantumFisher (ofState (ghzProbes N hN))
        (rotationDeriv (ofState (ghzProbes N hN)) (collectiveSpin N 2 : Op (SpinProbes N)))
      = N ^ 2 := by
  have hsum : ∀ q : Fin 2, ∑ _i : Fin N, (1 / 2 - (q : ℕ) : ℝ) = N * (1 / 2 - (q : ℕ)) :=
    fun q => by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hJ : (collectiveSpin N 2 : Op (SpinProbes N)) (ghzProbesVec N)
      = ((N / 2 : ℝ) : ℂ) • (((√2 : ℝ) : ℂ)⁻¹ • (prodVec (fun _ : Fin N => spinKet 0)
          - prodVec fun _ => spinKet 1)) := by
    rw [ghzProbesVec, map_smul, map_add, collectiveSpin_two_basis (fun _ => 0),
      collectiveSpin_two_basis (fun _ => 1), hsum, hsum]
    push_cast
    norm_num
    module
  have hne : (fun _ : Fin N => (0 : Fin 2)) ≠ fun _ => 1 := fun h =>
    zero_ne_one (congrFun h ⟨0, hN⟩)
  have hexp : Foundations.expectation (collectiveSpin N 2 : Op (SpinProbes N)) (ghzProbesVec N)
      = 0 := by
    rw [Foundations.expectation, hJ]
    simp only [ghzProbesVec, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
      inner_basis, ite_eq_right hne, ite_eq_right hne.symm, ite_true]
    simp
  have hsq : ‖(collectiveSpin N 2 : Op (SpinProbes N)) (ghzProbesVec N)‖ = N / 2 := by
    have h : ‖((√2 : ℝ) : ℂ)⁻¹ • (prodVec (fun _ : Fin N => spinKet 0)
        - prodVec fun _ => spinKet 1)‖ = 1 := by
      have h1 : ‖prodVec (fun _ : Fin N => spinKet 0) - prodVec fun _ => spinKet 1‖ ^ 2 = 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
          inner_basis, inner_basis, inner_basis, inner_basis, ite_eq_left rfl, ite_eq_left rfl,
          ite_eq_right hne, ite_eq_right hne.symm]
        norm_num
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [norm_smul, mul_pow, h1, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt zero_le_two, one_pow,
        inv_mul_cancel₀ two_ne_zero]
    rw [hJ, norm_smul, h, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [quantumFisher_ofState]
  change 4 * variance (collectiveSpin N 2 : Op (SpinProbes N)) (ghzProbesVec N) = _
  rw [variance, hexp, Complex.ofReal_zero, zero_smul, sub_zero, hsq]
  ring

/-- The vector `(|↑⟩ + a |↓⟩)/√2` with `|a| = 1` is normalized. -/
theorem norm_equatorial {a : ℂ} (ha : ‖a‖ = 1) :
    ‖((√2 : ℝ) : ℂ)⁻¹ • (spinKet 0 + a • spinKet 1)‖ = 1 := by
  have h : ‖spinKet 0 + a • spinKet 1‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [spinKet, ha]
    norm_num
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [norm_smul, mul_pow, h, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt zero_le_two, one_pow,
    inv_mul_cancel₀ two_ne_zero]

/-- The state `(|↑⟩ + a |↓⟩)/√2` of one spin with `|a| = 1`: its spin lies in the `x`-`y`
plane. -/
noncomputable def equatorialState (a : ℂ) (ha : ‖a‖ = 1) : State (EuclideanSpace ℂ (Fin 2)) :=
  ⟨((√2 : ℝ) : ℂ)⁻¹ • (spinKet 0 + a • spinKet 1), norm_equatorial ha⟩

/-- `⟨S_z⟩ = 0` in the states of the equator. -/
theorem expectation_spinHalf_two_equatorialState {a : ℂ} (ha : ‖a‖ = 1) :
    Foundations.expectation (spinHalf 2 : Op (EuclideanSpace ℂ (Fin 2)))
      (equatorialState a ha).vec = 0 := by
  have h : (spinHalf 2 : Op (EuclideanSpace ℂ (Fin 2))) (equatorialState a ha).vec
      = ((√2 : ℝ) : ℂ)⁻¹ • ((2⁻¹ : ℂ) • (spinKet 0 - a • spinKet 1)) := by
    change (spinHalf 2 : Op (EuclideanSpace ℂ (Fin 2)))
      (((√2 : ℝ) : ℂ)⁻¹ • (spinKet 0 + a • spinKet 1)) = _
    rw [map_smul, map_add, map_smul, spinHalf_two_spinKet, spinHalf_two_spinKet]
    congr 1
    norm_num
    module
  have h0 : ⟪spinKet 0 + a • spinKet 1, spinKet 0 - a • spinKet 1⟫_ℂ = 0 := by
    have ha' : a * conj a = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha, one_pow, Complex.ofReal_one]
    simp [PiLp.inner_apply, Fin.sum_univ_two, spinKet, ha']
  rw [Foundations.expectation, h]
  change (⟪((√2 : ℝ) : ℂ)⁻¹ • (spinKet 0 + a • spinKet 1), _⟫_ℂ).re = 0
  rw [inner_smul_left, inner_smul_right, inner_smul_right, h0, mul_zero, mul_zero, mul_zero,
    Complex.zero_re]

/-- `Var S_z = 1/4` in the states of the equator. -/
theorem variance_spinHalf_two_equatorialState {a : ℂ} (ha : ‖a‖ = 1) :
    variance (spinHalf 2 : Op (EuclideanSpace ℂ (Fin 2))) (equatorialState a ha).vec = 1 / 4 := by
  rw [variance, expectation_spinHalf_two_equatorialState, Complex.ofReal_zero, zero_smul,
    sub_zero, norm_spinHalf_apply, (equatorialState a ha).norm_vec]
  norm_num

/-- The state `(|↑⟩ + |↓⟩)/√2` of one spin. -/
noncomputable def plusState : State (EuclideanSpace ℂ (Fin 2)) := equatorialState 1 norm_one

/-- The product of the states `(|↑⟩ + |↓⟩)/√2` of `N` spins. -/
noncomputable def plusProbes (N : ℕ) : State (SpinProbes N) := prodState fun _ => plusState

/-- **The product state reaches only the shot noise limit**, `F = N`. -/
theorem quantumFisher_plusProbes :
    quantumFisher (ofState (plusProbes N))
        (rotationDeriv (ofState (plusProbes N)) (collectiveSpin N 2 : Op (SpinProbes N))) = N := by
  rw [plusProbes, quantumFisher_ofState, collectiveSpin,
    (variance_generator_prodState _ _).2, plusState,
    variance_spinHalf_two_equatorialState, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### Spin squeezing -/

/-- The **spin squeezing parameter** `ξ² = N Var J_z/(⟨J_x⟩² + ⟨J_y⟩²)`. It has its meaning if the
mean spin in the `x`–`y` plane does not vanish. -/
noncomputable def spinSqueezing (ρ : DensityOperator (SpinProbes N)) : ℝ :=
  N * stateVariance ρ (collectiveSpin N 2 : Op (SpinProbes N))
    / (ρ.expectation (collectiveSpin N 0 : Op (SpinProbes N)) ^ 2
      + ρ.expectation (collectiveSpin N 1 : Op (SpinProbes N)) ^ 2)

/-- For separable states `⟨J_x⟩² + ⟨J_y⟩² ≤ N Var J_z`. -/
theorem IsSeparable.sq_add_sq_le {ρ : DensityOperator (SpinProbes N)} (h : IsSeparable ρ) :
    ρ.expectation (collectiveSpin N 0 : Op (SpinProbes N)) ^ 2
        + ρ.expectation (collectiveSpin N 1 : Op (SpinProbes N)) ^ 2
      ≤ N * stateVariance ρ (collectiveSpin N 2 : Op (SpinProbes N)) := by
  obtain ⟨n, p, hp, hsum, φ, rfl⟩ := h
  set ρ := DensityOperator.mix p hp hsum fun k => ofState (prodState (φ k)) with hρ
  set x := fun a k => Foundations.expectation (collectiveSpin N a : Op (SpinProbes N))
    (prodState (φ k)).vec with hx
  set V := fun k => variance (collectiveSpin N 2 : Op (SpinProbes N)) (prodState (φ k)).vec with hV
  have hmean : ∀ a, ρ.expectation (collectiveSpin N a : Op (SpinProbes N)) = ∑ k, p k * x a k := by
    intro a
    rw [hρ, expectation_mix]
    exact sum_congr rfl fun k _ => by rw [expectation_ofState]
  have hsq : ∀ a, (∑ k, p k * x a k) ^ 2 ≤ ∑ k, p k * x a k ^ 2 := by
    intro a
    have h1 := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun k => p k * x a k)
      (f := p) (g := fun k => p k * x a k ^ 2) (fun k _ => hp k)
      (fun k _ => mul_nonneg (hp k) (sq_nonneg _)) fun k _ => le_of_eq (by ring)
    rwa [hsum, one_mul] at h1
  have hk : ∀ k, x 0 k ^ 2 + x 1 k ^ 2 ≤ N * V k := by
    intro k
    have h1 : ∀ a, x a k = ∑ i, Foundations.expectation
        (spinHalf a : Op (EuclideanSpace ℂ (Fin 2))) (φ k i).vec := fun a =>
      (variance_generator_prodState (fun _ => spinHalf a) (φ k)).1
    have h2 : V k = ∑ i, variance (spinHalf 2 : Op (EuclideanSpace ℂ (Fin 2))) (φ k i).vec :=
      (variance_generator_prodState (fun _ => spinHalf 2) (φ k)).2
    have h3 : ∀ f : Fin N → ℝ, (∑ i, f i) ^ 2 ≤ N * ∑ i, f i ^ 2 := fun f => by
      have := sq_sum_le_card_mul_sum_sq (s := univ) (f := f)
      rwa [card_univ, Fintype.card_fin] at this
    rw [h1, h1, h2]
    simp only [← sq_add_sq_spinHalf_eq_variance, sum_add_distrib, mul_add]
    exact add_le_add (h3 _) (h3 _)
  have hvar : ∑ k, p k * V k ≤ stateVariance ρ (collectiveSpin N 2 : Op (SpinProbes N)) := by
    set m := ρ.expectation (collectiveSpin N 2 : Op (SpinProbes N)) with hm
    have h1 : stateVariance ρ (collectiveSpin N 2 : Op (SpinProbes N))
        = ∑ k, p k * ‖(collectiveSpin N 2 : Op (SpinProbes N)) (prodState (φ k)).vec
          - (m : ℂ) • (prodState (φ k)).vec‖ ^ 2 := by
      rw [stateVariance, ← hm, hρ, expectation_mix]
      refine sum_congr rfl fun k _ => ?_
      have hsa : IsSelfAdjoint ((collectiveSpin N 2 : Op (SpinProbes N)) - (m : ℂ) • 1) :=
        (collectiveSpin N 2).2.sub (IsSelfAdjoint.smul (Complex.conj_ofReal m) (.one _))
      have h2 : ⟪((collectiveSpin N 2 : Op (SpinProbes N)) - (m : ℂ) • 1) (prodState (φ k)).vec,
          ((collectiveSpin N 2 : Op (SpinProbes N)) - (m : ℂ) • 1) (prodState (φ k)).vec⟫_ℂ
          = ⟪(prodState (φ k)).vec, (((collectiveSpin N 2 : Op (SpinProbes N)) - (m : ℂ) • 1)
            * ((collectiveSpin N 2 : Op (SpinProbes N)) - (m : ℂ) • 1)) (prodState (φ k)).vec⟫_ℂ :=
        hsa.isSymmetric _ _
      rw [expectation_ofState, Foundations.expectation, ← h2]
      exact congrArg _ (inner_self_eq_norm_sq (𝕜 := ℂ) _)
    rw [h1]
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hp k)
    rw [norm_sq_sub_smul_eq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [hmean, hmean]
  refine (add_le_add (hsq 0) (hsq 1)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg N))
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hk k) (hp k)

/-- **Separable states are not spin squeezed**: `ξ² ≥ 1`. -/
theorem IsSeparable.one_le_spinSqueezing {ρ : DensityOperator (SpinProbes N)} (h : IsSeparable ρ)
    (h0 : 0 < ρ.expectation (collectiveSpin N 0 : Op (SpinProbes N)) ^ 2
      + ρ.expectation (collectiveSpin N 1 : Op (SpinProbes N)) ^ 2) :
    1 ≤ spinSqueezing ρ := by
  rw [spinSqueezing, one_le_div h0]
  exact h.sq_add_sq_le

/-- `[J_z, J_y] = -i J_x`. -/
theorem collectiveSpin_commutator (N : ℕ) :
    (collectiveSpin N 2 : Op (SpinProbes N)) * (collectiveSpin N 1 : Op (SpinProbes N))
        - (collectiveSpin N 1 : Op (SpinProbes N)) * (collectiveSpin N 2 : Op (SpinProbes N))
      = (-Complex.I) • (collectiveSpin N 0 : Op (SpinProbes N)) := by
  have h := totalSpin_lie₁₂ (n := 1) (univ : Finset (Fin N))
  simp only [coe_collectiveSpin, ← map_mul, ← map_sub, ← map_smul]
  congr 1
  rw [neg_smul, ← h, neg_sub]

/-- The mean of `J_z` under the rotation `e^{-iθJ_y}` has at `θ = 0` the slope `-⟨J_x⟩`. So
measuring `J_z` finds the angle with the squared error `Var J_z/⟨J_x⟩² = ξ²/N` if `⟨J_y⟩ = 0`. -/
theorem hasDerivAt_expectation_rotatedSpin (ρ : DensityOperator (SpinProbes N)) :
    HasDerivAt
      (fun θ => (rotatedState ρ (collectiveSpin N 1) θ).expectation
        (collectiveSpin N 2 : Op (SpinProbes N)))
      (-ρ.expectation (collectiveSpin N 0 : Op (SpinProbes N))) 0 := by
  have h := (Complex.reCLM.comp ((traceCLM (H := SpinProbes N)).restrictScalars ℝ)).hasFDerivAt
    |>.comp_hasDerivAt 0 ((hasDerivAt_rotatedState ρ (collectiveSpin N 1) 0).mul_const
      (collectiveSpin N 2 : Op (SpinProbes N)))
  refine h.congr_deriv ?_
  change (tr (rotationDeriv (rotatedState ρ (collectiveSpin N 1) 0)
    (collectiveSpin N 1 : Op (SpinProbes N)) * (collectiveSpin N 2 : Op (SpinProbes N)))).re = _
  set Jy := (collectiveSpin N 1 : Op (SpinProbes N)) with hJy
  set Jz := (collectiveSpin N 2 : Op (SpinProbes N)) with hJz
  have h1 : tr (rotationDeriv ρ Jy * Jz) = -Complex.I * tr (ρ.op * (Jz * Jy - Jy * Jz)) := by
    have h2 : tr (Jy * ρ.op * Jz) = tr (ρ.op * (Jz * Jy)) := by
      rw [mul_assoc, tr_mul_comm, mul_assoc]
    have h3 : ∀ X Y : Op (SpinProbes N), tr (X - Y) = tr X - tr Y := fun X Y => by simp [tr]
    rw [rotationDeriv, smul_mul_assoc, tr_smul, sub_mul, mul_sub, h3, h3, h2, mul_assoc]
  rw [rotatedState_zero, h1, hJy, hJz, collectiveSpin_commutator, mul_smul_comm, tr_smul,
    ← mul_assoc, neg_mul_neg, Complex.I_mul_I, neg_one_mul, Complex.neg_re,
    DensityOperator.expectation]

/-- **Spin squeezing improves the precision**: if `⟨J_y⟩ = 0`, the quantum Fisher information of
the rotation about `y` is at least `N/ξ²`. -/
theorem div_spinSqueezing_le_quantumFisher (ρ : DensityOperator (SpinProbes N))
    (hy : ρ.expectation (collectiveSpin N 1 : Op (SpinProbes N)) = 0) :
    N / spinSqueezing ρ
      ≤ quantumFisher ρ (rotationDeriv ρ (collectiveSpin N 1 : Op (SpinProbes N))) := by
  set F := quantumFisher ρ (rotationDeriv ρ (collectiveSpin N 1 : Op (SpinProbes N))) with hF
  set x := ρ.expectation (collectiveSpin N 0 : Op (SpinProbes N)) with hx
  set V := stateVariance ρ (collectiveSpin N 2 : Op (SpinProbes N)) with hV
  have hF0 : 0 ≤ F := quantumFisher_nonneg _ _
  have hV0 : 0 ≤ V := by
    have h := (isTangent_rotationDeriv ρ (collectiveSpin N 2)).exists_isSLD
    refine ρ.expectation_nonneg ?_
    set m := ρ.expectation (collectiveSpin N 2 : Op (SpinProbes N)) with hm
    have hsa : IsSelfAdjoint ((collectiveSpin N 2 : Op (SpinProbes N)) - (m : ℂ) • 1) :=
      (collectiveSpin N 2).2.sub (IsSelfAdjoint.smul (Complex.conj_ofReal m) (.one _))
    have h1 := star_mul_self_nonneg ((collectiveSpin N 2 : Op (SpinProbes N)) - (m : ℂ) • 1)
    rwa [hsa.star_eq] at h1
  have hcomm : x ^ 2 ≤ V * F := by
    have h := norm_sq_tr_commutator_le ρ (collectiveSpin N 1) (collectiveSpin N 2)
    rw [collectiveSpin_commutator, mul_smul_comm, tr_smul, norm_mul, norm_neg, Complex.norm_I,
      one_mul, tr_mul_observable, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    exact h
  rcases eq_or_ne (N : ℝ) 0 with hN | hN
  · rw [hN, zero_div]
    exact hF0
  have hsq : spinSqueezing ρ = N * V / x ^ 2 := by
    rw [spinSqueezing, hy, ← hx, ← hV, zero_pow two_ne_zero, add_zero]
  rw [hsq, div_div_eq_mul_div, mul_div_mul_left _ _ hN]
  rcases hV0.eq_or_lt with h | h
  · rw [← h, div_zero]
    exact hF0
  · rwa [div_le_iff₀' h]

end PhysicsMath.QuantumMechanics.Metrology

module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.MuonDecay
public import PhysicsMath.ParticlePhysics.DiracEquation.Covariance

/-!
# The spin states of a massive particle at rest

The spin of a particle at rest along the unit vector `n` is described by `s = (0, n)`: the spinor
with `p̸ u = M u` and `γ⁵ s̸ u = u`: on such a `u` the matrix `γ⁵ s̸` is `Σ·n`, twice the generator
of the rotations of spinors about `n`. Its density matrix is `u ū = ½ (p̸ + M)(1 + γ⁵ s̸)`.

## Physical assumptions
The free Dirac equation.

## Main definitions
- `spinVector n`, `diracSpin γ n`: `Σ·n`

## Main results
- `gamma5_slash_spinVector_mulVec`: **`γ⁵ s̸ u = (Σ·n) u`** at rest
- `hasDerivAt_rotationSpinor`: `-(i/2) Σ^i` generates the rotation of spinors about the axis `i`
- `exists_polarizedSpinor`: the two spin states
- `vecMulVec_polarizedSpinor`: **`u ū = ½ (p̸ + M)(1 + γ⁵ s̸)`**

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation
open scoped ComplexConjugate ComplexOrder RealInnerProductSpace

variable {m : Type*} [Fintype m] [DecidableEq m] {γ : Fin 4 → Matrix m m ℂ} {M : ℝ}
  {n : Momentum} {u : m → ℂ}

/-- The spin four-vector `s = (0, n)` of a particle at rest. -/
def spinVector (n : Momentum) : FourVector := ![0, n 0, n 1, n 2]

theorem minkowski_spinVector_self (n : Momentum) :
    minkowski (spinVector n) (spinVector n) = -‖n‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, minkowski_apply]
  simp only [spinVector, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem minkowski_spinVector (m' : ℝ) (n p : Momentum) :
    minkowski (spinVector n) (fourMomentum m' p) = -⟪n, p⟫ := by
  rw [minkowski_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [spinVector, fourMomentum, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, RCLike.inner_apply, conj_trivial]
  ring

theorem minkowski_rest_spinVector (M : ℝ) (n : Momentum) :
    minkowski (fourMomentum M 0) (spinVector n) = 0 := by
  rw [minkowski_comm, minkowski_spinVector, inner_zero_right, neg_zero]

/-! ### The spin as the generator of rotations -/

/-- `Σ·n`, with `Σ¹ = i γ²γ³`, `Σ² = i γ³γ¹`, `Σ³ = i γ¹γ²`. -/
def diracSpin (γ : Fin 4 → Matrix m m ℂ) (n : Momentum) : Matrix m m ℂ :=
  I • ((n 0 : ℂ) • (γ 2 * γ 3) + (n 1 : ℂ) • (γ 3 * γ 1) + (n 2 : ℂ) • (γ 1 * γ 2))

/-- **The generators**: the rotation of spinors by `θ` about the first, second or third axis
(`rotationSpinor1`, `2`, `3`) has at `θ = 0` the derivative `-(i/2) Σ^i`. So `Σ^i/2` is the
component of the spin, with the sign for which a rotation is `1 - i θ J`. -/
theorem hasDerivAt_rotationSpinor (γ : Fin 4 → Matrix m m ℂ) (v : m → ℂ) :
    HasDerivAt (fun θ => rotationSpinor1 γ θ *ᵥ v)
        ((-(I / 2)) • (diracSpin γ (EuclideanSpace.single 0 1) *ᵥ v)) 0
      ∧ HasDerivAt (fun θ => rotationSpinor2 γ θ *ᵥ v)
        ((-(I / 2)) • (diracSpin γ (EuclideanSpace.single 1 1) *ᵥ v)) 0
      ∧ HasDerivAt (fun θ => rotationSpinor3 γ θ *ᵥ v)
        ((-(I / 2)) • (diracSpin γ (EuclideanSpace.single 2 1) *ᵥ v)) 0 := by
  have key : ∀ X : Matrix m m ℂ, HasDerivAt
      (fun θ : ℝ => ((Real.cos (θ / 2) : ℂ) • (1 : Matrix m m ℂ)
        + (Real.sin (θ / 2) : ℂ) • X) *ᵥ v) ((-(I / 2)) • ((I • X) *ᵥ v)) 0 := by
    intro X
    have hhalf : HasDerivAt (fun θ : ℝ => θ / 2) (1 / 2) 0 := (hasDerivAt_id' 0).div_const 2
    have hc := (hhalf.cos.ofReal_comp).smul_const v
    have hs := (hhalf.sin.ofReal_comp).smul_const (X *ᵥ v)
    have e : (fun θ : ℝ => ((Real.cos (θ / 2) : ℂ) • (1 : Matrix m m ℂ)
          + (Real.sin (θ / 2) : ℂ) • X) *ᵥ v)
        = fun θ : ℝ => (Real.cos (θ / 2) : ℂ) • v + (Real.sin (θ / 2) : ℂ) • (X *ᵥ v) := by
      funext θ
      rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
    rw [e]
    refine (hc.fun_add hs).congr_deriv ?_
    have hI : -(I / 2) * I = 1 / 2 := by
      linear_combination (-(1 / 2) : ℂ) * I_sq
    rw [smul_mulVec, smul_smul, hI, zero_div, Real.sin_zero, Real.cos_zero]
    simp
  have h1 : diracSpin γ (EuclideanSpace.single 0 1) = I • (γ 2 * γ 3) := by
    simp [diracSpin]
  have h2 : diracSpin γ (EuclideanSpace.single 1 1) = I • (γ 3 * γ 1) := by
    simp [diracSpin]
  have h3 : diracSpin γ (EuclideanSpace.single 2 1) = I • (γ 1 * γ 2) := by
    simp [diracSpin]
  rw [h1, h2, h3]
  exact ⟨key _, key _, key _⟩

/-- **`γ⁵ s̸` is the spin along `n`**: on every solution `u` of `(p̸ - M) u = 0` for a particle at
rest, `(γ⁵ s̸) u = (Σ·n) u`. -/
theorem gamma5_slash_spinVector_mulVec (h : IsClifford γ) (hM : 0 < M) (n : Momentum)
    (hu : slash γ (fourMomentum M 0) *ᵥ u = (M : ℂ) • u) :
    (gamma5 γ * slash γ (spinVector n)) *ᵥ u = diracSpin γ n *ᵥ u := by
  have h0 : particleEnergy M 0 = M := by
    rw [particleEnergy, norm_zero, shellEnergy, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq hM.le]
  have hγ0 : slash γ (fourMomentum M 0) = (M : ℂ) • γ 0 := by
    simp [slash, Fin.sum_univ_four, fourMomentum, h0, metricSign]
  have hslash : slash γ (spinVector n)
      = -((n 0 : ℂ) • γ 1 + (n 1 : ℂ) • γ 2 + (n 2 : ℂ) • γ 3) := by
    simp [slash, Fin.sum_univ_four, spinVector, metricSign]
    module
  have hu0 : γ 0 *ᵥ u = u := by
    rw [hγ0, smul_mulVec] at hu
    exact smul_right_injective _ (ofReal_ne_zero.2 hM.ne') hu
  -- the gamma matrices anticommute, and the spatial ones have the square `-1`
  have anti : ∀ μ ν : Fin 4, μ ≠ ν → γ μ * γ ν = -(γ ν * γ μ) := fun μ ν hμν => by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [h.anticomm, ite_eq_right hμν, mul_zero, ofReal_zero, zero_smul]
  have anti' : ∀ μ ν : Fin 4, μ ≠ ν → ∀ X : Matrix m m ℂ,
      γ μ * (γ ν * X) = -(γ ν * (γ μ * X)) := fun μ ν hμν X => by
    rw [← Matrix.mul_assoc, anti μ ν hμν, Matrix.neg_mul, Matrix.mul_assoc]
  have sq : ∀ μ : Fin 4, μ ≠ 0 → γ μ * γ μ = -1 := fun μ hμ => by
    rw [h.mul_self]
    fin_cases μ <;> simp [metricSign] at hμ ⊢
  have sq' : ∀ μ : Fin 4, μ ≠ 0 → ∀ X : Matrix m m ℂ, γ μ * (γ μ * X) = -X := fun μ hμ X => by
    rw [← Matrix.mul_assoc, sq μ hμ, Matrix.neg_mul, Matrix.one_mul]
  have k1 : gamma5 γ * γ 1 = -(I • (γ 2 * γ 3 * γ 0)) := by
    have e : γ 0 * γ 1 * γ 2 * γ 3 * γ 1 = -(γ 2 * γ 3 * γ 0) := by
      simp only [Matrix.mul_assoc]
      rw [anti 3 1 (by decide)]
      simp only [Matrix.mul_neg]
      rw [anti' 2 1 (by decide)]
      simp only [Matrix.mul_neg, neg_neg]
      rw [sq' 1 (by decide)]
      simp only [Matrix.mul_neg]
      rw [anti' 0 2 (by decide), anti 0 3 (by decide)]
      simp only [Matrix.mul_neg, neg_neg]
    rw [gamma5, Matrix.smul_mul, e, smul_neg]
  have k2 : gamma5 γ * γ 2 = -(I • (γ 3 * γ 1 * γ 0)) := by
    have e : γ 0 * γ 1 * γ 2 * γ 3 * γ 2 = -(γ 3 * γ 1 * γ 0) := by
      simp only [Matrix.mul_assoc]
      rw [anti 3 2 (by decide)]
      simp only [Matrix.mul_neg]
      rw [sq' 2 (by decide)]
      simp only [Matrix.mul_neg, neg_neg]
      rw [anti 1 3 (by decide)]
      simp only [Matrix.mul_neg]
      rw [anti' 0 3 (by decide), anti 0 1 (by decide)]
      simp only [Matrix.mul_neg, neg_neg]
    rw [gamma5, Matrix.smul_mul, e, smul_neg]
  have k3 : gamma5 γ * γ 3 = -(I • (γ 1 * γ 2 * γ 0)) := by
    have e : γ 0 * γ 1 * γ 2 * γ 3 * γ 3 = -(γ 1 * γ 2 * γ 0) := by
      simp only [Matrix.mul_assoc]
      rw [sq 3 (by decide)]
      simp only [Matrix.mul_neg, Matrix.mul_one]
      rw [anti' 0 1 (by decide), anti 0 2 (by decide)]
      simp only [Matrix.mul_neg, neg_neg]
    rw [gamma5, Matrix.smul_mul, e, smul_neg]
  have hrest : ∀ X : Matrix m m ℂ, (I • (X * γ 0)) *ᵥ u = (I • X) *ᵥ u := fun X => by
    rw [smul_mulVec, smul_mulVec, ← mulVec_mulVec, hu0]
  have j : ∀ (a : ℂ) (μ : Fin 4) (X : Matrix m m ℂ), gamma5 γ * γ μ = -(I • (X * γ 0)) →
      (gamma5 γ * (a • γ μ)) *ᵥ u = -((a • (I • X)) *ᵥ u) := fun a μ X hX => by
    rw [Matrix.mul_smul, hX, smul_mulVec, neg_mulVec, hrest, smul_neg, ← smul_mulVec]
  rw [hslash, Matrix.mul_neg, neg_mulVec, Matrix.mul_add, Matrix.mul_add, add_mulVec,
    add_mulVec, j _ 1 _ k1, j _ 2 _ k2, j _ 3 _ k3, diracSpin, smul_add, smul_add, add_mulVec,
    add_mulVec, smul_comm I, smul_comm I, smul_comm I]
  abel

/-! ### The spin states -/

/-- The properties of `γ⁵ s̸` for a particle at rest: Hermitian, of square one, and commuting with
`p̸`. -/
theorem gamma5_slash_spinVector_properties (h : IsGammaFamily γ) (hn : ‖n‖ = 1) (M : ℝ) :
    (gamma5 γ * slash γ (spinVector n))ᴴ = gamma5 γ * slash γ (spinVector n) ∧
    (gamma5 γ * slash γ (spinVector n)) * (gamma5 γ * slash γ (spinVector n)) = 1 ∧
    slash γ (fourMomentum M 0) * (gamma5 γ * slash γ (spinVector n))
      = (gamma5 γ * slash γ (spinVector n)) * slash γ (fourMomentum M 0) := by
  set s := spinVector n with hs
  set G := gamma5 γ with hG
  have hsG : slash γ s * G = -(G * slash γ s) := h.toIsClifford.slash_mul_gamma5 s
  have h0 : γ 0 * G = -(G * γ 0) := h.toIsClifford.gamma_mul_gamma5 0
  have hγ0 : slash γ (Pi.single 0 1) = γ 0 := by
    rw [gamma_eq_smul_slash (γ := γ) 0]
    simp [metricSign]
  have hs0 : slash γ s * γ 0 = -(γ 0 * slash γ s) := by
    have := h.toIsClifford.slash_mul_slash_add s (Pi.single 0 1)
    rw [show minkowski s (Pi.single 0 1) = 0 by
      rw [minkowski_apply]
      simp [hs, spinVector], mul_zero, ofReal_zero, zero_smul, hγ0] at this
    exact eq_neg_of_add_eq_zero_left this
  have hcomm : γ 0 * (G * slash γ s) = G * slash γ s * γ 0 := by
    rw [← Matrix.mul_assoc, h0, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, hs0,
      Matrix.mul_neg]
  refine ⟨?_, ?_, ?_⟩
  · rw [conjTranspose_mul, h.conjTranspose_gamma5, conjTranspose_slash h, ← hG,
      show γ 0 * slash γ s * γ 0 * G = γ 0 * (G * slash γ s) * γ 0 by
        rw [Matrix.mul_assoc, h0, Matrix.mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (slash γ s),
          hsG, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc],
      hcomm, Matrix.mul_assoc, h.gamma_zero_mul_self, Matrix.mul_one]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (slash γ s), hsG, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc G, ← Matrix.mul_assoc G, h.gamma5_mul_self, Matrix.one_mul,
      h.slash_mul_self, minkowski_spinVector_self, hn]
    norm_num
  · have hps : slash γ (fourMomentum M 0) * slash γ s
        = -(slash γ s * slash γ (fourMomentum M 0)) := by
      have := h.toIsClifford.slash_mul_slash_add (fourMomentum M 0) s
      rw [hs, minkowski_rest_spinVector, mul_zero, ofReal_zero, zero_smul] at this
      exact eq_neg_of_add_eq_zero_left this
    rw [← Matrix.mul_assoc, h.toIsClifford.slash_mul_gamma5, Matrix.neg_mul, Matrix.mul_assoc,
      hps, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- There is a normalized solution of `(p̸ - M) u = 0` with `γ⁵ s̸ u = ε u`, `ε = ±1`. -/
private theorem exists_spinState (h : IsGammaFamily γ) (hcard : Fintype.card m = 4)
    (hM : 0 < M) (hn : ‖n‖ = 1) {ε : ℂ} (hε : ε * ε = 1) :
    ∃ u : m → ℂ, slash γ (fourMomentum M 0) *ᵥ u = (M : ℂ) • u
      ∧ star u ⬝ᵥ u = ((2 * M : ℝ) : ℂ)
      ∧ (gamma5 γ * slash γ (spinVector n)) *ᵥ u = ε • u := by
  obtain ⟨hH, hsq, hcomm⟩ := gamma5_slash_spinVector_properties h hn M
  set T := gamma5 γ * slash γ (spinVector n) with hT
  set P := slash γ (fourMomentum M 0) with hP
  have h0 : particleEnergy M 0 = M := by
    rw [particleEnergy, norm_zero, shellEnergy, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq hM.le]
  have hp0 : (fourMomentum M 0) 0 = M := h0
  obtain ⟨w, hw⟩ := exists_isSpinorPair h.toIsClifford hcard (M := M)
    (minkowski_fourMomentum_self M 0) (fourMomentum_pos_or_eq_zero M 0)
  -- one of the two solutions has a component with the spin `ε`
  have hne : ∃ i, (1 + ε • T) *ᵥ w i ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 : ∀ i, T *ᵥ w i = -ε • w i := by
      intro i
      have h2 := hc i
      rw [add_mulVec, one_mulVec, smul_mulVec, add_eq_zero_iff_eq_neg] at h2
      rw [eq_comm]
      conv_lhs => rw [h2]
      rw [neg_smul, smul_neg, neg_neg, smul_smul, hε, one_smul]
    have h3 : T * spinSum γ w = -ε • spinSum γ w := by
      rw [spinSum, Matrix.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Matrix.mul_assoc, mul_vecMulVec, h1, smul_vecMulVec, Matrix.smul_mul]
    have h4 := congrArg Matrix.trace h3
    rw [spinSum_fourMomentum h hcard (by rfl) hw, ← hP] at h4
    have t1 : (T * P).trace = 0 := by
      rw [hT, hP, Matrix.mul_assoc, trace_gamma5_two_slash h.toIsClifford]
    have t2 : T.trace = 0 := by
      have := (trace_prod_slash_of_odd h.toIsClifford (l := [spinVector n]) (by simp)).2
      simpa [hT] using this
    have t3 : P.trace = 0 := by
      have := (trace_prod_slash_of_odd h.toIsClifford (l := [fourMomentum M 0]) (by simp)).1
      simpa [hP] using this
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul, t1, t2,
      smul_zero, add_zero, trace_smul, trace_add, t3, zero_add, trace_smul, trace_one, hcard,
      smul_eq_mul, smul_eq_mul] at h4
    have hε0 : ε ≠ 0 := left_ne_zero_of_mul_eq_one hε
    exact (mul_ne_zero (neg_ne_zero.2 hε0) (mul_ne_zero (ofReal_ne_zero.2 hM.ne')
      (by norm_num : ((4 : ℕ) : ℂ) ≠ 0))) h4.symm
  obtain ⟨i, hi⟩ := hne
  set v := (1 + ε • T) *ᵥ w i with hv
  have hsolve : P *ᵥ v = (M : ℂ) • v := by
    have h1 : P * (1 + ε • T) = (1 + ε • T) * P := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
        Matrix.smul_mul, hcomm]
    rw [hv, mulVec_mulVec, h1, ← mulVec_mulVec, hw.solves, mulVec_smul]
  have hTv : T *ᵥ v = ε • v := by
    have h1 : T * (1 + ε • T) = ε • (1 + ε • T) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hsq, smul_add, smul_smul, hε,
        one_smul, add_comm]
    rw [hv, mulVec_mulVec, h1, smul_mulVec]
  have hpos : 0 < star v ⬝ᵥ v := dotProduct_star_self_pos_iff.2 hi
  obtain ⟨hre, him⟩ := Complex.pos_iff.1 hpos
  set a : ℝ := (star v ⬝ᵥ v).re with ha
  have hva : star v ⬝ᵥ v = (a : ℂ) := Complex.ext rfl (by simp [← him])
  set c : ℝ := √(2 * M / a) with hc
  refine ⟨(c : ℂ) • v, ?_, ?_, ?_⟩
  · rw [mulVec_smul, hsolve, smul_comm]
  · have hcc : c * c * a = 2 * M := by
      rw [hc, Real.mul_self_sqrt (div_nonneg (by positivity) hre.le), div_mul_cancel₀ _ hre.ne']
    rw [star_smul, smul_dotProduct, dotProduct_smul, hva, Complex.star_def, conj_ofReal,
      smul_eq_mul, smul_eq_mul, ← hcc]
    push_cast
    ring
  · rw [mulVec_smul, hTv, smul_comm]

/-- **The two spin states of the muon at rest**, with the spin along and against `n`: they form a
pair of spinors. -/
theorem exists_polarizedSpinor (h : IsGammaFamily γ) (hcard : Fintype.card m = 4) (hM : 0 < M)
    (hn : ‖n‖ = 1) :
    ∃ u w : m → ℂ, IsSpinorPair γ M (fourMomentum M 0) ![u, w]
      ∧ (gamma5 γ * slash γ (spinVector n)) *ᵥ u = u
      ∧ (gamma5 γ * slash γ (spinVector n)) *ᵥ w = -w := by
  obtain ⟨u, hu1, hu2, hu3⟩ := exists_spinState h hcard hM hn (ε := 1) (one_mul 1)
  obtain ⟨w, hw1, hw2, hw3⟩ := exists_spinState h hcard hM hn (ε := -1) (by norm_num)
  rw [one_smul] at hu3
  rw [neg_one_smul] at hw3
  have hH := (gamma5_slash_spinVector_properties h hn M).1
  have horth : star u ⬝ᵥ w = 0 := by
    have h1 : star u ⬝ᵥ w = -(star u ⬝ᵥ w) := by
      conv_lhs => rw [← hu3, star_mulVec, hH, ← dotProduct_mulVec, hw3, dotProduct_neg]
    exact CharZero.eq_neg_self_iff.1 h1
  have horth' : star w ⬝ᵥ u = 0 := by
    rw [Matrix.star_dotProduct, horth, star_zero]
  have h0 : (fourMomentum M 0) 0 = M := by
    change particleEnergy M 0 = M
    rw [particleEnergy, norm_zero, shellEnergy, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq hM.le]
  refine ⟨u, w, ⟨fun s => ?_, fun s t => ?_⟩, hu3, hw3⟩
  · fin_cases s
    exacts [hu1, hw1]
  · fin_cases s <;> fin_cases t <;> simp [h0, hu2, hw2, horth, horth']

/-- **The density matrix of a polarized particle**: `u ū = ½ (p̸ + M)(1 + γ⁵ s̸)` for the
normalized solution of `(p̸ - M) u = 0` with `γ⁵ s̸ u = u`. -/
theorem vecMulVec_polarizedSpinor (h : IsGammaFamily γ) (hcard : Fintype.card m = 4)
    (hM : 0 < M) (hn : ‖n‖ = 1) (hu : slash γ (fourMomentum M 0) *ᵥ u = (M : ℂ) • u)
    (hu2 : star u ⬝ᵥ u = ((2 * M : ℝ) : ℂ))
    (hspin : (gamma5 γ * slash γ (spinVector n)) *ᵥ u = u) :
    vecMulVec u (star u) * γ 0
      = (2 : ℂ)⁻¹ • ((slash γ (fourMomentum M 0) + (M : ℂ) • 1)
        * (1 + gamma5 γ * slash γ (spinVector n))) := by
  obtain ⟨u', w, hw, -, hw3⟩ := exists_polarizedSpinor h hcard hM hn
  obtain ⟨hH, -, hcomm⟩ := gamma5_slash_spinVector_properties h hn M
  set T := gamma5 γ * slash γ (spinVector n) with hT
  set P := slash γ (fourMomentum M 0) with hP
  have h0 : (fourMomentum M 0) 0 = M := by
    change particleEnergy M 0 = M
    rw [particleEnergy, norm_zero, shellEnergy, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq hM.le]
  have horth : star u ⬝ᵥ w = 0 := by
    have h1 : star u ⬝ᵥ w = -(star u ⬝ᵥ w) := by
      conv_lhs => rw [← hspin, star_mulVec, hH, ← dotProduct_mulVec, hw3, dotProduct_neg]
    exact CharZero.eq_neg_self_iff.1 h1
  have horth' : star w ⬝ᵥ u = 0 := by
    rw [Matrix.star_dotProduct, horth, star_zero]
  have hpair : IsSpinorPair γ M (fourMomentum M 0) ![u, w] := by
    refine ⟨fun s => ?_, fun s t => ?_⟩
    · fin_cases s
      exacts [hu, hw.solves 1]
    · have hww := hw.inner_eq 1 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, ite_true] at hww
      fin_cases s <;> fin_cases t <;> simp [h0, hu2, hww, horth, horth']
  have hsum := spinSum_fourMomentum h hcard (by rfl) hpair
  rw [spinSum, Fin.sum_univ_two] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsum
  have h1 : T * (vecMulVec u (star u) * γ 0) = vecMulVec u (star u) * γ 0 := by
    rw [← Matrix.mul_assoc, mul_vecMulVec, hspin]
  have h2 : T * (vecMulVec w (star w) * γ 0) = -(vecMulVec w (star w) * γ 0) := by
    rw [← Matrix.mul_assoc, mul_vecMulVec, hw3, neg_vecMulVec, Matrix.neg_mul]
  have h3 : (1 + T) * (P + (M : ℂ) • 1) = (2 : ℂ) • (vecMulVec u (star u) * γ 0) := by
    rw [← hsum, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, h1, h2, two_smul]
    abel
  have h4 : (P + (M : ℂ) • 1) * (1 + T) = (1 + T) * (P + (M : ℂ) • 1) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, hcomm, smul_add]
    abel
  rw [h4, h3, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

end PhysicsMath.ParticlePhysics.DecaysAndCollisions

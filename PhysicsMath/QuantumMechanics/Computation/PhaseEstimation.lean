module

public import PhysicsMath.Mathematics.GeometricExponentialSums
public import PhysicsMath.QuantumMechanics.Computation.Fourier

/-!
# Phase estimation

A register of `N` basis states in the state `N^(-1/2) ∑ k, e^(2πikφ) |k⟩` is transformed with the
inverse Fourier transform and measured. The outcome `y` estimates the phase `φ` by `y/N`: with
`δ = φ - y/N` its probability is `(sin (πNδ) / (N sin (πδ)))²`.

The state arises when the operator `Uᵏ` is applied to an eigenvector `v` of `U` with the eigenvalue
`e^(2πiφ)`, controlled by the basis state `k` of the register, see `controlledPower_apply_uniform`.

## Physical assumptions
None beyond the postulates of quantum mechanics. That the controlled powers of `U` can be applied
is an input that describes the system.

## Main definitions
- `phaseState N φ`, `phaseEstimationState N φ`
- `controlledPower N U`: `|k⟩ ⊗ w ↦ |k⟩ ⊗ Uᵏ w`

## Main results
- `controlledPower_apply_uniform`: how the phase state arises
- `born_phaseEstimation_of_sin_ne_zero`, `born_phaseEstimation_eq_one`: the probabilities
- `four_div_pi_sq_le_born_phaseEstimation`: the outcome nearest to `Nφ` has the probability at
  least `4/π²`
- `exists_nearest_phase`: there is such an outcome

## Not covered
The number of calls of `U` that is needed when the powers `Uᵏ` are not given directly, and states
that are not eigenvectors.

## References
- R. Cleve, A. Ekert, C. Macchiavello, M. Mosca, *Quantum algorithms revisited*, Proc. R. Soc.
  Lond. A 454, 339 (1998), doi 10.1098/rspa.1998.0164
-/

@[expose] public section

open Real

namespace PhysicsMath.QuantumMechanics.Computation

open Foundations Mathematics

variable (N : ℕ) [NeZero N]

/-- The state `N^(-1/2) ∑ k, e^(2πikφ) |k⟩`. -/
noncomputable def phaseState (φ : ℝ) : State (EuclideanSpace ℂ (ZMod N)) :=
  ⟨WithLp.toLp 2 fun k => (((√N)⁻¹ : ℝ) : ℂ)
      * Complex.exp (2 * π * Complex.I * ((k.val : ℝ) * φ : ℝ)), by
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have h : ∀ t : ℝ, ‖Complex.exp (2 * π * Complex.I * t)‖ = 1 := fun t => by
      simp [Complex.norm_exp]
    have hsq : ‖(WithLp.toLp 2 fun k : ZMod N => (((√N)⁻¹ : ℝ) : ℂ)
        * Complex.exp (2 * π * Complex.I * ((k.val : ℝ) * φ : ℝ)))‖ ^ 2 = 1 := by
      simp only [EuclideanSpace.norm_sq_eq, norm_mul, h, Complex.norm_real, Real.norm_eq_abs,
        mul_one, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), Finset.sum_const,
        Finset.card_univ, ZMod.card, nsmul_eq_mul]
      exact mul_inv_cancel₀ hN
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq⟩

/-- The state after the inverse Fourier transform. -/
noncomputable def phaseEstimationState (φ : ℝ) : State (EuclideanSpace ℂ (ZMod N)) :=
  ⟨(registerFourier N).symm (phaseState N φ).vec, by
    rw [LinearIsometryEquiv.norm_map, State.norm_vec]⟩

/-- A sum over `ZMod N` of a function of the representative is a sum over `0, …, N - 1`. -/
private theorem sum_zmod_val {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k : ZMod N, f k.val = ∑ j ∈ Finset.range N, f j := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  exact Fin.sum_univ_eq_sum_range f (n + 1)

/-- The amplitude of the outcome `y` is the mean of the phases `e^(2πikδ)`. -/
theorem phaseEstimationState_apply (φ : ℝ) (y : ZMod N) :
    (phaseEstimationState N φ).vec y = (N : ℂ)⁻¹
      * ∑ j ∈ Finset.range N,
          Complex.exp (2 * π * Complex.I * ((j : ℝ) * (φ - y.val / N) : ℝ)) := by
  change (registerFourier N).symm _ y = _
  rw [registerFourier_symm_apply,
    ← sum_zmod_val N fun j => Complex.exp (2 * π * Complex.I * ((j : ℝ) * (φ - y.val / N) : ℝ)),
    ← inv_sqrt_natCast_mul_self N, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h := ZMod.stdAddChar_coe (N := N) (-((y.val * k.val : ℕ) : ℤ))
  rw [Int.cast_neg, Int.cast_neg, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
  change ZMod.stdAddChar (-(y * k)) * ((((√N)⁻¹ : ℝ) : ℂ) * _) = _
  rw [h, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

/-- The probability of the outcome `y` in terms of the geometric sum. -/
theorem born_phaseEstimation {φ : ℝ} {p : ZMod N → ℝ}
    (hp : IsBornDistribution (readRegister id) (phaseEstimationState N φ) p) (y : ZMod N) :
    p y = (‖∑ j ∈ Finset.range N,
      Complex.exp (2 * π * Complex.I * ((j : ℝ) * (φ - y.val / N) : ℝ))‖ / N) ^ 2 := by
  rw [hp.computational_apply, phaseEstimationState_apply, norm_mul, norm_inv,
    Complex.norm_natCast, inv_mul_eq_div]

/-- **The probability of the outcome `y`** is `(sin (πNδ) / (N sin (πδ)))²` with
`δ = φ - y/N`. -/
theorem born_phaseEstimation_of_sin_ne_zero {φ : ℝ} {p : ZMod N → ℝ}
    (hp : IsBornDistribution (readRegister id) (phaseEstimationState N φ) p) (y : ZMod N)
    (hy : sin (π * (φ - y.val / N)) ≠ 0) :
    p y = (sin (π * (N * (φ - y.val / N))) / (N * sin (π * (φ - y.val / N)))) ^ 2 := by
  rw [born_phaseEstimation N hp, norm_sum_range_exp hy, div_div, div_pow, div_pow, mul_pow,
    mul_pow, sq_abs, sq_abs, mul_comm (sin (π * (φ - y.val / N)) ^ 2)]

/-- Adding an integer to `δ` does not change the sum of the phases. -/
private theorem sum_range_exp_sub_int (δ : ℝ) (m : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range n, Complex.exp (2 * π * Complex.I * ((j : ℝ) * δ : ℝ))
      = ∑ j ∈ Finset.range n, Complex.exp (2 * π * Complex.I * ((j : ℝ) * (δ - m) : ℝ)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨j * m, ?_⟩
  push_cast
  ring

/-- The outcome nearest to `Nφ`, up to multiples of `N`, has the probability at least `4/π²`. -/
theorem four_div_pi_sq_le_born_phaseEstimation {φ : ℝ} {p : ZMod N → ℝ}
    (hp : IsBornDistribution (readRegister id) (phaseEstimationState N φ) p) (y : ZMod N) (m : ℤ)
    (hy : |φ - y.val / N - m| ≤ 1 / (2 * N)) : 4 / π ^ 2 ≤ p y := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have h := two_div_pi_mul_le_norm_sum_range_exp (Nat.pos_of_neZero N) hy
  rw [born_phaseEstimation N hp, sum_range_exp_sub_int _ m,
    show (4 : ℝ) / π ^ 2 = (2 / π) ^ 2 by ring]
  exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hN).mpr h) 2

/-- **An exact phase is found with certainty**: if `φ = y/N` up to an integer, the outcome is
`y`. -/
theorem born_phaseEstimation_eq_one {φ : ℝ} {p : ZMod N → ℝ}
    (hp : IsBornDistribution (readRegister id) (phaseEstimationState N φ) p) (y : ZMod N) (m : ℤ)
    (hy : φ - y.val / N = m) : p y = 1 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [born_phaseEstimation N hp, sum_range_exp_sub_int _ m, hy]
  simp [hN]

/-- For every phase there is an outcome `y` with `|φ - y/N| ≤ 1/(2N)` up to an integer. -/
theorem exists_nearest_phase (φ : ℝ) :
    ∃ (y : ZMod N) (m : ℤ), |φ - y.val / N - m| ≤ 1 / (2 * N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  set k : ℤ := round (N * φ) with hk
  refine ⟨(k : ZMod N), k / N, ?_⟩
  have h : (((k : ZMod N).val : ℕ) : ℤ) = k % N := ZMod.val_intCast k
  have hsum : (((k : ZMod N).val : ℕ) : ℝ) + N * ((k / N : ℤ) : ℝ) = k := by
    have h2 : (((k : ZMod N).val : ℕ) : ℤ) + N * (k / N) = k := by
      rw [h, Int.emod_add_mul_ediv]
    exact_mod_cast h2
  have heq : φ - ((k : ZMod N).val : ℝ) / N - ((k / N : ℤ) : ℝ) = (N * φ - k) / N := by
    field_simp
    linear_combination -hsum
  rw [heq, abs_div, Nat.abs_cast, div_le_iff₀ hN]
  refine (abs_sub_round (N * φ)).trans (le_of_eq ?_)
  field_simp

/-! ### How the phase state arises -/

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The operator `U` applied `k` times, controlled by the basis state `k` of the register:
`|k⟩ ⊗ w ↦ |k⟩ ⊗ Uᵏ w`. A vector of the composite system is given by its components in `K`. -/
noncomputable def controlledPower (U : K ≃ₗᵢ[ℂ] K) :
    PiLp 2 (fun _ : ZMod N => K) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : ZMod N => K) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun k => U ^ k.val

/-- **The phase state arises from an eigenvector**: if `U v = e^(2πiφ) v`, the controlled powers
map the uniform superposition times `v` to the phase state times `v`. -/
theorem controlledPower_apply_uniform (U : K ≃ₗᵢ[ℂ] K) {v : K} {φ : ℝ}
    (hv : U v = Complex.exp (2 * π * Complex.I * φ) • v) :
    controlledPower N U (WithLp.toLp 2 fun _ => (((√N)⁻¹ : ℝ) : ℂ) • v)
      = WithLp.toLp 2 fun k => (phaseState N φ).vec k • v := by
  have hpow : ∀ j : ℕ, (U ^ j) v = Complex.exp (2 * π * Complex.I * ((j : ℝ) * φ : ℝ)) • v := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, ih, map_smul, hv,
        smul_smul, ← Complex.exp_add]
      congr 2
      push_cast
      ring
  refine PiLp.ext fun k => ?_
  change (U ^ k.val) ((((√N)⁻¹ : ℝ) : ℂ) • v) = _
  rw [map_smul, hpow, smul_smul]
  rfl

end PhysicsMath.QuantumMechanics.Computation

module

public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Instances.Matrix
public import PhysicsMath.Mathematics.ExponentialSums
public import PhysicsMath.QuantumMechanics.OneDimensionalGases.Sutherland

/-!
# Girardeau's gas: impenetrable bosons and free fermions

Bosons on a line which cannot pass each other, without any other interaction, have wave functions
which vanish where two particles meet. Multiplying by `±1` according to the order of the particles
turns them into wave functions of free fermions, with the same equation in each sector and the same
probability density. On a ring the ground state is `|det (e^{ik_j x_l})|` with
`k_j = (2π/L)(j - (N - 1)/2)`, which is Sutherland's state with `λ = 1`, up to the normalization.

## Physical assumptions
- Schrödinger's equation for free particles; **impenetrability** (the wave function vanishes where
  two particles meet) describes the system and is an input.

## Main results
- `norm_fermionState`: `|det (e^{ik_j x_l})| = 2^{N(N-1)/2} ∏_{i<j} |sin(π(x_i - x_j)/L)|`
- `fermionState_schrodinger`, `sum_fermionMomentum_sq`: the free fermions and their energy
  `(π/L)² N(N² - 1)/3`
- `girardeau_schrodinger`: the symmetric state `|det|` solves the free equation with this energy
  where no two particles meet
- `schrodinger_orderSign_mul_iff`, `orderSign_mul_symm`: **the map between bosons and fermions**

## Not covered
The behaviour at the collision points (where the second derivative of the bosonic state does not
exist); excited states of the ring, whose momenta depend on the parity of `N`. For even `N` the
momenta are half integers times `2π/L`: the fermion wave function is antiperiodic, the bosonic one
periodic.

## References
- M. Girardeau, *Relationship between Systems of Impenetrable Bosons and Fermions in One
  Dimension*, J. Math. Phys. **1**, 516 (1960)
- B. Sutherland, *Quantum Many-Body Problem in One Dimension: Ground State*, J. Math. Phys. **12**,
  246 (1971)
-/

@[expose] public section

open Complex Finset Matrix PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.QuantumMechanics.OneDimensionalGases

open Real

variable {N : ℕ} {L : ℝ} {x : Fin N → ℝ}

/-- The momenta `k_j = (2π/L)(j - (N - 1)/2)` of the filled Fermi sea. -/
noncomputable def fermionMomentum (L : ℝ) (N : ℕ) (j : Fin N) : ℝ :=
  2 * π / L * ((j : ℝ) - ((N : ℝ) - 1) / 2)

/-- The state `det (e^{ik_j x_l})` of `N` free fermions. -/
noncomputable def fermionState (L : ℝ) (x : Fin N → ℝ) : ℂ :=
  (Matrix.of fun j l : Fin N => Complex.exp (I * (fermionMomentum L N j * x l : ℝ))).det

private theorem sum_card_Ioi (N : ℕ) : ∑ i : Fin N, (Ioi i).card = N * (N - 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range fun i => N - 1 - i, sum_range_reflect (fun i => i) N,
    sum_range_id]

/-- **Vandermonde**: the modulus of the determinant is a product over pairs of particles. -/
theorem norm_fermionState (x : Fin N → ℝ) :
    ‖fermionState L x‖
      = 2 ^ (N * (N - 1) / 2) * ∏ i, ∏ j ∈ Ioi i, |Real.sin (π / L * (x i - x j))| := by
  set z : Fin N → ℂ := fun l => Complex.exp (I * (2 * π / L * x l : ℝ)) with hz
  have hM : (Matrix.of fun j l : Fin N =>
        Complex.exp (I * (fermionMomentum L N j * x l : ℝ)))
      = (Matrix.of fun l j : Fin N =>
          Complex.exp (I * (-(2 * π / L * (((N : ℝ) - 1) / 2)) * x l : ℝ))
            * vandermonde z l j)ᵀ := by
    ext j l
    rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, vandermonde_apply, hz,
      ← Complex.exp_natCast_mul, ← Complex.exp_add, fermionMomentum]
    congr 1
    push_cast
    ring
  rw [fermionState, hM, det_transpose, det_mul_column, det_vandermonde, norm_mul, norm_prod,
    norm_prod]
  have h1 : ∀ l : Fin N,
      ‖Complex.exp (I * (-(2 * π / L * (((N : ℝ) - 1) / 2)) * x l : ℝ))‖ = 1 := fun l => by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have h2 : ∀ i j : Fin N, ‖z j - z i‖ = 2 * |Real.sin (π / L * (x i - x j))| := by
    intro i j
    have e : z j - z i = z i * (Complex.exp (I * (2 * π / L * (x j - x i) : ℝ)) - 1) := by
      rw [mul_sub, mul_one, hz]
      simp only
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hzn : ‖z i‖ = 1 := by rw [hz]; simp only; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [e, norm_mul, hzn, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul,
      Real.norm_ofNat, Real.norm_eq_abs,
      show 2 * π / L * (x j - x i) / 2 = -(π / L * (x i - x j)) by ring, Real.sin_neg, abs_neg]
  simp only [h1, prod_const_one, one_mul, norm_prod, h2, prod_mul_distrib, prod_const]
  rw [prod_pow_eq_pow_sum, sum_card_Ioi]

/-- The energy of the Fermi sea is `∑k_j² = (π/L)² N(N² - 1)/3`. -/
theorem sum_fermionMomentum_sq (L : ℝ) (N : ℕ) :
    ∑ j, fermionMomentum L N j ^ 2 = sutherlandEnergy 1 L N := by
  have key : ∀ (M : ℝ) (n : ℕ), ∑ j ∈ range n, ((j : ℝ) - M) ^ 2
      = n * (n - 1) * (2 * n - 1) / 6 - M * n * (n - 1) + n * M ^ 2 := by
    intro M n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  simp only [fermionMomentum, mul_pow, ← mul_sum]
  rw [Fin.sum_univ_eq_sum_range fun j => ((j : ℝ) - ((N : ℝ) - 1) / 2) ^ 2, key,
    sutherlandEnergy]
  ring

/-- **The free fermions**: `-∑∂_i² det = (∑k_j²) det`. -/
theorem fermionState_schrodinger (L : ℝ) (x : Fin N → ℝ) :
    -∑ i, partialDeriv i (partialDeriv i (fermionState L)) x
      = sutherlandEnergy 1 L N * fermionState L x := by
  have h : fermionState (N := N) L = exponentialSum
      (fun σ : Equiv.Perm (Fin N) => ((σ.sign : ℤ) : ℂ))
      (fun σ l => fermionMomentum L N (σ l)) := by
    funext y
    rw [fermionState, det_apply', exponentialSum]
    refine sum_congr rfl fun σ _ => ?_
    simp only [of_apply]
    rw [← Complex.exp_sum, mul_sum]
    congr 2
    exact sum_congr rfl fun i _ => by rw [ofReal_mul]
  rw [h]
  refine neg_sum_partialDeriv_sq_exponentialSum (fun σ => ?_) x
  rw [← sum_fermionMomentum_sq]
  exact Equiv.sum_comp σ fun j => fermionMomentum L N j ^ 2

/-- **Girardeau's ground state**: the symmetric function `|det|` solves the free equation with the
energy of the Fermi sea where no two particles are at the same place. -/
theorem girardeau_schrodinger (L : ℝ) (hx : x ∈ ringConfigurations N L) :
    -∑ i, partialDeriv i (partialDeriv i fun y => ‖fermionState L y‖) x
      = sutherlandEnergy 1 L N * ‖fermionState L x‖ := by
  set C : ℝ := 2 ^ (N * (N - 1) / 2) with hC
  have h : (fun y : Fin N → ℝ => ‖fermionState L y‖) = fun y => C * sutherlandState 1 L y := by
    funext y
    rw [norm_fermionState, sutherlandState]
    simp only [Real.rpow_one, hC]
  have hs := sutherland_schrodinger 1 L hx
  have hV : sutherlandPotential 1 L x = 0 := by
    rw [sutherlandPotential, sub_self, mul_zero, zero_mul, zero_mul]
  rw [hV, zero_mul, add_zero] at hs
  have hU := (isOpen_ringConfigurations N L).mem_nhds hx
  have hd : ∀ y ∈ ringConfigurations N L, DifferentiableAt ℝ (sutherlandState 1 L) y :=
    fun y hy => ((contDiffOn_sutherlandState 1 L).contDiffAt
      ((isOpen_ringConfigurations N L).mem_nhds hy)).differentiableAt two_ne_zero
  have h2 : ∀ i : Fin N, partialDeriv i (partialDeriv i fun y => C * sutherlandState 1 L y) x
      = C * partialDeriv i (partialDeriv i (sutherlandState 1 L)) x := by
    intro i
    have h1 : (partialDeriv i fun y => C * sutherlandState (N := N) 1 L y)
        =ᶠ[𝓝 x] fun y => C * partialDeriv i (sutherlandState 1 L) y := by
      filter_upwards [hU] with y hy
      exact partialDeriv_const_mul C (hd y hy)
    have h3 : partialDeriv i (partialDeriv i fun y => C * sutherlandState (N := N) 1 L y) x
        = partialDeriv i (fun y => C * partialDeriv i (sutherlandState 1 L) y) x :=
      congrArg (fun A : (Fin N → ℝ) →L[ℝ] ℝ => A (Pi.single i 1)) h1.fderiv_eq
    rw [h3]
    refine partialDeriv_const_mul C (differentiableAt_partialDeriv_of_contDiffAt
      ((contDiffOn_sutherlandState 1 L).contDiffAt hU) i)
  rw [congrFun h x, h]
  simp only [h2]
  rw [← mul_sum, ← mul_neg, hs, mul_left_comm]

/-! ### The map between bosons and fermions -/

/-- The sign `∏_{i<j} sign(x_j - x_i)` of the order of the particles. -/
noncomputable def orderSign (x : Fin N → ℝ) : ℝ := Real.sign (vandermonde x).det

private theorem det_vandermonde_ne_zero (hx : Function.Injective x) : (vandermonde x).det ≠ 0 :=
  det_vandermonde_ne_zero_iff.2 hx

/-- The sign is `±1` where the particles are at different places. -/
theorem orderSign_sq (hx : Function.Injective x) : orderSign x ^ 2 = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero _ (det_vandermonde_ne_zero hx) with h | h <;>
    rw [orderSign, h] <;> norm_num

/-- The sign changes like a fermion wave function under an exchange of the particles. -/
theorem orderSign_comp (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    orderSign (x ∘ σ) = (σ.sign : ℤ) * orderSign x := by
  have h : vandermonde (x ∘ σ) = (vandermonde x).submatrix σ id := by
    ext i j
    simp [vandermonde_apply]
  rw [orderSign, orderSign, h, det_permute]
  rcases Int.units_eq_one_or σ.sign with hs | hs <;> simp [hs, Real.sign_neg]

/-- **Antisymmetric functions become symmetric ones** and back: if `f(x∘σ) = sign σ · f(x)`, then
`s f` is symmetric. -/
theorem orderSign_mul_symm {f : (Fin N → ℝ) → ℂ} (σ : Equiv.Perm (Fin N))
    (hf : ∀ y, f (y ∘ σ) = ((σ.sign : ℤ) : ℂ) * f y) (x : Fin N → ℝ) :
    (orderSign (x ∘ σ) : ℂ) * f (x ∘ σ) = orderSign x * f x := by
  have h : ((σ.sign : ℤ) : ℂ) * ((σ.sign : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or σ.sign with hs | hs <;> simp [hs]
  rw [orderSign_comp, hf]
  push_cast
  linear_combination (orderSign x : ℂ) * f x * h

/-- The probability densities agree. -/
theorem norm_orderSign_mul {f : (Fin N → ℝ) → ℂ} (hx : Function.Injective x) :
    ‖(orderSign x : ℂ) * f x‖ = ‖f x‖ := by
  have h : |orderSign x| = 1 := by
    rcases sq_eq_one_iff.1 (orderSign_sq hx) with h | h <;> simp [h]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, h, one_mul]

private theorem orderSign_eventuallyEq (hx : Function.Injective x) :
    orderSign =ᶠ[𝓝 x] fun _ => orderSign x := by
  have hc : Continuous fun y : Fin N → ℝ => (vandermonde y).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [vandermonde_apply]
    fun_prop
  rcases lt_or_gt_of_ne (det_vandermonde_ne_zero hx) with h | h
  · filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with y hy
    rw [orderSign, orderSign, Real.sign_of_neg hy, Real.sign_of_neg h]
  · filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h] with y hy
    rw [orderSign, orderSign, Real.sign_of_pos hy, Real.sign_of_pos h]

/-- **The bosonic function solves the free equation where the particles are apart if and only if
the fermionic one does.** -/
theorem schrodinger_orderSign_mul_iff {f : (Fin N → ℝ) → ℂ} {E : ℂ} (hx : Function.Injective x)
    (hf : ContDiffAt ℝ 2 f x) :
    (-∑ i, partialDeriv i (partialDeriv i fun y => (orderSign y : ℂ) * f y) x
        = E * ((orderSign x : ℂ) * f x))
      ↔ -∑ i, partialDeriv i (partialDeriv i f) x = E * f x := by
  set s : ℂ := (orderSign x : ℂ) with hs
  have hs0 : s ≠ 0 := by
    have h := orderSign_sq hx
    have : orderSign x ≠ 0 := fun h0 => by simp [h0] at h
    exact Complex.ofReal_ne_zero.2 this
  have hev : (fun y => (orderSign y : ℂ) * f y) =ᶠ[𝓝 x] fun y => s • f y := by
    filter_upwards [orderSign_eventuallyEq hx] with y hy
    rw [hy, ← hs, smul_eq_mul]
  have hfd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact hy.differentiableAt two_ne_zero
  have h2 : ∀ i : Fin N, partialDeriv i (partialDeriv i fun y => (orderSign y : ℂ) * f y) x
      = s * partialDeriv i (partialDeriv i f) x := by
    intro i
    have h1 : (partialDeriv i fun y => (orderSign y : ℂ) * f y)
        =ᶠ[𝓝 x] fun y => s • partialDeriv i f y := by
      filter_upwards [hev.eventuallyEq_nhds, hfd] with y hy hd
      have e : partialDeriv i (fun y => (orderSign y : ℂ) * f y) y
          = partialDeriv i (fun y => s • f y) y :=
        congrArg (fun A : (Fin N → ℝ) →L[ℝ] ℂ => A (Pi.single i 1)) hy.fderiv_eq
      rw [e]
      simp only [partialDeriv, fderiv_fun_const_smul hd, _root_.smul_apply]
    have h3 : partialDeriv i (partialDeriv i fun y => (orderSign y : ℂ) * f y) x
        = partialDeriv i (fun y => s • partialDeriv i f y) x :=
      congrArg (fun A : (Fin N → ℝ) →L[ℝ] ℂ => A (Pi.single i 1)) h1.fderiv_eq
    have hd := differentiableAt_partialDeriv_of_contDiffAt hf i
    rw [h3, partialDeriv, fderiv_fun_const_smul hd, _root_.smul_apply, smul_eq_mul, partialDeriv]
  simp only [h2, ← mul_sum]
  rw [← mul_neg, mul_left_comm E]
  exact mul_right_inj' hs0

end PhysicsMath.QuantumMechanics.OneDimensionalGases

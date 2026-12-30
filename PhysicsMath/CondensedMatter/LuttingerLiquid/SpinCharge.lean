module

public import PhysicsMath.CondensedMatter.LuttingerLiquid.Liquid

/-!
# Spin and charge separate

Electrons on a line with spin `↑`, `↓`: for every momentum `q > 0` there are four oscillators
`b_σ`, `d_σ`, and the densities interact with constants `g_∥` between equal and `g_⊥` between
opposite spins. In terms of the waves of the charge `b_c = (b_↑ + b_↓)/√2` and of the spin
`b_s = (b_↑ - b_↓)/√2` the energy is a sum of two commuting Luttinger Hamiltonians with the
velocities `u_c = √((v + g₄∥ + g₄⊥)² - (g₂∥ + g₂⊥)²)` and `u_s` with differences instead of sums:
**an electron falls apart into a wave of charge and a wave of spin** which travel with different
speeds.

## Physical assumptions
Those of `Liquid.lean`, for two spin components with an interaction of densities (an input;
exchange scattering with spin flip is left out).

## Main results
- `isTwoModes_charge`, `isTwoModes_spin`, `commute_charge_spin`: two independent pairs of
  oscillators
- `spinfulHamiltonian_eq`: the energy separates
- `exists_luttingerVelocity_ne`: the two velocities differ in general
- `exists_spinful`: oscillators with these relations exist

## References
- F. D. M. Haldane, *'Luttinger liquid theory' of one-dimensional quantum fluids. I*, J. Phys. C
  **14**, 2585 (1981)
- J. von Delft, H. Schoeller, *Bosonization for beginners — refermionization for experts*,
  Ann. Phys. **510**, 225 (1998)
-/

@[expose] public section

open Real PhysicsMath.CondensedMatter.Superfluidity

namespace PhysicsMath.CondensedMatter.LuttingerLiquid

variable {A : Type*} [Ring A] [Algebra ℝ A] {a₁ a₁' c₁ c₁' a₂ a₂' c₂ c₂' : A}

/-- The operator of the charge wave, `(x_↑ + x_↓)/√2`. -/
noncomputable def chargeMode (x y : A) : A := (√2)⁻¹ • (x + y)

/-- The operator of the spin wave, `(x_↑ - x_↓)/√2`. -/
noncomputable def spinMode (x y : A) : A := (√2)⁻¹ • (x - y)

/-- The energy of the density waves of momenta `q` and `-q` of electrons with spin, with
`a₁ = b_↑`, `c₁ = d_↑`, `a₂ = b_↓`, `c₂ = d_↓`. -/
def spinfulHamiltonian (v g₄p g₄a g₂p g₂a q : ℝ) (a₁ a₁' c₁ c₁' a₂ a₂' c₂ c₂' : A) : A :=
  q • ((v + g₄p) • (a₁' * a₁ + c₁' * c₁ + a₂' * a₂ + c₂' * c₂)
    + g₄a • (a₁' * a₂ + a₂' * a₁ + c₁' * c₂ + c₂' * c₁)
    + g₂p • (a₁' * c₁' + a₁ * c₁ + a₂' * c₂' + a₂ * c₂)
    + g₂a • (a₁' * c₂' + a₁ * c₂ + a₂' * c₁' + a₂ * c₁))

/-- The operators of one spin commute with those of the other. -/
def SpinsCommute (a₁ a₁' c₁ c₁' a₂ a₂' c₂ c₂' : A) : Prop :=
  ∀ x ∈ ({a₁, a₁', c₁, c₁'} : Set A), ∀ y ∈ ({a₂, a₂', c₂, c₂'} : Set A), Commute x y

private theorem lie_combination {x₁ x₂ y₁ y₂ : A} (h₁ : Commute x₁ y₂) (h₂ : Commute y₁ x₂)
    (ε δ : ℝ) :
    ((√2)⁻¹ • (x₁ + ε • x₂)) * ((√2)⁻¹ • (y₁ + δ • y₂))
        - ((√2)⁻¹ • (y₁ + δ • y₂)) * ((√2)⁻¹ • (x₁ + ε • x₂))
      = (2 : ℝ)⁻¹ • ((x₁ * y₁ - y₁ * x₁) + (ε * δ) • (x₂ * y₂ - y₂ * x₂)) := by
  have hs : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, mul_self_sqrt zero_le_two]
  rw [smul_mul_smul_comm, smul_mul_smul_comm, hs, ← smul_sub]
  congr 1
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, h₁.eq,
    h₂.eq]
  module

private theorem chargeMode_eq (x y : A) : chargeMode x y = (√2)⁻¹ • (x + (1 : ℝ) • y) := by
  rw [chargeMode, one_smul]

private theorem spinMode_eq (x y : A) : spinMode x y = (√2)⁻¹ • (x + (-1 : ℝ) • y) := by
  rw [spinMode, neg_one_smul, sub_eq_add_neg]

/-- The sum or the difference of two commuting pairs of modes, divided by `√2`, is a pair of
modes. -/
private theorem isTwoModes_combination (h₁ : IsTwoModes a₁ a₁' c₁ c₁')
    (h₂ : IsTwoModes a₂ a₂' c₂ c₂') (h : SpinsCommute a₁ a₁' c₁ c₁' a₂ a₂' c₂ c₂') {ε : ℝ}
    (hε : ε * ε = 1) :
    let m := fun x y : A => (√2)⁻¹ • (x + ε • y)
    IsTwoModes (m a₁ a₂) (m a₁' a₂') (m c₁ c₂) (m c₁' c₂') := by
  intro m
  have half : (2 : ℝ)⁻¹ • ((1 : A) + (ε * ε) • 1) = 1 := by
    rw [hε, one_smul, ← two_smul ℝ (1 : A), inv_smul_smul₀ two_ne_zero]
  have comm : ∀ x₁ x₂ y₁ y₂ : A, Commute x₁ y₂ → Commute y₁ x₂ → Commute x₁ y₁ →
      Commute x₂ y₂ → Commute (m x₁ x₂) (m y₁ y₂) := fun x₁ x₂ y₁ y₂ e₁ e₂ e₃ e₄ => by
    refine sub_eq_zero.1 ?_
    rw [lie_combination e₁ e₂, sub_eq_zero.2 e₃.eq, sub_eq_zero.2 e₄.eq, smul_zero, add_zero,
      smul_zero]
  refine ⟨?_, ?_, comm _ _ _ _ ?_ ?_ h₁.a_c h₂.a_c, comm _ _ _ _ ?_ ?_ h₁.a_c' h₂.a_c',
    comm _ _ _ _ ?_ ?_ h₁.a'_c h₂.a'_c, comm _ _ _ _ ?_ ?_ h₁.a'_c' h₂.a'_c'⟩
  · rw [lie_combination (h _ (by simp) _ (by simp)) (h _ (by simp) _ (by simp)), h₁.comm_a,
      h₂.comm_a, half]
  · rw [lie_combination (h _ (by simp) _ (by simp)) (h _ (by simp) _ (by simp)), h₁.comm_c,
      h₂.comm_c, half]
  all_goals exact h _ (by simp) _ (by simp)

/-- **The waves of the charge** are a pair of modes. -/
theorem isTwoModes_charge (h₁ : IsTwoModes a₁ a₁' c₁ c₁') (h₂ : IsTwoModes a₂ a₂' c₂ c₂')
    (h : SpinsCommute a₁ a₁' c₁ c₁' a₂ a₂' c₂ c₂') :
    IsTwoModes (chargeMode a₁ a₂) (chargeMode a₁' a₂') (chargeMode c₁ c₂)
      (chargeMode c₁' c₂') := by
  simp only [chargeMode_eq]
  exact isTwoModes_combination h₁ h₂ h (one_mul 1)

/-- **The waves of the spin** are a pair of modes. -/
theorem isTwoModes_spin (h₁ : IsTwoModes a₁ a₁' c₁ c₁') (h₂ : IsTwoModes a₂ a₂' c₂ c₂')
    (h : SpinsCommute a₁ a₁' c₁ c₁' a₂ a₂' c₂ c₂') :
    IsTwoModes (spinMode a₁ a₂) (spinMode a₁' a₂') (spinMode c₁ c₂) (spinMode c₁' c₂') := by
  simp only [spinMode_eq]
  exact isTwoModes_combination h₁ h₂ h (by rw [neg_one_mul, neg_neg])

/-- Every operator of the charge waves commutes with every operator of the spin waves. -/
theorem commute_charge_spin (h₁ : IsTwoModes a₁ a₁' c₁ c₁') (h₂ : IsTwoModes a₂ a₂' c₂ c₂')
    (h : SpinsCommute a₁ a₁' c₁ c₁' a₂ a₂' c₂ c₂') :
    ∀ x ∈ ({chargeMode a₁ a₂, chargeMode a₁' a₂', chargeMode c₁ c₂, chargeMode c₁' c₂'} : Set A),
      ∀ y ∈ ({spinMode a₁ a₂, spinMode a₁' a₂', spinMode c₁ c₂, spinMode c₁' c₂'} : Set A),
        Commute x y := by
  have key : ∀ x₁ x₂ y₁ y₂ : A, Commute x₁ y₂ → Commute y₁ x₂ →
      x₁ * y₁ - y₁ * x₁ = x₂ * y₂ - y₂ * x₂ → Commute (chargeMode x₁ x₂) (spinMode y₁ y₂) := by
    intro x₁ x₂ y₁ y₂ e₁ e₂ e
    refine sub_eq_zero.1 ?_
    rw [chargeMode_eq, spinMode_eq, lie_combination e₁ e₂, e, one_mul, neg_one_smul,
      add_neg_cancel, smul_zero]
  have z : ∀ {x y : A}, Commute x y → x * y - y * x = 0 := fun e => sub_eq_zero.2 e.eq
  have cr : ∀ x ∈ ({a₁, a₁', c₁, c₁'} : Set A), ∀ y ∈ ({a₂, a₂', c₂, c₂'} : Set A),
      Commute x y := h
  have self : ∀ x : A, x * x - x * x = 0 := fun x => sub_self _
  have anti : ∀ {x y z w : A}, x * y - y * x = z * w - w * z → y * x - x * y = w * z - z * w :=
    fun e => by rw [← neg_sub, e, neg_sub]
  have haa : a₁ * a₁' - a₁' * a₁ = a₂ * a₂' - a₂' * a₂ := by rw [h₁.comm_a, h₂.comm_a]
  have hcc : c₁ * c₁' - c₁' * c₁ = c₂ * c₂' - c₂' * c₂ := by rw [h₁.comm_c, h₂.comm_c]
  rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl)
  all_goals refine key _ _ _ _ (cr _ (by simp) _ (by simp)) (cr _ (by simp) _ (by simp)) ?_
  all_goals first
    | exact (self _).trans (self _).symm
    | exact haa
    | exact anti haa
    | exact hcc
    | exact anti hcc
    | exact (z h₁.a_c).trans (z h₂.a_c).symm
    | exact (z h₁.a_c').trans (z h₂.a_c').symm
    | exact (z h₁.a'_c).trans (z h₂.a'_c).symm
    | exact (z h₁.a'_c').trans (z h₂.a'_c').symm
    | exact (z h₁.a_c.symm).trans (z h₂.a_c.symm).symm
    | exact (z h₁.a_c'.symm).trans (z h₂.a_c'.symm).symm
    | exact (z h₁.a'_c.symm).trans (z h₂.a'_c.symm).symm
    | exact (z h₁.a'_c'.symm).trans (z h₂.a'_c'.symm).symm

/-- **Spin and charge separate**: the energy is the sum of the energy of the charge waves, with the
constants `g_∥ + g_⊥`, and that of the spin waves, with `g_∥ - g_⊥`. -/
theorem spinfulHamiltonian_eq (v g₄p g₄a g₂p g₂a q : ℝ) :
    spinfulHamiltonian v g₄p g₄a g₂p g₂a q a₁ a₁' c₁ c₁' a₂ a₂' c₂ c₂'
      = pairHamiltonian v (g₄p + g₄a) (g₂p + g₂a) q (chargeMode a₁ a₂) (chargeMode a₁' a₂')
          (chargeMode c₁ c₂) (chargeMode c₁' c₂')
        + pairHamiltonian v (g₄p - g₄a) (g₂p - g₂a) q (spinMode a₁ a₂) (spinMode a₁' a₂')
          (spinMode c₁ c₂) (spinMode c₁' c₂') := by
  have hs : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, mul_self_sqrt zero_le_two]
  simp only [spinfulHamiltonian, pairHamiltonian, chargeMode, spinMode, smul_mul_smul_comm, hs,
    mul_add, add_mul, mul_sub, sub_mul]
  module

/-- The velocities of charge and spin differ in general. -/
theorem exists_luttingerVelocity_ne :
    ∃ v g₄p g₄a g₂p g₂a : ℝ, |g₂p + g₂a| < v + (g₄p + g₄a) ∧ |g₂p - g₂a| < v + (g₄p - g₄a) ∧
      luttingerVelocity v (g₄p + g₄a) (g₂p + g₂a)
        ≠ luttingerVelocity v (g₄p - g₄a) (g₂p - g₂a) := by
  refine ⟨1, 0, 0, 1 / 4, 1 / 4, by norm_num [abs_of_pos], by norm_num, fun h => ?_⟩
  rw [luttingerVelocity, luttingerVelocity, sqrt_inj (by norm_num) (by norm_num)] at h
  norm_num at h

/-- **Such oscillators exist**: four variables and the derivatives acting on polynomials. -/
theorem exists_spinful :
    ∃ a₁ a₁' c₁ c₁' a₂ a₂' c₂ c₂' : Module.End ℝ (MvPolynomial (Fin 4) ℝ),
      IsTwoModes a₁ a₁' c₁ c₁' ∧ IsTwoModes a₂ a₂' c₂ c₂'
        ∧ SpinsCommute a₁ a₁' c₁ c₁' a₂ a₂' c₂ c₂' := by
  let D : Fin 4 → Module.End ℝ (MvPolynomial (Fin 4) ℝ) := fun i =>
    (MvPolynomial.pderiv i).toLinearMap
  let X : Fin 4 → Module.End ℝ (MvPolynomial (Fin 4) ℝ) := fun i =>
    LinearMap.mulLeft ℝ (MvPolynomial.X i)
  have hcomm : ∀ i, D i * X i - X i * D i = 1 := fun i => by
    refine LinearMap.ext fun p => ?_
    simp [D, X, mul_comm]
  have hDX : ∀ i j, i ≠ j → Commute (D i) (X j) := fun i j hij => by
    refine LinearMap.ext fun p => ?_
    simp [D, X, MvPolynomial.pderiv_X_of_ne hij.symm, mul_comm]
  have hDD : ∀ i j, Commute (D i) (D j) := fun i j =>
    LinearMap.ext fun p => MvPolynomial.pderiv_comm i j p
  have hXX : ∀ i j, Commute (X i) (X j) := fun i j =>
    LinearMap.ext fun p => mul_left_comm _ _ _
  have pair : ∀ i j, i ≠ j → IsTwoModes (D i) (X i) (D j) (X j) := fun i j hij =>
    ⟨hcomm i, hcomm j, hDD i j, hDX i j hij, (hDX j i hij.symm).symm, hXX i j⟩
  refine ⟨D 0, X 0, D 1, X 1, D 2, X 2, D 3, X 3, pair 0 1 (by decide), pair 2 3 (by decide), ?_⟩
  rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl)
  exacts [hDD 0 2,
    hDX 0 2 (by decide),
    hDD 0 3,
    hDX 0 3 (by decide),
    (hDX 2 0 (by decide)).symm,
    hXX 0 2,
    (hDX 3 0 (by decide)).symm,
    hXX 0 3,
    hDD 1 2,
    hDX 1 2 (by decide),
    hDD 1 3,
    hDX 1 3 (by decide),
    (hDX 2 1 (by decide)).symm,
    hXX 1 2,
    (hDX 3 1 (by decide)).symm,
    hXX 1 3]

end PhysicsMath.CondensedMatter.LuttingerLiquid

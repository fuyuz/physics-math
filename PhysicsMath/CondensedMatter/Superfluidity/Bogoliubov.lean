module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# Bogoliubov's transformation

The two modes of momenta `p` and `-p` of a Bose field have annihilation operators `a`, `c` and
creation operators `a'`, `c'`, with the canonical commutation relations. In a weakly interacting gas
with a condensate, Bogoliubov's approximation gives the Hamiltonian
`(ε + G)(a'a + c'c) + G(ac + a'c')` of this pair, with the energy `ε = p²/(2m)` of a free particle
and the interaction energy `G = gn` of the condensate. New operators `b`, `d`, mixtures of
annihilation and creation operators, satisfy the same relations and bring the Hamiltonian to the
form `E (b'b + d'd) + (E - ε - G)` with `E = √(ε(ε + 2G))`: the gas has excitations of energy `E`
that do not interact.

The statements are algebraic. The operators are elements of a real algebra, and `a'` is a symbol of
its own: that it is the adjoint of `a` is not used. Operators with these relations exist, the
variables and derivatives acting on polynomials in two variables.

## Physical assumptions
- The canonical commutation relations of a Bose field, from quantum mechanics.
- The Hamiltonian of the pair of modes is an input.

## Not covered
The derivation of this Hamiltonian from the interacting gas; adjoints and the Hilbert space; the
ground state.

## Main results
- `IsTwoModes.bogoliubov`: the new operators satisfy the commutation relations
- `IsTwoModes.hamiltonian_eq`: the diagonal form of the Hamiltonian
- `exists_isTwoModes`

## References
- N. N. Bogoliubov, *On the theory of superfluidity*, J. Phys. (USSR) **11**, 23 (1947)
- E. M. Lifshitz, L. P. Pitaevskii, *Statistical Physics*, Part 2, §25
- E. H. Lieb, R. Seiringer, J. P. Solovej, J. Yngvason, *The Mathematics of the Bose Gas and its
  Condensation*, Birkhäuser (2005)
-/

@[expose] public section

open Real

namespace PhysicsMath.CondensedMatter.Superfluidity

variable {A : Type*} [Ring A] [Algebra ℝ A] {a a' c c' : A} {ε G u v : ℝ}

/-- The canonical commutation relations of two Bose modes with annihilation operators `a`, `c` and
creation operators `a'`, `c'`: `[a, a'] = [c, c'] = 1`, all other commutators vanish. -/
structure IsTwoModes (a a' c c' : A) : Prop where
  comm_a : a * a' - a' * a = 1
  comm_c : c * c' - c' * c = 1
  a_c : Commute a c
  a_c' : Commute a c'
  a'_c : Commute a' c
  a'_c' : Commute a' c'

/-- The energy `E = √(ε(ε + 2G))` of an excitation. -/
noncomputable def excitationEnergy (ε G : ℝ) : ℝ := √(ε * (ε + 2 * G))

/-- The coefficient `u` of the transformation, `u² = ((ε + G)/E + 1)/2`. -/
noncomputable def coefficientU (ε G : ℝ) : ℝ := √(((ε + G) / excitationEnergy ε G + 1) / 2)

/-- The coefficient `v` of the transformation, `v² = ((ε + G)/E - 1)/2`. -/
noncomputable def coefficientV (ε G : ℝ) : ℝ := √(((ε + G) / excitationEnergy ε G - 1) / 2)

theorem excitationEnergy_pos (hε : 0 < ε) (hG : 0 ≤ G) : 0 < excitationEnergy ε G :=
  sqrt_pos.mpr (mul_pos hε (by positivity))

private theorem one_le_ratio (hε : 0 < ε) (hG : 0 ≤ G) : 1 ≤ (ε + G) / excitationEnergy ε G := by
  rw [one_le_div (excitationEnergy_pos hε hG), excitationEnergy,
    sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg G]

/-- `u² + v² = (ε + G)/E`. -/
theorem sq_coefficientU_add_sq_coefficientV (hε : 0 < ε) (hG : 0 ≤ G) :
    coefficientU ε G ^ 2 + coefficientV ε G ^ 2 = (ε + G) / excitationEnergy ε G := by
  have h := one_le_ratio hε hG
  rw [coefficientU, coefficientV, sq_sqrt (by linarith), sq_sqrt (by linarith)]
  ring

/-- `u² - v² = 1`. -/
theorem sq_coefficientU_sub_sq_coefficientV (hε : 0 < ε) (hG : 0 ≤ G) :
    coefficientU ε G ^ 2 - coefficientV ε G ^ 2 = 1 := by
  have h := one_le_ratio hε hG
  rw [coefficientU, coefficientV, sq_sqrt (by linarith), sq_sqrt (by linarith)]
  ring

/-- `2uv = G/E`. -/
theorem two_mul_coefficientU_mul_coefficientV (hε : 0 < ε) (hG : 0 ≤ G) :
    2 * (coefficientU ε G * coefficientV ε G) = G / excitationEnergy ε G := by
  have h := one_le_ratio hε hG
  have hE := excitationEnergy_pos hε hG
  have hE2 : excitationEnergy ε G ^ 2 = ε * (ε + 2 * G) :=
    sq_sqrt (mul_nonneg hε.le (by positivity))
  have h0 : 0 ≤ 2 * (coefficientU ε G * coefficientV ε G) :=
    mul_nonneg zero_le_two (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  refine (sq_eq_sq₀ h0 (div_nonneg hG hE.le)).mp ?_
  rw [mul_pow, mul_pow, coefficientU, coefficientV, sq_sqrt (by linarith), sq_sqrt (by linarith),
    div_pow G]
  have := hE.ne'
  field_simp
  linear_combination -hE2

/-- **The transformed operators satisfy the canonical commutation relations**, for any real `u`, `v`
with `u² - v² = 1`: `b = u a + v c'`, `b' = u a' + v c`, `d = u c + v a'`, `d' = u c' + v a`. -/
theorem IsTwoModes.bogoliubov (h : IsTwoModes a a' c c') (huv : u ^ 2 - v ^ 2 = 1) :
    IsTwoModes (u • a + v • c') (u • a' + v • c) (u • c + v • a') (u • c' + v • a) := by
  have ha : a * a' = a' * a + 1 := sub_eq_iff_eq_add'.mp h.comm_a
  have hc : c * c' = c' * c + 1 := sub_eq_iff_eq_add'.mp h.comm_c
  have e1 : c * a = a * c := h.a_c.eq.symm
  have e2 : c' * a = a * c' := h.a_c'.eq.symm
  have e3 : c * a' = a' * c := h.a'_c.eq.symm
  have e4 : c' * a' = a' * c' := h.a'_c'.eq.symm
  have huv' : u * u - v * v = 1 := by rwa [sq, sq] at huv
  constructor
  all_goals
    try rw [Commute, SemiconjBy]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, ha, hc,
      e1, e2, e3, e4, mul_comm v u]
  · conv_rhs => rw [← one_smul ℝ (1 : A), ← huv']
    module
  · conv_rhs => rw [← one_smul ℝ (1 : A), ← huv']
    module
  all_goals module

/-- **Bogoliubov's diagonalization** of the Hamiltonian of a pair of modes:
`(ε + G)(a'a + c'c) + G(ac + a'c') = E (b'b + d'd) + (E - ε - G)`. -/
theorem IsTwoModes.hamiltonian_eq (h : IsTwoModes a a' c c') (hε : 0 < ε) (hG : 0 ≤ G) :
    let u := coefficientU ε G
    let v := coefficientV ε G
    (ε + G) • (a' * a + c' * c) + G • (a * c + a' * c')
      = excitationEnergy ε G • ((u • a' + v • c) * (u • a + v • c')
          + (u • c' + v • a) * (u • c + v • a'))
        + algebraMap ℝ A (excitationEnergy ε G - ε - G) := by
  intro u v
  have ha : a * a' = a' * a + 1 := sub_eq_iff_eq_add'.mp h.comm_a
  have hc : c * c' = c' * c + 1 := sub_eq_iff_eq_add'.mp h.comm_c
  have e1 : c * a = a * c := h.a_c.eq.symm
  have e4 : c' * a' = a' * c' := h.a'_c'.eq.symm
  have hE := (excitationEnergy_pos hε hG).ne'
  have h1 : excitationEnergy ε G * (u * u + v * v) = ε + G := by
    rw [← sq, ← sq, sq_coefficientU_add_sq_coefficientV hε hG, mul_div_cancel₀ _ hE]
  have h2 : excitationEnergy ε G * (2 * (u * v)) = G := by
    rw [two_mul_coefficientU_mul_coefficientV hε hG, mul_div_cancel₀ _ hE]
  have h3 : u * u - v * v = 1 := by
    rw [← sq, ← sq, sq_coefficientU_sub_sq_coefficientV hε hG]
  have h4 : excitationEnergy ε G - ε - G = -(excitationEnergy ε G * (2 * (v * v))) := by
    linear_combination h1 - excitationEnergy ε G * h3
  have hsum : (u • a' + v • c) * (u • a + v • c') + (u • c' + v • a) * (u • c + v • a')
      = (u * u + v * v) • (a' * a + c' * c) + (2 * (u * v)) • (a * c + a' * c')
        + (2 * (v * v)) • (1 : A) := by
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, ha, hc,
      e1, e4, mul_comm v u]
    module
  rw [hsum, h4, Algebra.algebraMap_eq_smul_one]
  simp only [smul_add, smul_smul, h1, h2]
  module

/-- **Such operators exist**: the variables `x`, `y` and the derivatives `∂ₓ`, `∂_y` acting on the
polynomials in two variables. -/
theorem exists_isTwoModes :
    ∃ a a' c c' : Module.End ℝ (MvPolynomial (Fin 2) ℝ), IsTwoModes a a' c c' := by
  let D : Fin 2 → Module.End ℝ (MvPolynomial (Fin 2) ℝ) := fun i =>
    (MvPolynomial.pderiv i).toLinearMap
  let X : Fin 2 → Module.End ℝ (MvPolynomial (Fin 2) ℝ) := fun i =>
    LinearMap.mulLeft ℝ (MvPolynomial.X i)
  have hcomm : ∀ i, D i * X i - X i * D i = 1 := fun i => by
    refine LinearMap.ext fun p => ?_
    simp [D, X, mul_comm]
  have hne : ∀ i j, i ≠ j → Commute (D i) (X j) := fun i j hij => by
    refine LinearMap.ext fun p => ?_
    simp [D, X, MvPolynomial.pderiv_X_of_ne hij.symm, mul_comm]
  refine ⟨D 0, X 0, D 1, X 1, hcomm 0, hcomm 1, ?_, hne 0 1 (by decide),
    (hne 1 0 (by decide)).symm, ?_⟩
  · exact LinearMap.ext fun p => MvPolynomial.pderiv_comm 0 1 p
  · refine LinearMap.ext fun p => ?_
    exact mul_left_comm _ _ _

end PhysicsMath.CondensedMatter.Superfluidity

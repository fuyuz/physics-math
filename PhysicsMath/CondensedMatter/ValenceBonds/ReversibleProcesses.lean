module

public import PhysicsMath.CondensedMatter.ValenceBonds.RokhsarKivelson

/-!
# The Hamiltonian of a reversible process

A reversible Markov process with rates `r` and stationary weights `π > 0` gives the Hamiltonian
`H = -Π^(1/2) L Π^(-1/2)`, where `L f i = ∑ j, r i j (f j - f i)` acts on observables (the backward
generator), with the ground state `√π` (Henley; Castelnovo, Chamon, Mudry and Pujol). With the
forward generator `W = Lᵀ` of the distributions this is `H = -Π^(-1/2) W Π^(1/2)`. For constant
weights and symmetric rates it is the Hamiltonian of `RokhsarKivelson`.

## Physical assumptions
Those of `RokhsarKivelson`.

## Main definitions
- `reversibleHamiltonian r π`

## Main results
- `isSymm_reversibleHamiltonian`, `posSemidef_reversibleHamiltonian`
- `reversibleHamiltonian_mulVec_eq_zero_iff`
- `reversibleHamiltonian_of_symm`

## References
- C. L. Henley, *From classical to quantum dynamics at Rokhsar–Kivelson points*,
  J. Phys.: Condens. Matter **16**, S891 (2004), doi 10.1088/0953-8984/16/11/045
- C. Castelnovo, C. Chamon, C. Mudry, P. Pujol, *From quantum mechanics to classical statistical
  physics: Generalized Rokhsar–Kivelson Hamiltonians and the "Stochastic Matrix Form"
  decomposition*, Ann. Phys. **318**, 316 (2005), doi 10.1016/j.aop.2005.01.006
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ValenceBonds

open Matrix Finset NormedSpace PhysicsMath.Mathematics
open scoped ComplexOrder

variable {C : Type*} [Fintype C] [DecidableEq C] {w : C → C → ℝ}

/-! ### Reversible processes -/

/-- **The Hamiltonian of a reversible process**, `H = -Π^(1/2) L Π^(-1/2)`, where
`L f i = ∑ j, r i j (f j - f i)`. -/
noncomputable def reversibleHamiltonian (r : C → C → ℝ) (π : C → ℝ) : Matrix C C ℝ :=
  Matrix.of fun i j => -(√(π i) * chainGenerator r (Pi.single j 1) i) / √(π j)

variable {r : C → C → ℝ} {π : C → ℝ}

/-- `H ψ = -√π L (ψ / √π)`. -/
theorem reversibleHamiltonian_mulVec_apply (ψ : C → ℝ) (i : C) :
    (reversibleHamiltonian r π *ᵥ ψ) i
      = -(√(π i) * chainGenerator r (fun j => ψ j / √(π j)) i) := by
  have hlin : chainGenerator r (fun j => ψ j / √(π j)) i
      = ∑ j, ψ j / √(π j) * chainGenerator r (Pi.single j 1) i := by
    have h : ∀ k, ψ k / √(π k) - ψ i / √(π i)
        = ∑ j, ψ j / √(π j) * ((Pi.single j 1 : C → ℝ) k - (Pi.single j 1 : C → ℝ) i) := by
      intro k
      simp only [mul_sub, sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
        sum_ite_eq, mem_univ, ite_true]
    simp only [chainGenerator, h, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  rw [hlin, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [reversibleHamiltonian, of_apply]
  ring

variable (hrev : ∀ i j, π i * r i j = π j * r j i) (hπ : ∀ i, 0 < π i)
include hπ

/-- `⟨ψ, H ψ⟩` is the Dirichlet form of `ψ / √π`. -/
theorem dotProduct_reversibleHamiltonian (hrev : ∀ i j, π i * r i j = π j * r j i)
    (ψ : C → ℝ) :
    ψ ⬝ᵥ reversibleHamiltonian r π *ᵥ ψ = chainDirichletForm r π (fun j => ψ j / √(π j)) := by
  set f : C → ℝ := fun j => ψ j / √(π j) with hf
  have h : ∀ i, ψ i * (reversibleHamiltonian r π *ᵥ ψ) i = -(π i * f i * chainGenerator r f i) := by
    intro i
    have hs : √(π i) ≠ 0 := (Real.sqrt_pos.2 (hπ i)).ne'
    have hψ : ψ i = f i * √(π i) := by rw [hf, div_mul_cancel₀ _ hs]
    have hss : √(π i) * √(π i) = π i := Real.mul_self_sqrt (hπ i).le
    rw [reversibleHamiltonian_mulVec_apply, ← hf, hψ]
    linear_combination (-(f i * chainGenerator r f i)) * hss
  simp only [dotProduct, h, sum_neg_distrib, sum_mul_chainGenerator_self hrev, neg_neg]

include hrev

/-- **The Hamiltonian of a reversible process is symmetric.** -/
theorem isSymm_reversibleHamiltonian : (reversibleHamiltonian r π).IsSymm := by
  refine IsSymm.ext fun i j => ?_
  rcases eq_or_ne i j with rfl | h
  · rfl
  have hoff : ∀ a b : C, a ≠ b → chainGenerator r (Pi.single b 1) a = r a b := fun a b hab => by
    simp only [chainGenerator, Pi.single_eq_of_ne hab, sub_zero, Pi.single_apply, mul_ite,
      mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  simp only [reversibleHamiltonian, of_apply, hoff i j h, hoff j i h.symm]
  have si : √(π i) ≠ 0 := (Real.sqrt_pos.2 (hπ i)).ne'
  have sj : √(π j) ≠ 0 := (Real.sqrt_pos.2 (hπ j)).ne'
  have hi : √(π i) * √(π i) = π i := Real.mul_self_sqrt (hπ i).le
  have hj : √(π j) * √(π j) = π j := Real.mul_self_sqrt (hπ j).le
  rw [div_eq_div_iff si sj]
  linear_combination -(r j i) * hj + (r i j) * hi + hrev i j

/-- **`H ≥ 0`.** -/
theorem posSemidef_reversibleHamiltonian (hr : ∀ i j, i ≠ j → 0 ≤ r i j) :
    (reversibleHamiltonian r π).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun ψ => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact isSymm_reversibleHamiltonian hrev hπ
  · rw [star_trivial, dotProduct_reversibleHamiltonian hπ hrev]
    exact chainDirichletForm_nonneg (fun i => (hπ i).le) hr _

omit hrev in
/-- **`√π` is a ground state.** -/
theorem reversibleHamiltonian_mulVec_sqrt :
    reversibleHamiltonian r π *ᵥ (fun i => √(π i)) = 0 := by
  funext i
  have h : (fun j => √(π j) / √(π j)) = fun _ => (1 : ℝ) :=
    funext fun j => div_self (Real.sqrt_pos.2 (hπ j)).ne'
  rw [reversibleHamiltonian_mulVec_apply, h]
  simp [chainGenerator]

/-- **The ground states of a reversible process**: `ψ / √π` is constant on every class. -/
theorem reversibleHamiltonian_mulVec_eq_zero_iff (hr : ∀ i j, i ≠ j → 0 ≤ r i j) (ψ : C → ℝ) :
    reversibleHamiltonian r π *ᵥ ψ = 0
      ↔ ∀ i j, i ≠ j → 0 < r i j → ψ i / √(π i) = ψ j / √(π j) := by
  set f : C → ℝ := fun j => ψ j / √(π j) with hf
  change _ ↔ ∀ i j, i ≠ j → 0 < r i j → f i = f j
  constructor
  · intro h i j hij hrij
    have h0 := dotProduct_reversibleHamiltonian hπ hrev ψ
    rw [h, dotProduct_zero, ← hf, chainDirichletForm] at h0
    have hn : ∀ a b : C, 0 ≤ π a * r a b * (f b - f a) ^ 2 := fun a b => by
      rcases eq_or_ne a b with rfl | hab
      · simp
      · exact mul_nonneg (mul_nonneg (hπ a).le (hr a b hab)) (sq_nonneg _)
    have h1 : ∑ a, ∑ b, π a * r a b * (f b - f a) ^ 2 = 0 := by linarith
    rw [sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun b _ => hn a b] at h1
    have h2 := (sum_eq_zero_iff_of_nonneg fun b _ => hn i b).1 (h1 i (mem_univ _)) j (mem_univ _)
    exact (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 h2).resolve_left (mul_pos (hπ i) hrij).ne'))).symm
  · intro h
    funext i
    have h0 : chainGenerator r f i = 0 := by
      refine sum_eq_zero fun j _ => ?_
      rcases eq_or_ne i j with rfl | hij
      · rw [sub_self, mul_zero]
      rcases (hr i j hij).eq_or_lt with e | e
      · rw [← e, zero_mul]
      · rw [h i j hij e, sub_self, mul_zero]
    rw [reversibleHamiltonian_mulVec_apply, ← hf, h0, mul_zero, neg_zero, Pi.zero_apply]

omit hrev hπ in
/-- **Symmetric rates** have uniform stationary weights, and the Hamiltonian of the process is that
of Rokhsar and Kivelson. -/
theorem reversibleHamiltonian_of_symm (hs : ∀ c d, w c d = w d c) {p : ℝ} (hp : 0 < p) :
    reversibleHamiltonian w (fun _ => p) = rkHamiltonian w := by
  refine ext_of_mulVec_single fun j => funext fun i => ?_
  have h : ∀ x : C → ℝ, (reversibleHamiltonian w (fun _ => p) *ᵥ x) i
      = (rkHamiltonian w *ᵥ x) i := by
    intro x
    have hsp : √p ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    have hx : (fun k => x k / √p) = (√p)⁻¹ • x :=
      funext fun k => by rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [reversibleHamiltonian_mulVec_apply, hx, ← neg_rkHamiltonian_mulVec hs, Pi.neg_apply,
      mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_neg, neg_neg, mul_inv_cancel_left₀ hsp]
  exact h _

end PhysicsMath.CondensedMatter.ValenceBonds

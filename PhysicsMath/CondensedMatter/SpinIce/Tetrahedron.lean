module

public import PhysicsMath.StatisticalMechanics.Canonical.ThirdLaw
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Mul

/-!
# Spin ice: four spins on a tetrahedron

Four magnetic ions sit at the corners of a tetrahedron. A strong crystal field holds every moment
on the line through its corner and the centre, so that `S_i = σ_i n_i` with `σ_i = ±1`, where `n_i`
is the unit vector from corner `i` towards the centre. The axes are not parallel:
`n_i · n_j = -1/3` for `i ≠ j`. A ferromagnetic exchange `-K ∑_{i<j} S_i · S_j`, `K > 0`, therefore
equals `(K/3) ∑_{i<j} σ_i σ_j`, an antiferromagnetic coupling of the `σ_i`: it frustrates. With
the charge `q = (∑ σ_i)/2 ∈ {0, ±1, ±2}` the energy is `(2K/3)(q² - 1)`. The states of lowest
energy are the six with `q = 0`, "two spins in, two out". For `K < 0` they are the two states "all
in" and "all out".

## Physical assumptions
- Classical spins `±1` along fixed local axes (an infinitely strong easy-axis anisotropy).
- Exchange of strength `K` between all pairs of the four spins, no dipolar interaction.

## Main results
- `axis_dotProduct_axis`: `n_i · n_j = -1/3`
- `exchangeEnergy_eq`: the energy is `(2K/3)(q² - 1)`
- `mem_groundStates_iff_of_pos`, `mem_groundStates_iff_of_neg`: the ground states
- `card_chargeSq_eq`: six states have `q = 0`, eight `q = ±1`, two `q = ±2`
- `partitionFunction_exchangeEnergy`: the partition function

## References
- M. J. Harris, S. T. Bramwell, D. F. McMorrow, T. Zeiske, K. W. Godfrey, *Geometrical frustration
  in the ferromagnetic pyrochlore Ho₂Ti₂O₇*, Phys. Rev. Lett. **79**, 2554 (1997)
- S. T. Bramwell, M. J. P. Gingras, *Spin ice state in frustrated magnetic pyrochlore materials*,
  Science **294**, 1495 (2001)
-/

@[expose] public section

open Real Finset Matrix
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.CondensedMatter.SpinIce

/-- A state of the four spins of a tetrahedron; `true` means that the spin points in. -/
abbrev TetraState : Type := Fin 4 → Bool

/-- The value `σ = ±1` of a spin: `1` if it points in, `-1` if it points out. -/
def spinSign (b : Bool) : ℤ :=
  if b then 1 else -1

@[simp] theorem spinSign_not (b : Bool) : spinSign (!b) = -spinSign b := by
  cases b <;> rfl

/-- The unit vectors from the four corners `(1,1,1)`, `(1,-1,-1)`, `(-1,1,-1)`, `(-1,-1,1)` of a
tetrahedron towards its centre: the easy axes of the four spins. -/
noncomputable def axis (i : Fin 4) : Fin 3 → ℝ :=
  (-(√3)⁻¹) • (![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] : Fin 4 → Fin 3 → ℝ) i

/-- The axes are unit vectors, and two different ones have the scalar product `-1/3`. -/
theorem axis_dotProduct_axis (i j : Fin 4) :
    axis i ⬝ᵥ axis j = if i = j then 1 else -(1 / 3) := by
  have h : (√3)⁻¹ * (√3)⁻¹ = (3 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [axis, axis, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    neg_mul_neg, h]
  fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three] <;> norm_num

/-- The spin `S_i = σ_i n_i`. -/
noncomputable def spin (σ : TetraState) (i : Fin 4) : Fin 3 → ℝ :=
  (spinSign (σ i) : ℝ) • axis i

/-- The exchange energy `-K ∑_{i<j} S_i · S_j` of the tetrahedron. -/
noncomputable def exchangeEnergy (K : ℝ) (σ : TetraState) : ℝ :=
  -K * ∑ i, ∑ j with i < j, spin σ i ⬝ᵥ spin σ j

/-- The charge `q = (∑ σ_i)/2` of the tetrahedron: the number of spins pointing in, minus two. -/
def tetraCharge (σ : TetraState) : ℤ :=
  (univ.filter fun i => σ i = true).card - 2

theorem sum_spinSign (σ : TetraState) : ∑ i, spinSign (σ i) = 2 * tetraCharge σ := by
  revert σ
  decide

/-- **The exchange energy is `(2K/3)(q² - 1)`**: it only depends on the charge, and a
ferromagnetic exchange acts on the values `σ_i` as an antiferromagnetic one. -/
theorem exchangeEnergy_eq (K : ℝ) (σ : TetraState) :
    exchangeEnergy K σ = 2 * K / 3 * ((tetraCharge σ : ℝ) ^ 2 - 1) := by
  have h : ∀ i j : Fin 4, i < j → spin σ i ⬝ᵥ spin σ j
      = -(1 / 3) * ((spinSign (σ i) : ℝ) * spinSign (σ j)) := by
    intro i j hij
    rw [spin, spin, smul_dotProduct, dotProduct_smul, axis_dotProduct_axis, ite_eq_right hij.ne,
      smul_eq_mul, smul_eq_mul]
    ring
  have hpairs : ∀ a : Fin 4 → ℝ, ∑ i, ∑ j with i < j, -(1 / 3) * (a i * a j)
      = -(1 / 3) * (((∑ i, a i) ^ 2 - ∑ i, a i ^ 2) / 2) := by
    intro a
    simp only [sum_filter, Fin.sum_univ_four, Fin.reduceLT, ite_true, ite_false]
    ring
  have hsq : ∀ i, (spinSign (σ i) : ℝ) ^ 2 = 1 := fun i => by
    cases σ i <;> norm_num [spinSign]
  have hsum : ∑ i, (spinSign (σ i) : ℝ) = 2 * tetraCharge σ := by
    exact_mod_cast sum_spinSign σ
  rw [exchangeEnergy, sum_congr rfl fun i _ => sum_congr rfl fun j hj => h i j (mem_filter.1 hj).2]
  rw [hpairs, hsum, sum_congr rfl fun i _ => hsq i, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- Six states have charge zero, eight have charge `±1` and two have charge `±2`. -/
theorem card_chargeSq_eq :
    (univ.filter fun σ : TetraState => tetraCharge σ = 0).card = 6 ∧
      (univ.filter fun σ : TetraState => tetraCharge σ ^ 2 = 1).card = 8 ∧
      (univ.filter fun σ : TetraState => tetraCharge σ ^ 2 = 4).card = 2 := by
  decide

/-- The states of charge `±2` are "all in" and "all out". -/
theorem tetraCharge_sq_eq_four_iff (σ : TetraState) :
    tetraCharge σ ^ 2 = 4 ↔ (∀ i, σ i = true) ∨ ∀ i, σ i = false := by
  revert σ
  decide

/-- The charge of a tetrahedron is at most two in absolute value. -/
theorem tetraCharge_sq_le (σ : TetraState) : tetraCharge σ ^ 2 ≤ 4 := by
  revert σ
  decide

/-- **Ferromagnetic exchange**: the ground states are the six states "two in, two out". -/
theorem mem_groundStates_iff_of_pos {K : ℝ} (hK : 0 < K) (σ : TetraState) :
    σ ∈ groundStates (exchangeEnergy K) ↔ tetraCharge σ = 0 := by
  have h : ∀ τ τ' : TetraState,
      exchangeEnergy K τ ≤ exchangeEnergy K τ' ↔ tetraCharge τ ^ 2 ≤ tetraCharge τ' ^ 2 := by
    intro τ τ'
    rw [exchangeEnergy_eq, exchangeEnergy_eq, mul_le_mul_iff_of_pos_left (by positivity),
      sub_le_sub_iff_right]
    exact_mod_cast Iff.rfl
  simp only [mem_groundStates, h]
  revert σ
  decide

/-- **Antiferromagnetic exchange**: the ground states are "all in" and "all out". -/
theorem mem_groundStates_iff_of_neg {K : ℝ} (hK : K < 0) (σ : TetraState) :
    σ ∈ groundStates (exchangeEnergy K) ↔ (∀ i, σ i = true) ∨ ∀ i, σ i = false := by
  have h : ∀ τ τ' : TetraState,
      exchangeEnergy K τ ≤ exchangeEnergy K τ' ↔ tetraCharge τ' ^ 2 ≤ tetraCharge τ ^ 2 := by
    intro τ τ'
    rw [exchangeEnergy_eq, exchangeEnergy_eq,
      mul_le_mul_left_of_neg (by linarith : 2 * K / 3 < 0), sub_le_sub_iff_right]
    exact_mod_cast Iff.rfl
  simp only [mem_groundStates, h, ← tetraCharge_sq_eq_four_iff]
  exact ⟨fun h' => le_antisymm (tetraCharge_sq_le σ) (h' fun _ => true),
    fun h' τ => h' ▸ tetraCharge_sq_le τ⟩

/-- A sum over the states of a tetrahedron of a function of the square of the charge. -/
theorem sum_tetraState_of_chargeSq (f : ℤ → ℝ) :
    ∑ σ : TetraState, f (tetraCharge σ ^ 2) = 6 * f 0 + 8 * f 1 + 2 * f 4 := by
  have hmaps : ∀ σ ∈ (univ : Finset TetraState), tetraCharge σ ^ 2 ∈ ({0, 1, 4} : Finset ℤ) := by
    decide
  have hcard : (univ.filter fun σ : TetraState => tetraCharge σ ^ 2 = 0).card = 6 ∧
      (univ.filter fun σ : TetraState => tetraCharge σ ^ 2 = 1).card = 8 ∧
      (univ.filter fun σ : TetraState => tetraCharge σ ^ 2 = 4).card = 2 := by
    decide
  have h : ∀ c : ℤ, ∑ σ : TetraState with tetraCharge σ ^ 2 = c, f (tetraCharge σ ^ 2)
      = (univ.filter fun σ : TetraState => tetraCharge σ ^ 2 = c).card * f c := fun c => by
    rw [sum_congr rfl fun σ hσ => congrArg f (mem_filter.1 hσ).2, sum_const, nsmul_eq_mul]
  rw [← sum_fiberwise_of_maps_to hmaps, sum_insert (by decide), sum_insert (by decide),
    sum_singleton, h, h, h, hcard.1, hcard.2.1, hcard.2.2]
  push_cast
  ring

/-- **The partition function of a tetrahedron**: measured from the ground state, the weights of the
three kinds of states are `1`, `e^{-2βK/3}` and `e^{-8βK/3}`. -/
theorem partitionFunction_exchangeEnergy (K β : ℝ) :
    partitionFunction (exchangeEnergy K) β
      = exp (2 * β * K / 3) * (6 + 8 * exp (-(2 * β * K / 3)) + 2 * exp (-(8 * β * K / 3))) := by
  have h : ∀ σ, exp (-β * exchangeEnergy K σ)
      = (fun c : ℤ => exp (-β * (2 * K / 3 * ((c : ℝ) - 1)))) (tetraCharge σ ^ 2) := fun σ => by
    rw [exchangeEnergy_eq]
    push_cast
    rfl
  rw [partitionFunction, sum_congr rfl fun σ _ => h σ,
    sum_tetraState_of_chargeSq (fun c : ℤ => exp (-β * (2 * K / 3 * ((c : ℝ) - 1))))]
  have e0 : -β * (2 * K / 3 * (((0 : ℤ) : ℝ) - 1)) = 2 * β * K / 3 := by push_cast; ring
  have e1 : -β * (2 * K / 3 * (((1 : ℤ) : ℝ) - 1)) = 2 * β * K / 3 + -(2 * β * K / 3) := by
    push_cast; ring
  have e4 : -β * (2 * K / 3 * (((4 : ℤ) : ℝ) - 1)) = 2 * β * K / 3 + -(8 * β * K / 3) := by
    push_cast; ring
  rw [e0, e1, e4, exp_add, exp_add]
  ring

end PhysicsMath.CondensedMatter.SpinIce

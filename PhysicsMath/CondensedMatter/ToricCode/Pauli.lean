module

public import PhysicsMath.Mathematics.BinarySign
public import PhysicsMath.QuantumMechanics.ManyBody.Support

/-!
# Pauli operators of many qubits

A finite set `E` of qubits, one on every edge of a lattice. The basis states are the
configurations `σ : E → ZMod 2` of the many-body space of `QuantumMechanics/ManyBody`. For two
strings of bits `a` and `b`, `X^a` flips the qubits where `a = 1`, and `Z^b` multiplies a basis
state by `(-1)^(b·σ)`. The products `X^a Z^b` are a basis of all operators.

## Physical assumptions
None beyond the postulates of quantum mechanics.

## Main definitions
- `xOp a`, `zOp b`, `pauliOp a b = X^a Z^b`
- `pauliCoeff A a b`: the coefficient of `X^a Z^b` in `A`
- `VanishesOn a S`: the string `a` vanishes outside `S`

## Main results
- `zOp_mul_xOp`: `Z^b X^a = (-1)^(a·b) X^a Z^b`
- `trace_pauliOp`: only the identity has a trace
- `sum_pauliCoeff_smul`: every operator is `∑ c_ab X^a Z^b`
- `isSupportedOn_iff_pauliCoeff`: an operator acts on the qubits of `S` only iff `c_ab` vanishes
  unless `a` and `b` vanish outside `S`

## References
- A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Phys. 303, 2 (2003)
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.CondensedMatter.ToricCode

open PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.ManyBody

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The operators of the qubits on `E`. -/
abbrev QubitOp (E : Type*) := Op fun _ : E => ZMod 2

/-- `X^a`: flips the qubits where `a = 1`. -/
noncomputable def xOp (a : E → ZMod 2) : QubitOp E :=
  Matrix.of fun σ τ => if σ = τ + a then 1 else 0

/-- `Z^b`: the sign `(-1)^(b·σ)` in the basis of configurations. -/
noncomputable def zOp (b : E → ZMod 2) : QubitOp E := diagonal fun σ => binSign (b ⬝ᵥ σ)

/-- The product `X^a Z^b`. -/
noncomputable def pauliOp (a b : E → ZMod 2) : QubitOp E := xOp a * zOp b

theorem xOp_mulVec (a : E → ZMod 2) (ψ : (E → ZMod 2) → ℂ) (σ : E → ZMod 2) :
    (xOp a *ᵥ ψ) σ = ψ (σ + a) := by
  have h : ∀ τ : E → ZMod 2, σ = τ + a ↔ τ = σ + a := fun τ => by
    rw [add_comm τ, eq_add_binary_iff]
  simp only [mulVec, dotProduct, xOp, of_apply, h, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ, ite_true]

theorem zOp_mulVec (b : E → ZMod 2) (ψ : (E → ZMod 2) → ℂ) (σ : E → ZMod 2) :
    (zOp b *ᵥ ψ) σ = binSign (b ⬝ᵥ σ) * ψ σ :=
  mulVec_diagonal _ _ _

/-- The matrix elements of `X^a Z^b`. -/
theorem pauliOp_apply (a b σ τ : E → ZMod 2) :
    pauliOp a b σ τ = if σ = τ + a then binSign (b ⬝ᵥ τ) else 0 := by
  simp only [pauliOp, zOp, mul_diagonal, xOp, of_apply, ite_mul, one_mul, zero_mul]

omit [DecidableEq E] in
@[simp]
theorem xOp_zero : xOp (0 : E → ZMod 2) = 1 := by
  ext σ τ
  simp only [xOp, of_apply, add_zero, Matrix.one_apply]

omit [DecidableEq E] in
@[simp]
theorem zOp_zero : zOp (0 : E → ZMod 2) = 1 := by
  simp only [zOp, zero_dotProduct, AddChar.map_zero_eq_one, diagonal_one]

theorem xOp_mul (a a' : E → ZMod 2) : xOp a * xOp a' = xOp (a + a') := by
  refine ext_of_mulVec_single fun τ => funext fun σ => ?_
  rw [← mulVec_mulVec, xOp_mulVec, xOp_mulVec, xOp_mulVec, add_assoc]

theorem zOp_mul (b b' : E → ZMod 2) : zOp b * zOp b' = zOp (b + b') := by
  simp only [zOp, diagonal_mul_diagonal, add_dotProduct, AddChar.map_add_eq_mul]

/-- `Z^b X^a = (-1)^(a·b) X^a Z^b`. -/
theorem zOp_mul_xOp (a b : E → ZMod 2) :
    zOp b * xOp a = binSign (a ⬝ᵥ b) • (xOp a * zOp b) := by
  ext σ τ
  rw [Matrix.smul_apply, ← pauliOp.eq_def, pauliOp_apply, zOp, diagonal_mul, xOp, of_apply,
    smul_eq_mul]
  split_ifs with h
  · rw [h, dotProduct_add, AddChar.map_add_eq_mul, dotProduct_comm b a]
    ring
  · ring

theorem xOp_mul_self (a : E → ZMod 2) : xOp a * xOp a = 1 := by
  rw [xOp_mul, add_self_binary, xOp_zero]

theorem zOp_mul_self (b : E → ZMod 2) : zOp b * zOp b = 1 := by
  rw [zOp_mul, add_self_binary, zOp_zero]

omit [DecidableEq E] in
@[simp]
theorem conjTranspose_xOp (a : E → ZMod 2) : (xOp a)ᴴ = xOp a := by
  ext σ τ
  have h : τ = σ + a ↔ σ = τ + a := by
    rw [eq_add_binary_iff, eq_add_binary_iff σ, add_comm τ]
  simp only [conjTranspose_apply, xOp, of_apply, h, apply_ite (Star.star : ℂ → ℂ), star_one,
    star_zero]

omit [DecidableEq E] in
@[simp]
theorem conjTranspose_zOp (b : E → ZMod 2) : (zOp b)ᴴ = zOp b := by
  rw [zOp, diagonal_conjTranspose]
  exact congrArg _ (funext fun σ => star_binSign _)

/-- `X^a` is unitary. -/
theorem xOp_mem_unitary (a : E → ZMod 2) : xOp a ∈ unitary (QubitOp E) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_xOp]
  exact ⟨xOp_mul_self a, xOp_mul_self a⟩

/-- `Z^b` is unitary. -/
theorem zOp_mem_unitary (b : E → ZMod 2) : zOp b ∈ unitary (QubitOp E) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_zOp]
  exact ⟨zOp_mul_self b, zOp_mul_self b⟩

/-- `X^a Z^b` is unitary. -/
theorem pauliOp_mem_unitary (a b : E → ZMod 2) : pauliOp a b ∈ unitary (QubitOp E) :=
  mul_mem (xOp_mem_unitary a) (zOp_mem_unitary b)

/-- The product of two Pauli operators. -/
theorem pauliOp_mul (a b a' b' : E → ZMod 2) :
    pauliOp a b * pauliOp a' b' = binSign (a' ⬝ᵥ b) • pauliOp (a + a') (b + b') := by
  rw [pauliOp, pauliOp, pauliOp, mul_assoc, ← mul_assoc (zOp b), zOp_mul_xOp, smul_mul_assoc,
    mul_smul_comm, mul_assoc, zOp_mul, ← mul_assoc, xOp_mul]

/-- Two strings of Pauli matrices commute up to a sign. -/
theorem pauliOp_comm (a b a' b' : E → ZMod 2) :
    pauliOp a b * pauliOp a' b'
      = binSign (a ⬝ᵥ b' + a' ⬝ᵥ b) • (pauliOp a' b' * pauliOp a b) := by
  rw [pauliOp_mul, pauliOp_mul, smul_smul, add_comm a a', add_comm b b', AddChar.map_add_eq_mul,
    mul_right_comm, binSign_mul_self, one_mul]

/-- Only the identity has a trace: `tr (X^a Z^b) = 2^n δ_a0 δ_b0`. -/
theorem trace_pauliOp (a b : E → ZMod 2) :
    (pauliOp a b).trace = if a = 0 ∧ b = 0 then (2 : ℂ) ^ Fintype.card E else 0 := by
  have h : ∀ σ : E → ZMod 2, σ = σ + a ↔ a = 0 := fun σ => by
    rw [eq_add_binary_iff, add_self_binary]
  simp only [Matrix.trace, diag_apply, pauliOp_apply, h]
  by_cases ha : a = 0
  · have := sum_binSign_dotProduct b
    simp only [dotProduct_comm _ b] at this
    simp only [ha, ite_true, true_and, this]
  · simp only [ha, ite_false, sum_const_zero, false_and]

/-! ### Every operator is a combination of Pauli operators -/

/-- The coefficient of `X^a Z^b` in `A`. -/
noncomputable def pauliCoeff (A : QubitOp E) (a b : E → ZMod 2) : ℂ :=
  ((2 : ℂ) ^ Fintype.card E)⁻¹ * ∑ τ, binSign (b ⬝ᵥ τ) * A (τ + a) τ

/-- **The Pauli operators span all operators.** -/
theorem sum_pauliCoeff_smul (A : QubitOp E) :
    ∑ a, ∑ b, pauliCoeff A a b • pauliOp a b = A := by
  ext σ τ
  have h : ∀ a : E → ZMod 2, σ = τ + a ↔ a = τ + σ := fun a => by
    rw [eq_add_binary_iff, add_comm]
  have horth : ∀ ρ : E → ZMod 2, ∑ b : E → ZMod 2, binSign (b ⬝ᵥ ρ) * binSign (b ⬝ᵥ τ)
      = if ρ = τ then (2 : ℂ) ^ Fintype.card E else 0 := fun ρ => by
    simp only [← AddChar.map_add_eq_mul, ← dotProduct_add, sum_binSign_dotProduct]
    have : ρ + τ = 0 ↔ ρ = τ := by
      rw [eq_comm, eq_add_binary_iff, zero_add, eq_comm]
    simp only [this]
  have hsum : ∑ b, pauliCoeff A (τ + σ) b * binSign (b ⬝ᵥ τ) = A σ τ := by
    calc ∑ b, pauliCoeff A (τ + σ) b * binSign (b ⬝ᵥ τ)
        = ((2 : ℂ) ^ Fintype.card E)⁻¹ * ∑ ρ, A (ρ + (τ + σ)) ρ
            * ∑ b : E → ZMod 2, binSign (b ⬝ᵥ ρ) * binSign (b ⬝ᵥ τ) := by
          simp only [pauliCoeff, mul_assoc, ← mul_sum, sum_mul]
          rw [sum_comm]
          refine congrArg _ (sum_congr rfl fun ρ _ => ?_)
          rw [mul_sum]
          exact sum_congr rfl fun b _ => by ring
      _ = A σ τ := by
          simp only [horth, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
          rw [← add_assoc, add_self_binary, zero_add, mul_left_comm,
            inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), mul_one]
  simp only [Matrix.sum_apply, Matrix.smul_apply, pauliOp_apply, smul_eq_mul, h, mul_ite,
    mul_zero]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true, hsum]

/-! ### Supports -/

/-- The string `a` vanishes outside `S`. -/
def VanishesOn (a : E → ZMod 2) (S : Finset E) : Prop := ∀ e ∉ S, a e = 0

/-- `X^a Z^b` acts on the qubits of `S` only if `a` and `b` vanish outside `S`. -/
theorem isSupportedOn_pauliOp {S : Finset E} {a b : E → ZMod 2} (ha : VanishesOn a S)
    (hb : VanishesOn b S) : IsSupportedOn S (pauliOp a b) := by
  refine ⟨Matrix.of fun i j => if i = j + (fun e : {e // e ∈ S} => a e)
    then binSign ((fun e : {e // e ∈ S} => b e) ⬝ᵥ j) else 0, ?_⟩
  ext σ τ
  have h1 : σ = τ + a ↔ (∀ e ∉ S, σ e = τ e)
      ∧ (fun e : {e // e ∈ S} => σ e) = (fun e : {e // e ∈ S} => τ e)
        + fun e : {e // e ∈ S} => a e := by
    refine ⟨fun h => ⟨fun e he => by rw [h, Pi.add_apply, ha e he, add_zero],
      funext fun e => by rw [h]; rfl⟩, fun h => funext fun e => ?_⟩
    by_cases he : e ∈ S
    · exact congrFun h.2 ⟨e, he⟩
    · rw [Pi.add_apply, ha e he, add_zero, h.1 e he]
  have h2 : b ⬝ᵥ τ = (fun e : {e // e ∈ S} => b e) ⬝ᵥ (fun e : {e // e ∈ S} => τ e) := by
    refine Eq.trans (sum_subset (subset_univ S) fun e _ he => ?_).symm
      (sum_subtype S (fun _ => Iff.rfl) fun e => b e * τ e)
    rw [hb e he, zero_mul]
  simp only [pauliOp_apply, onSites_apply, of_apply, h1, h2, ite_and]

/-- The coefficients of an operator of the qubits in `S` vanish for strings that leave `S`. -/
theorem vanishesOn_of_pauliCoeff_ne_zero {S : Finset E} {A : QubitOp E} (hA : IsSupportedOn S A)
    {a b : E → ZMod 2} (h : pauliCoeff A a b ≠ 0) : VanishesOn a S ∧ VanishesOn b S := by
  obtain ⟨m, rfl⟩ := hA
  have ha : VanishesOn a S := by
    intro e he
    by_contra hae
    refine h ?_
    have h0 : ∀ τ : E → ZMod 2, onSites (Q := fun _ => ZMod 2) S m (τ + a) τ = 0 := fun τ => by
      rw [onSites_apply]
      exact ite_eq_right fun h' => hae (add_eq_left.1 (h' e he))
    simp only [pauliCoeff, h0, mul_zero, sum_const_zero]
  refine ⟨ha, fun e he => ?_⟩
  by_contra hbe
  have hbe1 : b e = 1 := by
    exact Fin.eq_one_of_ne_zero _ hbe
  refine h ?_
  have hflip : ∀ τ : E → ZMod 2,
      onSites (Q := fun _ => ZMod 2) S m (τ + Pi.single e 1 + a) (τ + Pi.single e 1)
        = onSites (Q := fun _ => ZMod 2) S m (τ + a) τ := by
    intro τ
    have hne : ∀ x : {x // x ∈ S}, (x : E) ≠ e := fun x hx => he (hx ▸ x.2)
    have hr : ∀ ρ : E → ZMod 2, (fun x : {x // x ∈ S} => (ρ + Pi.single e 1 : E → ZMod 2) x)
        = fun x : {x // x ∈ S} => ρ x := fun ρ => funext fun x => by
      rw [Pi.add_apply, Pi.single_eq_of_ne (hne x), add_zero]
    have hc : (∀ x ∉ S, (τ + Pi.single e 1 + a : E → ZMod 2) x
          = (τ + Pi.single e 1 : E → ZMod 2) x)
        ↔ ∀ x ∉ S, (τ + a : E → ZMod 2) x = τ x := by
      refine forall₂_congr fun x _ => ?_
      simp only [Pi.add_apply, add_right_comm (τ x), add_left_inj]
    rw [onSites_apply, onSites_apply, add_right_comm τ, hr, hr, add_right_comm τ]
    exact ite_congr (propext hc) (fun _ => rfl) fun _ => rfl
  have hodd : ∑ τ, binSign (b ⬝ᵥ τ) * onSites (Q := fun _ => ZMod 2) S m (τ + a) τ = 0 := by
    have hs : ∑ τ, binSign (b ⬝ᵥ τ) * onSites (Q := fun _ => ZMod 2) S m (τ + a) τ
        = ∑ τ : E → ZMod 2, -(binSign (b ⬝ᵥ τ)
            * onSites (Q := fun _ => ZMod 2) S m (τ + a) τ) := by
      refine ((Equiv.sum_comp (Equiv.addRight (Pi.single e 1 : E → ZMod 2)) _).symm).trans
        (sum_congr rfl fun τ _ => ?_)
      simp only [Equiv.coe_addRight, hflip, dotProduct_add, dotProduct_single, mul_one, hbe1,
        AddChar.map_add_eq_mul, binSign_one, mul_neg_one, neg_mul]
    rw [sum_neg_distrib] at hs
    exact CharZero.eq_neg_self_iff.1 hs
  rw [pauliCoeff, hodd, mul_zero]

/-- **Support**: `A` acts on the qubits of `S` only iff it is a combination of the `X^a Z^b` with
`a` and `b` vanishing outside `S`. -/
theorem isSupportedOn_iff_pauliCoeff {S : Finset E} {A : QubitOp E} :
    IsSupportedOn S A ↔ ∀ a b, pauliCoeff A a b ≠ 0 → VanishesOn a S ∧ VanishesOn b S := by
  refine ⟨fun hA a b => vanishesOn_of_pauliCoeff_ne_zero hA, fun h => ?_⟩
  rw [← sum_pauliCoeff_smul A]
  refine .sum fun a _ => .sum fun b _ => ?_
  by_cases hc : pauliCoeff A a b = 0
  · rw [hc, zero_smul]
    exact .zero
  · exact (isSupportedOn_pauliOp (h a b hc).1 (h a b hc).2).smul _

end PhysicsMath.CondensedMatter.ToricCode

module

public import PhysicsMath.CondensedMatter.QuantumSpins.Heisenberg
public import PhysicsMath.QuantumMechanics.ManyBody.FiniteSizeCriterion.SiteProducts
public import PhysicsMath.QuantumMechanics.MagneticResonance.InductionSignal

/-!
# The second moment of dipolar broadening (Van Vleck)

`N` spins `½` of a solid interact by the secular part of the dipole interaction,
`V = ∑_{x<y} b_xy (3 S_x^z S_y^z - S_x · S_y)`. The second moment of the line of the transverse
magnetization `S = ∑ S_x^x` is

`M₂ = (9 / (2N)) ∑_{x<y} b_xy²`.

An exchange interaction `∑ J_xy S_x · S_y` in addition does not change it.

## Inputs
The form of the secular dipole interaction (the part that commutes with a strong static field)
and the exchange interaction are inputs; the couplings `b` and `J` are arbitrary.

## Main definitions
- `dipolarInteraction b`, `dipolarHamiltonian b hb J`

## Main results
- `commutator_dipolar`: `[H, S] = 3i ∑ b_xy S_x^y S_y^z`
- `trace_totalSpin_sq`: `Tr S² = N 2^N / 4`
- `secondMoment_dipolar`: **Van Vleck's second moment**

## Not covered
The fourth moment and exchange narrowing; spins larger than `½`; spin diffusion.

## References
- J. H. Van Vleck, *The Dipolar Broadening of Magnetic Resonance Lines in Crystals*,
  Phys. Rev. **74**, 1168 (1948)
-/

@[expose] public section

open Matrix Finset Complex

namespace PhysicsMath.QuantumMechanics.MagneticResonance

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.CondensedMatter.QuantumSpins
  PhysicsMath.Mathematics

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {b : Λ → Λ → ℝ}

/-- **The secular dipole interaction** `∑_{x<y} b_xy (3 S_x^z S_y^z - S_x · S_y)`, written as half
of the sum over ordered pairs of a symmetric coupling that vanishes on the diagonal. -/
noncomputable def dipolarInteraction (b : Λ → Λ → ℝ) : SpinOp Λ 1 :=
  ∑ x, ∑ y, ((b x y / 2 : ℝ) : ℂ) • ((3 : ℂ) • (spin 1 x 2 * spin 1 y 2) - spinDot 1 x y)

private theorem isHermitian_spin_mul (x y : Λ) (a c : Fin 3) (h : x ≠ y) :
    (spin 1 x a * spin 1 y c)ᴴ = spin 1 x a * spin 1 y c := by
  rw [conjTranspose_mul, (isHermitian_spin 1 x a).eq, (isHermitian_spin 1 y c).eq]
  exact (spin_commute 1 h a c).eq.symm

/-- The dipole interaction is Hermitian. -/
theorem isHermitian_dipolarInteraction (h0 : ∀ x, b x x = 0) :
    (dipolarInteraction b).IsHermitian := by
  change (dipolarInteraction b)ᴴ = dipolarInteraction b
  simp only [dipolarInteraction, conjTranspose_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rcases eq_or_ne x y with rfl | h
  · simp [h0]
  · rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_smul,
      isHermitian_spin_mul x y 2 2 h, (isHermitian_spinDot 1 x y).eq]
    simp only [Complex.star_def, conj_ofReal, map_ofNat]

/-- The Hamiltonian of dipole and exchange interaction. -/
noncomputable def dipolarHamiltonian (b : Λ → Λ → ℝ) (h0 : ∀ x, b x x = 0) (J : Λ → Λ → ℝ) :
    selfAdjoint (SpinOp Λ 1) :=
  ⟨dipolarInteraction b + CondensedMatter.QuantumSpins.heisenberg 1 J,
    (isHermitian_dipolarInteraction h0).add (isHermitian_heisenberg 1 J)⟩

/-- `[S_x^z, S^x] = i S_x^y` for the total spin `S`. -/
private theorem spin_two_commutator (x : Λ) :
    spin 1 x 2 * totalSpin 1 univ 0 - totalSpin 1 univ 0 * spin 1 x 2 = I • spin 1 x 1 := by
  rw [← neg_sub, totalSpin_lie_spin 1 (mem_univ x), neg_sub, spin_lie₂₀]

/-- **The commutator of the Hamiltonian with the magnetization**: only the `zz` part of the dipole
interaction contributes. -/
theorem commutator_dipolar (hb : ∀ x y, b x y = b y x) (h0 : ∀ x, b x x = 0) (J : Λ → Λ → ℝ) :
    (dipolarHamiltonian b h0 J).1 * totalSpin 1 univ 0
        - totalSpin 1 univ 0 * (dipolarHamiltonian b h0 J).1
      = (3 * I) • ∑ x, ∑ y, (b x y : ℂ) • (spin 1 x 1 * spin 1 y 2) := by
  set S : SpinOp Λ 1 := totalSpin 1 univ 0 with hS
  have hex : CondensedMatter.QuantumSpins.heisenberg 1 J * S
      = S * CondensedMatter.QuantumSpins.heisenberg 1 J :=
    (totalSpin_commute_heisenberg 1 J 0).eq.symm
  have hdot : ∀ x y : Λ, spinDot 1 x y * S = S * spinDot 1 x y := fun x y =>
    (totalSpin_commute_spinDot 1 0 x y).eq.symm
  have hzz : ∀ x y : Λ, spin 1 x 2 * spin 1 y 2 * S - S * (spin 1 x 2 * spin 1 y 2)
      = I • (spin 1 x 2 * spin 1 y 1) + I • (spin 1 x 1 * spin 1 y 2) := by
    intro x y
    rw [← mul_smul_comm, ← smul_mul_assoc, ← spin_two_commutator x, ← spin_two_commutator y, ← hS]
    noncomm_ring
  have hterm : ∀ x y : Λ,
      ((b x y / 2 : ℝ) : ℂ) • ((3 : ℂ) • (spin 1 x 2 * spin 1 y 2) - spinDot 1 x y) * S
        - S * (((b x y / 2 : ℝ) : ℂ) • ((3 : ℂ) • (spin 1 x 2 * spin 1 y 2) - spinDot 1 x y))
      = (3 * I / 2) • ((b x y : ℂ) • (spin 1 x 2 * spin 1 y 1))
        + (3 * I / 2) • ((b x y : ℂ) • (spin 1 x 1 * spin 1 y 2)) := by
    intro x y
    have e : ((b x y / 2 : ℝ) : ℂ) • ((3 : ℂ) • (spin 1 x 2 * spin 1 y 2) - spinDot 1 x y) * S
          - S * (((b x y / 2 : ℝ) : ℂ) • ((3 : ℂ) • (spin 1 x 2 * spin 1 y 2) - spinDot 1 x y))
        = ((b x y / 2 : ℝ) : ℂ) • ((3 : ℂ) • (spin 1 x 2 * spin 1 y 2 * S
          - S * (spin 1 x 2 * spin 1 y 2))) := by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul, mul_sub, smul_mul_assoc,
        mul_smul_comm, hdot, sub_sub_sub_cancel_right, ← smul_sub]
    rw [e, hzz]
    push_cast
    module
  have hswap : ∑ x, ∑ y, (b x y : ℂ) • (spin 1 x 2 * spin 1 y 1)
      = ∑ x, ∑ y, (b x y : ℂ) • (spin 1 x 1 * spin 1 y 2) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rcases eq_or_ne x y with rfl | h
    · simp [h0]
    · rw [hb y x, (spin_commute 1 h.symm 2 1).eq]
  change (dipolarInteraction b + CondensedMatter.QuantumSpins.heisenberg 1 J) * S
    - S * (dipolarInteraction b + CondensedMatter.QuantumSpins.heisenberg 1 J) = _
  rw [add_mul, mul_add, hex, add_sub_add_right_eq_sub, dipolarInteraction, sum_mul, mul_sum,
    ← sum_sub_distrib]
  simp only [sum_mul, mul_sum, ← sum_sub_distrib, hterm, sum_add_distrib, ← smul_sum]
  rw [hswap, ← add_smul]
  congr 1
  ring

/-! ### Traces -/

/-- The matrix `M` at the site `x`, as a product operator. -/
private theorem spin_eq_siteProduct (x : Λ) (a : Fin 3) :
    spin 1 x a = siteProduct (Function.update (fun _ => 1) x (spinMatrix 1 a)) :=
  (siteProduct_update_one x _).symm

private theorem trace_spinMatrix_one (a : Fin 3) : (spinMatrix 1 a).trace = 0 := by
  rw [spinMatrix_one_eq_pauli, trace_smul]
  fin_cases a <;> simp [pauliSigma, trace_fin_two]

private theorem spinMatrix_one_mul_self (a : Fin 3) :
    spinMatrix 1 a * spinMatrix 1 a = (4⁻¹ : ℂ) • 1 := by
  rw [spinMatrix_one_eq_pauli, smul_mul_smul_comm, pauliSigma_mul_self]
  norm_num

/-- `Tr S_x^a S_y^a = δ_xy 2^N / 4`. -/
private theorem trace_spin_mul_spin (x y : Λ) (a : Fin 3) :
    (spin 1 x a * spin 1 y a).trace
      = if x = y then (2 : ℂ) ^ Fintype.card Λ / 4 else 0 := by
  rw [spin_eq_siteProduct, spin_eq_siteProduct, siteProduct_mul, trace_siteProduct]
  split_ifs with h
  · subst h
    have e : ∀ z, (Function.update (fun _ => 1) x (spinMatrix 1 a) z
          * Function.update (fun _ => 1) x (spinMatrix 1 a) z : Matrix (Fin 2) (Fin 2) ℂ).trace
        = 2 * if z = x then 4⁻¹ else 1 := by
      intro z
      rcases eq_or_ne z x with rfl | hz
      · rw [Function.update_self, spinMatrix_one_mul_self, trace_smul, trace_one, ite_eq_left rfl]
        simp [mul_comm]
      · rw [Function.update_of_ne hz, one_mul, trace_one, ite_eq_right hz]
        simp
    simp only [e, prod_mul_distrib, prod_const, card_univ, prod_ite_eq', mem_univ, ite_true,
      div_eq_mul_inv]
  · refine prod_eq_zero (mem_univ x) ?_
    rw [Function.update_self, Function.update_of_ne h, mul_one, trace_spinMatrix_one]

/-- **`Tr S² = N 2^N / 4`** for the total spin `S` along any axis. -/
theorem trace_totalSpin_sq (a : Fin 3) :
    (totalSpin (Λ := Λ) 1 univ a * totalSpin 1 univ a).trace
      = (Fintype.card Λ : ℂ) * 2 ^ Fintype.card Λ / 4 := by
  simp only [totalSpin, sum_mul_sum, trace_sum, trace_spin_mul_spin, sum_ite_eq, mem_univ,
    ite_true, sum_const, card_univ, nsmul_eq_mul, mul_div_assoc]

private theorem trace_four (x y x' y' : Λ) (h : x ≠ y) (h' : x' ≠ y') :
    (spin 1 x 1 * spin 1 y 2 * (spin 1 x' 1 * spin 1 y' 2)).trace
      = if x = x' ∧ y = y' then (2 : ℂ) ^ Fintype.card Λ / 16 else 0 := by
  simp only [spin_eq_siteProduct, siteProduct_mul, trace_siteProduct]
  split_ifs with hc
  · obtain ⟨rfl, rfl⟩ := hc
    have e : ∀ z, (Function.update (fun _ => 1) x (spinMatrix 1 1) z
          * Function.update (fun _ => 1) y (spinMatrix 1 2) z
          * (Function.update (fun _ => 1) x (spinMatrix 1 1) z
            * Function.update (fun _ => 1) y (spinMatrix 1 2) z)
            : Matrix (Fin 2) (Fin 2) ℂ).trace
        = 2 * (if z = x then 4⁻¹ else 1) * if z = y then 4⁻¹ else 1 := by
      intro z
      rcases eq_or_ne z x with rfl | hzx
      · rw [Function.update_self, Function.update_of_ne h, mul_one, spinMatrix_one_mul_self,
          trace_smul, trace_one, ite_eq_left rfl, ite_eq_right h]
        simp [mul_comm]
      rcases eq_or_ne z y with rfl | hzy
      · rw [Function.update_self, Function.update_of_ne hzx, one_mul, spinMatrix_one_mul_self,
          trace_smul, trace_one, ite_eq_right hzx, ite_eq_left rfl]
        simp [mul_comm]
      · rw [Function.update_of_ne hzx, Function.update_of_ne hzy, ite_eq_right hzx,
          ite_eq_right hzy]
        simp
    simp only [e, prod_mul_distrib, prod_const, card_univ, prod_ite_eq', mem_univ, ite_true]
    ring
  · -- some site carries a single Pauli matrix
    rcases eq_or_ne x x' with rfl | hx
    · have hy : y ≠ y' := fun hy => hc ⟨rfl, hy⟩
      refine prod_eq_zero (mem_univ y) ?_
      rw [Function.update_of_ne h.symm, Function.update_self, Function.update_of_ne hy, one_mul,
        mul_one, mul_one, trace_spinMatrix_one]
    · refine prod_eq_zero (mem_univ x) ?_
      rw [Function.update_self, Function.update_of_ne h, Function.update_of_ne hx, mul_one,
        one_mul]
      rcases eq_or_ne x y' with rfl | hy'
      · rw [Function.update_self, spinMatrix_one_eq_pauli, spinMatrix_one_eq_pauli,
          smul_mul_smul_comm, trace_smul, pauliSigma_one_mul_two, trace_smul]
        simp [pauliSigma, trace_fin_two]
      · rw [Function.update_of_ne hy', mul_one, trace_spinMatrix_one]

private theorem trace_sq_yz (h0 : ∀ x, b x x = 0) :
    ((∑ x, ∑ y, (b x y : ℂ) • (spin 1 x 1 * spin 1 y 2))
        * ∑ x, ∑ y, (b x y : ℂ) • (spin 1 x 1 * spin 1 y 2)).trace
      = (2 : ℂ) ^ Fintype.card Λ / 16 * ∑ x, ∑ y, (b x y : ℂ) ^ 2 := by
  have hterm : ∀ x y x' y' : Λ, (b x y : ℂ) * (b x' y' : ℂ)
        * (spin 1 x 1 * spin 1 y 2 * (spin 1 x' 1 * spin 1 y' 2)).trace
      = if x = x' then (if y = y' then
          (2 : ℂ) ^ Fintype.card Λ / 16 * (b x y : ℂ) ^ 2 else 0) else 0 := by
    intro x y x' y'
    rcases eq_or_ne x y with rfl | h
    · simp [h0]
    rcases eq_or_ne x' y' with rfl | h'
    · rw [h0, ofReal_zero, mul_zero, zero_mul, eq_comm, ite_eq_right_iff]
      intro hx
      rw [ite_eq_right_iff]
      intro hy
      exact absurd (hx.trans hy.symm) h
    rw [trace_four x y x' y' h h', ite_and]
    split_ifs with hx hy
    · subst hx hy
      ring
    all_goals simp
  rw [mul_sum]
  simp only [sum_mul, mul_sum, trace_sum, smul_mul_smul_comm, trace_smul, smul_eq_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [hterm, sum_ite_irrel, sum_const_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]

/-- **Van Vleck's second moment** `M₂ = (9/(2N)) ∑_{x<y} b_xy²`, here as a sum over the ordered
pairs. The exchange interaction `J` does not enter. -/
theorem secondMoment_dipolar (hb : ∀ x y, b x y = b y x) (h0 : ∀ x, b x x = 0)
    (J : Λ → Λ → ℝ) :
    secondMoment (dipolarHamiltonian b h0 J) (totalSpin 1 univ 0)
      = 9 / (4 * Fintype.card Λ) * ∑ x, ∑ y, b x y ^ 2 := by
  rcases isEmpty_or_nonempty Λ with h | h
  · simp [secondMoment, totalSpin]
  have hN : (Fintype.card Λ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h2 : (2 : ℝ) ^ Fintype.card Λ ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnum : (((dipolarHamiltonian b h0 J).1 * totalSpin 1 univ 0
          - totalSpin 1 univ 0 * (dipolarHamiltonian b h0 J).1)
        * ((dipolarHamiltonian b h0 J).1 * totalSpin 1 univ 0
          - totalSpin 1 univ 0 * (dipolarHamiltonian b h0 J).1)).trace
      = ((-(9 * 2 ^ Fintype.card Λ / 16 * ∑ x, ∑ y, b x y ^ 2) : ℝ) : ℂ) := by
    rw [commutator_dipolar hb h0 J, smul_mul_smul_comm, trace_smul, trace_sq_yz h0, smul_eq_mul]
    push_cast
    linear_combination (9 * (2 : ℂ) ^ Fintype.card Λ / 16
      * ∑ x, ∑ y, (b x y : ℂ) ^ 2) * I_sq
  have hden : (totalSpin (Λ := Λ) 1 univ 0 * totalSpin 1 univ 0).trace
      = ((Fintype.card Λ * 2 ^ Fintype.card Λ / 4 : ℝ) : ℂ) := by
    rw [trace_totalSpin_sq]
    push_cast
    rfl
  rw [secondMoment, hnum, hden, ofReal_re, ofReal_re, neg_neg]
  field_simp
  ring

end PhysicsMath.QuantumMechanics.MagneticResonance

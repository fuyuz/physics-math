module

public import PhysicsMath.QuantumMechanics.MagneticResonance.VanVleck

/-!
# A solid with the `S^z S^z` interaction: the exact signal

For `N` spins `½` with `V = ∑_{x<y} b_xy S_x^z S_y^z` the free induction signal of the transverse
magnetization is exactly

`G t = (1/N) ∑_x ∏_{y ≠ x} cos (b_xy t / 2)`.

Every spin sees the fields of all others, which are up or down with equal probability. A `π` turn
of all spins about the axis of the magnetization leaves the interaction unchanged, so that it does
**not** refocus: the "echo" at `2τ` is `G (2τ)`, in contrast to Hahn's echo of static fields
(`Echoes.lean`).

## Inputs
The interaction is an input: it is the `zz` part of the dipole coupling between unlike spins.

## Main definitions
- `isingHamiltonian b`, `piTurn`

## Main results
- `inductionSignal_ising`: **the exact signal**
- `piTurn_commute_ising`, `echo_ising`: **the pulse does not refocus**

## References
- J. H. Van Vleck, *The Dipolar Broadening of Magnetic Resonance Lines in Crystals*,
  Phys. Rev. **74**, 1168 (1948)
- E. L. Hahn, *Spin Echoes*, Phys. Rev. **80**, 580 (1950)
-/

@[expose] public section

open Matrix Finset Complex
open scoped Matrix.Norms.L2Operator

namespace PhysicsMath.QuantumMechanics.MagneticResonance

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.CondensedMatter.QuantumSpins
  PhysicsMath.Mathematics

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {b : Λ → Λ → ℝ}

/-- The value `±½` of `S^z` in the basis state `k`. -/
noncomputable def spinValue (k : Fin 2) : ℝ := 1 / 2 - (k : ℕ)

/-- The energy of a configuration of the spins along the axis of the field. -/
noncomputable def isingEnergy (b : Λ → Λ → ℝ) (σ : Λ → Fin 2) : ℝ :=
  ∑ x, ∑ y, b x y / 2 * (spinValue (σ x) * spinValue (σ y))

/-- **The interaction** `∑_{x<y} b_xy S_x^z S_y^z`: diagonal in the basis of `S^z`. -/
noncomputable def isingHamiltonian (b : Λ → Λ → ℝ) : selfAdjoint (SpinOp Λ 1) :=
  ⟨diagonal fun σ => (isingEnergy b σ : ℂ), by
    rw [selfAdjoint.mem_iff, star_eq_conjTranspose, diagonal_conjTranspose]
    exact congrArg _ (funext fun σ => conj_ofReal _)⟩

/-- `isingHamiltonian b` is the sum of the products of the spin components, for a coupling that
vanishes on the diagonal. -/
theorem coe_isingHamiltonian (b : Λ → Λ → ℝ) :
    (isingHamiltonian b).1 = ∑ x, ∑ y, ((b x y / 2 : ℝ) : ℂ) • (spin 1 x 2 * spin 1 y 2) := by
  change diagonal (fun σ => (isingEnergy b σ : ℂ)) = _
  ext σ τ
  simp only [spin_two_eq_diagonal, diagonal_mul_diagonal, Matrix.sum_apply, Matrix.smul_apply,
    diagonal_apply, smul_eq_mul]
  split_ifs with h
  · simp only [isingEnergy, spinValue, Nat.cast_one]
    push_cast
    rfl
  · simp

/-- The matrix elements of the Heisenberg evolution. -/
private theorem heisenberg_ising_apply (t : ℝ) (A : SpinOp Λ 1) (σ τ : Λ → Fin 2) :
    ManyBody.heisenberg (isingHamiltonian b) t A σ τ
      = cexp (t * I * isingEnergy b σ) * A σ τ * cexp (-(t * I * isingEnergy b τ)) := by
  have hp : (propagator (isingHamiltonian b) t : SpinOp Λ 1)
      = diagonal fun σ => cexp (t * I * isingEnergy b σ) := by
    have h : t • (I • (isingHamiltonian b).1)
        = diagonal fun σ => (t : ℂ) * I * isingEnergy b σ := by
      change t • (I • diagonal fun σ => (isingEnergy b σ : ℂ)) = _
      rw [← diagonal_smul, ← diagonal_smul]
      refine congrArg _ (funext fun σ => ?_)
      simp only [Pi.smul_apply, smul_eq_mul, real_smul]
      ring
    rw [coe_propagator, h, Matrix.exp_diagonal]
    refine congrArg _ (funext fun σ => ?_)
    rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  rw [heisenberg_apply, hp, star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal,
    diagonal_mul]
  refine congrArg _ ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj]
  simp [conj_ofReal]

/-- The configuration with the spin at `x` turned over. -/
private def flipAt (x : Λ) (σ : Λ → Fin 2) : Λ → Fin 2 := Function.update σ x (σ x).rev

private theorem spinMatrix_zero_apply (i j : Fin 2) :
    spinMatrix 1 0 i j = if j = i.rev then 2⁻¹ else 0 := by
  rw [spinMatrix_one_eq_pauli]
  fin_cases i <;> fin_cases j <;> simp [pauliSigma, Fin.rev]

private theorem spin_zero_apply (x : Λ) (σ τ : Λ → Fin 2) :
    spin 1 x 0 σ τ = if τ = flipAt x σ then 2⁻¹ else 0 := by
  have h : (τ = flipAt x σ) ↔ τ x = (σ x).rev ∧ ∀ y, y ≠ x → σ y = τ y := by
    constructor
    · rintro rfl
      exact ⟨Function.update_self .., fun y hy => (Function.update_of_ne hy ..).symm⟩
    · rintro ⟨h1, h2⟩
      funext y
      rcases eq_or_ne y x with rfl | hy
      · rw [flipAt, Function.update_self, h1]
      · rw [flipAt, Function.update_of_ne hy, h2 y hy]
  rw [spin, onSite_apply, spinMatrix_zero_apply]
  simp only [h, ite_and]
  split_ifs <;> rfl

/-- The total spin has the entry `½` between configurations that differ at one site. -/
private theorem totalSpin_zero_apply (σ τ : Λ → Fin 2) :
    totalSpin 1 univ 0 σ τ = ∑ x, if τ = flipAt x σ then (2⁻¹ : ℂ) else 0 := by
  simp only [totalSpin, Matrix.sum_apply, spin_zero_apply]

private theorem trace_mul_totalSpin (A : SpinOp Λ 1) :
    (A * totalSpin 1 univ 0).trace = ∑ x, ∑ σ, A σ (flipAt x σ) * 2⁻¹ := by
  have hflip : ∀ (x : Λ) (σ τ : Λ → Fin 2), σ = flipAt x τ ↔ τ = flipAt x σ := by
    have h : ∀ (x : Λ) (σ : Λ → Fin 2), flipAt x (flipAt x σ) = σ := fun x σ => by
      rw [flipAt, flipAt, Function.update_self, Function.update_idem, Fin.rev_rev,
        Function.update_eq_self]
    exact fun x σ τ => ⟨fun e => by rw [e, h], fun e => by rw [e, h]⟩
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, totalSpin_zero_apply, mul_sum, mul_ite,
    mul_zero]
  have h : ∀ σ : Λ → Fin 2, ∑ τ, ∑ x, (if σ = flipAt x τ then A σ τ * 2⁻¹ else 0)
      = ∑ x, A σ (flipAt x σ) * 2⁻¹ := fun σ => by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp only [hflip x σ, sum_ite_eq', mem_univ, ite_true]
  simp only [h]
  exact sum_comm

/-- Turning the spin at `x` changes the energy by the field of the other spins. -/
private theorem isingEnergy_sub_flipAt (hb : ∀ x y, b x y = b y x) (h0 : ∀ x, b x x = 0) (x : Λ)
    (σ : Λ → Fin 2) :
    isingEnergy b σ - isingEnergy b (flipAt x σ)
      = 2 * spinValue (σ x) * ∑ y, b x y * spinValue (σ y) := by
  have hrev : spinValue (σ x).rev = -spinValue (σ x) := by
    obtain ⟨k, hk⟩ : ∃ k, σ x = k := ⟨_, rfl⟩
    rw [hk]
    fin_cases k <;> norm_num [spinValue, Fin.rev]
  set d : Λ → ℝ := fun y => spinValue (σ y) - spinValue (flipAt x σ y) with hd
  have hdne : ∀ y, y ≠ x → d y = 0 := fun y hy => by
    simp only [hd, flipAt, Function.update_of_ne hy, sub_self]
  have hdx : d x = 2 * spinValue (σ x) := by
    simp only [hd, flipAt, Function.update_self, hrev]
    ring
  have hfl : ∀ y, spinValue (flipAt x σ y) = spinValue (σ y) - d y := fun y => by
    simp only [hd, sub_sub_cancel]
  have hsum : ∀ f : Λ → ℝ, ∑ y, f y * d y = f x * d x := fun f =>
    sum_eq_single x (fun y _ hy => by rw [hdne y hy, mul_zero]) (by simp)
  have hterm : ∀ y z, b y z / 2 * (spinValue (σ y) * spinValue (σ z))
        - b y z / 2 * (spinValue (flipAt x σ y) * spinValue (flipAt x σ z))
      = b y z / 2 * spinValue (σ y) * d z + b y z / 2 * spinValue (σ z) * d y
        - b y z / 2 * d y * d z := fun y z => by
    rw [hfl y, hfl z]
    ring
  have h1 : ∑ y, ∑ z, b y z / 2 * spinValue (σ y) * d z
      = (∑ y, b x y * spinValue (σ y)) / 2 * d x := by
    simp only [hsum, ← sum_mul, sum_div]
    refine congrArg₂ _ (sum_congr rfl fun y _ => ?_) rfl
    rw [hb y x]
    ring
  have h2 : ∑ y, ∑ z, b y z / 2 * spinValue (σ z) * d y
      = (∑ y, b x y * spinValue (σ y)) / 2 * d x := by
    rw [← h1, sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    rw [hb]
  have h3 : ∑ y, ∑ z, b y z / 2 * d y * d z = 0 := by
    refine sum_eq_zero fun y _ => ?_
    rw [hsum]
    rcases eq_or_ne y x with rfl | hy
    · rw [h0, zero_div, zero_mul, zero_mul]
    · rw [hdne y hy, mul_zero, zero_mul]
  simp only [isingEnergy, ← sum_sub_distrib, hterm]
  simp only [sum_sub_distrib, sum_add_distrib, h1, h2, h3, sub_zero, hdx]
  ring

/-- The sum over all configurations of the phase of the local field. -/
private theorem sum_cexp_field (b : Λ → Λ → ℝ) (x : Λ) (t : ℝ) :
    ∑ σ : Λ → Fin 2, cexp (t * I * ∑ y, b x y * spinValue (σ y))
      = 2 ^ Fintype.card Λ * ∏ y, (Real.cos (b x y * t / 2) : ℂ) := by
  have h1 : ∀ σ : Λ → Fin 2, cexp (t * I * ∑ y, b x y * spinValue (σ y))
      = ∏ y, cexp (t * I * (b x y * spinValue (σ y))) := fun σ => by
    rw [← Complex.exp_sum, ofReal_sum, mul_sum]
    simp only [ofReal_mul]
  have h2 : ∀ y, ∑ k : Fin 2, cexp (t * I * (b x y * spinValue k))
      = 2 * (Real.cos (b x y * t / 2) : ℂ) := fun y => by
    rw [Fin.sum_univ_two, ofReal_cos, Complex.two_cos]
    refine congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_) <;>
      (simp only [spinValue, Fin.val_zero, Fin.val_one]; push_cast; ring)
  simp only [h1]
  rw [← Fintype.prod_sum fun y (k : Fin 2) => cexp (t * I * (b x y * spinValue k))]
  simp only [h2, prod_mul_distrib, prod_const, card_univ]

/-- **The exact free induction signal** of the `S^z S^z` interaction:
`G t = (1/N) ∑_x ∏_y cos (b_xy t / 2)`, where the factor of `y = x` is `1`. -/
theorem inductionSignal_ising (hb : ∀ x y, b x y = b y x) (h0 : ∀ x, b x x = 0)
    (t : ℝ) :
    inductionSignal (isingHamiltonian b) (totalSpin 1 univ 0) t
      = (∑ x, ∏ y, Real.cos (b x y * t / 2)) / Fintype.card Λ := by
  rcases isEmpty_or_nonempty Λ with h | h
  · simp [inductionSignal, totalSpin]
  have hN : (Fintype.card Λ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h2 : (2 : ℝ) ^ Fintype.card Λ ≠ 0 := pow_ne_zero _ two_ne_zero
  have hden : (totalSpin (Λ := Λ) 1 univ 0 * totalSpin 1 univ 0).trace.re
      = (Fintype.card Λ : ℝ) * 2 ^ Fintype.card Λ / 4 := by
    have h : (totalSpin (Λ := Λ) 1 univ 0 * totalSpin 1 univ 0).trace
        = ((Fintype.card Λ * 2 ^ Fintype.card Λ / 4 : ℝ) : ℂ) := by
      rw [trace_totalSpin_sq]
      push_cast
      rfl
    rw [h, ofReal_re]
  have hentry : ∀ (x : Λ) (σ : Λ → Fin 2),
      (ManyBody.heisenberg (isingHamiltonian b) t (totalSpin 1 univ 0) σ (flipAt x σ) * 2⁻¹).re
        = (cexp (t * I * ∑ y, b x y * spinValue (σ y))).re / 4 := by
    intro x σ
    have hS : totalSpin 1 univ 0 σ (flipAt x σ) = 2⁻¹ := by
      rw [totalSpin_zero_apply, sum_eq_single x, ite_eq_left rfl]
      · intro y _ hy
        refine ite_eq_right fun e => ?_
        have h := congrFun e x
        rw [flipAt, flipAt, Function.update_self, Function.update_of_ne hy.symm] at h
        exact (by decide : ∀ k : Fin 2, k.rev ≠ k) _ h
      · simp
    have hφ : cexp (t * I * isingEnergy b σ) * cexp (-(t * I * isingEnergy b (flipAt x σ)))
        = cexp (((t * (2 * spinValue (σ x) * ∑ y, b x y * spinValue (σ y)) : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add, ← isingEnergy_sub_flipAt hb h0]
      push_cast
      ring_nf
    have e : ManyBody.heisenberg (isingHamiltonian b) t (totalSpin 1 univ 0) σ (flipAt x σ) * 2⁻¹
        = cexp (((t * (2 * spinValue (σ x) * ∑ y, b x y * spinValue (σ y)) : ℝ) : ℂ) * I)
          / ((4 : ℝ) : ℂ) := by
      rw [heisenberg_ising_apply, hS, ← hφ]
      push_cast
      ring
    have e' : (t : ℂ) * I * ((∑ y, b x y * spinValue (σ y) : ℝ) : ℂ)
        = ((t * ∑ y, b x y * spinValue (σ y) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [e, div_ofReal_re, e', exp_ofReal_mul_I_re, exp_ofReal_mul_I_re]
    -- the cosine does not see the sign of the spin at `x`
    have hs : spinValue (σ x) = 1 / 2 ∨ spinValue (σ x) = -(1 / 2) := by
      obtain ⟨k, hk⟩ : ∃ k, σ x = k := ⟨_, rfl⟩
      rw [hk]
      fin_cases k
      · left; norm_num [spinValue]
      · right; norm_num [spinValue]
    rcases hs with h | h <;> rw [h]
    · exact congrArg (fun a => Real.cos a / 4) (by ring)
    · rw [← Real.cos_neg (t * ∑ y, b x y * spinValue (σ y))]
      exact congrArg (fun a => Real.cos a / 4) (by ring)
  have hsum : ∀ x : Λ, ∑ σ : Λ → Fin 2, (cexp (t * I * ∑ y, b x y * spinValue (σ y))).re / 4
      = 2 ^ Fintype.card Λ / 4 * ∏ y, Real.cos (b x y * t / 2) := by
    intro x
    have e : (2 : ℂ) ^ Fintype.card Λ * ∏ y, (Real.cos (b x y * t / 2) : ℂ)
        = ((2 ^ Fintype.card Λ * ∏ y, Real.cos (b x y * t / 2) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [← sum_div, ← re_sum, sum_cexp_field b, e, ofReal_re, div_mul_eq_mul_div]
  rw [inductionSignal, hden, trace_mul_totalSpin]
  simp only [re_sum, hentry, hsum, ← mul_sum]
  field_simp
  refine sum_congr rfl fun x _ => prod_congr rfl fun y _ => congrArg _ ?_
  ring

/-! ### A `π` turn does not refocus -/

/-- All spins turned over. -/
private def flipAll : (Λ → Fin 2) ≃ (Λ → Fin 2) :=
  Function.Involutive.toPerm (fun σ x => (σ x).rev) fun _ => funext fun _ => Fin.rev_rev _

/-- **The `π` turn of all spins** about the axis of the magnetization, up to a phase: the unitary
`⊗ σ^x`, which is `e^{-iπS}` times `i^N`. -/
noncomputable def piTurn : SpinOp Λ 1 := siteProduct fun _ => pauliSigma 0

omit [DecidableEq Λ] in
private theorem piTurn_apply (σ τ : Λ → Fin 2) :
    piTurn σ τ = if τ = flipAll σ then 1 else 0 := by
  have h : ∀ i j : Fin 2, pauliSigma 0 i j = if j = i.rev then 1 else 0 := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [pauliSigma, Fin.rev]
  simp only [piTurn, siteProduct_apply, h, Fintype.prod_boole, funext_iff]
  rfl

/-- Conjugation by the `π` turn turns the configurations over. -/
private theorem piTurn_mul (A : SpinOp Λ 1) (σ τ : Λ → Fin 2) :
    (piTurn * A : SpinOp Λ 1) σ τ = A (flipAll σ) τ := by
  simp only [Matrix.mul_apply, piTurn_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
    ite_true]

private theorem mul_piTurn (A : SpinOp Λ 1) (σ τ : Λ → Fin 2) :
    (A * piTurn : SpinOp Λ 1) σ τ = A σ (flipAll τ) := by
  have h : ∀ ρ : Λ → Fin 2, τ = flipAll ρ ↔ ρ = flipAll τ := fun ρ => by
    constructor <;> rintro rfl <;> funext x <;> exact (Fin.rev_rev _).symm
  simp only [Matrix.mul_apply, piTurn_apply, h, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ite_true]

/-- The `π` turn is unitary. -/
theorem piTurn_mem_unitary : (piTurn : SpinOp Λ 1) ∈ unitary (SpinOp Λ 1) := by
  have h : star (piTurn : SpinOp Λ 1) = piTurn := by
    ext σ τ
    have e : τ = flipAll σ ↔ σ = flipAll τ := by
      constructor <;> rintro rfl <;> funext x <;> exact (Fin.rev_rev _).symm
    rw [star_eq_conjTranspose, conjTranspose_apply, piTurn_apply, piTurn_apply]
    split_ifs with h1 h2 h2
    · exact star_one ℂ
    · exact absurd (e.2 h1) h2
    · exact absurd (e.1 h2) h1
    · exact star_zero ℂ
  have h2 : (piTurn : SpinOp Λ 1) * piTurn = 1 := by
    ext σ τ
    have e : flipAll (flipAll σ) = σ := funext fun x => Fin.rev_rev _
    rw [piTurn_mul, piTurn_apply, e, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  exact Unitary.mem_iff.2 ⟨by rw [h, h2], by rw [h, h2]⟩

/-- The `π` turn leaves the interaction and the magnetization unchanged. -/
theorem piTurn_commute_ising (b : Λ → Λ → ℝ) :
    Commute piTurn (isingHamiltonian b).1
      ∧ Commute (piTurn : SpinOp Λ 1) (totalSpin 1 univ 0) := by
  have hrev : ∀ k : Fin 2, spinValue k.rev = -spinValue k := fun k => by
    fin_cases k <;> norm_num [spinValue, Fin.rev]
  have hE : ∀ σ : Λ → Fin 2, isingEnergy b (flipAll σ) = isingEnergy b σ := fun σ => by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    change b x y / 2 * (spinValue (σ x).rev * spinValue (σ y).rev) = _
    rw [hrev, hrev, neg_mul_neg]
  constructor
  · refine Matrix.ext fun σ τ => ?_
    have e : flipAll σ = τ ↔ σ = flipAll τ := by
      constructor <;> rintro rfl <;> funext x
      exacts [(Fin.rev_rev _).symm, Fin.rev_rev _]
    change (piTurn * diagonal fun σ => (isingEnergy b σ : ℂ) : SpinOp Λ 1) σ τ
      = ((diagonal fun σ => (isingEnergy b σ : ℂ)) * piTurn : SpinOp Λ 1) σ τ
    rw [piTurn_mul, mul_piTurn, diagonal_apply, diagonal_apply]
    simp only [e]
    split_ifs with h
    · rw [hE, h, hE]
    · rfl
  · refine Matrix.ext fun σ τ => ?_
    rw [piTurn_mul, mul_piTurn, totalSpin_zero_apply, totalSpin_zero_apply]
    refine sum_congr rfl fun x _ => if_congr ?_ rfl rfl
    have hf : ∀ ρ : Λ → Fin 2, flipAll (flipAt x ρ) = flipAt x (flipAll ρ) := fun ρ => by
      funext y
      change (Function.update ρ x (ρ x).rev y).rev
        = Function.update (fun z => (ρ z).rev) x (ρ x).rev.rev y
      rcases eq_or_ne y x with rfl | hy
      · rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hy, Function.update_of_ne hy]
    have hinv : ∀ ρ : Λ → Fin 2, flipAll (flipAll ρ) = ρ := fun ρ =>
      funext fun y => Fin.rev_rev _
    rw [← hf]
    exact ⟨fun h => by rw [h, hinv], fun h => by rw [← h, hinv]⟩

/-- **A `π` pulse does not refocus the interaction**: evolution for `τ`, the pulse and evolution
for `τ` give the free signal at `2τ`. -/
theorem echo_ising (b : Λ → Λ → ℝ) (τ : ℝ) :
    ManyBody.heisenberg (isingHamiltonian b) τ
        (star piTurn * ManyBody.heisenberg (isingHamiltonian b) τ (totalSpin 1 univ 0) * piTurn)
      = ManyBody.heisenberg (isingHamiltonian b) (2 * τ) (totalSpin 1 univ 0) :=
  heisenberg_echo_of_commute _ piTurn_mem_unitary (piTurn_commute_ising b).1
    (piTurn_commute_ising b).2 τ

end PhysicsMath.QuantumMechanics.MagneticResonance

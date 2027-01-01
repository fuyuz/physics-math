module

public import Mathlib.Analysis.Fourier.ZMod

/-!
# Excitons of a ring of molecules (Frenkel)

A ring of `N` equal molecules with excitation energy `ε` and coupling `J` between neighbours: one
excitation with the amplitudes `ψ_m` obeys `(Hψ)_m = ε ψ_m + J (ψ_{m+1} + ψ_{m-1})`, the index
taken modulo `N`. For `N ≥ 3` the two neighbours are different molecules.

## Physical assumptions
- One excitation that stays on the molecules (a Frenkel exciton); coupling of neighbours only.
  `ε` and `J` are inputs.
- Light with a wavelength much larger than the ring, and parallel transition dipoles of equal
  strength: the transition amplitude of the state `ψ` is `∑ ψ_m` times that of one molecule.

## Main results
- `frenkelHamiltonian_blochState`, `frenkel_eigenvalue_iff`: the energies are exactly
  `ε + 2J cos(2πk/N)`
- `brightness_blochState`: light reaches only `k = 0`, with `N` times the strength of one molecule
- `sum_eq_zero_of_eigen`: an eigenstate with another energy is dark
- `frenkelEnergy_zero_le`, `frenkelEnergy_le_zero`, `exists_frenkelEnergy_lt_zero`: the bright
  state is the lowest one for `J ≤ 0` and the highest one for `J ≥ 0`

## References
- J. Frenkel, *On the Transformation of light into Heat in Solids. I*, Phys. Rev. **37**, 17 (1931),
  doi 10.1103/PhysRev.37.17
- M. Kasha, *Energy Transfer Mechanisms and the Molecular Exciton Model for Molecular Aggregates*,
  Radiat. Res. **20**, 55 (1963), doi 10.2307/3571331
-/

@[expose] public section

open ZMod Complex
open scoped Real

namespace PhysicsMath.CondensedMatter.Excitons

variable {N : ℕ} [NeZero N]

/-- The Hamiltonian of one excitation on the ring. -/
noncomputable def frenkelHamiltonian (ε J : ℝ) : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) where
  toFun ψ m := ε * ψ m + J * (ψ (m + 1) + ψ (m - 1))
  map_add' ψ φ := funext fun m => by
    simp only [Pi.add_apply]
    ring
  map_smul' c ψ := funext fun m => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The energy `ε + 2J cos(2πk/N)`. -/
noncomputable def frenkelEnergy (ε J : ℝ) (k : ZMod N) : ℝ :=
  ε + 2 * J * Real.cos (2 * π * k.val / N)

/-- The normalised wave `e^{2πikm/N}/√N`. -/
noncomputable def blochState (k : ZMod N) (m : ZMod N) : ℂ := (√N : ℂ)⁻¹ * stdAddChar (k * m)

private theorem stdAddChar_add_neg (k : ZMod N) :
    stdAddChar k + stdAddChar (-k) = 2 * (Real.cos (2 * π * k.val / N) : ℂ) := by
  have h : ∀ j : ZMod N, stdAddChar j = cexp (((2 * π * j.val / N : ℝ) : ℂ) * I) := fun j => by
    rw [stdAddChar_apply, toCircle_apply]
    congr 1
    push_cast
    ring
  have hneg : stdAddChar (-k) = cexp (-(((2 * π * k.val / N : ℝ) : ℂ)) * I) := by
    rw [AddChar.map_neg_eq_inv, h, ← Complex.exp_neg, neg_mul]
  rw [h, hneg, ofReal_cos, two_cos]

theorem frenkelHamiltonian_blochState (ε J : ℝ) (k : ZMod N) :
    frenkelHamiltonian ε J (blochState k) = (frenkelEnergy ε J k : ℂ) • blochState k := by
  funext m
  simp only [frenkelHamiltonian, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  have hp : blochState k (m + 1) = stdAddChar k * blochState k m := by
    rw [blochState, blochState, mul_add, mul_one, AddChar.map_add_eq_mul]
    ring
  have hm : blochState k (m - 1) = stdAddChar (-k) * blochState k m := by
    rw [blochState, blochState, mul_sub, mul_one, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  rw [hp, hm, frenkelEnergy, ofReal_add, ofReal_mul, ofReal_mul, ofReal_ofNat]
  linear_combination ((J : ℂ) * blochState k m) * stdAddChar_add_neg k

theorem blochState_ne_zero (k : ZMod N) : blochState k ≠ 0 := fun h => by
  have h0 := congrFun h 0
  rw [blochState, mul_zero, AddChar.map_zero_eq_one, mul_one, Pi.zero_apply,
    inv_eq_zero, ofReal_eq_zero, Real.sqrt_eq_zero (Nat.cast_nonneg N), Nat.cast_eq_zero] at h0
  exact NeZero.ne N h0

/-- The Fourier transform diagonalises the Hamiltonian. -/
private theorem dft_frenkelHamiltonian (ε J : ℝ) (ψ : ZMod N → ℂ) (k : ZMod N) :
    𝓕 (frenkelHamiltonian ε J ψ) k = (frenkelEnergy ε J k : ℂ) * 𝓕 ψ k := by
  have shift : ∀ a : ZMod N, ∑ j : ZMod N, stdAddChar (-(j * k)) * ψ (j + a)
      = stdAddChar (a * k) * ∑ j : ZMod N, stdAddChar (-(j * k)) * ψ j := fun a => by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun j => ?_
    rw [Equiv.coe_addRight, ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  have h1 := shift 1
  have h2 := shift (-1)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h1 h2
  simp only [dft_apply, smul_eq_mul, frenkelHamiltonian, LinearMap.coe_mk, AddHom.coe_mk,
    mul_add, Finset.sum_add_distrib, mul_left_comm (stdAddChar _) (ε : ℂ),
    mul_left_comm (stdAddChar _) (J : ℂ), ← Finset.mul_sum, h1, h2, frenkelEnergy]
  have h := stdAddChar_add_neg k
  push_cast at h ⊢
  linear_combination ((J : ℂ) * ∑ j : ZMod N, stdAddChar (-(j * k)) * ψ j) * h

/-- **The energies of the ring** are exactly the `ε + 2J cos(2πk/N)`. -/
theorem frenkel_eigenvalue_iff (ε J : ℝ) (E : ℂ) :
    (∃ ψ : ZMod N → ℂ, ψ ≠ 0 ∧ frenkelHamiltonian ε J ψ = E • ψ)
      ↔ ∃ k : ZMod N, E = frenkelEnergy ε J k := by
  refine ⟨fun ⟨ψ, h0, h⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, 𝓕 ψ k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h0 (dft.map_eq_zero_iff.1 (funext hc))
    refine ⟨k, (mul_right_cancel₀ hk ?_).symm⟩
    rw [← dft_frenkelHamiltonian, h, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
  · exact ⟨blochState k, blochState_ne_zero k, hk ▸ frenkelHamiltonian_blochState ε J k⟩

/-- The strength `|∑ ψ_m|²` of the transition to the state `ψ`, in units of that of one
molecule. -/
noncomputable def brightness (ψ : ZMod N → ℂ) : ℝ := ‖∑ m, ψ m‖ ^ 2

/-- **Light reaches only `k = 0`**, with `N` times the strength of one molecule. -/
theorem brightness_blochState (k : ZMod N) :
    brightness (blochState k) = if k = 0 then (N : ℝ) else 0 := by
  have hs : ∑ m : ZMod N, stdAddChar (k * m) = if k = 0 then (N : ℂ) else 0 := by
    have h := AddChar.sum_mulShift k (isPrimitive_stdAddChar N)
    simp only [mul_comm _ k, ZMod.card] at h
    rw [h]
    split <;> simp
  simp only [brightness, blochState, ← Finset.mul_sum, hs]
  split_ifs
  · have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_natCast,
      mul_pow, inv_pow, Real.sq_sqrt hN.le, pow_two (N : ℝ), inv_mul_cancel_left₀ hN.ne']
  · rw [mul_zero, norm_zero, zero_pow two_ne_zero]

omit [NeZero N] in
private theorem frenkelEnergy_zero (ε J : ℝ) : frenkelEnergy ε J (0 : ZMod N) = ε + 2 * J := by
  rw [frenkelEnergy, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one]

/-- An eigenstate with an energy other than `ε + 2J` is dark. -/
theorem sum_eq_zero_of_eigen {ε J : ℝ} {E : ℂ} {ψ : ZMod N → ℂ}
    (h : frenkelHamiltonian ε J ψ = E • ψ) (hE : E ≠ (ε + 2 * J : ℝ)) : ∑ m, ψ m = 0 := by
  have h0 := dft_frenkelHamiltonian ε J ψ 0
  rw [h, _root_.map_smul, Pi.smul_apply, smul_eq_mul, dft_apply_zero] at h0
  rw [frenkelEnergy_zero] at h0
  by_contra hs
  exact hE (mul_right_cancel₀ hs h0)

omit [NeZero N] in
/-- For `J ≤ 0` the bright state is the lowest one. -/
theorem frenkelEnergy_zero_le (ε : ℝ) {J : ℝ} (hJ : J ≤ 0) (k : ZMod N) :
    frenkelEnergy ε J (0 : ZMod N) ≤ frenkelEnergy ε J k := by
  rw [frenkelEnergy_zero, frenkelEnergy]
  nlinarith [Real.cos_le_one (2 * π * k.val / N)]

omit [NeZero N] in
/-- For `J ≥ 0` the bright state is the highest one. -/
theorem frenkelEnergy_le_zero (ε : ℝ) {J : ℝ} (hJ : 0 ≤ J) (k : ZMod N) :
    frenkelEnergy ε J k ≤ frenkelEnergy ε J (0 : ZMod N) := by
  rw [frenkelEnergy_zero, frenkelEnergy]
  nlinarith [Real.cos_le_one (2 * π * k.val / N)]

omit [NeZero N] in
/-- For `J > 0` and at least two molecules there is a dark state below the bright one. -/
theorem exists_frenkelEnergy_lt_zero (ε : ℝ) {J : ℝ} (hJ : 0 < J) (hN : 2 ≤ N) :
    ∃ k : ZMod N, frenkelEnergy ε J k < frenkelEnergy ε J (0 : ZMod N) := by
  refine ⟨1, ?_⟩
  have : Fact (1 < N) := ⟨hN⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 2 * π / N ≤ π := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have h2 : Real.cos (2 * π / N) < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1 (by positivity)
    rwa [Real.cos_zero] at h
  rw [frenkelEnergy_zero, frenkelEnergy, ZMod.val_one, Nat.cast_one, mul_one]
  nlinarith

end PhysicsMath.CondensedMatter.Excitons

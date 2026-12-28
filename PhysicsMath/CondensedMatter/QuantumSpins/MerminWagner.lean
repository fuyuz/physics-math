module

public import PhysicsMath.CondensedMatter.QuantumSpins.TorusSpins

/-!
# The inequality of Mermin and Wagner

Spins `s = n/2` on the torus `(ℤ/L)^d` with the Heisenberg interaction `∑ J_xy S_x · S_y` in a
field `h σ_x` along the `z` axis, where `|σ_x| ≤ 1` is any pattern: `σ = 1` is a uniform field,
`σ = (-1)^x` the staggered field of an antiferromagnet. In the canonical state the magnetization
along the pattern, `m = L^{-d} ∑ σ_x ⟨S_x^z⟩`, obeys

  `m² ∑_k 1 / (|h m| + s (s + 1) M |k|²) ≤ β s (s + 1) L^d`,

where `M` bounds the second moment `L^{-d} ∑_{x,y} |J_xy| |y - x|²` of the couplings. The sum over
the momenta `k` diverges as `h → 0` for `d ≤ 2`, which `NoLongRangeOrder` turns into bounds on
`m`.

## Physical assumptions
None beyond the postulates of quantum mechanics and the canonical state. The Hamiltonian describes
the system. The couplings need neither be translation invariant nor have a sign.

## Main definitions
- `magnetization n J h σ β`: `L^{-d} ∑ σ_x ⟨S_x^z⟩`
- `exchangeMoment J`: `L^{-d} ∑_{x,y} |J_xy| |y - x|²`, the distance taken on the torus

## Main results
- `merminWagner_sum`: the inequality above
- `abs_magnetization_le`: `|m| ≤ s`

## References
- N. D. Mermin, H. Wagner, Phys. Rev. Lett. 17, 1133 (1966)
- P. C. Hohenberg, Phys. Rev. 158, 383 (1967)
- H. Tasaki, *Physics and Mathematics of Quantum Many-Body Systems* (2020), ch. 4
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder ComplexConjugate

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.Entropy PhysicsMath.CondensedMatter.LatticeVibrations

variable {d L : ℕ} [NeZero L] (n : ℕ) (J : Site d L → Site d L → ℝ) (h : ℝ) (σ : Site d L → ℝ)
  (β : ℝ)

/-- The canonical expectation value in this model. -/
noncomputable def mean (X : SpinOp (Site d L) n) : ℂ :=
  thermalExpectation _ (isHermitian_fieldHeisenberg n J h σ) β X

/-- The magnetization `L^{-d} ∑ σ_x ⟨S_x^z⟩` along the pattern of the field. -/
noncomputable def magnetization : ℝ :=
  (∑ x, σ x * (thermalExpectation _ (isHermitian_fieldHeisenberg n J h σ) β (spin n x 2)).re)
    / (L : ℝ) ^ d

/-- The second moment `L^{-d} ∑_{x,y} |J_xy| |y - x|²` of the couplings, with the distance on the
torus. -/
noncomputable def exchangeMoment : ℝ :=
  (∑ x, ∑ y, |J x y| * ∑ i, (((y - x) i).valMinAbs : ℝ) ^ 2) / (L : ℝ) ^ d

/-! ### Expectation values -/

/-- The square of one component of a spin is at most `s (s + 1)`. -/
private theorem posSemidef_spin_sq_add (x : Site d L) {a b c : Fin 3}
    (habc : ∀ F : Fin 3 → SpinOp (Site d L) n, ∑ i, F i = F a + F b + F c) :
    (((n / 2 * (n / 2 + 1) : ℝ) : ℂ) • 1
      - (spin n x a * spin n x a + spin n x b * spin n x b)).PosSemidef := by
  have hself := spinDot_self n x
  rw [spinDot, habc] at hself
  rw [← hself, add_sub_cancel_left]
  have h := posSemidef_conjTranspose_mul_self (spin n x c)
  rwa [(isHermitian_spin n x c).eq] at h

/-- `± (S_x^y S_y^y + S_x^z S_y^z) ≤ s (s + 1)`. -/
private theorem abs_re_mean_transverse_le {x y : Site d L} (hxy : x ≠ y) :
    |(mean n J h σ β (spin n x 1 * spin n y 1 + spin n x 2 * spin n y 2)).re|
      ≤ n / 2 * (n / 2 + 1) := by
  set Q := spin n x 1 * spin n y 1 + spin n x 2 * spin n y 2 with hQ
  have key : ∀ e : ℝ, e ^ 2 = 1 →
      (((n / 2 * (n / 2 + 1) : ℝ) : ℂ) • 1 - (e : ℂ) • Q).PosSemidef := by
    intro e he
    have he' : (e : ℂ) * e = 1 := by rw [← Complex.ofReal_mul, ← sq, he, Complex.ofReal_one]
    have hsq : ∀ a : Fin 3, ((spin n x a - (e : ℂ) • spin n y a)
        * (spin n x a - (e : ℂ) • spin n y a)).PosSemidef := by
      intro a
      have hH : (spin n x a - (e : ℂ) • spin n y a)ᴴ = spin n x a - (e : ℂ) • spin n y a := by
        rw [conjTranspose_sub, conjTranspose_smul, (isHermitian_spin n x a).eq,
          (isHermitian_spin n y a).eq, Complex.star_def, Complex.conj_ofReal]
      have h := posSemidef_conjTranspose_mul_self (spin n x a - (e : ℂ) • spin n y a)
      rwa [hH] at h
    have hexp : ∀ a : Fin 3, (spin n x a - (e : ℂ) • spin n y a)
        * (spin n x a - (e : ℂ) • spin n y a)
        = spin n x a * spin n x a + spin n y a * spin n y a
          - (2 * e : ℂ) • (spin n x a * spin n y a) := by
      intro a
      have he2 : (e : ℂ) ^ 2 = 1 := by rw [sq, he']
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
        (spin_commute n hxy.symm a a).eq]
      match_scalars <;> first | ring1 | linear_combination he2
    have h0 : ∀ z : Site d L, (((n / 2 * (n / 2 + 1) : ℝ) : ℂ) • 1
        - (spin n z 1 * spin n z 1 + spin n z 2 * spin n z 2)).PosSemidef := fun z =>
      posSemidef_spin_sq_add n z (c := 0) fun F => by
        rw [Fin.sum_univ_three, add_rotate]
    have hpos := (((h0 x).add (h0 y)).add ((h0 x).add (h0 y))).add
      (((hsq 1).add (hsq 2)).add ((hsq 1).add (hsq 2)))
    have hid : ((n / 2 * (n / 2 + 1) : ℝ) : ℂ) • 1 - (e : ℂ) • Q
        = (4⁻¹ : ℂ) • ((((n / 2 * (n / 2 + 1) : ℝ) : ℂ) • 1
              - (spin n x 1 * spin n x 1 + spin n x 2 * spin n x 2)
            + (((n / 2 * (n / 2 + 1) : ℝ) : ℂ) • 1
              - (spin n y 1 * spin n y 1 + spin n y 2 * spin n y 2))
            + (((n / 2 * (n / 2 + 1) : ℝ) : ℂ) • 1
              - (spin n x 1 * spin n x 1 + spin n x 2 * spin n x 2)
            + (((n / 2 * (n / 2 + 1) : ℝ) : ℂ) • 1
              - (spin n y 1 * spin n y 1 + spin n y 2 * spin n y 2))))
          + ((spin n x 1 - (e : ℂ) • spin n y 1) * (spin n x 1 - (e : ℂ) • spin n y 1)
            + (spin n x 2 - (e : ℂ) • spin n y 2) * (spin n x 2 - (e : ℂ) • spin n y 2)
            + ((spin n x 1 - (e : ℂ) • spin n y 1) * (spin n x 1 - (e : ℂ) • spin n y 1)
              + (spin n x 2 - (e : ℂ) • spin n y 2)
                * (spin n x 2 - (e : ℂ) • spin n y 2)))) := by
      rw [hexp, hexp, hQ]
      module
    rw [hid]
    have h4 : (4⁻¹ : ℂ) = ((4⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_inv, Complex.ofReal_ofNat]
    exact hpos.smul (h4 ▸ Complex.zero_le_real.2 (inv_nonneg.2 zero_le_four))
  have h1 := thermalExpectation_le_of_posSemidef (isHermitian_fieldHeisenberg n J h σ) β
    (key 1 (one_pow 2))
  have h2 := thermalExpectation_le_of_posSemidef (isHermitian_fieldHeisenberg n J h σ) β
    (key (-1) (by norm_num))
  rw [thermalExpectation_smul, Complex.ofReal_one, one_mul] at h1
  rw [thermalExpectation_smul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
    Complex.neg_re] at h2
  exact abs_le.2 ⟨neg_le.1 h2, h1⟩

/-- `|⟨S_x^z⟩| ≤ s`. -/
private theorem abs_re_mean_spin_le (x : Site d L) :
    |(mean n J h σ β (spin n x 2)).re| ≤ n / 2 := by
  have key : ∀ e : ℝ, |e| = 1 →
      ((((n : ℝ) / 2 : ℝ) : ℂ) • 1 - (e : ℂ) • spin n x 2).PosSemidef := by
    intro e he
    rw [spin_two_eq_diagonal, ← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_sub]
    refine PosSemidef.diagonal fun c => ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Pi.zero_apply, Complex.zero_le_real, sub_nonneg]
    refine (le_abs_self _).trans ?_
    have h1 : ((c x : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (c x).2
    have h0 : (0 : ℝ) ≤ (c x : ℕ) := Nat.cast_nonneg _
    rw [abs_mul, he, one_mul, abs_le]
    constructor <;> linarith
  have h1 := thermalExpectation_le_of_posSemidef (isHermitian_fieldHeisenberg n J h σ) β
    (key 1 abs_one)
  have h2 := thermalExpectation_le_of_posSemidef (isHermitian_fieldHeisenberg n J h σ) β
    (key (-1) (by rw [abs_neg, abs_one]))
  rw [thermalExpectation_smul, Complex.ofReal_one, one_mul] at h1
  rw [thermalExpectation_smul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
    Complex.neg_re] at h2
  exact abs_le.2 ⟨neg_le.1 h2, h1⟩

/-- **The magnetization is at most `s`.** -/
theorem abs_magnetization_le (hσ : ∀ x, |σ x| ≤ 1) : |magnetization n J h σ β| ≤ n / 2 := by
  have hN : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d
  rw [magnetization, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (n : ℝ) / 2) fun x _ => ?_).trans_eq ?_
  · rw [abs_mul]
    exact (mul_le_mul (hσ x) (abs_re_mean_spin_le n J h σ β x) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  · rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, mul_comm]

/-- The expectation value of the double commutator is at most `L^d (|h m| + s (s + 1) M |k|²)`. -/
private theorem re_mean_doubleCommutator_le {M : ℝ} (hM : exchangeMoment J ≤ M) (k : Site d L) :
    (mean n J h σ β (doubleCommutator n (waveX n k) (fieldHeisenberg n J h σ))).re
      ≤ (L : ℝ) ^ d * (|h * magnetization n J h σ β|
        + n / 2 * (n / 2 + 1) * M * momentumSq k) := by
  have hN : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d
  have hS : (0 : ℝ) ≤ n / 2 * (n / 2 + 1) := by positivity
  set E := thermalExpectation _ (isHermitian_fieldHeisenberg n J h σ) β with hE
  have hadd : ∀ X Y, E (X + Y) = E X + E Y := thermalExpectation_add _ _
  have hsmul : ∀ (a : ℂ) X, E (a • X) = a * E X := thermalExpectation_smul _ _
  have hsum : ∀ F : Site d L → SpinOp (Site d L) n, E (∑ x, F x) = ∑ x, E (F x) := fun F =>
    thermalExpectation_sum _ _ _ F
  have hpair : ∀ x y, (E ((J x y : ℂ) • doubleCommutator n (waveX n k) (spinDot n x y))).re
      ≤ n / 2 * (n / 2 + 1) * momentumSq k
        * (|J x y| * ∑ i, (((y - x) i).valMinAbs : ℝ) ^ 2) := by
    intro x y
    have hrhs : 0 ≤ n / 2 * (n / 2 + 1) * momentumSq k
        * (|J x y| * ∑ i, (((y - x) i).valMinAbs : ℝ) ^ 2) :=
      mul_nonneg (mul_nonneg hS (momentumSq_nonneg k))
        (mul_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
    rcases eq_or_ne x y with rfl | hxy
    · have h0 : doubleCommutator n (waveX n k) (spinDot n x x) = 0 := by
        rw [doubleCommutator, spinDot_self, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
          sub_self, zero_mul, mul_zero, sub_self]
      have hE0 : E 0 = 0 := by rw [← zero_smul ℂ (0 : SpinOp (Site d L) n), hsmul, zero_mul]
      rwa [h0, smul_zero, hE0, Complex.zero_re]
    rw [hsmul, doubleCommutator_spinDot n k hxy, ← neg_one_smul ℂ, smul_smul, hsmul,
      neg_one_mul, ← Complex.ofReal_neg, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_neg, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖_‖)]
    have h1 := abs_re_mean_transverse_le n J h σ β hxy
    have h2 := norm_planeWave_sub_sq_le k x y
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h2 (abs_nonneg (J x y))) h1 (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) (mul_nonneg (momentumSq_nonneg k)
        (sum_nonneg fun _ _ => sq_nonneg _)))).trans_eq (by ring)
  have hfield : (E ((h : ℂ) • ∑ x, (σ x : ℂ) • spin n x 2)).re
      = h * magnetization n J h σ β * (L : ℝ) ^ d := by
    rw [hsmul, hsum, Complex.re_ofReal_mul, Complex.re_sum, magnetization, mul_assoc,
      div_mul_cancel₀ _ hN.ne']
    congr 1
    exact sum_congr rfl fun x _ => by rw [hsmul, Complex.re_ofReal_mul]
  have hmoment : ∑ x, ∑ y, |J x y| * ∑ i, (((y - x) i).valMinAbs : ℝ) ^ 2 ≤ M * (L : ℝ) ^ d :=
    (div_le_iff₀ hN).1 hM
  change (E _).re ≤ _
  rw [doubleCommutator_fieldHeisenberg, hadd, Complex.add_re, hfield, hsum]
  simp only [hsum, Complex.re_sum]
  refine (add_le_add (sum_le_sum fun x _ => sum_le_sum fun y _ => hpair x y)
    (mul_le_mul_of_nonneg_right (le_abs_self _) hN.le)).trans ?_
  simp only [← mul_sum]
  have := mul_le_mul_of_nonneg_left hmoment (mul_nonneg hS (momentumSq_nonneg k))
  linear_combination this

/-! ### The inequality -/

/-- **The inequality of Mermin and Wagner**: with `m` the magnetization and `M` a bound of the
second moment of the couplings,
`m² ∑_k (|h m| + s (s + 1) M |k|²)⁻¹ ≤ β s (s + 1) L^d`. -/
theorem merminWagner_sum (hβ : 0 ≤ β) (hσ : ∀ x, |σ x| ≤ 1) {M : ℝ} (hM : exchangeMoment J ≤ M) :
    magnetization n J h σ β ^ 2
        * ∑ k : Site d L, (|h * magnetization n J h σ β|
          + n / 2 * (n / 2 + 1) * M * momentumSq k)⁻¹
      ≤ β * (n / 2 * (n / 2 + 1)) * (L : ℝ) ^ d := by
  set m := magnetization n J h σ β with hm
  set S : ℝ := n / 2 * (n / 2 + 1) with hSdef
  set N : ℝ := (L : ℝ) ^ d with hNdef
  have hN : 0 < N := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d
  have hH := isHermitian_fieldHeisenberg n J h σ
  set E := thermalExpectation _ hH β with hE
  set a : Site d L → ℝ := fun k =>
    (E (waveY n σ k * (waveY n σ k)ᴴ + (waveY n σ k)ᴴ * waveY n σ k)).re with ha
  set den : Site d L → ℝ := fun k => |h * m| + S * M * momentumSq k with hden
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    have hpos := (posSemidef_self_mul_conjTranspose (waveY n σ k)).add
      (posSemidef_conjTranspose_mul_self (waveY n σ k))
    exact (Complex.nonneg_iff.1 (thermalExpectation_nonneg hH β hpos)).1
  have hM0 : 0 ≤ M := le_trans (div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)) hN.le) hM
  have hden0 : ∀ k, 0 ≤ den k := fun k => add_nonneg (abs_nonneg _)
    (mul_nonneg (mul_nonneg (by positivity) hM0) (momentumSq_nonneg k))
  have hbog : ∀ k, N * m ^ 2 * (den k)⁻¹ ≤ β / 2 * a k := by
    intro k
    have hC : ‖E (waveX n k * waveY n σ k - waveY n σ k * waveX n k)‖ ^ 2 = (N * m) ^ 2 := by
      have hz : E (∑ x, (σ x : ℂ) • spin n x 2) = ((N * m : ℝ) : ℂ) := by
        have hreal : ∀ x, E (spin n x 2) = ((E (spin n x 2)).re : ℂ) := by
          intro x
          have h1 : ((((n : ℝ) / 2 : ℝ) : ℂ) • 1 + spin n x 2).PosSemidef := by
            rw [spin_two_eq_diagonal, ← diagonal_one, ← diagonal_smul, diagonal_add]
            refine PosSemidef.diagonal fun c => ?_
            simp only [Pi.smul_apply, smul_eq_mul, mul_one, ← Complex.ofReal_add, Pi.zero_apply,
              Complex.zero_le_real]
            have : ((c x : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (c x).2
            linarith
          have h2 := (Complex.nonneg_iff.1 (thermalExpectation_nonneg hH β h1)).2
          rw [thermalExpectation_add, thermalExpectation_smul, thermalExpectation_one,
            mul_one, Complex.add_im, Complex.ofReal_im, zero_add] at h2
          exact Complex.ext rfl (by rw [Complex.ofReal_im, ← h2])
        rw [hE, thermalExpectation_sum, hNdef, hm, magnetization,
          mul_div_cancel₀ _ (hNdef ▸ hN.ne'), Complex.ofReal_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [thermalExpectation_smul, Complex.ofReal_mul, ← hreal]
      rw [wave_commutator, hE, thermalExpectation_smul, ← hE, hz, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h1 := bogoliubov_inequality hH hβ (waveY n σ k) (waveX n k)
    rw [← hE, hC] at h1
    have h2 := re_mean_doubleCommutator_le n J h σ β hM k
    have h3 : (N * m) ^ 2 ≤ β / 2 * a k * (N * den k) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (div_nonneg hβ zero_le_two) (ha0 k)))
    rcases (hden0 k).eq_or_lt with h0 | h0
    · rw [← h0, _root_.inv_zero, mul_zero]
      exact mul_nonneg (div_nonneg hβ zero_le_two) (ha0 k)
    rw [← div_eq_mul_inv, div_le_iff₀ h0]
    refine le_of_mul_le_mul_left ?_ hN
    linear_combination h3
  have hsumA : ∑ k, a k ≤ 2 * S * N * N := by
    have hx : ∀ x : Site d L, (E (spin n x 1 * spin n x 1)).re ≤ S := by
      intro x
      refine thermalExpectation_le_of_posSemidef hH β ?_
      have h1 := (posSemidef_spin_sq_add n x (a := 1) (b := 2) (c := 0) fun F => by
        rw [Fin.sum_univ_three, add_rotate]).add
        (posSemidef_conjTranspose_mul_self (spin n x 2))
      rw [(isHermitian_spin n x 2).eq] at h1
      convert h1 using 1
      abel
    simp only [ha, ← Complex.re_sum, hE, ← thermalExpectation_sum, sum_wave_anticommutator]
    rw [thermalExpectation_smul, thermalExpectation_sum, ← Complex.ofReal_natCast,
      ← Complex.ofReal_pow, Complex.re_ofReal_mul, ← hNdef, Complex.re_sum, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hN.le
    refine (sum_le_sum (g := fun _ => 2 * S) fun x _ => ?_).trans_eq ?_
    · have h2 : (2 : ℂ) * (σ x : ℂ) ^ 2 = ((2 * σ x ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [thermalExpectation_smul, h2, Complex.re_ofReal_mul, ← hE]
      have hs : σ x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hσ x)
      have hnn : 0 ≤ (E (spin n x 1 * spin n x 1)).re := by
        have h := posSemidef_conjTranspose_mul_self (spin n x 1)
        rw [(isHermitian_spin n x 1).eq] at h
        exact (Complex.nonneg_iff.1 (thermalExpectation_nonneg hH β h)).1
      exact mul_le_mul (by linarith) (hx x) hnn zero_le_two
    · rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, ← hNdef, mul_comm]
  have htot := (sum_le_sum fun k (_ : k ∈ univ) => hbog k).trans_eq (mul_sum _ _ _).symm
  rw [← mul_sum] at htot
  have h4 := htot.trans (mul_le_mul_of_nonneg_left hsumA (div_nonneg hβ zero_le_two))
  refine le_of_mul_le_mul_left ?_ hN
  linear_combination h4

end PhysicsMath.CondensedMatter.QuantumSpins

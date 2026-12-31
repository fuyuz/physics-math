module

public import PhysicsMath.QuantumFieldTheory.ConformalSymmetry.Virasoro
public import PhysicsMath.Mathematics.SesquilinearCauchySchwarz
public import Mathlib.Tactic.Positivity

/-!
# Representations of Virasoro's algebra with a lowest energy

A state `v` with `L_0 v = h v` and `L_n v = 0` for `n > 0` (a primary state), in a representation
with central charge `c` and a Hermitian form with `L_n† = L_(-n)`. The states `L_(-n) v` and their
products have norms and inner products that the algebra fixes. If the form is positive, this
restricts `h` and `c`.

## Physical assumptions
None. The form plays the role of the inner product of a quantum theory. That the states of a theory
with conformal symmetry form such a representation with a positive form (unitarity) is an
assumption of the theorems that use positivity.

The hypotheses of this file can be satisfied: `oscillatorRep` in `OscillatorVirasoro.lean` has the
central charge `1` for each oscillator, with `h = p²/2` for real momentum and a positive form
(`OscillatorForm.lean`). That there are unitary representations for other values of `c` and `h`, as
for the Ising model, is not shown.

## Main definitions
- `IsPrimary R h v`
- `IsAdjointPair R B`: `L_n† = L_(-n)`
- `levelNorm c h n = 2 n h + c (n³ - n)/12`
- `kacDet c h = 2 h (16 h² + 2 h (c - 5) + c)`

## Main results
- `IsPrimary.of_one_two`: `L_1 v = L_2 v = 0` implies `L_n v = 0` for all `n > 0`
- `norm_lower`: `‖L_(-n) v‖² = (2 n h + c (n³ - n)/12) ‖v‖²`
- `nonneg_weight`, `nonneg_charge`, `weight_eq_zero_of_charge_eq_zero`: `h ≥ 0`, `c ≥ 0`, and for
  `c = 0` only `h = 0`
- `levelTwo_det`, `kacDet_nonneg`: the determinant of the second level
- `kacDet_half_eq_zero_iff`, `weight_mem_of_charge_half`: for `c = 1/2`

## Not covered
Verma modules, the determinant of higher levels (Kac), the classification of the unitary
representations for `c < 1` (Friedan, Qiu, Shenker).

## References
- A. A. Belavin, A. M. Polyakov, A. B. Zamolodchikov, *Infinite conformal symmetry in
  two-dimensional quantum field theory*, Nucl. Phys. B **241**, 333 (1984),
  doi 10.1016/0550-3213(84)90052-X
- D. Friedan, Z. Qiu, S. Shenker, *Conformal Invariance, Unitarity, and Critical Exponents in Two
  Dimensions*, Phys. Rev. Lett. **52**, 1575 (1984), doi 10.1103/PhysRevLett.52.1575
-/

@[expose] public noncomputable section

namespace PhysicsMath.QuantumFieldTheory.ConformalSymmetry

open PhysicsMath.Mathematics
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {c h : ℂ} {R : VirasoroRep V c} {v : V}

/-- `v` is a **primary state** of the energy `h`: `L_0 v = h v` and `L_n v = 0` for `n > 0`. -/
structure IsPrimary (R : VirasoroRep V c) (h : ℂ) (v : V) : Prop where
  zero : R.L 0 v = h • v
  pos : ∀ n : ℤ, 0 < n → R.L n v = 0

/-- The **adjoint condition** `L_n† = L_(-n)` for a form `B`. -/
def IsAdjointPair (R : VirasoroRep V c) (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  ∀ (n : ℤ) (x y : V), B (R.L n x) y = B x (R.L (-n) y)

theorem virasoroCocycle_of_add_ne_zero (c : ℂ) {m n : ℤ} (hmn : m + n ≠ 0) :
    virasoroCocycle c m n = 0 :=
  ite_eq_right hmn

/-- `L_1 v = L_2 v = 0` implies `L_n v = 0` for all `n > 0`. -/
theorem IsPrimary.of_one_two (h0 : R.L 0 v = h • v) (h1 : R.L 1 v = 0) (h2 : R.L 2 v = 0) :
    IsPrimary R h v := by
  have key : ∀ k : ℕ, R.L (k + 2) v = 0 := by
    intro k
    induction k with
    | zero => simpa using h2
    | succ k ih =>
      have c := R.comm_apply (k + 2) 1 v
      rw [h1, ih, map_zero, map_zero, zero_add,
        virasoroCocycle_of_add_ne_zero _ (by omega), zero_smul, add_zero] at c
      have e : ((k + 2 : ℤ) : ℂ) - (1 : ℤ) ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast (show (k + 2 : ℤ) ≠ 1 by omega)
      rw [show ((k + 1 : ℕ) : ℤ) + 2 = k + 2 + 1 by push_cast; ring]
      exact (smul_eq_zero.1 c.symm).resolve_left e
  refine ⟨h0, fun n hn => ?_⟩
  obtain rfl | hn2 : n = 1 ∨ 2 ≤ n := by omega
  · exact h1
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨(n - 2).toNat, by omega⟩
    exact key k

/-! ### The algebra of the lowest levels -/

/-- The factor `2 n h + c (n³ - n)/12` of the norm of `L_(-n) v`. -/
def levelNorm (c h : ℂ) (n : ℤ) : ℂ := 2 * n * h + c * ((n : ℂ) ^ 3 - n) / 12

/-- `L_0 L_(-n) v = (h + n) L_(-n) v`. -/
theorem zero_lower (hv : IsPrimary R h v) (n : ℤ) :
    R.L 0 (R.L (-n) v) = (h + n) • R.L (-n) v := by
  have e : virasoroCocycle c 0 (-n) = 0 := by
    unfold virasoroCocycle
    split_ifs <;> simp
  rw [R.comm_apply, hv.zero, map_smul, e, zero_smul, add_zero, zero_add, ← add_smul]
  push_cast
  ring_nf

/-- `L_n L_(-n) v = (2 n h + c (n³ - n)/12) v` for `n > 0`. -/
theorem raise_lower (hv : IsPrimary R h v) {n : ℤ} (hn : 0 < n) :
    R.L n (R.L (-n) v) = levelNorm c h n • v := by
  rw [R.comm_apply, hv.pos n hn, map_zero, zero_add, add_neg_cancel, hv.zero, smul_smul,
    virasoroCocycle, ite_eq_left (add_neg_cancel n), ← add_smul, levelNorm]
  push_cast
  ring_nf

/-- `L_n L_(-n) L_(-n) v = 2 (N + n²) L_(-n) v` with `N = levelNorm c h n`. -/
theorem raise_lower_lower (hv : IsPrimary R h v) {n : ℤ} (hn : 0 < n) :
    R.L n (R.L (-n) (R.L (-n) v))
      = (2 * (levelNorm c h n + (n : ℂ) ^ 2)) • R.L (-n) v := by
  rw [R.comm_apply, raise_lower hv hn, map_smul, add_neg_cancel, zero_lower hv, smul_smul,
    virasoroCocycle, ite_eq_left (add_neg_cancel n), ← add_smul, ← add_smul, levelNorm]
  push_cast
  ring_nf

/-- `L_(2n) L_(-n) L_(-n) v = 3 n N v` with `N = levelNorm c h n`. -/
theorem raise_two_lower_lower (hv : IsPrimary R h v) {n : ℤ} (hn : 0 < n) :
    R.L (2 * n) (R.L (-n) (R.L (-n) v)) = (3 * n * levelNorm c h n) • v := by
  have first : R.L (2 * n) (R.L (-n) v) = 0 := by
    rw [R.comm_apply, hv.pos (2 * n) (by omega), map_zero, zero_add,
      virasoroCocycle_of_add_ne_zero _ (by omega), zero_smul, add_zero,
      show 2 * n + -n = n by ring, hv.pos n hn, smul_zero]
  rw [R.comm_apply, first, map_zero, zero_add, virasoroCocycle_of_add_ne_zero _ (by omega),
    zero_smul, add_zero, show 2 * n + -n = n by ring, raise_lower hv hn, smul_smul]
  push_cast
  ring_nf

/-! ### Norms -/

variable {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}

/-- `⟨L_(-n) x, y⟩ = ⟨x, L_n y⟩`. -/
theorem IsAdjointPair.lower (hB : IsAdjointPair R B) (n : ℤ) (x y : V) :
    B (R.L (-n) x) y = B x (R.L n y) := by
  rw [hB, neg_neg]

/-- **The norm of `L_(-n) v`**: `‖L_(-n) v‖² = (2 n h + c (n³ - n)/12) ‖v‖²`. -/
theorem norm_lower (hv : IsPrimary R h v) (hB : IsAdjointPair R B) {n : ℤ} (hn : 0 < n) :
    B (R.L (-n) v) (R.L (-n) v) = levelNorm c h n * B v v := by
  rw [hB.lower, raise_lower hv hn, map_smul, smul_eq_mul]

/-- `⟨L_(-2n) v, L_(-n) L_(-n) v⟩ = 3 n N ‖v‖²`. -/
theorem inner_lower_two (hv : IsPrimary R h v) (hB : IsAdjointPair R B) {n : ℤ} (hn : 0 < n) :
    B (R.L (-(2 * n)) v) (R.L (-n) (R.L (-n) v)) = 3 * n * levelNorm c h n * B v v := by
  rw [hB.lower, raise_two_lower_lower hv hn, map_smul, smul_eq_mul]

/-- `‖L_(-n) L_(-n) v‖² = 2 N (N + n²) ‖v‖²`. -/
theorem norm_lower_lower (hv : IsPrimary R h v) (hB : IsAdjointPair R B) {n : ℤ} (hn : 0 < n) :
    B (R.L (-n) (R.L (-n) v)) (R.L (-n) (R.L (-n) v))
      = 2 * levelNorm c h n * (levelNorm c h n + (n : ℂ) ^ 2) * B v v := by
  rw [hB.lower, raise_lower_lower hv hn, map_smul, smul_eq_mul, norm_lower hv hB hn]
  ring

/-! ### Positivity -/

/-- The determinant of the form on `L_(-2) v`, `L_(-1) L_(-1) v` for `‖v‖ = 1`. -/
def kacDet (c h : ℝ) : ℝ := 2 * h * (16 * h ^ 2 + 2 * h * (c - 5) + c)

section Positive

variable {c h : ℝ} {R : VirasoroRep V c}

private theorem levelNorm_ofReal (c h : ℝ) (n : ℤ) :
    levelNorm c h n = ((2 * n * h + c * ((n : ℝ) ^ 3 - n) / 12 : ℝ) : ℂ) := by
  unfold levelNorm
  push_cast
  ring

/-- With a positive form the factor `levelNorm` is nonnegative. -/
theorem levelNorm_re_nonneg (hv : IsPrimary R h v) (hB : IsAdjointPair R B)
    (hpos : ∀ x, 0 ≤ (B x x).re) (hv0 : 0 < (B v v).re) {n : ℤ} (hn : 0 < n) :
    0 ≤ 2 * n * h + c * ((n : ℝ) ^ 3 - n) / 12 := by
  have := hpos (R.L (-n) v)
  rw [norm_lower hv hB hn, levelNorm_ofReal, Complex.re_ofReal_mul] at this
  exact nonneg_of_mul_nonneg_left this hv0

/-- **The energy is not negative**: `h ≥ 0`. -/
theorem nonneg_weight (hv : IsPrimary R h v) (hB : IsAdjointPair R B)
    (hpos : ∀ x, 0 ≤ (B x x).re) (hv0 : 0 < (B v v).re) : 0 ≤ h := by
  have := levelNorm_re_nonneg hv hB hpos hv0 one_pos
  norm_num at this
  linarith

/-- **The central charge is not negative**: `c ≥ 0`. -/
theorem nonneg_charge (hv : IsPrimary R h v) (hB : IsAdjointPair R B)
    (hpos : ∀ x, 0 ≤ (B x x).re) (hv0 : 0 < (B v v).re) : 0 ≤ c := by
  by_contra hc
  rw [not_le] at hc
  have h0 := nonneg_weight hv hB hpos hv0
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (24 * h / -c + 1))
  have hn2 : (2 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn1 : 24 * h < ((n : ℝ) - 1) * -c := by
    have := (le_max_right _ _).trans_lt hn
    rwa [← lt_sub_iff_add_lt, div_lt_iff₀ (neg_pos.2 hc)] at this
  have key := levelNorm_re_nonneg hv hB hpos hv0 (n := n) (by exact_mod_cast two_pos.trans hn2)
  push_cast at key
  have h1 : 24 * h + c * ((n : ℝ) ^ 2 - 1) < 0 := by
    have : 24 * h + c * ((n : ℝ) ^ 2 - 1) = 24 * h - ((n : ℝ) - 1) * -c * (n + 1) := by ring
    rw [this, sub_neg]
    refine hn1.trans_le (le_mul_of_one_le_right ?_ (by linarith))
    exact mul_nonneg (by linarith) (neg_nonneg.2 hc.le)
  have h2 := mul_neg_of_pos_of_neg (show (0 : ℝ) < n by linarith) h1
  linarith

/-- The Gram determinant of `L_(-2n) v` and `L_(-n) L_(-n) v` is not negative. -/
private theorem gram_two_nonneg (hv : IsPrimary R h v) (hB : IsAdjointPair R B)
    (hsymm : B.IsSymm) (hpos : ∀ x, 0 ≤ (B x x).re) (hv0 : 0 < (B v v).re) {n : ℤ}
    (hn : 0 < n) {a a' : ℝ} (ha : levelNorm c h n = a) (ha' : levelNorm c h (2 * n) = a') :
    0 ≤ a' * (2 * a * (a + n ^ 2)) - (3 * n * a) ^ 2 := by
  have cs := norm_sq_le_of_hermitian_nonneg hsymm hpos (R.L (-(2 * n)) v)
    (R.L (-n) (R.L (-n) v))
  rw [inner_lower_two hv hB hn, norm_lower hv hB (by omega : 0 < 2 * n),
    norm_lower_lower hv hB hn, ha, ha'] at cs
  have im : (B v v).im = 0 := Complex.conj_eq_iff_im.1 (hsymm.eq v v)
  have e : B v v = ((B v v).re : ℂ) := (Complex.ext rfl (by rw [Complex.ofReal_im, im]))
  rw [e] at cs
  set t := (B v v).re
  have e1 : (3 * (n : ℂ) * a * t) = ((3 * n * a * t : ℝ) : ℂ) := by push_cast; rfl
  have e2 : (2 * (a : ℂ) * (a + (n : ℂ) ^ 2) * t)
      = ((2 * a * (a + n ^ 2) * t : ℝ) : ℂ) := by push_cast; rfl
  have e3 : (a' : ℂ) * t = ((a' * t : ℝ) : ℂ) := by push_cast; rfl
  rw [e1, e2, e3, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re,
    Complex.ofReal_re] at cs
  refine nonneg_of_mul_nonneg_left (b := t ^ 2) ?_ (pow_pos hv0 2)
  linear_combination cs

/-- **The determinant of the second level**, for any form with `L_n† = L_(-n)`. -/
theorem levelTwo_det (hv : IsPrimary R h v) (hB : IsAdjointPair R B) :
    B (R.L (-2) v) (R.L (-2) v) * B (R.L (-1) (R.L (-1) v)) (R.L (-1) (R.L (-1) v))
      - B (R.L (-2) v) (R.L (-1) (R.L (-1) v)) * B (R.L (-2) v) (R.L (-1) (R.L (-1) v))
      = kacDet c h * B v v ^ 2 := by
  have e2 := inner_lower_two hv hB (n := 1) one_pos
  rw [show -(2 * (1 : ℤ)) = -2 by rfl] at e2
  rw [norm_lower hv hB two_pos, norm_lower_lower hv hB one_pos, e2, levelNorm, levelNorm, kacDet]
  push_cast
  ring

/-- **Unitarity at the second level**: `2 h (16 h² + 2 h (c - 5) + c) ≥ 0`. -/
theorem kacDet_nonneg (hv : IsPrimary R h v) (hB : IsAdjointPair R B) (hsymm : B.IsSymm)
    (hpos : ∀ x, 0 ≤ (B x x).re) (hv0 : 0 < (B v v).re) : 0 ≤ kacDet c h := by
  have := gram_two_nonneg hv hB hsymm hpos hv0 (n := 1) one_pos
    (a := 2 * h) (a' := 4 * h + c / 2)
    (by rw [levelNorm]; push_cast; ring) (by rw [levelNorm]; push_cast; ring)
  refine this.trans_eq ?_
  rw [kacDet]
  push_cast
  ring

/-- **For `c = 0` the energy vanishes**: the levels `2n` for large `n` exclude `h > 0`. -/
theorem weight_eq_zero_of_charge_eq_zero (hv : IsPrimary R h v) (hB : IsAdjointPair R B)
    (hsymm : B.IsSymm) (hpos : ∀ x, 0 ≤ (B x x).re) (hv0 : 0 < (B v v).re) (hc : c = 0) :
    h = 0 := by
  refine le_antisymm ?_ (nonneg_weight hv hB hpos hv0)
  by_contra hh
  rw [not_le] at hh
  obtain ⟨n, hn⟩ := exists_nat_gt (8 * h / 5)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have := gram_two_nonneg hv hB hsymm hpos hv0 (n := n) (by exact_mod_cast hn0)
    (a := 2 * n * h) (a' := 4 * n * h)
    (by rw [levelNorm, hc]; push_cast; ring) (by rw [levelNorm, hc]; push_cast; ring)
  have h1 : 8 * h - 5 * (n : ℝ) < 0 := by
    rw [div_lt_iff₀ (by norm_num)] at hn
    linarith
  have h2 := mul_neg_of_pos_of_neg (show (0 : ℝ) < 4 * n ^ 3 * h ^ 2 by positivity) h1
  push_cast at this
  exact absurd this (not_le.2 (lt_of_eq_of_lt (by ring) h2))

/-- For `c = 0` all states `L_(-n) v` have the norm zero. -/
theorem norm_lower_eq_zero_of_charge_eq_zero (hv : IsPrimary R h v) (hB : IsAdjointPair R B)
    (hsymm : B.IsSymm) (hpos : ∀ x, 0 ≤ (B x x).re) (hv0 : 0 < (B v v).re) (hc : c = 0)
    {n : ℤ} (hn : 0 < n) : B (R.L (-n) v) (R.L (-n) v) = 0 := by
  rw [norm_lower hv hB hn, levelNorm,
    weight_eq_zero_of_charge_eq_zero hv hB hsymm hpos hv0 hc, hc]
  simp

end Positive

/-! ### The central charge of the Ising model -/

/-- For `c = 1/2` the determinant of the second level vanishes exactly at `h = 0, 1/16, 1/2`. -/
theorem kacDet_half_eq_zero_iff (h : ℝ) :
    kacDet (1 / 2) h = 0 ↔ h = 0 ∨ h = 1 / 16 ∨ h = 1 / 2 := by
  have e : kacDet (1 / 2) h = 32 * h * (h - 1 / 16) * (h - 1 / 2) := by
    unfold kacDet
    ring
  rw [e, mul_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc,
    or_iff_right (by norm_num : (32 : ℝ) ≠ 0)]

/-- A unitary representation with `c = 1/2` has `0 ≤ h ≤ 1/16` or `h ≥ 1/2`. -/
theorem weight_mem_of_charge_half {h : ℝ} {R : VirasoroRep V ((1 / 2 : ℝ) : ℂ)}
    {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hv : IsPrimary R h v) (hB : IsAdjointPair R B)
    (hsymm : B.IsSymm) (hpos : ∀ x, 0 ≤ (B x x).re) (hv0 : 0 < (B v v).re) :
    0 ≤ h ∧ (h ≤ 1 / 16 ∨ 1 / 2 ≤ h) := by
  have h0 := nonneg_weight hv hB hpos hv0
  refine ⟨h0, ?_⟩
  by_contra hh
  rw [not_or, not_le, not_le] at hh
  have := kacDet_nonneg hv hB hsymm hpos hv0
  have e : kacDet (1 / 2) h = 32 * h * (h - 1 / 16) * (h - 1 / 2) := by
    unfold kacDet
    ring
  have : 32 * h * (h - 1 / 16) * (h - 1 / 2) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith

end PhysicsMath.QuantumFieldTheory.ConformalSymmetry

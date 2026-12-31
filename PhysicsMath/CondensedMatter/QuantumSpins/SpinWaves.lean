module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import PhysicsMath.CondensedMatter.QuantumSpins.Heisenberg

/-!
# Spin waves of the ferromagnetic chain

On the ring of `L ≥ 2` sites with `H = -J ∑ S_x · S_{x+1}`, the state with one spin lowered by one
unit, superposed with the phases `χ x` of a character of the ring, `∑_x χ(x) S_x^- |↑⟩`, is an
exact eigenstate. Its energy lies `2 J s (1 - cos k)` above that of the state with all spins up,
where `χ x = e^{ikx}`.

## Physical assumptions
None beyond the postulates of quantum mechanics; the Hamiltonian describes the system.

## Main definitions
- `magnon n χ`: `∑_x χ(x) S_x^- |↑⟩`
- `ringCoupling J`: the coupling `J` from every site `x` to `x + 1`

## Main results
- `heisenberg_mulVec_magnon`: `H ψ = (E₀ + 2 J s (1 - cos k)) ψ`
- `magnon_ne_zero`: `ψ ≠ 0` for `s > 0`
- `ferromagnetEnergy_ringCoupling`: `E₀ = -J L s²`

## Not covered
States with more than one lowered spin, which interact.

## References
- H. Tasaki, *Physics and Mathematics of Quantum Many-Body Systems* (2020), ch. 2
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.QuantumMechanics.AngularMomentum

/-! ### One lowered spin -/

section

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (n : ℕ) [NeZero n]

/-- The configuration in which only the spin at `z` is lowered, by one unit. -/
def lowered (z : Λ) : Λ → Fin (n + 1) := Pi.single z 1

/-- The second level of a spin `s > 0` has the number one. -/
private theorem val_one_level : ((1 : Fin (n + 1)) : ℕ) = 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  subst hk
  rfl

/-- `S_x^+` raises the lowered spin again, and annihilates the other spins. -/
private theorem ladderUp_mulVec_lowered (x z : Λ) :
    ladderUp n x *ᵥ ket (lowered n z)
      = if x = z then ((√n : ℝ) : ℂ) • allUp n else 0 := by
  have h1 := val_one_level n
  rw [ladderUp_eq, onSite_mulVec_ket]
  split_ifs with h
  · subst h
    rw [sum_eq_single 0]
    · have hu : Function.update (lowered n x) x 0 = 0 := by
        rw [lowered, Pi.single, Function.update_idem]
        exact Function.update_eq_self x (0 : Λ → Fin (n + 1))
      rw [hu, lowered, Pi.single_eq_same, raiseMatrix, ite_eq_left (by rw [h1, Fin.val_zero]), h1,
        one_mul, Nat.cast_one, one_mul, add_sub_cancel_right, allUp]
    · intro q _ hq
      rw [lowered, Pi.single_eq_same, raiseMatrix, ite_eq_right, zero_smul]
      rw [h1]
      exact fun h => hq (Fin.ext (by simpa using h))
    · simp
  · refine sum_eq_zero fun q _ => ?_
    rw [lowered, Pi.single_eq_of_ne h, raiseMatrix, ite_eq_right (by simp), zero_smul]

/-- `S_x^-` lowers one spin of the state with all spins up, with the factor `√(2s)`. -/
theorem ladderDown_mulVec_allUp (x : Λ) :
    ladderDown n x *ᵥ allUp n = ((√n : ℝ) : ℂ) • ket (lowered n x) := by
  have h1 := val_one_level n
  rw [ladderDown_eq, allUp, onSite_mulVec_ket, sum_eq_single 1]
  · rw [conjTranspose_apply, raiseMatrix, ite_eq_left (by rw [h1]; rfl), h1, Nat.cast_one, one_mul,
      one_mul, add_sub_cancel_right, Complex.star_def, Complex.conj_ofReal]
    rfl
  · intro q _ hq
    rw [conjTranspose_apply, raiseMatrix, ite_eq_right, star_zero, zero_smul]
    exact fun h => hq (Fin.ext (by rw [h1]; simpa using h.symm))
  · simp

/-- **`S_x · S_y` on a state with one lowered spin**: the diagonal value `s²`, and the lowered
spin moves between `x` and `y`. -/
theorem spinDot_mulVec_lowered {x y : Λ} (hxy : x ≠ y) (z : Λ) :
    spinDot n x y *ᵥ ket (lowered n z)
      = (((n / 2) ^ 2 : ℝ) : ℂ) • ket (lowered n z)
        + ((n / 2 : ℝ) : ℂ) • ((if z = x then ket (lowered n y) - ket (lowered n x) else 0)
          + (if z = y then ket (lowered n x) - ket (lowered n y) else 0)) := by
  have h1 := val_one_level n
  have hz : ∀ w : Λ, spin n w 2 *ᵥ ket (lowered n z)
      = ((n / 2 - if w = z then 1 else 0 : ℝ) : ℂ) • ket (lowered n z) := fun w => by
    rw [spin_two_mulVec_ket, lowered, Pi.single_apply]
    split_ifs <;> simp only [h1, Fin.val_zero, Nat.cast_one, Nat.cast_zero]
  have hzz : spin n x 2 *ᵥ (spin n y 2 *ᵥ ket (lowered n z))
      = (((n / 2 - if x = z then 1 else 0) * (n / 2 - if y = z then 1 else 0) : ℝ) : ℂ)
        • ket (lowered n z) := by
    rw [hz, mulVec_smul, hz, smul_smul, ← Complex.ofReal_mul, mul_comm]
  have hflip : ∀ a b : Λ, a ≠ b → (ladderUp n a * ladderDown n b) *ᵥ ket (lowered n z)
      = if a = z then (n : ℂ) • ket (lowered n b) else 0 := by
    intro a b hab
    have hcomm : Commute (ladderUp n a) (ladderDown n b) := by
      rw [ladderUp_eq, ladderDown_eq]
      exact (isSupportedOn_onSite a _).commute (isSupportedOn_onSite b _)
        (disjoint_singleton.2 hab)
    rw [hcomm.eq, ← mulVec_mulVec, ladderUp_mulVec_lowered]
    split_ifs
    · rw [mulVec_smul, ladderDown_mulVec_allUp, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
    · rw [mulVec_zero]
  have hflip' : (ladderDown n x * ladderUp n y) *ᵥ ket (lowered n z)
      = if y = z then (n : ℂ) • ket (lowered n x) else 0 := by
    rw [← mulVec_mulVec, ladderUp_mulVec_lowered]
    split_ifs
    · rw [mulVec_smul, ladderDown_mulVec_allUp, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
    · rw [mulVec_zero]
  rw [spinDot_eq_ladder, add_mulVec, smul_mulVec, add_mulVec, ← mulVec_mulVec, hzz,
    hflip x y hxy, hflip']
  simp only [eq_comm (b := z)]
  by_cases hx : z = x
  · subst hx
    simp only [ite_eq_left, ite_eq_right hxy, Complex.ofReal_mul, Complex.ofReal_sub]
    push_cast
    module
  by_cases hy : z = y
  · subst hy
    simp only [ite_eq_left, ite_eq_right hx]
    push_cast
    module
  simp only [ite_eq_right hx, ite_eq_right hy]
  push_cast
  module

end

/-! ### The ring -/

variable (n : ℕ) {L : ℕ} [NeZero L]

/-- The coupling `J` between every site `x` of the ring and the next one `x + 1`. -/
def ringCoupling (J : ℝ) (x y : ZMod L) : ℝ := if y = x + 1 then J else 0

/-- The Hamiltonian of the ring is a sum over the bonds. -/
theorem heisenberg_ringCoupling (J : ℝ) :
    heisenberg n (ringCoupling (L := L) J)
      = (J : ℂ) • ∑ x : ZMod L, spinDot n x (x + 1) := by
  rw [heisenberg, smul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (x + 1)]
  · rw [ringCoupling, ite_eq_left rfl]
  · intro y _ hy
    rw [ringCoupling, ite_eq_right hy, Complex.ofReal_zero, zero_smul]
  · simp

/-- The energy of the state with all spins up on a ring of at least two sites is `-J L s²`. -/
theorem ferromagnetEnergy_ringCoupling [Fact (1 < L)] (J : ℝ) :
    ferromagnetEnergy n (ringCoupling (L := L) J) = -(J * L * (n / 2) ^ 2) := by
  have h : ∀ x : ZMod L, ∑ y, ringCoupling J x y * maxSpinDot n x y = J * (n / 2) ^ 2 := by
    intro x
    have hne : x ≠ x + 1 := fun h => one_ne_zero (add_left_cancel (h.symm.trans (add_zero x).symm))
    rw [sum_eq_single (x + 1)]
    · rw [ringCoupling, ite_eq_left rfl, maxSpinDot, ite_eq_right hne]
    · intro y _ hy
      rw [ringCoupling, ite_eq_right hy, zero_mul]
    · simp
  rw [ferromagnetEnergy]
  simp only [h, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  ring

/-- The **one-magnon state** `∑_x χ(x) S_x^- |↑⟩`. -/
noncomputable def magnon (χ : AddChar (ZMod L) ℂ) :
    Config (fun _ : ZMod L => Fin (n + 1)) → ℂ :=
  ∑ x, χ x • (ladderDown n x *ᵥ allUp n)

/-- The one-magnon state is not zero if `s > 0`. -/
theorem magnon_ne_zero [NeZero n] (χ : AddChar (ZMod L) ℂ) : magnon n χ ≠ 0 := by
  intro h
  have h1 : (1 : Fin (n + 1)) ≠ 0 := fun h => by
    rw [Fin.ext_iff, val_one_level n, Fin.val_zero] at h
    exact one_ne_zero h
  have h0 := congrFun h (lowered n (0 : ZMod L))
  simp only [magnon, ladderDown_mulVec_allUp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at h0
  rw [sum_eq_single 0] at h0
  · rw [AddChar.map_zero_eq_one, one_mul, ket, Pi.single_eq_same, mul_one,
      Complex.ofReal_eq_zero, Real.sqrt_eq_zero (Nat.cast_nonneg n), Nat.cast_eq_zero] at h0
    exact NeZero.ne n h0
  · intro x _ hx
    have : lowered n (0 : ZMod L) ≠ lowered n x := fun he => by
      have := congrFun he 0
      rw [lowered, lowered, Pi.single_eq_same, Pi.single_eq_of_ne hx.symm] at this
      exact h1 this
    rw [ket, Pi.single_eq_of_ne this, mul_zero, mul_zero]
  · simp

/-- **Spin waves**: on the ring with `H = -J ∑ S_x · S_{x+1}` the one-magnon state with the phases
`χ(x) = e^{ikx}` is an eigenstate, `2 J s (1 - cos k)` above the energy `-J L s²`. -/
theorem heisenberg_mulVec_magnon [Fact (1 < L)] (J : ℝ) (χ : AddChar (ZMod L) ℂ) :
    heisenberg n (-ringCoupling (L := L) J) *ᵥ magnon n χ
      = ((ferromagnetEnergy n (ringCoupling (L := L) J) + 2 * J * (n / 2) * (1 - (χ 1).re) : ℝ) : ℂ)
        • magnon n χ := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- a spin `0` cannot be lowered, so the state vanishes
    have h0 : magnon 0 χ = 0 := by
      refine sum_eq_zero fun x _ => ?_
      have hr : raiseMatrix 1 0 = 0 := by
        ext i j
        rw [raiseMatrix, ite_eq_right, Matrix.zero_apply]
        omega
      rw [ladderDown_eq, hr, conjTranspose_zero, map_zero, zero_mulVec, smul_zero]
    rw [h0, mulVec_zero, smul_zero]
  have : NeZero n := ⟨hn⟩
  set v : ZMod L → Config (fun _ : ZMod L => Fin (n + 1)) → ℂ := fun z => ket (lowered n z)
    with hv
  set ψ := ∑ z, χ z • v z with hψ
  have hmag : magnon n χ = ((√n : ℝ) : ℂ) • ψ := by
    simp only [magnon, ladderDown_mulVec_allUp, hψ, smul_sum]
    exact sum_congr rfl fun z _ => smul_comm _ _ _
  -- the lowered spin moves along a bond
  have hbond : ∀ x : ZMod L, spinDot n x (x + 1) *ᵥ ψ
      = (((n / 2) ^ 2 : ℝ) : ℂ) • ψ
        + ((n / 2 : ℝ) : ℂ) • ((χ x - χ (x + 1)) • (v (x + 1) - v x)) := by
    intro x
    have hne : x ≠ x + 1 := fun h => one_ne_zero (add_left_cancel (h.symm.trans (add_zero x).symm))
    rw [hψ, mulVec_sum]
    simp only [hv, mulVec_smul, spinDot_mulVec_lowered n hne, smul_add, sum_add_distrib]
    congr 1
    · rw [smul_sum]
      exact sum_congr rfl fun z _ => smul_comm _ _ _
    simp only [smul_comm (χ _) (((n / 2 : ℝ)) : ℂ), ← smul_add, smul_ite, smul_zero, sum_ite_eq',
      mem_univ, ite_true]
    congr 1
    module
  have hshift : ∑ x, (χ x - χ (x + 1)) • (v (x + 1) - v x)
      = ((2 * (χ 1).re - 2 : ℝ) : ℂ) • ψ := by
    have hconj : χ (-1) = (starRingEnd ℂ) (χ 1) := AddChar.map_neg_eq_conj χ 1
    have h1 : ∑ x, (χ x - χ (x + 1)) • v (x + 1) = (χ (-1) - 1) • ψ := by
      rw [hψ, smul_sum, ← Equiv.sum_comp (Equiv.subRight (1 : ZMod L))]
      refine sum_congr rfl fun z _ => ?_
      rw [Equiv.subRight_apply, sub_add_cancel, smul_smul, sub_eq_add_neg z 1,
        AddChar.map_add_eq_mul]
      ring_nf
    have h2 : ∑ x, (χ x - χ (x + 1)) • v x = (1 - χ 1) • ψ := by
      rw [hψ, smul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [AddChar.map_add_eq_mul, smul_smul]
      ring_nf
    simp only [smul_sub, sum_sub_distrib, h1, h2]
    rw [← sub_smul, hconj]
    congr 1
    have hre : χ 1 + (starRingEnd ℂ) (χ 1) = 2 * ((χ 1).re : ℂ) := by
      rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
    push_cast
    linear_combination hre
  have hneg : -ringCoupling (L := L) J = ringCoupling (-J) := by
    funext x y
    simp only [ringCoupling, Pi.neg_apply]
    split_ifs <;> simp
  rw [hmag, mulVec_smul, smul_comm, hneg, heisenberg_ringCoupling, smul_mulVec, sum_mulVec]
  congr 1
  simp only [hbond, sum_add_distrib, sum_const, card_univ, ZMod.card, ← smul_sum, hshift]
  rw [ferromagnetEnergy_ringCoupling]
  push_cast
  module

end PhysicsMath.CondensedMatter.QuantumSpins

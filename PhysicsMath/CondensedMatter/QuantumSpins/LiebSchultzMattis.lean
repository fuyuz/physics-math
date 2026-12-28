module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PhysicsMath.CondensedMatter.QuantumSpins.GroundState
public import PhysicsMath.CondensedMatter.QuantumSpins.SpinWaves

/-!
# The theorem of Lieb, Schultz and Mattis

An antiferromagnetic Heisenberg chain of half-odd-integer spins `s` on a ring of even length `L`
cannot have both a unique ground state and an energy gap that stays open as `L → ∞`: if the ground
state is unique, the twisted state `exp (2πi/L ∑ x S_x^z) ψ` or its mirror twist is orthogonal to
it and lies at most `2π² J s (s+1) / L` above it.

The symmetries used are the translation by one site and the rotations of all spins (`SU(2)`, to
show that the ground state has `S^z = 0`).

## Physical assumptions
None beyond the postulates of quantum mechanics; the Hamiltonian describes the system. That the
ground state is unique is a hypothesis of the theorem; for the chain it follows from the theorem
of Marshall, Lieb and Mattis.

## Main results
- `liebSchultzMattis`: a normalized state orthogonal to the ground state with energy at most
  `E + 2π² J s (s+1) / L`
- `liebSchultzMattis_gap`: there is an energy level in `(E, E + 2π² J s (s+1) / L]`

## References
- E. Lieb, T. Schultz, D. Mattis, Ann. Phys. 16, 407 (1961)
- I. Affleck, E. H. Lieb, Lett. Math. Phys. 12, 57 (1986)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder ComplexConjugate

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.QuantumMechanics.AngularMomentum

variable (n : ℕ) {L : ℕ} [NeZero L] {J E : ℝ}
  {ψ : Config (fun _ : ZMod L => Fin (n + 1)) → ℂ}

/-! ### Translation -/

/-- The configuration translated by one site. -/
def translate : Config (fun _ : ZMod L => Fin (n + 1)) ≃ Config fun _ : ZMod L => Fin (n + 1) :=
  Equiv.arrowCongr (Equiv.addRight 1).symm (Equiv.refl _)

omit [NeZero L] in
/-- The translated configuration has at `x` the spin of `x + 1`. -/
theorem translate_apply (σ : Config fun _ : ZMod L => Fin (n + 1)) (x : ZMod L) :
    translate n σ x = σ (x + 1) := by
  simp [translate, Equiv.arrowCongr]

/-- Translating a spin operator moves it to the next site. -/
theorem spin_submatrix_translate (x : ZMod L) (a : Fin 3) :
    (spin n x a).submatrix (translate n) (translate n) = spin n (x + 1) a := by
  ext σ τ
  have h : (∀ y, y ≠ x → σ (y + 1) = τ (y + 1)) ↔ ∀ y, y ≠ x + 1 → σ y = τ y := by
    refine ⟨fun h y hy => ?_, fun h y hy => h _ fun he => hy (add_right_cancel he)⟩
    have := h (y - 1) fun he => hy (by rw [← he, sub_add_cancel])
    rwa [sub_add_cancel] at this
  simp only [submatrix_apply, spin, onSite_apply, translate_apply, h]

/-- The Hamiltonian of the ring is invariant under translation. -/
theorem heisenberg_submatrix_translate (J : ℝ) :
    (heisenberg n (ringCoupling (L := L) J)).submatrix (translate n) (translate n)
      = heisenberg n (ringCoupling J) := by
  have hdot : ∀ x y : ZMod L, (spinDot n x y).submatrix (translate n) (translate n)
      = spinDot n (x + 1) (y + 1) := by
    intro x y
    have hmul : ∀ a, (spin n x a * spin n y a).submatrix (translate n) (translate n)
        = spin n (x + 1) a * spin n (y + 1) a := fun a => by
      rw [← submatrix_mul_equiv _ _ _ (translate n), spin_submatrix_translate,
        spin_submatrix_translate]
    ext σ τ
    simp only [spinDot, submatrix_apply, Matrix.sum_apply]
    exact sum_congr rfl fun a _ => congrFun (congrFun (hmul a) σ) τ
  rw [heisenberg_ringCoupling]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod L))]
  ext σ τ
  simp only [submatrix_apply, Matrix.smul_apply, Matrix.sum_apply, Equiv.coe_addRight]
  congr 1
  exact sum_congr rfl fun x _ => congrFun (congrFun (hdot x (x + 1)) σ) τ

/-! ### The twist -/

/-- The phase `exp (2πi/L ∑ x k_x)`, where `k_x = s - S_x^z`: the twist operator
`exp (-2πi/L ∑ x S_x^z)` up to a constant phase. -/
noncomputable def twist (σ : Config fun _ : ZMod L => Fin (n + 1)) : ℂ :=
  ZMod.stdAddChar (∑ x, x * ((σ x : ℕ) : ZMod L))

private theorem conj_twist_mul (σ : Config fun _ : ZMod L => Fin (n + 1)) :
    conj (twist n σ) * twist n σ = 1 := by
  rw [twist, Complex.conj_mul', ZMod.stdAddChar_apply, Circle.norm_coe, Complex.ofReal_one,
    one_pow]

/-- A flip of two neighbouring spins changes the twist phase by `exp (±2πi/L)`. -/
private theorem twist_of_hop {σ τ : Config fun _ : ZMod L => Fin (n + 1)} {x y : ZMod L}
    (hxy : x ≠ y) (h : ∀ z, z ≠ x → z ≠ y → σ z = τ z) (hx : (σ x : ℕ) + 1 = τ x)
    (hy : (τ y : ℕ) + 1 = σ y) : twist n τ = twist n σ * ZMod.stdAddChar (x - y) := by
  have hsum : ∑ z, z * ((τ z : ℕ) : ZMod L) - ∑ z, z * ((σ z : ℕ) : ZMod L) = x - y := by
    rw [← sum_sub_distrib, sum_eq_add x y hxy
      (fun z _ hz => by rw [h z hz.1 hz.2, sub_self]) (by simp) (by simp), ← hx, ← hy]
    push_cast
    ring
  rw [twist, twist, ← AddChar.map_add_eq_mul, ← hsum, add_sub_cancel]

/-- An entry of `S_x^+ S_y^-` vanishes unless it flips the two spins. -/
private theorem hop_of_ladder_ne_zero {σ τ : Config fun _ : ZMod L => Fin (n + 1)} {x y : ZMod L}
    (hxy : x ≠ y) (h : (ladderUp n x * ladderDown n y) σ τ ≠ 0) :
    (∀ z, z ≠ x → z ≠ y → σ z = τ z) ∧ (σ x : ℕ) + 1 = τ x ∧ (τ y : ℕ) + 1 = σ y := by
  rw [Matrix.mul_apply] at h
  obtain ⟨ρ, -, hρ⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [ladderUp_eq, ladderDown_eq, onSite_apply, onSite_apply] at hρ
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hρ
  rw [ite_ne_right_iff] at h1 h2
  obtain ⟨hσρ, hr1⟩ := h1
  obtain ⟨hρτ, hr2⟩ := h2
  rw [raiseMatrix, ite_ne_right_iff] at hr1
  rw [conjTranspose_apply, star_ne_zero, raiseMatrix, ite_ne_right_iff] at hr2
  refine ⟨fun z hx hy => (hσρ z hx).trans (hρτ z hy), ?_, ?_⟩
  · rw [hr1.1, hρτ x hxy]
  · rw [hr2.1, hσρ y hxy.symm]

/-- The transverse part `S_x^x S_y^x + S_x^y S_y^y` of the exchange. -/
private noncomputable def transverse (x y : ZMod L) : SpinOp (ZMod L) n :=
  spin n x 0 * spin n y 0 + spin n x 1 * spin n y 1

/-- **The twist on one bond**: it multiplies the transverse exchange by `cos (2π/L)`, averaged
over the two directions of the twist. -/
private theorem spinDot_twist {x y : ZMod L} (hxy : x ≠ y) (hy : y = x + 1)
    (σ τ : Config fun _ : ZMod L => Fin (n + 1)) :
    (conj (twist n σ) * twist n τ + twist n σ * conj (twist n τ)) * spinDot n x y σ τ
      = 2 * spinDot n x y σ τ
        + (2 * (Real.cos (2 * Real.pi / L) - 1) : ℝ) * transverse n x y σ τ := by
  have hdot : spinDot n x y = spin n x 2 * spin n y 2 + transverse n x y := by
    rw [spinDot, Fin.sum_univ_three, transverse, add_comm]
  have hz : (conj (twist n σ) * twist n τ + twist n σ * conj (twist n τ))
      * (spin n x 2 * spin n y 2) σ τ = 2 * (spin n x 2 * spin n y 2) σ τ := by
    rw [spin_two_eq_diagonal, spin_two_eq_diagonal, diagonal_mul_diagonal, diagonal_apply]
    split_ifs with h
    · subst h
      rw [mul_comm (twist n σ), conj_twist_mul, one_add_one_eq_two]
    · rw [mul_zero, mul_zero]
  have ht : (conj (twist n σ) * twist n τ + twist n σ * conj (twist n τ))
      * transverse n x y σ τ
      = (2 * Real.cos (2 * Real.pi / L) : ℝ) * transverse n x y σ τ := by
    rcases eq_or_ne (transverse n x y σ τ) 0 with h0 | h0
    · rw [h0, mul_zero, mul_zero]
    congr 1
    have hlad : transverse n x y = (2⁻¹ : ℂ) • (ladderUp n x * ladderDown n y
        + ladderUp n y * ladderDown n x) := by
      have hc : ladderDown n x * ladderUp n y = ladderUp n y * ladderDown n x := by
        rw [ladderUp_eq, ladderDown_eq]
        exact ((isSupportedOn_onSite x _).commute (isSupportedOn_onSite y _)
          (disjoint_singleton.2 hxy)).eq
      have h := spinDot_eq_ladder n x y
      rw [hdot, hc] at h
      exact add_left_cancel h
    have key : ∃ e : ZMod L, (e = 1 ∨ e = -1) ∧ twist n τ = twist n σ * ZMod.stdAddChar e := by
      rw [hlad, Matrix.smul_apply, Matrix.add_apply] at h0
      rcases ne_or_eq ((ladderUp n x * ladderDown n y) σ τ) 0 with h1 | h1
      · obtain ⟨h2, h3, h4⟩ := hop_of_ladder_ne_zero n hxy h1
        refine ⟨x - y, Or.inr ?_, twist_of_hop n hxy h2 h3 h4⟩
        rw [hy, sub_add_cancel_left]
      · rw [h1, zero_add] at h0
        obtain ⟨h2, h3, h4⟩ := hop_of_ladder_ne_zero n hxy.symm (right_ne_zero_of_smul h0)
        refine ⟨y - x, Or.inl ?_, twist_of_hop n hxy.symm h2 h3 h4⟩
        rw [hy, add_sub_cancel_left]
    obtain ⟨e, he, htw⟩ := key
    have hre : ZMod.stdAddChar e + conj (ZMod.stdAddChar e)
        = ((2 * Real.cos (2 * Real.pi / L) : ℝ) : ℂ) := by
      have h1 : ZMod.stdAddChar (1 : ZMod L) + conj (ZMod.stdAddChar (1 : ZMod L))
          = ((2 * Real.cos (2 * Real.pi / L) : ℝ) : ℂ) := by
        have hc : ZMod.stdAddChar (1 : ZMod L)
            = Complex.exp ((2 * Real.pi / L : ℝ) * Complex.I) := by
          have h := ZMod.stdAddChar_coe (N := L) 1
          rw [Int.cast_one] at h
          rw [h]
          push_cast
          ring_nf
        rw [Complex.add_conj, hc, Complex.exp_ofReal_mul_I_re]
      rcases he with rfl | rfl
      · exact h1
      · rw [AddChar.map_neg_eq_conj, Complex.conj_conj, add_comm, h1]
    rw [htw, map_mul, ← hre]
    linear_combination (ZMod.stdAddChar e + conj (ZMod.stdAddChar e)) * conj_twist_mul n σ
  rw [hdot, Matrix.add_apply, mul_add, mul_add, hz, ht]
  push_cast
  ring

/-! ### The ground state -/

/-- The unique ground state has no total spin along `z`, by rotation invariance. -/
private theorem totalSpin_mulVec_groundState
    (hψ : IsUniqueGroundState (heisenberg n (ringCoupling (L := L) J)) E ψ) :
    totalSpin n univ 2 *ᵥ ψ = 0 := by
  have h : ∀ a, ∃ c : ℂ, totalSpin n univ a *ᵥ ψ = c • ψ := fun a => hψ.unique _ <| by
    rw [mulVec_mulVec, ← (totalSpin_commute_heisenberg n _ a).eq, ← mulVec_mulVec, hψ.eigen,
      mulVec_smul]
  obtain ⟨a, ha⟩ := h 0
  obtain ⟨b, hb⟩ := h 1
  have h2 := congrArg (· *ᵥ ψ) (totalSpin_lie₀₁ n (univ : Finset (ZMod L)))
  simp only [sub_mulVec, ← mulVec_mulVec, ha, hb, mulVec_smul, smul_mulVec, smul_smul,
    mul_comm b a, sub_self] at h2
  exact (smul_eq_zero.1 h2.symm).resolve_left Complex.I_ne_zero

/-- The twisted ground state is orthogonal to the ground state: translation multiplies the twist
by `-1` for half-odd-integer spins. -/
private theorem sum_twist_groundState (hL : Even L) (hn : Odd n)
    (hψ : IsUniqueGroundState (heisenberg n (ringCoupling (L := L) J)) E ψ) :
    ∑ σ, conj (ψ σ) * ψ σ * twist n σ = 0 := by
  -- the translated ground state differs from it by a phase
  have htr : (heisenberg n (ringCoupling (L := L) J)) *ᵥ (ψ ∘ translate n)
      = (E : ℂ) • (ψ ∘ translate n) := by
    conv_lhs => rw [← heisenberg_submatrix_translate n J]
    rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
      hψ.eigen]
    rfl
  obtain ⟨c, hc⟩ := hψ.unique _ htr
  have hcψ : ∀ σ, ψ (translate n σ) = c * ψ σ := fun σ => congrFun hc σ
  have hcc : conj c * c = 1 := by
    have h : ∑ σ, conj (ψ (translate n σ)) * ψ (translate n σ) = 1 :=
      (Equiv.sum_comp (translate n) fun σ => conj (ψ σ) * ψ σ).trans hψ.normalized
    have h' : ∑ σ, conj (ψ σ) * ψ σ = 1 := hψ.normalized
    simp only [hcψ, map_mul, mul_mul_mul_comm (conj c), ← mul_sum, h', mul_one] at h
    exact h
  -- on the support of the ground state the translation changes the sign of the twist
  have hsign : ∀ σ, ψ σ ≠ 0 → twist n (translate n σ) = -twist n σ := by
    intro σ hσ
    have hz := congrFun (totalSpin_mulVec_groundState n hψ) σ
    rw [totalSpin_two_eq_diagonal, mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at hz
    have h0 := hz.resolve_right hσ
    rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero, sum_sub_distrib, sub_eq_zero, sum_const,
      card_univ, ZMod.card, nsmul_eq_mul] at h0
    have hnat : L * n = 2 * ∑ x, (σ x : ℕ) := by
      have : (L : ℝ) * n = 2 * ∑ x, ((σ x : ℕ) : ℝ) := by
        rw [← h0]
        ring
      exact_mod_cast this
    obtain ⟨M, hM⟩ := hL
    obtain ⟨k, hk⟩ := hn
    have hS : ∑ x, (σ x : ℕ) = L * k + M := by
      have h1 : L * n = 2 * (L * k + M) := by
        rw [hk, hM]
        ring
      omega
    have hSc : ∑ x, ((σ x : ℕ) : ZMod L) = (M : ZMod L) := by
      rw [← Nat.cast_sum, hS, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    have hshift : ∑ x, x * ((σ (x + 1) : ℕ) : ZMod L)
        = ∑ x, x * ((σ x : ℕ) : ZMod L) + -(M : ZMod L) := by
      rw [← hSc, ← sum_neg_distrib,
        ← Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) fun x => x * ((σ (x + 1) : ℕ) : ZMod L),
        ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [Equiv.subRight_apply, sub_add_cancel]
      ring
    have hhalf : ZMod.stdAddChar (-(M : ZMod L)) = -1 := by
      have h := ZMod.stdAddChar_coe (N := L) (-(M : ℤ))
      rw [Int.cast_neg, Int.cast_natCast] at h
      rw [h, ← Complex.exp_neg_pi_mul_I]
      congr 1
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => NeZero.ne L (by omega)
      have hLM : (L : ℂ) = 2 * M := by
        rw [hM, Nat.cast_add, two_mul]
      rw [hLM]
      push_cast
      field_simp
    simp only [twist, translate_apply, hshift, AddChar.map_add_eq_mul, hhalf, mul_neg_one]
  have hsum : ∑ σ, conj (ψ σ) * ψ σ * twist n σ = -∑ σ, conj (ψ σ) * ψ σ * twist n σ := by
    conv_lhs => rw [← Equiv.sum_comp (translate n)]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun σ _ => ?_
    rcases eq_or_ne (ψ σ) 0 with h0 | h0
    · simp [hcψ, h0]
    rw [hsign σ h0, hcψ, map_mul, mul_mul_mul_comm (conj c), hcc, one_mul, mul_neg]
  exact CharZero.eq_neg_self_iff.1 hsum

/-- **Lieb–Schultz–Mattis**: for half-odd-integer spins on a ring of even length with a unique
ground state there is a normalized state orthogonal to the ground state whose energy is at most
`2π² J s (s+1) / L` higher. -/
theorem liebSchultzMattis (hL : Even L) (hn : Odd n) (hJ : 0 ≤ J)
    (hψ : IsUniqueGroundState (heisenberg n (ringCoupling (L := L) J)) E ψ) :
    ∃ φ, star φ ⬝ᵥ φ = 1 ∧ star ψ ⬝ᵥ φ = 0
      ∧ (star φ ⬝ᵥ (heisenberg n (ringCoupling (L := L) J) *ᵥ φ)).re
        ≤ E + 2 * Real.pi ^ 2 * J * (n / 2 * (n / 2 + 1)) / L := by
  set H := heisenberg n (ringCoupling (L := L) J) with hH
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have : Fact (1 < L) := ⟨by
    obtain ⟨M, hM⟩ := hL
    have := NeZero.ne L
    omega⟩
  have hbond : ∀ x : ZMod L, x ≠ x + 1 := fun x h =>
    one_ne_zero (add_left_cancel (h.symm.trans (add_zero x).symm))
  -- the two twisted states
  have hnorm : ∀ w : Config (fun _ : ZMod L => Fin (n + 1)) → ℂ, (∀ σ, conj (w σ) * w σ = 1) →
      star (w * ψ) ⬝ᵥ (w * ψ) = 1 := by
    intro w hw
    rw [← hψ.normalized]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Pi.star_apply, Pi.mul_apply, Complex.star_def, map_mul]
    rw [mul_mul_mul_comm, hw, one_mul]
  have horth : star ψ ⬝ᵥ (twist n * ψ) = 0 ∧ star ψ ⬝ᵥ (star (twist n) * ψ) = 0 := by
    have h := sum_twist_groundState n hL hn hψ
    constructor
    · rw [← h]
      refine sum_congr rfl fun σ _ => ?_
      simp only [Pi.star_apply, Pi.mul_apply, Complex.star_def]
      ring
    · have h' := congrArg conj h
      rw [map_sum, map_zero] at h'
      rw [← h']
      refine sum_congr rfl fun σ _ => ?_
      simp only [Pi.star_apply, Pi.mul_apply, Complex.star_def, map_mul, Complex.conj_conj]
      ring
  set X : SpinOp (ZMod L) n := ∑ x : ZMod L, transverse n x (x + 1) with hX
  have hexp : star (twist n * ψ) ⬝ᵥ (H *ᵥ (twist n * ψ))
        + star (star (twist n) * ψ) ⬝ᵥ (H *ᵥ (star (twist n) * ψ))
      = 2 * (star ψ ⬝ᵥ (H *ᵥ ψ))
        + (2 * J * (Real.cos (2 * Real.pi / L) - 1) : ℝ) * (star ψ ⬝ᵥ (X *ᵥ ψ)) := by
    have hentry : ∀ σ τ, (conj (twist n σ) * twist n τ + twist n σ * conj (twist n τ)) * H σ τ
        = 2 * H σ τ + (2 * J * (Real.cos (2 * Real.pi / L) - 1) : ℝ) * X σ τ := by
      intro σ τ
      rw [hH, heisenberg_ringCoupling, hX]
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_left_comm, spinDot_twist n (hbond x) rfl]
      push_cast
      ring
    simp only [dotProduct, mulVec, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
    simp only [Pi.star_apply, Pi.mul_apply, Complex.star_def, map_mul, Complex.conj_conj]
    linear_combination (conj (ψ σ) * ψ τ) * hentry σ τ
  have henergy : star ψ ⬝ᵥ (H *ᵥ ψ) = (E : ℂ) := by
    rw [hψ.eigen, dotProduct_smul, hψ.normalized, smul_eq_mul, mul_one]
  have hX_ge : -((L : ℝ) * (n / 2 * (n / 2 + 1))) ≤ (star ψ ⬝ᵥ (X *ᵥ ψ)).re := by
    have h : ∀ x : ZMod L, -(n / 2 * (n / 2 + 1))
        ≤ (star ψ ⬝ᵥ (transverse n x (x + 1) *ᵥ ψ)).re := by
      intro x
      have hpos := posSemidef_transverse n (hbond x) (e := -1) (by norm_num)
        (a₁ := 0) (a₂ := 1) (c := 2) fun F => Fin.sum_univ_three F
      have h := (Complex.nonneg_iff.1 (hpos.dotProduct_mulVec_nonneg ψ)).1
      rw [← transverse, sub_mulVec, dotProduct_sub, smul_mulVec, smul_mulVec, one_mulVec,
        dotProduct_smul, dotProduct_smul, hψ.normalized] at h
      simp only [smul_eq_mul, mul_one, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
        sub_neg_eq_add, Complex.add_re, Complex.ofReal_re] at h
      linarith
    rw [hX, sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun x _ => h x)
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_neg]
  have htot : (star (twist n * ψ) ⬝ᵥ (H *ᵥ (twist n * ψ))).re
        + (star (star (twist n) * ψ) ⬝ᵥ (H *ᵥ (star (twist n) * ψ))).re
      ≤ 2 * (E + 2 * Real.pi ^ 2 * J * (n / 2 * (n / 2 + 1)) / L) := by
    rw [← Complex.add_re, hexp, henergy, Complex.add_re, Complex.re_ofReal_mul]
    have h2 : ((2 : ℂ) * (E : ℂ)).re = 2 * E := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h2]
    set c := Real.cos (2 * Real.pi / L) with hc
    have hc1 : c ≤ 1 := Real.cos_le_one _
    have hc2 : 1 - (2 * Real.pi / L) ^ 2 / 2 ≤ c := Real.one_sub_sq_div_two_le_cos
    have hS : (0 : ℝ) ≤ n / 2 * (n / 2 + 1) := by positivity
    have h3 := mul_le_mul_of_nonneg_left hX_ge
      (mul_nonneg (mul_nonneg zero_le_two hJ) (sub_nonneg.2 hc1))
    have h4 := mul_le_mul_of_nonneg_left (show 1 - c ≤ (2 * Real.pi / L) ^ 2 / 2 by linarith)
      (mul_nonneg (mul_nonneg zero_le_two hJ) (mul_nonneg (Nat.cast_nonneg L) hS))
    have h5 : 2 * J * (L * (n / 2 * (n / 2 + 1))) * ((2 * Real.pi / L) ^ 2 / 2)
        = 4 * Real.pi ^ 2 * J * (n / 2 * (n / 2 + 1)) / L := by
      field_simp
      ring
    rw [h5] at h4
    linear_combination h3 + h4
  have htw : ∀ σ : Config fun _ : ZMod L => Fin (n + 1), conj (twist n σ) * twist n σ = 1 :=
    fun σ => conj_twist_mul n σ
  have htw' : ∀ σ, conj (star (twist n) σ) * (star (twist n) : _ → ℂ) σ = 1 := fun σ => by
    rw [Pi.star_apply, Complex.star_def, Complex.conj_conj, mul_comm]
    exact htw σ
  rcases le_or_gt (star (twist n * ψ) ⬝ᵥ (H *ᵥ (twist n * ψ))).re
    (E + 2 * Real.pi ^ 2 * J * (n / 2 * (n / 2 + 1)) / L) with h | h
  · exact ⟨_, hnorm _ htw, horth.1, h⟩
  · exact ⟨_, hnorm _ htw', horth.2, by linarith⟩

/-- **No gap above a unique ground state**: there is an energy level above the ground state energy
and at most `2π² J s (s+1) / L` above it. -/
theorem liebSchultzMattis_gap (hL : Even L) (hn : Odd n) (hJ : 0 ≤ J)
    (hψ : IsUniqueGroundState (heisenberg n (ringCoupling (L := L) J)) E ψ) :
    ∃ E' : ℝ, E < E' ∧ E' ≤ E + 2 * Real.pi ^ 2 * J * (n / 2 * (n / 2 + 1)) / L
      ∧ ∃ v, v ≠ 0 ∧ heisenberg n (ringCoupling (L := L) J) *ᵥ v = (E' : ℂ) • v := by
  obtain ⟨φ, hφ, horth, hle⟩ := liebSchultzMattis n hL hn hJ hψ
  exact hψ.exists_level_le (isHermitian_heisenberg n _) hφ horth hle

end PhysicsMath.CondensedMatter.QuantumSpins

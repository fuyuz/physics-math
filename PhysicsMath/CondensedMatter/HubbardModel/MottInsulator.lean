module

public import PhysicsMath.CondensedMatter.HubbardModel.Superexchange

/-!
# The Mott insulator: the ground state energy of the half filled Hubbard model

With as many electrons as sites and `U` large compared with the hopping, the lowest energy of the
Hubbard model is that of the Heisenberg antiferromagnet of superexchange.

`τ` is a bound of the hopping term: `|⟨ψ, T ψ⟩| ≤ τ ⟨ψ, ψ⟩`. One may take `τ = 2 ∑_{x,y} |t_xy|`.

## Physical assumptions
Those of `HubbardModel/Basic.lean`.

## Main results
- `abs_quadForm_kinetic_le`: `τ = 2 ∑ |t_xy|`
- `mott_energy_bounds`: `e U / (U - τ) ≤ E₀ ≤ e + τ³/U² + τ⁴/U³`, with the lowest energy `e` of
  `-P T² P / U`

## Not covered
That the ground state of the Hubbard model itself approaches that of the spin chain, and higher
orders in `t/U`.

## References
- P. W. Anderson, Phys. Rev. **115**, 2 (1959)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.QuantumSpins PhysicsMath.QuantumMechanics.ManyBody

variable {N : ℕ}

/-! ### A bound of the hopping term -/

private theorem sqNorm_electron_mulVec_le (p : Fin N × Fin 2) (ψ : ModeSet N → ℂ) :
    sqNorm (electron p *ᵥ ψ) ≤ sqNorm ψ := by
  have h : sqNorm (electron p *ᵥ ψ) = quadForm (density p) ψ := by
    rw [sqNorm, quadForm, density, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  rw [h, quadForm, density_eq_diagonal, sqNorm_eq_sum, dotProduct, Complex.re_sum]
  refine sum_le_sum fun S _ => ?_
  rw [mulVec_diagonal, Pi.star_apply]
  split_ifs
  · rw [one_mul, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  · rw [zero_mul, mul_zero, Complex.zero_re]
    exact Complex.normSq_nonneg _

private theorem abs_re_star_dotProduct_le (a b : ModeSet N → ℂ) :
    |(star a ⬝ᵥ b).re| ≤ (sqNorm a + sqNorm b) / 2 := by
  rw [sqNorm_eq_sum, sqNorm_eq_sum, dotProduct, Complex.re_sum, ← sum_add_distrib, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => ?_)
  rw [Pi.star_apply, abs_le]
  have h1 := Complex.normSq_nonneg (a S + b S)
  have h2 := Complex.normSq_nonneg (a S - b S)
  rw [Complex.normSq_add] at h1
  rw [Complex.normSq_sub] at h2
  have h3 : (star (a S) * b S).re = (a S * (starRingEnd ℂ) (b S)).re := by
    rw [← Complex.conj_re (star (a S) * b S), map_mul, Complex.star_def, Complex.conj_conj]
  rw [h3]
  constructor <;> linarith

/-- **The hopping term is bounded** by `2 ∑_{x,y} |t_xy|`. -/
theorem abs_quadForm_kinetic_le (t : Matrix (Fin N) (Fin N) ℝ) (ψ : ModeSet N → ℂ) :
    |quadForm (kinetic t) ψ| ≤ (2 * ∑ x, ∑ y, |t x y|) * sqNorm ψ := by
  have h : ∀ p q : Fin N × Fin 2,
      |(star ψ ⬝ᵥ (((electron p)ᴴ * electron q) *ᵥ ψ)).re| ≤ sqNorm ψ := by
    intro p q
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    refine (abs_re_star_dotProduct_le _ _).trans ?_
    linarith [sqNorm_electron_mulVec_le p ψ, sqNorm_electron_mulVec_le q ψ]
  have hK : quadForm (kinetic t) ψ = -∑ x, ∑ y, ∑ σ : Fin 2, t x y
      * (star ψ ⬝ᵥ (((electron (x, σ))ᴴ * electron (y, σ)) *ᵥ ψ)).re := by
    rw [quadForm, kinetic_eq_sum, neg_mulVec, dotProduct_neg, Complex.neg_re]
    simp only [sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, Complex.re_sum,
      smul_eq_mul, Complex.re_ofReal_mul]
  rw [hK, abs_neg, mul_assoc, sum_mul, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [sum_mul, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [Fin.sum_univ_two]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, two_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (h _ _) (abs_nonneg _))

/-! ### The interaction energy -/

theorem quadForm_interaction (ψ : ModeSet N → ℂ) :
    quadForm (interaction N) ψ = ∑ S, (doubleCount S : ℝ) * Complex.normSq (ψ S) := by
  rw [quadForm, interaction_eq_diagonal, dotProduct, Complex.re_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, mul_left_comm, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- The energy is the hopping energy plus `U` times the interaction energy. -/
theorem quadForm_hubbard (t : Matrix (Fin N) (Fin N) ℝ) (U : ℝ) (ψ : ModeSet N → ℂ) :
    quadForm (hubbard t U) ψ = quadForm (kinetic t) ψ + U * quadForm (interaction N) ψ := by
  rw [quadForm, hubbard, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re,
    smul_eq_mul, Complex.re_ofReal_mul]
  rfl

/-- With `N` electrons, a state without a doubly occupied site has one on every site. -/
theorem exists_singleState_of_doubleCount_eq_zero {S : ModeSet N} (hN : S.card = N)
    (h : doubleCount S = 0) : ∃ σ, S = singleState σ := by
  have hdis : Disjoint (spinSet S 0) (spinSet S 1) :=
    disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 h)
  have huniv : spinSet S 0 ∪ spinSet S 1 = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_union_of_disjoint hdis, ← card_eq_card_spinSet, hN, Fintype.card_fin]
  refine ⟨fun x => if x ∈ spinSet S 0 then 0 else 1, ?_⟩
  have hsp : ∀ x, x ∉ spinSet S 0 → x ∈ spinSet S 1 := fun x hx =>
    (mem_union.1 (huniv ▸ mem_univ x)).resolve_left hx
  have h0 : pairSet (spinSet S 0) (spinSet S 1)
      = singleState fun x => if x ∈ spinSet S 0 then 0 else 1 := by
    ext j
    obtain ⟨⟨x, α⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [mode_mem_pairSet, mode_mem_singleState]
    dsimp only
    fin_cases α
    · simp only [Fin.zero_eta, ite_true]
      split_ifs with hx
      · simp [hx]
      · simp [hx]
    · simp only [Fin.mk_one, one_ne_zero, ite_false]
      split_ifs with hx
      · simp [disjoint_left.1 hdis hx]
      · simp [hsp x hx]
  rw [← h0, pairSet_spinSet]

/-! ### The ground state energy -/

/-- `‖T J v‖² = -U ⟨v, h v⟩`. -/
private theorem sqNorm_kinetic_spinEmbedding {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm)
    {U : ℝ} (hU : U ≠ 0) (v : (Config fun _ : Fin N => Fin (1 + 1)) → ℂ) :
    sqNorm (kinetic t *ᵥ (spinEmbedding N *ᵥ v)) = -U * quadForm (superexchange t U) v := by
  have h : sqNorm (kinetic t *ᵥ (spinEmbedding N *ᵥ v))
      = quadForm ((spinEmbedding N)ᴴ * (kinetic t * (kinetic t * spinEmbedding N))) v := by
    rw [sqNorm, quadForm]
    simp only [← mulVec_mulVec]
    rw [dotProduct_mulVec (star v) (spinEmbedding N)ᴴ, ← star_mulVec,
      dotProduct_mulVec (star (spinEmbedding N *ᵥ v)) (kinetic t),
      ← congrArg (star (spinEmbedding N *ᵥ v) ᵥ* ·) (isHermitian_kinetic ht).eq, ← star_mulVec]
  have h' : quadForm (superexchange t U) v = -U⁻¹
      * quadForm ((spinEmbedding N)ᴴ * (kinetic t * (kinetic t * spinEmbedding N))) v := by
    rw [quadForm, quadForm, superexchange, smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← Complex.ofReal_inv, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
  rw [h, h', ← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hU, one_mul]

/-- `P T P = 0` for the states of the chain. -/
theorem quadForm_kinetic_spinEmbedding {t : Matrix (Fin N) (Fin N) ℝ}
    (h0 : ∀ x, t x x = 0) (v : (Config fun _ : Fin N => Fin (1 + 1)) → ℂ) :
    star (spinEmbedding N *ᵥ v) ⬝ᵥ (kinetic t *ᵥ (spinEmbedding N *ᵥ v)) = 0 := by
  rw [star_mulVec, ← dotProduct_mulVec]
  simp only [mulVec_mulVec]
  rw [conjTranspose_mul_kinetic_mul_spinEmbedding h0, zero_mulVec, dotProduct_zero]

/-- The interaction vanishes on the states of the chain and counts one after a hop. -/
theorem interaction_mulVec_trial {t : Matrix (Fin N) (Fin N) ℝ} (h0 : ∀ x, t x x = 0)
    (v : (Config fun _ : Fin N => Fin (1 + 1)) → ℂ) :
    interaction N *ᵥ (spinEmbedding N *ᵥ v) = 0
      ∧ interaction N *ᵥ (kinetic t *ᵥ (spinEmbedding N *ᵥ v))
        = kinetic t *ᵥ (spinEmbedding N *ᵥ v) := by
  constructor
  · rw [mulVec_mulVec, interaction_mul_spinEmbedding, zero_mulVec]
  · simp only [mulVec_mulVec]
    rw [interaction_mul_kinetic_mul_spinEmbedding h0]

/-- The energy of the trial state `p - T p / U`. -/
private theorem quadForm_trial {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm)
    (h0 : ∀ x, t x x = 0) {U : ℝ} (hU : U ≠ 0) (v : (Config fun _ : Fin N => Fin (1 + 1)) → ℂ) :
    let p := spinEmbedding N *ᵥ v
    let w := kinetic t *ᵥ p
    quadForm (hubbard t U) (p - (U⁻¹ : ℂ) • w)
        = -(U⁻¹ * sqNorm w) + U⁻¹ ^ 2 * quadForm (kinetic t) w
      ∧ sqNorm (p - (U⁻¹ : ℂ) • w) = sqNorm p + U⁻¹ ^ 2 * sqNorm w := by
  intro p w
  have hpp : star p ⬝ᵥ (kinetic t *ᵥ p) = 0 := quadForm_kinetic_spinEmbedding h0 v
  have hpw : star p ⬝ᵥ w = 0 := hpp
  have hwp : star w ⬝ᵥ p = 0 := by
    rw [← star_eq_zero, star_dotProduct, star_star]
    exact hpw
  have hpTw : star p ⬝ᵥ (kinetic t *ᵥ w) = star w ⬝ᵥ w := by
    rw [dotProduct_mulVec, ← congrArg (star p ᵥ* ·) (isHermitian_kinetic ht).eq, ← star_mulVec]
  have hDp : interaction N *ᵥ p = 0 := (interaction_mulVec_trial h0 v).1
  have hDw : interaction N *ᵥ w = w := (interaction_mulVec_trial h0 v).2
  have hc : star ((U : ℂ)⁻¹) = (U : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  constructor
  · have hH : hubbard t U *ᵥ (p - (U⁻¹ : ℂ) • w) = -((U⁻¹ : ℂ) • (kinetic t *ᵥ w)) := by
      have hUU : (U : ℂ) * (U : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hU)
      rw [hubbard, add_mulVec, smul_mulVec, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul,
        hDp, hDw, zero_sub, smul_neg, smul_smul, hUU, one_smul]
      change w - _ - w = _
      abel
    have hval : star (p - (U⁻¹ : ℂ) • w) ⬝ᵥ -((U⁻¹ : ℂ) • (kinetic t *ᵥ w))
        = -(((U⁻¹ : ℝ) : ℂ) * (star w ⬝ᵥ w))
          + ((U⁻¹ ^ 2 : ℝ) : ℂ) * (star w ⬝ᵥ (kinetic t *ᵥ w)) := by
      rw [star_sub, star_smul, hc, dotProduct_neg, dotProduct_smul, sub_dotProduct,
        smul_dotProduct, hpTw, Complex.ofReal_pow, Complex.ofReal_inv]
      simp only [smul_eq_mul]
      ring
    rw [quadForm, hH, hval, Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    rfl
  · have hval : star (p - (U⁻¹ : ℂ) • w) ⬝ᵥ (p - (U⁻¹ : ℂ) • w)
        = star p ⬝ᵥ p + ((U⁻¹ ^ 2 : ℝ) : ℂ) * (star w ⬝ᵥ w) := by
      rw [star_sub, star_smul, hc, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hpw, hwp,
        Complex.ofReal_pow, Complex.ofReal_inv]
      simp only [smul_eq_mul]
      ring
    rw [sqNorm, hval, Complex.add_re, Complex.re_ofReal_mul]
    rfl

/-- The energy of a state of `N` electrons is bounded below by that of its part on the spin
chain. -/
private theorem le_quadForm_of_card {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm)
    (h0 : ∀ x, t x x = 0) {U τ e : ℝ} (hτ : ∀ ψ : ModeSet N → ℂ,
      IsSupported (fun S => S.card = N) ψ → |quadForm (kinetic t) ψ| ≤ τ * sqNorm ψ)
    (hτ0 : 0 ≤ τ) (hU : τ < U)
    (he : IsLeastEnergy (superexchange t U) (fun _ => True) e) (he0 : e ≤ 0)
    {ψ : ModeSet N → ℂ} (hψ : IsSupported (fun S => S.card = N) ψ) :
    e * U / (U - τ) * sqNorm ψ ≤ quadForm (hubbard t U) ψ := by
  have hU0 : 0 < U := hτ0.trans_lt hU
  set v := (spinEmbedding N)ᴴ *ᵥ ψ with hv
  set p := spinEmbedding N *ᵥ v with hp
  set q := ψ - p with hq
  have hψpq : ψ = p + q := by rw [hq, add_sub_cancel]
  have hps : IsSupported (fun S : ModeSet N => S.card = N) p := isSupported_spinEmbedding_mulVec v
  have hqs : IsSupported (fun S : ModeSet N => S.card = N) q := hψ.sub hps
  -- `q` vanishes on the states of the chain
  have hq0 : ∀ σ, q (singleState σ) = 0 := by
    intro σ
    have h : v σ = ψ (singleState σ) := by
      simp only [hv, mulVec, dotProduct, conjTranspose_apply, spinEmbedding, of_apply,
        apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
        ite_true]
    rw [hq, Pi.sub_apply, hp, spinEmbedding_mulVec_singleState, h, sub_self]
  have hpq : star p ⬝ᵥ q = 0 := by
    rw [hp, star_mulVec, ← dotProduct_mulVec, hq, mulVec_sub, ← hv, hp, mulVec_mulVec,
      conjTranspose_mul_spinEmbedding, one_mulVec, sub_self, dotProduct_zero]
  have hqp : star q ⬝ᵥ p = 0 := by
    rw [← star_eq_zero, star_dotProduct, star_star]
    exact hpq
  have hnorm : sqNorm ψ = sqNorm p + sqNorm q := by
    rw [sqNorm, sqNorm, sqNorm, ← Complex.add_re]
    conv_lhs => rw [hψpq, star_add, add_dotProduct, dotProduct_add, dotProduct_add, hpq, hqp,
      add_zero, zero_add]
  -- the interaction acts on `q` only
  have hDp : interaction N *ᵥ p = 0 := (interaction_mulVec_trial h0 v).1
  have hD : sqNorm q ≤ quadForm (interaction N) ψ := by
    have h : quadForm (interaction N) ψ = quadForm (interaction N) q := by
      have hpD : star p ᵥ* interaction N = 0 := by
        rw [← congrArg (star p ᵥ* ·) (isHermitian_interaction N).eq, ← star_mulVec, hDp,
          star_zero]
      rw [quadForm, quadForm]
      conv_lhs => rw [hψpq, mulVec_add, hDp, zero_add, star_add, add_dotProduct,
        dotProduct_mulVec (star p), hpD, zero_dotProduct, zero_add]
    rw [h, quadForm_interaction, sqNorm_eq_sum]
    refine sum_le_sum fun S _ => ?_
    by_cases hS : q S = 0
    · rw [hS, map_zero, mul_zero]
    refine le_mul_of_one_le_left (Complex.normSq_nonneg _) ?_
    have hcard : S.card = N := by_contra fun h => hS (hqs S h)
    have : doubleCount S ≠ 0 := fun h => by
      obtain ⟨σ, rfl⟩ := exists_singleState_of_doubleCount_eq_zero hcard h
      exact hS (hq0 σ)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  -- the hopping energy
  set w := kinetic t *ᵥ p with hw
  have hK : quadForm (kinetic t) ψ = 2 * (star q ⬝ᵥ w).re + quadForm (kinetic t) q := by
    have hpp : star p ⬝ᵥ (kinetic t *ᵥ p) = 0 := quadForm_kinetic_spinEmbedding h0 v
    have hpTq : star p ⬝ᵥ (kinetic t *ᵥ q) = star w ⬝ᵥ q := by
      rw [dotProduct_mulVec, ← congrArg (star p ᵥ* ·) (isHermitian_kinetic ht).eq, ← star_mulVec]
    have hconj : (star w ⬝ᵥ q).re = (star q ⬝ᵥ w).re := by
      rw [star_dotProduct, Complex.star_def, Complex.conj_re]
    have hval : star (p + q) ⬝ᵥ (kinetic t *ᵥ (p + q))
        = star w ⬝ᵥ q + star q ⬝ᵥ w + star q ⬝ᵥ (kinetic t *ᵥ q) := by
      rw [mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add, hpp, hpTq, ← hw]
      ring
    rw [quadForm, quadForm, hψpq, hval, Complex.add_re, Complex.add_re, hconj, two_mul]
  -- completing the square
  have hsq : 0 ≤ (U - τ) ^ 2 * sqNorm q + 2 * (U - τ) * (star q ⬝ᵥ w).re + sqNorm w := by
    have h := sqNorm_nonneg (((U - τ : ℝ) : ℂ) • q + w)
    have hval : star (((U - τ : ℝ) : ℂ) • q + w) ⬝ᵥ (((U - τ : ℝ) : ℂ) • q + w)
        = (((U - τ) ^ 2 : ℝ) : ℂ) * (star q ⬝ᵥ q)
          + ((U - τ : ℝ) : ℂ) * (star q ⬝ᵥ w + star w ⬝ᵥ q) + star w ⬝ᵥ w := by
      rw [star_add, star_smul, Complex.star_def, Complex.conj_ofReal, add_dotProduct,
        dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul,
        dotProduct_smul, Complex.ofReal_pow]
      simp only [smul_eq_mul]
      ring
    have hconj : (star w ⬝ᵥ q).re = (star q ⬝ᵥ w).re := by
      rw [star_dotProduct, Complex.star_def, Complex.conj_re]
    rw [sqNorm, hval, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.add_re, hconj] at h
    rw [sqNorm, sqNorm]
    linarith
  -- the norm of `T p`
  have hwn : sqNorm w ≤ -U * e * sqNorm p := by
    rw [hw, hp, sqNorm_kinetic_spinEmbedding ht hU0.ne', sqNorm_spinEmbedding_mulVec, mul_assoc,
      neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (he.le_quadForm v fun _ h => absurd trivial h) hU0.le
  have hTq := (abs_le.1 (hτ q hqs)).1
  have hgap : 0 < U - τ := sub_pos.2 hU
  have hH : -(sqNorm w) / (U - τ) ≤ quadForm (hubbard t U) ψ := by
    rw [quadForm_hubbard, hK, div_le_iff₀ hgap]
    have h1 := mul_le_mul_of_nonneg_left hD hU0.le
    have h2 : 0 ≤ (2 * (star q ⬝ᵥ w).re + quadForm (kinetic t) q
        + U * quadForm (interaction N) ψ - (U - τ) * sqNorm q
        - 2 * (star q ⬝ᵥ w).re) * (U - τ) := mul_nonneg (by linarith) hgap.le
    nlinarith
  refine le_trans ?_ hH
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hgap, hnorm]
  have h1 := mul_nonpos_of_nonpos_of_nonneg he0 (mul_nonneg hU0.le (sqNorm_nonneg q))
  nlinarith

/-- **The ground state energy of the Mott insulator** agrees with that of superexchange:
`e U / (U - τ) ≤ E₀ ≤ e + τ³/U² + τ⁴/U³`, where `e` is the lowest energy of `-P T² P / U` and
`τ < U` bounds the hopping term. -/
theorem mott_energy_bounds {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm)
    (h0 : ∀ x, t x x = 0) {U τ e E : ℝ} (hτ : ∀ ψ : ModeSet N → ℂ,
      IsSupported (fun S => S.card = N) ψ → |quadForm (kinetic t) ψ| ≤ τ * sqNorm ψ)
    (hU : τ < U) (he : IsLeastEnergy (superexchange t U) (fun _ => True) e)
    (hE : IsLeastEnergy (hubbard t U) (fun S => S.card = N) E) :
    e * U / (U - τ) ≤ E ∧ E ≤ e + τ ^ 3 / U ^ 2 + τ ^ 4 / U ^ 3 := by
  obtain ⟨v, hv, -, hhv⟩ := he.exists_eigenvector
  set p := spinEmbedding N *ᵥ v with hp
  set w := kinetic t *ᵥ p with hw
  have hps : IsSupported (fun S : ModeSet N => S.card = N) p := isSupported_spinEmbedding_mulVec v
  have hpn : sqNorm p = sqNorm v := sqNorm_spinEmbedding_mulVec v
  have hn : 0 < sqNorm p := hpn ▸ sqNorm_pos hv
  have hτ0 : 0 ≤ τ :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hτ p hps)) hn
  have hU0 : 0 < U := hτ0.trans_lt hU
  have hws : IsSupported (fun S : ModeSet N => S.card = N) w :=
    (preservesSupport_kinetic_card t fun a => a = N).mulVec hps
  have hwn : sqNorm w = -U * e * sqNorm p := by
    rw [hw, hp, sqNorm_kinetic_spinEmbedding ht hU0.ne', quadForm_of_mulVec_eq hhv,
      sqNorm_spinEmbedding_mulVec, mul_assoc]
  have he0 : e ≤ 0 := by
    have h := sqNorm_nonneg w
    rw [hwn, neg_mul, neg_mul, neg_nonneg] at h
    rw [mul_assoc] at h
    exact nonpos_of_mul_nonpos_left (nonpos_of_mul_nonpos_right h hU0) hn
  constructor
  · obtain ⟨g, hg, hgs, hHg⟩ := hE.exists_eigenvector
    have h := le_quadForm_of_card ht h0 hτ hτ0 hU he he0 hgs
    rw [quadForm_of_mulVec_eq hHg] at h
    exact le_of_mul_le_mul_right h (sqNorm_pos hg)
  set a : ℝ := -e / U with ha
  have ha0 : 0 ≤ a := div_nonneg (neg_nonneg.2 he0) hU0.le
  have hea : e = -(a * U) := by
    rw [ha, div_mul_cancel₀ _ hU0.ne', neg_neg]
  have hwa : sqNorm w = a * U ^ 2 * sqNorm p := by
    rw [hwn, hea]
    ring
  have haτ : a ≤ τ ^ 2 / U ^ 2 := by
    have h := sqNorm_mulVec_le_of_abs_quadForm_le (isHermitian_kinetic ht)
      (preservesSupport_kinetic_card t fun a => a = N) hτ0 hτ hps
    rw [← hw, hwa] at h
    rw [le_div_iff₀ (pow_pos hU0 2)]
    exact le_of_mul_le_mul_right h hn
  obtain ⟨hf, hfn⟩ := quadForm_trial ht h0 hU0.ne' v
  rw [← hp, ← hw] at hf hfn
  have htrial : IsSupported (fun S : ModeSet N => S.card = N) (p - (U⁻¹ : ℂ) • w) :=
    hps.sub (hws.smul _)
  have h1 := hE.le_quadForm _ htrial
  have h2 := (abs_le.1 (hτ w hws)).2
  rw [hf] at h1
  rw [hfn] at h1
  have e1 : U⁻¹ ^ 2 * sqNorm w = a * sqNorm p := by
    rw [hwa]
    field_simp
  have e2 : U⁻¹ * sqNorm w = a * U * sqNorm p := by
    rw [hwa]
    field_simp
  have h3 : U⁻¹ ^ 2 * quadForm (kinetic t) w ≤ τ * a * sqNorm p := by
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_
    rw [mul_left_comm, e1, ← mul_assoc]
  have h4 : E * (1 + a) ≤ a * τ - a * U := by
    refine le_of_mul_le_mul_right ?_ hn
    rw [e1, e2] at h1
    have l : E * (1 + a) * sqNorm p = E * (sqNorm p + a * sqNorm p) := by ring
    have r : (a * τ - a * U) * sqNorm p = -(a * U * sqNorm p) + τ * a * sqNorm p := by ring
    rw [l, r]
    exact h1.trans ((add_le_add_iff_left _).2 h3)
  have h5 : E ≤ -(a * U) + a * τ + a ^ 2 * U := by
    refine le_of_mul_le_mul_right (h4.trans ?_) (by linarith : (0 : ℝ) < 1 + a)
    have h6 : 0 ≤ a ^ 2 * τ + a ^ 3 * U :=
      add_nonneg (mul_nonneg (sq_nonneg a) hτ0) (mul_nonneg (pow_nonneg ha0 3) hU0.le)
    nlinarith
  have h7 : a * τ ≤ τ ^ 3 / U ^ 2 := by
    refine (mul_le_mul_of_nonneg_right haτ hτ0).trans_eq ?_
    ring
  have h8 : a ^ 2 * U ≤ τ ^ 4 / U ^ 3 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 haτ 2) hU0.le).trans_eq ?_
    field_simp
  rw [hea]
  linarith

end PhysicsMath.CondensedMatter.HubbardModel

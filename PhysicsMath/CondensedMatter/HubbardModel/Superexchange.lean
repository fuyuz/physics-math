module

public import PhysicsMath.CondensedMatter.HubbardModel.SinglyOccupied

/-!
# Superexchange: electrons that repel each other form a Heisenberg antiferromagnet

With one electron on every site the hopping term `T` of the Hubbard model has no matrix elements
among these states: it leads to states with one doubly occupied site, which cost the energy `U`.
In second order it gives the effective Hamiltonian `h = -P T² P / U` of the spins, and

`h = ∑_{x,y} (2 t_xy² / U) (S_x · S_y - ¼)`,

the sum over ordered pairs: the Heisenberg antiferromagnet with the coupling `4 t_xy² / U` of
every bond (Anderson). The interaction does not depend on the spin; the order of the spins comes
from Pauli's principle and the motion of the electrons.

## Physical assumptions
Those of `HubbardModel/Basic.lean`. That `h` describes the low energies is proved in
`HubbardModel/MottInsulator.lean`.

## Main definitions
- `superexchange t U`: `-P T² P / U` as an operator of the spin chain

## Main results
- `interaction_mul_kinetic_mul_spinEmbedding`: `T` leads to states with one doubly occupied site
- `conjTranspose_mul_kinetic_mul_spinEmbedding`: `P T P = 0`
- `superexchange_eq_heisenberg`

## References
- P. W. Anderson, Phys. Rev. **115**, 2 (1959)
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.QuantumSpins PhysicsMath.QuantumMechanics.ManyBody

variable {N : ℕ}

/-! ### One hop from a state with one electron on every site -/

/-- The state has its only doubly occupied site at `x` and its only empty site at `y`. -/
private def IsPairAt (S : ModeSet N) (x y : Fin N) : Prop :=
  (∀ u, (∀ β, mode (u, β) ∈ S) ↔ u = x) ∧ ∀ u, (∀ β, mode (u, β) ∉ S) ↔ u = y

private theorem isPairAt_hop {x y : Fin N} (hxy : x ≠ y) {α : Fin 2}
    {σ : Config fun _ : Fin N => Fin (1 + 1)} (hx : σ x ≠ α) (hy : σ y = α) :
    IsPairAt (insert (mode (x, α)) ((singleState σ).erase (mode (y, α)))) x y := by
  have hmem : ∀ (u : Fin N) (β : Fin 2),
      mode (u, β) ∈ insert (mode (x, α)) ((singleState σ).erase (mode (y, α)))
        ↔ (u = x ∧ β = α) ∨ (¬(u = y ∧ β = α) ∧ β = σ u) := by
    intro u β
    rw [mem_insert, mem_erase, mode_mem_singleState, finProdFinEquiv.injective.eq_iff, Ne,
      finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, Prod.mk.injEq]
  have htwo : ∀ a : Fin 2, ¬∀ β : Fin 2, β = a := by decide
  have hcases : ∀ a b c : Fin 2, a ≠ b → c = b ∨ c = a := by decide
  constructor
  · intro u
    simp only [hmem]
    constructor
    · intro h
      by_contra hu
      refine htwo (σ u) fun β => ?_
      rcases h β with h | h
      exacts [absurd h.1 hu, h.2]
    · intro hu β
      rcases hcases (σ x) α β hx with h | h
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨fun h' => hxy (hu.symm.trans h'.1), by rw [h, hu]⟩
  · intro u
    simp only [hmem]
    constructor
    · intro h
      by_contra hu
      exact h (σ u) (Or.inr ⟨fun h' => hu h'.1, rfl⟩)
    · rintro hu β (h | h)
      · exact hxy (h.1.symm.trans hu)
      · exact h.1 ⟨hu, by rw [h.2, hu, hy]⟩

/-- A hop between two sites leads from a state of the spin chain to a multiple of a state with
the doubly occupied site `x` and the empty site `y`. -/
private theorem hop_singleState {x y : Fin N} (hxy : x ≠ y) (α : Fin 2)
    (σ : Config fun _ : Fin N => Fin (1 + 1)) :
    ∃ (c : ℂ) (S : ModeSet N), IsPairAt S x y ∧
      ((electron (x, α))ᴴ * electron (y, α)) *ᵥ occupationKet (singleState σ)
        = c • occupationKet S := by
  rw [hop_mulVec_occupationKet]
  split_ifs with h
  · have hy : σ y = α := ((mode_mem_singleState (y, α) σ).1 h.1).symm
    have hx : σ x ≠ α := fun hx => h.2 (mem_erase.2
      ⟨fun e => hxy (Prod.mk.inj (finProdFinEquiv.injective e)).1,
        (mode_mem_singleState (x, α) σ).2 hx.symm⟩)
    exact ⟨_, _, isPairAt_hop hxy hx hy, rfl⟩
  · set σ' := Function.update (Function.update σ x (Fin.rev α)) y α with hσ'
    have hx : σ' x ≠ α := by
      rw [hσ', Function.update_of_ne hxy, Function.update_self]
      exact (by decide : ∀ a : Fin 2, Fin.rev a ≠ a) α
    exact ⟨0, _, isPairAt_hop hxy hx (Function.update_self _ _ _), (zero_smul ℂ _).symm⟩

private theorem doubleCount_of_isPairAt {S : ModeSet N} {x y : Fin N} (h : IsPairAt S x y) :
    doubleCount S = 1 := by
  have hx : spinSet S 0 ∩ spinSet S 1 = {x} := by
    ext u
    rw [mem_inter, mem_spinSet, mem_spinSet, mem_singleton, ← h.1 u, Fin.forall_fin_two]
  rw [doubleCount, hx, card_singleton]

private theorem eq_of_isPairAt {S : ModeSet N} {x y z w : Fin N} (h : IsPairAt S x y)
    (h' : IsPairAt S z w) : x = z ∧ y = w :=
  ⟨(h'.1 x).1 ((h.1 x).2 rfl), (h'.2 y).1 ((h.2 y).2 rfl)⟩

/-! ### `P T P = 0` -/

private theorem interaction_mulVec_occupationKet (S : ModeSet N) :
    interaction N *ᵥ occupationKet S = (doubleCount S : ℂ) • occupationKet S := by
  funext T
  rw [interaction_eq_diagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne T S with rfl | h
  · rfl
  · rw [occupationKet, Pi.single_eq_of_ne h, mul_zero, mul_zero]

theorem interaction_mul_spinEmbedding : interaction N * spinEmbedding N = 0 := by
  refine ext_iff_mulVec.2 fun v => funext fun S => ?_
  rw [← mulVec_mulVec, interaction_eq_diagonal, mulVec_diagonal, zero_mulVec, Pi.zero_apply]
  by_cases h : ∃ σ, S = singleState σ
  · obtain ⟨σ, rfl⟩ := h
    rw [doubleCount_singleState, Nat.cast_zero, zero_mul]
  · rw [spinEmbedding_mulVec_of_notMem v (not_exists.1 h), mul_zero]

private theorem interaction_mul_hop_mul_spinEmbedding {x y : Fin N} (hxy : x ≠ y) (α : Fin 2) :
    interaction N * ((electron (x, α))ᴴ * electron (y, α) * spinEmbedding N)
      = (electron (x, α))ᴴ * electron (y, α) * spinEmbedding N := by
  refine ext_iff_mulVec.2 fun v => ?_
  have hv : v = ∑ σ : Config fun _ : Fin N => Fin (1 + 1), v σ • ket σ := by
    funext τ
    simp [ket, Finset.sum_apply, Pi.single_apply]
  rw [hv]
  simp only [mulVec_sum, mulVec_smul]
  refine sum_congr rfl fun σ _ => congrArg _ ?_
  obtain ⟨c, S, hS, h⟩ := hop_singleState hxy α σ
  have h' : ((electron (x, α))ᴴ * electron (y, α) * spinEmbedding N) *ᵥ ket σ
      = c • occupationKet S := by
    rw [← mulVec_mulVec, spinEmbedding_mulVec_ket, h]
  rw [← mulVec_mulVec, h', mulVec_smul, interaction_mulVec_occupationKet,
    doubleCount_of_isPairAt hS, Nat.cast_one, one_smul]

/-- The hopping term on the states of the spin chain. -/
theorem kinetic_mul_spinEmbedding (t : Matrix (Fin N) (Fin N) ℝ) :
    kinetic t * spinEmbedding N = -∑ x, ∑ y, ∑ α, (t x y : ℂ)
      • ((electron (x, α))ᴴ * electron (y, α) * spinEmbedding N) := by
  rw [kinetic_eq_sum, Matrix.neg_mul]
  simp only [Matrix.sum_mul, Matrix.smul_mul]

/-- **Hopping leads to states with exactly one doubly occupied site.** -/
theorem interaction_mul_kinetic_mul_spinEmbedding {t : Matrix (Fin N) (Fin N) ℝ}
    (h0 : ∀ x, t x x = 0) :
    interaction N * (kinetic t * spinEmbedding N) = kinetic t * spinEmbedding N := by
  rw [kinetic_mul_spinEmbedding, Matrix.mul_neg]
  simp only [Matrix.mul_sum, Matrix.mul_smul]
  refine congrArg _ (sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun α _ => ?_)
  rcases eq_or_ne x y with rfl | hxy
  · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
  · rw [interaction_mul_hop_mul_spinEmbedding hxy]

/-- **`P T P = 0`**: the hopping term has no matrix elements among the states of the chain. -/
theorem conjTranspose_mul_kinetic_mul_spinEmbedding {t : Matrix (Fin N) (Fin N) ℝ}
    (h0 : ∀ x, t x x = 0) : (spinEmbedding N)ᴴ * (kinetic t * spinEmbedding N) = 0 := by
  have h : (spinEmbedding N)ᴴ * interaction N = 0 := by
    have := congrArg conjTranspose (interaction_mul_spinEmbedding (N := N))
    rwa [conjTranspose_mul, (isHermitian_interaction N).eq, conjTranspose_zero] at this
  rw [← interaction_mul_kinetic_mul_spinEmbedding h0, ← Matrix.mul_assoc, h, Matrix.zero_mul]

/-! ### Second order -/

/-- The effective Hamiltonian `-P T² P / U` of the spins. -/
noncomputable def superexchange (t : Matrix (Fin N) (Fin N) ℝ) (U : ℝ) :
    SpinOp (Fin N) 1 :=
  (-(U⁻¹ : ℂ)) • ((spinEmbedding N)ᴴ * (kinetic t * (kinetic t * spinEmbedding N)))

private theorem onSite_single_eq (x : Fin N) :
    onSite x (Matrix.single 0 0 (1 : ℂ)) = (2⁻¹ : ℂ) • 1 + spin 1 x 2
      ∧ onSite x (Matrix.single 1 1 (1 : ℂ)) = (2⁻¹ : ℂ) • 1 - spin 1 x 2
      ∧ onSite x (Matrix.single 0 1 (1 : ℂ)) = ladderUp 1 x
      ∧ onSite x (Matrix.single 1 0 (1 : ℂ)) = ladderDown 1 x := by
  have hr : PhysicsMath.QuantumMechanics.AngularMomentum.raiseMatrix 1 1
      = Matrix.single 0 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [PhysicsMath.QuantumMechanics.AngularMomentum.raiseMatrix]
  have hz : ∀ (c : ℂ), (2⁻¹ : ℂ) • (1 : SpinOp (Fin N) 1) + c • spin 1 x 2
      = onSite x ((2⁻¹ : ℂ) • 1 + c • spinMatrix 1 2) := by
    intro c
    rw [spin, map_add, map_smul, map_smul, map_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hz 1
    rw [one_smul, one_smul] at h
    rw [h, spinMatrix_one_eq_pauli]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliSigma]
    norm_num
  · have h := hz (-1)
    rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg] at h
    rw [h, spinMatrix_one_eq_pauli]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliSigma]
    norm_num
  · rw [ladderUp_eq, hr]
  · rw [ladderDown_eq, hr, conjTranspose_single, star_one]

/-- `∑_{αβ} E_x^{αβ} E_y^{βα} = 2 S_x · S_y + ½`. -/
private theorem sum_onSite_single_mul (x y : Fin N) :
    ∑ α : Fin 2, ∑ β : Fin 2,
        onSite x (Matrix.single α β (1 : ℂ)) * onSite y (Matrix.single β α (1 : ℂ))
      = (2 : ℂ) • spinDot 1 x y + (2⁻¹ : ℂ) • (1 : SpinOp (Fin N) 1) := by
  obtain ⟨x0, x1, xu, xd⟩ := onSite_single_eq x
  obtain ⟨y0, y1, yu, yd⟩ := onSite_single_eq y
  simp only [Fin.sum_univ_two]
  rw [x0, x1, xu, xd, y0, y1, yu, yd, spinDot_eq_ladder]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, smul_add, smul_smul]
  module

/-- Out and back: the two hops of second order. -/
private theorem sum_hop_hop_mul_spinEmbedding {x y : Fin N} (hxy : x ≠ y) :
    ∑ α, ∑ β, (electron (x, α))ᴴ * electron (y, α)
        * ((electron (y, β))ᴴ * electron (x, β) * spinEmbedding N)
      = spinEmbedding N * ((2⁻¹ : ℂ) • 1 - (2 : ℂ) • spinDot 1 x y) := by
  have hcar : ∀ α β : Fin 2, (electron (x, α))ᴴ * electron (y, α)
        * ((electron (y, β))ᴴ * electron (x, β))
      = (if α = β then (electron (x, α))ᴴ * electron (x, β) else 0)
        - (electron (x, α))ᴴ * electron (x, β)
          * ((electron (y, β))ᴴ * electron (y, α)) := by
    intro α β
    have h1 : electron (y, α) * (electron (y, β))ᴴ
        = (if α = β then 1 else 0) - (electron (y, β))ᴴ * electron (y, α) := by
      rw [isAnticommuting_electron.annihilate_mul_create]
      simp only [Prod.mk.injEq, true_and]
    have h2 : (electron (y, β))ᴴ * electron (y, α) * electron (x, β)
        = electron (x, β) * ((electron (y, β))ᴴ * electron (y, α)) := by
      have h := isAnticommuting_electron.bilinear_commutator_annihilate (y, β) (y, α) (x, β)
      rw [ite_eq_right fun e => hxy (Prod.mk.inj e).1, sub_eq_zero] at h
      exact h
    calc (electron (x, α))ᴴ * electron (y, α) * ((electron (y, β))ᴴ * electron (x, β))
        = (electron (x, α))ᴴ * (electron (y, α) * (electron (y, β))ᴴ) * electron (x, β) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [h1, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_assoc _ ((electron (y, β))ᴴ * electron (y, α)), h2,
            ← Matrix.mul_assoc _ (electron (x, β))]
          split_ifs
          · rw [Matrix.mul_one]
          · rw [Matrix.mul_zero, Matrix.zero_mul]
  have h : ∀ α β : Fin 2, (electron (x, α))ᴴ * electron (y, α)
        * ((electron (y, β))ᴴ * electron (x, β) * spinEmbedding N)
      = (if α = β then spinEmbedding N * onSite x (Matrix.single α β 1) else 0)
        - spinEmbedding N * (onSite x (Matrix.single α β 1) * onSite y (Matrix.single β α 1)) := by
    intro α β
    rw [← Matrix.mul_assoc, hcar, Matrix.sub_mul,
      Matrix.mul_assoc ((electron (x, α))ᴴ * electron (x, β)), hop_mul_spinEmbedding,
      ← Matrix.mul_assoc, hop_mul_spinEmbedding, Matrix.mul_assoc]
    split_ifs
    · rw [hop_mul_spinEmbedding]
    · rw [Matrix.zero_mul]
  have hone : ∑ α : Fin 2, onSite x (Matrix.single α α (1 : ℂ)) = (1 : SpinOp (Fin N) 1) := by
    rw [← map_sum, sum_single_one, map_one]
  simp only [h, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, ← Matrix.mul_sum]
  rw [sum_onSite_single_mul, hone, ← Matrix.mul_sub]
  congr 1
  have h1 : (1 : SpinOp (Fin N) 1) = (2⁻¹ : ℂ) • 1 + (2⁻¹ : ℂ) • 1 := by
    rw [← add_smul]
    norm_num
  nth_rewrite 1 [h1]
  module

/-- `P T² P` as a sum over the bonds. -/
private theorem conjTranspose_mul_kinetic_sq {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm)
    (h0 : ∀ x, t x x = 0) :
    (spinEmbedding N)ᴴ * (kinetic t * (kinetic t * spinEmbedding N))
      = ∑ x, ∑ y, ((t x y ^ 2 : ℝ) : ℂ)
          • ((2⁻¹ : ℂ) • 1 - (2 : ℂ) • spinDot 1 y x) := by
  set H : Fin N → Fin N → Fin 2 → Matrix (ModeSet N) (Config fun _ : Fin N => Fin (1 + 1)) ℂ :=
    fun x y α => (electron (x, α))ᴴ * electron (y, α) * spinEmbedding N with hH
  have hadj : ∀ x y α, (H x y α)ᴴ
      = (spinEmbedding N)ᴴ * ((electron (y, α))ᴴ * electron (x, α)) := by
    intro x y α
    rw [hH]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
  -- different bonds lead to different states
  have horth : ∀ (x y z w : Fin N) (α β : Fin 2), x ≠ y → z ≠ w → ¬(x = z ∧ y = w) →
      (H x y α)ᴴ * H z w β = 0 := by
    intro x y z w α β hxy hzw hne
    ext σ τ
    obtain ⟨c, S, hS, hc⟩ := hop_singleState hxy α σ
    obtain ⟨d, S', hS', hd⟩ := hop_singleState hzw β τ
    have h1 : H x y α *ᵥ ket σ = c • occupationKet S := by
      rw [hH]
      simp only
      rw [← mulVec_mulVec, spinEmbedding_mulVec_ket, hc]
    have h2 : H z w β *ᵥ ket τ = d • occupationKet S' := by
      rw [hH]
      simp only
      rw [← mulVec_mulVec, spinEmbedding_mulVec_ket, hd]
    have hSS : S ≠ S' := fun e => hne (eq_of_isPairAt hS (e ▸ hS'))
    have h3 : star (H x y α *ᵥ ket σ) ⬝ᵥ (H z w β *ᵥ ket τ) = 0 := by
      rw [h1, h2, star_smul, smul_dotProduct, dotProduct_smul, occupationKet, occupationKet,
        ← Pi.single_star, star_one, single_one_dotProduct, Pi.single_eq_of_ne hSS, smul_zero,
        smul_zero]
    have h4 : ((H x y α)ᴴ * H z w β) σ τ = star (H x y α *ᵥ ket σ) ⬝ᵥ (H z w β *ᵥ ket τ) := by
      rw [ket, ket, mulVec_single_one, mulVec_single_one, Matrix.mul_apply, dotProduct]
      rfl
    rw [h4, h3, Matrix.zero_apply]
  have hT : kinetic t * spinEmbedding N = -∑ x, ∑ y, ∑ α, (t x y : ℂ) • H x y α :=
    kinetic_mul_spinEmbedding t
  have hsq : (spinEmbedding N)ᴴ * (kinetic t * (kinetic t * spinEmbedding N))
      = (kinetic t * spinEmbedding N)ᴴ * (kinetic t * spinEmbedding N) := by
    rw [conjTranspose_mul, (isHermitian_kinetic ht).eq, Matrix.mul_assoc]
  rw [hsq, hT, conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  simp only [conjTranspose_sum, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.sum_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp only [h0, Complex.ofReal_zero, zero_smul, Matrix.zero_mul, sum_const_zero,
      zero_pow two_ne_zero]
  have hpick : ∀ α : Fin 2, ((t x y : ℂ) • (H x y α)ᴴ)
        * (∑ z, ∑ w, (t z w : ℂ) • ∑ β, H z w β)
      = ((t x y ^ 2 : ℝ) : ℂ) • ∑ β, (H x y α)ᴴ * H x y β := by
    intro α
    have hterm : ∀ z w β, ((t x y : ℂ) • (H x y α)ᴴ) * ((t z w : ℂ) • H z w β)
        = if z = x then (if w = y then ((t x y ^ 2 : ℝ) : ℂ) • ((H x y α)ᴴ * H x y β) else 0)
          else 0 := by
      intro z w β
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      split_ifs with hz hw
      · rw [hz, hw, Complex.ofReal_pow, sq]
      · rcases eq_or_ne z w with h | h
        · rw [h, h0, Complex.ofReal_zero, mul_zero, zero_smul]
        · rw [horth x y z w α β hxy h fun e => hw e.2.symm, smul_zero]
      · rcases eq_or_ne z w with h | h
        · rw [h, h0, Complex.ofReal_zero, mul_zero, zero_smul]
        · rw [horth x y z w α β hxy h fun e => hz e.1.symm, smul_zero]
    simp only [smul_sum (s := univ (α := Fin 2)), Matrix.mul_sum, hterm]
    rw [sum_eq_single x]
    · rw [sum_eq_single y]
      · simp only [ite_true]
      · intro w _ hw
        simp only [hw, ite_false, ite_self, sum_const_zero]
      · simp
    · intro z _ hz
      exact sum_eq_zero fun w _ => by simp only [hz, ite_false, sum_const_zero]
    · simp
  simp only [hpick, ← smul_sum]
  refine congrArg _ ?_
  have h1 : ∑ α, ∑ β, (H x y α)ᴴ * H x y β
      = (spinEmbedding N)ᴴ * ∑ α, ∑ β, (electron (y, α))ᴴ * electron (x, α)
          * ((electron (x, β))ᴴ * electron (y, β) * spinEmbedding N) := by
    simp only [Matrix.mul_sum, hadj]
    refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
    rw [hH]
    simp only [Matrix.mul_assoc]
  rw [h1, sum_hop_hop_mul_spinEmbedding hxy.symm, ← Matrix.mul_assoc,
    conjTranspose_mul_spinEmbedding, Matrix.one_mul]

/-- **Superexchange**: `-P T² P / U = ∑_{x,y} (2 t_xy² / U) (S_x · S_y - ¼)`, a Heisenberg
antiferromagnet. -/
theorem superexchange_eq_heisenberg {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm)
    (h0 : ∀ x, t x x = 0) (U : ℝ) :
    superexchange t U = heisenberg 1 (fun x y => 2 * t x y ^ 2 / U)
      - ((∑ x, ∑ y, t x y ^ 2 / (2 * U) : ℝ) : ℂ) • 1 := by
  rw [superexchange, conjTranspose_mul_kinetic_sq ht h0, heisenberg]
  simp only [Complex.ofReal_sum, sum_smul, smul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [spinDot_comm 1 y x]
  push_cast
  module

theorem isHermitian_superexchange {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm) (U : ℝ) :
    (superexchange t U).IsHermitian := by
  rw [IsHermitian, superexchange]
  simp only [conjTranspose_smul, conjTranspose_mul, (isHermitian_kinetic ht).eq,
    conjTranspose_conjTranspose, star_neg, Matrix.mul_assoc, star_inv₀, Complex.star_def,
    Complex.conj_ofReal]

end PhysicsMath.CondensedMatter.HubbardModel

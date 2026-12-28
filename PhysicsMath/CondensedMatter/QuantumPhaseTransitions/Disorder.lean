module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.ZMod.ValMinAbs
public import PhysicsMath.CondensedMatter.QuantumPhaseTransitions.EndCorrelation
public import PhysicsMath.CondensedMatter.QuantumPhaseTransitions.LongRangeOrder
public import PhysicsMath.CondensedMatter.QuantumPhaseTransitions.RingEnergies
public import PhysicsMath.QuantumMechanics.ManyBody.SpectralGap.ExponentialDecay

/-!
# Exponential decay of correlations for `h > J`, and the transition

For `h > J > 0` the ring has a unique ground state with a gap of at least `2 (h - J)`, uniformly in
its length, and its interaction is local. By the theorem of Hastings and Koma the correlations
`⟨σᶻ_i σᶻ_j⟩` then decay exponentially in the distance along the ring, with constants that do not
depend on the length. Together with the long-range order for `h < J` this is the quantum phase
transition at `h = J`.

## Physical assumptions
Those of `Chain`, with `J > 0` and `h > 0`.

## Main definitions
- `RingSite n`: the `n + 1` sites of a ring with the distance along it
- `ringInteraction n J h`

## Main results
- `isGappedGroundState_ring`
- `abs_ringCorrelation_le_exp`: **exponential decay**
- `quantumPhaseTransition`: order for `h < J`, exponential decay for `h > J`

## Not covered
The value of the order parameter, the critical exponents of correlation functions, correlations at
`h = J` in the bulk, the continuum limit and dynamics. The correlation length `ξ` is the bound of
Hastings and Koma, not the exact one.

## References
- P. Pfeuty, Ann. Phys. **57**, 79 (1970)
- M. B. Hastings, T. Koma, Commun. Math. Phys. **265**, 781 (2006)
- S. Sachdev, *Quantum Phase Transitions*
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumPhaseTransitions

open Matrix Finset Real PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.ManyBody
open PhysicsMath.QuantumMechanics.ManyBody.Interaction
open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.StatisticalMechanics.IsingModel
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-- The sites of a ring of `n + 1` spins. -/
def RingSite (n : ℕ) := Fin (n + 1)

variable {n : ℕ}

instance : Fintype (RingSite n) := inferInstanceAs (Fintype (Fin (n + 1)))

instance : DecidableEq (RingSite n) := inferInstanceAs (DecidableEq (Fin (n + 1)))

/-- The site `i` of the ring. -/
def toSite (i : Fin (n + 1)) : RingSite n := i

/-- The number of a site. -/
def ofSite (i : RingSite n) : Fin (n + 1) := i

theorem ofSite_toSite (i : Fin (n + 1)) : ofSite (toSite i) = i := rfl

/-- The residue class of a site modulo the length of the ring. -/
def siteClass (i : RingSite n) : ZMod (n + 1) := ofSite i

/-- The distance along the ring. -/
instance : PseudoMetricSpace (RingSite n) where
  dist i j := (siteClass i - siteClass j).valMinAbs.natAbs
  dist_self i := by
    rw [sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, Nat.cast_zero]
  dist_comm i j := by
    rw [← neg_sub (siteClass j), ZMod.natAbs_valMinAbs_neg]
  dist_triangle i j k := by
    rw [← sub_add_sub_cancel (siteClass i) (siteClass j) (siteClass k)]
    exact_mod_cast (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

/-- The distance of two sites of the ring is the shorter of the two ways around it. -/
theorem dist_toSite (i j : Fin (n + 1)) :
    dist (toSite i) (toSite j) = (min (j - i).val (i - j).val : ℕ) := by
  have key : ∀ a : ZMod (n + 1), a ≠ 0 → a.valMinAbs.natAbs = min (-a).val a.val := by
    intro a ha
    have : NeZero a := ⟨ha⟩
    rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_neg_of_ne_zero, min_comm]
  change (((siteClass (toSite i) - siteClass (toSite j)).valMinAbs.natAbs : ℕ) : ℝ) = _
  congr 1
  by_cases hij : i = j
  · subst hij
    rw [sub_self, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, Fin.val_zero, min_self]
  · have h0 : siteClass (toSite i) - siteClass (toSite j) ≠ 0 := sub_ne_zero.mpr hij
    rw [key _ h0, neg_sub]
    rfl

/-- One spin one half at every site. -/
abbrev RingSpins (n : ℕ) : RingSite n → Type := fun _ => Fin 2

/-- The set of the sites whose spin is down. -/
def downSpins : Config (RingSpins n) ≃ Finset (Fin (n + 1)) where
  toFun c := univ.filter fun i => (c (toSite i) : Fin 2) = 1
  invFun T x := if ofSite x ∈ T then 1 else 0
  left_inv c := by
    funext x
    change (if ofSite x ∈ univ.filter (fun i => (c (toSite i) : Fin 2) = 1)
      then (1 : Fin 2) else 0) = c x
    have h01 : ∀ a : Fin 2, (if a = 1 then (1 : Fin 2) else 0) = a := by decide
    simp only [mem_filter, Finset.mem_univ, true_and]
    exact h01 _
  right_inv T := by
    ext i
    rw [mem_filter]
    change _ ∧ (if i ∈ T then (1 : Fin 2) else 0) = 1 ↔ i ∈ T
    split_ifs with h <;> simp [h]

theorem mem_downSpins (c : Config (RingSpins n)) (i : Fin (n + 1)) :
    i ∈ downSpins c ↔ c (toSite i) = (1 : Fin 2) := by
  change i ∈ univ.filter (fun i => (c (toSite i) : Fin 2) = 1) ↔ _
  rw [mem_filter]
  exact and_iff_right (Finset.mem_univ _)

/-- The Pauli operator `σᶻ` of a site of the ring. -/
noncomputable def ringSigmaZ (i : RingSite n) : Op (RingSpins n) := onSite i !![1, 0; 0, -1]

/-- The Pauli operator `σˣ` of a site of the ring. -/
noncomputable def ringSigmaX (i : RingSite n) : Op (RingSpins n) := onSite i !![0, 1; 1, 0]

private theorem rowSpin_downSpins (c : Config (RingSpins n)) (x : RingSite n) :
    ((rowSpin (downSpins c) (ofSite x) : ℝ) : ℂ) = !![(1 : ℂ), 0; 0, -1] (c x) (c x) := by
  have key : ∀ a : Fin 2, (((if a = 1 then -1 else 1 : ℝ)) : ℂ)
      = !![(1 : ℂ), 0; 0, -1] a a := by
    intro a
    fin_cases a <;> simp
  rw [← key, rowSpin]
  exact congrArg _ (ite_congr (propext (mem_downSpins c (ofSite x))) (fun _ => rfl) fun _ => rfl)

theorem ringSigmaZ_eq_diagonal (x : RingSite n) :
    ringSigmaZ x = diagonal fun c => ((rowSpin (downSpins c) (ofSite x) : ℝ) : ℂ) := by
  ext c d
  rw [ringSigmaZ, onSite_apply, diagonal_apply]
  by_cases h : c = d
  · subst h
    rw [ite_eq_left (fun _ _ => rfl), ite_eq_left rfl, rowSpin_downSpins]
  · rw [ite_eq_right h]
    split_ifs with h1
    · have h2 : c x ≠ d x := fun e => h (funext fun y => by
        by_cases hy : y = x
        · rw [hy]
          exact e
        · exact h1 y hy)
      have h3 : ∀ a b : Fin 2, a ≠ b → !![(1 : ℂ), 0; 0, -1] a b = 0 := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp at hab ⊢
      exact h3 _ _ h2
    · rfl

private theorem downSpins_update (c : Config (RingSpins n)) (x : RingSite n) {q : Fin 2}
    (hq : q ≠ c x) :
    downSpins (Function.update c x q) = flipSite (ofSite x) (downSpins c) := by
  ext k
  rw [mem_downSpins, mem_flipSite, mem_downSpins, mem_downSpins]
  have h01 : ∀ a b : Fin 2, a ≠ b → (a = 1 ↔ ¬b = 1) := by decide
  split_ifs with hk
  · have hk' : toSite k = x := hk
    subst hk'
    change (Function.update c (toSite k) q (toSite k) : Fin 2) = 1
      ↔ ¬(c (toSite k) : Fin 2) = 1
    rw [Function.update_self]
    exact h01 _ _ hq
  · have hk' : toSite k ≠ x := hk
    rw [Function.update_of_ne hk']

private theorem ringSigmaX_mulVec (x : RingSite n) (g : Finset (Fin (n + 1)) → ℂ)
    (c : Config (RingSpins n)) :
    (ringSigmaX x *ᵥ fun d => g (downSpins d)) c = g (flipSite (ofSite x) (downSpins c)) := by
  have h2 : ∀ a : Fin 2, ∃ q, q ≠ a := by decide
  obtain ⟨q, hq⟩ := h2 (c x)
  rw [mulVec, dotProduct, sum_eq_single (Function.update c x q)]
  · have h1 : ∀ a b : Fin 2, b ≠ a → !![(0 : ℂ), 1; 1, 0] a b = 1 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢
    rw [ringSigmaX, onSite_apply, ite_eq_left (fun y hy => (Function.update_of_ne hy _ _).symm),
      Function.update_self, h1 _ _ hq, one_mul, downSpins_update c x hq]
  · intro d _ hd
    rw [ringSigmaX, onSite_apply]
    split_ifs with h1
    · have h2 : d x = c x := by
        by_contra h3
        refine hd (funext fun y => ?_)
        by_cases hy : y = x
        · subst hy
          rw [Function.update_self]
          have : ∀ a b e : Fin 2, a ≠ e → b ≠ e → a = b := by decide
          exact this _ _ _ h3 hq
        · rw [Function.update_of_ne hy, h1 y hy]
      have h3 : ∀ a : Fin 2, !![(0 : ℂ), 1; 1, 0] a a = 0 := by
        intro a
        fin_cases a <;> simp
      rw [h2, h3, zero_mul]
    · rw [zero_mul]
  · simp

/-! ### The Hamiltonian as a local interaction -/

/-- The terms of the ring: the bond from `i` to `i + 1` and the field on the site `i`. -/
noncomputable def ringTerm (J h : ℝ) : Fin (n + 1) ⊕ Fin (n + 1) → Op (RingSpins n) :=
  Sum.elim (fun i => (-J) • (ringSigmaZ (toSite i) * ringSigmaZ (toSite (i + 1))))
    fun i => (-h) • ringSigmaX (toSite i)

/-- The sites of the terms. -/
def ringSupp : Fin (n + 1) ⊕ Fin (n + 1) → Finset (RingSite n) :=
  Sum.elim (fun i => {toSite i, toSite (i + 1)}) fun i => {toSite i}

theorem isSupportedOn_ringTerm (J h : ℝ) (k : Fin (n + 1) ⊕ Fin (n + 1)) :
    IsSupportedOn (ringSupp k) (ringTerm J h k) := by
  rcases k with i | i
  · simp only [ringTerm, Sum.elim_inl, ← Complex.coe_smul]
    exact (((isSupportedOn_onSite _ _).mono (by simp [ringSupp])).mul
      ((isSupportedOn_onSite _ _).mono (by simp [ringSupp]))).smul _
  · simp only [ringTerm, Sum.elim_inr, ← Complex.coe_smul]
    exact (isSupportedOn_onSite _ _).smul _

theorem isSelfAdjoint_ringSigmaX (i : RingSite n) : IsSelfAdjoint (ringSigmaX i) := by
  rw [isSelfAdjoint_iff, ringSigmaX, ← map_star, star_eq_conjTranspose]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp

theorem isSelfAdjoint_ringTerm (J h : ℝ) (k : Fin (n + 1) ⊕ Fin (n + 1)) :
    IsSelfAdjoint (ringTerm J h k) := by
  rcases k with i | i
  · refine (IsSelfAdjoint.all (-J)).smul ?_
    rw [isSelfAdjoint_iff, ringSigmaZ_eq_diagonal, ringSigmaZ_eq_diagonal, diagonal_mul_diagonal,
      star_eq_conjTranspose, diagonal_conjTranspose]
    refine congrArg diagonal (funext fun c => ?_)
    rw [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  · exact (IsSelfAdjoint.all (-h)).smul (isSelfAdjoint_ringSigmaX _)

/-- The interaction of the transverse-field Ising ring of `n + 1` spins. -/
noncomputable def ringInteraction (n : ℕ) (J h : ℝ) : Interaction (RingSpins n) :=
  ofTerms ringSupp (ringTerm J h) (isSupportedOn_ringTerm J h) (isSelfAdjoint_ringTerm J h)

/-- The Hamiltonian of the interaction is the matrix of `Chain` in the basis of the spins. -/
theorem ringInteraction_mulVec (J h : ℝ) (g : Finset (Fin (n + 1)) → ℂ) :
    ((ringInteraction n J h).hamiltonian : Op (RingSpins n)) *ᵥ (fun c => g (downSpins c))
      = fun c => ((chainHamiltonian (fun _ => J) (fun _ => h)).map Complex.ofRealHom *ᵥ g)
          (downSpins c) := by
  funext c
  have hbond : ∀ i : Fin (n + 1), (ringTerm J h (.inl i) *ᵥ fun d => g (downSpins d)) c
      = -(J : ℂ) * (((rowSpin (downSpins c) i * rowSpin (downSpins c) (i + 1) : ℝ) : ℂ)
          * g (downSpins c)) := by
    intro i
    simp only [ringTerm, Sum.elim_inl, smul_mulVec, ringSigmaZ_eq_diagonal,
      diagonal_mul_diagonal, Pi.smul_apply, mulVec_diagonal, Complex.real_smul,
      Complex.ofReal_neg, Complex.ofReal_mul, ofSite_toSite]
  have hfield : ∀ i : Fin (n + 1), (ringTerm J h (.inr i) *ᵥ fun d => g (downSpins d)) c
      = -(h : ℂ) * g (flipSite i (downSpins c)) := by
    intro i
    simp only [ringTerm, Sum.elim_inr, smul_mulVec, Pi.smul_apply, ringSigmaX_mulVec,
      Complex.real_smul, Complex.ofReal_neg, ofSite_toSite]
  rw [ringInteraction, hamiltonian_ofTerms, sum_mulVec, Finset.sum_apply, Fintype.sum_sum_type,
    chainHamiltonian_map_mulVec]
  simp only [hbond, hfield, bondEnergy, ← mul_sum, Complex.ofRealHom_eq_coe]
  push_cast
  rw [← sum_mul]
  ring

private theorem norm_ringSigmaZ_mul_le (i j : RingSite n) :
    ‖ringSigmaZ i * ringSigmaZ j‖ ≤ 1 := by
  rw [ringSigmaZ_eq_diagonal, ringSigmaZ_eq_diagonal, diagonal_mul_diagonal,
    l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun c => ?_
  have h1 : ∀ k, |rowSpin (downSpins c) k| = 1 := fun k => by
    unfold rowSpin
    split_ifs <;> norm_num
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, h1, h1,
    one_mul]

private theorem norm_ringSigmaZ_le (i : RingSite n) : ‖ringSigmaZ i‖ ≤ 1 := by
  rw [ringSigmaZ_eq_diagonal, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun c => ?_
  have h1 : |rowSpin (downSpins c) (ofSite i)| = 1 := by
    unfold rowSpin
    split_ifs <;> norm_num
  rw [Complex.norm_real, Real.norm_eq_abs, h1]

private theorem norm_ringSigmaX_le (i : RingSite n) : ‖ringSigmaX i‖ ≤ 1 := by
  have h : ringSigmaX i ∈ unitary (Op (RingSpins n)) := by
    have h2 : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    rw [Unitary.mem_iff, (isSelfAdjoint_ringSigmaX i).star_eq, ringSigmaX, ← map_mul, h2, map_one]
    exact ⟨rfl, rfl⟩
  exact (CStarRing.norm_of_mem_unitary h).le

/-- The interaction of the ring is local, uniformly in its length. -/
theorem isLocal_ringInteraction (n : ℕ) {J h : ℝ} (hJ : 0 ≤ J) (hh : 0 ≤ h) :
    (ringInteraction n J h).IsLocal 1 (4 * J * exp 1 + h) := by
  refine isLocal_ofTerms fun x => ?_
  rw [sum_filter, Fintype.sum_sum_type, ← sum_filter, ← sum_filter]
  refine add_le_add ?_ ?_
  · have hterm : ∀ i : Fin (n + 1),
        ‖ringTerm J h (.inl i)‖ * weight 1 (ringSupp (n := n) (.inl i)) ≤ J * (2 * exp 1) := by
      intro i
      refine mul_le_mul ?_ ?_ (weight_nonneg _ _) hJ
      · simp only [ringTerm, Sum.elim_inl]
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hJ]
        exact mul_le_of_le_one_right hJ (norm_ringSigmaZ_mul_le _ _)
      · have hdist : dist (toSite i) (toSite (i + 1)) ≤ 1 := by
          rw [dist_toSite, add_sub_cancel_left]
          refine Nat.cast_le_one.mpr ((min_le_left _ _).trans ?_)
          rw [Fin.val_one']
          exact Nat.mod_le _ _
        refine mul_le_mul (Nat.cast_le_ofNat.mpr card_le_two) (exp_le_exp.mpr ?_)
          (exp_pos _).le zero_le_two
        rw [one_mul]
        simp only [ringSupp, Sum.elim_inl, coe_insert, coe_singleton, Metric.diam_pair]
        exact hdist
    refine (sum_le_card_nsmul _ _ _ fun i _ => hterm i).trans ?_
    have hcard : (univ.filter fun i : Fin (n + 1) =>
        x ∈ ringSupp (n := n) (.inl i)).card ≤ 2 := by
      refine (card_le_card (t := {ofSite x, ofSite x - 1})
        fun i hi => ?_).trans card_le_two
      rw [mem_filter] at hi
      rw [mem_insert, mem_singleton]
      rcases mem_insert.mp hi.2 with h1 | h1
      · exact Or.inl h1.symm
      · exact Or.inr (eq_sub_of_add_eq (mem_singleton.mp h1).symm)
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (by positivity)).trans_eq ?_
    push_cast
    ring
  · have hfil : (univ.filter fun i : Fin (n + 1) => x ∈ ringSupp (n := n) (.inr i))
        = {ofSite x} := by
      ext i
      rw [mem_filter, mem_singleton]
      exact (and_iff_right (Finset.mem_univ _)).trans
        (mem_singleton.trans ⟨fun e => e.symm, fun e => e.symm⟩)
    rw [hfil, sum_singleton]
    have hw : weight 1 (ringSupp (n := n) (.inr (ofSite x))) = 1 := by
      simp [weight, ringSupp]
    rw [hw, mul_one]
    simp only [ringTerm, Sum.elim_inr]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hh]
    exact mul_le_of_le_one_right hh (norm_ringSigmaX_le _)

/-! ### The gapped ground state -/

variable {J h : ℝ}

/-- The state vector of a real wave function in the basis of the spins. -/
noncomputable def ringState (φ : Finset (Fin (n + 1)) → ℝ) : StateSpace (RingSpins n) :=
  WithLp.toLp 2 fun c => (φ (downSpins c) : ℂ)

/-- **A unique ground state and a uniform gap for `h > J`**: the normalized ground state of the
ring is separated from all other states by `2 (h - J)`. -/
theorem isGappedGroundState_ring (hJ : 0 < J) (hJh : J < h) {φ : Finset (Fin (n + 1)) → ℝ}
    (hφ : IsChainGroundState (fun _ => J) (fun _ => h) φ) (hnorm : ∑ T, φ T ^ 2 = 1) :
    IsGappedGroundState (ringInteraction n J h).hamiltonian
      (chainGroundEnergy (N := n + 1) (fun _ => J) (fun _ => h)) (2 * (h - J))
      (ringState φ) := by
  have hh : 0 < h := hJ.trans hJh
  set E₀ := chainGroundEnergy (N := n + 1) (fun _ => J) (fun _ => h) with hE₀
  set H := ((ringInteraction n J h).hamiltonian : Op (RingSpins n)) with hH
  rw [isGappedGroundState_iff_eigenvalues]
  have haction : ∀ χ : StateSpace (RingSpins n), ∀ E : ℝ,
      toEuclideanCLM (𝕜 := ℂ) H χ = (E : ℂ) • χ →
        (chainHamiltonian (fun _ => J) (fun _ => h)).map Complex.ofRealHom
            *ᵥ (fun T => χ (downSpins.symm T))
          = (E : ℂ) • fun T => χ (downSpins.symm T) := by
    intro χ E hχ
    set g : Finset (Fin (n + 1)) → ℂ := fun T => χ (downSpins.symm T) with hg
    have hχg : χ.ofLp = fun c => g (downSpins c) := by
      funext c
      rw [hg]
      dsimp only
      rw [Equiv.symm_apply_apply]
    funext T
    have h1 := congrArg (fun v : StateSpace (RingSpins n) => v.ofLp (downSpins.symm T)) hχ
    dsimp only at h1
    rw [ofLp_toEuclideanCLM, hχg, hH, ringInteraction_mulVec, WithLp.ofLp_smul, hχg] at h1
    simpa using h1
  have hstate : ∀ T, ringState φ (downSpins.symm T) = (φ T : ℂ) := fun T => by
    change (φ (downSpins (downSpins.symm T)) : ℂ) = φ T
    rw [Equiv.apply_symm_apply]
  refine ⟨mul_pos two_pos (sub_pos.mpr hJh), ?_, ?_, fun χ hχ => ?_, fun E χ hχ0 hχ hne => ?_⟩
  · rw [EuclideanSpace.norm_eq, sqrt_eq_one, ← hnorm, ← downSpins.sum_comp]
    refine sum_congr rfl fun c _ => ?_
    change ‖(φ (downSpins c) : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · refine WithLp.ofLp_injective 2 ?_
    rw [ofLp_toEuclideanCLM, WithLp.ofLp_smul]
    change H *ᵥ (fun c => (φ (downSpins c) : ℂ)) = (E₀ : ℂ) • fun c => (φ (downSpins c) : ℂ)
    rw [hH, ringInteraction_mulVec _ _ fun T => (φ T : ℂ)]
    funext c
    have h1 := (RingHom.map_mulVec Complex.ofRealHom
      (chainHamiltonian (fun _ => J) (fun _ => h)) φ (downSpins c)).symm
    rw [hφ.eigen, Pi.smul_apply, smul_eq_mul, map_mul] at h1
    exact h1
  · have hg := haction χ E₀ hχ
    obtain ⟨ψ, -, -, huniq⟩ := exists_pos_groundState (N := n + 1) (fun _ => J) (h := fun _ => h)
      fun _ => hh
    obtain ⟨d, hd⟩ := huniq φ hφ
    have hd0 : d ≠ 0 := fun e => hφ.ne_zero (by rw [hd, e, zero_smul])
    have hpart : ∀ f : ℂ →ₗ[ℝ] ℝ, ∃ a : ℝ, (fun T => f (χ (downSpins.symm T))) = a • φ := by
      intro f
      have h1 := chainHamiltonian_mulVec_comp_linearMap hg f
      by_cases h0 : (fun T => f (χ (downSpins.symm T))) = 0
      · exact ⟨0, by rw [h0, zero_smul]⟩
      obtain ⟨a, ha⟩ := huniq _ ⟨h0, h1⟩
      refine ⟨a / d, ?_⟩
      rw [ha, hd, smul_smul, div_mul_cancel₀ _ hd0]
    obtain ⟨a, ha⟩ := hpart Complex.reLm
    obtain ⟨b, hb⟩ := hpart Complex.imLm
    refine ⟨a + b * Complex.I, WithLp.ofLp_injective 2 (funext fun c => ?_)⟩
    have h1 := congrFun ha (downSpins c)
    have h2 := congrFun hb (downSpins c)
    simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, Complex.reLm_coe,
      Complex.imLm_coe] at h1 h2
    change χ c = (a + b * Complex.I) * (φ (downSpins c) : ℂ)
    apply Complex.ext
    · simp [h1]
    · simp [h2]
  · have hg := haction χ E hχ
    obtain ⟨f, hf⟩ : ∃ f : ℂ →ₗ[ℝ] ℝ, (fun T => f (χ (downSpins.symm T))) ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      refine hχ0 (WithLp.ofLp_injective 2 (funext fun c => ?_))
      have h1 := congrFun (hcon Complex.reLm) (downSpins c)
      have h2 := congrFun (hcon Complex.imLm) (downSpins c)
      rw [Equiv.symm_apply_apply] at h1 h2
      exact Complex.ext h1 h2
    have hmem : E ∈ spectrum ℝ (ringHamiltonian J h (n + 1)) :=
      mem_spectrum_iff_exists_mulVec.mpr ⟨_, hf, chainHamiltonian_mulVec_comp_linearMap hg f⟩
    have hE : E₀ = ringEnergyEven J h (n + 1) := chainGroundEnergy_ring hJ hh.le
    rw [hE] at hne ⊢
    exact gap_of_lt hJ hJh hmem hne

/-- **Exponential decay of correlations for `h > J`**, uniformly in the length of the ring. -/
theorem abs_ringCorrelation_le_exp (hJ : 0 < J) (hJh : J < h) {φ : Finset (Fin (n + 1)) → ℝ}
    (hφ : IsChainGroundState (fun _ => J) (fun _ => h) φ) (i j : Fin (n + 1)) :
    |diagonalExpect φ (fun T => rowSpin T i * rowSpin T j)|
      ≤ exp 1 * exp (-(min (j - i).val (i - j).val : ℕ)
          / (1 + 2 * (4 * J * exp 1 + h) / (h - J))) := by
  have hh : 0 < h := hJ.trans hJh
  -- normalize the ground state
  have hpos : 0 < ∑ T, φ T ^ 2 := by
    obtain ⟨T, hT⟩ := Function.ne_iff.mp hφ.ne_zero
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hT)
      (single_le_sum (f := fun T => φ T ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ T))
  set a := (√(∑ T, φ T ^ 2))⁻¹ with ha
  have ha0 : a ≠ 0 := inv_ne_zero (sqrt_pos.mpr hpos).ne'
  set ψ := a • φ with hψd
  have hψ : IsChainGroundState (fun _ => J) (fun _ => h) ψ := by
    refine ⟨smul_ne_zero ha0 hφ.ne_zero, ?_⟩
    rw [hψd, mulVec_smul, hφ.eigen, smul_comm]
  have hnorm : ∑ T, ψ T ^ 2 = 1 := by
    simp only [hψd, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
    rw [ha, inv_pow, sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hgap := isGappedGroundState_ring hJ hJh hψ hnorm
  have hmean : ∀ f : Finset (Fin (n + 1)) → ℝ,
      mean (ringState ψ) (diagonal fun c => (f (downSpins c) : ℂ))
        = ((∑ T, f T * ψ T ^ 2 : ℝ) : ℂ) := by
    intro f
    rw [mean, ringState, toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct,
      Complex.ofReal_sum, ← downSpins.sum_comp]
    refine sum_congr rfl fun c _ => ?_
    rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have hodd : ∑ T, rowSpin T i * ψ T ^ 2 = 0 := by
    have heven : ∀ T, ψ Tᶜ = ψ T := IsChainGroundState.compl (fun _ => hh) hψ
    have hbij : Function.Bijective (compl : Finset (Fin (n + 1)) → Finset (Fin (n + 1))) :=
      compl_involutive.bijective
    have h1 : ∑ T, rowSpin T i * ψ T ^ 2 = -∑ T, rowSpin T i * ψ T ^ 2 := by
      conv_lhs => rw [← hbij.sum_comp]
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun T _ => by rw [rowSpin_compl, heven, neg_mul]
    linarith
  have hexp : diagonalExpect φ (fun T => rowSpin T i * rowSpin T j)
      = ∑ T, rowSpin T i * rowSpin T j * ψ T ^ 2 := by
    simp only [diagonalExpect, hψd, Pi.smul_apply, smul_eq_mul, mul_pow, mul_left_comm _ (a ^ 2),
      ← mul_sum]
    rw [ha, inv_pow, sq_sqrt hpos.le, div_eq_inv_mul]
  have hcorr : PhysicsMath.QuantumMechanics.ManyBody.correlation (ringState ψ)
        (ringSigmaZ (toSite i)) (ringSigmaZ (toSite j))
      = ((diagonalExpect φ (fun T => rowSpin T i * rowSpin T j) : ℝ) : ℂ) := by
    rw [PhysicsMath.QuantumMechanics.ManyBody.correlation, ringSigmaZ_eq_diagonal,
      ringSigmaZ_eq_diagonal, diagonal_mul_diagonal]
    have h1 := hmean fun T => rowSpin T i * rowSpin T j
    simp only [Complex.ofReal_mul] at h1
    rw [show ofSite (toSite i) = i from rfl, show ofSite (toSite j) = j from rfl, h1,
      hmean fun T => rowSpin T i, hodd, Complex.ofReal_zero, zero_mul, sub_zero, hexp]
  have hγ : 0 < h - J := sub_pos.mpr hJh
  have hbound := norm_correlation_le_exp (ringInteraction n J h)
    (isLocal_ringInteraction n hJ.le hh.le) one_pos hgap (X := {toSite i}) (Y := {toSite j})
    (A := ringSigmaZ (toSite i)) (B := ringSigmaZ (toSite j))
    (isSupportedOn_onSite _ _) (isSupportedOn_onSite _ _)
    (r := (min (j - i).val (i - j).val : ℕ)) (fun x hx y hy => by
      rw [mem_singleton.mp hx, mem_singleton.mp hy, dist_toSite])
  have hξ : correlationLength 1 (4 * J * exp 1 + h) (2 * (h - J))
      = 1 + 2 * (4 * J * exp 1 + h) / (h - J) := by
    rw [correlationLength, div_one]
    have := hγ.ne'
    field_simp
    ring
  rw [hcorr, Complex.norm_real, Real.norm_eq_abs, card_singleton, Nat.cast_one, mul_one, hξ]
    at hbound
  refine hbound.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  refine mul_le_of_le_one_right (mul_nonneg (exp_pos _).le (norm_nonneg _))
    (norm_ringSigmaZ_le _) |>.trans ?_
  exact mul_le_of_le_one_right (exp_pos _).le (norm_ringSigmaZ_le _)

/-- **The quantum phase transition of the transverse-field Ising chain** at `h = J`: in the ground
states of the rings, long-range order for `0 < h < J` and exponential decay of correlations for
`h > J`, both uniformly in the length. -/
theorem quantumPhaseTransition (hJ : 0 < J) (hh : 0 < h) :
    (h < J → ∃ c > 0, ∀ (n : ℕ) (φ : Finset (Fin (n + 1)) → ℝ),
        IsChainGroundState (fun _ => J) (fun _ => h) φ →
          ∀ i j : Fin (n + 1), c ≤ diagonalExpect φ (fun T => rowSpin T i * rowSpin T j))
      ∧ (J < h → ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ∀ (n : ℕ) (φ : Finset (Fin (n + 1)) → ℝ),
        IsChainGroundState (fun _ => J) (fun _ => h) φ → ∀ i j : Fin (n + 1),
          |diagonalExpect φ (fun T => rowSpin T i * rowSpin T j)|
            ≤ C * exp (-(min (j - i).val (i - j).val : ℕ) / ξ)) := by
  refine ⟨fun hlt => ?_, fun hJh => ?_⟩
  · obtain ⟨c, hc, hb⟩ := exists_pos_le_ringCorrelation hh hlt
    exact ⟨c, hc, fun n φ hφ => hb (n + 1) φ hφ⟩
  · refine ⟨exp 1, 1 + 2 * (4 * J * exp 1 + h) / (h - J), exp_pos _, ?_,
      fun n φ hφ => abs_ringCorrelation_le_exp hJ hJh hφ⟩
    have : 0 < h - J := sub_pos.mpr hJh
    positivity

end PhysicsMath.CondensedMatter.QuantumPhaseTransitions

module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import PhysicsMath.QuantumMechanics.ManyElectrons.Slater

/-!
# The ground state of many electrons

For `N` electrons with at least `N` basis states the energy has a minimum `E` over the states, the
minimizers solve Schrödinger's equation `H ψ = E ψ`, and, as a function of an additional
potential `v`, the ground state energy `E(v)` is concave, monotone, shifts by `c N` if `v` is
shifted by `c`, and changes by at most `N max |v - v'|`.

## Physical assumptions
Those of `Basic.lean`.

## Main definitions
- `groundEnergy h W N`: the lowest energy of `N` electrons
- `IsGroundState h W ψ`: a state with this energy

## Main results
- `exists_isGroundState`: the ground state energy is attained
- `IsGroundState.hamiltonian_eq`: **Schrödinger's equation** `H ψ = E ψ`
- `concaveOn_groundEnergy`, `groundEnergy_mono`, `groundEnergy_add_const`,
  `abs_groundEnergy_sub_le`

## References
- E. H. Lieb, *Density functionals for Coulomb systems*, Int. J. Quantum Chem. 24, 243 (1983)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.ManyElectrons

open Finset Matrix
open scoped ComplexConjugate

variable {N : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
  {h : Matrix X X ℂ} {W : X → X → ℝ} {ψ : (Fin N → X) → ℂ}

/-- The **ground state energy** of `N` electrons. -/
noncomputable def groundEnergy (h : Matrix X X ℂ) (W : X → X → ℝ) (N : ℕ) : ℝ :=
  sInf (energy h W '' {ψ : (Fin N → X) → ℂ | IsState ψ})

/-- A **ground state**: a state with the lowest energy. -/
structure IsGroundState (h : Matrix X X ℂ) (W : X → X → ℝ) (ψ : (Fin N → X) → ℂ) : Prop
    extends IsState ψ where
  /-- No state has a lower energy. -/
  energy_eq : energy h W ψ = groundEnergy h W N

omit [DecidableEq X] in
/-- The states form a compact set. -/
theorem isCompact_isState : IsCompact {ψ : (Fin N → X) → ℂ | IsState ψ} := by
  have e : {ψ : (Fin N → X) → ℂ | IsState ψ}
      = (⋂ i, ⋂ j, ⋂ _ : i ≠ j, ⋂ c : Fin N → X,
          {ψ : (Fin N → X) → ℂ | ψ (c ∘ Equiv.swap i j) = -ψ c})
        ∩ {ψ | ∑ c, ‖ψ c‖ ^ 2 = 1} := by
    ext ψ
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun hψ => ⟨hψ.antisymm, hψ.norm_eq⟩, fun hψ => ⟨hψ.1, hψ.2⟩⟩
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [e]
    refine IsClosed.inter ?_ (isClosed_eq (by fun_prop) continuous_const)
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (continuous_apply _) (continuous_apply _).neg
  · refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun ψ hψ => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro c
    have : ‖ψ c‖ ^ 2 ≤ 1 :=
      hψ.norm_eq ▸ single_le_sum (fun d _ => sq_nonneg ‖ψ d‖) (mem_univ c)
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 this

theorem continuous_energy (h : Matrix X X ℂ) (W : X → X → ℝ) :
    Continuous (energy h W : ((Fin N → X) → ℂ) → ℝ) := by
  unfold energy hamiltonian
  fun_prop

/-- No state lies below the ground state energy. -/
theorem groundEnergy_le (hψ : IsState ψ) : groundEnergy h W N ≤ energy h W ψ :=
  csInf_le (isCompact_isState.image (continuous_energy h W)).bddBelow ⟨ψ, hψ, rfl⟩

/-- **The ground state energy is attained.** -/
theorem exists_isGroundState (hN : N ≤ Fintype.card X) (h : Matrix X X ℂ) (W : X → X → ℝ) :
    ∃ ψ : (Fin N → X) → ℂ, IsGroundState h W ψ := by
  obtain ⟨ψ, hψ, e⟩ := (isCompact_isState.image (continuous_energy h W)).sInf_mem
    (Set.Nonempty.image _ (exists_isState hN))
  exact ⟨ψ, hψ, e⟩

/-- **The variational principle** for wave functions that are not normalized. -/
theorem groundEnergy_mul_le (hψ : IsAntisymmetric ψ) :
    groundEnergy h W N * ∑ c, ‖ψ c‖ ^ 2 ≤ energy h W ψ := by
  set n := ∑ c, ‖ψ c‖ ^ 2 with hn
  have n0 : 0 ≤ n := sum_nonneg fun _ _ => sq_nonneg _
  rcases n0.eq_or_lt with h0 | h0
  · have : ψ = 0 := funext fun c => by
      have := (sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg ‖ψ c‖).1 h0.symm c (mem_univ _)
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    rw [← h0, mul_zero, this, ← zero_smul ℂ (0 : (Fin N → X) → ℂ), energy_smul]
    simp
  set a : ℂ := (((√n)⁻¹ : ℝ) : ℂ) with ha
  have ha2 : ‖a‖ ^ 2 = n⁻¹ := by
    rw [ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt n0]
  have hs : IsState (a • ψ) := by
    refine ⟨hψ.smul a, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum, ha2, ← hn]
    exact inv_mul_cancel₀ h0.ne'
  have := groundEnergy_le (h := h) (W := W) hs
  rw [energy_smul, ha2, inv_mul_eq_div, le_div_iff₀ h0] at this
  exact this

/-- **Schrödinger's equation**: a ground state is an eigenvector of the Hamiltonian. -/
theorem IsGroundState.hamiltonian_eq (hh : h.IsHermitian) (hψ : IsGroundState h W ψ) :
    hamiltonian h W ψ = (groundEnergy h W N : ℂ) • ψ := by
  set E := groundEnergy h W N with hE
  set φ := hamiltonian h W ψ - (E : ℂ) • ψ with hφ
  have hanti : IsAntisymmetric φ := by
    rw [hφ, sub_eq_add_neg, ← neg_smul]
    exact hψ.antisymm.hamiltonian.add (hψ.antisymm.smul _)
  set b := (∑ c, conj (φ c) * hamiltonian h W ψ c).re - E * (∑ c, conj (φ c) * ψ c).re with hb
  have quad : ∀ t : ℝ, 0 ≤ (energy h W φ - E * ∑ c, ‖φ c‖ ^ 2) * (t * t) + 2 * b * t + 0 := by
    intro t
    have key := groundEnergy_mul_le (h := h) (W := W) (hψ.antisymm.add (hanti.smul t))
    rw [← hE] at key
    have e1 : ∑ c, ‖(ψ + (t : ℂ) • φ) c‖ ^ 2
        = 1 + 2 * t * (∑ c, conj (φ c) * ψ c).re + t ^ 2 * ∑ c, ‖φ c‖ ^ 2 := by
      rw [← hψ.norm_eq, Complex.re_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.sq_norm, Complex.normSq_add,
        map_mul, Complex.conj_ofReal, Complex.normSq_ofReal, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
      ring
    have e2 : energy h W (ψ + (t : ℂ) • φ)
        = E + 2 * t * (∑ c, conj (φ c) * hamiltonian h W ψ c).re + t ^ 2 * energy h W φ := by
      have herm : (∑ c, conj (ψ c) * hamiltonian h W φ c).re
          = (∑ c, conj (φ c) * hamiltonian h W ψ c).re := by
        rw [sum_conj_mul_hamiltonian hh φ ψ, Complex.conj_re]
      have expand : ∑ c, conj ((ψ + (t : ℂ) • φ) c) * hamiltonian h W (ψ + (t : ℂ) • φ) c
          = ∑ c, conj (ψ c) * hamiltonian h W ψ c
            + (t : ℂ) * ∑ c, conj (φ c) * hamiltonian h W ψ c
            + (t : ℂ) * ∑ c, conj (ψ c) * hamiltonian h W φ c
            + ((t ^ 2 : ℝ) : ℂ) * ∑ c, conj (φ c) * hamiltonian h W φ c := by
        simp only [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun c _ => ?_
        rw [hamiltonian_add, hamiltonian_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, Complex.conj_ofReal]
        push_cast
        ring
      rw [← hψ.energy_eq.trans hE.symm]
      unfold energy
      rw [expand]
      simp only [Complex.add_re, Complex.re_ofReal_mul, herm]
      ring
    rw [e1, e2] at key
    rw [hb]
    linear_combination key
  have h0 := discrim_le_zero fun t => quad t
  rw [discrim] at h0
  have b0 : b = 0 := by
    have : b ^ 2 ≤ 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  have norm0 : ∑ c, ‖φ c‖ ^ 2 = 0 := by
    rw [← b0, hb, ← Complex.re_ofReal_mul, ← Complex.sub_re, mul_sum, ← sum_sub_distrib,
      Complex.re_sum]
    refine sum_congr rfl fun c _ => ?_
    have : conj (φ c) * hamiltonian h W ψ c - E * (conj (φ c) * ψ c) = conj (φ c) * φ c := by
      rw [show φ c = hamiltonian h W ψ c - E * ψ c from rfl]
      ring
    rw [this, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have : φ = 0 := funext fun c => by
    have := (sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg ‖φ c‖).1 norm0 c (mem_univ _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  exact sub_eq_zero.1 this

/-! ### The ground state energy as a function of the potential -/

/-- The energy of a ground state is a bound that is linear in the additional potential. -/
theorem IsGroundState.groundEnergy_addPotential_le {v : X → ℝ}
    (hψ : IsGroundState (addPotential h v) W ψ) (v' : X → ℝ) :
    groundEnergy (addPotential h v') W N
      ≤ groundEnergy (addPotential h v) W N + ∑ x, (v' x - v x) * density ψ x := by
  refine (groundEnergy_le hψ.toIsState).trans_eq ?_
  rw [← hψ.energy_eq, energy_addPotential, energy_addPotential]
  simp only [sub_mul, sum_sub_distrib]
  ring

/-- **The ground state energy is concave in the potential.** -/
theorem concaveOn_groundEnergy (hN : N ≤ Fintype.card X) (h : Matrix X X ℂ) (W : X → X → ℝ) :
    ConcaveOn ℝ Set.univ fun v : X → ℝ => groundEnergy (addPotential h v) W N := by
  refine ⟨convex_univ, fun v _ v' _ a b ha hb hab => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_isGroundState hN (addPotential h (a • v + b • v')) W
  have h1 := mul_le_mul_of_nonneg_left (groundEnergy_le (h := addPotential h v) (W := W)
    hψ.toIsState) ha
  have h2 := mul_le_mul_of_nonneg_left (groundEnergy_le (h := addPotential h v') (W := W)
    hψ.toIsState) hb
  refine (add_le_add h1 h2).trans_eq ?_
  dsimp only
  rw [← hψ.energy_eq, energy_addPotential, energy_addPotential, energy_addPotential]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_assoc,
    ← mul_sum]
  linear_combination energy h W ψ * hab

/-- **The ground state energy is monotone in the potential.** -/
theorem groundEnergy_mono (hN : N ≤ Fintype.card X) {v v' : X → ℝ} (hv : v ≤ v') :
    groundEnergy (addPotential h v) W N ≤ groundEnergy (addPotential h v') W N := by
  obtain ⟨ψ, hψ⟩ := exists_isGroundState hN (addPotential h v') W
  refine (hψ.groundEnergy_addPotential_le v).trans (add_le_of_nonpos_right ?_)
  exact sum_nonpos fun x _ => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hv x))
    (density_nonneg _ _)

/-- **A constant potential** shifts the ground state energy: `E(v + c) = E(v) + c N`. -/
theorem groundEnergy_add_const (hN : N ≤ Fintype.card X) (v : X → ℝ) (a : ℝ) :
    groundEnergy (addPotential h (fun x => v x + a)) W N
      = groundEnergy (addPotential h v) W N + a * N := by
  have key : ∀ (v : X → ℝ) (a : ℝ), groundEnergy (addPotential h (fun x => v x + a)) W N
      ≤ groundEnergy (addPotential h v) W N + a * N := by
    intro v a
    obtain ⟨ψ, hψ⟩ := exists_isGroundState hN (addPotential h v) W
    refine (hψ.groundEnergy_addPotential_le _).trans_eq ?_
    simp only [add_sub_cancel_left, ← mul_sum, hψ.toIsState.sum_density]
  refine le_antisymm (key v a) ?_
  have := key (fun x => v x + a) (-a)
  simp only [add_neg_cancel_right, neg_mul] at this
  linarith

/-- **The ground state energy depends continuously on the potential**:
`|E(v) - E(v')| ≤ N max |v - v'|`. -/
theorem abs_groundEnergy_sub_le (hN : N ≤ Fintype.card X) {v v' : X → ℝ} {M : ℝ}
    (hM : ∀ x, |v x - v' x| ≤ M) :
    |groundEnergy (addPotential h v) W N - groundEnergy (addPotential h v') W N| ≤ N * M := by
  have key : ∀ v v' : X → ℝ, (∀ x, v x ≤ v' x + M) →
      groundEnergy (addPotential h v) W N ≤ groundEnergy (addPotential h v') W N + N * M := by
    intro v v' hv
    have := groundEnergy_mono (h := h) (W := W) hN (v := v) (v' := fun x => v' x + M) hv
    rwa [groundEnergy_add_const hN, mul_comm M] at this
  have h1 := key v v' fun x => by linarith [(abs_le.1 (hM x)).2]
  have h2 := key v' v fun x => by linarith [(abs_le.1 (hM x)).1]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end PhysicsMath.QuantumMechanics.ManyElectrons

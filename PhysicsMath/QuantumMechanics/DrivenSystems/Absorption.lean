module

public import PhysicsMath.QuantumMechanics.DrivenSystems.SlowHeating
public import PhysicsMath.QuantumMechanics.ManyBody.Evolution
public import PhysicsMath.StatisticalMechanics.LinearResponse.FluctuationDissipation

/-!
# A lattice system hardly absorbs a fast local drive

In linear response the work that a force coupled to `A` does on a system in its Gibbs state is
`∑ω ω χ''_AA(ω) |f̂(ω)|²` (`LinearResponse/Dissipation.lean`). For an interaction as in
`SlowHeating.lean` and `A` supported on at most `r m` sites the dissipative weight at the frequency
`ω` obeys

`|χ''_AA(ω)| ≤ 4^m ‖A‖² e^{-ħ|ω|/(2Jr)} / ħ`,

for every temperature and every size of the system. Quanta `ħω` much larger than the energy `Jr`
of the interaction are absorbed only with exponentially small probability.

## Physical assumptions
Those of linear response: the von Neumann equation and a Gibbs initial state.

## Inputs
An interaction of finite range on a lattice and a local operator `A`.

## Main results
- `sum_sq_elem_le`: the matrix elements from one eigenstate into one energy level
- `norm_dissipativeWeight_le`

## Not covered
Heating beyond second order in the strength of the drive.

## References
- D. A. Abanin, W. De Roeck, F. Huveneers, *Exponentially Slow Heating in Periodically Driven
  Many-Body Systems*, Phys. Rev. Lett. **115**, 256803 (2015)
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumMechanics.DrivenSystems

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.QuantumMechanics.Entropy
open PhysicsMath.StatisticalMechanics.LinearResponse

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {Q : Λ → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)]
variable {Φ : Interaction Q} {J ħ : ℝ} {r m : ℕ} {X : Finset Λ} {A : selfAdjoint (Op Q)}

/-- The sum of `|⟨n|A|i⟩|²` over all states `n` of one energy level `E` is bounded like a single
matrix element, although the level may be highly degenerate. -/
theorem sum_sq_elem_le (hJ0 : 0 ≤ J) (hr : ∀ Z, r < Z.card → Φ.term Z = 0)
    (hJ : ∀ x, ∑ Z with x ∈ Z, ‖Φ.term Z‖ ≤ J) (hA : IsSupportedOn X (A : Op Q))
    (hX : X.card ≤ r * m) (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Config Q)))) (E : ℝ) :
    ∑ n with energies (toObservable Φ.hamiltonian) n = E,
        ‖elem (toObservable Φ.hamiltonian)
          (toObservable A).1
          n i‖ ^ 2
      ≤ (2 ^ m * ‖(A : Op Q)‖
          * Real.exp (-(|E - energies (toObservable Φ.hamiltonian) i| / (4 * J * r)))) ^ 2 := by
  set H₀ := toObservable Φ.hamiltonian with hH₀
  set T : EuclideanSpace ℂ (Config Q) →L[ℂ] EuclideanSpace ℂ (Config Q) := (toObservable A).1
    with hT
  set b := energyBasis H₀ with hb
  set S := univ.filter fun n => energies H₀ n = E with hS
  set B := 2 ^ m * ‖(A : Op Q)‖ * Real.exp (-(|E - energies H₀ i| / (4 * J * r))) with hB
  set u := ∑ n ∈ S, ⟪b n, T (b i)⟫_ℂ • b n with hu
  have hB0 : 0 ≤ B := by positivity
  have hsq : ‖u‖ ^ 2 = ∑ n ∈ S, ‖⟪b n, T (b i)⟫_ℂ‖ ^ 2 := by
    have h := b.orthonormal.inner_sum (fun n => ⟪b n, T (b i)⟫_ℂ) (fun n => ⟪b n, T (b i)⟫_ℂ) S
    rw [← hu, inner_self_eq_norm_sq_to_K] at h
    simp only [Complex.conj_mul', Complex.coe_algebraMap] at h
    exact_mod_cast h
  have hinner : ⟪u, T (b i)⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [hsq, hu, sum_inner, Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [inner_smul_left, Complex.conj_mul', Complex.ofReal_pow]
  simp only [elem, ← hb]
  rw [← hsq]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rcases eq_or_ne u 0 with h0 | h0
  · rw [h0, norm_zero]
    exact hB0
  have hHu : (H₀ : EuclideanSpace ℂ (Config Q) →L[ℂ] EuclideanSpace ℂ (Config Q)) u
      = (E : ℂ) • u := by
    rw [hu, map_sum, smul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [map_smul, hb, apply_energyBasis, (mem_filter.1 hn).2, smul_comm]
  set v := (‖u‖⁻¹ : ℂ) • u with hv
  have hvn : ‖v‖ = 1 := by
    rw [hv, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  have hHv : (H₀ : EuclideanSpace ℂ (Config Q) →L[ℂ] EuclideanSpace ℂ (Config Q)) v
      = (E : ℂ) • v := by
    rw [hv, map_smul, hHu, smul_comm]
  have h := norm_matrixElement_le_half hJ0 hr hJ hA hX hvn (b.norm_eq_one i) hHv
    (apply_energyBasis H₀ i)
  have e : ‖⟪v, T (b i)⟫_ℂ‖ = ‖u‖ := by
    rw [hv, inner_smul_left, hinner, map_inv₀, Complex.conj_ofReal, norm_mul, norm_inv,
      Complex.norm_real, Complex.norm_real, norm_norm, Real.norm_of_nonneg (sq_nonneg _), sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.2 h0)]
  exact e.symm.le.trans h

/-- **Exponentially small absorption**: the dissipative weight of a local operator at the
frequency `ω` is at most `4^m ‖A‖² e^{-ħ|ω|/(2Jr)} / ħ`, at every temperature `1/β` and for every
size of the system. -/
theorem norm_dissipativeWeight_le (hħ : 0 < ħ) (hJ0 : 0 ≤ J)
    (hr : ∀ Z, r < Z.card → Φ.term Z = 0) (hJ : ∀ x, ∑ Z with x ∈ Z, ‖Φ.term Z‖ ≤ J)
    (hA : IsSupportedOn X (A : Op Q)) (hX : X.card ≤ r * m) (β ω : ℝ) :
    ‖dissipativeWeight ħ (toObservable Φ.hamiltonian) β
        (toObservable A).1
        (toObservable A).1 ω‖
      ≤ 4 ^ m * ‖(A : Op Q)‖ ^ 2 * Real.exp (-(ħ * |ω| / (2 * J * r))) / ħ := by
  rcases isEmpty_or_nonempty (Config Q) with _ | _
  · have h0 : Module.finrank ℂ (EuclideanSpace ℂ (Config Q)) = 0 := by
      rw [finrank_euclideanSpace, Fintype.card_eq_zero]
    have : IsEmpty (Fin (Module.finrank ℂ (EuclideanSpace ℂ (Config Q)))) := by
      rw [h0]
      infer_instance
    rw [dissipativeWeight, weightAt, Finset.sum_of_isEmpty, norm_zero]
    positivity
  set H₀ := toObservable Φ.hamiltonian with hH₀
  set T : EuclideanSpace ℂ (Config Q) →L[ℂ] EuclideanSpace ℂ (Config Q) := (toObservable A).1
    with hT
  set p := gibbsWeight H₀ β with hp
  set a := fun i j => ‖elem H₀ T i j‖ ^ 2 with ha
  set B := 2 ^ m * ‖(A : Op Q)‖ * Real.exp (-(ħ * |ω| / (4 * J * r))) with hB
  set S := univ.filter (fun q : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Config Q)))
    × Fin (Module.finrank ℂ (EuclideanSpace ℂ (Config Q))) =>
    transitionFrequency ħ H₀ q.1 q.2 = ω) with hS
  have hsymm : ∀ i j, a i j = a j i := fun i j => by
    simp only [ha, hT]
    rw [← conj_elem H₀ (toObservable A) j i, Complex.norm_conj]
  have hp0 : ∀ i, 0 ≤ p i := fun i => (StatisticalMechanics.Canonical.canonical_pos _ _ _).le
  have hp1 : ∑ i, p i = 1 := StatisticalMechanics.Canonical.sum_canonical _ _
  have hfreq : ∀ i j, transitionFrequency ħ H₀ i j = ω ↔
      energies H₀ j = energies H₀ i + ħ * ω := fun i j => by
    rw [transitionFrequency, div_eq_iff hħ.ne', sub_eq_iff_eq_add', mul_comm ω]
  -- the sum over the partners of one state
  have hlevel : ∀ (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Config Q)))) (σ : ℝ), |σ| = |ω| →
      ∑ j with energies H₀ j = energies H₀ i + ħ * σ, a j i ≤ B ^ 2 := fun i σ hσ => by
    refine (sum_sq_elem_le hJ0 hr hJ hA hX i (energies H₀ i + ħ * σ)).trans_eq ?_
    rw [← hH₀, add_sub_cancel_left, abs_mul, abs_of_pos hħ, hσ]
  have h1 : ∑ q ∈ S, p q.1 * a q.2 q.1 ≤ B ^ 2 := by
    rw [hS, sum_filter, Fintype.sum_prod_type]
    refine (sum_le_sum fun i _ => ?_).trans_eq (by rw [← sum_mul, hp1, one_mul] :
      ∑ i, p i * B ^ 2 = B ^ 2)
    dsimp only
    rw [← sum_filter]
    simp only [hfreq]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hlevel i ω rfl) (hp0 i)
  have h2 : ∑ q ∈ S, p q.2 * a q.2 q.1 ≤ B ^ 2 := by
    rw [hS, sum_filter, Fintype.sum_prod_type_right]
    refine (sum_le_sum fun j _ => ?_).trans_eq (by rw [← sum_mul, hp1, one_mul] :
      ∑ i, p i * B ^ 2 = B ^ 2)
    dsimp only
    rw [← sum_filter]
    have e : univ.filter (fun i => transitionFrequency ħ H₀ i j = ω)
        = univ.filter (fun i => energies H₀ i = energies H₀ j + ħ * -ω) :=
      filter_congr fun i _ => by
        rw [hfreq, mul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm]
    rw [e, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hp0 j)
    simp only [hsymm j]
    exact hlevel j (-ω) (abs_neg ω)
  have hterm : ∀ q ∈ S, ‖((p q.1 - p q.2 : ℝ) : ℂ) / (2 * ħ)
        * (elem H₀ T q.1 q.2 * elem H₀ T q.2 q.1)‖
      ≤ (p q.1 * a q.2 q.1 + p q.2 * a q.2 q.1) / (2 * ħ) := fun q _ => by
    have he : ‖elem H₀ T q.1 q.2 * elem H₀ T q.2 q.1‖ = a q.2 q.1 := by
      have h : ‖elem H₀ T q.1 q.2‖ = ‖elem H₀ T q.2 q.1‖ := by
        rw [hT, ← conj_elem H₀ (toObservable A) q.2 q.1, Complex.norm_conj]
      rw [norm_mul, h, ← sq]
    rw [norm_mul, norm_div, he, norm_mul, Complex.norm_real ħ, Real.norm_of_nonneg hħ.le,
      Complex.norm_real, Complex.norm_ofNat, div_mul_eq_mul_div, ← add_mul]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      (mul_nonneg two_pos.le hħ.le)
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hp0 _), abs_of_nonneg (hp0 _)])
  have hsum : ‖dissipativeWeight ħ H₀ β T T ω‖
      ≤ ∑ q ∈ S, (p q.1 * a q.2 q.1 + p q.2 * a q.2 q.1) / (2 * ħ) :=
    (norm_sum_le _ _).trans (sum_le_sum hterm)
  refine hsum.trans ?_
  rw [← sum_div, sum_add_distrib, div_le_iff₀ (mul_pos two_pos hħ)]
  refine (add_le_add h1 h2).trans_eq ?_
  have he : Real.exp (-(ħ * |ω| / (4 * J * r))) ^ 2 = Real.exp (-(ħ * |ω| / (2 * J * r))) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have h4 : (4 : ℝ) ^ m = (2 ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hB, mul_pow, mul_pow, he, h4]
  field_simp
  ring

end PhysicsMath.QuantumMechanics.DrivenSystems

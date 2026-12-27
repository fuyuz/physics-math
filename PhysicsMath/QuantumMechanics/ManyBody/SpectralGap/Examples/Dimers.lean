module

public import PhysicsMath.QuantumMechanics.ManyBody.SpectralGap.ExponentialDecay
public import PhysicsMath.QuantumMechanics.ManyBody.SpectralGap.Examples.SpinStates

/-!
# Independent dimers: a gapped ground state with correlations, for every size

`2N` spins one half on a line, grouped into the pairs `(0, 1), (2, 3), …`, with the Hamiltonian

`H = ∑_k [ (1 - σᶻ_{2k} σᶻ_{2k+1})/2 + (1 - σˣ_{2k} σˣ_{2k+1})/2 ]`.

It is an input. All `2N` terms are projections that commute with each other. The unique ground
state is the product of the Bell states `(|↑↑⟩ + |↓↓⟩)/√2` of the pairs, with energy `0` and gap
`1`, and the interaction is local with strength `s = 4 e^μ`. Neither depends on `N`, so the
hypotheses of `norm_correlation_le_exp` hold with the same constants for chains of every length.
The example is not trivial: the two spins of a pair are correlated, `⟨σᶻσᶻ⟩ - ⟨σᶻ⟩⟨σᶻ⟩ = 1`.

## Main definitions
- `dimers N`: the interaction
- `dimerState N`: the ground state

## Main results
- `isLocal_dimers`, `isGappedGroundState_dimers`: locality and gap, uniformly in `N`
- `correlation_dimers`: the correlation inside a pair is `1`
- `norm_correlation_dimers_le`: the resulting decay, with `ξ = (1 + 16 e^μ)/μ`
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace PhysicsMath.QuantumMechanics.ManyBody.Examples

open Interaction

variable {N : ℕ}

/-- The first spin of the `k`-th pair. -/
def dimerLeft (k : Fin N) : Site (2 * N) := ⟨2 * k.1, mem_range.2 (by omega)⟩

/-- The second spin of the `k`-th pair. -/
def dimerRight (k : Fin N) : Site (2 * N) := ⟨2 * k.1 + 1, mem_range.2 (by omega)⟩

/-- The two spins of a pair are different. -/
theorem dimerLeft_ne_right (k : Fin N) : dimerLeft k ≠ dimerRight k := by
  simp [dimerLeft, dimerRight, Subtype.ext_iff]

/-- The configurations in which the two spins of every pair are equal. -/
def Aligned (σ : Config (Spins (2 * N))) : Prop := ∀ k, σ (dimerLeft k) = σ (dimerRight k)

instance : DecidablePred (Aligned (N := N)) := fun _ => by
  unfold Aligned
  infer_instance

/-- Turning over both spins of the `k`-th pair. -/
def flipDimer (k : Fin N) (σ : Config (Spins (2 * N))) : Config (Spins (2 * N)) :=
  flipAt (dimerRight k) (flipAt (dimerLeft k) σ)

/-- The first spin of the pair is turned over. -/
theorem flipDimer_left (k : Fin N) (σ : Config (Spins (2 * N))) :
    flipDimer k σ (dimerLeft k) = (σ (dimerLeft k)).rev := by
  rw [flipDimer, flipAt_of_ne (dimerLeft_ne_right k), flipAt_same]

/-- The second spin of the pair is turned over. -/
theorem flipDimer_right (k : Fin N) (σ : Config (Spins (2 * N))) :
    flipDimer k σ (dimerRight k) = (σ (dimerRight k)).rev := by
  rw [flipDimer, flipAt_same, flipAt_of_ne (dimerLeft_ne_right k).symm]

/-- The spins of the other pairs are unchanged. -/
theorem flipDimer_of_ne {k : Fin N} {i : Site (2 * N)} (h1 : i ≠ dimerLeft k)
    (h2 : i ≠ dimerRight k) (σ : Config (Spins (2 * N))) : flipDimer k σ i = σ i := by
  rw [flipDimer, flipAt_of_ne h2, flipAt_of_ne h1]

/-- Turning a pair over twice does nothing. -/
theorem flipDimer_involutive (k : Fin N) : Function.Involutive (flipDimer k) := by
  intro σ
  funext i
  by_cases h1 : i = dimerLeft k
  · rw [h1, flipDimer_left, flipDimer_left, Fin.rev_rev]
  by_cases h2 : i = dimerRight k
  · rw [h2, flipDimer_right, flipDimer_right, Fin.rev_rev]
  rw [flipDimer_of_ne h1 h2, flipDimer_of_ne h1 h2]

/-- The spins of two different pairs are different sites. -/
theorem dimer_sites_ne {j k : Fin N} (h : j ≠ k) :
    dimerLeft j ≠ dimerLeft k ∧ dimerLeft j ≠ dimerRight k ∧ dimerRight j ≠ dimerLeft k
      ∧ dimerRight j ≠ dimerRight k := by
  have h' : j.1 ≠ k.1 := fun e => h (Fin.ext e)
  simp only [dimerLeft, dimerRight, ne_eq, Subtype.ext_iff]
  omega

/-- Turning a pair over keeps all pairs aligned. -/
theorem aligned_flipDimer (k : Fin N) (σ : Config (Spins (2 * N))) :
    Aligned (flipDimer k σ) ↔ Aligned σ := by
  have key : ∀ σ : Config (Spins (2 * N)), Aligned σ → Aligned (flipDimer k σ) := by
    intro σ h j
    rcases eq_or_ne j k with rfl | hj
    · rw [flipDimer_left, flipDimer_right, h j]
    obtain ⟨h1, h2, h3, h4⟩ := dimer_sites_ne hj
    rw [flipDimer_of_ne h1 h2, flipDimer_of_ne h3 h4, h j]
  exact ⟨fun h => flipDimer_involutive k σ ▸ key _ h, key σ⟩

/-- The two stabilizers of a pair: `σᶻσᶻ` for `false` and `σˣσˣ` for `true`. -/
noncomputable def stabilizer : Fin N × Bool → Op (Spins (2 * N))
  | (k, false) => sigmaZ (dimerLeft k) * sigmaZ (dimerRight k)
  | (k, true) => sigmaX (dimerLeft k) * sigmaX (dimerRight k)

/-- The terms of the Hamiltonian: `(1 - S)/2`. -/
noncomputable def dimerTerm (a : Fin N × Bool) : Op (Spins (2 * N)) :=
  (1 / 2 : ℂ) • (1 - stabilizer a)

/-- `σᶻσᶻ` of a pair on a wave function. -/
theorem stabilizer_false_apply (k : Fin N) (v : StateSpace (Spins (2 * N)))
    (σ : Config (Spins (2 * N))) :
    toEuclideanCLM (𝕜 := ℂ) (stabilizer (k, false)) v σ
      = zSign (σ (dimerLeft k)) * zSign (σ (dimerRight k)) * v σ := by
  rw [stabilizer, sigmaZ_mul_eq_diagonal, toEuclideanCLM_diagonal_apply]

/-- `σˣσˣ` of a pair on a wave function. -/
theorem stabilizer_true_apply (k : Fin N) (v : StateSpace (Spins (2 * N)))
    (σ : Config (Spins (2 * N))) :
    toEuclideanCLM (𝕜 := ℂ) (stabilizer (k, true)) v σ = v (flipDimer k σ) := by
  rw [stabilizer, map_mul, mul_apply_eq_comp, sigmaX_apply, sigmaX_apply]
  rfl

/-- The stabilizers are self-adjoint. -/
theorem isSelfAdjoint_stabilizer (a : Fin N × Bool) : IsSelfAdjoint (stabilizer a) := by
  obtain ⟨k, _ | _⟩ := a
  · exact isSelfAdjoint_sigmaZ_mul (dimerLeft_ne_right k)
  · exact ((isSelfAdjoint_sigmaX _).commute_iff (isSelfAdjoint_sigmaX _)).1
      ((isSupportedOn_sigmaX _).commute (isSupportedOn_sigmaX _)
        (by simpa using dimerLeft_ne_right k))

/-- Operators are equal if they act equally on all wave functions. -/
theorem op_ext {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {Q : Λ → Type*} [∀ x, Fintype (Q x)]
    [∀ x, DecidableEq (Q x)] {M M' : Op Q}
    (h : ∀ (v : StateSpace Q) σ,
      toEuclideanCLM (𝕜 := ℂ) M v σ = toEuclideanCLM (𝕜 := ℂ) M' v σ) : M = M' :=
  (toEuclideanCLM (𝕜 := ℂ) (n := Config Q)).injective
    (ContinuousLinearMap.ext fun v => PiLp.ext (h v))

/-- The square of a stabilizer is `1`. -/
theorem stabilizer_mul_self (a : Fin N × Bool) : stabilizer a * stabilizer a = 1 := by
  refine op_ext fun v σ => ?_
  rw [map_mul, mul_apply_eq_comp, map_one, one_apply_eq_self]
  obtain ⟨k, _ | _⟩ := a
  · simp only [stabilizer_false_apply]
    linear_combination (zSign (σ (dimerRight k)) * zSign (σ (dimerRight k)) * v σ)
      * zSign_mul_self (σ (dimerLeft k)) + v σ * zSign_mul_self (σ (dimerRight k))
  · simp only [stabilizer_true_apply, flipDimer_involutive k σ]

/-- `σᶻσᶻ` of any pair commutes with `σˣσˣ` of any pair: in the same pair the two sign changes
cancel. -/
theorem zSign_flipDimer (j k : Fin N) (σ : Config (Spins (2 * N))) :
    zSign (flipDimer k σ (dimerLeft j)) * zSign (flipDimer k σ (dimerRight j))
      = zSign (σ (dimerLeft j)) * zSign (σ (dimerRight j)) := by
  rcases eq_or_ne j k with rfl | hj
  · rw [flipDimer_left, flipDimer_right, zSign_rev, zSign_rev, neg_mul_neg]
  obtain ⟨h1, h2, h3, h4⟩ := dimer_sites_ne hj
  rw [flipDimer_of_ne h1 h2, flipDimer_of_ne h3 h4]

/-- Turning over two pairs can be done in either order. -/
theorem flipDimer_comm (j k : Fin N) (σ : Config (Spins (2 * N))) :
    flipDimer j (flipDimer k σ) = flipDimer k (flipDimer j σ) := by
  rcases eq_or_ne j k with rfl | hj
  · rfl
  obtain ⟨h1, h2, h3, h4⟩ := dimer_sites_ne hj
  funext i
  by_cases hi : i = dimerLeft j
  · subst hi
    rw [flipDimer_left, flipDimer_of_ne h1 h2, flipDimer_of_ne h1 h2, flipDimer_left]
  by_cases hi' : i = dimerRight j
  · subst hi'
    rw [flipDimer_right, flipDimer_of_ne h3 h4, flipDimer_of_ne h3 h4, flipDimer_right]
  by_cases hk : i = dimerLeft k
  · subst hk
    rw [flipDimer_of_ne hi hi', flipDimer_left, flipDimer_left, flipDimer_of_ne hi hi']
  by_cases hk' : i = dimerRight k
  · subst hk'
    rw [flipDimer_of_ne hi hi', flipDimer_right, flipDimer_right, flipDimer_of_ne hi hi']
  rw [flipDimer_of_ne hi hi', flipDimer_of_ne hk hk', flipDimer_of_ne hk hk',
    flipDimer_of_ne hi hi']

/-- All stabilizers commute with each other. -/
theorem commute_stabilizer (a b : Fin N × Bool) : Commute (stabilizer a) (stabilizer b) := by
  refine op_ext fun v σ => ?_
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  obtain ⟨j, _ | _⟩ := a <;> obtain ⟨k, _ | _⟩ := b
  · simp only [stabilizer_false_apply]
    ring
  · simp only [stabilizer_false_apply, stabilizer_true_apply, zSign_flipDimer]
  · simp only [stabilizer_false_apply, stabilizer_true_apply, zSign_flipDimer]
  · simp only [stabilizer_true_apply, flipDimer_comm]

/-- The terms are self-adjoint. -/
theorem isSelfAdjoint_dimerTerm (a : Fin N × Bool) : IsSelfAdjoint (dimerTerm a) := by
  have h : IsSelfAdjoint (1 / 2 : ℂ) := by simp [IsSelfAdjoint]
  exact h.smul ((IsSelfAdjoint.one _).sub (isSelfAdjoint_stabilizer a))

/-- The terms are projections. -/
theorem dimerTerm_mul_self (a : Fin N × Bool) : dimerTerm a * dimerTerm a = dimerTerm a := by
  have h : (1 - stabilizer a) * (1 - stabilizer a) = (2 : ℂ) • (1 - stabilizer a) := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, stabilizer_mul_self, two_smul]
    abel
  rw [dimerTerm, smul_mul_smul_comm, h, smul_smul]
  norm_num

/-- The terms commute with each other. -/
theorem commute_dimerTerm (a b : Fin N × Bool) : Commute (dimerTerm a) (dimerTerm b) :=
  ((((Commute.one_left _).sub_left
    ((Commute.one_right _).sub_right (commute_stabilizer a b))).smul_left _).smul_right _)

/-- The norm of a term is at most one. -/
theorem norm_dimerTerm_le (a : Fin N × Bool) : ‖dimerTerm a‖ ≤ 1 := by
  have hS : ‖stabilizer a‖ ≤ 1 := by
    obtain ⟨k, _ | _⟩ := a
    · exact norm_sigmaZ_mul_le _ _
    · exact (norm_mul_le _ _).trans <| (mul_le_mul (norm_sigmaX_le _) (norm_sigmaX_le _)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h1 : ‖(1 : Op (Spins (2 * N)))‖ = 1 := norm_one
  rw [dimerTerm, norm_smul]
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h3 := norm_sub_le (1 : Op (Spins (2 * N))) (stabilizer a)
  rw [h2]
  linarith

/-- The sites of a term: the two spins of its pair. -/
def dimerSupp (a : Fin N × Bool) : Finset (Site (2 * N)) := {dimerLeft a.1, dimerRight a.1}

/-- A term acts on its pair only. -/
theorem isSupportedOn_dimerTerm (a : Fin N × Bool) : IsSupportedOn (dimerSupp a) (dimerTerm a) := by
  have hl : ({dimerLeft a.1} : Finset (Site (2 * N))) ⊆ dimerSupp a := by simp [dimerSupp]
  have hr : ({dimerRight a.1} : Finset (Site (2 * N))) ⊆ dimerSupp a := by simp [dimerSupp]
  have hS : IsSupportedOn (dimerSupp a) (stabilizer a) := by
    obtain ⟨k, _ | _⟩ := a
    · exact ((isSupportedOn_sigmaZ _).mono hl).mul ((isSupportedOn_sigmaZ _).mono hr)
    · exact ((isSupportedOn_sigmaX _).mono hl).mul ((isSupportedOn_sigmaX _).mono hr)
  have h := (IsSupportedOn.one (X := dimerSupp a) (Q := Spins (2 * N))).add (hS.smul (-1))
  rw [neg_one_smul, ← sub_eq_add_neg] at h
  exact h.smul _

/-- The interaction of the chain of `N` independent dimers. -/
noncomputable def dimers (N : ℕ) : Interaction (Spins (2 * N)) :=
  ofTerms dimerSupp dimerTerm isSupportedOn_dimerTerm isSelfAdjoint_dimerTerm

/-- The Hamiltonian is the sum of all terms. -/
theorem hamiltonian_dimers (N : ℕ) :
    ((dimers N).hamiltonian : Op (Spins (2 * N))) = ∑ a, dimerTerm a :=
  hamiltonian_ofTerms

/-- **Locality**: strength `4 e^μ`, for every number of pairs. -/
theorem isLocal_dimers (N : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) : (dimers N).IsLocal μ (4 * Real.exp μ) := by
  refine isLocal_ofTerms fun x => ?_
  have hterm : ∀ a : Fin N × Bool, ‖dimerTerm a‖ * weight μ (dimerSupp a) ≤ 2 * Real.exp μ := by
    intro a
    have hd : dist (dimerLeft a.1) (dimerRight a.1) ≤ 1 := by
      rw [Subtype.dist_eq, Nat.dist_eq]
      simp [dimerLeft, dimerRight]
    have hw : weight μ (dimerSupp a) ≤ 2 * Real.exp μ := by
      have hcard : ((dimerSupp a).card : ℝ) ≤ 2 := by exact_mod_cast card_le_two
      refine mul_le_mul hcard (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le zero_le_two
      refine mul_le_of_le_one_right hμ ?_
      rw [dimerSupp, coe_insert, coe_singleton, Metric.diam_pair]
      exact hd
    exact (mul_le_mul (norm_dimerTerm_le a) hw (weight_nonneg _ _) zero_le_one).trans_eq
      (one_mul _)
  have hcard : (univ.filter fun a : Fin N × Bool => x ∈ dimerSupp a).card ≤ 2 := by
    have hx : x.1 < 2 * N := mem_range.1 x.2
    let k : Fin N := ⟨x.1 / 2, by omega⟩
    have hsub : (univ.filter fun a : Fin N × Bool => x ∈ dimerSupp a)
        ⊆ univ.image fun b : Bool => (k, b) := by
      intro a ha
      have h : x.1 = 2 * a.1.1 ∨ x.1 = 2 * a.1.1 + 1 := by
        simpa [dimerSupp, dimerLeft, dimerRight, Subtype.ext_iff] using (mem_filter.1 ha).2
      have hk : k = a.1 := Fin.ext (show x.1 / 2 = a.1.1 by omega)
      exact mem_image.2 ⟨a.2, mem_univ _, by rw [hk]⟩
    exact (card_le_card hsub).trans (card_image_le.trans_eq (by simp))
  refine (sum_le_card_nsmul _ _ _ fun a _ => hterm a).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (by positivity)).trans_eq ?_
  push_cast
  ring

/-- The energy of a wave function is the sum of the squared norms of its projections. -/
theorem re_inner_dimers (v : StateSpace (Spins (2 * N))) :
    (⟪v, toEuclideanCLM (𝕜 := ℂ) ((dimers N).hamiltonian : Op (Spins (2 * N))) v⟫_ℂ).re
      = ∑ a, ‖toEuclideanCLM (𝕜 := ℂ) (dimerTerm a) v‖ ^ 2 := by
  rw [hamiltonian_dimers, map_sum, _root_.sum_apply, inner_sum, Complex.re_sum]
  refine sum_congr rfl fun a _ => ?_
  have h : ⟪toEuclideanCLM (𝕜 := ℂ) (dimerTerm a) v, toEuclideanCLM (𝕜 := ℂ) (dimerTerm a) v⟫_ℂ
      = ⟪v, toEuclideanCLM (𝕜 := ℂ) (dimerTerm a) v⟫_ℂ := by
    rw [inner_toEuclideanCLM_left, (isSelfAdjoint_dimerTerm a).star_eq, ← mul_apply_eq_comp,
      ← map_mul, dimerTerm_mul_self]
  rw [← h, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The ground state: the product of the Bell states of the pairs. -/
noncomputable def dimerState (N : ℕ) : StateSpace (Spins (2 * N)) := indicatorState Aligned

/-- Some configuration has all pairs aligned. -/
theorem exists_aligned : ∃ σ : Config (Spins (2 * N)), Aligned σ := ⟨fun _ => 0, fun _ => rfl⟩

/-- The ground state is normalized. -/
theorem norm_dimerState : ‖dimerState N‖ = 1 := norm_indicatorState exists_aligned

/-- The ground state is invariant under all stabilizers. -/
theorem stabilizer_dimerState (a : Fin N × Bool) :
    toEuclideanCLM (𝕜 := ℂ) (stabilizer a) (dimerState N) = dimerState N := by
  refine PiLp.ext fun σ => ?_
  obtain ⟨k, _ | _⟩ := a
  · rw [stabilizer_false_apply]
    by_cases h : dimerState N σ = 0
    · rw [h, mul_zero]
    rw [of_indicatorState_ne_zero h k, zSign_mul_self, one_mul]
  · rw [stabilizer_true_apply]
    exact indicatorState_comp (aligned_flipDimer k σ)

/-- All terms annihilate the ground state: its energy is `0`. -/
theorem dimerTerm_dimerState (a : Fin N × Bool) :
    toEuclideanCLM (𝕜 := ℂ) (dimerTerm a) (dimerState N) = 0 := by
  rw [dimerTerm, map_smul, map_sub, map_one, _root_.smul_apply, _root_.sub_apply,
    one_apply_eq_self, stabilizer_dimerState, sub_self, smul_zero]

/-- A wave function that is invariant under all stabilizers is a multiple of the ground state. -/
theorem eq_smul_dimerState {v : StateSpace (Spins (2 * N))}
    (hv : ∀ a, toEuclideanCLM (𝕜 := ℂ) (stabilizer a) v = v) : ∃ c : ℂ, v = c • dimerState N := by
  -- `σᶻσᶻ`: only aligned configurations occur
  have h0 : ∀ σ, ¬Aligned σ → v σ = 0 := by
    intro σ hσ
    obtain ⟨k, hk⟩ := not_forall.1 hσ
    have h := congrArg (fun w : StateSpace (Spins (2 * N)) => w σ) (hv (k, false))
    simp only [stabilizer_false_apply] at h
    have hz : zSign (σ (dimerLeft k)) * zSign (σ (dimerRight k)) = -1 := by
      revert hk
      generalize σ (dimerLeft k) = a
      generalize σ (dimerRight k) = b
      intro hk
      fin_cases a <;> fin_cases b <;> simp_all [zSign]
    rw [hz, neg_one_mul] at h
    exact CharZero.neg_eq_self_iff.1 h
  -- `σˣσˣ`: all aligned configurations have the same amplitude
  have h1 : ∀ (s : Finset (Fin N)) σ, Aligned σ → (∀ k ∉ s, σ (dimerLeft k) = 0) →
      v σ = v fun _ => 0 := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro σ hσ h
      suffices e : σ = fun _ => 0 by rw [e]
      funext i
      have hi : i.1 < 2 * N := mem_range.1 i.2
      let k : Fin N := ⟨i.1 / 2, by omega⟩
      have hk : i = dimerLeft k ∨ i = dimerRight k := by
        simp only [dimerLeft, dimerRight, Subtype.ext_iff, k]
        omega
      rcases hk with hk | hk
      · rw [hk]
        exact h k (notMem_empty _)
      · rw [hk, ← hσ k]
        exact h k (notMem_empty _)
    | insert k s _ ih =>
      intro σ hσ h
      by_cases hk : σ (dimerLeft k) = 0
      · refine ih σ hσ fun j hj => ?_
        rcases eq_or_ne j k with rfl | hjk
        · exact hk
        · exact h j (by simp [hj, hjk])
      have hflip : v (flipDimer k σ) = v σ := by
        rw [← stabilizer_true_apply, hv]
      rw [← hflip]
      refine ih _ ((aligned_flipDimer k σ).2 hσ) fun j hj => ?_
      rcases eq_or_ne j k with rfl | hjk
      · rw [flipDimer_left]
        revert hk
        generalize (σ (dimerLeft j) : Fin 2) = a
        intro hk
        fin_cases a
        · exact absurd rfl hk
        · rfl
      · obtain ⟨e1, e2, _, _⟩ := dimer_sites_ne hjk
        rw [flipDimer_of_ne e1 e2]
        exact h j (by simp [hj, hjk])
  set n : ℂ := (‖WithLp.toLp 2 fun σ : Config (Spins (2 * N)) =>
    if Aligned σ then (1 : ℂ) else 0‖ : ℂ) with hn
  have hn0 : n ≠ 0 := Complex.ofReal_ne_zero.2 (norm_indicator_ne_zero exists_aligned)
  refine ⟨(v fun _ => 0) * n, PiLp.ext fun σ => ?_⟩
  rw [PiLp.smul_apply, smul_eq_mul, dimerState, indicatorState_apply, ← hn, mul_assoc,
    ← mul_assoc n, mul_inv_cancel₀ hn0, one_mul]
  split_ifs with h
  · rw [mul_one]
    exact h1 univ σ h fun k hk => absurd (mem_univ k) hk
  · rw [mul_zero, h0 σ h]

/-- **The gap**: the product of Bell states is the unique ground state, with energy `0` and gap
`1`, for every number of pairs. -/
theorem isGappedGroundState_dimers (N : ℕ) :
    IsGappedGroundState (dimers N).hamiltonian 0 1 (dimerState N) := by
  set H : Op (Spins (2 * N)) := (dimers N).hamiltonian.1 with hH
  have happ : ∀ v : StateSpace (Spins (2 * N)),
      toEuclideanCLM (𝕜 := ℂ) H v = ∑ a, toEuclideanCLM (𝕜 := ℂ) (dimerTerm a) v := by
    intro v
    rw [hH, hamiltonian_dimers, map_sum, _root_.sum_apply]
  refine (isGappedGroundState_iff_eigenvalues _ _ _ _).2
    ⟨one_pos, norm_dimerState, ?_, fun v hv => ?_, fun E v hv0 hv hE => ?_⟩
  · rw [← hH, happ, Complex.ofReal_zero, zero_smul]
    exact sum_eq_zero fun a _ => dimerTerm_dimerState a
  · rw [← hH, Complex.ofReal_zero, zero_smul] at hv
    have hsum : ∑ a, ‖toEuclideanCLM (𝕜 := ℂ) (dimerTerm a) v‖ ^ 2 = 0 := by
      rw [← re_inner_dimers, ← hH, hv, inner_zero_right, Complex.zero_re]
    refine eq_smul_dimerState fun a => ?_
    have h := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hsum a (mem_univ _)
    rw [sq_eq_zero_iff, norm_eq_zero, dimerTerm, map_smul, _root_.smul_apply, smul_eq_zero] at h
    have h' := h.resolve_left (by norm_num)
    rw [map_sub, map_one, _root_.sub_apply, one_apply_eq_self, sub_eq_zero] at h'
    exact h'.symm
  · rw [← hH] at hv
    have hex : ∃ a, toEuclideanCLM (𝕜 := ℂ) (dimerTerm a) v ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      have h0 : (E : ℂ) • v = 0 := by
        rw [← hv, happ]
        exact sum_eq_zero fun a _ => h a
      rcases smul_eq_zero.1 h0 with h1 | h1
      · exact hE (by exact_mod_cast h1)
      · exact hv0 h1
    obtain ⟨a, ha⟩ := hex
    set w := toEuclideanCLM (𝕜 := ℂ) (dimerTerm a) v with hw
    have hcomm : Commute H (dimerTerm a) := by
      rw [hH, hamiltonian_dimers]
      exact Commute.sum_left _ _ _ fun b _ => commute_dimerTerm b a
    have hHw : toEuclideanCLM (𝕜 := ℂ) H w = (E : ℂ) • w := by
      rw [hw, ← mul_apply_eq_comp, ← map_mul, hcomm.eq, map_mul, mul_apply_eq_comp, hv, map_smul]
    have hww : toEuclideanCLM (𝕜 := ℂ) (dimerTerm a) w = w := by
      rw [hw, ← mul_apply_eq_comp, ← map_mul, dimerTerm_mul_self]
    have h1 : ‖w‖ ^ 2 ≤ (⟪w, toEuclideanCLM (𝕜 := ℂ) H w⟫_ℂ).re := by
      rw [hH, re_inner_dimers]
      refine le_trans (by rw [hww]) (single_le_sum
        (f := fun b => ‖toEuclideanCLM (𝕜 := ℂ) (dimerTerm b) w‖ ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ a))
    have h2 : (⟪w, toEuclideanCLM (𝕜 := ℂ) H w⟫_ℂ).re = E * ‖w‖ ^ 2 := by
      rw [hHw, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
      norm_cast
    rw [h2] at h1
    rw [zero_add]
    exact le_of_mul_le_mul_right ((one_mul _).le.trans h1) (pow_pos (norm_pos_iff.2 ha) 2)

/-- **The spins of a pair are correlated**: `⟨σᶻσᶻ⟩ - ⟨σᶻ⟩⟨σᶻ⟩ = 1`. -/
theorem correlation_dimers (k : Fin N) :
    correlation (dimerState N) (sigmaZ (dimerLeft k)) (sigmaZ (dimerRight k)) = 1 := by
  have h1 : mean (dimerState N) (sigmaZ (dimerLeft k) * sigmaZ (dimerRight k)) = 1 := by
    rw [sigmaZ_mul_eq_diagonal]
    refine mean_diagonal_eq_one norm_dimerState fun σ hσ => ?_
    rw [of_indicatorState_ne_zero hσ k, zSign_mul_self]
  have h2 : mean (dimerState N) (sigmaZ (dimerLeft k)) = 0 := by
    rw [sigmaZ_eq_diagonal]
    refine mean_diagonal_eq_zero ((flipDimer_involutive k).toPerm _) (fun σ => ?_) fun σ => ?_
    · exact indicatorState_comp (aligned_flipDimer k σ)
    · rw [Function.Involutive.coe_toPerm, flipDimer_left, zSign_rev]
  rw [correlation, h1, h2, zero_mul, sub_zero]

/-- **Decay of correlations in the dimer chain**, with the correlation length
`(1 + 16 e^μ)/μ`, the same for every length. -/
theorem norm_correlation_dimers_le (N : ℕ) {μ : ℝ} (hμ : 0 < μ) {X Y : Finset (Site (2 * N))}
    {A B : Op (Spins (2 * N))} (hA : IsSupportedOn X A) (hB : IsSupportedOn Y B) {r : ℝ}
    (hr : ∀ x ∈ X, ∀ y ∈ Y, r ≤ dist x y) :
    ‖correlation (dimerState N) A B‖
      ≤ Real.exp 1 * X.card * ‖A‖ * ‖B‖
        * Real.exp (-r / correlationLength μ (4 * Real.exp μ) 1) :=
  norm_correlation_le_exp (dimers N) (isLocal_dimers N hμ.le) hμ (isGappedGroundState_dimers N)
    hA hB hr

end PhysicsMath.QuantumMechanics.ManyBody.Examples
